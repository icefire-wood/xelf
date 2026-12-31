#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

extern char **environ;

static const unsigned char FOOTER_MAGIC[8] = {'E', 'L', 'F', 'B', 'U', 'N', '0', '4'};
static const unsigned char ELF_MAGIC[4] = {0x7f, 'E', 'L', 'F'};

#define FOOTER_SIZE     32
#define MAX_META_SIZE   4096
#define MAX_SCRIPT_NAME 200
#define MAX_MEMFD_NAME  249

typedef struct
{
	uint64_t stub_size;
	uint64_t script_size;
	uint64_t bin_size;
	uint32_t meta_size;
	off_t script_off;
	off_t bin_off;
	char meta[MAX_META_SIZE];
	const char *script_name;
	const char *interp;
} bundle_info_t;

static __attribute__((noreturn)) void die_errno(const char *msg)
{
	perror(msg);
	exit(EXIT_FAILURE);
}

static __attribute__((noreturn)) void die_msg(const char *msg)
{
	fprintf(stderr, "elfbun: %s\n", msg);
	exit(EXIT_FAILURE);
}

static uint32_t read_le32(const unsigned char *p)
{
	return ((uint32_t)p[0]) |
		((uint32_t)p[1] << 8) |
		((uint32_t)p[2] << 16) |
		((uint32_t)p[3] << 24);
}

static uint64_t read_le64(const unsigned char *p)
{
	uint64_t v = 0;
	for (int i = 7; i >= 0; i--)
		v = (v << 8) | p[i];
	return v;
}

static void write_le32(unsigned char *p, uint32_t v)
{
	p[0] = (unsigned char)(v & 0xffU);
	p[1] = (unsigned char)((v >> 8) & 0xffU);
	p[2] = (unsigned char)((v >> 16) & 0xffU);
	p[3] = (unsigned char)((v >> 24) & 0xffU);
}

static void write_le64(unsigned char *p, uint64_t v)
{
	for (int i = 0; i < 8; i++)
	{
		p[i] = (unsigned char)(v & 0xffU);
		v >>= 8;
	}
}

static bool pread_all(int fd, void *buf, size_t n, off_t off)
{
	unsigned char *p = buf;
	size_t done = 0;
	while (done < n)
	{
		ssize_t nr = pread(fd, p + done, n - done, off + (off_t)done);
		if (nr == -1)
		{
			if (errno == EINTR)
				continue;
			return false;
		}
		if (nr == 0)
		{
			errno = EIO;
			return false;
		}
		done += (size_t)nr;
	}
	return true;
}

static bool write_all(int fd, const void *buf, size_t n)
{
	const unsigned char *p = buf;
	size_t done = 0;
	while (done < n)
	{
		ssize_t nw = write(fd, p + done, n - done);
		if (nw == -1)
		{
			if (errno == EINTR)
				continue;
			return false;
		}
		if (nw == 0)
		{
			errno = EIO;
			return false;
		}
		done += (size_t)nw;
	}
	return true;
}

static bool copy_range(int src_fd, off_t src_off, uint64_t len, int dst_fd)
{
	static unsigned char buf[64 * 1024];
	off_t cur = src_off;
	uint64_t left = len;
	while (left > 0)
	{
		size_t chunk = left < sizeof(buf) ? (size_t)left : sizeof(buf);
		if (!pread_all(src_fd, buf, chunk, cur) || !write_all(dst_fd, buf, chunk))
			return false;
		cur += (off_t)chunk;
		left -= chunk;
	}
	return true;
}

static const char *path_basename(const char *path)
{
	const char *slash = strrchr(path, '/');
	return slash ? slash + 1 : path;
}

static bool is_safe_basename(const char *s)
{
	size_t len = strlen(s);
	if (len == 0 || len > MAX_SCRIPT_NAME)
		return false;
	if (strcmp(s, ".") == 0 || strcmp(s, "..") == 0)
		return false;
	for (size_t i = 0; i < len; i++)
	{
		unsigned char c = (unsigned char)s[i];
		if (c == '/' || c < 0x20 || c == 0x7f)
			return false;
	}
	return true;
}

static bool is_safe_interp(const char *s)
{
	for (size_t i = 0; s[i] != '\0'; i++)
	{
		unsigned char c = (unsigned char)s[i];
		if (c < 0x20 || c == 0x7f)
			return false;
	}
	return true;
}

static bool has_ext(const char *name, const char *ext)
{
	size_t nlen = strlen(name);
	size_t elen = strlen(ext);
	return nlen > elen && strcasecmp(name + nlen - elen, ext) == 0;
}

static bool infer_interp(const char *name, char *out, size_t out_sz)
{
	const char *picked = NULL;
	if (has_ext(name, ".sh") || has_ext(name, ".bash"))
		picked = "bash";
	else if (has_ext(name, ".zsh"))
		picked = "zsh";
	else if (has_ext(name, ".py") || has_ext(name, ".pyw"))
		picked = "python3";
	else if (has_ext(name, ".ts") || has_ext(name, ".mts") ||
		has_ext(name, ".cts") || has_ext(name, ".tsx") ||
		has_ext(name, ".jsx"))
		picked = "bun";
	else if (has_ext(name, ".js") || has_ext(name, ".mjs") ||
		has_ext(name, ".cjs"))
		picked = "node";

	if (!picked)
		return false;
	size_t plen = strlen(picked) + 1;
	if (plen > out_sz)
		return false;
	memcpy(out, picked, plen);
	return true;
}

/*
 * Returns:
 *   1 = valid ELFBUN04 bundle parsed into *info
 *   0 = no bundle footer found (bare elfbun binary)
 *  -1 = I/O error or corrupt bundle with intact magic (*err_out set)
 */
static int try_read_footer(int fd, off_t file_size, bundle_info_t *info, const char **err_out)
{
	if ((uint64_t)file_size < FOOTER_SIZE)
		return 0;

	unsigned char footer[FOOTER_SIZE];
	if (!pread_all(fd, footer, FOOTER_SIZE, file_size - FOOTER_SIZE))
	{
		*err_out = "failed to read bundle footer";
		return -1;
	}
	if (memcmp(footer, FOOTER_MAGIC, sizeof(FOOTER_MAGIC)) != 0)
		return 0;

	uint64_t script_size = read_le64(footer + 8);
	uint64_t bin_size = read_le64(footer + 16);
	uint32_t meta_size = read_le32(footer + 24);
	uint32_t reserved = read_le32(footer + 28);

	if (reserved != 0)
	{
		*err_out = "unsupported footer format";
		return -1;
	}
	if (script_size == 0)
	{
		*err_out = "empty script payload";
		return -1;
	}
	if (meta_size < 2 || meta_size > MAX_META_SIZE)
	{
		*err_out = "invalid meta size";
		return -1;
	}

	uint64_t max_bytes = (uint64_t)file_size - FOOTER_SIZE;
	if (meta_size > max_bytes)
	{
		*err_out = "corrupt meta offset";
		return -1;
	}
	uint64_t payload_end = max_bytes - meta_size;
	if (bin_size > payload_end || script_size > payload_end - bin_size)
	{
		*err_out = "corrupt payload sizes";
		return -1;
	}

	if (!pread_all(fd, info->meta, meta_size, (off_t)payload_end))
	{
		*err_out = "failed to read meta block";
		return -1;
	}
	if (info->meta[meta_size - 1] != '\0')
	{
		*err_out = "meta block missing terminator";
		return -1;
	}

	char *script_name = info->meta;
	size_t name_len = strnlen(script_name, meta_size);
	if (name_len == 0 || name_len + 1 >= meta_size)
	{
		*err_out = "invalid script name in meta block";
		return -1;
	}
	char *interp = info->meta + name_len + 1;
	size_t interp_len = strnlen(interp, meta_size - name_len - 1);
	if (name_len + 1 + interp_len + 1 != meta_size)
	{
		*err_out = "malformed meta block";
		return -1;
	}
	if (!is_safe_basename(script_name))
	{
		*err_out = "unsafe script name";
		return -1;
	}
	if (!is_safe_interp(interp))
	{
		*err_out = "unsafe interpreter string";
		return -1;
	}

	info->script_size = script_size;
	info->bin_size = bin_size;
	info->meta_size = meta_size;
	info->bin_off = (off_t)(payload_end - bin_size);
	info->script_off = (off_t)(payload_end - bin_size - script_size);
	info->stub_size = payload_end - bin_size - script_size;
	info->script_name = script_name;
	info->interp = interp;
	return 1;
}

static int create_sealed_memfd_ro(
	const char *name,
	int src_fd,
	off_t src_off,
	uint64_t len)
{
	/* Intentionally omit MFD_CLOEXEC so /dev/fd/<n> stays valid across exec */
	unsigned int flags = 0;
#ifdef MFD_ALLOW_SEALING
	flags |= MFD_ALLOW_SEALING;
#endif
#ifdef MFD_EXEC
	flags |= MFD_EXEC;
#endif

	char memfd_name[MAX_MEMFD_NAME + 1];
	size_t name_len = name ? strnlen(name, MAX_MEMFD_NAME) : 0;
	if (name_len == 0)
	{
		memcpy(memfd_name, "elfbun", sizeof("elfbun"));
	}
	else
	{
		memcpy(memfd_name, name, name_len);
		memfd_name[name_len] = '\0';
	}

	int rw_fd = memfd_create(memfd_name, flags);
#ifdef MFD_EXEC
	/* Fall back on pre-6.3 kernels without MFD_EXEC */
	if (rw_fd == -1 && errno == EINVAL)
	{
		flags &= ~MFD_EXEC;
		rw_fd = memfd_create(memfd_name, flags);
	}
#endif
	if (rw_fd == -1)
		die_errno("memfd_create");

	if (!copy_range(src_fd, src_off, len, rw_fd))
		die_errno("copy payload to memfd");

	if (fchmod(rw_fd, 0500) == -1)
		die_errno("fchmod memfd");

#if defined(F_ADD_SEALS) && defined(MFD_ALLOW_SEALING)
	int seals = F_SEAL_SEAL | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE;
	if (fcntl(rw_fd, F_ADD_SEALS, seals) == -1 && errno != EINVAL && errno != EPERM)
		die_errno("fcntl F_ADD_SEALS");
#endif

	/* Re-open O_RDONLY without O_CLOEXEC and close rw_fd to prevent ETXTBSY on exec */
	char self_fd_path[64];
	snprintf(self_fd_path, sizeof(self_fd_path), "/proc/self/fd/%d", rw_fd);
	int ro_fd = open(self_fd_path, O_RDONLY);
	if (ro_fd == -1)
		die_errno("reopen memfd O_RDONLY");
	if (close(rw_fd) == -1)
		die_errno("close rw memfd");

	return ro_fd;
}

static bool is_python_venv(const char *interp_cmd)
{
	const char *base = path_basename(interp_cmd);
	if (strncmp(base, "python", 6) != 0)
		return false;

	const char *slash = strrchr(interp_cmd, '/');
	if (!slash)
		return getenv("VIRTUAL_ENV") != NULL;

	size_t dir_len = (size_t)(slash - interp_cmd);
	if (dir_len == 0)
		return false;

	static const char suffix[] = "/../pyvenv.cfg";
	char cfg[4096];
	if (dir_len >= sizeof(cfg) - sizeof(suffix))
		return false;
	memcpy(cfg, interp_cmd, dir_len);
	memcpy(cfg + dir_len, suffix, sizeof(suffix));
	return access(cfg, F_OK) == 0;
}

static bool can_override_argv0(const char *interp_cmd, const char *orig_argv0)
{
	if (!orig_argv0 || !orig_argv0[0])
		return false;

	const char *orig_base = path_basename(orig_argv0);
	/* Leading '-' turns shells into login shells; multi-call/shell names alter mode */
	if (!orig_base[0] || orig_base[0] == '-' ||
		strcmp(orig_base, "sh") == 0 ||
		strcmp(orig_base, "rbash") == 0 ||
		strcmp(orig_base, "ash") == 0 ||
		strcmp(orig_base, "dash") == 0 ||
		strcmp(orig_base, "ksh") == 0 ||
		strcmp(orig_base, "csh") == 0 ||
		strcmp(orig_base, "busybox") == 0 ||
		strcmp(orig_base, "bunx") == 0)
		return false;

	const char *interp_base = path_basename(interp_cmd);
	if (strcmp(interp_base, "sh") == 0 ||
		strcmp(interp_base, "ash") == 0 ||
		strcmp(interp_base, "dash") == 0 ||
		strcmp(interp_base, "busybox") == 0)
		return false;

	return !is_python_venv(interp_cmd);
}

static bool parse_shebang(
	const char *raw,
	size_t raw_len,
	bool *has_shebang,
	char *buf,
	size_t buf_sz,
	const char **cmd_out,
	const char **arg_out)
{
	*has_shebang = (raw_len >= 2 && raw[0] == '#' && raw[1] == '!');
	if (!*has_shebang)
		return false;

	const char *nl = memchr(raw, '\n', raw_len);
	if (!nl)
		return false;

	size_t line_len = (size_t)(nl - raw) - 2;
	if (line_len >= buf_sz)
		return false;
	memcpy(buf, raw + 2, line_len);
	buf[line_len] = '\0';

	while (line_len > 0 &&
		(buf[line_len - 1] == ' ' || buf[line_len - 1] == '\t' || buf[line_len - 1] == '\r'))
		buf[--line_len] = '\0';

	char *p = buf;
	while (*p == ' ' || *p == '\t')
		p++;
	if (*p == '\0')
		return false;

	char *cmd = p;
	while (*p != '\0' && *p != ' ' && *p != '\t')
		p++;

	char *arg = NULL;
	if (*p != '\0')
	{
		*p++ = '\0';
		while (*p == ' ' || *p == '\t')
			p++;
		if (*p != '\0')
			arg = p;
	}

	/* Unwrap plain `/usr/bin/env <cmd>` so env does not overwrite argv[0] */
	if (strcmp(cmd, "/usr/bin/env") == 0 || strcmp(cmd, "/bin/env") == 0)
	{
		if (arg && arg[0] != '-' &&
			!strchr(arg, ' ') && !strchr(arg, '\t') && !strchr(arg, '='))
		{
			cmd = arg;
			arg = NULL;
		}
		else
		{
			return false;
		}
	}

	*cmd_out = cmd;
	*arg_out = arg;
	return true;
}

static __attribute__((noreturn)) void exec_with_argv(
	const char *exec_path,
	const char *interp_arg,
	char *script_path,
	int orig_argc,
	char *orig_argv[])
{
	char **new_argv = calloc((size_t)orig_argc + 3, sizeof(char *));
	if (!new_argv)
	{
		perror("calloc");
		exit(127);
	}

	size_t idx = 0;
	new_argv[idx++] = can_override_argv0(exec_path, orig_argv[0])
		? orig_argv[0]
		: (char *)exec_path;
	if (interp_arg)
		new_argv[idx++] = (char *)interp_arg;
	new_argv[idx++] = script_path;
	for (int i = 1; i < orig_argc; i++)
		new_argv[idx++] = orig_argv[i];
	new_argv[idx] = NULL;

	execvp(exec_path, new_argv);
	perror("execvp interpreter");
	exit(127);
}

static __attribute__((noreturn)) void exec_script(
	char *script_path,
	const char *script_name,
	const char *interp,
	const char *shebang_raw,
	size_t shebang_len,
	int orig_argc,
	char *orig_argv[])
{
	if (interp[0] != '\0')
		exec_with_argv(interp, NULL, script_path, orig_argc, orig_argv);

	bool has_shebang = false;
	char shebang_buf[256];
	const char *sh_cmd = NULL;
	const char *sh_arg = NULL;
	if (parse_shebang(shebang_raw, shebang_len, &has_shebang,
		shebang_buf, sizeof(shebang_buf), &sh_cmd, &sh_arg))
		exec_with_argv(sh_cmd, sh_arg, script_path, orig_argc, orig_argv);

	if (has_shebang)
	{
		char **new_argv = calloc((size_t)orig_argc + 1, sizeof(char *));
		if (!new_argv)
		{
			perror("calloc");
			exit(127);
		}
		new_argv[0] = script_path;
		for (int i = 1; i < orig_argc; i++)
			new_argv[i] = orig_argv[i];
		new_argv[orig_argc] = NULL;
		execve(script_path, new_argv, environ);
		if (errno != ENOEXEC)
		{
			perror("execve script");
			exit(127);
		}
		free(new_argv);
	}

	char fallback[32];
	if (!infer_interp(script_name, fallback, sizeof(fallback)))
	{
		fprintf(stderr, "elfbun: no shebang, interpreter, or known extension for '%s'\n", script_name);
		exit(127);
	}
	exec_with_argv(fallback, NULL, script_path, orig_argc, orig_argv);
}

static __attribute__((noreturn)) void run_bundle(
	int self_fd,
	const bundle_info_t *info,
	int argc,
	char *argv[])
{
	char shebang_raw[256];
	size_t shebang_len = info->script_size < sizeof(shebang_raw)
		? (size_t)info->script_size
		: sizeof(shebang_raw);
	if (shebang_len > 0 && !pread_all(self_fd, shebang_raw, shebang_len, info->script_off))
		die_errno("pread shebang");

	int script_ro_fd = create_sealed_memfd_ro(
		info->script_name, self_fd, info->script_off, info->script_size);
	char script_path[32];
	char script_fd_str[16];
	snprintf(script_path, sizeof(script_path), "/dev/fd/%d", script_ro_fd);
	snprintf(script_fd_str, sizeof(script_fd_str), "%d", script_ro_fd);

	if (info->bin_size > 0)
	{
		const char *app_name = path_basename(argv[0]);
		if (!app_name[0])
			app_name = info->script_name;
		int bin_ro_fd = create_sealed_memfd_ro(app_name, self_fd, info->bin_off, info->bin_size);
		char app_path[32];
		char app_fd_str[16];
		snprintf(app_path, sizeof(app_path), "/dev/fd/%d", bin_ro_fd);
		snprintf(app_fd_str, sizeof(app_fd_str), "%d", bin_ro_fd);
		if (setenv("APP_BIN", app_path, 1) == -1 ||
			setenv("APP_BIN_FD", app_fd_str, 1) == -1)
			die_errno("setenv APP_BIN");
	}
	else
	{
		unsetenv("APP_BIN");
		unsetenv("APP_BIN_FD");
	}

	close(self_fd);

	if (setenv("SELF_EXE", argv[0], 1) == -1 ||
		setenv("SELF_NAME", info->script_name, 1) == -1 ||
		setenv("SELF_SCRIPT", script_path, 1) == -1 ||
		setenv("SELF_SCRIPT_FD", script_fd_str, 1) == -1)
		die_errno("setenv SELF_*");

	exec_script(script_path, info->script_name, info->interp,
		shebang_raw, shebang_len, argc, argv);
}

static void print_usage(FILE *out)
{
	fprintf(out,
		"Usage:\n"
		"  elfbun -s|--script <path> [-a|--app <elf>] [-n|--script-name <name>]\n"
		"         [-i|--interp <cmd>] -o|--output <path>\n"
		"  elfbun --info <bundle>\n");
}

static int open_regular_input(const char *path, const char *label, struct stat *st_out)
{
	int fd = open(path, O_RDONLY | O_CLOEXEC);
	if (fd == -1)
		die_errno(label);
	if (fstat(fd, st_out) == -1)
		die_errno("fstat");
	if (!S_ISREG(st_out->st_mode))
		die_msg("input path must be a regular file");
	if (st_out->st_size <= 0)
		die_msg("input file must not be empty");
	return fd;
}

static bool same_inode(const struct stat *a, const struct stat *b)
{
	return a->st_dev == b->st_dev && a->st_ino == b->st_ino;
}

static int cmd_bundle(int self_fd, const struct stat *self_st, int argc, char *argv[])
{
	const char *script_path = NULL;
	const char *app_path = NULL;
	const char *script_name_opt = NULL;
	const char *interp = "";
	const char *out_path = NULL;

	for (int i = 0; i < argc; i++)
	{
		const char *arg = argv[i];
		if (strcmp(arg, "-h") == 0 || strcmp(arg, "--help") == 0)
		{
			print_usage(stdout);
			return EXIT_SUCCESS;
		}
		else if (strcmp(arg, "-s") == 0 || strcmp(arg, "--script") == 0)
		{
			if (++i >= argc)
				die_msg("missing value for --script");
			script_path = argv[i];
		}
		else if (strcmp(arg, "-a") == 0 || strcmp(arg, "--app") == 0)
		{
			if (++i >= argc)
				die_msg("missing value for --app");
			app_path = argv[i];
		}
		else if (strcmp(arg, "-n") == 0 || strcmp(arg, "--script-name") == 0)
		{
			if (++i >= argc)
				die_msg("missing value for --script-name");
			script_name_opt = argv[i];
		}
		else if (strcmp(arg, "-i") == 0 || strcmp(arg, "--interp") == 0)
		{
			if (++i >= argc)
				die_msg("missing value for --interp");
			interp = argv[i];
		}
		else if (strcmp(arg, "-o") == 0 || strcmp(arg, "--output") == 0)
		{
			if (++i >= argc)
				die_msg("missing value for --output");
			out_path = argv[i];
		}
		else
		{
			fprintf(stderr, "elfbun: unknown option '%s'\n", arg);
			print_usage(stderr);
			return EXIT_FAILURE;
		}
	}

	if (!script_path || !out_path)
	{
		fprintf(stderr, "elfbun: --script and --output are required\n");
		print_usage(stderr);
		return EXIT_FAILURE;
	}

	size_t out_len = strlen(out_path);
	if (out_len == 0 || out_path[out_len - 1] == '/')
		die_msg("invalid output path");

	const char *script_name = script_name_opt ? script_name_opt : path_basename(script_path);
	if (!is_safe_basename(script_name))
		die_msg("invalid or unsafe script name");
	if (!is_safe_interp(interp))
		die_msg("unsafe interpreter string");

	size_t name_len = strlen(script_name);
	size_t interp_len = strlen(interp);
	if (interp_len > MAX_META_SIZE - name_len - 2)
		die_msg("meta block exceeds maximum size");
	size_t meta_size = name_len + 1 + interp_len + 1;

	struct stat script_st;
	int script_fd = open_regular_input(script_path, "open --script", &script_st);

	int app_fd = -1;
	struct stat app_st;
	memset(&app_st, 0, sizeof(app_st));
	if (app_path)
	{
		app_fd = open_regular_input(app_path, "open --app", &app_st);
		unsigned char magic[4];
		if (!pread_all(app_fd, magic, sizeof(magic), 0) ||
			memcmp(magic, ELF_MAGIC, sizeof(ELF_MAGIC)) != 0)
			die_msg("--app must be a valid ELF binary");
	}

	struct stat out_st;
	if (stat(out_path, &out_st) == 0)
	{
		if (S_ISDIR(out_st.st_mode))
			die_msg("output path is a directory");
		if (same_inode(&out_st, self_st) ||
			same_inode(&out_st, &script_st) ||
			(app_fd != -1 && same_inode(&out_st, &app_st)))
			die_msg("output path must not overwrite an input file");
	}
	else if (errno != ENOENT)
	{
		die_errno("stat output");
	}

	unsigned char footer[FOOTER_SIZE];
	memset(footer, 0, sizeof(footer));
	memcpy(footer, FOOTER_MAGIC, sizeof(FOOTER_MAGIC));
	write_le64(footer + 8, (uint64_t)script_st.st_size);
	write_le64(footer + 16, app_fd != -1 ? (uint64_t)app_st.st_size : 0);
	write_le32(footer + 24, (uint32_t)meta_size);
	write_le32(footer + 28, 0);

	int out_fd = open(out_path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0755);
	if (out_fd == -1)
		die_errno("open --output");

	/* Clone bare elfbun as the leading stub, then append payloads and footer */
	bool ok =
		copy_range(self_fd, 0, (uint64_t)self_st->st_size, out_fd) &&
		copy_range(script_fd, 0, (uint64_t)script_st.st_size, out_fd) &&
		(app_fd == -1 || copy_range(app_fd, 0, (uint64_t)app_st.st_size, out_fd)) &&
		write_all(out_fd, script_name, name_len + 1) &&
		write_all(out_fd, interp, interp_len + 1) &&
		write_all(out_fd, footer, sizeof(footer)) &&
		fchmod(out_fd, 0755) == 0;

	int saved_errno = errno;
	if (close(out_fd) == -1 && ok)
	{
		saved_errno = errno;
		ok = false;
	}
	if (!ok)
	{
		unlink(out_path);
		errno = saved_errno;
		die_errno("write bundle");
	}

	close(script_fd);
	if (app_fd != -1)
		close(app_fd);
	close(self_fd);

	printf("Bundled %s (stub=%lldB, script=%s %lldB, app=%lldB)\n",
		out_path,
		(long long)self_st->st_size,
		script_name,
		(long long)script_st.st_size,
		app_fd != -1 ? (long long)app_st.st_size : 0LL);
	return EXIT_SUCCESS;
}

static int cmd_info(int argc, char *argv[])
{
	if (argc != 1)
	{
		print_usage(stderr);
		return EXIT_FAILURE;
	}

	struct stat st;
	int fd = open_regular_input(argv[0], "open bundle", &st);

	bundle_info_t info;
	const char *err = NULL;
	int rc = try_read_footer(fd, st.st_size, &info, &err);
	close(fd);

	if (rc == -1)
		die_msg(err);
	if (rc == 0)
	{
		fprintf(stderr, "elfbun: '%s' is not an ELFBUN04 bundle\n", argv[0]);
		return EXIT_FAILURE;
	}

	printf("Bundle:  %s\n", argv[0]);
	printf("Stub:    %llu bytes\n", (unsigned long long)info.stub_size);
	printf("Script:  %s (%llu bytes)\n", info.script_name, (unsigned long long)info.script_size);
	printf("App:     %llu bytes\n", (unsigned long long)info.bin_size);
	printf("Interp:  %s\n", info.interp[0] ? info.interp : "(auto: shebang/extension)");
	return EXIT_SUCCESS;
}

int main(int argc, char *argv[])
{
	if (argc < 1)
		return EXIT_FAILURE;

	int self_fd = open("/proc/self/exe", O_RDONLY | O_CLOEXEC);
	if (self_fd == -1)
		die_errno("open /proc/self/exe");

	struct stat self_st;
	if (fstat(self_fd, &self_st) == -1)
		die_errno("fstat /proc/self/exe");
	if (self_st.st_size < 0)
		die_msg("invalid self file size");

	bundle_info_t info;
	const char *err = NULL;
	int rc = try_read_footer(self_fd, self_st.st_size, &info, &err);
	if (rc == -1)
		die_msg(err);
	if (rc == 1)
		run_bundle(self_fd, &info, argc, argv);

	if (argc < 2)
	{
		print_usage(stderr);
		return EXIT_FAILURE;
	}
	if (strcmp(argv[1], "-h") == 0 || strcmp(argv[1], "--help") == 0)
	{
		print_usage(stdout);
		return EXIT_SUCCESS;
	}
	if (strcmp(argv[1], "--info") == 0)
	{
		close(self_fd);
		return cmd_info(argc - 2, argv + 2);
	}
	return cmd_bundle(self_fd, &self_st, argc - 1, argv + 1);
}
