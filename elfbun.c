#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;

static const unsigned char FOOTER_MAGIC[8] = {'E', 'L', 'F', 'B', 'U', 'N', '0', '3'};
static const unsigned char ELF_MAGIC[4] = {0x7f, 'E', 'L', 'F'};

#define FOOTER_SIZE     40
#define MAX_META_SIZE   4096
#define MAX_SCRIPT_NAME 200

typedef struct
{
	uint64_t stub_size;
	uint64_t script_size;
	uint64_t bin_size;
	uint32_t meta_size;
	uint32_t flags;
	off_t script_off;
	off_t bin_off;
	char meta[MAX_META_SIZE];
	const char *script_name;
	const char *interp;
} bundle_info_t;

static volatile sig_atomic_t g_child_pid = -1;
static volatile sig_atomic_t g_has_tmp_output = 0;
static char *volatile g_tmp_output = NULL;

static void cleanup_tmp_output(void)
{
	if (g_has_tmp_output && g_tmp_output)
	{
		unlink(g_tmp_output);
		g_has_tmp_output = 0;
	}
}

static __attribute__((noreturn)) void die_errno(const char *msg)
{
	perror(msg);
	cleanup_tmp_output();
	exit(EXIT_FAILURE);
}

static __attribute__((noreturn)) void die_msg(const char *msg)
{
	fprintf(stderr, "elfbun: %s\n", msg);
	cleanup_tmp_output();
	exit(EXIT_FAILURE);
}

static void pack_sig_handler(int sig)
{
	/* Registered with SA_RESETHAND; only async-signal-safe calls here */
	if (g_has_tmp_output && g_tmp_output)
		unlink(g_tmp_output);
	raise(sig);
}

static void forward_signal(int sig, siginfo_t *info, void *ucontext)
{
	(void)ucontext;
	/* Kernel-generated tty signals already reach the foreground process group */
	if (info && info->si_code == SI_KERNEL)
		return;
	pid_t pid = (pid_t)g_child_pid;
	if (pid > 0)
		kill(pid, sig);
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

static ssize_t pread_all(int fd, void *buf, size_t n, off_t off)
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
			return -1;
		}
		if (nr == 0)
			return -1;
		done += (size_t)nr;
	}
	return (ssize_t)done;
}

static void write_all(int fd, const void *buf, size_t n)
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
			die_errno("write");
		}
		if (nw == 0)
			die_msg("short write: returned 0");
		done += (size_t)nw;
	}
}

static void copy_range(int src_fd, off_t src_off, uint64_t len, int dst_fd)
{
	static unsigned char buf[64 * 1024];
	off_t cur = src_off;
	uint64_t left = len;
	while (left > 0)
	{
		size_t chunk = left < sizeof(buf) ? (size_t)left : sizeof(buf);
		if (pread_all(src_fd, buf, chunk, cur) == -1)
			die_errno("pread payload");
		write_all(dst_fd, buf, chunk);
		cur += (off_t)chunk;
		left -= chunk;
	}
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
 *   1 = valid ELFBUN03 bundle parsed into *info
 *   0 = no bundle footer found (bare elfbun binary)
 *  -1 = I/O error or corrupt bundle with intact magic (*err_out set)
 */
static int try_read_footer(int fd, off_t file_size, bundle_info_t *info, const char **err_out)
{
	if (file_size < FOOTER_SIZE)
		return 0;

	unsigned char footer[FOOTER_SIZE];
	if (pread_all(fd, footer, FOOTER_SIZE, file_size - FOOTER_SIZE) == -1)
	{
		*err_out = "failed to read bundle footer";
		return -1;
	}
	if (memcmp(footer, FOOTER_MAGIC, sizeof(FOOTER_MAGIC)) != 0)
		return 0;

	uint64_t script_size = read_le64(footer + 8);
	uint64_t bin_size = read_le64(footer + 16);
	uint32_t meta_size = read_le32(footer + 24);
	uint32_t flags = read_le32(footer + 28);

	if (flags != 0)
	{
		*err_out = "unsupported bundle flags";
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

	off_t meta_off = (off_t)payload_end;
	if (pread_all(fd, info->meta, meta_size, meta_off) == -1)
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
	info->flags = flags;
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
	unsigned int flags = MFD_CLOEXEC;
#ifdef MFD_ALLOW_SEALING
	flags |= MFD_ALLOW_SEALING;
#endif
#ifdef MFD_EXEC
	flags |= MFD_EXEC;
#endif

	int rw_fd = memfd_create(name, flags);
#ifdef MFD_EXEC
	/* Fall back on pre-6.3 kernels that do not know MFD_EXEC */
	if (rw_fd == -1 && errno == EINVAL)
	{
		flags &= ~MFD_EXEC;
		rw_fd = memfd_create(name, flags);
	}
#endif
	if (rw_fd == -1)
		die_errno("memfd_create");

	copy_range(src_fd, src_off, len, rw_fd);

	if (fchmod(rw_fd, 0500) == -1)
		die_errno("fchmod memfd");

#if defined(F_ADD_SEALS) && defined(MFD_ALLOW_SEALING)
	int seals = F_SEAL_SEAL | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE;
	if (fcntl(rw_fd, F_ADD_SEALS, seals) == -1 && errno != EINVAL && errno != EPERM)
		die_errno("fcntl F_ADD_SEALS");
#endif

	/*
	 * Re-open read-only and close the original O_RDWR fd so execve on
	 * /proc/<stub_pid>/fd/<n> never fails with ETXTBSY.
	 */
	char self_fd_path[64];
	snprintf(self_fd_path, sizeof(self_fd_path), "/proc/self/fd/%d", rw_fd);
	int ro_fd = open(self_fd_path, O_RDONLY | O_CLOEXEC);
	if (ro_fd == -1)
		die_errno("reopen memfd O_RDONLY");
	if (close(rw_fd) == -1)
		die_errno("close rw memfd");

	return ro_fd;
}

static __attribute__((noreturn)) void exec_script(
	char *script_path,
	const char *script_name,
	const char *interp,
	bool has_shebang,
	int orig_argc,
	char *orig_argv[])
{
	char **new_argv = calloc((size_t)orig_argc + 2, sizeof(char *));
	if (!new_argv)
	{
		perror("calloc");
		fflush(stderr);
		_exit(127);
	}

	if (interp[0] != '\0')
	{
		new_argv[0] = (char *)interp;
		new_argv[1] = script_path;
		for (int i = 1; i < orig_argc; i++)
			new_argv[1 + i] = orig_argv[i];
		new_argv[1 + orig_argc] = NULL;
		execvp(interp, new_argv);
		perror("execvp interpreter");
		fflush(stderr);
		_exit(127);
	}

	if (has_shebang)
	{
		new_argv[0] = script_path;
		for (int i = 1; i < orig_argc; i++)
			new_argv[i] = orig_argv[i];
		new_argv[orig_argc] = NULL;
		execve(script_path, new_argv, environ);
		if (errno != ENOEXEC)
		{
			perror("execve script");
			fflush(stderr);
			_exit(127);
		}
	}

	char fallback[32];
	if (!infer_interp(script_name, fallback, sizeof(fallback)))
	{
		fprintf(stderr, "elfbun: no shebang, interpreter, or known extension for '%s'\n", script_name);
		fflush(stderr);
		_exit(127);
	}

	new_argv[0] = fallback;
	new_argv[1] = script_path;
	for (int i = 1; i < orig_argc; i++)
		new_argv[1 + i] = orig_argv[i];
	new_argv[1 + orig_argc] = NULL;
	execvp(fallback, new_argv);
	perror("execvp fallback interpreter");
	fflush(stderr);
	_exit(127);
}

static int run_bundle(int self_fd, const bundle_info_t *info, int argc, char *argv[])
{
	unsigned char prefix[2];
	bool has_shebang = (info->script_size >= 2 &&
		pread_all(self_fd, prefix, sizeof(prefix), info->script_off) == 2 &&
		prefix[0] == '#' && prefix[1] == '!');

	/* Capture parent PID before fork() so descendants reference stub's fd table */
	pid_t parent_pid = getpid();

	int script_ro_fd = create_sealed_memfd_ro(
		info->script_name, self_fd, info->script_off, info->script_size);
	char script_proc_path[64];
	snprintf(script_proc_path, sizeof(script_proc_path), "/proc/%ld/fd/%d", (long)parent_pid, script_ro_fd);

	int bin_ro_fd = -1;
	if (info->bin_size > 0)
	{
		bin_ro_fd = create_sealed_memfd_ro("bundled_app", self_fd, info->bin_off, info->bin_size);
		char app_proc_path[64];
		snprintf(app_proc_path, sizeof(app_proc_path), "/proc/%ld/fd/%d", (long)parent_pid, bin_ro_fd);
		if (setenv("APP_BIN", app_proc_path, 1) == -1)
			die_errno("setenv APP_BIN");
	}
	else
	{
		unsetenv("APP_BIN");
	}

	close(self_fd);

	if (setenv("SELF_EXE", argv[0], 1) == -1 ||
		setenv("SELF_NAME", info->script_name, 1) == -1 ||
		setenv("SELF_SCRIPT", script_proc_path, 1) == -1)
		die_errno("setenv SELF_*");

	int fwd_sigs[] = {SIGINT, SIGTERM, SIGHUP, SIGQUIT, SIGUSR1, SIGUSR2};
	sigset_t block_set, old_set;
	sigemptyset(&block_set);
	for (size_t i = 0; i < sizeof(fwd_sigs) / sizeof(fwd_sigs[0]); i++)
		sigaddset(&block_set, fwd_sigs[i]);

	if (sigprocmask(SIG_BLOCK, &block_set, &old_set) == -1)
		die_errno("sigprocmask");

	struct sigaction sa;
	memset(&sa, 0, sizeof(sa));
	sa.sa_sigaction = forward_signal;
	sa.sa_flags = SA_SIGINFO | SA_RESTART;
	sigemptyset(&sa.sa_mask);
	for (size_t i = 0; i < sizeof(fwd_sigs) / sizeof(fwd_sigs[0]); i++)
		sigaction(fwd_sigs[i], &sa, NULL);

	pid_t pid = fork();
	if (pid == -1)
	{
		sigprocmask(SIG_SETMASK, &old_set, NULL);
		die_errno("fork");
	}
	if (pid == 0)
	{
		for (size_t i = 0; i < sizeof(fwd_sigs) / sizeof(fwd_sigs[0]); i++)
			signal(fwd_sigs[i], SIG_DFL);
		sigprocmask(SIG_SETMASK, &old_set, NULL);
		exec_script(script_proc_path, info->script_name, info->interp, has_shebang, argc, argv);
	}

	g_child_pid = pid;
	sigprocmask(SIG_SETMASK, &old_set, NULL);

	int status = 0;
	while (waitpid(pid, &status, 0) == -1)
	{
		if (errno != EINTR)
		{
			perror("waitpid");
			close(script_ro_fd);
			if (bin_ro_fd != -1)
				close(bin_ro_fd);
			return EXIT_FAILURE;
		}
	}

	close(script_ro_fd);
	if (bin_ro_fd != -1)
		close(bin_ro_fd);

	if (WIFEXITED(status))
		return WEXITSTATUS(status);
	if (WIFSIGNALED(status))
	{
		int sig = WTERMSIG(status);
		signal(sig, SIG_DFL);
		raise(sig);
		return 128 + sig;
	}
	return EXIT_FAILURE;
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
	size_t meta_size = name_len + 1 + interp_len + 1;
	if (meta_size > MAX_META_SIZE)
		die_msg("meta block exceeds maximum size");

	struct stat script_st;
	int script_fd = open_regular_input(script_path, "open --script", &script_st);

	int app_fd = -1;
	struct stat app_st;
	memset(&app_st, 0, sizeof(app_st));
	if (app_path)
	{
		app_fd = open_regular_input(app_path, "open --app", &app_st);
		unsigned char magic[4];
		if (pread_all(app_fd, magic, sizeof(magic), 0) != 4 ||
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

	const char *slash = strrchr(out_path, '/');
	const char *dir = ".";
	size_t dir_len = 1;
	if (slash)
	{
		if (slash == out_path)
		{
			dir = "/";
			dir_len = 1;
		}
		else
		{
			dir = out_path;
			dir_len = (size_t)(slash - out_path);
		}
	}

	static const char tmpl[] = ".elfbun-pack.XXXXXX";
	bool need_sep = (dir[dir_len - 1] != '/');
	size_t tmp_len = dir_len + (need_sep ? 1 : 0) + sizeof(tmpl);
	char *tmp_path = malloc(tmp_len);
	if (!tmp_path)
		die_errno("malloc");
	memcpy(tmp_path, dir, dir_len);
	size_t pos = dir_len;
	if (need_sep)
		tmp_path[pos++] = '/';
	memcpy(tmp_path + pos, tmpl, sizeof(tmpl));

	struct sigaction sa;
	memset(&sa, 0, sizeof(sa));
	sa.sa_handler = pack_sig_handler;
	sa.sa_flags = SA_RESETHAND;
	sigemptyset(&sa.sa_mask);
	sigaction(SIGINT, &sa, NULL);
	sigaction(SIGTERM, &sa, NULL);

	int out_fd = mkstemp(tmp_path);
	if (out_fd == -1)
		die_errno("mkstemp");
	g_tmp_output = tmp_path;
	g_has_tmp_output = 1;

	/* Clone bare elfbun itself as the leading stub */
	copy_range(self_fd, 0, (uint64_t)self_st->st_size, out_fd);
	copy_range(script_fd, 0, (uint64_t)script_st.st_size, out_fd);
	if (app_fd != -1)
		copy_range(app_fd, 0, (uint64_t)app_st.st_size, out_fd);

	write_all(out_fd, script_name, name_len + 1);
	write_all(out_fd, interp, interp_len + 1);

	unsigned char footer[FOOTER_SIZE];
	memset(footer, 0, sizeof(footer));
	memcpy(footer, FOOTER_MAGIC, sizeof(FOOTER_MAGIC));
	write_le64(footer + 8, (uint64_t)script_st.st_size);
	write_le64(footer + 16, app_fd != -1 ? (uint64_t)app_st.st_size : 0);
	write_le32(footer + 24, (uint32_t)meta_size);
	write_le32(footer + 28, 0);
	write_le64(footer + 32, 0);
	write_all(out_fd, footer, sizeof(footer));

	if (fchmod(out_fd, 0755) == -1)
		die_errno("fchmod output");
	if (close(out_fd) == -1)
		die_errno("close output");

	if (rename(tmp_path, out_path) == -1)
		die_errno("rename output");
	g_has_tmp_output = 0;

	close(script_fd);
	if (app_fd != -1)
		close(app_fd);
	close(self_fd);
	free(tmp_path);

	printf("Packed %s (stub=%lldB, script=%s %lldB, app=%lldB)\n",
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
		fprintf(stderr, "elfbun: '%s' is not an ELFBUN03 bundle\n", argv[0]);
		return EXIT_FAILURE;
	}

	printf("Bundle:  %s\n", argv[0]);
	printf("Stub:    %llu bytes\n", (unsigned long long)info.stub_size);
	printf("Script:  %s (%llu bytes)\n", info.script_name, (unsigned long long)info.script_size);
	printf("App:     %llu bytes\n", (unsigned long long)info.bin_size);
	printf("Interp:  %s\n", info.interp[0] ? info.interp : "(auto: shebang/extension)");
	printf("Flags:   0x%x\n", info.flags);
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
		return run_bundle(self_fd, &info, argc, argv);

	/* No bundle footer present: bundle directly or inspect with --info */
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




