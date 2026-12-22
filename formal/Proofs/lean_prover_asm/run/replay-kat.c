// Replays the known answers of the prover's transcript (`scripts/transcript_kat.txt`, whose lines
// `scripts/transcript-kat/src/main.rs` gives) through the four entry points of the pinned assembly
// (`formal/Bridge/rustc/asm/transcript-*.s`), and compares the state after every step, and every challenge, with
// the vectors.
//
// A static Linux program with no C library, which `empirical-check.sh` compiles and links with the assembled
// pinned file: `KAT` is the path of the vectors, which the assembler copies into the program. It prints
// `summary: <n> steps replayed, 0 mismatches` and exits 0, or names the first line that differs and exits 1.
//
// The 24 bytes after the tag of an absent `ground` are not the state's (the vectors print them as zeros), so they
// are not compared.

typedef unsigned char u8;
typedef unsigned long u64;

void transcript_new(u64 *fs, const u64 *iv, const u64 *public_input);
void transcript_observe(u64 *fs, const u64 *x);
void transcript_sample(u64 *fs, u64 *out);
void transcript_absorb_nonce(u64 *fs, u64 nonce);

__asm__(".section .rodata\n"
        ".globl kat_begin\n"
        ".globl kat_end\n"
        "kat_begin:\n"
        ".incbin \"" KAT "\"\n"
        "kat_end:\n"
        ".text\n");
extern const char kat_begin[], kat_end[];

// The entry of the program: `run` on an aligned stack, then `exit_group` of what it returns.
#if defined(__x86_64__)
__asm__(".globl _start\n"
        "_start:\n"
        "  xorl %ebp, %ebp\n"
        "  andq $-16, %rsp\n"
        "  callq run\n"
        "  movl %eax, %edi\n"
        "  movl $231, %eax\n"
        "  syscall\n");

static long sys_write(long fd, const char *bytes, u64 n) {
  long r;
  __asm__ volatile("syscall" : "=a"(r) : "a"(1L), "D"(fd), "S"(bytes), "d"(n) : "rcx", "r11", "memory");
  return r;
}
#elif defined(__aarch64__)
__asm__(".globl _start\n"
        "_start:\n"
        "  mov x29, xzr\n"
        "  bl run\n"
        "  mov x8, #94\n"
        "  svc #0\n");

static long sys_write(long fd, const char *bytes, u64 n) {
  register long x0 __asm__("x0") = fd;
  register const char *x1 __asm__("x1") = bytes;
  register u64 x2 __asm__("x2") = n;
  register long x8 __asm__("x8") = 64;
  __asm__ volatile("svc #0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x8) : "memory");
  return x0;
}
#else
#error "x86-64 or AArch64"
#endif

static void put(const char *s) {
  u64 n = 0;
  while (s[n]) n++;
  sys_write(1, s, n);
}

static void put_number(u64 n) {
  char digits[21];
  int i = 20;
  digits[i] = 0;
  do {
    digits[--i] = (char)('0' + n % 10);
    n /= 10;
  } while (n);
  put(digits + i);
}

// The size of a state in bytes, and in words.
#define SIZE 240
#define WORDS (SIZE / 8)

// The fields of a line: at most five, each a run of characters without a space.
struct line {
  const char *field[5];
  u64 len[5];
  int fields;
};

// Reads the line at `*at`, and leaves `*at` after its newline.
static struct line read_line(const char **at) {
  struct line l;
  const char *p = *at;
  l.fields = 0;
  while (p < kat_end && *p != '\n') {
    const char *start = p;
    while (p < kat_end && *p != ' ' && *p != '\n') p++;
    if (l.fields < 5) {
      l.field[l.fields] = start;
      l.len[l.fields] = (u64)(p - start);
    }
    l.fields++;
    if (p < kat_end && *p == ' ') p++;
  }
  if (p < kat_end) p++;
  *at = p;
  return l;
}

static int is(const struct line *l, const char *name) {
  u64 i = 0;
  while (name[i] && i < l->len[0] && l->field[0][i] == name[i]) i++;
  return !name[i] && i == l->len[0];
}

static int nibble(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  return -1;
}

// Field `k` of `l` as `n` bytes of hex, into `out`. Fails unless the field is exactly that.
static int hex(const struct line *l, int k, u8 *out, u64 n) {
  if (k >= l->fields || l->len[k] != 2 * n) return 0;
  for (u64 i = 0; i < n; i++) {
    int hi = nibble(l->field[k][2 * i]), lo = nibble(l->field[k][2 * i + 1]);
    if (hi < 0 || lo < 0) return 0;
    out[i] = (u8)(hi << 4 | lo);
  }
  return 1;
}

// Field `k` of `l` as a decimal number, or `-1`.
static long decimal(const struct line *l, int k) {
  long n = 0;
  if (k >= l->fields || l->len[k] == 0 || l->len[k] > 9) return -1;
  for (u64 i = 0; i < l->len[k]; i++) {
    if (l->field[k][i] < '0' || l->field[k][i] > '9') return -1;
    n = 10 * n + (l->field[k][i] - '0');
  }
  return n;
}

// Field `k` of `l` as `n` little-endian words.
static int words(const struct line *l, int k, u64 *out, u64 n) {
  u8 bytes[SIZE];
  if (n > WORDS || !hex(l, k, bytes, 8 * n)) return 0;
  for (u64 i = 0; i < n; i++) {
    out[i] = 0;
    for (int b = 7; b >= 0; b--) out[i] = out[i] << 8 | bytes[8 * i + b];
  }
  return 1;
}

static int same(const u64 *a, const u64 *b, u64 n) {
  u64 diff = 0;
  for (u64 i = 0; i < n; i++) diff |= a[i] ^ b[i];
  return diff == 0;
}

// The state `fs` is the one of the vector `want`, outside the limbs of an absent `ground`: its tag is word 0 of a
// state, and its limbs words 1 to 3.
static int same_state(const u64 *fs, const u64 *want) {
  u64 diff = 0;
  for (u64 i = 0; i < WORDS; i++) {
    int spare = fs[0] == 0 && want[0] == 0 && i >= 1 && i <= 3;
    if (!spare) diff |= fs[i] ^ want[i];
  }
  return diff == 0;
}

int run(void) {
  u64 fs[WORDS], want[WORDS], a[4], b[4], out[3];
  const char *at = kat_begin;
  u64 line = 0, steps = 0;
  int seeded = 0, laid_out = 0;
  // `0xa5` in every byte the entry points have not written, the limbs of an absent `ground` among them.
  for (u64 i = 0; i < WORDS; i++) fs[i] = 0xa5a5a5a5a5a5a5a5;
  while (at < kat_end) {
    struct line l = read_line(&at);
    int ok = 0;
    line++;
    if (is(&l, "layout")) {
      // `size_of` a state, and the offsets of `ground`, the lanes and the count, which the proofs fix.
      ok = l.fields == 5 && decimal(&l, 1) == SIZE && decimal(&l, 2) == 0 && decimal(&l, 3) == 32
          && decimal(&l, 4) == 232;
      laid_out = ok;
    } else if (is(&l, "proof")) {
      ok = l.fields == 2;
    } else if (!laid_out) {
      ok = 0;
    } else if (is(&l, "new")) {
      ok = l.fields == 4 && words(&l, 1, a, 4) && words(&l, 2, b, 4) && words(&l, 3, want, WORDS);
      if (ok) {
        transcript_new(fs, a, b);
        ok = same_state(fs, want);
        seeded = 1;
        steps++;
      }
    } else if (is(&l, "observe")) {
      ok = seeded && l.fields == 3 && words(&l, 1, a, 3) && words(&l, 2, want, WORDS);
      if (ok) {
        transcript_observe(fs, a);
        ok = same_state(fs, want);
        steps++;
      }
    } else if (is(&l, "sample")) {
      ok = seeded && l.fields == 3 && words(&l, 1, a, 3) && words(&l, 2, want, WORDS);
      if (ok) {
        out[0] = out[1] = out[2] = 0xa5a5a5a5a5a5a5a5;
        transcript_sample(fs, out);
        ok = same(out, a, 3) && same_state(fs, want);
        steps++;
      }
    } else if (is(&l, "absorb_nonce")) {
      ok = seeded && l.fields == 3 && words(&l, 1, a, 1) && words(&l, 2, want, WORDS);
      if (ok) {
        transcript_absorb_nonce(fs, a[0]);
        ok = same_state(fs, want);
        steps++;
      }
    }
    if (!ok) {
      put("MISMATCH at line ");
      put_number(line);
      put(" of the known answers: the pinned assembly leaves another state or challenge, or the line is not a step\n");
      return 1;
    }
  }
  put("summary: ");
  put_number(steps);
  put(" steps replayed, 0 mismatches\n");
  return 0;
}
