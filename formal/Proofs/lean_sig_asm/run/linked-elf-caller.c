/* Exported binding entry that calls both proved wrappers: the positive twin of linked-elf-evil.c
   for the caller check of check-linked-elf-{x64,arm} (run/test-check-linked-elf-lean.py). */
extern unsigned long sphincs_verify_bool(const unsigned char *pk, const unsigned char *m, const unsigned char *s);
extern unsigned long sphincs_verify_checked(const unsigned char *pk, unsigned long pkl, const unsigned char *m,
                                            unsigned long ml, const unsigned char *s, unsigned long sl);

int lpq_sphincs_verify(const unsigned char *pk, unsigned long pkl, const unsigned char *m, unsigned long ml,
                       const unsigned char *s, unsigned long sl) {
  if (sphincs_verify_checked(pk, pkl, m, ml, s, sl) != 0) return 1;
  return sphincs_verify_bool(pk, m, s) == 1 ? 0 : 1;
}
