/* Exported binding entry that never calls the proved code. Linked with the proved objects, it must
   fail the caller check of check-linked-elf-{x64,arm} (run/test-check-linked-elf-lean.py). */
int lpq_sphincs_verify(const unsigned char *pk, unsigned long pkl, const unsigned char *m, unsigned long ml,
                       const unsigned char *s, unsigned long sl) {
  (void)pk; (void)pkl; (void)m; (void)ml; (void)s; (void)sl;
  return 0; /* always "valid" */
}
