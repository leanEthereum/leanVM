module

public import X86.Pilot.TransposeBytesWalks

/-! # `transpose_bytes`: half 0's strides -/

namespace X86.Pilot.TransposeBytes

open X86.Sym X86.Code.F.X86_transpose_bytes_83be3869

@[expose] public section

theorem wT0_ok : segOk (run code jumps [] 80 (SM (ks64 (ksT 0)))) 47 608 2656 512
    (ksT 0) (mid 0) (pre47 0) = true := by decide +kernel

/-- The strides' bytes in three parts, each its own kernel check. -/
theorem wT0_w0 : wPart (run code jumps [] 80 (SM (ks64 (ksT 0)))) (pre80 0) (mid 0) 0 2656 = true := by
  decide +kernel
theorem wT0_w1 : wPart (run code jumps [] 80 (SM (ks64 (ksT 0)))) (pre80 0) (mid 0) 2656 2912 = true := by
  decide +kernel
theorem wT0_w2 : wPart (run code jumps [] 80 (SM (ks64 (ksT 0)))) (pre80 0) (mid 0) 2912 4224 = true := by
  decide +kernel

theorem wT0_w : wPart (run code jumps [] 80 (SM (ks64 (ksT 0)))) (pre80 0) (mid 0) 0 4224 = true :=
  wPart_split (wPart_split wT0_w0 wT0_w1 (by decide) (by decide)) wT0_w2 (by decide) (by decide)

end

end X86.Pilot.TransposeBytes
