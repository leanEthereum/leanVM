module

public import X86.Pilot.TransposeBytesWalks

/-! # `transpose_bytes`: half 1's strides -/

namespace X86.Pilot.TransposeBytes

open X86.Sym X86.Code.F.X86_transpose_bytes_83be3869

@[expose] public section

theorem wT1_ok : segOk (run code jumps [] 80 (SM (ks64 (ksT 1)))) 47 1120 2656 512
    (ksT 1) (mid 1) (pre47 1) = true := by decide +kernel

/-- The strides' bytes in three parts, each its own kernel check. -/
theorem wT1_w0 : wPart (run code jumps [] 80 (SM (ks64 (ksT 1)))) (pre80 1) (mid 1) 0 2656 = true := by
  decide +kernel
theorem wT1_w1 : wPart (run code jumps [] 80 (SM (ks64 (ksT 1)))) (pre80 1) (mid 1) 2656 2912 = true := by
  decide +kernel
theorem wT1_w2 : wPart (run code jumps [] 80 (SM (ks64 (ksT 1)))) (pre80 1) (mid 1) 2912 4224 = true := by
  decide +kernel

theorem wT1_w : wPart (run code jumps [] 80 (SM (ks64 (ksT 1)))) (pre80 1) (mid 1) 0 4224 = true :=
  wPart_split (wPart_split wT1_w0 wT1_w1 (by decide) (by decide)) wT1_w2 (by decide) (by decide)

end

end X86.Pilot.TransposeBytes
