module

public import X86.Pilot.TransposeBytesWalks

/-! # `transpose_bytes`: the gathers and the staging -/

namespace X86.Pilot.TransposeBytes

open X86.Sym X86.Code.F.X86_transpose_bytes_83be3869

@[expose] public section

theorem wD_ok : segOk (run code jumps [] 35 (SM (ks64 [(.r14, .ptr 0 96)]))) 80 2656 96 512
    (ksT 0) (un rowsM (gathM 96 0)) (pre80 0) = true := by decide +kernel
theorem wD_w : wPart (run code jumps [] 35 (SM (ks64 [(.r14, .ptr 0 96)]))) rowsM (un rowsM (gathM 96 0)) 0 4224 =
    true := by decide +kernel

theorem wK_ok : segOk (run code jumps [] 47 (SM (ks64 (ksT 0)))) 80 2656 96 512
    (ksT 1) (un (colM 608 0) (gathM 96 1)) (pre80 1) = true := by decide +kernel
theorem wK_w : wPart (run code jumps [] 47 (SM (ks64 (ksT 0)))) (pre47 0) (un (colM 608 0) (gathM 96 1)) 0 4224 =
    true := by decide +kernel

theorem wF_ok : fOk (run code jumps [] 47 (SM (ks64 (ksT 1)))) = true := by decide +kernel
theorem wF_w : wPart (run code jumps [] 47 (SM (ks64 (ksT 1)))) (pre47 1) stageM 0 4224 = true := by decide +kernel

end

end X86.Pilot.TransposeBytes
