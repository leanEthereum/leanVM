/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.NovelEvalImage

  **`novel_eval` of the faithful image meets `NovelEvalC`** (`total_image`), on the image's allocator, from the word
  of static data the code loads its class mask from; `allocate_first_fit`, `deallocate`, `do_reserve_and_handle`,
  `memcpy`, `clmul`, `panic_fmt` and `halt` are the image's.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.NovelEval
import Rv64mcFaithful.ProofF.Whir.NovelEval.P1
import Rv64mcFaithful.ProofF.Whir.NovelEval.P2
import Rv64mcFaithful.ProofF.Whir.NovelEval.P3
import Rv64mcFaithful.ProofF.Whir.NovelEval.P4
import Rv64mcFaithful.ProofF.Whir.NovelEval.P5
import Rv64mcFaithful.ProofF.Whir.NovelEval.P6
import Rv64mcFaithful.ProofF.Whir.NovelEval.P7
import Rv64mcFaithful.ProofF.Whir.NovelEval.P8
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.Field.Clmul
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Verifier.Whir
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Heap

/-- **`novel_eval` of the faithful image meets `NovelEvalC`**, at every stack of at least its frame's `0x1c0` bytes
above `do_reserve_and_handle`'s 224 (the deepest callee's), so at `GenF.Needs.Verifier.Whir.NovelEval`. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (hdat : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat} (hn : 0x1c0 + 224 ≤ need) :
    NovelEvalC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.NovelEval need := by
  have htop : env.alloc.top % 8 = 0 := by rw [hae]; rfl
  obtain ⟨haff, hde, -, -, hg⟩ := Mem.Closure.alloc_image_c env htop
  exact total p1_proof p2_proof p3_proof p4_proof p5_proof p6_proof p7_proof p8_proof
    GenF.Verifier.Whir.NovelEval.tmpl_eq GenF.Verifier.Whir.NovelEval.wf hae rfl hdat haff
    (Mem.Closure.memcpy_image env (by omega)) (hde 224 (by omega)) (hg 224 le_rfl).2.2.2.2.2.2.2.2
    (Field.Clmul.total_image env hdat (by omega)) (Alloc.Halt.panic_fmt_image env 224) (Alloc.Halt.halt_image env) hn

/-- The theorem applies at the generated need. -/
example {env : EnvH} (hae : env.alloc = AllocEnv.image) (hdat : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) :
    NovelEvalC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.NovelEval GenF.Needs.Verifier.Whir.NovelEval :=
  total_image hae hdat (by decide)

end Rv64mc.ProofF.Whir.NovelEval

/-- info: 'Rv64mc.ProofF.Whir.NovelEval.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.NovelEval.total_image
