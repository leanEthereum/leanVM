/-
  Rv64mcFaithful.ProofF.Layout.FormEval

  **`Form::evaluate` meets `FormEvalC`** (wave B1b), over any program holding its template, from the class mask
  `0x8888…` in the static data and `panic_bounds_check`'s `AbortsH` (track T); and at the faithful image
  (`total_image`).

  The run: the prologue (`Entry.pro`: thirteen saves, the arguments and the terms' header spilled, the empty form to
  the epilogue, else the masks stored and the term loop's head with nothing summed); the term loop (`Loop.term_loop`:
  per term the head, the monomial loop with the product block `Mul.mulBlock` per factor, the tail); the epilogue
  (`Parts.epi`). The loops read the terms, the monomials and the column through the entry's memory (`TermsAt`,
  `ColAt`), derived from the precondition by `Entry.termsAt_of` and `Entry.colAt_of`.

  ## Main results

  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Layout.FormEval.Entry
import Rv64mcFaithful.ProofF.Layout.FormEval.Mul
import Rv64mcFaithful.ProofF.Runtime.Panics
import Rv64mc.GenF.Link.Verifier.Layout.Form
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Layout.FormEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Form.Evaluate (Link tmpl)

/-- **`Form::evaluate` meets `FormEvalC`**, with its 336 bytes of frame and `panic_bounds_check`'s below it.

Its loops need the column's length below `2^28`, so that `16 k` does not wrap; the precondition gives it: a nonempty
column's `16 |cols|` bytes (`RdH`) end at most at the stack window's end, `0xc0000000`, or at the heap's end, below
it (`WindowsH`), so no hypothesis states it. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data) {needB : Nat}
    (hn : 0x150 + needB ≤ need) (hB : AbortsH env p L.panicBoundsCheck.idx needB) : FormEvalC env p i need := by
  intro f cols bs Q ret top rest regs m ⟨⟨⟨hra, hsp⟩, hstack, hst, hP, h16⟩, hW⟩ hstop hk
  obtain ⟨hrd, hF, hbs, hcl, hc, he⟩ := hP
  rw [hsp] at hrd hc
  have hsl : env.stackLimit.toNat ≤ top.toNat := by omega
  obtain ⟨ptrT, hptr, hlen, hn64, hTs⟩ := termsAt_of hW hF hbs
  obtain ⟨hcol, hcl28⟩ := colAt_of hW hsl hc he
  have h12 : regs .x12 = BitVec.ofNat 64 cols.length := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hcl, Nat.mod_eq_of_lt (regs .x12).isLt]
  have hX : ∀ r M, HX env f cols top regs m r M → At p i Q ret top rest 1624 r M := fun r M h =>
    epi hp hra hsp hW (by omega) h16 hk h
  exact pro hp hL hd hW (by omega) h16 hsp hst hptr hlen hn64
    (hrd.rd hW hsl (o := 8) (by omega) (by omega)).2 (hrd.rd hW hsl (o := 16) (by omega) (by omega)).2
    (fun r M hH => term_loop hp hL hB (mulBlock hp) hW (by omega) h16 hstop hTs hn64 hcol h12 hcl28 hX _ 0 r M rfl hH)
    hX

open MachineChecked.RiscV.Lift in
/-- **`Form::evaluate` of the faithful image meets `FormEvalC`**, for every `need` at least its 336 bytes, from the
class mask at its static address. -/
theorem total_image (env : EnvH) {need : Nat} (hn : GenF.Needs.Verifier.Layout.Form.Evaluate ≤ need)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) :
    FormEvalC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Form.Evaluate need :=
  total GenF.Verifier.Layout.Form.Evaluate.tmpl_eq GenF.Verifier.Layout.Form.Evaluate.wf hd
    (needB := GenF.Needs.Core.Panicking.PanicBoundsCheck)
    (by unfold GenF.Needs.Verifier.Layout.Form.Evaluate at hn; unfold GenF.Needs.Core.Panicking.PanicBoundsCheck; omega)
    (Runtime.Panics.panicBoundsCheck_image env _)

end Rv64mc.ProofF.Layout.FormEval

/-- info: 'Rv64mc.ProofF.Layout.FormEval.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FormEval.total

/-- info: 'Rv64mc.ProofF.Layout.FormEval.total_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.FormEval.total_image
