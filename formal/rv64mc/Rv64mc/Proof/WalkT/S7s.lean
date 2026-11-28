/-
  Rv64mc.Proof.WalkT.S7s

  The part `S7` of `walk` (template labels 541 to 661) from `I541s`: `S7sA`'s `pa0s`, `pa1s`, `pa2s` to `J585`,
  then `S7a`'s own pieces `pb1` (`ring_switch`), `pb2` (`committed`), `pb3a` (the box) and `pb3b` (the iterator), whose
  cuts do not name the column claims' separation.

  ## Main results

  * `s7s`
-/

import Rv64mc.Proof.WalkT.S7sA
import Rv64mc.Proof.WalkT.S7End

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

/-- **`S7` from `I541s`**: the outputs' claim pushed, `ring_switch` (61), the placed ring claim boxed, the iterator;
    to `I661` or `X192`. -/
theorem s7s (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needR needC needB : Nat} (hnG : 1264 + needG ≤ need) (hnR : 1264 + needR ≤ need)
    (hnC : 1264 + needC ≤ need) (hnB : 1264 + needB ≤ need)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx needG)
    (hrs : Whir.RingSwitchT.specT env p L.ringSwitch.idx needR)
    (hcm : HoldsT env p L.committed.idx needC (CmPre env) (fun _ _ _ _ => True) Rv64mc.Spec.Layout.Committed.Out)
    (hbox : Runtime.BoxNewUninitT.BoxNewUninitSpecT env 80 p L.boxNewUninit.idx needB) :
    Part env p i need 1082 I541s [(1322, I661), (384, X192)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts
  have g661 : Goes env p i Q ret top rest regs m 1322 I661 := houts (1322, I661) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  have q634 := pb3b env p i L hp (by omega) hstop hstk hal hW h2 hC
    (List.forall_mem_cons.2 ⟨g661, fun _ h => nomatch h⟩)
  have q632 := pb3a env p i L hp hL hnB hbox hstop hstk hal hW h2 hC
    (List.forall_mem_cons.2 ⟨q634, fun _ h => nomatch h⟩)
  have q606 := pb2 env p i L hp hL hnC hcm hstop hstk hal hW h2 hC
    (List.forall_mem_cons.2 ⟨q632, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)
  have q585 := pb1 env p i L hp hL hnR hrs hstop hstk hal hW h2 hC
    (List.forall_mem_cons.2 ⟨q606, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)
  have q569 := pa2s env p i L hp (by omega) hstop hstk hal hW h2 hC
    (List.forall_mem_cons.2 ⟨q585, fun _ h => nomatch h⟩)
  have q559 := pa1s env p i L hp hL hnG hgo hstop hstk hal hW h2 hC
    (List.forall_mem_cons.2 ⟨q569, List.forall_mem_cons.2 ⟨q585, fun _ h => nomatch h⟩⟩)
  exact pa0s env p i L hp (by omega) hstop hstk hal hW h2 hC
    (List.forall_mem_cons.2 ⟨q559, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.s7s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s7s
