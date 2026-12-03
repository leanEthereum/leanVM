/-
  Rv64mcFaithful.ProofF.Layout.Frame.Tables

  **`tables` is an instance of the frame kit**: its entry as a `Frame.Ent` (`Ent.g`), its frame's layout `lay`
  (`0x600` bytes, scratch slots `[0x18, 0x598)`, `Km` the saves and `sret`'s slot at `sp + 0x10`, `Kr` trivial), its
  `Base` as `BaseG lay` (`base_iff`, by unfolding) and its `Ok` as the kit's `Ctx` (`Ok.ctx`). `col_callG` and
  `addScaled_callG` restate `Tables/Call.lean`'s `col_call` and `Tables/CallAS.lean`'s `addScaled_call` exactly and
  prove them from the generic lemmas: the kit serves `tables`' parts too. `tables`' own proofs are left as they are.

  ## Main definitions

  * `Ent.g`, `lay`

  ## Main results

  * `base_iff`, `Ok.ctx`, `col_callG`, `addScaled_callG`
-/

import Rv64mcFaithful.ProofF.Layout.Frame.Alloc

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Layout.Frame (BaseG Ctx)

/-- `tables`' entry as the kit's, its frame's base `sp`. -/
def Ent.g (V : Ent) : Frame.Ent := ⟨V.env, V.p, V.i, V.Q, V.ret, V.top, V.rest, V.R0, V.m0, V.live, V.τ, V.sp⟩

/-- **`tables`' frame**: `0x600` bytes, the scratch slots `[0x18, 0x598)`, the saves and `sret`'s slot. -/
abbrev lay : Frame.Lay :=
  ⟨0x600, 0x18, 0x598, fun sp R0 M => Saved sp R0 M ∧ M.getMem (sl sp 0x10) = R0 .x10, fun _ _ => True⟩

theorem base_iff {env : EnvH} {sp : Word} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {τ D : Nat}
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} :
    Base env sp R0 m0 live τ D B r M g lv ↔ BaseG lay env sp R0 m0 live τ D B r M g lv :=
  ⟨fun h => ⟨h.hsp, ⟨h.saved, h.sret⟩, trivial, h.heap, h.frame, h.static, h.code⟩,
    fun h => ⟨h.hsp, h.km.1, h.km.2, h.heap, h.frame, h.static, h.code⟩⟩

variable {V : Ent} {L : Link} {need : Nat}

/-- **`Ok` gives the kit's run facts.** -/
theorem Ok.ctx (hO : Ok V L need) : Ctx lay V.g need (tmpl L) where
  hp := hO.fx.hp
  hae := hO.fx.hae
  top := sp_add V
  spN := hO.fr.1
  stk := by have := hO.fx.stk; rw [sp_add] at this; exact this
  fsn := by have := hO.fx.needLe; simp only [GenF.Needs.Verifier.Layout.Tables] at this; show 0x600 ≤ need; omega
  fs16 := by decide
  al := by have := hO.fx.al; rw [sp_add] at this; exact this
  win := hO.pre.2
  hheap := hO.fx.hheap
  lohi := by decide
  hifs := by decide
  km := fun M M' h ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hsr⟩ =>
    ⟨⟨(h _ (by decide) (by decide)).trans s1, (h _ (by decide) (by decide)).trans s2,
      (h _ (by decide) (by decide)).trans s3, (h _ (by decide) (by decide)).trans s4,
      (h _ (by decide) (by decide)).trans s5, (h _ (by decide) (by decide)).trans s6,
      (h _ (by decide) (by decide)).trans s7, (h _ (by decide) (by decide)).trans s8,
      (h _ (by decide) (by decide)).trans s9, (h _ (by decide) (by decide)).trans s10,
      (h _ (by decide) (by decide)).trans s11, (h _ (by decide) (by decide)).trans s12,
      (h _ (by decide) (by decide)).trans s13⟩, (h _ (by decide) (by decide)).trans hsr⟩
  kr := fun _ _ _ _ => trivial

/-- **`Tables/Call.lean`'s `col_call`, from the kit.** -/
theorem col_callG (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.col.idx) {o : Nat}
    (ho1 : 0x18 ≤ o) (ho2 : o + 24 ≤ 0x598) (ho8 : o % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (hk : ∀ r' M' g' lv' bc, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + colP) (B ++ bc) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (colRust (r .x11).toNat (r .x12).toNat) bc → AbiRegs V.sp r r' →
      KpO V lv o 24 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.callees.col
  exact Frame.col_call hO.ctx hCC hn hP hS (base_iff.1 hB) hi hc ho1 ho2 ho8 h10
    fun r' M' g' lv' bc h1 h3 h4 h5 => hk r' M' g' lv' bc (base_iff.2 h1) h3 h4 h5

/-- **`Tables/CallAS.lean`'s `addScaled_call`, from the kit.** -/
theorem addScaled_callG (hO : Ok V L need) {f g : Form} {t : List Nat × LeanVM.Parameters.E} {lf deg : Nat}
    (hlf : f.terms.length = lf) (hg : g.terms = [t]) (hd : t.1.length = deg) {D P : Nat}
    (hP : D + asP lf deg ≤ P) (hS : Stops V P) {Bo bs gbs : List Hole} {r : Reg → Word} {M : MachineState}
    {gh : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (Bo ++ bs) r M gh lv) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.addScaled.idx) {o o2 : Nat} (ho1 : 0x18 ≤ o) (ho2 : o + 24 ≤ 0x598)
    (ho8 : o % 8 = 0) (hq2 : o2 + 24 ≤ 0x600) (hq8 : o2 % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (h11 : r .x11 = sl V.sp o2) (h12 : r .x12 = 1#64) (h13 : r .x13 = 0#64) (hF : FormAtH M (sl V.sp o) f bs)
    (hG : FormAtH M (sl V.sp o2) g gbs) (hgb : ∀ b ∈ gbs, b ∈ Bo)
    (hk : ∀ r' M' g' lv' bufs, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + asP lf deg) (Bo ++ bufs) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (addRust f g) bufs → AbiRegs V.sp r r' → KpO V Bo o 24 M M' →
      At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.callees.addScaled
  exact Frame.addScaled_call hO.ctx hCC hn hlf hg hd hP hS (base_iff.1 hB) hi hc ho1 ho2 ho8 hq2 hq8 h10 h11 h12
    h13 hF hG hgb fun r' M' g' lv' bufs h1 h3 h4 h5 => hk r' M' g' lv' bufs (base_iff.2 h1) h3 h4 h5

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.col_callG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.col_callG

/-- info: 'Rv64mc.ProofF.Layout.Tables.addScaled_callG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.addScaled_callG
