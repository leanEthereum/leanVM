/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.NoneE

  **The end of the `None` round** (labels 308 to 332): the head's 32 bytes freed (`ne_head`, to the cut `N317`), the
  tail's buffer freed, none for capacity `0` (`ne_tail`, to `N327`), then `s4 = 1`, `s2 = -1` and the grind's
  numerator `count - 1`, to `Gd0` at label 212 or `Gd` at 333 (`ne_exit`).

  ## Main definitions

  * `N317`: the head freed; `N327`: the tail freed

  ## Main results

  * `ly_free`, `poly_free`, `ne_head`, `ne_tail`, `numer_bv`, `ne_exit`
  * `none_ok`: part 3, from `HdN` to `Gd0`, `Gd`, `Er` or the stops
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.NoneD

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-- **`Ly` through a free** writing a step's set of the blocks `lv` still in use after it, with the ghost after
it (`ly_sw` takes the ghost before the call, whose blocks include the freed one). -/
theorem ly_free (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {lv : List Hole}
    {M M' : MachineState} (hf : FrameW (fun y => StepW X.env lv X.sp y) M M') {g : LHeap}
    (hg : GhostOk X.env.alloc g lv) (hl : ∀ b ∈ X.live, b ∈ lv) {k : Nat} {pt : List E} {c : E}
    {tk : Model.TState} {Q : Word} (hQ : X.pb Q ∈ lv) {r r' : Reg → Word} (h : Ly X k pt c tk Q r M)
    (hst : X.env.Static M') (hc : M'.code = M.code) (hR : Rgy X k r') (r2 : r' .x2 = X.sp) :
    Ly X k pt c tk Q r' M' := by
  have hf' : FrameW (SW X lv 0xa0 0xa0) M M' := hf.mono fun y h => .inl h
  obtain ⟨F, hE, hX, -, hk, hAc, h60, h90, h88, hlen, hel, hin, hnl⟩ := h
  refine ⟨Fr.sw O C hf' (by decide) F hl hst hc r2, Eqs.sw O hf' (by decide) F hg hl hE,
    Fx.sw O C hf' (by decide) hX, hR, hk, hAc, (slot_sw' O C hf' (by decide) (by decide)).trans h60,
    (slot_sw' O C hf' (by decide) (by decide)).trans h90, (slot_sw' O C hf' (by decide) (by decide)).trans h88,
    hlen, fun i hi => ?_, hin, hnl⟩
  have hbk := hg.2.2.1.block _ hQ
  rw [hg.1, hg.2.1] at hbk
  simp only [Ctx.pb, Hole.stop] at hbk
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hal := le_alignSize (GenF.Layouts.E.byteSize * X.n)
  simp only [GenF.Layouts.E.byteSize] at hal hbk
  have hx : (Q + BitVec.ofNat 64 (16 * i)).toNat = Q.toNat + 16 * i := toNat_add_ofNat (by omega)
  refine EAtH.keep (fun y h1 h2 => blk_sw' O C hf' hg hl hQ hnl ?_ ?_) (hel i hi) (by omega)
  · simp only [Ctx.pb]; omega
  · simp only [Ctx.pb, GenF.Layouts.E.byteSize]; omega

/-- **The head freed** (label 317): the tail's buffer `bt` (capacity in `s2`, pointer in `s7`) and the
polynomial's blocks `bp` in use besides the point's and the entry's. -/
def N317 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q c0 t1 tail t2 bt cap bp, Ly X k pt c tk Q r M ∧
    (∃ h, AllocAt X.env.alloc M h (bt ++ (bp ++ X.pb Q :: X.live)) ∧ (∀ b ∈ bp, b ∉ X.pb Q :: X.live) ∧
      ∀ b ∈ X.pb Q :: X.live, b.stop ≤ X.τ + X.D) ∧
    Tr X t2 M ∧ M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧ X.e k = none ∧
    Model.TM.nextScalar.run tk = some (c0, t1) ∧ (Model.TM.nextScalars X.cs2).run t1 = some (tail, t2) ∧
    Poly X ([c0, c + Model.sumRust tail] ++ tail) bp M ∧
    r .x18 = BitVec.ofNat 64 cap ∧ BufH (r .x23) (16 * cap) bt ∧ cap < 2 ^ 64

/-- `Poly` through a free writing a step's set of the blocks `lv` still in use, `bp` among them. -/
theorem poly_free (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {lv : List Hole}
    {M M' : MachineState} (hf : FrameW (fun y => StepW X.env lv X.sp y) M M') {g : LHeap}
    (hg : GhostOk X.env.alloc g lv) (hl : ∀ b ∈ X.live, b ∈ lv) {bp : List Hole} (hbp : ∀ b ∈ bp, b ∈ lv)
    (hbl : ∀ b ∈ bp, b ∉ X.live) {poly : List E} (h : Poly X poly bp M) : Poly X poly bp M' := by
  have hf' : FrameW (SW X lv 0xa0 0xa0) M M' := hf.mono fun y h => .inl h
  refine EVecAtH.keep h hf' ?_ fun b hb x h1 h2 => blk_sw O C hg hl (hbp b hb) (hbl b hb) h1 h2
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]
  rw [at_add, at_add, at_add]
  exact ⟨slot_sw O C (by decide) (.inr (by decide)), slot_sw O C (by decide) (.inr (by decide)),
    slot_sw O C (by decide) (.inr (by decide))⟩

set_option rv_sym.heap true in
/-- **The head freed** (labels 308 to 316): `deallocate(head, 8, 32)`, `used` lowered; to `N317`. -/
theorem ne_head {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {needF : Nat}
    (hDe : DeallocSpecTC X.env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hN : ∀ R M, N317 X k R M → At X p i Q rest 634 R M)
    {R : Reg → Word} {M : MachineState} (h : N308 X k R M) : At X p i Q rest 616 R M := by
  obtain ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap, bp, hLy, ⟨g, hA, hfr, hold, hhi⟩, T, s70, he, hns, hns2, hPo,
    x18, hB, hcap⟩ := h
  have F := hLy.1
  obtain ⟨r19, r21, r22, r24, r26, r27⟩ := hLy.2.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hng := O.need_ge
  simp only [GenF.Needs.Verifier.Transcript.Sumcheck] at hng
  have hae := O.alloc
  have hAd : allocA.toNat = X.env.alloc.heap := by rw [hae]; rfl
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  set hb : Hole := ⟨(R .x20).toNat, alignSize 32⟩ with hbdef
  have hpm : ((bp ++ hb :: bt) ++ X.pb Qp :: X.live).Perm (hb :: (bt ++ (bp ++ X.pb Qp :: X.live))) := by
    rw [List.append_assoc, List.cons_append]
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have hA0 := allocAt_perm hA hpm
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA0.1.2.2.1 (List.mem_cons_self ..)
  have hgD := hDe.site hae (b := hb) (lv := hb :: (bt ++ (bp ++ X.pb Qp :: X.live)))
    (List.mem_cons_self ..) (List.erase_cons_head ..) hd' hAd
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, -⟩ := hwf
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have K : Unit → (Ly X k pt c tk Qp R M ∧ Tr X t2 M ∧ Poly X ([c0, c + Model.sumRust tail] ++ tail) bp M) :=
    fun _ => ⟨hLy, T, hPo⟩
  clear hLy T hPo
  unfold At
  rv_introT hx2
  rv_symTH hp stop [634] with [hL] using [hgD]
  · exact ⟨hA0⟩
  · rfl
  · obtain ⟨hLy, T, hPo⟩ := K ()
    rw [r22]
    have hA1 := hret1_18.get
    have hl : ∀ b ∈ X.live, b ∈ bt ++ (bp ++ X.pb Qp :: X.live) := fun b hb =>
      List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
    have hQ : X.pb Qp ∈ bt ++ (bp ++ X.pb Qp :: X.live) :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..))
    have hAs : StepW X.env (bt ++ (bp ++ X.pb Qp :: X.live)) X.sp allocA :=
      StepW.static (by rw [hAd]) (by rw [hAd]; omega)
    have hfs : FrameW (fun y => StepW X.env (bt ++ (bp ++ X.pb Qp :: X.live)) X.sp y) M
        (m1.setMem allocA (m1.getMem allocA - r1 .x11)) := fun y hy => by
      rw [MachineState.getMem_setMem_ne (fun h => hy (by rw [h]; exact hAs)), hret1_14 y hy]
    refine hN _ _ ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap, bp,
      ly_free O C hfs hA1.1 hl hQ hLy (X.env.static_frameW hSt hfs fun a h => h.static_apart)
        (by simp only [MachineState.code_setMem]; exact hret1_19) ⟨r19, r21, rfl, r24, r26, r27⟩ rfl,
      ⟨_, hA1, fun b hb h => hfr b hb (List.mem_append_right _ h), hhi⟩,
      Tr.keepU C T hfs fun y h => h.heapW (fun b hb _ => hl b hb) (by rw [F.2.1]; omega),
      (hfs _ (slot_stepW O (by decide))).trans s70, he, hns, hns2,
      poly_free O C hfs hA1.1 hl (fun b hb => List.mem_append_right _ (List.mem_append_left _ hb))
        (fun b hb h => hfr b hb (List.mem_append_right _ (List.mem_cons_of_mem _ h))) hPo, x18, hB, hcap⟩

/-- **The tail freed** (label 327): the polynomial's blocks `bp` in use besides the point's and the entry's. -/
def N327 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q c0 t1 tail t2 bp, Ly X k pt c tk Q r M ∧ HpP X Q bp M ∧ Tr X t2 M ∧
    M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧ X.e k = none ∧
    Model.TM.nextScalar.run tk = some (c0, t1) ∧ (Model.TM.nextScalars X.cs2).run t1 = some (tail, t2) ∧
    Poly X ([c0, c + Model.sumRust tail] ++ tail) bp M

set_option rv_sym.heap true in
/-- **The tail freed** (labels 317 to 326): `deallocate(tail, 8, 16 cap)`, `used` lowered, none for capacity `0`;
to `N327`. -/
theorem ne_tail {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {needF : Nat}
    (hDe : DeallocSpecTC X.env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hN : ∀ R M, N327 X k R M → At X p i Q rest 654 R M)
    {R : Reg → Word} {M : MachineState} (h : N317 X k R M) : At X p i Q rest 634 R M := by
  obtain ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap, bp, hLy, ⟨g, hA, hfr, hhi⟩, T, s70, he, hns, hns2, hPo,
    x18, hB, hcap⟩ := h
  have F := hLy.1
  obtain ⟨r19, r21, r22, r24, r26, r27⟩ := hLy.2.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hng := O.need_ge
  simp only [GenF.Needs.Verifier.Transcript.Sumcheck] at hng
  have hae := O.alloc
  have hAd : allocA.toNat = X.env.alloc.heap := by rw [hae]; rfl
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hl : ∀ b ∈ X.live, b ∈ bp ++ X.pb Qp :: X.live := fun b hb =>
    List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  have hQ : X.pb Qp ∈ bp ++ X.pb Qp :: X.live := List.mem_append_right _ (List.mem_cons_self ..)
  have hbl : ∀ b ∈ bp, b ∉ X.live := fun b hb h => hfr b hb (List.mem_cons_of_mem _ h)
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have K : Unit → (Ly X k pt c tk Qp R M ∧ Tr X t2 M ∧ Poly X ([c0, c + Model.sumRust tail] ++ tail) bp M) :=
    fun _ => ⟨hLy, T, hPo⟩
  clear hLy T hPo
  have htop := bufH_top hA.1 hB fun d hd => List.mem_append_left _ hd
  have hwt := O.win.winFacts
  unfold WinFacts at hwt
  unfold At
  rcases hB with ⟨hc0, rfl⟩ | ⟨hcp, b, rfl, hba, hbs⟩
  · have hcap0 : cap = 0 := by omega
    subst hcap0
    simp only [List.nil_append] at hA
    rv_introT hx2
    rv_symTH hp stop [654]
    · obtain ⟨hLy, T, hPo⟩ := K ()
      exact hN _ _ ⟨pt, c, tk, Qp, c0, t1, tail, t2, bp, ⟨Fr.loc O F (FrameW.refl _ M) rfl rfl, hLy.2.1, hLy.2.2.1,
        ⟨r19, r21, r22, r24, r26, r27⟩, hLy.2.2.2.2⟩, ⟨g, hA, hfr, hhi⟩, T, s70, he, hns, hns2, hPo⟩
    · exact absurd (x18.trans (by rfl)) hc
  · simp only [List.singleton_append] at hA
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 (List.mem_cons_self ..)
    have hgD := hDe.site hae (b := b) (lv := b :: (bp ++ X.pb Qp :: X.live))
      (List.mem_cons_self ..) (List.erase_cons_head ..) hd' hAd
    have hc16 : (BitVec.ofNat 64 cap <<< 4).toNat = 16 * cap := by
      obtain ⟨-, -, -, -, -, -, w7, -⟩ := hwt
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hcap,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hcz : BitVec.ofNat 64 cap ≠ 0#64 := fun he => by
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap, BitVec.toNat_zero] at this
      omega
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, -⟩ := hwf
    rv_introT hx2
    rv_symTH hp stop [654] with [hL] using [hgD]
    · exact absurd (x18.symm.trans hc) hcz
    · exact ⟨hA⟩
    · show alignSize (R .x18 <<< 4).toNat = _
      rw [x18, hc16, hbs]
    · obtain ⟨hLy, T, hPo⟩ := K ()
      rw [r22]
      have hA1 := hret1_18.get
      have hAs : StepW X.env (bp ++ X.pb Qp :: X.live) X.sp allocA :=
        StepW.static (by rw [hAd]) (by rw [hAd]; omega)
      have hfs : FrameW (fun y => StepW X.env (bp ++ X.pb Qp :: X.live) X.sp y) M
          (m1.setMem allocA (m1.getMem allocA - r1 .x11)) := fun y hy => by
        rw [MachineState.getMem_setMem_ne (fun h => hy (by rw [h]; exact hAs)), hret1_14 y hy]
      exact hN _ _ ⟨pt, c, tk, Qp, c0, t1, tail, t2, bp,
        ly_free O C hfs hA1.1 hl hQ hLy (X.env.static_frameW hSt hfs fun a h => h.static_apart)
          (by simp only [MachineState.code_setMem]; exact hret1_19) ⟨r19, r21, rfl, r24, r26, r27⟩ rfl,
        ⟨_, hA1, hfr, hhi⟩, Tr.keepU C T hfs fun y h => h.heapW (fun b hb _ => hl b hb) (by rw [F.2.1]; omega),
        (hfs _ (slot_stepW O (by decide))).trans s70, he, hns, hns2,
        poly_free O C hfs hA1.1 hl (fun b hb => List.mem_append_left _ hb) hbl hPo⟩

/-- **The numerator in the code's form** (labels 329, 330 and 208, 209): the tag plus `count - 1`. -/
theorem numer_bv (X : Ctx) (k : Nat) :
    BitVec.ofNat 64 (X.numer k) = BitVec.ofNat 64 (X.tag k) + (X.regs .x14 + 0xffffffffffffffff#64) := by
  unfold Ctx.numer Model.usizeAdd Model.usizeSub Ctx.count
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

set_option rv_sym.heap true in
/-- **The numerator** (labels 327 to 332): `s4 = 1`, `s2 = -1`, `count - 1` in `a4`; to `Gd0` at label 212 below
`2`, else `Gd` at 333. -/
theorem ne_exit {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) {k : Nat} {Q : State rvIsa → Prop} {rest : List Frame}
    (hGd0 : ∀ R M, Gd0 X k R M → At X p i Q rest 424 R M) (hGd : ∀ R M, Gd X k R M → At X p i Q rest 666 R M)
    {R : Reg → Word} {M : MachineState} (h : N327 X k R M) : At X p i Q rest 654 R M := by
  obtain ⟨pt, c, tk, Qp, c0, t1, tail, t2, bp, hLy, hH, T, s70, he, hns, hns2, hPo⟩ := h
  have F := hLy.1
  obtain ⟨r19, r21, r22, r24, r26, r27⟩ := hLy.2.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hM : Msg X k c tk ([c0, c + Model.sumRust tail] ++ tail) t2 := by
    simp only [Msg, he]; exact ⟨c0, t1, tail, hns, hns2, rfl⟩
  have hN := numer_lt (X := X) k
  have hx14 : M.getMem (X.top + 18446744073709551392#64) + R .x21 = BitVec.ofNat 64 (X.numer k) := by
    rw [at_lit X (o := 0x70) (k := 18446744073709551392) rfl, s70, r21, numer_bv]
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have K : Unit → (Ly X k pt c tk Qp R M ∧ Tr X t2 M) := fun _ => ⟨hLy, T⟩
  clear hLy T
  unfold At
  rv_introT hx2
  rv_symTH hp stop [424, 666]
  all_goals
    obtain ⟨hLy, T⟩ := K ()
    rw [hx14] at hc
  · rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN] at hc
    exact hGd0 _ _ ⟨pt, c, tk, Qp, _, t2, bp, ⟨Fr.loc O F (FrameW.refl _ M) rfl rfl, hLy.2.1, hLy.2.2.1,
      ⟨rfl, r19, rfl, r21, r22, r24, r26, r27⟩, hLy.2.2.2.2⟩, hH, hM, T, hPo, hc⟩
  · rw [BitVec.le_def, BitVec.toNat_ofNat (x := X.numer k), Nat.mod_eq_of_lt hN] at hc
    exact hGd _ _ ⟨pt, c, tk, Qp, _, t2, bp, ⟨Fr.loc O F (FrameW.refl _ M) rfl rfl, hLy.2.1, hLy.2.2.1,
      ⟨rfl, r19, rfl, r21, r22, r24, r26, r27⟩, hLy.2.2.2.2⟩, hH, hM, T, hPo, hx14, hc⟩

/-- **Part 3, the `None` round** (labels 218 to 332): from `HdN` at label 218, `Gd0` at 212, `Gd` at 333, `Er`, or
the stops (`panic_fmt`, `halt`, `concat`'s without room). -/
theorem none_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {needA nD nN nC needF : Nat}
    (hab : AbortsH X.env p L.panicFmt.idx needA) (hnA : 0x150 + needA ≤ need)
    (hD : DuplexC X.env p L.duplex.idx nD) (hnD : 0x150 + nD ≤ need)
    (hNS : NextScalarsC X.env p L.nextScalars.idx nN) (hnN : 0x150 + nN ≤ need)
    (hF : Rv64mc.ProofF.Alloc.AllocateFirstFit.AffSpecT X.env p L.allocateFirstFit.idx)
    (hH : HaltH X.env p L.halt.idx)
    (hCV : ConcatVecEC X.env p L.concat.idx nC) (hnC : 0x150 + nC ≤ need)
    (hDe : DeallocSpecTC X.env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hE : ∀ R M, Er X R M → At X p i Q rest 994 R M)
    (hGd0 : ∀ R M, Gd0 X k R M → At X p i Q rest 424 R M) (hGd : ∀ R M, Gd X k R M → At X p i Q rest 666 R M)
    {R : Reg → Word} {M : MachineState} (h : HdN X k R M) : At X p i Q rest 436 R M :=
  na_ok hp hL O C hab hnA hD hnD hstop hE (fun _ _ => nb_ok hp hL O C hNS hnN hF hH hstop hE
    (fun _ _ => nc_ok hp O C (fun _ _ => nd_hdr hp O C (fun _ _ => nd_call hp hL O C hCV hnC hstop
      (fun _ _ => ne_head hp hL O C hDe hnF (fun _ _ => ne_tail hp hL O C hDe hnF
        (fun _ _ => ne_exit hp O hGd0 hGd))))))) h

end Rv64mc.ProofF.Transcript.Sumcheck
