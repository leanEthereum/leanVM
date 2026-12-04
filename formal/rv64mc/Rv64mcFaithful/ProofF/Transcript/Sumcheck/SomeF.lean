/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.SomeF

  **The end of the `Some f` round** (labels 183 to 211): the head's 16 bytes freed (`se_head`, to the cut `S194`), the
  tail's buffer freed, none for capacity `0` (`se_tail`, to `S204`), then the round's registers reloaded from the
  frame and the grind's numerator `count` (always at least `2`), to `Gd` at label 333 (`se_exit`); `some_ok`, part 2.

  ## Main definitions

  * `S194`: the head freed; `S204`: the tail freed

  ## Main results

  * `se_head`, `se_tail`, `numer_some`, `se_exit`
  * `some_ok`: part 2, from `HdS` to `Gd`, `Er` or the stops
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.SomeE

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-- **The head freed** (label 194): the tail's buffer `bt` (capacity in `s10`, pointer in `s7`) and the
polynomial's blocks `bp` in use besides the point's and the entry's; the allocator and its hole list in `s6`, `s8`. -/
def S194 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q f tail t2 bt cap bp, Lw X k f pt c tk Q r M ∧ r .x20 = 1#64 ∧ r .x22 = allocA ∧
    r .x24 = allocA + 8#64 ∧
    (∃ h, AllocAt X.env.alloc M h (bt ++ (bp ++ X.pb Q :: X.live)) ∧ (∀ b ∈ bp, b ∉ X.pb Q :: X.live) ∧
      ∀ b ∈ X.pb Q :: X.live, b.stop ≤ X.τ + X.D) ∧
    Tr X t2 M ∧ M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧
    (Model.TM.nextScalars X.cs1).run tk = some (tail, t2) ∧ Poly X ([c + f * Model.sumRust tail] ++ tail) bp M ∧
    r .x26 = BitVec.ofNat 64 cap ∧ BufH (r .x23) (16 * cap) bt ∧ cap < 2 ^ 64

set_option rv_sym.heap true in
/-- **The head freed** (labels 183 to 193): `deallocate(head, 8, 16)` with the hole list and the allocator reloaded
from `0x30`, `0x38`, `used` lowered; to `S194`. -/
theorem se_head {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {needF : Nat}
    (hDe : DeallocSpecTC X.env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hN : ∀ R M, S194 X k R M → At X p i Q rest 388 R M)
    {R : Reg → Word} {M : MachineState} (h : S183 X k R M) : At X p i Q rest 366 R M := by
  obtain ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, bp, hLw, x20, ⟨g, hA, hfr, hold, hhi⟩, T, s70, hns2, hPo,
    x26, hB, hcap⟩ := h
  have F := hLw.1
  have r19 := hLw.2.2.2.1
  obtain ⟨-, -, -, -, -, -, h30, h38, -, -⟩ := hLw.2.2.1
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
  set hb : Hole := ⟨(R .x8).toNat, alignSize 16⟩ with hbdef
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
  have m30 : M.getMem (X.top + 18446744073709551328#64) = allocA + 8#64 := by
    rw [at_lit X (o := 0x30) (k := 18446744073709551328) rfl]; exact h30
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have K : Unit → (Lw X k f pt c tk Qp R M ∧ Tr X t2 M ∧ Poly X ([c + f * Model.sumRust tail] ++ tail) bp M) :=
    fun _ => ⟨hLw, T, hPo⟩
  clear hLw T hPo
  unfold At
  rv_introT hx2
  rv_symTH hp stop [388] with [hL] using [hgD]
  · exact ⟨hA0⟩
  · rfl
  all_goals
    have m38 : m1.getMem (X.top + 18446744073709551336#64) = allocA := by
      rw [at_lit X (o := 0x38) (k := 18446744073709551336) rfl]
      exact (hret1_14 _ (slot_stepW O (by decide))).trans h38
    rw [m38]
  any_goals decide
  · exact (hW.after (by rw [‹m1.code = M.code›])).noCodeAt (by decide) (by decide)
  obtain ⟨hLw, T, hPo⟩ := K ()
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
  refine hN _ _ ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, bp,
    lw_free O C hfs hA1.1 hl hQ hLw (X.env.static_frameW hSt hfs fun a h => h.static_apart)
      (by simp only [MachineState.code_setMem]; exact hret1_19) r19 rfl, x20, rfl, m30,
    ⟨_, hA1, fun b hb h => hfr b hb (List.mem_append_right _ h), hhi⟩,
    Tr.keepU C T hfs fun y h => h.heapW (fun b hb _ => hl b hb) (by rw [F.2.1]; omega),
    (hfs _ (slot_stepW O (by decide))).trans s70, hns2,
    poly_free O C hfs hA1.1 hl (fun b hb => List.mem_append_right _ (List.mem_append_left _ hb))
      (fun b hb h => hfr b hb (List.mem_append_right _ (List.mem_cons_of_mem _ h))) hPo, x26, hB, hcap⟩

/-- **The tail freed** (label 204): the polynomial's blocks `bp` in use besides the point's and the entry's. -/
def S204 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q f tail t2 bp, Lw X k f pt c tk Q r M ∧ r .x20 = 1#64 ∧ r .x22 = allocA ∧ r .x24 = allocA + 8#64 ∧
    HpP X Q bp M ∧ Tr X t2 M ∧ M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧
    (Model.TM.nextScalars X.cs1).run tk = some (tail, t2) ∧ Poly X ([c + f * Model.sumRust tail] ++ tail) bp M

set_option rv_sym.heap true in
/-- **The tail freed** (labels 194 to 203): `deallocate(tail, 8, 16 cap)`, `used` lowered, none for capacity `0`;
to `S204`. -/
theorem se_tail {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {needF : Nat}
    (hDe : DeallocSpecTC X.env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hN : ∀ R M, S204 X k R M → At X p i Q rest 408 R M)
    {R : Reg → Word} {M : MachineState} (h : S194 X k R M) : At X p i Q rest 388 R M := by
  obtain ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, bp, hLw, x20, r22, r24, ⟨g, hA, hfr, hhi⟩, T, s70, hns2, hPo,
    x26, hB, hcap⟩ := h
  have F := hLw.1
  have r19 := hLw.2.2.2.1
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
  have K : Unit → (Lw X k f pt c tk Qp R M ∧ Tr X t2 M ∧ Poly X ([c + f * Model.sumRust tail] ++ tail) bp M) :=
    fun _ => ⟨hLw, T, hPo⟩
  clear hLw T hPo
  have htop := bufH_top hA.1 hB fun d hd => List.mem_append_left _ hd
  have hwt := O.win.winFacts
  unfold WinFacts at hwt
  unfold At
  rcases hB with ⟨hc0, rfl⟩ | ⟨hcp, b, rfl, hba, hbs⟩
  · have hcap0 : cap = 0 := by omega
    subst hcap0
    simp only [List.nil_append] at hA
    rv_introT hx2
    rv_symTH hp stop [408]
    · obtain ⟨hLw, T, hPo⟩ := K ()
      exact hN _ _ ⟨pt, c, tk, Qp, f, tail, t2, bp, lw_free O C (FrameW.refl _ M) hA.1 hl hQ hLw hSt rfl r19 rfl,
        x20, r22, r24, ⟨g, hA, hfr, hhi⟩, T, s70, hns2, hPo⟩
    · exact absurd (x26.trans (by rfl)) hc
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
    rv_symTH hp stop [408] with [hL] using [hgD]
    · exact absurd (x26.symm.trans hc) hcz
    · exact ⟨hA⟩
    · show alignSize (R .x26 <<< 4).toNat = _
      rw [x26, hc16, hbs]
    · obtain ⟨hLw, T, hPo⟩ := K ()
      rw [r22]
      have hA1 := hret1_18.get
      have hAs : StepW X.env (bp ++ X.pb Qp :: X.live) X.sp allocA :=
        StepW.static (by rw [hAd]) (by rw [hAd]; omega)
      have hfs : FrameW (fun y => StepW X.env (bp ++ X.pb Qp :: X.live) X.sp y) M
          (m1.setMem allocA (m1.getMem allocA - r1 .x11)) := fun y hy => by
        rw [MachineState.getMem_setMem_ne (fun h => hy (by rw [h]; exact hAs)), hret1_14 y hy]
      exact hN _ _ ⟨pt, c, tk, Qp, f, tail, t2, bp,
        lw_free O C hfs hA1.1 hl hQ hLw (X.env.static_frameW hSt hfs fun a h => h.static_apart)
          (by simp only [MachineState.code_setMem]; exact hret1_19) r19 rfl, x20, rfl, r24,
        ⟨_, hA1, hfr, hhi⟩, Tr.keepU C T hfs fun y h => h.heapW (fun b hb _ => hl b hb) (by rw [F.2.1]; omega),
        (hfs _ (slot_stepW O (by decide))).trans s70, hns2,
        poly_free O C hfs hA1.1 hl (fun b hb => List.mem_append_left _ hb) hbl hPo⟩

/-- **A `Some` round's numerator is `count`** (at least `2`). -/
theorem numer_some {r : Reg → Word} {M : MachineState} (F : Fr X r M) {k : Nat} {f : E} (he : X.e k = some f) :
    X.numer k = X.count := by
  have h2 : 2 ≤ X.count := F.1.2.2.2.2.1
  have hlt : X.count < 2 ^ 64 := (X.regs .x14).isLt
  have hc := cs1_eq F
  unfold Ctx.numer Ctx.tag
  simp only [he, Option.isSome_some, ↓reduceIte]
  rw [show Model.usizeSub X.count 1 = X.cs1 from rfl, hc, Model.usizeAdd_eq (by omega)]
  omega

set_option rv_sym.heap true in
/-- **The round's registers reloaded, the numerator** (labels 204 to 211): `s10`, `s11`, `s5` from `0x50`, `0x48`,
`0x68`, `s2 = -1`, `count` in `a4`; to `Gd` at label 333 (the branch to 212 is dead). -/
theorem se_exit {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) {k : Nat} {Q : State rvIsa → Prop} {rest : List Frame}
    (hGd : ∀ R M, Gd X k R M → At X p i Q rest 666 R M)
    {R : Reg → Word} {M : MachineState} (h : S204 X k R M) : At X p i Q rest 408 R M := by
  obtain ⟨pt, c, tk, Qp, f, tail, t2, bp, hLw, x20, r22, r24, hH, T, s70, hns2, hPo⟩ := h
  have F := hLw.1
  obtain ⟨-, hEq, hFx, r19, hk, hAc, hPt, he, h48, h50⟩ := hLw
  obtain ⟨-, -, -, -, -, -, -, -, -, h68⟩ := id hFx
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hM : Msg X k c tk ([c + f * Model.sumRust tail] ++ tail) t2 := by
    simp only [Msg, he]; exact ⟨tail, hns2, rfl⟩
  have hN := numer_lt (X := X) k
  have hns := numer_some F he
  have h2c : 2 ≤ X.count := F.1.2.2.2.2.1
  have m50 : M.getMem (X.top + 18446744073709551360#64) = X.eqAt k := by
    rw [at_lit X (o := 0x50) (k := 18446744073709551360) rfl]; exact h50
  have m48 : M.getMem (X.top + 18446744073709551352#64) = BitVec.ofNat 64 k := by
    rw [at_lit X (o := 0x48) (k := 18446744073709551352) rfl]; exact h48
  have m68 : M.getMem (X.top + 18446744073709551384#64) = X.regs .x14 + 0xffffffffffffffff#64 := by
    rw [at_lit X (o := 0x68) (k := 18446744073709551384) rfl]; exact h68
  have hx14 : M.getMem (X.top + 18446744073709551392#64) + M.getMem (X.top + 18446744073709551384#64) =
      BitVec.ofNat 64 (X.numer k) := by
    rw [at_lit X (o := 0x70) (k := 18446744073709551392) rfl, s70, m68, numer_bv]
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have K : Unit → (HpP X Qp bp M ∧ Tr X t2 M ∧ Poly X ([c + f * Model.sumRust tail] ++ tail) bp M) :=
    fun _ => ⟨hH, T, hPo⟩
  clear hH T hPo
  unfold At
  rv_introT hx2
  rv_symTH hp stop [666]
  all_goals rw [hx14] at hc
  · rw [BitVec.le_def, BitVec.toNat_ofNat (x := X.numer k), Nat.mod_eq_of_lt hN] at hc
    obtain ⟨hH, T, hPo⟩ := K ()
    exact hGd _ _ ⟨pt, c, tk, Qp, _, t2, bp, ⟨Fr.loc O F (FrameW.refl _ M) rfl rfl, hEq, hFx,
      ⟨rfl, r19, x20, m68, r22, r24, m50, m48⟩, hk, hAc, hPt⟩, hH, hM, T, hPo, hx14, hc⟩
  · exfalso
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN] at hc
    have : (2#64 : Word).toNat = 2 := rfl
    omega

/-- **Part 2, the `Some f` round** (labels 75 to 211): from `HdS` at label 75, `Gd` at 333, `Er`, or the stops
(`next_scalars`', `halt`, `concat`'s without room). -/
theorem some_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {nN nCl nC needF : Nat}
    (hNS : NextScalarsC X.env p L.nextScalars.idx nN) (hnN : 0x150 + nN ≤ need)
    (hF : Rv64mc.ProofF.Alloc.AllocateFirstFit.AffSpecT X.env p L.allocateFirstFit.idx)
    (hH : HaltH X.env p L.halt.idx)
    (hCl : Rv64mc.ProofF.Shared.Contracts.ClmulC X.env p L.clmul.idx nCl) (hnCl : 0x150 + nCl ≤ need)
    (hCV : ConcatVecEC X.env p L.concat.idx nC) (hnC : 0x150 + nC ≤ need)
    (hDe : DeallocSpecTC X.env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hE : ∀ R M, Er X R M → At X p i Q rest 994 R M) (hGd : ∀ R M, Gd X k R M → At X p i Q rest 666 R M)
    {R : Reg → Word} {M : MachineState} (h : HdS X k R M) : At X p i Q rest 150 R M :=
  sa_pre hp O C (fun _ _ => sa_call hp hL O C hNS hnN hstop (fun _ _ => sb_alloc hp hL O C hF hH hstop hE
    (fun _ _ => sc_ok hp O (fun _ _ => sd_mul hp hL O C hCl hnCl (fun _ _ => sd_store hp O C
      (fun _ _ => sd_hdr hp O C (fun _ _ => sd_call hp hL O C hCV hnC hstop
        (fun _ _ => se_head hp hL O C hDe hnF (fun _ _ => se_tail hp hL O C hDe hnF
          (fun _ _ => se_exit hp O hGd)))))))))) h

end Rv64mc.ProofF.Transcript.Sumcheck
