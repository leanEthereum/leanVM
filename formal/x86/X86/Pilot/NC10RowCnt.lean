module

public import X86.Pilot.NC10RowKit
public import X86.Pilot.NC10RowPre
public import X86.Pilot.NC10RowLoopWalks
public import X86.Pilot.NC10StageCols

/-!
# `New_call_10`'s row: one count (`w208`)

`v[cs + q] = g(r[2 + q])`, past the check of `r[2 + q]` against `gpow`'s length; to the next count or the dispatch.
-/

namespace X86.Pilot.NC10RowCnt

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowLoopWalks

@[expose] public section

/-- A pointer plus a product of numbers. -/
theorem addM (p : BitVec 64) (b s : Nat) :
    BinOp.apply .add .W64 p (BinOp.apply .mul .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 s)) =
      p + BitVec.ofNat 64 (b * s) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul]

theorem addPM (p : BitVec 64) (a b s : Nat) :
    BinOp.apply .add .W64 (p + BitVec.ofNat 64 a) (BinOp.apply .mul .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 s)) =
      p + BitVec.ofNat 64 (a + b * s) := by
  rw [addM, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A narrow word as the number it holds. -/
theorem wN (d : DataMem) (a : BitVec 64) (n : Nat) : wordN d a n = BitVec.ofNat 64 (wordN d a n).toNat :=
  ((BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)).symm

variable [AllocModel] [XHost]

/-- The count's environment: the frame, `r[2 + q]`, its `g`, the slot. -/
abbrev E208 (d m : MachineData) (p : BitVec 64) (t j i q : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i + (2 + q))), 4),
    (gpowP m + BitVec.ofNat 64 (8 * rw m (rowOf t j i) (2 + q)), 8),
    (vP m p i + BitVec.ofNat 64 (8 * (csOf (tabOf m) + q)), 8)] (fun _ => 0) 0

/-- **One count** (208) to the next or the dispatch. -/
theorem s208 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) {t j : Nat}
    {c p : BitVec 64} {i q : Nat} {st : MachineState} (h : At208 k rcv m t j c p i q st) :
    Eventually (stepX) (fun st' => At208 k rcv m t j c p i (q + 1) st' ∨ At217 k rcv m t j c p i st') st := by
  have hF := h.fix
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨sl1, sl2, sl3⟩ := sl_le hF.jlt
  have hi : i < 64 := by have := hF.ilt; omega
  have hc := stg_c hF.stg hb.wPos
  have htab := hr.tab
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := op_cs _ htab
  have hW := hr.width
  have hql := h.qlt
  have hRn := h.lt
  have hk := h.cf.kept
  have heo : t + 1 ≤ eOf m := hF.hi
  have hrl : rl m * (rowOf t j i + 1) ≤ rl m * nRows m := Nat.mul_le_mul_left _ hRn
  rw [Nat.mul_succ] at hrl
  have hrl' := hr.rowsLen
  have rlD : rl m = tget rowLenT (tabOf m) := rfl
  have hrE := hr.rows.sub (o := 4 * (rl m * rowOf t j i + (2 + q))) (w := 4) (by omega) (by decide)
  have hx := hr.cnt _ hRn q hql
  have hgE := hr.gpow.sub (o := 8 * rw m (rowOf t j i) (2 + q)) (w := 8) (by omega) (by decide)
  obtain ⟨sM, sN, sE, sL⟩ := stg_slot hF.stg hc hi (k := csOf (tabOf m) + q) (by omega)
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have fn := (frame_ok hpre).2
  have a01 := g_apart hpre hrE.win
  have a02 := g_apart hpre hgE.win
  have a03 := slot_apart hF.stg hc hi (k := csOf (tabOf m) + q) (by omega) (frame_ok hpre).1 (by decide)
  have a13 := slot_apart hF.stg hc hi (k := csOf (tabOf m) + q) (by omega) hrE.map (by decide)
  have a23 := slot_apart hF.stg hc hi (k := csOf (tabOf m) + q) (by omega) hgE.map (by decide)
  have a12 : (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i + (2 + q)))).toNat + 4 ≤
      (gpowP m + BitVec.ofNat 64 (8 * rw m (rowOf t j i) (2 + q))).toNat ∨
      (gpowP m + BitVec.ofNat 64 (8 * rw m (rowOf t j i) (2 + q))).toNat + 8 ≤
      (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i + (2 + q)))).toNat := by
    have n1 := hr.rows.nw
    have n2 := hr.gpow.nw
    have a := hr.rowsGpow
    unfold NoWrap at n1 n2
    unfold Apart at a
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have hwf : (E208 st.data m p t j i q).WF := by
    env_with [⟨fm, fn⟩, ⟨hrE.map.of_kept hk, hrE.nw⟩, ⟨hgE.map.of_kept hk, hgE.nw⟩, ⟨sM, sN⟩]
      [g2, a01, a02, a03, a12, a13, a23]
  have l1 : (E208 st.data m p t j i q).load 1 0 4 = BitVec.ofNat 64 (rw m (rowOf t j i) (2 + q)) := by
    rw [load_eqN (r := 1) rfl (hrE.map.of_kept hk) (by decide), BitVec.add_zero,
      hr.rows.wordN hpre heo hF.frame (by omega), wN]
    rfl
  have hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (gpowN m) := h.r8
  have hr9 : st.data.regs.get64 .r9 = gpowP m := h.r9
  have hr11 : st.data.regs.get64 .r11 = BitVec.ofNat 64 q := h.r11
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (cntN (tabOf m)) := h.rbp
  have hrsi : st.data.regs.get64 .rsi = rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i + 2)) := h.rsi
  have hrdx : st.data.regs.get64 .rdx = vP m p i + BitVec.ofNat 64 (8 * csOf (tabOf m)) := h.rdx
  have hm : Match (E208 st.data m p t j i q) S208 st.data := by
    match_with using [S208] [hF.rsp] [g2]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rsi)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .r11) (BitVec.ofNat 64 4)) = _
      rw [hrsi, hr11, addPM]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 1) rfl]
      congr 2
      omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r9)
        (BinOp.apply .mul .W64 ((E208 st.data m p t j i q).load 1 0 4) (BitVec.ofNat 64 8)) = _
      rw [hr9, l1, addM]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl, Nat.mul_comm]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdx)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .r11) (BitVec.ofNat 64 8)) = _
      rw [hrdx, hr11, vP_add, addPM]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 3) rfl, vP_add]
      congr 2
      omega
  ok_split w208_ok with a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 b5 b6
  have gN : gpowN m < 2 ^ 64 := BitVec.isLt _
  have cN : cntN (tabOf m) < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by omega))
    (by decide : 64 < 2 ^ 64)
  have hpN := (hF.stg.blk hc).2.1
  unfold NoWrap at hpN
  have sE2 : (p + BitVec.ofNat 64 (8 * (widthOf m * i) + 8 * (csOf (tabOf m) + q))).toNat =
      p.toNat + (8 * (widthOf m * i) + 8 * (csOf (tabOf m) + q)) := toNat_add_ofNat _ _ (by omega)
  have a30 : Apart (vP m p i + BitVec.ofNat 64 (8 * (csOf (tabOf m) + q))) 8 (G m) 392 := by
    unfold Apart
    omega
  walk_open hp w208 hwf h.pc hm [hr8, l1, hrbp, hr11] [hx, gN, cN, hql] as st1 hm1 hc1 hpc1
  all_goals
    have hf : SameOutside st.data.dmem st1.data.dmem (XS m p i (csOf (tabOf m) + q) 1) := by
      frame_only [hm1.sameOutside_within hwf b5] [sE, sE2, sL, hpN, g2] using [XS]
    have hF1 := hF.slots hpre hb (k0 := csOf (tabOf m) + q) (n := 1) (by omega) hf (hm1.kept hwf) (by reg_fast [] [])
    have hcf : CallFrame m (G m) (wsP m t c p j i) st1.data :=
      CallFrame.walkA h.cf hm1 hwf b5 (r := 0) rfl rfl
        (by simp only [AllOf]; exact ⟨.inr a30, trivial⟩)
    have hnew : word st1.data.dmem (vP m p i + BitVec.ofNat 64 (8 * (csOf (tabOf m) + q))) =
        rcv m (rowOf t j i) (csOf (tabOf m) + q) := by
      have e := hm1.word hwf (r := 3) (sz := 8) (by rw [b6]; rfl) rfl (o := 0) (by decide)
      rw [BitVec.add_zero, b4] at e
      rw [e]
      show (E208 st.data m p t j i q).load 2 0 8 = _
      rw [load_eq (r := 2) rfl (hgE.map.of_kept hk) (by decide), BitVec.add_zero,
        hr.gpow.word hpre heo hF.frame (by omega)]
      rw [rcv_row hRn, slot_cnt _ htab q hql]
      rfl
    have hvals : ∀ (D : Nat → Prop), (∀ k, D k → k < tget opEndT (tabOf m) ∨
        (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + (q + 1))) →
        SlotsW rcv m (rowOf t j i) (vP m p i) D st1.data.dmem := fun D hD k hkw hk' => by
      by_cases hq : k = csOf (tabOf m) + q
      · subst hq
        exact hnew
      · exact SlotsW.keep hpre hF hb (k0 := csOf (tabOf m) + q) (n := 1) (by omega) hf
          (D := fun k => (k < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + q)) ∧
            k ≠ csOf (tabOf m) + q) (fun k hk => by omega)
          (fun k hkw hk => h.vals k hkw hk.1) k hkw ⟨by have := hD k hk'; omega, hq⟩
  · -- the next count
    have hq1 : q + 1 < cntN (tabOf m) := by leaf_only hc1 [hr8, l1, hrbp, hr11] [hx, gN, cN, hql]
    refine .done _ (.inl ⟨hpc1, hF1, hRn, hq1, ?_, (kreg hm1 b0 (by simp)).trans h.rbp,
      (kreg hm1 b0 (by simp)).trans h.rsi, (kreg hm1 b0 (by simp)).trans h.rdx, (kreg hm1 b0 (by simp)).trans h.r8,
      (kreg hm1 b0 (by simp)).trans h.r9, (kreg hm1 b0 (by simp)).trans h.r10,
      (kreg hm1 b0 (by simp)).trans h.rdi, (kreg hm1 b0 (by simp)).trans h.rax,
      (kreg hm1 b0 (by simp)).trans h.rcx, (kreg hm1 b0 (by simp)).trans h.r13,
      (kreg hm1 b0 (by simp)).trans h.r14, hcf, hvals _ fun k hk => hk⟩)
    show st1.data.regs.get64 .r11 = _
    rw [reg_of hm1 b3]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r11) (BitVec.ofNat 64 1) = _
    rw [hr11, addN]
  · -- the dispatch
    have hq1 : q + 1 = cntN (tabOf m) := by leaf_only hc1 [hr8, l1, hrbp, hr11] [hx, gN, cN, hql]
    exact .done _ (.inr ⟨hpc1, hF1, hRn, (kreg hm1 b0 (by simp)).trans h.r10,
      (kreg hm1 b0 (by simp)).trans h.rdi, (kreg hm1 b0 (by simp)).trans h.rax,
      (kreg hm1 b0 (by simp)).trans h.rcx, (kreg hm1 b0 (by simp)).trans h.r13,
      (kreg hm1 b0 (by simp)).trans h.r14, hcf, hvals _ fun k hk => by omega⟩)

end

end X86.Pilot.NC10RowCnt
