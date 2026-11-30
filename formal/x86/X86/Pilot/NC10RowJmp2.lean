module

public import X86.Pilot.NC10RowJmp

/-!
# `New_call_10`'s row: `JUMP`'s last read and `F64::inv` (`w357j`)

`v[V_FP]` written, then `F64::inv(v[V_COND])`, back at 380 (`At380`).
-/

namespace X86.Pilot.NC10RowJmp2

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd X86.Pilot.NC10RowRd2 X86.Pilot.NC10RowRd3 X86.Pilot.NC10RowJmp

@[expose] public section

/-- `F64::inv`'s symbol. -/
def invL : Label := "_RNvMNtNtCskB3gjX9qNab_17stable_primitives5field6gf2_64NtB2_3F643inv"

/-- The frame's words lie in the frame. -/
theorem wsP_off (m : MachineData) (t : Nat) (c p : BitVec 64) (j i : Nat) : ∀ q ∈ wsP m t c p j i, q.1 + 8 ≤ 392 := by
  have h : ((wsP m t c p j i).map Prod.fst).all (fun o => o + 8 ≤ 392) = true := rfl
  intro q hq
  have := List.all_eq_true.mp h q.1 (List.mem_map_of_mem hq)
  simpa using this

variable [AllocModel] [XHost]

/-- The last read's environment: the frame, the cell, its slots, `v[V_COND]`. -/
abbrev E357j (k : Nat) (d m : MachineData) (p : BitVec 64) (i R e : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (cellP m (cellE m R e), 16),
    (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) e).2.1), 16),
    (vP m p i + BitVec.ofNat 64 (8 * 5), 8)] (fun _ => 0) (Host.addrOf (k + 380)).toBitVec

section
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) (hbt : BPt m) {k t j : Nat} {c p : BitVec 64}
  {i : Nat} {st : MachineState} (h : At357 k rcv m t j c p i 2 st) (h4 : tabOf m = 4)
include hpre hb hr hbt h h4

/-- **`JUMP`'s last read and `F64::inv`** (357) to 380. -/
theorem jcall (hp : Placed code k) (hinv : Spec (Labels.label invL) F64Inv.Pre F64Inv.Post) :
    Eventually (stepX) (At380 k m t j c p i) st := by
  have hB := h.b
  have hF := hB.fix
  have hRn := hB.lt
  have htab := hB.tab
  have he := hB.elt
  have heo : t + 1 ≤ eOf m := hF.hi
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have wg := win_ge
  obtain ⟨-, -, -, hent0, hent2, hlen3⟩ := slot_jmp
  have hcol : (ent (tabOf m) 2).2.1 = 7 := by rw [h4, hent2]
  have hbo : (ent (tabOf m) 2).2.2 = false := by rw [h4, hent2]
  have hbN : bothN (tabOf m) 2 = 0 := by unfold bothN; rw [hbo]; rfl
  have hW : widthOf m = 14 := by rw [hr.width, h4]; rfl
  have hi : i < 64 := by have := hF.ilt; have := sl_le hF.jlt; omega
  have hS := hF.stg
  have hc := stg_c hS hb.wPos
  obtain ⟨hcw, de, dle, dN, dM⟩ := geo357 hb hr h
  obtain ⟨de5, dle5, dN5, dM5⟩ := slots_nat hS hc hi (k0 := 5) (n := 1) (by omega) (by omega)
  have hk := hB.cf.kept
  have rC := cell_ro hr (cell_in hr hRn htab he)
  have s0 := stg_apart hS hc hpre.fMap (by omega)
  have s1 := stg_apart hS hc rC.map (by decide)
  unfold Apart at s0 s1
  have a20 : Apart (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) 2).2.1)) 16 (G m) 392 :=
    ap_num de rfl (by omega_only [s0, g1, dle, wg])
  have a28 : Apart (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) 2).2.1)) 8 (G m) 392 :=
    ap_num de rfl (by omega_only [s0, g1, dle, wg])
  have hwf : (E357j k st.data m p i (rowOf t j i) 2).WF := by
    have a01 := g_apart hpre rC.win
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨⟨(frame_ok hpre).1.of_kept hk, (frame_ok hpre).2⟩, ⟨rC.map.of_kept hk, rC.nw⟩,
        ⟨dM, by unfold NoWrap; omega_only [de, dle, dN]⟩, ⟨dM5, by unfold NoWrap; omega_only [de5, dle5, dN5]⟩, trivial⟩
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨a01, ap_num rfl de (by omega_only [s0, g1, dle, wg]), ap_num rfl de5 (by omega_only [s0, g1, dle5, wg])⟩,
      ⟨ap_num rfl de (by omega_only [s1, dle]), ap_num rfl de5 (by omega_only [s1, dle5])⟩,
      ap_num de de5 (by omega_only [hcol])⟩
  have hr15 : st.data.regs.get64 .r15 = cellP m (cellE m (rowOf t j i) 2) := h.r15
  have hr13 : st.data.regs.get64 .r13 = vP m p i := hB.r13
  have hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (ent (tabOf m) 2).2.1 := hB.r8
  have hm : Match (E357j k st.data m p i (rowOf t j i) 2) S357j st.data := by
    match_with using [S357j] [hF.rsp] [g2]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BinOp.apply .mul .W64 (st.data.regs.get64 .r8)
        (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 0
      rw [hr13, hr8, mulN, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl, Nat.mul_comm]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show st.data.regs.get64 .r13 = _ + BitVec.ofInt 64 (-40)
      rw [hr13, Env.base_eq (r := 3) rfl, BitVec.add_assoc,
        show BitVec.ofNat 64 (8 * 5) + BitVec.ofInt 64 (-40) = BitVec.ofNat 64 0 by decide, BitVec.add_zero]
  have hl3 := (rd_len (tabOf m)).2
  have hlen : (readsT (tabOf m)).length = 3 := by rw [h4]; rfl
  obtain ⟨x9, h9⟩ := hB.r9
  have hr9 : st.data.regs.get64 .r9 = _ := h9
  have t8 := test8 x9 (b := bothN (tabOf m) 2) (by omega)
  have hrdi : st.data.regs.get64 .rdi = _ := hB.rdi
  have hrdx : st.data.regs.get64 .rdx = _ := hB.rdx
  have te := lab_eq (Labels.label (rdL (tabOf m))).toBitVec he hl3
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (tabOf m) := hB.rcx
  have t4 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (tabOf m)) (BitVec.ofNat 64 4) = decide (tabOf m = 4) :=
    eq32 (by omega) (by decide)
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := hB.r14
  have hA : (Labels.label (rdL (tabOf m))).toBitVec.toNat < 2 ^ 32 := by
    rw [rdL_eq, h4]
    exact hr.lab _ (by decide)
  ok_split w357j_ok with a0 a1 a2 a3 a4 a5 a6 a7
  walk_open hp w357j hwf h.pc hm [hr9, t8, hrdi, hrdx, te, hrcx, t4, hr14, hr8]
    [hcw, hW, h4, hlen, hbN, hA, hl3, hcol] as st1 hm1 hc1 hpc1
  -- the call
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hsp1 : rspOf st1.data = G m := by reg_fast [] []
  have hz : (G m - BitVec.ofNat 64 72).toNat = (G m).toNat - 72 := toNat_below (by omega_only [g1, wg])
  have hso := hm1.sameOutside_within hwf a6
  have hf1 : SameOutside st.data.dmem st1.data.dmem (XW m p i (ent (tabOf m) 2).2.1 1) :=
    hso.mono fun x ⟨q, hq, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, -⟩ := hb'
        exact .inl ((inRange_iff (by omega_only [g3])).mpr ⟨by omega_only [h1, g1], by omega_only [h2, g1]⟩)
      · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb'
        obtain ⟨rfl, -⟩ := hb'
        exact .inr ((inRange_iff (by omega_only [de, dle, dN])).mpr ⟨by omega_only [h1], by omega_only [h2]⟩)
  have hfr1 : SameOutside m.dmem st1.data.dmem (XT m (t + 1)) :=
    (hF.frame.trans hf1).mono fun x hx => hx.elim id fun hx =>
      (xw_none hS hc hi (by omega_only [hcw]) hx).elim .inl fun h' => .inr (.inr (.inl h'))
  have hcf1 : CallFrame m (G m) (wsP m t c p j i) st1.data :=
    CallFrame.walkA hB.cf hm1 hwf a6 (r := 0) rfl rfl (by simp only [AllOf]; exact ⟨.inl trivial, .inr a28, trivial⟩)
  have rT := hr.invR
  have tW := rT.win
  unfold Apart at tW
  have hP : F64Inv.Pre st1.data := by
    have fk : F64Inv.Fk st1.data = G m - BitVec.ofNat 64 72 := by unfold F64Inv.Fk; rw [hsp1]
    refine ⟨?_, ?_, fun i' hi' => ?_, rT.nw, ?_⟩
    · rw [fk]
      exact (mapped_sub hpre.fMap hpre.fNw (by omega_only [hz, g1, wg]) (by omega_only [hz, g1, g3])).of_kept hk1
    · rw [fk]; unfold NoWrap; omega_only [hz, g2]
    · unfold F64Inv.T
      rw [hfr1 _ (NC10TaskKit.obj_notXT hpre rT.nw rT.map rT.win rT.reg rT.col heo
        (by rw [F64Inv.stepBytes_length] at hi'; exact hi'))]
      exact hbt.inv i' hi'
    · rw [fk]; unfold Apart F64Inv.T; omega_only [tW, hz, g1, wg]
  have hX : ∀ q ∈ wsP m t c p j i, ∀ j' < 8,
      ¬InRange (F64Inv.Fk st1.data) 72 (G m + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 j') := by
    intro q hq j' hj' hx
    have hq8 := wsP_off m t c p j i q hq
    have fk : F64Inv.Fk st1.data = G m - BitVec.ofNat 64 72 := by unfold F64Inv.Fk; rw [hsp1]
    rw [fk, inRange_iff (by omega_only [hz, g2]), hz, toNat_add_ofNat _ _ (by
      rw [toNat_add_ofNat _ _ (by omega_only [g2, hq8])]; omega_only [g2, hq8, hj']),
      toNat_add_ofNat _ _ (by omega_only [g2, hq8])] at hx
    omega_only [hx, g1, wg]
  refine CallFrame.step hcf1 hpc1 hinv hP (X := InRange (F64Inv.Fk st1.data) 72) (fun d' hq => ⟨hq.2.1, hq.2.2⟩) hX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hf12, hsv⟩ := hq
  have fk : F64Inv.Fk st1.data = G m - BitVec.ofNat 64 72 := by unfold F64Inv.Fk; rw [hsp1]
  rw [fk] at hf12
  have hsp2' : rspOf st2.data = G m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
  have hf2 : SameOutside st.data.dmem st2.data.dmem (XW m p i (ent (tabOf m) 2).2.1 1) :=
    (hf1.trans hf12).mono fun x hx => hx.elim id fun hx => .inl ((inRange_iff (by omega_only [g3])).mpr (by
      rw [inRange_iff (by omega_only [hz, g2]), hz] at hx
      omega_only [hx, g1, wg]))
  have hk2 : Kept st.data.dmem st2.data.dmem := (hm1.kept hwf).trans hsv.2.1
  have hF2 := hF.slotsW hpre hb (k0 := (ent (tabOf m) 2).2.1) (n := 1) (by omega_only [hcw]) hf2 hk2 hsp2'
  -- v[V_COND], read 0's slot
  obtain ⟨-, hrd0, -⟩ := slot_rd htab.1 htab.2 0 (by omega)
  have hv5 : word st.data.dmem (vP m p i + BitVec.ofNat 64 (8 * 5)) = condV m (rowOf t j i) := by
    have e5 := hB.vals 5 (by omega) (.inr (.inr (readsW_of (e' := 0) (by decide) (by omega) (.inl (by
      rw [h4, hent0])))))
    rw [e5, rcv_row hRn, show (5 : Nat) = (ent (tabOf m) 0).2.1 by rw [h4, hent0], hrd0]
    rw [show (ent (tabOf m) 0).1 = 0 by rw [h4, hent0]]
    rfl
  have hcv : st1.data.regs.get64 .rdi = condV m (rowOf t j i) := by
    rw [reg_of hm1 a1]
    show (E357j k st.data m p i (rowOf t j i) 2).load 3 0 8 = _
    rw [load_eq (r := 3) rfl (dM5.of_kept (Kept.refl _)) (by decide), BitVec.add_zero]
    exact hv5
  -- the slots
  obtain ⟨lc0, -⟩ := lc357 hpre hr h hbt
  obtain ⟨-, hrd, -⟩ := slot_rd htab.1 htab.2 2 he
  have hs : SlotsW rcv m (rowOf t j i) (vP m p i) (fun k' => k' < tget opEndT (tabOf m) ∨
      (csOf (tabOf m) ≤ k' ∧ k' < csOf (tabOf m) + cntN (tabOf m)) ∨ ReadsW (tabOf m) 3 k') st2.data.dmem :=
    fun k' hkw hk' => by
    by_cases h0 : k' = (ent (tabOf m) 2).2.1
    · subst h0
      have e0 := hm1.word hwf (r := 2) (sz := 16) (by rw [a7]; rfl) rfl (o := 0) (by decide)
      rw [BitVec.add_zero, a5] at e0
      have e2 : word st2.data.dmem (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) 2).2.1)) =
          word st1.data.dmem (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) 2).2.1)) :=
        word_keep hf12 fun x hx hx' => by
          rw [inRange_iff (by omega_only [hz, g2]), hz] at hx
          rw [inRange_iff (by omega_only [de, dle, dN]), de] at hx'
          omega_only [hx, hx', s0, g1, dle, wg]
      rw [e2, e0]
      show (E357j k st.data m p i (rowOf t j i) 2).load 1 0 8 = _
      have : (E357j k st.data m p i (rowOf t j i) 2).load 1 0 8 = (E357 st.data m p i (rowOf t j i) 2).load 1 0 8 := rfl
      rw [this, lc0, rcv_row hRn, hrd]
      rfl
    have hold : k' < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k' ∧ k' < csOf (tabOf m) + cntN (tabOf m)) ∨
        ReadsW (tabOf m) 2 k' := by
      rcases hk' with hk' | hk' | hk'
      · exact .inl hk'
      · exact .inr (.inl hk')
      · rcases readsW_succ he hk' with hk' | hk' | hk'
        · exact .inr (.inr hk')
        · exact absurd hk' h0
        · rw [hbo] at hk'; exact absurd hk'.1 (by decide)
    exact SlotsW.keepW hpre hF hb (k0 := (ent (tabOf m) 2).2.1) (n := 1) (by omega_only [hcw]) hf2
      (D := fun k => (k < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + cntN (tabOf m)) ∨
        ReadsW (tabOf m) 2 k) ∧ k ≠ (ent (tabOf m) 2).2.1) (fun k hk => by omega_only [hk.2])
      (fun k hkw hk => hB.vals k hkw hk.1) k' hkw ⟨hold, h0⟩
  refine ⟨hpc2, hF2, hRn, h4, ?_, ?_, (hcs2 .rbx rfl).trans ((kreg hm1 a0 (by simp)).trans hB.rbx),
    (hcs2 .r13 rfl).trans ((kreg hm1 a0 (by simp)).trans hB.r13),
    (hcs2 .r14 rfl).trans ((kreg hm1 a0 (by simp)).trans hB.r14), hcf2, hs⟩
  · show st2.data.regs.get64 .rax = _
    rw [hax]
    unfold F64Inv.xOf
    rw [hcv]
  · show st2.data.regs.get64 .rbp = _
    rw [hcs2 .rbp rfl, reg_of hm1 a2]
    show (E357j k st.data m p i (rowOf t j i) 2).load 3 0 8 = _
    rw [load_eq (r := 3) rfl (dM5.of_kept (Kept.refl _)) (by decide), BitVec.add_zero]
    exact hv5

end

end

end X86.Pilot.NC10RowJmp2
