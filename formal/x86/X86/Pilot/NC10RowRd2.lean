module

public import X86.Pilot.NC10RowRd1

/-!
# `New_call_10`'s row: a read's slots (`w357`)

`v[col] = word.c0` and, for a `both` read, `v[col + 1] = word.c1`; to the next read or, after the last, to the row's
tail (every slot written; `JUMP`'s last read is `NC10RowJmp`'s).
-/

namespace X86.Pilot.NC10RowRd2

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd

@[expose] public section

theorem add24 (A : BitVec 64) (e : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 24) (A + BitVec.ofNat 64 (24 * e)) = A + BitVec.ofNat 64 (24 * (e + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * e + 24 = 24 * (e + 1) by omega]

/-- The reads before `e + 1`: before `e`, or read `e`'s. -/
theorem readsW_succ {tab e k : Nat} (he : e < (readsT tab).length) (h : ReadsW tab (e + 1) k) :
    ReadsW tab e k ∨ k = (ent tab e).2.1 ∨ ((ent tab e).2.2 = true ∧ k = (ent tab e).2.1 + 1) := by
  obtain ⟨e', he', o, col, both, hget, hk⟩ := h
  by_cases h' : e' < e
  · exact .inl ⟨e', h', o, col, both, hget, hk⟩
  · obtain rfl : e' = e := by omega
    have : ent tab e' = (o, col, both) := by
      simp only [ent, List.getD_eq_getElem?_getD, hget, Option.getD_some]
    rw [this]
    exact .inr hk

/-- Read `e'` writes its slots. -/
theorem readsW_of {tab e e' k : Nat} (he : e' < e) (hl : e' < (readsT tab).length)
    (hk : k = (ent tab e').2.1 ∨ ((ent tab e').2.2 = true ∧ k = (ent tab e').2.1 + 1)) : ReadsW tab e k :=
  ⟨e', he, (ent tab e').1, (ent tab e').2.1, (ent tab e').2.2, by
    simp only [ent, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some], hk⟩

variable [AllocModel] [XHost]

/-- The slots' environment: the frame, the cell, the read's two slots. -/
abbrev E357 (d m : MachineData) (p : BitVec 64) (i R e : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (cellP m (cellE m R e), 16),
    (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) e).2.1), 16)]
    (fun _ => 0) 0

section
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) {k t j : Nat} {c p : BitVec 64}
  {i e : Nat} {st : MachineState} (h : At357 k rcv m t j c p i e st)
include hpre hb hr h

omit hpre in
/-- The slots' numbers. -/
theorem geo357 : (ent (tabOf m) e).2.1 + 2 ≤ widthOf m ∧
    (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) e).2.1)).toNat =
      p.toNat + 8 * (widthOf m * i + (ent (tabOf m) e).2.1) ∧
    8 * (widthOf m * i + (ent (tabOf m) e).2.1 + 2) ≤ 8 * c.toNat ∧ p.toNat + 8 * c.toNat ≤ 2 ^ 64 ∧
    Mapped st.data.dmem (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) e).2.1)) 16 := by
  have hB := h.b
  have hcw := (slot_rd hB.tab.1 hB.tab.2 e hB.elt).1
  rw [← hr.width] at hcw
  have hi : i < 64 := by have := hB.fix.ilt; have := sl_le hB.fix.jlt; omega
  obtain ⟨de, dle, dN, dM⟩ := slots_nat hB.fix.stg (stg_c hB.fix.stg hb.wPos) hi (k0 := (ent (tabOf m) e).2.1)
    (n := 2) (by omega) (by omega)
  exact ⟨hcw, de, dle, dN, dM⟩

theorem wf357 : (E357 st.data m p i (rowOf t j i) e).WF := by
  have hB := h.b
  have hk := hB.cf.kept
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have wg := win_ge
  have rC := cell_ro hr (cell_in hr hB.lt hB.tab hB.elt)
  obtain ⟨hcw, de, dle, dN, dM⟩ := geo357 hb hr h
  have hS := hB.fix.stg
  have hc := stg_c hS hb.wPos
  have s0 := stg_apart hS hc hpre.fMap (by omega)
  have s1 := stg_apart hS hc rC.map (by decide)
  unfold Apart at s0 s1
  have a01 := g_apart hpre rC.win
  have a02 : Apart (G m) 392 (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) e).2.1)) 16 :=
    ap_num rfl de (by omega_only [s0, g1, dle, wg])
  have a12 : Apart (cellP m (cellE m (rowOf t j i) e)) 16 (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) e).2.1)) 16 :=
    ap_num rfl de (by omega_only [s1, dle])
  refine Env.wf_of ?_ ?_
  · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
    exact ⟨⟨(frame_ok hpre).1.of_kept hk, (frame_ok hpre).2⟩, ⟨rC.map.of_kept hk, rC.nw⟩,
      ⟨dM, by unfold NoWrap; omega_only [de, dle, dN]⟩, trivial⟩
  simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
  exact ⟨⟨a01, a02⟩, a12⟩

omit hb hr in
theorem m357 : Match (E357 st.data m p i (rowOf t j i) e) S357 st.data := by
  have hB := h.b
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have hr15 : st.data.regs.get64 .r15 = cellP m (cellE m (rowOf t j i) e) := h.r15
  have hr13 : st.data.regs.get64 .r13 = vP m p i := hB.r13
  have hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (ent (tabOf m) e).2.1 := hB.r8
  match_with using [S357] [hB.fix.rsp] [g2]
  show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BinOp.apply .mul .W64 (st.data.regs.get64 .r8)
    (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 0
  rw [hr13, hr8, mulN, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl, Nat.mul_comm]
  simp only [BinOp.apply, low_W64, ext_W64]

omit hb in
/-- The cell's limbs, at the walk's start. -/
theorem lc357 (hbt : BPt m) : (E357 st.data m p i (rowOf t j i) e).load 1 0 8 = memW m (cellE m (rowOf t j i) e) false ∧
    (E357 st.data m p i (rowOf t j i) e).load 1 8 8 = memW m (cellE m (rowOf t j i) e) true := by
  have hB := h.b
  have hk := hB.cf.kept
  have heo : t + 1 ≤ eOf m := hB.fix.hi
  have rC := cell_ro hr (cell_in hr hB.lt hB.tab hB.elt)
  constructor
  · rw [load_eq (r := 1) rfl (rC.map.of_kept hk) (by decide), rC.word hpre heo hB.fix.frame (by decide)]
    exact cell_val hbt _ false
  · rw [load_eq (r := 1) rfl (rC.map.of_kept hk) (by decide), rC.word hpre heo hB.fix.frame (by decide)]
    exact cell_val hbt _ true

/-- The frame's words through a write of the read's slots. -/
theorem fr_keep {S : SState} {st1 : MachineState} (hm1 : Match (E357 st.data m p i (rowOf t j i) e) S st1.data)
    {n : Nat} (hn : n ≤ 16) (hww : writesWithin S [(2, 0, n)] = true) {o w : Nat} (how : o + w ≤ 392) :
    wordN st1.data.dmem (G m + BitVec.ofNat 64 o) w = wordN st.data.dmem (G m + BitVec.ofNat 64 o) w := by
  have hB := h.b
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have wg := win_ge
  obtain ⟨-, de, dle, -, -⟩ := geo357 hb hr h
  have hS := hB.fix.stg
  have s0 := stg_apart hS (stg_c hS hb.wPos) hpre.fMap (by omega)
  unfold Apart at s0
  refine ((hm1.sameOutside_within (wf357 hpre hb hr h) hww).wordN fun i' hi' ⟨q, hq, b, sz, hb', h1, h2⟩ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  rw [de] at h1 h2
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega_only [h1, h2, s0, g1, dle, wg, hi', how, hn]

/-- **A read's slots written**, through `w357`'s leaves: the row's `Fix`, the frame, the slots of reads to `e`. -/
theorem post357 (hbt : BPt m) {S : SState} {st1 : MachineState}
    (hm1 : Match (E357 st.data m p i (rowOf t j i) e) S st1.data) {nW : Nat}
    (hnW : nW = if (ent (tabOf m) e).2.2 then 2 else 1) (hww : writesWithin S [(2, 0, 8 * nW)] = true)
    (hreg : S.regions = [392, 16, 16]) (hl0 : loadSym S.mem 2 0 8 = .load 1 0 8)
    (hl8 : (ent (tabOf m) e).2.2 = true → loadSym S.mem 2 8 8 = .load 1 8 8)
    (hsp : rspOf st1.data = G m + BitVec.ofNat 64 8) :
    Fix rcv m t j c p i st1 ∧ CallFrame m (G m) (wsP m t c p j i) st1.data ∧
    (∀ q < 3, wordN st1.data.dmem (G m + BitVec.ofNat 64 (276 + 4 * q)) 4 =
      BitVec.ofNat 64 (offs m (rowOf t j i) q)) ∧
    SlotsW rcv m (rowOf t j i) (vP m p i) (fun k => k < tget opEndT (tabOf m) ∨
      (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + cntN (tabOf m)) ∨ ReadsW (tabOf m) (e + 1) k) st1.data.dmem := by
  have hB := h.b
  have hRn := hB.lt
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have wg := win_ge
  obtain ⟨hcw, de, dle, dN, -⟩ := geo357 hb hr h
  have hwf := wf357 hpre hb hr h
  have hS := hB.fix.stg
  have s0 := stg_apart hS (stg_c hS hb.wPos) hpre.fMap (by omega)
  unfold Apart at s0
  have hn12 : nW = 1 ∨ nW = 2 := by rw [hnW]; split <;> simp
  have hso := hm1.sameOutside_within hwf hww
  have hs1 : SameOutside st.data.dmem st1.data.dmem (XS m p i (ent (tabOf m) e).2.1 nW) :=
    hso.mono fun x ⟨q, hq, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, -⟩ := hb'
      refine .inr ((inRange_iff (by omega_only [de, dle, dN, hn12])).mpr ⟨by omega_only [h1], by omega_only [h2]⟩)
  have hF1 := hB.fix.slots hpre hb (k0 := (ent (tabOf m) e).2.1) (n := nW) (by omega_only [hcw, hn12]) hs1
    (hm1.kept hwf) hsp
  have a20 : Apart (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) e).2.1)) (8 * nW) (G m) 392 :=
    ap_num de rfl (by omega_only [s0, g1, dle, wg, hn12])
  have hcf : CallFrame m (G m) (wsP m t c p j i) st1.data := by
    rcases hn12 with rfl | rfl
    · exact CallFrame.walkA hB.cf hm1 hwf hww (r := 0) rfl rfl (by simp only [AllOf]; exact ⟨.inr a20, trivial⟩)
    · exact CallFrame.walkA hB.cf hm1 hwf hww (r := 0) rfl rfl (by simp only [AllOf]; exact ⟨.inr a20, trivial⟩)
  obtain ⟨-, hrd, hrd1⟩ := slot_rd hB.tab.1 hB.tab.2 e hB.elt
  obtain ⟨lc0, lc8⟩ := lc357 hpre hr h hbt
  refine ⟨hF1, hcf, fun q hq => (fr_keep hpre hb hr h hm1 (by omega_only [hn12]) hww (by omega)).trans
    (hB.ofs q hq), fun k' hkw hk' => ?_⟩
  by_cases h0 : k' = (ent (tabOf m) e).2.1
  · subst h0
    have e0 := hm1.word hwf (r := 2) (sz := 16) (by rw [hreg]; rfl) rfl (o := 0) (by decide)
    rw [BitVec.add_zero, hl0] at e0
    rw [e0]
    show (E357 st.data m p i (rowOf t j i) e).load 1 0 8 = _
    rw [lc0, rcv_row hRn, hrd]
    rfl
  by_cases h1 : (ent (tabOf m) e).2.2 = true ∧ k' = (ent (tabOf m) e).2.1 + 1
  · obtain ⟨hbo, rfl⟩ := h1
    have e8 := hm1.word hwf (r := 2) (sz := 16) (by rw [hreg]; rfl) rfl (o := 8) (by decide)
    rw [hl8 hbo, ← add_ofNat_add, show 8 * (ent (tabOf m) e).2.1 + 8 = 8 * ((ent (tabOf m) e).2.1 + 1) by omega] at e8
    rw [e8]
    show (E357 st.data m p i (rowOf t j i) e).load 1 8 8 = _
    rw [lc8, rcv_row hRn, hrd1 hbo]
    rfl
  have hold : k' < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k' ∧ k' < csOf (tabOf m) + cntN (tabOf m)) ∨
      ReadsW (tabOf m) e k' := by
    rcases hk' with hk' | hk' | hk'
    · exact .inl hk'
    · exact .inr (.inl hk')
    · rcases readsW_succ hB.elt hk' with hk' | hk' | hk'
      · exact .inr (.inr hk')
      · exact absurd hk' h0
      · exact absurd hk' h1
  refine SlotsW.keep hpre hB.fix hb (k0 := (ent (tabOf m) e).2.1) (n := nW) (by omega_only [hcw, hn12]) hs1
    (D := fun k => (k < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + cntN (tabOf m)) ∨
      ReadsW (tabOf m) e k) ∧ k ≠ (ent (tabOf m) e).2.1 ∧ ¬((ent (tabOf m) e).2.2 = true ∧
        k = (ent (tabOf m) e).2.1 + 1)) (fun k hk => ?_) (fun k hkw hk => hB.vals k hkw hk.1) k' hkw ⟨hold, h0, h1⟩
  obtain ⟨-, hk1, hk2⟩ := hk
  rw [hnW]
  split
  · next hbo => exact if hlt : k < (ent (tabOf m) e).2.1 then .inl hlt else .inr (by
      have : k ≠ (ent (tabOf m) e).2.1 + 1 := fun he' => hk2 ⟨hbo, he'⟩
      omega)
  · omega

end

end

end X86.Pilot.NC10RowRd2
