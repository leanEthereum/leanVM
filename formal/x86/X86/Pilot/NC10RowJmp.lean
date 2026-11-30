module

public import X86.Pilot.NC10RowRd3

/-!
# `New_call_10`'s row: `JUMP`'s witness and indicator (`w380`)

Back from `F64::inv(c)` (`At380`): `v[W] = c⁻¹`, `v[B] = [c ≠ 0]`, to the row's tail.
-/

namespace X86.Pilot.NC10RowJmp

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd X86.Pilot.NC10RowRd2 X86.Pilot.NC10RowRd3

@[expose] public section

/-- `JUMP`'s operands, counts and reads lie below its witness. -/
theorem jmp_low : tget opEndT 4 = 5 ∧ csOf 4 = 8 ∧ cntN 4 = 4 ∧
    ∀ e' < 3, (ent 4 e').2.1 < 11 ∧ (ent 4 e').2.2 = false := by
  decide +kernel

/-- `[c ≠ 0]` as `setne` computes it. -/
theorem b_eval (x v : BitVec 64) :
    BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 x
      (if (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 v v) (BitVec.ofNat 64 0)) = true then BitVec.ofNat 64 1
        else BitVec.ofNat 64 0))) = if v = 0 then 0 else 1 := by
  rw [setne_eval]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  by_cases hv : v = 0
  · subst hv; decide
  · rw [show (v == BitVec.ofNat 64 0) = false from beq_eq_false_iff_ne.mpr hv]
    simp
    exact hv

variable [AllocModel] [XHost]

/-- **Back from `F64::inv`** (380): RAX `c⁻¹`, RBP `c`, `JUMP`'s reads written. -/
structure At380 (k : Nat) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 380)
  fix : Fix rcv m t j c p i st
  lt : rowOf t j i < nRows m
  tab : tabOf m = 4
  rax : reg st.data .rax = F64Inv.invM (condV m (rowOf t j i))
  rbp : reg st.data .rbp = condV m (rowOf t j i)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (widthOf m)
  r13 : reg st.data .r13 = vP m p i
  r14 : reg st.data .r14 = BitVec.ofNat 64 (widthOf m)
  cf : CallFrame m (G m) (wsP m t c p j i) st.data
  vals : SlotsW rcv m (rowOf t j i) (vP m p i) (fun k => k < tget opEndT (tabOf m) ∨
    (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + cntN (tabOf m)) ∨ ReadsW (tabOf m) 3 k) st.data.dmem

/-- The witness's environment: the frame, `w` and `b`'s slots. -/
abbrev E380 (d m : MachineData) (p : BitVec 64) (i : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (vP m p i + BitVec.ofNat 64 (8 * 12), 16)] (fun _ => 0) 0

/-- **`w` and `b`** (380) to the row's tail. -/
theorem s380 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) {t j : Nat}
    {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At380 k m t j c p i st) :
    Eventually (stepX) (At393 k rcv m t j c p i) st := by
  have hF := h.fix
  have hRn := h.lt
  have ht : InT m t := ⟨hF.lo, hF.hi⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have wg := win_ge
  have hW : widthOf m = 14 := by rw [hr.width, h.tab]; rfl
  have hi : i < 64 := by have := hF.ilt; have := sl_le hF.jlt; omega
  have hS := hF.stg
  have hc := stg_c hS hb.wPos
  obtain ⟨de, dle, dN, dM⟩ := slots_nat hS hc hi (k0 := 12) (n := 2) (by omega) (by omega)
  have s0 := stg_apart hS hc hpre.fMap (by omega)
  unfold Apart at s0
  have a10 : Apart (vP m p i + BitVec.ofNat 64 (8 * 12)) 16 (G m) 392 := ap_num de rfl (by omega_only [s0, g1, dle, wg])
  have hk := h.cf.kept
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have hwf : (E380 st.data m p i).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨⟨fm, (frame_ok hpre).2⟩, ⟨dM, by unfold NoWrap; omega_only [de, dle, dN]⟩, trivial⟩
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ap_num rfl de (by omega_only [s0, g1, dle, wg])
  have hr13 : st.data.regs.get64 .r13 = vP m p i := h.r13
  have hm : Match (E380 st.data m p i) S380 st.data := by
    match_with using [S380] [hF.rsp] [g2]
    show st.data.regs.get64 .r13 = _ + BitVec.ofInt 64 (-96)
    rw [hr13, Env.base_eq (r := 1) rfl, BitVec.add_assoc,
      show BitVec.ofNat 64 (8 * 12) + BitVec.ofInt 64 (-96) = BitVec.ofNat 64 0 by decide, BitVec.add_zero]
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := h.r14
  have nW : widthOf m < 2 ^ 64 := by omega
  ok_split w380_ok with a0 a1 a2 a3 a4 a5 a6 a7
  walk_open hp w380 hwf h.pc hm [hr14] [hW, nW] as st1 hm1 hc1 hpc1
  have dE : (p + BitVec.ofNat 64 (8 * (widthOf m * i) + 8 * 12)).toNat = p.toNat + (8 * (widthOf m * i) + 8 * 12) := by
    rw [add_ofNat_add, ← Nat.mul_add]
    exact de
  have hf : SameOutside st.data.dmem st1.data.dmem (XS m p i 12 2) := by
    frame_only [hm1.sameOutside_within hwf a6] [de, dE, dle, dN, g2] using [XS, exists_eq', true_and]
  have hF1 := hF.slots hpre hb (k0 := 12) (n := 2) (by omega) hf (hm1.kept hwf) (by reg_fast [] [])
  have hcf : CallFrame m (G m) (wsP m t c p j i) st1.data :=
    CallFrame.walkA h.cf hm1 hwf a6 (r := 0) rfl rfl (by simp only [AllOf]; exact ⟨.inr a10, trivial⟩)
  obtain ⟨o5, c8, n4, hlow⟩ := jmp_low
  obtain ⟨w12, b13, -, -, -, -⟩ := slot_jmp
  have hs : SlotsW rcv m (rowOf t j i) (vP m p i) (fun _ => True) st1.data.dmem := fun k' hkw _ => by
    by_cases h12 : k' = 12
    · subst h12
      have e0 := hm1.word hwf (r := 1) (sz := 16) (by rw [a7]; rfl) rfl (o := 0) (by decide)
      rw [BitVec.add_zero, a4] at e0
      rw [e0, rcv_row hRn, h.tab, w12]
      exact h.rax
    by_cases h13 : k' = 13
    · subst h13
      have e8 := hm1.word hwf (r := 1) (sz := 16) (by rw [a7]; rfl) rfl (o := 8) (by decide)
      rw [a5, ← add_ofNat_add] at e8
      rw [e8, rcv_row hRn, h.tab, b13]
      show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8
        (st.data.regs.get64 .rdx) (if (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rbp)
          (st.data.regs.get64 .rbp)) (BitVec.ofNat 64 0)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) = _
      rw [b_eval, show st.data.regs.get64 .rbp = condV m (rowOf t j i) from h.rbp]
      rfl
    refine SlotsW.keep hpre hF hb (k0 := 12) (n := 2) (by omega) hf
      (D := fun k => k < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + cntN (tabOf m)) ∨
        ReadsW (tabOf m) 3 k) (fun k hk => .inl ?_) h.vals k' hkw ?_
    · rw [h.tab] at hk
      rcases hk with hk | hk | ⟨e', he', o, col, both, hget, hk⟩
      · omega
      · omega
      · have hl : e' < (readsT 4).length := by
          rcases Nat.lt_or_ge e' (readsT 4).length with h' | h'
          · exact h'
          · rw [List.getElem?_eq_none h'] at hget; exact absurd hget (by simp)
        have := hlow e' (by have : (readsT 4).length = 3 := rfl; omega)
        have he : ent 4 e' = (o, col, both) := by
          simp only [ent, List.getD_eq_getElem?_getD, hget, Option.getD_some]
        rw [he] at this
        obtain ⟨h1, h2⟩ := this
        subst h2
        dsimp only at h1
        simp at hk
        omega
    · rw [h.tab]
      rcases slot_all (tab := 4) (by decide) k' (by rw [← h.tab, ← hr.width]; exact hkw) with
        h1 | h1 | ⟨-, e', he', h1⟩ | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (readsW_of (by have : (readsT 4).length = 3 := rfl; omega) he' h1))
      · omega
  refine .done _ ⟨hpc1, hF1, (reg_of hm1 a2).trans ?_, (kreg hm1 a0 (by simp)).trans h.r13,
    (kreg hm1 a0 (by simp)).trans h.r14, (kreg hm1 a0 (by simp)).trans h.rbx, (reg_of hm1 a1).trans ?_, cf_wsW hcf,
    staged_next hb ht hF1.stgd hs⟩
  · show (E380 st.data m p i).load 0 40 8 = _
    rw [load_eq (r := 0) rfl fm (by decide)]
    exact h.cf.words (40, BitVec.ofNat 64 (sl m t j - i)) (by simp [wsP])
  · show (E380 st.data m p i).load 0 32 8 = _
    rw [load_eq (r := 0) rfl fm (by decide)]
    exact h.cf.words (32, chE m t) (by simp [wsP, wsW, wsJ, wsS, chE])

end

end X86.Pilot.NC10RowJmp
