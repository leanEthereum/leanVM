module

public import X86.Pilot.NC33F2b

/-!
# `Lanes::fold`'s pool task, the `F128` arm: `G` and the store

`G`'s coefficient loop (`sA2`, `sB2`, at known indices) into the frame at 224; its last turn stores chunk `i`, the
reduced sum plus `G`, and goes to the next chunk's head or the exit (`sA2L`, `sB2L`, by `close`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_e2812849 X86.Pilot.NC33Walks
open X86.Pilot.XmulXAtF128 (hAt2)

@[expose] public section

theorem shl7 (n : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

section
variable [XHostV]

/-- Chunk `i` of the output: its place, inside the task's chunks. -/
theorem outC {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    (outE m i).toNat = (oA m).toNat + 128 * (i - sOf m) ∧ Mapped m.dmem (outE m i) 128 ∧ NoWrap (outE m i) 128 := by
  have o0 := hpre.oNw
  unfold NoWrap oN at o0
  have e : outE m i = oA m + BitVec.ofNat 64 (128 * (i - sOf m)) := by
    unfold oA outE
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have hn : (outE m i).toNat = (oA m).toNat + 128 * (i - sOf m) := by rw [e, toNat_add_ofNat _ _ (by omega)]
  refine ⟨hn, ?_, by unfold NoWrap; omega⟩
  rw [e]
  exact hpre.oMap.shift (by unfold oN; omega)

/-- **A chunk's store**: a step writing the frame above the constants and chunk `i`, which it leaves `outV`, takes what
chunk `i` keeps to what chunk `i + 1` starts from. -/
theorem close {m : MachineData} (hpre : Pre m) {i : Nat} {st st' : MachineState} (hB : Bs m i st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → FR m 216 1280 p ∨ InRange (outE m i) 128 p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hv : ∀ e < 8, ∀ c < 2, word st'.data.dmem (outE m i + BitVec.ofNat 64 (16 * e + 8 * c)) = outV m i e c) :
    Fix m st' ∧ Cst m st' ∧ Done m st'.data.dmem (i + 1) ∧ SameOutside m.dmem st'.data.dmem (Wr m (i + 1)) := by
  obtain ⟨_, h1, h2, h3, h4, h5, _⟩ := gp hpre
  obtain ⟨hon, -, hnw⟩ := outC hpre hB.ge hB.lt
  have o0 := hpre.oNw
  have oK := hpre.oK
  unfold NoWrap oN at o0
  unfold Apart oN at oK
  unfold NoWrap at hnw
  have hlt := hB.lt
  have hge := hB.ge
  have hXn : ∀ p, X p → FR m 216 1280 p ∨ ((outE m i).toNat ≤ p.toNat ∧ p.toNat < (outE m i).toNat + 128) :=
    fun p hp => (hX p hp).imp id fun h => (inRange_iff (by omega)).mp h
  have hw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) =
      word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]
      rcases hXn p hp with h | h <;> unfold FR at * <;> omega
  have hc : ∀ o, 160 ≤ o → o + 8 ≤ 216 → word st'.data.dmem (Fb m + BitVec.ofNat 64 o) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1' h2' => keepF hpre hf (by omega) fun p hp => by
    rcases hXn p hp with h | h <;> unfold FR at * <;> omega
  refine ⟨⟨hrbp.trans hB.fix.rbp, fun j hj => (hw _ (by omega)).trans (hB.fix.sv j hj),
    (hw 48 (by decide)).trans hB.fix.ret, hdf.trans hB.fix.df, hB.fix.kept.trans hk⟩,
    ⟨(hc 160 (by decide) (by decide)).trans hB.cst.c160, (hc 168 (by decide) (by decide)).trans hB.cst.c168,
      (hc 176 (by decide) (by decide)).trans hB.cst.c176, (hc 192 (by decide) (by decide)).trans hB.cst.c192,
      (hc 200 (by decide) (by decide)).trans hB.cst.c200, (hc 208 (by decide) (by decide)).trans hB.cst.c208⟩,
    fun i' h1' h2' e he c hc' => ?_, (hB.frame.trans hf).mono fun p h => ?_⟩
  · rcases Nat.lt_or_ge i' i with hi | hi
    · have hoe := outE_nat (m := m) h1' (e := e) (c := c)
      have hn : (outE m i' + BitVec.ofNat 64 (16 * e + 8 * c)).toNat =
          (oA m).toNat + (128 * (i' - sOf m) + 16 * e + 8 * c) := by
        rw [hoe, toNat_add_ofNat _ _ (by omega)]
      rw [keepW hf (by omega) fun p hp => by
        rw [hn]; rcases hXn p hp with h | h <;> unfold FR at * <;> omega]
      exact hB.done i' h1' hi e he c hc'
    · obtain rfl : i' = i := by omega
      exact hv e he c hc'
  · rcases h with h | h
    · rcases h with h | h
      · exact .inl (h.mono (by omega))
      · exact .inr h
    · rcases hXn p h with h | h
      · refine .inr ?_
        unfold InRange FR at *
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
        omega
      · refine .inl ?_
        rw [inRange_iff (by omega)]
        omega

omit [XHostV] in
/-- `G`'s coefficient `c + j`: zero past the lane's end, else the lane's words. -/
theorem gE_oor {m : MachineData} {i j : Nat} (h : (gl m i).2.toNat ≤ cI m i + j) : gE m i j = (0, 0) := by
  unfold gE hAt2
  split
  · omega
  · rfl

omit [XHostV] in
theorem gE_in {m : MachineData} {i j : Nat} (h : cI m i + j < (gl m i).2.toNat) :
    gE m i j = (word m.dmem ((gl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j))),
      word m.dmem ((gl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j) + 8))) := by
  unfold gE hAt2
  split
  · rfl
  · omega

omit [XHostV] in
theorem gs_succ {m : MachineData} {i j : Nat} {d : DataMem} (h : GS m i j d)
    (h0 : word d (Fb m + BitVec.ofNat 64 (224 + 16 * j)) = (gE m i j).1)
    (h1 : word d (Fb m + BitVec.ofNat 64 (232 + 16 * j)) = (gE m i j).2) : GS m i (j + 1) d := fun e he => by
  rcases Nat.lt_or_ge e j with h' | h'
  · exact h e h'
  · obtain rfl : e = j := by omega
    exact ⟨h0, h1⟩

theorem gs_keep {m : MachineData} (hpre : Pre m) {i n : Nat} (hn : n ≤ 8) {d d' : DataMem} (h : GS m i n d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → p.toNat < (Fb m).toNat + 224 ∨ (Fb m).toNat + 224 + 16 * n ≤ p.toNat) : GS m i n d' :=
  fun e he => ⟨(keepF hpre hf (o := 224 + 16 * e) (by omega) fun p hp => by rcases hX p hp with h | h <;> omega).trans
    (h e he).1, (keepF hpre hf (o := 232 + 16 * e) (by omega) fun p hp => by
      rcases hX p hp with h | h <;> omega).trans (h e he).2⟩

theorem rd_keep {m : MachineData} (hpre : Pre m) {i : Nat} {d d' : DataMem} (h : RD m i d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → p.toNat < (Fb m).toNat + 480 ∨ (Fb m).toNat + 608 ≤ p.toNat) : RD m i d' :=
  fun e he c hc => (keepF hpre hf (o := 480 + (16 * e + 8 * c)) (by omega) fun p hp => by
    rcases hX p hp with h | h <;> omega).trans (h e he c hc)

/-- At the read of `G`'s coefficient `c + j`, inside the lane. -/
structure P134 (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 134)
  af : AF m i st
  rbx : st.data.regs.get64 .rbx = (gl m i).1
  r15 : st.data.regs.get64 .r15 = (gl m i).2
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (16 * j)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 j
  r8 : st.data.regs.get64 .r8 = lnP m
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (cI m i + j)
  hin : cI m i + j < (gl m i).2.toNat
  rd : RD m i st.data.dmem
  gs : GS m i j st.data.dmem

/-- The `G` lane's element `x`: inside `self`'s buffer, apart from the frame and the output. -/
theorem elemG {m : MachineData} (hpre : Pre m) {i x : Nat} (hs : stk m = false) (hin : x < (gl m i).2.toNat) :
    let el := (gl m i).1 + BitVec.ofNat 64 (16 * x)
    (vP m).toNat ≤ el.toNat ∧ el.toNat + 16 ≤ (vP m).toNat + vN m ∧ Apart (Fb m) 1280 el 16 ∧ NoWrap el 16 := by
  intro el
  obtain ⟨hga, g1, g2, g3, g4, g5, g6⟩ := gp hpre
  have hsub : ((gl m i).1 = 8 ∧ (gl m i).2 = 0) ∨ ((vP m).toNat ≤ (gl m i).1.toNat ∧
      (gl m i).1.toNat + 16 * (gl m i).2.toNat ≤ (vP m).toNat + vN m) := fl_sub hpre hs _
  obtain ⟨h1, h2⟩ : (vP m).toNat ≤ (gl m i).1.toNat ∧
      (gl m i).1.toNat + 16 * (gl m i).2.toNat ≤ (vP m).toNat + vN m := by
    rcases hsub with ⟨-, h⟩ | h
    · rw [h, show (0 : BitVec 64).toNat = 0 from rfl] at hin
      omega
    · exact h
  have v0 := hpre.vNw
  have vK := hpre.vK
  unfold NoWrap at v0
  unfold Apart at vK
  have hel : el.toNat = (gl m i).1.toNat + 16 * x := toNat_add_ofNat _ _ (by omega)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · unfold Apart; omega
  · unfold NoWrap; omega

end

end

end X86.Pilot.NC33Model
