module

public import X86.Pilot.NC6Lem

/-!
# `New_call_6`: `pair_values`' arguments and what it writes
-/

namespace X86.Pilot.NC6Model

open X86.Sym X86.Cfg X86.Code.F.New_call_6 X86.Pilot.NC6Walks

@[expose] public section

theorem shl4 (x : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  omega

/-- The rows' pointer: `ptr + 16 w i`. -/
theorem r8_eval [Labels] {E : Env} {m : MachineData} {i : Nat} (h0 : E.load 2 0 8 = oP m)
    (h8 : E.load 2 8 8 = BitVec.ofNat 64 (wd m)) (hc : E.regs .rcx = BitVec.ofNat 64 i) : r8S.eval E = rowsA m i := by
  show BinOp.apply .add .W64 (E.load 2 0 8)
    (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (E.load 2 8 8) (E.regs .rcx)) (BitVec.ofNat 64 4)) = _
  rw [h0, h8, hc, mulN, shl4]
  rfl

/-- The rows' length: `min(w, len - w i)`. -/
theorem r9_eval [Labels] {E : Env} {m : MachineData} {i : Nat} (h8 : E.load 2 8 8 = BitVec.ofNat 64 (wd m))
    (h16 : E.load 2 16 8 = BitVec.ofNat 64 (oLen m)) (hc : E.regs .rcx = BitVec.ofNat 64 i)
    (hw : wd m * i ≤ oLen m) : r9S.eval E = BitVec.ofNat 64 (rowsL m i) := by
  have hl : oLen m < 2 ^ 64 := (vw m 16).isLt
  have hd : wd m < 2 ^ 64 := (vw m 8).isLt
  have hs : subS.eval E = BitVec.ofNat 64 (oLen m - wd m * i) := by
    show BinOp.apply .sub .W64 (E.load 2 16 8) (BinOp.apply .mul .W64 (E.load 2 8 8) (E.regs .rcx)) = _
    rw [h16, h8, hc, mulN, subN hw]
  show (if CmpOp.apply .ult .W64 (E.load 2 8 8) (subS.eval E) = true then E.load 2 8 8 else subS.eval E) = _
  rw [hs, h8, ultN, lt64 hd, lt64 (by omega)]
  unfold rowsL
  simp only [decide_eq_true_eq]
  split <;> (congr 1; omega)

section
variable [XHost] {P : PV}

/-- **What `pair_values` writes** lies in the stack or the chunk. -/
theorem wr_sub {m c : MachineData} (hpre : Pre P m) {i : Nat} (hs : Shape m i c) {q : BitVec 64}
    (h : PairValuesModel.Wr c q) : InRange (K m) 12528 q ∨ InRange (rowsA m i) (16 * rowsL m i) q := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have h9 : PairValuesModel.rowsN c = rowsL m i := by
    unfold PairValuesModel.rowsN
    rw [hs.r9]
    exact lt64 (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (vw m 8).isLt)
  rcases h with h | h | h
  · left
    unfold PairValuesModel.outP at h
    rw [hs.rdi, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    rw [inRange_iff (by omega)]
    omega
  · right
    unfold PairValuesModel.rowsP at h
    rwa [hs.r8, h9] at h
  · left
    unfold PairValuesModel.Wb at h
    rw [hs.rsp, inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)] at h
    rw [inRange_iff (by omega)]
    omega

/-- **The frame `pair_values` keeps**: below its result and from its result's end. -/
theorem notWr {m c : MachineData} (hpre : Pre P m) {i : Nat} (hi : i < lo m (eOf m)) (hs : Shape m i c)
    {q : BitVec 64} (h1 : (B m).toNat ≤ q.toNat) (h2 : q.toNat < (B m).toNat + 312)
    (h3 : q.toNat < (B m).toNat + 184 ∨ (B m).toNat + 248 ≤ q.toNat) : ¬PairValuesModel.Wr c q := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have h9 : PairValuesModel.rowsN c = rowsL m i := by
    unfold PairValuesModel.rowsN
    rw [hs.r9]
    exact lt64 (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (vw m 8).isLt)
  rintro (h | h | h)
  · unfold PairValuesModel.outP at h
    rw [hs.rdi, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  · unfold PairValuesModel.rowsP at h
    rw [hs.r8, h9] at h
    have hk : InRange (K m) 12536 q := by rw [inRange_iff hpre.kNw]; omega
    exact out_of_apart hpre.oK.symm hpre.kNw hpre.oNw hk (chunk_sub hpre hi h)
  · unfold PairValuesModel.Wb at h
    rw [hs.rsp, inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)] at h
    omega

/-- A frame word through `pair_values`. -/
theorem word_pv {m c : MachineData} (hpre : Pre P m) {i : Nat} (hi : i < lo m (eOf m)) (hs : Shape m i c)
    {d d' : DataMem} (hf : SameOutside d d' (PairValuesModel.Wr c)) {o : Nat} (ho : o + 8 ≤ 312)
    (ho' : o + 8 ≤ 184 ∨ 248 ≤ o) : word d' (B m + BitVec.ofNat 64 o) = word d (B m + BitVec.ofNat 64 o) := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  refine hf.word fun j hj => notWr hpre hi hs ?_ ?_ ?_ <;>
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] <;> omega

/-- **Done slots and rows** through `pair_values` for pair `i`, with pair `i`'s rows. -/
theorem done_pv {m c : MachineData} (hpre : Pre P m) {b i : Nat} (hb : b ≤ eOf m) (hi : i < lo m (eOf m))
    (hs : Shape m i c) {d d' : DataMem} (hd : Done P m d b i)
    (hf : SameOutside d d' (PairValuesModel.Wr c)) (hr : P.rows i d') : Done P m d' b (i + 1) := by
  have hd' := hd.keep hpre hb (Nat.le_of_lt hi) hf
    (fun b' h1 h2 q hq hsl => (wr_sub hpre hs hq).elim
      (fun hk => (inK_not hpre hk).1 (slot_sub hpre h1 (by omega) hsl))
      fun hc => slot_not_out hpre (slot_sub hpre h1 (by omega) hsl) (chunk_sub hpre hi hc))
    fun i' h1' h2' q hq hc => (wr_sub hpre hs hq).elim (fun hk => (inK_not hpre hk).2 (chunk_sub hpre (by omega) hc))
      fun hc' => chunk_disj hpre h2' hi hc hc'
  exact ⟨hd'.slot, fun i' h1' h2' => (Nat.lt_succ_iff_lt_or_eq.mp h2').elim (hd'.rows i' h1') fun h => h ▸ hr⟩

/-- The frame through `pair_values` for pair `i`. -/
theorem fr_pv {m c : MachineData} (hpre : Pre P m) {i : Nat} (h1 : lo m (sOf m) ≤ i) (hi : i < lo m (eOf m))
    (hs : Shape m i c) {d d' : DataMem} (hf : SameOutside m.dmem d (XT m))
    (hf' : SameOutside d d' (PairValuesModel.Wr c)) : SameOutside m.dmem d' (XT m) :=
  (hf.trans hf').mono fun _ h => h.elim id fun h => (wr_sub hpre hs h).elim .inl
    fun hc => .inr (.inr ⟨i, h1, hi, hc⟩)

end

end

end X86.Pilot.NC6Model
