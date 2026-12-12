module

public import NativeRustcVmArm.Field.EqKernelScaled.Exec
public import NativeRustcVmArm.Spec.Scaled
public import NativeRustcVmArm.Basic
public import NativeRustcVm.Arrays.EqKernel
public import NativeRustcVm.MemLemmas

/-!
# `eq_kernel_scaled` on AArch64: the model and the body

The kernel after `i` coordinates (`KS`: `eq_kernel`'s of the first `min |point| 8`, then a level
per coordinate, `stepK`, its products by `Scaled.fill` of the coordinate), its sizes, the last
(`KS_np`: `eqKernelScaled`). A pair's halves (`halfF`). The precondition's numbers (`Nums`). The
body (`BK`: SP the frame's base, the saved registers in the frame, memory as at the entry but in
`out`, the `Scaled` and the stack, every mapped byte still there) and how blocks and calls keep it.
-/

namespace NativeRustcVmArm.Field.EqKernelScaled

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.FieldEqKernelScaled
  NativeRustcVmArm.Arrays
open NativeRustcVm (ewsOf ewOf EWsAt EWAt WordAt)

@[expose] public section

/-- `point`. -/
abbrev pt (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
/-- `|point|`. -/
abbrev np (m : MachineData) : Nat := m.regs.X1.toNat
/-- `out`. -/
abbrev out (m : MachineData) : BitVec 64 := m.regs.X2.toBitVec
/-- `|out|`. -/
abbrev len (m : MachineData) : Nat := m.regs.X3.toNat
/-- The `Scaled`. -/
abbrev sc (m : MachineData) : BitVec 64 := m.regs.X4.toBitVec
/-- The frame's base. -/
abbrev fb (m : MachineData) : BitVec 64 := stackBelow m 112
/-- `point`'s coordinates. -/
abbrev pts (m : MachineData) : List EW := ewsOf m.dmem (pt m) (np m)
/-- The coordinates `eq_kernel` takes. -/
abbrev plain (m : MachineData) : Nat := min (np m) 8
/-- Coordinate `i`. -/
abbrev rr (m : MachineData) (i : Nat) : EW := (pts m).getD i 0
/-- A level's low entry: `lo + r·lo`. -/
abbrev fL (r : EW) (lo : EW) : EW := lo + (Scaled.fill r).mul lo

/-- A level by `Scaled`: `out.map (lo + r·lo) ++ out.map (r·lo)`. -/
def stepK (r : EW) (o : Array EW) : Array EW :=
  o.map (fun lo ↦ lo + (Scaled.fill r).mul lo) ++ o.map (Scaled.fill r).mul

/-- The kernel of the first `i` coordinates. -/
def KS (m : MachineData) (i : Nat) : Array EW :=
  (((pts m).drop (plain m)).take (i - plain m)).foldl (fun o r ↦ stepK r o)
    (eqKernel ((pts m).take (plain m)).toArray)

/-- The bytes the function may change. -/
def Out (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (out m) (16 * len m) p ∨ InRange (sc m) NativeRustcVm.Field.scaledBytes p ∨
    InRange (stackBelow m eqKernelScaledStack) eqKernelScaledStack p

/-- **The body**: SP the frame's base, the saved registers in the frame, memory as at the entry
outside `Out`. -/
structure BK (m0 st : MachineData) : Prop where
  sp : st.regs.SP.toBitVec = fb m0
  frame : SlotsAt st.dmem (fb m0) m0 EqKernelScaled.slots
  same : ∀ p, ¬Out m0 p → st.dmem.get? p = m0.dmem.get? p
  kept : Kept m0.dmem st.dmem

/-- A pair's low half after `j` pairs. -/
def halfF (f : EW → EW) (K : List EW) (j : Nat) : List EW := (K.take j).map f ++ K.drop j

end

public section

theorem eqKernelScaledStack_eq : eqKernelScaledStack = 816 := rfl

/-! ## The model -/

theorem KS_plain (m : MachineData) : KS m (plain m) = eqKernel ((pts m).take (plain m)).toArray := by
  simp [KS]

theorem KS_succ (m : MachineData) {i : Nat} (h1 : plain m ≤ i) (h2 : i < np m) :
    KS m (i + 1) = stepK ((pts m)[i]'(by simp; exact h2)) (KS m i) := by
  unfold KS
  rw [show i + 1 - plain m = (i - plain m) + 1 by omega, List.take_add_one, List.foldl_append,
    List.getElem?_drop, show plain m + (i - plain m) = i by omega,
    List.getElem?_eq_getElem (by simp; exact h2)]
  rfl

theorem size_stepK (r : EW) (o : Array EW) : (stepK r o).size = 2 * o.size := by
  simp [stepK]; omega

theorem size_KS (m : MachineData) {i : Nat} (h1 : plain m ≤ i) (h2 : i ≤ np m) :
    (KS m i).size = 2 ^ i := by
  induction i, h1 using Nat.le_induction with
  | base =>
    rw [KS_plain, NativeRustcVm.size_eqKernel, List.size_toArray, List.length_take,
      NativeRustcVm.length_ewsOf]
    congr 1; omega
  | succ i hi ih => rw [KS_succ m hi (by omega), size_stepK, ih (by omega), Nat.pow_succ]; ring

theorem KS_np (m : MachineData) :
    KS m (np m) = eqKernelScaled (slice m m.regs.X0 m.regs.X1) := by
  have hP : slice m m.regs.X0 m.regs.X1 = (pts m).toArray := rfl
  have hl : (pts m).length = np m := NativeRustcVm.length_ewsOf _ _ _
  have e1 : (pts m).toArray.extract (plain m) (np m) = ((pts m).drop (plain m)).toArray := by
    apply Array.ext'
    simp only [List.toList_toArray, Array.toList_extract, List.extract_eq_take_drop]
    exact List.take_of_length_le (by simp)
  have e2 : (pts m).toArray.extract 0 (plain m) = ((pts m).take (plain m)).toArray := by
    apply Array.ext'
    simp [List.extract_eq_take_drop]
  simp only [eqKernelScaled, hP, List.size_toArray, hl, show min (np m) scaledLog = plain m from rfl]
  rw [e1, e2, KS, List.foldl_toArray',
    List.take_of_length_le (l := List.drop (plain m) (pts m)) (by simp)]
  all_goals rfl

theorem rr_eq (m : MachineData) {i : Nat} (h : i < np m) :
    rr m i = (pts m)[i]'(by simp; exact h) := by
  simp only [rr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (pts m).length by
    simp; exact h), Option.getD_some]

theorem length_KS (m : MachineData) {i : Nat} (h1 : 8 ≤ i) (h2 : i ≤ np m) :
    (KS m i).toList.length = 2 ^ i := by
  rw [Array.length_toList, size_KS m (by simp only [plain]; omega) h2]

/-- A level's kernel: the low halves, then the high. -/
theorem KS_succ_list (m : MachineData) {i : Nat} (h1 : 8 ≤ i) (h2 : i < np m) :
    (KS m (i + 1)).toList = (KS m i).toList.map (fL (rr m i)) ++
      (KS m i).toList.map (Scaled.fill (rr m i)).mul := by
  rw [KS_succ m (by simp only [plain]; omega) h2, ← rr_eq m h2]
  simp [stepK]

/-! ## A pair's halves -/

theorem length_halfF (f : EW → EW) (K : List EW) (j : Nat) : (halfF f K j).length = K.length := by
  simp [halfF]; omega

theorem halfF_zero (f : EW → EW) (K : List EW) : halfF f K 0 = K := by simp [halfF]

theorem halfF_len (f : EW → EW) (K : List EW) : halfF f K K.length = K.map f := by
  simp [halfF]

theorem halfF_split (f : EW → EW) (K : List EW) {j : Nat} (h : j < K.length) :
    halfF f K j = (K.take j).map f ++ ([K[j]] ++ K.drop (j + 1)) := by
  unfold halfF
  rw [List.singleton_append, List.drop_eq_getElem_cons h]

theorem halfF_succ_split (f : EW → EW) (K : List EW) {j : Nat} (h : j < K.length) :
    halfF f K (j + 1) = (K.take j).map f ++ ([f K[j]] ++ K.drop (j + 1)) := by
  unfold halfF
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.map_append,
    List.map_singleton, List.append_assoc]

/-! ## The numbers -/

/-- The precondition's numbers: the regions don't wrap and are pairwise apart, the stack's. -/
structure Nums (m0 : MachineData) : Prop where
  np14 : np m0 ≤ 14
  sp : 816 ≤ m0.regs.SP.toNat
  al : m0.regs.SP.toNat % 16 = 0
  fbv : (fb m0).toNat = m0.regs.SP.toNat - 112
  pw : (pt m0).toNat + 16 * np m0 ≤ 2 ^ 64
  ow : (out m0).toNat + 16 * len m0 ≤ 2 ^ 64
  cw : (sc m0).toNat + 22528 ≤ 2 ^ 64
  ps : (pt m0).toNat + 16 * np m0 ≤ m0.regs.SP.toNat - 816 ∨ m0.regs.SP.toNat ≤ (pt m0).toNat
  os : (out m0).toNat + 16 * len m0 ≤ m0.regs.SP.toNat - 816 ∨ m0.regs.SP.toNat ≤ (out m0).toNat
  cs : (sc m0).toNat + 22528 ≤ m0.regs.SP.toNat - 816 ∨ m0.regs.SP.toNat ≤ (sc m0).toNat
  po : (pt m0).toNat + 16 * np m0 ≤ (out m0).toNat ∨ (out m0).toNat + 16 * len m0 ≤ (pt m0).toNat
  cp : (sc m0).toNat + 22528 ≤ (pt m0).toNat ∨ (pt m0).toNat + 16 * np m0 ≤ (sc m0).toNat
  co : (sc m0).toNat + 22528 ≤ (out m0).toNat ∨ (out m0).toNat + 16 * len m0 ≤ (sc m0).toNat

theorem nums {m0 : MachineData} (hpre : EqKernelScaledPre m0) : Nums m0 := by
  obtain ⟨hS, h14, hP, hO, hap, hR, hOs, hcp, hco⟩ := hpre
  have hS1 : 816 ≤ m0.regs.SP.toNat := hS.2.1
  have hb : (stackBelow m0 eqKernelScaledStack).toNat = m0.regs.SP.toNat - 816 :=
    NativeRustcVmArm.stackBelow_toNat hS1
  have hP2 := hP.2; have hO2 := hO.2; have hR2 := hR.2
  unfold OffStack Apart at hP2 hO2 hOs
  unfold Apart at hap hcp hco
  unfold NoWrap at hR2
  rw [hb, eqKernelScaledStack_eq] at hP2 hO2 hOs
  rw [NativeRustcVm.Field.scaledBytes_val] at hOs hcp hco hR2
  have := m0.regs.SP.toNat_lt
  exact ⟨h14, hS1, hS.1, NativeRustcVmArm.stackBelow_toNat (by omega), hP.1.2, hO.1.2, hR2,
    by simp only [pt, np]; omega, by simp only [out, len]; omega, by simp only [sc]; omega, hap,
    hcp, hco⟩

/-- A frame byte is not one of `out`'s or the `Scaled`'s. -/
theorem frame_not {m0 : MachineData} (hn : Nums m0) {j : Nat} (hj : j < 112) :
    ¬InRange (out m0) (16 * len m0) (fb m0 + BitVec.ofNat 64 j) ∧
      ¬InRange (sc m0) NativeRustcVm.Field.scaledBytes (fb m0 + BitVec.ofNat 64 j) := by
  have := m0.regs.SP.toNat_lt
  have e := toNat_add_ofNat (fb m0) j (by rw [hn.fbv]; omega)
  have := hn.sp; have := hn.os; have := hn.cs; have := hn.fbv; have := hn.ow
  have := hn.cw
  refine ⟨?_, ?_⟩
  · rw [Sym.inRange_iff (by omega), e]; omega
  · rw [NativeRustcVm.Field.scaledBytes_val, Sym.inRange_iff (by omega), e]; omega

/-- An address of the stack below the entry's SP is `Out`. -/
theorem out_stack {m0 : MachineData} (hn : Nums m0) {p : BitVec 64}
    (h1 : m0.regs.SP.toNat - 816 ≤ p.toNat) (h2 : p.toNat < m0.regs.SP.toNat) : Out m0 p := by
  have := m0.regs.SP.toNat_lt
  refine Or.inr (Or.inr ?_)
  rw [eqKernelScaledStack_eq, Sym.inRange_iff
    (by rw [NativeRustcVmArm.stackBelow_toNat hn.sp]; omega), NativeRustcVmArm.stackBelow_toNat hn.sp]
  exact ⟨h1, by omega⟩

theorem slots_range : ∀ p ∈ EqKernelScaled.slots, 16 ≤ p.1 ∧ p.1 + 8 ≤ 112 := by decide

/-- **A body kept**: SP, the slots unchanged, memory unchanged outside `Out`. -/
theorem BK.step {m0 st st' : MachineData} (hb : BK m0 st)
    (hsp : st'.regs.SP = st.regs.SP)
    (hsl : ∀ j, 16 ≤ j → j < 112 →
      st'.dmem.get? (fb m0 + BitVec.ofNat 64 j) = st.dmem.get? (fb m0 + BitVec.ofNat 64 j))
    (hout : ∀ p, ¬Out m0 p → st'.dmem.get? p = st.dmem.get? p) (hk : Kept st.dmem st'.dmem) :
    BK m0 st' := by
  refine ⟨by rw [hsp]; exact hb.sp, fun p hp i hi ↦ ?_, fun p hp ↦ (hout p hp).trans (hb.same p hp),
    fun p h ↦ hk p (hb.kept p h)⟩
  have : 16 ≤ p.1 ∧ p.1 + 8 ≤ 112 := slots_range p hp
  simp only [List.length_map, List.length_range] at hi
  rw [addr_add, hsl _ (by omega) (by omega), ← addr_add]
  exact hb.frame p hp i (by simpa using hi)

/-- The frame's bytes are `Out`. -/
theorem frame_out {m0 : MachineData} (hn : Nums m0) {p : BitVec 64}
    (h : (fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 112) : Out m0 p := by
  have := hn.fbv; have := hn.sp
  exact out_stack hn (by omega) (by omega)

/-- **A call** using `C` bytes below the frame keeps the body and the frame. -/
theorem BK.call {m0 st st' : MachineData} (hn : Nums m0) (hb : BK m0 st) {C : Nat} (hC : C ≤ 704)
    (hso : SameOutside st.dmem st'.dmem (InRange (stackBelow st C) C)) (hsv : Saved st st') :
    BK m0 st' ∧ ∀ p, ¬(m0.regs.SP.toNat - 816 ≤ p.toNat ∧ p.toNat < (fb m0).toNat) →
      st'.dmem.get? p = st.dmem.get? p := by
  have := m0.regs.SP.toNat_lt
  have hfb := hn.fbv; have := hn.sp
  have hin : ∀ p, InRange (stackBelow st C) C p →
      m0.regs.SP.toNat - 816 ≤ p.toNat ∧ p.toNat < (fb m0).toNat := fun p h ↦ by
    have hst : (stackBelow st C).toNat = (fb m0).toNat - C := by
      unfold stackBelow
      rw [hb.sp, toNat_sub_ofNat (by omega)]
    rw [Sym.inRange_iff (by rw [hst]; omega), hst] at h
    omega
  have hkeep : ∀ p, ¬(m0.regs.SP.toNat - 816 ≤ p.toNat ∧ p.toNat < (fb m0).toNat) →
      st'.dmem.get? p = st.dmem.get? p := fun p h ↦ hso p fun h' ↦ h (hin p h')
  refine ⟨hb.step (UInt64.toBitVec_inj.mp (by rw [hsv.2.1])) (fun j h1 h2 ↦ hkeep _ ?_)
    (fun p hp ↦ hkeep p fun h ↦ hp (out_stack hn h.1 (by omega))) hsv.2.2, hkeep⟩
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The `Scaled` where its bytes are unchanged. -/
theorem scaledAt_congr {d d' : DataMem} {p : BitVec 64} {s : Scaled}
    (h : NativeRustcVm.Field.ScaledAt d p s)
    (he : ∀ x < 22528, d'.get? (p + BitVec.ofNat 64 x) = d.get? (p + BitVec.ofNat 64 x)) :
    NativeRustcVm.Field.ScaledAt d' p s := by
  refine ⟨h.1, fun k hk ↦ ⟨(h.2 k hk).1, fun j hj ↦ ?_⟩⟩
  have hk' : k < 22 := by have := h.1; rw [this] at hk; exact hk
  have hsz : s.tables[k].size = 64 := (h.2 k hk).1
  have hj' : j < 16 * s.tables[k].size := by
    have := hj
    rw [length_flatMap_ewBytes, Array.length_toList] at this
    exact this
  rw [hsz] at hj'
  have e := (h.2 k hk).2 j hj
  rw [show NativeRustcVm.Field.scaledTableBytes = 1024 from rfl] at e ⊢
  rw [addr_add, he (1024 * k + j) (by omega), ← addr_add]
  exact e

theorem ewsAt_congr' {d d' : DataMem} {a : BitVec 64} {xs : List EW} (h : EWsAt d a xs)
    (he : ∀ j < 16 * xs.length, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) :
    EWsAt d' a xs := fun j hj ↦ by
  rw [he j (by rw [length_flatMap_ewBytes] at hj; exact hj)]; exact h j hj

end

end NativeRustcVmArm.Field.EqKernelScaled
