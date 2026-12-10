module

public import NativeRustcVmX64.Field.EqKernelScaled.Exec
public import NativeRustcVmX64.Spec.Scaled
public import NativeRustcVm.Arrays.EqKernel
public import NativeRustcVm.MemLemmas

/-!
# `eq_kernel_scaled` on x86-64: the model and the body

The kernel after `i` coordinates (`KS`: `eq_kernel`'s of the first `min |point| 8`, then a level
per coordinate, `stepK`, its products by `Scaled.fill` of the coordinate), its sizes, the last
(`KS_np`: `eqKernelScaled`). A pair's halves (`halfF`). The body (`BK`: the pushed registers in
the frame, memory as at the entry but in `out`, the `Scaled` and the stack, every mapped byte
still there) and how blocks and calls keep it.
-/

namespace NativeRustcVmX64.Field.EqKernelScaled

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Vm.FieldEqKernelScaled
  NativeRustcVmX64.Field NativeRustcVmX64.Arrays
open NativeRustcVm (ewsOf ewOf EWsAt EWAt WordAt)

@[expose] public section

/-- `point`. -/
abbrev pt (m : MachineData) : BitVec 64 := reg m .rdi
/-- `|point|`. -/
abbrev np (m : MachineData) : Nat := (reg m .rsi).toNat
/-- `out`. -/
abbrev out (m : MachineData) : BitVec 64 := reg m .rdx
/-- `|out|`. -/
abbrev len (m : MachineData) : Nat := (reg m .rcx).toNat
/-- The `Scaled`. -/
abbrev sc (m : MachineData) : BitVec 64 := reg m .r8
/-- The frame's base. -/
abbrev fb (m : MachineData) : BitVec 64 := stackBelow m 96
/-- `point`'s coordinates. -/
abbrev pts (m : MachineData) : List EW := ewsOf m.dmem (pt m) (np m)
/-- The coordinates `eq_kernel` takes. -/
abbrev plain (m : MachineData) : Nat := min (np m) 8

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

/-- **The body**: the pushes in the frame, memory as at the entry outside `Out`. -/
structure BK (m0 st : MachineData) : Prop where
  frame : SlotsAt st.dmem (fb m0) m0 EqKernelScaled.slots
  same : ∀ p, ¬Out m0 p → st.dmem.get? p = m0.dmem.get? p
  kept : Kept m0.dmem st.dmem

/-- A pair's low half after `j` pairs. -/
def halfF (f : EW → EW) (K : List EW) (j : Nat) : List EW := (K.take j).map f ++ K.drop j

end

public section

theorem eqKernelScaledStack_eq : eqKernelScaledStack = 352 := rfl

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
    KS m (np m) = eqKernelScaled (NativeRustcVmX64.slice m (pt m) (NativeRustcX64.reg m .rsi)) := by
  have hP : NativeRustcVmX64.slice m (pt m) (NativeRustcX64.reg m .rsi) = (pts m).toArray := rfl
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

end

/-! ## The numbers -/

public section

/-- The frame's words: the size, `out`'s second word, `point`'s end, `|out|`. -/
structure LocK (m0 : MachineData) (d : DataMem) : Prop where
  size : WordAt d (fb m0 + BitVec.ofNat 64 16) (UInt64.ofBitVec (BitVec.ofNat 64 (2 ^ np m0)))
  outw : WordAt d (fb m0 + BitVec.ofNat 64 24) (UInt64.ofBitVec (out m0 + BitVec.ofNat 64 8))
  pend : WordAt d (fb m0 + BitVec.ofNat 64 32) (UInt64.ofBitVec (pt m0 + BitVec.ofNat 64 (16 * np m0)))
  lenw : WordAt d (fb m0 + BitVec.ofNat 64 40) (UInt64.ofBitVec (reg m0 .rcx))

/-- The precondition's numbers: the regions don't wrap and are pairwise apart, the stack's. -/
structure Nums (m0 : MachineData) : Prop where
  np64 : np m0 < 64
  rsp : 352 ≤ (rspOf m0).toNat
  top : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  fbv : (fb m0).toNat = (rspOf m0).toNat - 96
  pw : (pt m0).toNat + 16 * np m0 ≤ 2 ^ 64
  ow : (out m0).toNat + 16 * len m0 ≤ 2 ^ 64
  cw : (sc m0).toNat + 22528 ≤ 2 ^ 64
  ps : (pt m0).toNat + 16 * np m0 ≤ (rspOf m0).toNat - 352 ∨ (rspOf m0).toNat + 8 ≤ (pt m0).toNat
  os : (out m0).toNat + 16 * len m0 ≤ (rspOf m0).toNat - 352 ∨ (rspOf m0).toNat + 8 ≤ (out m0).toNat
  cs : (sc m0).toNat + 22528 ≤ (rspOf m0).toNat - 352 ∨ (rspOf m0).toNat + 8 ≤ (sc m0).toNat
  po : (pt m0).toNat + 16 * np m0 ≤ (out m0).toNat ∨ (out m0).toNat + 16 * len m0 ≤ (pt m0).toNat
  cp : (sc m0).toNat + 22528 ≤ (pt m0).toNat ∨ (pt m0).toNat + 16 * np m0 ≤ (sc m0).toNat
  co : (sc m0).toNat + 22528 ≤ (out m0).toNat ∨ (out m0).toNat + 16 * len m0 ≤ (sc m0).toNat

theorem nums {m0 : MachineData} (hpre : EqKernelScaledPre m0) : Nums m0 := by
  obtain ⟨hS, h64, hP, hO, hap, hR, hOs, hcp, hco⟩ := hpre
  have hS1 : 352 ≤ (rspOf m0).toNat := by have := hS.1; rwa [eqKernelScaledStack_eq] at this
  have hb : (stackBelow m0 eqKernelScaledStack).toNat = (rspOf m0).toNat - 352 := by
    rw [eqKernelScaledStack_eq]; exact stackBelow_toNat hS1
  have hP2 := hP.2; have hO2 := hO.2; have hR2 := hR.2
  unfold OffStack Apart at hP2 hO2 hOs
  unfold Apart at hap hcp hco
  unfold NoWrap at hR2
  rw [hb, eqKernelScaledStack_eq] at hP2 hO2 hOs
  rw [NativeRustcVm.Field.scaledBytes_val] at hOs hcp hco hR2
  have := hS.2.1
  exact ⟨h64, hS1, hS.2.1, stackBelow_toNat (by omega), hP.1.2, hO.1.2, hR2,
    by simp only [pt, np]; omega, by simp only [out, len]; omega, by simp only [sc]; omega, hap, hcp,
    hco⟩

/-- An address of the stack's region below the frame's top is `Out`. -/
theorem out_stack {m0 : MachineData} (hn : Nums m0) {p : BitVec 64}
    (h1 : (rspOf m0).toNat - 352 ≤ p.toNat) (h2 : p.toNat < (rspOf m0).toNat) : Out m0 p := by
  refine Or.inr (Or.inr ?_)
  rw [eqKernelScaledStack_eq, Sym.inRange_iff (by rw [stackBelow_toNat hn.rsp]; have := hn.top; omega),
    stackBelow_toNat hn.rsp]
  exact ⟨h1, by omega⟩

/-- A frame byte is not one of `out`'s or the `Scaled`'s. -/
theorem frame_not {m0 : MachineData} (hn : Nums m0) {j : Nat} (hj : j < 104) :
    ¬InRange (out m0) (16 * len m0) (fb m0 + BitVec.ofNat 64 j) ∧
      ¬InRange (sc m0) NativeRustcVm.Field.scaledBytes (fb m0 + BitVec.ofNat 64 j) := by
  have e := toNat_add_ofNat (fb m0) j (by rw [hn.fbv]; have := hn.top; have := hn.rsp; omega)
  have := hn.rsp; have := hn.top; have := hn.os; have := hn.cs; have := hn.fbv; have := hn.ow
  have := hn.cw
  refine ⟨?_, ?_⟩
  · rw [Sym.inRange_iff (by omega), e]; omega
  · rw [NativeRustcVm.Field.scaledBytes_val, Sym.inRange_iff (by omega), e]; omega

/-- **A body kept**: the slots unchanged, memory unchanged outside `Out`. -/
theorem BK.step {m0 st st' : MachineData} (hb : BK m0 st)
    (hsl : ∀ j, 48 ≤ j → j < 96 →
      st'.dmem.get? (fb m0 + BitVec.ofNat 64 j) = st.dmem.get? (fb m0 + BitVec.ofNat 64 j))
    (hso : ∀ p, ¬Out m0 p → st'.dmem.get? p = st.dmem.get? p)
    (hk : Kept st.dmem st'.dmem) : BK m0 st' :=
  ⟨fun p hp i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      have := slots_ok p hp
      rw [addr_add, hsl _ (by omega) (by omega), ← addr_add]
      exact hb.frame p hp i (by simpa using hi),
    fun p hp ↦ (hso p hp).trans (hb.same p hp), fun p h ↦ hk p (hb.kept p h)⟩

theorem LocK.congr {m0 : MachineData} {d d' : DataMem} (hl : LocK m0 d)
    (h : ∀ j, 16 ≤ j → j < 48 →
      d'.get? (fb m0 + BitVec.ofNat 64 j) = d.get? (fb m0 + BitVec.ofNat 64 j)) : LocK m0 d' :=
  have hw : ∀ {o : Nat} {w : UInt64}, 16 ≤ o → o + 8 ≤ 48 →
      WordAt d (fb m0 + BitVec.ofNat 64 o) w → WordAt d' (fb m0 + BitVec.ofNat 64 o) w :=
    fun h1 h2 hw ↦ wordAt_congr hw fun i hi ↦ by rw [addr_add, h _ (by omega) (by omega), ← addr_add]
  ⟨hw (by omega) (by omega) hl.size, hw (by omega) (by omega) hl.outw,
    hw (by omega) (by omega) hl.pend, hw (by omega) (by omega) hl.lenw⟩

/-- A frame block: writes in region 0 from `16` to below `48` keep the body; the bytes outside
those are the block's start's. -/
theorem frame_block [Labels] {m0 st m : MachineData} {S : SState}
    (hm : Match (frameEnv m0 st 96) S m) (hwf : (frameEnv m0 st 96).WF)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 48) {p : BitVec 64}
    (hp : ¬((fb m0).toNat + 16 ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 48)) :
    m.dmem.get? p = st.dmem.get? p :=
  hm.get?_mem0 hwf fun ⟨w, hw', b, sz, hb, hlo, hhi⟩ ↦ by
    obtain ⟨hr, h16, hoff⟩ := hw w hw'
    rw [hr] at hb
    change some (fb m0, 104) = some (b, sz) at hb
    cases hb
    exact hp ⟨by omega, by omega⟩

theorem BK.of_frame [Labels] {m0 st m : MachineData} {S : SState} (hn : Nums m0) (hb : BK m0 st)
    (hm : Match (frameEnv m0 st 96) S m) (hwf : (frameEnv m0 st 96).WF)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 48) : BK m0 m := by
  have := hn.rsp; have := hn.top; have := hn.fbv
  refine hb.step (fun j h1 h2 ↦ frame_block hm hwf hw ?_) (fun p hp ↦ frame_block hm hwf hw ?_)
    (hm.kept hwf)
  · rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rintro ⟨h1, h2⟩
    exact hp (out_stack hn (by omega) (by omega))

/-- A callee's stack below the frame. -/
theorem stackOk_call {m0 st : MachineData} (hn : Nums m0) (hS : StackOk m0 eqKernelScaledStack)
    (hk : Kept m0.dmem st.dmem) (hrsp : rspOf st = fb m0) {Sc : Nat} (hSc : Sc ≤ 256) :
    StackOk st Sc := by
  have := hn.rsp; have := hn.top; have := hn.fbv
  refine ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun i hi ↦ hk _ ?_⟩
  have hm := hS.2.2 (352 - 96 - Sc + i) (by rw [eqKernelScaledStack_eq]; omega)
  have e1 : (rspOf m0 - BitVec.ofNat 64 eqKernelScaledStack).toNat = (rspOf m0).toNat - 352 := by
    rw [eqKernelScaledStack_eq]; exact stackBelow_toNat hn.rsp
  have e2 : (rspOf st - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 96 - Sc := by
    show (stackBelow st Sc).toNat = _
    rw [stackBelow_toNat (show Sc ≤ (rspOf st).toNat by rw [hrsp]; omega), hrsp]; omega
  have e : rspOf m0 - BitVec.ofNat 64 eqKernelScaledStack + BitVec.ofNat 64 (352 - 96 - Sc + i) =
      rspOf st - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), e1, e2]
    omega
  rwa [e] at hm

/-- The callee's stack in our numbers. -/
theorem callee_range {m0 st : MachineData} (hn : Nums m0) (hrsp : rspOf st = fb m0) {Sc : Nat}
    (hSc : Sc ≤ 256) {p : BitVec 64} (h : InRange (stackBelow st Sc) Sc p) :
    (rspOf m0).toNat - 352 ≤ p.toNat ∧ p.toNat < (fb m0).toNat := by
  have := hn.rsp; have := hn.top; have := hn.fbv
  have hb : (stackBelow st Sc).toNat = (fb m0).toNat - Sc := by
    rw [stackBelow_toNat (by rw [hrsp]; omega), hrsp]
  rw [Sym.inRange_iff (by rw [hb]; omega), hb] at h
  omega

/-- **After a call**: memory changed only in `R` (inside `out` or the `Scaled`) and the callee's
stack keeps the body and the frame. -/
theorem BK.call {m0 st st' : MachineData} (hn : Nums m0) (hb : BK m0 st)
    (hrsp : rspOf st = fb m0) {Sc : Nat} (hSc : Sc ≤ 256) {R : BitVec 64 → Prop}
    (hR : ∀ p, R p → InRange (out m0) (16 * len m0) p ∨
      InRange (sc m0) NativeRustcVm.Field.scaledBytes p)
    (hso : SameOutside st.dmem st'.dmem (fun p ↦ R p ∨ InRange (stackBelow st Sc) Sc p))
    (hk : Kept st.dmem st'.dmem) :
    BK m0 st' ∧ ∀ j < 104, st'.dmem.get? (fb m0 + BitVec.ofNat 64 j) =
      st.dmem.get? (fb m0 + BitVec.ofNat 64 j) := by
  have hfr : ∀ j < 104, st'.dmem.get? (fb m0 + BitVec.ofNat 64 j) =
      st.dmem.get? (fb m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    refine hso _ fun h ↦ ?_
    rcases h with h | h
    · rcases hR _ h with h' | h'
      · exact (frame_not hn hj).1 h'
      · exact (frame_not hn hj).2 h'
    · have hc := callee_range hn hrsp hSc h
      have := hn.top; have := hn.rsp; have := hn.fbv
      rw [toNat_add_ofNat (fb m0) j (by omega)] at hc
      omega
  refine ⟨hb.step (fun j _ h2 ↦ hfr j (by omega)) (fun p hp ↦ hso p fun h ↦ hp ?_) hk, hfr⟩
  rcases h with h | h
  · rcases hR _ h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · have := callee_range hn hrsp hSc h
    have := hn.fbv; have := hn.rsp
    exact out_stack hn (by omega) (by omega)

/-- The bytes outside `Out` the body has kept are the entry's: `point`'s. -/
theorem BK.pt_same {m0 st : MachineData} (hn : Nums m0) (hb : BK m0 st) {j : Nat}
    (hj : j < 16 * np m0) : st.dmem.get? (pt m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (pt m0 + BitVec.ofNat 64 j) := by
  refine hb.same _ fun h ↦ ?_
  have e := toNat_add_ofNat (pt m0) j (by have := hn.pw; omega)
  have := hn.pw; have := hn.ow; have := hn.cw; have := hn.ps; have := hn.po; have := hn.cp
  have := hn.rsp; have := hn.top
  rcases h with h | h | h
  · rw [Sym.inRange_iff (by omega), e] at h; omega
  · rw [NativeRustcVm.Field.scaledBytes_val, Sym.inRange_iff (by omega), e] at h; omega
  · rw [eqKernelScaledStack_eq, Sym.inRange_iff (by rw [stackBelow_toNat hn.rsp]; omega),
      stackBelow_toNat hn.rsp, e] at h
    omega

/-- `point`'s coordinate `i`, read in a body. -/
theorem BK.coord {m0 st : MachineData} (hn : Nums m0) (hb : BK m0 st) {i : Nat} (hi : i < np m0) :
    ewOf st.dmem (pt m0 + BitVec.ofNat 64 (16 * i)) = (pts m0)[i]'(by simp; exact hi) := by
  rw [NativeRustcVm.getElem_ewsOf]
  exact NativeRustcVm.ewOf_congr fun j hj ↦ by
    rw [NativeRustcVm.addr_add]; exact hb.pt_same hn (by omega)

end

end NativeRustcVmX64.Field.EqKernelScaled
