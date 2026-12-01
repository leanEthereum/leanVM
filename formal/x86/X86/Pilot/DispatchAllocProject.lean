module

public import X86.Pilot.DispatchAlloc
public import X86.Pilot.NC35Model

/-!
# `Terms::project`'s dispatch, through `ADispatchSpec`

`Terms::project` calls `dispatch(n, New_call_35, &closure)`; each index's task stores a `Vec<F128>` in a fresh live
block (`NC35Model`). Its family (`fam V`): stack `AllocModel.stack + 8192`, inputs the closure's 56 bytes, range
`s..e`'s outputs its slots of 24 bytes from the closure's word 48, its result `NC35Model.Post`. From what
`Terms::project` knows at the call (`At`), the task's contract with the registry's effect (`PostR`: `NC35Model.Post`
and `RegKept`) gives `TasksA (fam V) m` (`tasks`), and the rest of `APre` follows (`apre`).

`NC35Model.Post` does not state `RegKept` (it lets the registry change anywhere); the body's end (`NC35Model.At852.lv`)
does for each index, so the contract can export it.
-/

namespace X86.Pilot.DispatchAllocProject

open X86 X86.Sym X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.End (stackWin)

@[expose] public section

variable [AllocModel]

/-! ## The family -/

/-- Closure word `o` at the dispatch entry. -/
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (dataOf m + BitVec.ofNat 64 o)
def outB (m : MachineData) : BitVec 64 := cw m 48
/-- Output slot `b`. -/
def outD (m : MachineData) (b : Nat) : BitVec 64 := outB m + BitVec.ofNat 64 (24 * b)

/-- `New_call_35`'s postcondition with the registry's effect. -/
def PostR (V : MachineData → Nat → Nat → BitVec 64) (m m' : MachineData) : Prop :=
  NC35Model.Post V m m' ∧ RegKept m m'

/-- **The task family.** -/
def fam (V : MachineData → Nat → Nat → BitVec 64) : Family where
  S := stack + 8192
  ro := fun m p ↦ InRange (dataOf m) 56 p
  out := fun m s e p ↦ InRange (outD m s) (24 * (e - s)) p
  post := fun _ _ _ m1 m1' ↦ NC35Model.Post V m1 m1'

/-- **What `Terms::project` knows at the call**: the closure and the slots mapped, not wrapping, apart from each other
and from the registry. -/
structure At (m : MachineData) : Prop where
  cMap : Mapped m.dmem (dataOf m) 56
  cNw : NoWrap (dataOf m) 56
  oMap : Mapped m.dmem (outB m) (24 * nOf m)
  oNw : NoWrap (outB m) (24 * nOf m)
  oC : Apart (outB m) (24 * nOf m) (dataOf m) 56
  oG : Apart (outB m) (24 * nOf m) base size
  cG : Apart (dataOf m) 56 base size

/-! ## The task's entry -/

section
variable {V : MachineData → Nat → Nat → BitVec 64} {m m1 : MachineData} {s e : Nat}

theorem e8 : stack + 8192 + 8 = stack + 8200 := by omega

/-- The task's stack is `NC35Model.Z`'s. -/
theorem stk {p : BitVec 64} (h : InRange (NC35Model.Z m1) (stack + 8200) p) :
    InRange (stackWin (fam V).S m1) ((fam V).S + 8) p := by
  show InRange (stackWin (stack + 8192) m1) (stack + 8192 + 8) p
  rw [e8]
  exact h

omit [AllocModel] in
theorem nlt (m : MachineData) : nOf m < 2 ^ 64 := (reg m .rdi).isLt

theorem sOf_eq (hi : TaskInA (fam V) m s e m1) (hs : s < e) (he : e ≤ nOf m) : NC35Model.sOf m1 = s := by
  have := nlt m
  unfold NC35Model.sOf
  rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.toIn.start, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)

theorem eOf_eq (hi : TaskInA (fam V) m s e m1) (he : e ≤ nOf m) : NC35Model.eOf m1 = e := by
  have := nlt m
  unfold NC35Model.eOf
  rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.toIn.stop, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)

theorem clOf_eq (hi : TaskInA (fam V) m s e m1) : NC35Model.clOf m1 = dataOf m := hi.toIn.data

/-- The slots the task writes are the dispatch entry's. -/
theorem outE_eq (hA : At m) (hi : TaskInA (fam V) m s e m1) (b : Nat) : NC35Model.outE m1 b = outD m b := by
  have h : NC35Model.outP m1 = outB m := by
    unfold NC35Model.outP NC35Model.cw outB cw
    rw [clOf_eq hi]
    exact word_of_agree hA.cNw (o := 48) (by omega) fun p hp ↦ hi.toIn.shared p (Or.inl hp)
  unfold NC35Model.outE outD
  rw [h]

/-- The range's slots inside the whole output. -/
theorem out_part (hA : At m) (hs : s < e) (he : e ≤ nOf m) :
    NoWrap (outD m s) (24 * (e - s)) ∧ (outD m s).toNat = (outB m).toNat + 24 * s := by
  have h := hA.oNw
  unfold NoWrap at h ⊢
  have e1 : (outD m s).toNat = (outB m).toNat + 24 * s := frame_nat h (by omega)
  exact ⟨by rw [e1]; omega, e1⟩

/-- **The task's precondition at every range's entry.** -/
theorem pre_of (hA : At m) (hi : TaskInA (fam V) m s e m1) (hs : s < e) (he : e ≤ nOf m) : NC35Model.Pre m1 := by
  have hs1 := sOf_eq hi hs he
  have he1 := eOf_eq hi he
  obtain ⟨onw, -⟩ := out_part hA hs he
  have knw := stack_nw hi.toIn.stack
  obtain ⟨klo, -, kmap⟩ := hi.toIn.stack
  have kg := hi.regApart
  have oM : Mapped m.dmem (outD m s) (24 * (e - s)) := Mapped.shift hA.oMap (by
    have : 24 * s + 24 * (e - s) = 24 * e := by omega
    have : 24 * e ≤ 24 * nOf m := by omega
    omega)
  have agO : ∀ p, InRange (outD m s) (24 * (e - s)) p → m1.dmem.get? p = m.dmem.get? p :=
    fun p hp ↦ hi.toIn.shared p (Or.inr hp)
  refine ⟨klo, ?_, ?_, ?_, hi.toIn.df, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e8]; exact kmap
  · rw [← e8]; exact knw
  · rw [← e8]; exact kg
  · rw [hs1, he1, outE_eq hA hi]; exact mapped_of_agree oM onw agO
  · rw [hs1, he1, outE_eq hA hi]; exact onw
  · rw [hs1, he1, outE_eq hA hi]
    exact apart_of_notIn (by omega) (by omega) fun p hp hk ↦ hi.toIn.apart p (stk hk) (Or.inr hp)
  · rw [hs1, he1, outE_eq hA hi]
    exact frame_apart_out hA.oG hA.oNw (by
      have : 24 * s + 24 * (e - s) = 24 * e := by omega
      have : 24 * e ≤ 24 * nOf m := by omega
      omega) (by omega)
  · rw [clOf_eq hi]; exact mapped_of_agree hA.cMap hA.cNw fun p hp ↦ hi.toIn.shared p (Or.inl hp)
  · rw [clOf_eq hi]; exact hA.cNw
  · rw [clOf_eq hi]
    exact apart_of_notIn (by decide) (by omega) fun p hp hk ↦ hi.toIn.apart p (stk hk) (Or.inl hp)

/-- **The task's postcondition is its return in the family.** -/
theorem out_of (hA : At m) (hi : TaskInA (fam V) m s e m1) (hs : s < e) (he : e ≤ nOf m) {m1' : MachineData}
    (hq : PostR V m1 m1') : TaskOutA (fam V) m s e m1 m1' := by
  obtain ⟨⟨hd, hf, hsv⟩, hr⟩ := hq
  refine ⟨⟨hd, hf, hsv⟩, hf.mono fun p hx ↦ ?_, hr, hsv⟩
  unfold NC35Model.XT at hx
  rw [sOf_eq hi hs he, eOf_eq hi he, outE_eq hA hi] at hx
  rcases hx with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl (stk h))
  · exact Or.inr (Or.inr (Or.inr h))

omit [AllocModel] in
/-- Ranges apart share no byte. -/
theorem not_both {a b p : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h1 : InRange a n p) (h2 : InRange b k p) : False := by
  rw [inRange_iff ha] at h1
  rw [inRange_iff hb] at h2
  unfold Apart at h
  omega

/-- A slot range's bytes, as addresses. -/
theorem out_iff (hA : At m) {s e : Nat} (hs : s < e) (he : e ≤ nOf m) {p : BitVec 64} :
    InRange (outD m s) (24 * (e - s)) p ↔ (outB m).toNat + 24 * s ≤ p.toNat ∧ p.toNat < (outB m).toNat + 24 * e := by
  obtain ⟨onw, e1⟩ := out_part hA hs he
  rw [inRange_iff onw, e1]
  have : 24 * s + 24 * (e - s) = 24 * e := by omega
  omega

end

/-! ## At the call -/

section
variable [XHostV]

/-- **`TasksA` from `New_call_35`'s contract** at the closure's code pointer. -/
theorem tasks {V : MachineData → Nat → Nat → BitVec 64} {m : MachineData} {a : Int64}
    (h35 : Spec a NC35Model.Pre (PostR V)) (hc : callOf m = a) (hA : At m) : TasksA (fam V) m := by
  subst hc
  exact tasksA_of h35 (fun _ _ _ hs he hi ↦ pre_of hA hi hs he) fun _ _ _ _ hs he hi hq ↦ out_of hA hi hs he hq

/-- **`APre` at the call**: the stack, its window apart from the closure, the slots and the registry. -/
theorem apre {V : MachineData → Nat → Nat → BitVec 64} {D : Nat} {m : MachineData} {a : Int64}
    (h35 : Spec a NC35Model.Pre (PostR V)) (hc : callOf m = a) (hA : At m) (hst : StackOk m (D + (stack + 8192)))
    (hal : (rspOf m).toNat % 16 = 8) (hdf : m.df = false)
    (hwin : ∀ p, InRange (stackWin (D + (stack + 8192)) m) (D + (stack + 8192) + 8) p →
      ¬ (InRange (dataOf m) 56 p ∨ InRange (outB m) (24 * nOf m) p))
    (hwg : Apart (stackWin (D + (stack + 8192)) m) (D + (stack + 8192) + 8) base size) : APre D (fam V) m := by
  have h0 : ∀ p, (fam V).out m 0 (nOf m) p → InRange (outB m) (24 * nOf m) p := fun p hp ↦ by
    have hn : 0 < nOf m := by
      rcases Nat.eq_zero_or_pos (nOf m) with h | h
      · exfalso
        show False
        have : InRange (outD m 0) (24 * (nOf m - 0)) p := hp
        rw [h] at this
        exact absurd this (by unfold InRange; omega)
      · exact h
    have := (out_iff hA hn (Nat.le_refl _)).mp hp
    rw [inRange_iff hA.oNw]
    omega
  refine ⟨hst, hal, hdf, fun p hp ho ↦ hwin p hp ?_, fun s e p hs he ho ↦ ⟨?_, ?_⟩, ?_, hwg, ?_, tasks h35 hc hA⟩
  · rcases ho with ho | ho
    · exact Or.inl ho
    · exact Or.inr (h0 p ho)
  · have := (out_iff hA hs he).mp ho
    have h1 : 0 < nOf m := by omega
    show InRange (outD m 0) (24 * (nOf m - 0)) p
    rw [out_iff hA h1 (Nat.le_refl _)]
    omega
  · intro hr
    have := (out_iff hA hs he).mp ho
    exact not_both hA.oC hA.oNw hA.cNw (by rw [inRange_iff hA.oNw]; omega) hr
  · intro s1 e1 s2 e2 p h1 hle h2 he hp hq
    have := (out_iff hA h1 (by omega)).mp hp
    have := (out_iff hA h2 he).mp hq
    omega
  · intro p hg ho
    rcases ho with ho | ho
    · exact not_both hA.cG hA.cNw base_nw ho hg
    · exact not_both hA.oG hA.oNw base_nw (h0 p ho) hg

end

end

end X86.Pilot.DispatchAllocProject
