module

public import X86.Pilot.FoldReduceTask

/-!
# `fold_reduce`: the tasks' contracts and the slots they write

`GrindTask.Pre` at every range's entry (`pre_of`), its `Post` the range's return in the family (`out_of`), so
`Tasks famG d` from `New_call_29`'s contract (`tasks`). On the join every slot below `blocks` holds its block's first
hit over the entry's predicate (`slots`, by `Joined.each`).
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.End (stackWin)

@[expose] public section

theorem ofNat_ne0 {x : Nat} (h1 : 0 < x) (h2 : x < 2 ^ 64) : BitVec.ofNat 64 x ≠ 0 := fun h0 ↦ by
  have := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at this
  rw [this] at h1
  exact absurd h1 (by decide)

section
variable [AllocModel] [XHostV] {D : Nat} {m d m1 : MachineData} {p : BitVec 64} {s e : Nat}

omit [AllocModel] in
/-- The task's stack at its entry. -/
theorem stkG (hi : TaskIn famG d s e m1) :
    2928 ≤ (rspOf m1).toNat ∧ Mapped m1.dmem (GrindTask.G m1) 2936 ∧ NoWrap (GrindTask.G m1) 2936 := by
  have hk : StackOk m1 2928 := hi.stack
  obtain ⟨k1, k2, k3⟩ := hk
  refine ⟨k1, k3, ?_⟩
  unfold NoWrap GrindTask.G
  rw [toNat_below k1]
  omega

/-- **`GrindTask`'s precondition at every range's entry.** -/
theorem pre_of (h : Pre D m) (hA : AtCall D m p d) (hi : TaskIn famG d s e m1) (hs : s < e) (he : e ≤ nb m) :
    GrindTask.Pre m1 := by
  have hN := nums h
  have hS := same h hA hi hs he
  obtain ⟨-, b0n, -, -⟩ := reg0 h
  obtain ⟨k1, k2, k3⟩ := stkG hi
  have i40 : (B0 m + BitVec.ofNat 64 40, 40) ∈ frL m ++ insE m := List.mem_append.2 (.inl (fr40 m))
  have i16 : (B0 m + BitVec.ofNat 64 16, 8) ∈ frL m ++ insE m := List.mem_append.2 (.inl (fr16 m))
  have i32 : (B0 m + BitVec.ofNat 64 32, 8) ∈ frL m ++ insE m := List.mem_append.2 (.inl (fr32 m))
  have iT : (tplE m, 200) ∈ frL m ++ insE m := List.mem_append.2 (.inr (by simp [insE]))
  have iR : (tbl rcL, 192) ∈ frL m ++ insE m := List.mem_append.2 (.inr (by simp [insE]))
  have i0 : (tbl m0L, 32) ∈ frL m ++ insE m := List.mem_append.2 (.inr (by simp [insE]))
  have i1 : (tbl m1L, 32) ∈ frL m ++ insE m := List.mem_append.2 (.inr (by simp [insE]))
  have c40 : Mapped m1.dmem (B0 m + BitVec.ofNat 64 40) 40 := (inM h hA hi _ i40).2.1
  have n40 : NoWrap (B0 m + BitVec.ofNat 64 40) 40 := (inM h hA hi _ i40).2.2.1
  have c16 : Mapped m1.dmem (B0 m + BitVec.ofNat 64 16) 8 := (inM h hA hi _ i16).2.1
  have n16 : NoWrap (B0 m + BitVec.ofNat 64 16) 8 := (inM h hA hi _ i16).2.2.1
  have c32 : Mapped m1.dmem (B0 m + BitVec.ofNat 64 32) 8 := (inM h hA hi _ i32).2.1
  have n32 : NoWrap (B0 m + BitVec.ofNat 64 32) 8 := (inM h hA hi _ i32).2.2.1
  have cT : Mapped m1.dmem (tplE m) 200 := (inM h hA hi _ iT).2.1
  have nT : NoWrap (tplE m) 200 := (inM h hA hi _ iT).2.2.1
  have nR : NoWrap (tbl rcL) 192 := (inM h hA hi _ iR).2.2.1
  have n0 : NoWrap (tbl m0L) 32 := (inM h hA hi _ i0).2.2.1
  have n1 : NoWrap (tbl m1L) 32 := (inM h hA hi _ i1).2.2.1
  have k40 : Apart (GrindTask.G m1) 2936 (B0 m + BitVec.ofNat 64 40) 40 := kAI h hA hi i40
  have k16 : Apart (GrindTask.G m1) 2936 (B0 m + BitVec.ofNat 64 16) 8 := kAI h hA hi i16
  have k32 : Apart (GrindTask.G m1) 2936 (B0 m + BitVec.ofNat 64 32) 8 := kAI h hA hi i32
  have kT : Apart (GrindTask.G m1) 2936 (tplE m) 200 := kAI h hA hi iT
  have kR : Apart (GrindTask.G m1) 2936 (tbl rcL) 192 := kAI h hA hi iR
  have k0 : Apart (GrindTask.G m1) 2936 (tbl m0L) 32 := kAI h hA hi i0
  have k1' : Apart (GrindTask.G m1) 2936 (tbl m1L) 32 := kAI h hA hi i1
  have o16 : Apart (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) (B0 m + BitVec.ofNat 64 16) 8 :=
    oAI h hA hi hs he i16
  have o32 : Apart (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) (B0 m + BitVec.ofNat 64 32) 8 :=
    oAI h hA hi hs he i32
  have oT : Apart (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) (tplE m) 200 := oAI h hA hi hs he iT
  have oR : Apart (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) (tbl rcL) 192 := oAI h hA hi hs he iR
  have o0 : Apart (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) (tbl m0L) 32 := oAI h hA hi hs he i0
  have o1 : Apart (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) (tbl m1L) 32 := oAI h hA hi hs he i1
  have nb16 : Apart (B0 m + BitVec.ofNat 64 16) 8 (B0 m + BitVec.ofNat 64 32) 8 :=
    frame_apart b0n (by decide) (by decide) (by decide) (by decide) (by decide)
  have hO := outR_eq h hA hi hs he
  have nbP : BitVec.ofNat 64 (nb m) ≠ 0 := ofNat_ne0 (by have := hN.nb1; omega) (by have := hN.nb128; omega)
  have agR := agE h hA hi (x := (tbl rcL, 192)) (by simp [insE])
  have ag0 := agE h hA hi (x := (tbl m0L, 32)) (by simp [insE])
  have ag1 := agE h hA hi (x := (tbl m1L, 32)) (by simp [insE])
  exact {
    nb0 := by rw [hS.nb]; exact nbP
    bits64 := by rw [hS.bits]; exact h.bits64
    at25 := by rw [hS.lane]; exact h.at25
    kLo := k1
    df := hi.df
    kMap := k2
    kNw := k3
    cMap := by rw [hS.cl]; exact c40
    cNw := by rw [hS.cl]; exact n40
    kc := by rw [hS.cl]; exact k40
    nMap := by rw [hS.nP]; exact c16
    nNw := by rw [hS.nP]; exact n16
    bMap := by rw [hS.bP]; exact c32
    bNw := by rw [hS.bP]; exact n32
    kn := by rw [hS.nP]; exact k16
    kb := by rw [hS.bP]; exact k32
    nb := by rw [hS.nP, hS.bP]; exact nb16
    on := by rw [hO, hS.e, hS.s, hS.nP]; exact o16
    ob := by rw [hO, hS.e, hS.s, hS.bP]; exact o32
    caps := caps_pw h hA hi hs he
    capsMap := caps_map h hA hi hs he
    tMap := by rw [hS.tpl]; exact cT
    tNw := by rw [hS.tpl]; exact nT
    kt := by rw [hS.tpl]; exact kT
    ot := by rw [hO, hS.e, hS.s, hS.tpl]; exact oT
    rcAt := bytesAt_of_agree h.rcAt nR (Nat.le_of_eq rcBytes_length) agR
    rcNw := nR
    m0At := bytesAt_of_agree h.m0At n0 (Nat.le_of_eq GrindTask.mask_len1) ag0
    m0Nw := n0
    m0Al := h.m0Al
    m1At := bytesAt_of_agree h.m1At n1 (Nat.le_of_eq GrindTask.mask_len7) ag1
    m1Nw := n1
    m1Al := h.m1Al
    kRc := kR
    kM0 := k0
    kM1 := k1'
    oRc := by rw [hO, hS.e, hS.s]; exact oR
    oM0 := by rw [hO, hS.e, hS.s]; exact o0
    oM1 := by rw [hO, hS.e, hS.s]; exact o1
    rcM0 := h.rcM0
    rcM1 := h.rcM1
    m0M1 := h.m0M1 }

/-- **`GrindTask`'s postcondition is the range's return in the family.** -/
theorem out_of (h : Pre D m) (hA : AtCall D m p d) (hi : TaskIn famG d s e m1) (hs : s < e) (he : e ≤ nb m)
    {m1' : MachineData} (hq : GrindTask.Post m1 m1') : TaskOut famG d s e m1 m1' := by
  have hS := same h hA hi hs he
  have hO := outR_eq h hA hi hs he
  refine ⟨hq, hq.2.1.mono fun q hq' ↦ ?_, hq.2.2⟩
  rcases hq' with hq' | hq'
  · rw [hO, hS.e, hS.s] at hq'
    exact .inl (oIn h hA he hq')
  · exact .inr hq'

/-- **`Tasks` from `New_call_29`'s contract** at the closure's code pointer. -/
theorem tasks (h : Pre D m) (hA : AtCall D m p d) {a : Int64}
    (hG : Spec a GrindTask.Pre GrindTask.Post) (hc : callOf d = a) : Tasks famG d := by
  subst hc
  have hn : nOf d = nb m := (vals h hA).n
  exact tasks_of hG (fun _ _ _ hs he hi ↦ pre_of h hA hi hs (hn ▸ he))
    fun _ _ _ _ hs he hi hq ↦ out_of h hA hi hs (hn ▸ he) hq

end

end

end X86.Pilot.FoldReduce
