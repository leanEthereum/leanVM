module

public import X86.Auto.FRTask3

/-!
# `fold_reduce` for `find_first`: `GrindTask.Pre` at every range's entry
-/

namespace X86.Auto.FR

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.FoldReduce
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat} {m0 m d m1 : MachineData} {G : BitVec 64} {s e : Nat}

theorem agE1 (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) {x : BitVec 64 × Nat} (hx : x ∈ insE m0) :
    ∀ q, InRange x.1 x.2 q → m1.dmem.get? q = m0.dmem.get? q := fun q hq =>
  (hi.shared q (.inl (.inr ⟨x, a.mem (List.mem_append_right _ hx), hq⟩))).trans (a.agE hx q hq)

/-- The closure at the range's entry. -/
theorem clo2 (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) :
    Mapped m1.dmem (GrindTask.clOf m1) 40 ∧ NoWrap (GrindTask.clOf m1) 40 ∧
      Apart (GrindTask.G m1) 2936 (GrindTask.clOf m1) 40 := by
  have hcl : GrindTask.clOf m1 = dataOf d := hi.data
  obtain ⟨fm, fn, -⟩ := frame_at a.hW a.hS.ent (o := 8) (n := 40) (by omega) (by omega)
  have hd : dataOf d = rspOf d + BitVec.ofNat 64 8 := a.hS.data
  rw [hcl, hd]
  exact ⟨mapped_of_agree fm fn fun q hq => hi.shared q (.inl (.inl (by rw [hd]; exact hq))), fn,
    kA2 rfl hi (by omega) fun q hq => .inl (.inl (by rw [hd]; exact hq))⟩

/-- **`GrindTask`'s precondition at every range's entry.** -/
theorem pre2 (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) (hs : s < e) (he : e ≤ nb m0) :
    GrindTask.Pre m1 := by
  have h := a.h
  have hN := nums h
  have hS := same2 a hi hs he
  obtain ⟨-, b0n, -, -⟩ := reg0 h
  have hk : StackOk m1 2928 := hi.stack
  obtain ⟨k1, k2, k3⟩ := hk
  have kn : NoWrap (GrindTask.G m1) 2936 := by
    unfold NoWrap GrindTask.G
    rw [toNat_below k1]
    omega
  have i16 : (B0 m0 + BitVec.ofNat 64 16, 8) ∈ frS m0 ++ insE m0 := List.mem_append_left _ List.mem_cons_self
  have i32 : (B0 m0 + BitVec.ofNat 64 32, 8) ∈ frS m0 ++ insE m0 :=
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have iT : (tplE m0, 200) ∈ frS m0 ++ insE m0 := List.mem_append_right _ (by simp [insE])
  have iR : (tbl rcL, 192) ∈ frS m0 ++ insE m0 := List.mem_append_right _ (by simp [insE])
  have i0 : (tbl m0L, 32) ∈ frS m0 ++ insE m0 := List.mem_append_right _ (by simp [insE])
  have i1 : (tbl m1L, 32) ∈ frS m0 ++ insE m0 := List.mem_append_right _ (by simp [insE])
  have c16 := (inM a hi _ i16).2.1
  have n16 := (inM a hi _ i16).2.2.1
  have c32 := (inM a hi _ i32).2.1
  have n32 := (inM a hi _ i32).2.2.1
  have cT := (inM a hi _ iT).2.1
  have nT := (inM a hi _ iT).2.2.1
  have nR := (inM a hi _ iR).2.2.1
  have n0 := (inM a hi _ i0).2.2.1
  have n1 := (inM a hi _ i1).2.2.1
  have k16 := kAI a hi i16
  have k32 := kAI a hi i32
  have kT := kAI a hi iT
  have kR := kAI a hi iR
  have k0 := kAI a hi i0
  have k1' := kAI a hi i1
  have o16 := oAI a hi hs he i16
  have o32 := oAI a hi hs he i32
  have oT := oAI a hi hs he iT
  have oR := oAI a hi hs he iR
  have o0 := oAI a hi hs he i0
  have o1 := oAI a hi hs he i1
  have nb16 : Apart (B0 m0 + BitVec.ofNat 64 16) 8 (B0 m0 + BitVec.ofNat 64 32) 8 :=
    frame_apart b0n (by decide) (by decide) (by decide) (by decide) (by decide)
  have hO := outR2 a hi hs he
  have nbP : BitVec.ofNat 64 (nb m0) ≠ 0 := ofNat_ne0 (by have := hN.nb1; omega) (by have := hN.nb128; omega)
  have agR := agE1 a hi (x := (tbl rcL, 192)) (by simp [insE])
  have ag0 := agE1 a hi (x := (tbl m0L, 32)) (by simp [insE])
  have ag1 := agE1 a hi (x := (tbl m1L, 32)) (by simp [insE])
  obtain ⟨cM, cN, cK⟩ := clo2 a hi
  exact {
    nb0 := by rw [hS.nb]; exact nbP
    bits64 := by rw [hS.bits]; exact h.bits64
    at25 := by rw [hS.lane]; exact h.at25
    kLo := k1
    df := hi.df
    kMap := k3
    kNw := kn
    cMap := cM
    cNw := cN
    kc := cK
    nMap := by rw [hS.nP]; exact c16
    nNw := by rw [hS.nP]; exact n16
    bMap := by rw [hS.bP]; exact c32
    bNw := by rw [hS.bP]; exact n32
    kn := by rw [hS.nP]; exact k16
    kb := by rw [hS.bP]; exact k32
    nb := by rw [hS.nP, hS.bP]; exact nb16
    on := by rw [hO, hS.e, hS.s, hS.nP]; exact o16
    ob := by rw [hO, hS.e, hS.s, hS.bP]; exact o32
    caps := caps_pw2 a hi hs he
    capsMap := caps_map2 a hi hs he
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

end

end

end X86.Auto.FR
