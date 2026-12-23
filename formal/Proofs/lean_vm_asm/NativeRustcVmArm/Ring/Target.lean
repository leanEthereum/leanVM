module

public import NativeRustcVmArm.Ring.Target.Ends

namespace NativeRustcVmArm.Ring.Target

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring
open NativeRustcVmArm.Vm.RingTarget

section
variable [Host] {k : Nat}

local macro "advance " h:ident : tactic => `(tactic| rw [Nat.add_assoc, ($h)])

-- A turn uses four calls, with the same three scratch elements in all eight copies.
local macro "target_turn " p:num ", " count:num
    " (" bz:ident ", " zi:ident ", " zn:ident ")"
    " (" bp:ident ", " pi:ident ", " pn:ident ")"
    " (" bs:ident ", " si:ident ", " sn:ident ")"
    " (" bm:ident ", " mi:ident ", " mn:ident ")"
    " using " h:ident ", " place:ident ", " ctx:ident ", " sq:ident ", " poly:ident ", " mul:ident
    ", " prep:term ", " farg:term
    " => " m:ident c:ident z:ident term:ident regs:ident : tactic => `(tactic|
  (refine step_z $h $ctx $sq (hb $zi (by native_decide) $place) $bz rfl rfl rfl rfl rfl rfl rfl rfl $prep
      fun mz cz hz rz ↦ ?_
   advance $zn
   refine step_poly $h cz $poly (hb $pi (by native_decide) $place) $bp rfl rfl rfl rfl rfl rfl
      (by intro r hr; cases r <;> first | contradiction | rfl) hz fun mp cp hpz hp rp ↦ ?_
   advance $pn
   refine step_sq2 $h cp $sq (count := $count) (by native_decide) (hb $si (by native_decide) $place) $bs rfl rfl rfl rfl rfl
      (by intro r hr; cases r <;> first | contradiction | rfl) hpz hp fun ms cs hsz hsq rs ↦ ?_
   advance $sn
   refine step_mul $h cs $mul (p := $p) (by native_decide) (hb $mi (by native_decide) $place) $bm rfl $farg rfl rfl rfl
      (by intro r hr; cases r <;> first | contradiction | rfl) hsz hsq fun $m $c $z $term rm ↦ ?_
   advance $mn
   have $regs := fun r v hr hrv ↦ (rm r hr).trans ((rs r hr).trans ((rp r hr).trans (rz r v hr hrv)))))

local macro "a_preserved " r:ident ", " h:ident : tactic => `(tactic|
  simpa only [accA, regs3, ($r .X21 _ rfl rfl), ($r .X22 _ rfl rfl), ($r .X23 _ rfl rfl),
    Sym.eval, Env.ofMachine_regs] using $h)

/-- `ring_target` evaluates the 64 images at the eight successive Frobenius points. -/
public theorem ringTarget_spec (place : Placed code k)
    (hpsi : Spec (Labels.label Vm.RingPsi.entryLabel) RingPsiPre RingPsiPost)
    (hsq : Spec (Labels.label Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost)
    (hpoly : Spec (Labels.label Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hmul : Spec (Labels.label Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label entryLabel) RingTargetPre RingTargetPost := by
  intro m0 hp
  have h := P.intro hp
  rw [place.label entry_at]
  refine step_entry place h fun m hi ↦ ?_
  refine images place h hpsi hi fun m c ↦ ?_
  target_turn 7, 56 (run_b3,b3_in_code,b3_next) (run_b4,b4_in_code,b4_next)
    (run_b5,b5_in_code,b5_next) (run_b6,b6_in_code,b6_next)
    using h,place,c,hsq,hpoly,hmul,(Or.inl ⟨rfl,rfl⟩),(Or.inl rfl) => m7 c7 z7 t7 r7
  have l7 := prod_load (x := prod m0 7) t7
  target_turn 6, 48 (run_b7,b7_in_code,b7_next) (run_b8,b8_in_code,b8_next)
    (run_b9,b9_in_code,b9_next) (run_b10,b10_in_code,b10_next)
    using h,place,c7,hsq,hpoly,hmul,(Or.inr ⟨rfl,z7⟩),(Or.inl rfl) => m6 c6 z6 t6 r6
  have a6 : accA m6 = prod m0 7 := by
    simp only [accA,regs3,r6 .X21 _ rfl rfl,r6 .X22 _ rfl rfl,r6 .X23 _ rfl rfl,Sym.eval,l7.1,l7.2.1,l7.2.2]
  have l6 := prod_load (x := prod m0 6) t6
  target_turn 5, 40 (run_b11,b11_in_code,b11_next) (run_b12,b12_in_code,b12_next)
    (run_b13,b13_in_code,b13_next) (run_b14,b14_in_code,b14_next)
    using h,place,c6,hsq,hpoly,hmul,(Or.inr ⟨rfl,z6⟩),(Or.inl rfl) => m5 c5 z5 t5 r5
  have a5 : accA m5 = prod m0 6 + prod m0 7 := by
    simp [accA,regs3,r5 .X21 _ rfl rfl,r5 .X22 _ rfl rfl,r5 .X23 _ rfl rfl,
      Sym.eval,Env.ofMachine_regs,BinOp.apply,l6.1,l6.2.1,l6.2.2,EW.add_def]
    exact ⟨congrArg EW.c0 a6,congrArg EW.c1 a6,congrArg EW.c2 a6⟩
  have l5 := prod_load (x := prod m0 5) t5
  target_turn 4, 32 (run_b15,b15_in_code,b15_next) (run_b16,b16_in_code,b16_next)
    (run_b17,b17_in_code,b17_next) (run_b18,b18_in_code,b18_next)
    using h,place,c5,hsq,hpoly,hmul,(Or.inr ⟨rfl,z5⟩),(Or.inl rfl) => m4 c4 z4 t4 r4
  have a4 : accA m4 = prod m0 6 + prod m0 7 := by a_preserved r4, a5
  have b4 : accB m4 = prod m0 5 := by
    simp only [accB,regs3,r4 .X24 _ rfl rfl,r4 .X25 _ rfl rfl,r4 .X26 _ rfl rfl,Sym.eval,l5.1,l5.2.1,l5.2.2]
  have l4 := prod_load (x := prod m0 4) t4
  target_turn 3, 24 (run_b19,b19_in_code,b19_next) (run_b20,b20_in_code,b20_next)
    (run_b21,b21_in_code,b21_next) (run_b22,b22_in_code,b22_next)
    using h,place,c4,hsq,hpoly,hmul,(Or.inr ⟨rfl,z4⟩),(Or.inl rfl) => m3 c3 z3 t3 r3
  have a3 : accA m3 = (prod m0 4 + prod m0 5) + (prod m0 6 + prod m0 7) := by
    have a0 := congrArg EW.c0 a4; have a1 := congrArg EW.c1 a4; have a2 := congrArg EW.c2 a4
    have e0 := congrArg EW.c0 b4; have e1 := congrArg EW.c1 b4; have e2 := congrArg EW.c2 b4
    simp only [EW.add_def] at a0 a1 a2 e0 e1 e2
    simp [accA,regs3,r3 .X21 _ rfl rfl,r3 .X22 _ rfl rfl,r3 .X23 _ rfl rfl,
      Sym.eval,Env.ofMachine_regs,BinOp.apply,l4.1,l4.2.1,l4.2.2,a0,a1,a2,e0,e1,e2,EW.add_def]
  have l3 := prod_load (x := prod m0 3) t3
  target_turn 2, 16 (run_b23,b23_in_code,b23_next) (run_b24,b24_in_code,b24_next)
    (run_b25,b25_in_code,b25_next) (run_b26,b26_in_code,b26_next)
    using h,place,c3,hsq,hpoly,hmul,(Or.inr ⟨rfl,z3⟩),(Or.inl rfl) => m2 c2 z2 t2 r2
  have a2 : accA m2 = (prod m0 4 + prod m0 5) + (prod m0 6 + prod m0 7) := by a_preserved r2, a3
  have b2 : accB m2 = prod m0 3 := by
    simp only [accB,regs3,r2 .X24 _ rfl rfl,r2 .X25 _ rfl rfl,r2 .X26 _ rfl rfl,Sym.eval,l3.1,l3.2.1,l3.2.2]
  have l2 := prod_load (x := prod m0 2) t2
  target_turn 1, 8 (run_b27,b27_in_code,b27_next) (run_b28,b28_in_code,b28_next)
    (run_b29,b29_in_code,b29_next) (run_b30,b30_in_code,b30_next)
    using h,place,c2,hsq,hpoly,hmul,(Or.inr ⟨rfl,z2⟩),(Or.inl rfl) => m1 c1 z1 t1 r1
  have a1 : accA m1 = (prod m0 4 + prod m0 5) + (prod m0 6 + prod m0 7) := by a_preserved r1, a2
  have b1 : accB m1 = prod m0 2 + prod m0 3 := by
    simp [accB,regs3,r1 .X24 _ rfl rfl,r1 .X25 _ rfl rfl,r1 .X26 _ rfl rfl,
      Sym.eval,Env.ofMachine_regs,BinOp.apply,l2.1,l2.2.1,l2.2.2,EW.add_def]
    exact ⟨congrArg EW.c0 b2,congrArg EW.c1 b2,congrArg EW.c2 b2⟩
  have l1 := prod_load (x := prod m0 1) t1
  target_turn 0, 0 (run_b31,b31_in_code,b31_next) (run_b32,b32_in_code,b32_next)
    (run_b33,b33_in_code,b33_next) (run_b34,b34_in_code,b34_next)
    using h,place,c1,hsq,hpoly,hmul,(Or.inr ⟨rfl,z1⟩),(Or.inr ⟨rfl,rfl⟩) => mf cf _zf tf rf
  refine step_exit place h cf tf ?_
  have a0 := congrArg EW.c0 a1; have a1' := congrArg EW.c1 a1; have a2' := congrArg EW.c2 a1
  have e0 := congrArg EW.c0 b1; have e1 := congrArg EW.c1 b1; have e2 := congrArg EW.c2 b1
  simp only [EW.add_def] at a0 a1' a2' e0 e1 e2
  simp [accA,regs3,rf .X21 _ rfl rfl,rf .X22 _ rfl rfl,rf .X23 _ rfl rfl,
    Sym.eval,Env.ofMachine_regs,BinOp.apply,l1.1,l1.2.1,l1.2.2,a0,a1',a2',e0,e1,e2,EW.add_def]

end

end NativeRustcVmArm.Ring.Target
