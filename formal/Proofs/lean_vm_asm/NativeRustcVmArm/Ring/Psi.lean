module

public import NativeRustcVmArm.Ring.Psi.Ends

namespace NativeRustcVmArm.Ring.Psi

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring
open NativeRustcVmArm.Vm.RingPsi

@[expose] public section

abbrev gl (m0 : MachineData) := NativeRustcVm.ewsOf m0.dmem (src m0) 8

def ps (m0 : MachineData) (j : Nat) : EW × EW := ((gl m0).take j).foldl psiStep (0, vOf m0)

abbrev regs3 (m : MachineData) (r0 r1 r2 : XReg) : EW :=
  ⟨m.regs.getXReg r0, m.regs.getXReg r1, m.regs.getXReg r2⟩

abbrev accA (m : MachineData) := regs3 m .X22 .X23 .X24
abbrev accB (m : MachineData) := regs3 m .X25 .X26 .X27
abbrev accR (m : MachineData) := regs3 m .X21 .X22 .X23

end

private theorem ps_succ (m0 : MachineData) {j : Nat} (hj : j < 8) :
    ps m0 (j + 1) = ((ps m0 j).1 + term m0 j, power m0 (j+1)) := by
  have step (i : Nat) (hi : i < 8) : ps m0 (i + 1) = psiStep (ps m0 i) (gE m0 i) := by
    unfold ps
    have hl : (gl m0).length = 8 := NativeRustcVm.length_ewsOf ..
    rw [psi_take_succ _ _ (by rwa [hl]), NativeRustcVm.getElem_ewsOf]
  have pw : ∀ i ≤ 8, (ps m0 i).2 = power m0 i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => rw [step i (by omega)]; exact congrArg EW.square (ih (by omega))
  rw [step j hj]
  simp only [psiStep, pw j (by omega), power]

private theorem result_eq (m0 : MachineData) :
    term m0 7 + ((term m0 6 + (term m0 5 + term m0 4)) +
      ((term m0 3 + term m0 2) + (term m0 1 + term m0 0))) =
      ringPsi (vOf m0) (arr m0 m0.regs.X2 ringWidth) := by
  have h8 : (gl m0).length = 8 := NativeRustcVm.length_ewsOf ..
  rw [arr, ringWidth, ringPsi_toArray]
  change _ = ((gl m0).foldl psiStep (0, vOf m0)).1
  rw [← List.take_of_length_le (l := gl m0) (i := 8) h8.le]
  change _ = (ps m0 8).1
  rw [ps_succ m0 (j := 7) (by native_decide), ps_succ m0 (j := 6) (by native_decide),
    ps_succ m0 (j := 5) (by native_decide), ps_succ m0 (j := 4) (by native_decide),
    ps_succ m0 (j := 3) (by native_decide), ps_succ m0 (j := 2) (by native_decide),
    ps_succ m0 (j := 1) (by native_decide), ps_succ m0 (j := 0) (by native_decide)]
  change _ = 0 + term m0 0 + term m0 1 + term m0 2 + term m0 3 + term m0 4 + term m0 5 + term m0 6 + term m0 7
  rw [EW.zero_add']
  let _ : Std.Associative (fun a b : EW ↦ a + b) := ⟨EW.add_assoc'⟩
  let _ : Std.Commutative (fun a b : EW ↦ a + b) := ⟨EW.add_comm'⟩
  ac_rfl

private theorem getProd (m0 m : MachineData) {j : Nat}
    (h : NativeRustcVm.EWAt m.dmem (tmp m0) (term m0 j)) :
    (envM m0 m).load 0 8 8 = (term m0 j).c0.toBitVec ∧
    (envM m0 m).load 0 16 8 = (term m0 j).c1.toBitVec ∧
    (envM m0 m).load 0 24 8 = (term m0 j).c2.toBitVec :=
  KeccakGkr.load_ew (env := envM m0 m) (r := 0) (o := 8) h

private theorem triple_keep {m m' : MachineData} {r0 r1 r2 : XReg}
    (h : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r)
    (h0 : calleeSaved r0 = true) (h1 : calleeSaved r1 = true) (h2 : calleeSaved r2 = true) :
    regs3 m' r0 r1 r2 = regs3 m r0 r1 r2 := by simp only [regs3, h _ h0, h _ h1, h _ h2]

section
variable [Host] {k : Nat}

private theorem hb {ds : List Directive} {j : Nat} (h : ds.IsInfixAt code j) (hne : ds ≠ [])
    (hp : Placed code k) : ds.IsInfixAt Host.prog (k + j) := h.trans hp.1 hne

local macro "advance " h:ident : tactic => `(tactic| rw [Nat.add_assoc, ($h)])

local macro "psi_mul " p:num ", " run:ident ", " inf:ident ", " next:ident
    ", " hp:ident ", " spec:ident ", " place:ident ", " mid:ident ", " power:ident
    " => " m:ident hmid:ident hv:ident prod:ident hc:ident : tactic => `(tactic|
  (refine stepMul (j := $p) $hp $spec (hb $inf (by native_decide) $place) $run rfl (Or.inl rfl) rfl rfl rfl
    (by intro r h; cases r <;> first | contradiction | rfl) (by native_decide) $mid $power
    fun $m $hmid $hv $prod $hc ↦ ?_
   advance $next))

local macro "psi_square " p:num ", " run:ident ", " inf:ident ", " next:ident
    ", " hp:ident ", " spec:ident ", " place:ident ", " mid:ident ", " power:ident
    " => " m:ident frame:ident hv:ident hreg:ident : tactic => `(tactic|
  (refine stepSquare (j := $p) $hp $spec (hb $inf (by native_decide) $place) $run rfl rfl rfl rfl rfl rfl
    (Mid.fr $mid) (Mid.x20 $mid) $power fun $m $frame $hv $hreg ↦ ?_
   advance $next))

local macro "same_mid " frame:ident ", " old:ident ", " regs:ident : term => `(term|
  ⟨$frame, ($regs .X19 _ rfl rfl).trans (Mid.x19 $old),
    (by simpa [Sym.eval] using $regs .X20 _ rfl rfl), ($regs .X21 _ rfl rfl).trans (Mid.x21 $old)⟩)

local macro "read_acc " r:ident ", " prod:ident : tactic => `(tactic|
  (simp only [accA, accB, regs3, ($r .X22 _ rfl rfl), ($r .X23 _ rfl rfl),
    ($r .X24 _ rfl rfl), ($r .X25 _ rfl rfl), ($r .X26 _ rfl rfl), ($r .X27 _ rfl rfl),
    Sym.eval, ($prod).1, ($prod).2.1, ($prod).2.2]
   <;> rfl))

public theorem ringPsi_spec (place : Placed code k)
    (hmul : Spec (Labels.label Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsq : Spec (Labels.label Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost) :
    Spec (Labels.label entryLabel) RingPsiPre RingPsiPost := by
  intro m0 hp
  rw [place.label entry_at]
  refine stepEntry hp hmul (hb b0_in_code (by native_decide) place) fun m hmid hv ht ↦ ?_
  advance b0_next
  have loads := getProd m0 m ht
  psi_square 0, run_b1, b1_in_code, b1_next, hp, hsq, place, hmid, hv => m1 hf1 hv1 r1
  have a1 : accA m1 = term m0 0 := by read_acc r1, loads
  have hm1 : Mid m0 m1 := same_mid hf1, hmid, r1
  psi_mul 1, run_b2, b2_in_code, b2_next, hp, hmul, place, hm1, hv1 => m hmid hv ht hc
  have ha := (triple_keep hc (r0 := .X22) (r1 := .X23) (r2 := .X24) rfl rfl rfl).trans a1
  have loads := getProd m0 m ht
  psi_square 1, run_b3, b3_in_code, b3_next, hp, hsq, place, hmid, hv => m2 hf2 hv2 r2
  have a2 : accA m2 = term m0 1 + term m0 0 := by
    have e0 := congrArg EW.c0 ha; have e1 := congrArg EW.c1 ha; have e2 := congrArg EW.c2 ha
    simp [accA, regs3, r2 .X22 _ rfl rfl, r2 .X23 _ rfl rfl, r2 .X24 _ rfl rfl,
      Sym.eval, BinOp.apply, Env.ofMachine_regs, loads.1, loads.2.1, loads.2.2, EW.add_def]
    exact ⟨e0, e1, e2⟩
  have hm2 : Mid m0 m2 := same_mid hf2, hmid, r2
  psi_mul 2, run_b4, b4_in_code, b4_next, hp, hmul, place, hm2, hv2 => m hmid hv ht hc
  have ha := (triple_keep hc (r0 := .X22) (r1 := .X23) (r2 := .X24) rfl rfl rfl).trans a2
  have loads := getProd m0 m ht
  psi_square 2, run_b5, b5_in_code, b5_next, hp, hsq, place, hmid, hv => m3 hf3 hv3 r3
  have b3 : accB m3 = term m0 2 := by read_acc r3, loads
  have a3 : accA m3 = term m0 1 + term m0 0 := by
    simpa [accA, regs3, r3 .X22 _ rfl rfl, r3 .X23 _ rfl rfl, r3 .X24 _ rfl rfl, Sym.eval, Env.ofMachine_regs] using ha
  have hm3 : Mid m0 m3 := same_mid hf3, hmid, r3
  psi_mul 3, run_b6, b6_in_code, b6_next, hp, hmul, place, hm3, hv3 => m hmid hv ht hc
  have ha := (triple_keep hc (r0 := .X22) (r1 := .X23) (r2 := .X24) rfl rfl rfl).trans a3
  have hb' := (triple_keep hc (r0 := .X25) (r1 := .X26) (r2 := .X27) rfl rfl rfl).trans b3
  have loads := getProd m0 m ht
  psi_square 3, run_b7, b7_in_code, b7_next, hp, hsq, place, hmid, hv => m4 hf4 hv4 r4
  have a4 : accA m4 = (term m0 3 + term m0 2) + (term m0 1 + term m0 0) := by
    have ea0 := congrArg EW.c0 ha; have ea1 := congrArg EW.c1 ha; have ea2 := congrArg EW.c2 ha
    have eb0 := congrArg EW.c0 hb'; have eb1 := congrArg EW.c1 hb'; have eb2 := congrArg EW.c2 hb'
    simp only [EW.add_def] at ea0 ea1 ea2 eb0 eb1 eb2
    simp [accA, regs3, r4 .X22 _ rfl rfl, r4 .X23 _ rfl rfl, r4 .X24 _ rfl rfl,
      Sym.eval, BinOp.apply, Env.ofMachine_regs, loads.1, loads.2.1, loads.2.2,
      ea0, ea1, ea2, eb0, eb1, eb2, EW.add_def]
  have hm4 : Mid m0 m4 := same_mid hf4, hmid, r4
  psi_mul 4, run_b8, b8_in_code, b8_next, hp, hmul, place, hm4, hv4 => m hmid hv ht hc
  have ha := (triple_keep hc (r0 := .X22) (r1 := .X23) (r2 := .X24) rfl rfl rfl).trans a4
  have loads := getProd m0 m ht
  psi_square 4, run_b9, b9_in_code, b9_next, hp, hsq, place, hmid, hv => m5 hf5 hv5 r5
  have b5 : accB m5 = term m0 4 := by read_acc r5, loads
  have a5 : accA m5 = (term m0 3 + term m0 2) + (term m0 1 + term m0 0) := by
    simpa [accA, regs3, r5 .X22 _ rfl rfl, r5 .X23 _ rfl rfl, r5 .X24 _ rfl rfl, Sym.eval, Env.ofMachine_regs] using ha
  have hm5 : Mid m0 m5 := same_mid hf5, hmid, r5
  psi_mul 5, run_b10, b10_in_code, b10_next, hp, hmul, place, hm5, hv5 => m hmid hv ht hc
  have ha := (triple_keep hc (r0 := .X22) (r1 := .X23) (r2 := .X24) rfl rfl rfl).trans a5
  have hb' := (triple_keep hc (r0 := .X25) (r1 := .X26) (r2 := .X27) rfl rfl rfl).trans b5
  have loads := getProd m0 m ht
  psi_square 5, run_b11, b11_in_code, b11_next, hp, hsq, place, hmid, hv => m6 hf6 hv6 r6
  have b6 : accB m6 = term m0 5 + term m0 4 := by
    have e0 := congrArg EW.c0 hb'; have e1 := congrArg EW.c1 hb'; have e2 := congrArg EW.c2 hb'
    simp [accB, regs3, r6 .X25 _ rfl rfl, r6 .X26 _ rfl rfl, r6 .X27 _ rfl rfl,
      Sym.eval, BinOp.apply, Env.ofMachine_regs, loads.1, loads.2.1, loads.2.2, EW.add_def]
    exact ⟨e0, e1, e2⟩
  have a6 : accA m6 = (term m0 3 + term m0 2) + (term m0 1 + term m0 0) := by
    simpa [accA, regs3, r6 .X22 _ rfl rfl, r6 .X23 _ rfl rfl, r6 .X24 _ rfl rfl, Sym.eval, Env.ofMachine_regs] using ha
  have hm6 : Mid m0 m6 := same_mid hf6, hmid, r6
  psi_mul 6, run_b12, b12_in_code, b12_next, hp, hmul, place, hm6, hv6 => m hmid hv ht hc
  have ha := (triple_keep hc (r0 := .X22) (r1 := .X23) (r2 := .X24) rfl rfl rfl).trans a6
  have hb' := (triple_keep hc (r0 := .X25) (r1 := .X26) (r2 := .X27) rfl rfl rfl).trans b6
  have loads := getProd m0 m ht
  psi_square 6, run_b13, b13_in_code, b13_next, hp, hsq, place, hmid, hv => m7 hf7 hv7 r7
  have a7 : accA m7 = (term m0 6 + (term m0 5 + term m0 4)) +
      ((term m0 3 + term m0 2) + (term m0 1 + term m0 0)) := by
    have ea0 := congrArg EW.c0 ha; have ea1 := congrArg EW.c1 ha; have ea2 := congrArg EW.c2 ha
    have eb0 := congrArg EW.c0 hb'; have eb1 := congrArg EW.c1 hb'; have eb2 := congrArg EW.c2 hb'
    simp only [EW.add_def] at ea0 ea1 ea2 eb0 eb1 eb2
    simp [accA, regs3, r7 .X22 _ rfl rfl, r7 .X23 _ rfl rfl, r7 .X24 _ rfl rfl,
      Sym.eval, BinOp.apply, Env.ofMachine_regs, loads.1, loads.2.1, loads.2.2,
      ea0, ea1, ea2, eb0, eb1, eb2, EW.add_def]
  have hm7 : Mid m0 m7 := same_mid hf7, hmid, r7
  psi_mul 7, run_b14, b14_in_code, b14_next, hp, hmul, place, hm7, hv7 => m hmid hv ht hc
  have ha := (triple_keep hc (r0 := .X22) (r1 := .X23) (r2 := .X24) rfl rfl rfl).trans a7
  have loads := getProd m0 m ht
  psi_square 7, run_b15, b15_in_code, b15_next, hp, hsq, place, hmid, hv => m8 hf8 _hv8 r8
  have hresult : accR m8 = ringPsi (vOf m0) (arr m0 m0.regs.X2 ringWidth) := by
    rw [← result_eq]
    have e0 := congrArg EW.c0 ha; have e1 := congrArg EW.c1 ha; have e2 := congrArg EW.c2 ha
    simp [accR, regs3, r8 .X21 _ rfl rfl, r8 .X22 _ rfl rfl, r8 .X23 _ rfl rfl,
      Sym.eval, BinOp.apply, Env.ofMachine_regs, loads.1, loads.2.1, loads.2.2, EW.add_def]
    exact ⟨e0, e1, e2⟩
  exact stepExit hp (hb b16_in_code (by native_decide) place) hf8 ((r8 .X19 _ rfl rfl).trans hmid.x19)
    (congrArg EW.c0 hresult) (congrArg EW.c1 hresult) (congrArg EW.c2 hresult)

end

end NativeRustcVmArm.Ring.Psi
