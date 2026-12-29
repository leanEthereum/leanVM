module

public import ProverX64V3Clmul.Shim.Drop.VecLoop

/-!
# A drop's loop that calls each element's drop

A drop glue of a `Vec<T>` whose `T` owns heap blocks calls `T`'s drop on each element with two
blocks: the call (`C`), RDI the cursor `cur`, then the step (`D`), which moves `cur` on by the
element's `sz` bytes and counts `cnt` down, back to `C` or on past `D`. `CLoop` records the blocks
and their places, `CLoop.Ok` what each block's run does (the instances check it by the kernel).

`CLoop.run` is the loop, from element `i` on, by induction on the elements left: element `i`'s
drop (`Tail.callDropIn`, its objects inside the caller's or in a block given back later, the
buffer) gives back its blocks `C i`, after the blocks `D i` of the elements before it, so that
`D (i + 1) = D i ++ C i`; the registers `ks` kept.
-/

namespace ProverX64V3Clmul.Shim.Drop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr

@[expose] public section

/-- **A drop's loop calling an element's drop** at `l`: the cursor, the count, the other registers
it keeps (`ks`), the element's bytes `sz`, its two blocks, the call's place and label. -/
structure CLoop where
  cur : Reg64
  cnt : Reg64
  ks : List Reg64
  sz : Nat
  l : Label
  bC : List Directive
  bD : List Directive
  kC : Nat
  lC : Label

/-- The test of the count one less against zero, by `decq` and `jne`. -/
abbrev cntNz (cnt : Reg64) : SBool := .not (.cmp .eq .W64 (.bin .sub .W64 (.reg cnt) (.lit 1)) (.lit 0))

/-- **What the loop's blocks do**, in a drop of frame `F`: `C` calls `l` with RDI the cursor; `D`
moves the cursor on, counts down, back to `C` or on; each keeps the registers it does not set. -/
structure CLoop.Ok [Host] (F : Fr) (L : CLoop) : Prop where
  hC : L.bC.IsInfixAt Host.prog L.kC
  hD : L.bD.IsInfixAt Host.prog (L.kC + L.bC.length)
  lC : Kraken.label! L.lC = Host.addrOf L.kC
  xC : ∃ S', exec L.bC (frS (F.P + 16)) = some (S', .call L.l) ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps (frS (F.P + 16)) S' = true ∧ S'.reg .rdi = some (.reg L.cur)
  xD : ∃ S', exec L.bD (frS (F.P + 16)) = some (S', .cond (cntNz L.cnt) L.lC) ∧ S'.mem = [] ∧
    S'.reg L.cur = some (.bin .add .W64 (.lit L.sz) (.reg L.cur)) ∧
    S'.reg L.cnt = some (.bin .sub .W64 (.reg L.cnt) (.lit 1)) ∧
    ∀ r ∈ .rsp :: L.ks, S'.reg r = (frS (F.P + 16)).reg r ∧ ((frS (F.P + 16)).reg r).isSome = true
  saved : ∀ r ∈ L.cur :: L.cnt :: L.ks, calleeSaved r = true

/-- Element `i`, `sz i` bytes from `w0`. -/
abbrev CLoop.w (L : CLoop) (w0 : BitVec 64) (i : Nat) : BitVec 64 := w0 + BitVec.ofNat 64 (L.sz * i)

/-- **At element `i` of the loop**, the blocks `D i` given back (`Tail`), the cursor at element
`i`, the elements left in the count, the registers `ks` holding `kv`. -/
structure CLoop.At [Host] (L : CLoop) (F : Fr) (rt : Runtime) (S : Nat) (σ : RtState) (all : List Blk)
    (m0 mp : MachineData) (kv : Reg64 → BitVec 64) (w0 : BitVec 64) (n : Nat) (D : Nat → List Blk)
    (i : Nat) (st : MachineState) : Prop where
  tail : Tail F rt S σ all m0 mp (D i) st
  cur : st.data.regs.get64 L.cur = L.w w0 i
  cnt : st.data.regs.get64 L.cnt = BitVec.ofNat 64 (n - i)
  keep : ∀ r ∈ L.ks, st.data.regs.get64 r = kv r
  lt : i < n

end

public section

theorem CLoop.w_succ (L : CLoop) (w0 : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 L.sz) (L.w w0 i) = L.w w0 (i + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, CLoop.w]
  rw [show L.sz * (i + 1) = L.sz * i + L.sz by rw [Nat.mul_succ], BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (L.sz * i) = x
  rw [BitVec.add_comm (BitVec.ofNat 64 L.sz), BitVec.add_assoc]

variable [Host] {F : Fr} {rt : Runtime} {S : Nat} {σ : RtState} {objs all : List Blk}
  {m0 mp : MachineData}

section
variable (V : Pre F rt S σ objs all m0) (P : Pushed F rt S σ m0 mp) (hdk : DfKept) {L : CLoop}
  (hL : L.Ok F) {Fc : Fr} {Sc : Nat} (hSc : Sc + Fc.P + 8 ≤ S) (hokC : Fc.Ok)
  {kv : Reg64 → BitVec 64} {w0 : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
  {D C : Nat → List Blk} (hDs : ∀ i < n, D (i + 1) = D i ++ C i) (hDp : ∀ i ≤ n, D i <+: all)
  {objsC : Nat → List Blk} {X : Nat → MachineData → Prop}
  (hcallee : ∀ i < n, ∀ σc, Spec (Kraken.label! L.l)
    (fun m ↦ Pre Fc rt Sc σc (objsC i) (C i) m ∧ X i m)
    (fun m m' ↦ Post Fc rt Sc σc (C i) m m' ∧ HoleKept m m'))
  (hobjs : ∀ i < n, ∀ o ∈ objsC i, NoWrap o.1 o.2 ∧ GotApart o.1 o.2 ∧
    ∀ j < o.2, (∃ o' ∈ objs, InRange o'.1 o'.2 (o.1 + BitVec.ofNat 64 j)) ∨
      ∃ b ∈ all, b ∉ D (i + 1) ∧ InRange b.1 b.2 (o.1 + BitVec.ofNat 64 j))
  (hpw : ∀ i < n, (objsC i).Pairwise fun o o' ↦ Apart o.1 o.2 o'.1 o'.2)
  (hX : ∀ i < n, ∀ st, Tail F rt S σ all m0 mp (D i) st → st.data.regs.get64 L.cur = L.w w0 i →
    ∀ m, reg m .rdi = L.w w0 i → SameOutside st.data.dmem m.dmem (InRange (rspOf st.data - 8#64) 8) →
      X i m)

include V P hdk hL hSc hokC hn hDs hDp hcallee hobjs hpw hX in
/-- **Element `i`**: its drop called, its blocks `C i` given back; on to element `i + 1`, or past
`D` after the last. -/
theorem CLoop.step {i : Nat} {st : MachineState} (I : L.At F rt S σ all m0 mp kv w0 n D i st)
    (hpc : st.pc = Host.addrOf L.kC) {R : MachineState → Prop}
    (next : ∀ st', L.At F rt S σ all m0 mp kv w0 n D (i + 1) st' → st'.pc = Host.addrOf L.kC →
      Eventually (step1 Host.exe) R st')
    (done : ∀ st', Tail F rt S σ all m0 mp (D n) st' → (∀ r ∈ L.ks, st'.data.regs.get64 r = kv r) →
      st'.pc = Host.addrOf (L.kC + L.bC.length + L.bD.length) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hi := I.lt
  have T := I.tail
  obtain ⟨SC, hxC, hmC, hrspC, hkC, hrdiC⟩ := hL.xC
  have hk0 := T.kept P
  let env : Env := FE F m0 st.data [] (Host.addrOf (L.kC + L.bC.length)).toBitVec
  have hwf : env.WF := wf0 ⟨V.frm_mapped hk0, V.frm_noWrap⟩
  have hm : Match env (frS (F.P + 16)) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨T.rsp.trans frm8.symm, trivial⟩ trivial trivial trivial
  refine T.callDropIn V P hdk hSc hokC (hcallee i hi) (by rw [← hDs i hi]; exact hobjs i hi) (hpw i hi)
    hL.hC hxC hwf rfl hm rfl rfl hmC hrspC hkC hpc (r := []) (by rw [List.append_nil, ← hDs i hi]; exact hDp _ hi)
    (fun m hm' hso ↦ hX i hi st T I.cur m (by
      show m.regs.get64 .rdi = _
      rw [hm'.regs .rdi _ hrdiC]
      exact I.cur) hso)
    fun st3 T3 hpc3 hsv _ ↦ ?_
  rw [← hDs i hi] at T3
  have hsv' : ∀ r ∈ L.cur :: L.cnt :: L.ks, st3.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ hsv r (hL.saved r hr)
  -- `D`: the cursor on, the count down.
  obtain ⟨SD, hxD, hmD, hcurD, hcntD, hkD⟩ := hL.xD
  have hk3 := T3.kept P
  have hwf3 : (FE F m0 st3.data [] 0).WF := wf0 ⟨V.frm_mapped hk3, V.frm_noWrap⟩
  have hm3 : Match (FE F m0 st3.data [] 0) (frS (F.P + 16)) st3.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨T3.rsp.trans frm8.symm, trivial⟩ trivial trivial trivial
  refine T3.test hdk hL.hD hxD hwf3 hm3 rfl hmD ⟨(hkD .rsp List.mem_cons_self).1,
    (hkD .rsp List.mem_cons_self).2⟩ hpc3 fun st4 T4 hm4 _ hpc4 ↦ ?_
  have hcnt3 : st3.data.regs.get64 L.cnt = BitVec.ofNat 64 (n - i) :=
    (hsv' L.cnt (.tail _ List.mem_cons_self)).trans I.cnt
  have hc : (cntNz L.cnt).eval (FE F m0 st3.data [] 0) = !decide (n - i = 1) := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (st3.data.regs.get64 L.cnt) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0)) = _
    rw [hcnt3, sub1_eq0 (by omega) (by omega)]
  have hkeep : ∀ r ∈ .rsp :: L.ks, st4.data.regs.get64 r = st3.data.regs.get64 r :=
    fun r hr ↦ reg_kept hm3 hm4 (hkD r hr).1 (hkD r hr).2
  have hks : ∀ r ∈ L.ks, st4.data.regs.get64 r = kv r := fun r hr ↦
    (hkeep r (.tail _ hr)).trans ((hsv' r (.tail _ (.tail _ hr))).trans (I.keep r hr))
  rw [hc] at hpc4
  by_cases h1 : n - i = 1
  · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc4
    exact done st4 (by rw [show n = i + 1 by omega]; exact T4) hks hpc4
  · simp only [h1, decide_false, Bool.not_false, ↓reduceIte, hL.lC] at hpc4
    refine next st4 ⟨T4, ?_, ?_, hks, by omega⟩ hpc4
    · rw [hm4.regs _ _ hcurD]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 L.sz) (st3.data.regs.get64 L.cur) = _
      rw [hsv' L.cur List.mem_cons_self, I.cur, CLoop.w_succ]
    · rw [hm4.regs _ _ hcntD]
      show BinOp.apply .sub .W64 (st3.data.regs.get64 L.cnt) (BitVec.ofNat 64 1) = _
      rw [hcnt3, sub1_ofNat (by omega) (by omega), show n - i - 1 = n - (i + 1) by omega]

include V P hdk hL hSc hokC hn hDs hDp hcallee hobjs hpw hX in
/-- **The loop**, from element `i` on: every element's blocks given back, past `D` at the end. -/
theorem CLoop.run : ∀ N i st, n - i = N → L.At F rt S σ all m0 mp kv w0 n D i st →
    st.pc = Host.addrOf L.kC → ∀ {R : MachineState → Prop},
    (∀ st', Tail F rt S σ all m0 mp (D n) st' → (∀ r ∈ L.ks, st'.data.regs.get64 r = kv r) →
      st'.pc = Host.addrOf (L.kC + L.bC.length + L.bD.length) → Eventually (step1 Host.exe) R st') →
    Eventually (step1 Host.exe) R st := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro i st hN I hpc R done
  exact CLoop.step V P hdk hL hSc hokC hn hDs hDp hcallee hobjs hpw hX I hpc
    (fun st' I' hpc' ↦ ih (n - (i + 1)) (by have := I.lt; omega) (i + 1) st' rfl I' hpc' done) done

end

end

end ProverX64V3Clmul.Shim.Drop
