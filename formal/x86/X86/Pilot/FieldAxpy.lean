module

public import X86.Sym
public import X86.Sym.LaneSimp
public import X86.Spec.Frame
public import X86.Pilot.FieldMul
public import X86.Code.F.Field_axpy
public meta import X86.Code.F.Field_axpy
public meta import X86.Sym

/-!
# Pilot: `field::axpy`, a loop around a call

`axpy(y, a, x)` (`crates/stable_prover/primitives/src/field/mod.rs`): `y[i] += mul(a, x[i])` for each `i`, after
`assert_eq!(y.len(), x.len())`; `y` at RDI, RSI elements, `a` in RCX:RDX, `x` at R8, R9 elements. The function saves
six callee-saved registers in a frame of 56 bytes below its return address and calls `field::mul` once per element,
whose contract (`X86.Pilot.FieldMul.spec`) the proof applies at the call.
-/

namespace X86.Pilot.FieldAxpy

open X86.Sym X86.Model X86.Code.F.Field_axpy

@[expose] public section

/-! ## The blocks -/

/-- The entry's state: the six saves and the alignment slot, 56 bytes below RSP, region 0. -/
def SE : SState := init [56] [(.rsp, .ptr 0 56)]

sym_block entry := exec b0 SE

/-- After the length check, the same environment. -/
def SE1 : SState := ((exec b0 SE).map Prod.fst).getD SE

sym_block save := exec b1 SE1

/-- After the saves. -/
def SE2 : SState := ((exec b1 SE1).map Prod.fst).getD SE

sym_block setup := exec b2 SE2

/-- The loop head's state: `x[i]`, 16 bytes at RBX + RBP, region 0; the return address `call` pushes, 8 bytes
below RSP, region 1. -/
def SL : SState := init [16, 8] [(.rsp, .ptr 1 8)] [] [] [(.bin .add .W64 (.reg .rbx) (.reg .rbp), 0, 0)]

sym_block head := exec b3 SL

/-- After the call: `y[i]`, 16 bytes at R13 + RBP, region 0. -/
def SA : SState := init [16] [] [] [] [(.bin .add .W64 (.reg .r13) (.reg .rbp), 0, 0)]

sym_block update := exec b4 SA

/-- The exit's state: the frame and the return address, 64 bytes from RSP, region 0. -/
def SX : SState := init [64] [(.rsp, .ptr 0 0)]

sym_block restore := exec b5 SX

/-! ## The contract -/

section
variable [Host]

/-- `field::mul`'s `G_SPILL`. -/
abbrev tableAddr : BitVec 64 := FieldMul.tableAddr

/-- `y`, its length, `x` and `a`. -/
def y (m : MachineData) : BitVec 64 := reg m .rdi
def n (m : MachineData) : Nat := (reg m .rsi).toNat
def x (m : MachineData) : BitVec 64 := reg m .r8
def aV (m : MachineData) : V := pair (reg m .rcx) (reg m .rdx)

/-- Element `j` of `y` and of `x`. -/
def yAt (m : MachineData) (j : Nat) : BitVec 64 := y m + BitVec.ofNat 64 (16 * j)
def xAt (m : MachineData) (j : Nat) : BitVec 64 := x m + BitVec.ofNat 64 (16 * j)

/-- The stack the function uses: 64 bytes below the return address, which it then reads. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 64

/-- `y[j] + mul(a, x[j])`. -/
def out (m : MachineData) (j : Nat) : V :=
  word128 m.dmem (yAt m j) ^^^ mulF128 (word128 m.dmem tableAddr) (aV m) (word128 m.dmem (xAt m j))

/-- The precondition: the lengths equal; `y`, `x`, `G_SPILL` and the stack mapped, apart, none wrapping around. -/
structure Pre (m : MachineData) : Prop where
  len : reg m .r9 = reg m .rsi
  size : 16 * n m < 2 ^ 64
  yMap : Mapped m.dmem (y m) (16 * n m)
  yNw : NoWrap (y m) (16 * n m)
  xMap : Mapped m.dmem (x m) (16 * n m)
  xNw : NoWrap (x m) (16 * n m)
  yx : Apart (y m) (16 * n m) (x m) (16 * n m)
  tMap : Mapped m.dmem tableAddr 16
  tNw : NoWrap tableAddr 16
  tAl : tableAddr.toNat % 2 ^ 4 = 0
  sp : 64 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 72
  fNw : NoWrap (F m) 72
  yF : Apart (y m) (16 * n m) (F m) 72
  xF : Apart (x m) (16 * n m) (F m) 72
  tF : Apart tableAddr 16 (F m) 72
  ty : Apart tableAddr 16 (y m) (16 * n m)
  tx : Apart tableAddr 16 (x m) (16 * n m)

/-- The postcondition: `y[j] += mul(a, x[j])` for each `j`; every other byte as it was but the stack below the return
address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < n m, word128 m'.dmem (yAt m j) = out m j) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (y m) (16 * n m) p ∨ InRange (F m) 64 p) ∧ Saved m m'

/-- Where the frame keeps each saved register, from `F`. -/
def slots : List (Reg64 × Nat) := [(.rbp, 56), (.r15, 48), (.r14, 40), (.r13, 32), (.r12, 24), (.rbx, 16)]

/-- Memory once `i` elements are done: the saves in the frame, `y`'s first `i` elements, every other byte as it
was but those and the stack. -/
structure Body (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  saves : ∀ p ∈ slots, word d.dmem (F m + BitVec.ofNat 64 p.2) = reg m p.1
  done : ∀ j < i, word128 d.dmem (yAt m j) = out m j
  frame : SameOutside m.dmem d.dmem fun p => InRange (y m) (16 * i) p ∨ InRange (F m) 64 p
  kept : Kept m.dmem d.dmem

/-- The loop's head, `i` elements done. -/
structure Head (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b3Offset)
  lt : i < n m
  rbp : reg st.data .rbp = BitVec.ofNat 64 (16 * i)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (16 * n m)
  r13 : reg st.data .r13 = y m
  rbx : reg st.data .rbx = x m
  r14 : reg st.data .r14 = reg m .rcx
  r15 : reg st.data .r15 = reg m .rdx
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  body : Body m i st.data

/-- The exit, every element done. -/
structure AtExit (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b5Offset)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  body : Body m (n m) st.data

omit [Host] in
/-- `F + 64` is the return address's. -/
theorem F_add_64 (m : MachineData) : F m + BitVec.ofNat 64 64 = rspOf m := BitVec.sub_add_cancel _ _

/-- `F + c`, below the return address. -/
theorem F_add {m : MachineData} (hpre : Pre m) {c : Nat} (hc : c < 72) :
    (F m + BitVec.ofNat 64 c).toNat = (rspOf m).toNat - 64 + c := by
  have hsp := hpre.sp
  have hF : (F m).toNat = (rspOf m).toNat - 64 := by
    unfold F
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hnw := hpre.fNw
  unfold NoWrap at hnw
  rw [toNat_add_ofNat _ _ (by omega), hF]

/-- The entry's environment: the frame below RSP. -/
abbrev RE (m : MachineData) : List (BitVec 64 × Nat) := [(F m + BitVec.ofNat 64 8, 56)]

/-- The frame, as the entry leaves it. -/
theorem body_entry {m : MachineData} (hpre : Pre m) {S : SState} {d : MachineData}
    (hwf : (Env.ofMachine m (RE m)).WF) (hm : Match (Env.ofMachine m (RE m)) S d) (hr : S.regions[0]? = some 56)
    (hw : writesOnly S [0] = true)
    (hs : slots.all (fun p => decide (loadSym S.mem 0 (p.2 - 8) 8 = .reg p.1)) = true) : Body m 0 d where
  saves p hp := by
    have heq := of_decide_eq_true (List.all_eq_true.mp hs p hp)
    have h8 : 8 ≤ p.2 ∧ p.2 - 8 + 8 ≤ 56 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [show F m + BitVec.ofNat 64 p.2 = F m + BitVec.ofNat 64 8 + BitVec.ofNat 64 (p.2 - 8) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h8.1], hm.word hwf hr rfl h8.2, heq]
    rfl
  done j hj := absurd hj (Nat.not_lt_zero j)
  frame := (hm.sameOutside_only hwf hw).mono fun a ⟨r, hr', b, sz, hb, hin⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    subst hr'
    simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr (hin.widen (by omega) (Nat.le_trans (by omega) hpre.fNw) (by omega))
  kept := hm.kept hwf

/-- **The entry**: the saves made, the machine reaches the loop's head with nothing done, or the exit when `y` is
empty. -/
theorem entry_step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => Head k m 0 st ∨ AtExit k m st) ⟨m, Host.addrOf k⟩ := by
  let R : List (BitVec 64 × Nat) := [(F m + BitVec.ofNat 64 8, 56)]
  have hmapE : Mapped m.dmem (F m + BitVec.ofNat 64 8) 56 := hpre.fMap.shift (by omega)
  have hnwE : NoWrap (F m + BitVec.ofNat 64 8) 56 := hpre.fNw.shift (by omega) (by omega)
  have hwf : (Env.ofMachine m R).WF := Env.wf_of ⟨⟨hmapE, hnwE⟩, trivial⟩ (by simp [R])
  have hm : Match (Env.ofMachine m R) SE m := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf m = F m + BitVec.ofNat 64 8 + BitVec.ofInt 64 56
    rw [BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofInt 64 56 = BitVec.ofNat 64 64 by decide, F_add_64]
  refine exec_then (hp.block b0_in_code (List.cons_ne_nil _ _)) entry hwf (fun l h => by cases h) hm
    fun st1 hm1 hpc1 => ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, Env.ofMachine_regs,
    show m.regs.get64 .r9 = m.regs.get64 .rsi from hpre.len, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at hpc1
  have hm1 : Match (Env.ofMachine m R) SE1 st1.data := by rw [SE1, exec_state entry]; exact hm1
  refine exec_at (hp.block b1_in_code (List.cons_ne_nil _ _)) save hwf (fun l h => by cases h)
    (by rw [hpc1, ← b0_end, b0Offset, Nat.zero_add]) hm1 fun st2 hm2 hpc2 => ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, Env.ofMachine_regs] at hpc2
  have hrsp : ∀ (S : SState) (d : MachineData), Match (Env.ofMachine m R) S d → S.reg .rsp = some (.ptr 0 0) →
      rspOf d = F m + BitVec.ofNat 64 8 := fun S d hm h => (hm.regs .rsp _ h).trans (BitVec.add_zero _)
  by_cases hn : n m = 0
  · -- `y` empty: to the exit.
    have hz : m.regs.get64 .rsi = 0#64 := BitVec.eq_of_toNat_eq (by simpa [n, reg] using hn)
    simp only [low_W64, ext_W64, BitVec.and_self, hz, beq_self_eq_true, ↓reduceIte] at hpc2
    refine .done _ (.inr ⟨?_, hrsp _ _ hm2 rfl, hn ▸ body_entry hpre hwf hm2 rfl (by decide) (by decide)⟩)
    rw [hpc2, hp.label l_4_at]
  · have hz : (m.regs.get64 .rsi == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      apply hn
      simp [n, reg, h]
    simp only [low_W64, ext_W64, BitVec.and_self, hz, Bool.false_eq_true, ↓reduceIte] at hpc2
    have hm2' : Match (Env.ofMachine m R) SE2 st2.data := by rw [SE2, exec_state save]; exact hm2
    refine exec_at (hp.block b2_in_code (List.cons_ne_nil _ _)) setup hwf (fun l h => by cases h)
      (by rw [hpc2, Nat.add_assoc, b1_end]) hm2' fun st3 hm3 hpc3 => .done _ (.inl ⟨?_, by omega, ?_, ?_,
        (hm3.regs .r13 _ rfl).trans rfl, (hm3.regs .rbx _ rfl).trans rfl, (hm3.regs .r14 _ rfl).trans rfl,
        (hm3.regs .r15 _ rfl).trans rfl, hrsp _ _ hm3 rfl, body_entry hpre hwf hm3 rfl (by decide) (by decide)⟩)
    · rw [hpc3, Nat.add_assoc, b2_end]
    · exact (hm3.regs .rbp _ rfl).trans rfl
    · refine (hm3.regs .r12 _ rfl).trans ?_
      have hs := hpre.size
      simp only [n, reg] at hs
      simp only [Sym.eval, BinOp.apply, Env.ofMachine_regs, shiftCount, low, ext]
      apply BitVec.eq_of_toNat_eq
      simp [Width.bits, shiftMask, Nat.shiftLeft_eq, n, reg]
      omega

/-- The bytes from `F + c`, `c ≥ 64`, the return address's, lie outside the frame and `y`. -/
theorem ret_outside {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 8) (j : Nat) (hj : j ≤ n m) :
    ¬(InRange (y m) (16 * j) (F m + BitVec.ofNat 64 (64 + i)) ∨ InRange (F m) 64 (F m + BitVec.ofNat 64 (64 + i))) := by
  have hnw := hpre.fNw
  rintro (h | h)
  · have := not_inRange_of_apart (i := 64 + i) hpre.yF.symm hpre.fNw hpre.yNw (by omega)
    exact this (h.mono (by omega))
  · rw [inRange_iff (Nat.le_trans (by omega) hnw)] at h
    unfold NoWrap at hnw
    rw [toNat_add_ofNat _ _ (by omega)] at h
    omega

/-- **The exit**: the saved registers restored, the machine returns. -/
theorem exit_step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : AtExit k m st) :
    Eventually (step1 Host.exe)
      (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st := by
  obtain ⟨hpc, hsp, hb⟩ := hA
  obtain ⟨d, pc⟩ := st
  simp only at hpc hsp
  subst hpc
  let R : List (BitVec 64 × Nat) := [(F m + BitVec.ofNat 64 8, 64)]
  have hmapX : Mapped d.dmem (F m + BitVec.ofNat 64 8) 64 := (hpre.fMap.shift (by omega)).of_kept hb.kept
  have hnwX : NoWrap (F m + BitVec.ofNat 64 8) 64 := hpre.fNw.shift (by omega) (by omega)
  have hwf : (Env.ofMachine d R).WF := Env.wf_of ⟨⟨hmapX, hnwX⟩, trivial⟩ (by simp [R])
  have hm : Match (Env.ofMachine d R) SX d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hload : ∀ o, o + 8 ≤ 64 → (Env.ofMachine d R).load 0 o 8 = word d.dmem (F m + BitVec.ofNat 64 (8 + o)) :=
    fun o ho => by rw [load_eq rfl hmapX ho, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsave : ∀ p ∈ slots, (Env.ofMachine d R).load 0 (p.2 - 8) 8 = reg m p.1 := fun p hp => by
    have h8 : 8 ≤ p.2 ∧ p.2 - 8 + 8 ≤ 64 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hload _ h8.2, Nat.add_sub_cancel' h8.1]
    exact hb.saves p hp
  refine exec_then (hp.block b5_in_code (List.cons_ne_nil _ _)) restore hwf (fun l h => by cases h) hm
    fun st' hm' hpc' => .done _ ⟨?_, ?_, ?_⟩
  · simp only [PcOk, Sym.eval] at hpc'
    rw [hpc', hload 56 (by omega), show F m + BitVec.ofNat 64 (8 + 56) = F m + BitVec.ofNat 64 (64 + 0) from rfl,
      hb.frame.word fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]
        exact ret_outside hpre hi _ (Nat.le_refl _),
      Nat.add_zero, F_add_64]
    rfl
  · refine (hm'.regs .rsp _ rfl).trans ?_
    show F m + BitVec.ofNat 64 8 + BitVec.ofInt 64 64 = rspOf m + 8#64
    rw [BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofInt 64 64 = BitVec.ofNat 64 64 + 8#64 by decide,
      ← BitVec.add_assoc, F_add_64]
  · have hd : st'.data.dmem = d.dmem := Match.dmem_eq hm' hwf rfl
    refine ⟨fun j hj => hd ▸ hb.done j hj, fun p hp => (congrArg (·.get? p) hd).trans (hb.frame p hp),
      fun r hr => ?_, fun p h => hd ▸ hb.kept p h⟩
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm'.regs .rbx _ rfl).trans (hsave (.rbx, 16) (by simp [slots]))
    · exact (hm'.regs .rbp _ rfl).trans (hsave (.rbp, 56) (by simp [slots]))
    · exact (hm'.regs .r12 _ rfl).trans (hsave (.r12, 24) (by simp [slots]))
    · exact (hm'.regs .r13 _ rfl).trans (hsave (.r13, 32) (by simp [slots]))
    · exact (hm'.regs .r14 _ rfl).trans (hsave (.r14, 40) (by simp [slots]))
    · exact (hm'.regs .r15 _ rfl).trans (hsave (.r15, 48) (by simp [slots]))
end

end

end X86.Pilot.FieldAxpy
