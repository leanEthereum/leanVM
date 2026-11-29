module

public import X86.Pilot.NC4Walks
public import X86.Pilot.EndRun

/-!
# `skip::sums`' pool task (`New_call_4`): the model, the contract and the task loop's invariants

The Rust (`map_collect` and `fold_reduce` in `crates/stable_prover/parallel/src/lib.rs`): for each item `i` of the
task's range `s..e`, `out[i] = fold(block(i, n_tasks, blocks), [F128Unreduced::ZERO; 162], fold)`, `fold` being
`skip::sums`' closure #1 (`crates/stable_prover/keccak_gkr/src/skip.rs`), which XORs each task's 130 products into
the accumulator's slots. The accumulator is 648 words; `c m j w` is word `w` of task `j`'s contribution (the fold's
body, from directive 48 back to 48 or on to 495), a parameter of this file: the contract holds for any `c` the body
realizes (`BodyOk`). `accV c m i n w` is word `w` after the item's first `n` tasks, `outV c m i w` the item's output.
-/

namespace X86.Pilot.NC4Model

open X86.Sym X86.Code.F.New_call_4 X86.Pilot.NC4Walks
open X86.Pilot.EndRun (and_m32 mapped_sub)

@[expose] public section

/-- The XOR of `f i` for `i < n`. -/
def xs : Nat → (Nat → BitVec 64) → BitVec 64
  | 0, _ => 0
  | n + 1, f => xs n f ^^^ f n

/-- A fold's contribution: word `w` of task `j`'s XOR into the accumulator, from the machine at the entry. -/
abbrev Cf := MachineData → Nat → Nat → BitVec 64

/-! ## The arguments -/

def clo (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- Closure word `o`: `&n_tasks` (8), `&blocks` (16), the fold's closure (24), `out` (32). -/
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clo m + BitVec.ofNat 64 o)
def nP (m : MachineData) : BitVec 64 := cw m 8
def bP (m : MachineData) : BitVec 64 := cw m 16
def fcP (m : MachineData) : BitVec 64 := cw m 24
def outB (m : MachineData) : BitVec 64 := cw m 32
def nV (m : MachineData) : BitVec 64 := word m.dmem (nP m)
def bV (m : MachineData) : BitVec 64 := word m.dmem (bP m)

/-- `block(i, n_tasks, blocks)`, as the binary computes it (the products wrapping). -/
def loV (m : MachineData) (i : Nat) : BitVec 64 := nV m * BitVec.ofNat 64 i / bV m
def hiV (m : MachineData) (i : Nat) : BitVec 64 := nV m * (BitVec.ofNat 64 i + 1) / bV m
def loN (m : MachineData) (i : Nat) : Nat := (loV m i).toNat
def hiN (m : MachineData) (i : Nat) : Nat := (hiV m i).toNat

/-- The accumulator after item `i`'s first `n` tasks, and the item's output. -/
def accV (c : Cf) (m : MachineData) (i n w : Nat) : BitVec 64 := xs n fun u => c m (loN m i + u) w
def outV (c : Cf) (m : MachineData) (i w : Nat) : BitVec 64 := accV c m i (hiN m i - loN m i) w

/-! ## The stack and the slots -/

def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
/-- The frame: 92032 bytes below the aligned area, RSP 32 into it. -/
def F (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 92032
/-- The stack below the return address, the callees' frames included. -/
def T0 (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 93888
/-- `out[i]` and the range's slots. -/
def slotA (m : MachineData) (i : Nat) : BitVec 64 := outB m + BitVec.ofNat 64 (5184 * i)
def outS (m : MachineData) : BitVec 64 := slotA m (sOf m)
def oN (m : MachineData) : Nat := 5184 * (eOf m - sOf m)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, m.regs.get64 .rbx), (8, m.regs.get64 .r12), (16, m.regs.get64 .r13), (24, m.regs.get64 .r14),
    (32, m.regs.get64 .r15), (40, m.regs.get64 .rbp), (48, word m.dmem (rspOf m))]

section
variable [Host]

/-- The precondition of the task loop: the closure, `n_tasks` and `blocks` data memory, not wrapping, apart from the
stack, the slots and each other; the slots apart from the stack; `blocks` nonzero; DF clear. The fold's body adds its
own (`BodyOk`'s `BP`). -/
structure Pre (m : MachineData) : Prop where
  bPos : bV m ≠ 0
  kLo : 93888 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T0 m) 93896
  kNw : NoWrap (T0 m) 93896
  df : m.df = false
  cMap : Mapped m.dmem (clo m) 40
  cNw : NoWrap (clo m) 40
  nMap : Mapped m.dmem (nP m) 8
  nNw : NoWrap (nP m) 8
  bMap : Mapped m.dmem (bP m) 8
  bNw : NoWrap (bP m) 8
  oMap : Mapped m.dmem (outS m) (oN m)
  oNw : NoWrap (outS m) (oN m)
  oK : Apart (outS m) (oN m) (T0 m) 93896
  cK : Apart (clo m) 40 (T0 m) 93896
  nK : Apart (nP m) 8 (T0 m) 93896
  bK : Apart (bP m) 8 (T0 m) 93896
  cO : Apart (clo m) 40 (outS m) (oN m)
  nO : Apart (nP m) 8 (outS m) (oN m)
  bO : Apart (bP m) 8 (outS m) (oN m)
  nb : Apart (nP m) 8 (bP m) 8

/-- Written by items `s .. i` and the stack. -/
def Wr (m : MachineData) (i : Nat) (p : BitVec 64) : Prop :=
  InRange (outS m) (5184 * (i - sOf m)) p ∨ InRange (T0 m) 93888 p

/-- The postcondition: `out[i]` for each item of the range; nothing written but the slots and the stack below the
return address; the callee-saved registers kept. -/
def Post (c : Cf) (m m' : MachineData) : Prop :=
  (∀ i, sOf m ≤ i → i < eOf m → ∀ w < 648, word m'.dmem (slotA m i + BitVec.ofNat 64 (8 * w)) = outV c m i w) ∧
    SameOutside m.dmem m'.dmem (Wr m (eOf m)) ∧ Saved m m'

def Ret (c : Cf) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post c m st.data

/-! ## The invariants -/

/-- A frame word. -/
def fw (m : MachineData) (d : DataMem) (o : Nat) : BitVec 64 := word d (F m + BitVec.ofNat 64 o)

/-- What every point after the prologue keeps: RBP, the caller's words, the prologue's frame words. -/
structure Fx (m : MachineData) (st : MachineState) : Prop where
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (ws m) st.data
  c32 : fw m st.data.dmem 32 = fcP m
  c80 : fw m st.data.dmem 80 = nP m
  c88 : fw m st.data.dmem 88 = outB m
  c96 : fw m st.data.dmem 96 = m.regs.get64 .rdx

/-- Items `s .. i` done, nothing else written but the stack. -/
structure Dn (c : Cf) (m : MachineData) (i : Nat) (d : DataMem) : Prop where
  done : ∀ i', sOf m ≤ i' → i' < i → ∀ w < 648, word d (slotA m i' + BitVec.ofNat 64 (8 * w)) = outV c m i' w
  frame : SameOutside m.dmem d (Wr m i)

/-- The accumulator after `n` tasks of item `i`. -/
def Acc (c : Cf) (m : MachineData) (i n : Nat) (d : DataMem) : Prop :=
  ∀ w < 648, fw m d (1568 + 8 * w) = accV c m i n w

/-- Item `i` under way. -/
structure It (c : Cf) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  ge : sOf m ≤ i
  lt : i < eOf m
  rsp : rspOf st.data = F m + BitVec.ofNat 64 32
  r12 : st.data.regs.get64 .r12 = 0
  fx : Fx m st
  dn : Dn c m i st.data.dmem

/-- An item's head (32). -/
structure H32 (k : Nat) (c : Cf) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 32)
  it : It c m i st
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 i
  r13 : st.data.regs.get64 .r13 = F m + BitVec.ofNat 64 1568
  r14 : st.data.regs.get64 .r14 = nP m
  r15 : st.data.regs.get64 .r15 = bP m

/-- Back from `memset` (37): the accumulator zero. -/
structure A37 (k : Nat) (c : Cf) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 37)
  it : It c m i st
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 i
  r14 : st.data.regs.get64 .r14 = nP m
  r15 : st.data.regs.get64 .r15 = bP m
  acc : Acc c m i 0 st.data.dmem

/-- Back from `block` (41). -/
structure A41 (k : Nat) (c : Cf) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 41)
  it : It c m i st
  rax : st.data.regs.get64 .rax = loV m i
  rdx : st.data.regs.get64 .rdx = hiV m i
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 i
  r15 : st.data.regs.get64 .r15 = bP m
  acc : Acc c m i 0 st.data.dmem

/-- Task `j`'s head (48), the fold's body's entry: the block's end, `&blocks` and `i` in the frame. -/
structure T48 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 48)
  it : It c m i st
  ge : loN m i ≤ j
  lt : j < hiN m i
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 j
  w40 : fw m st.data.dmem 40 = hiV m i
  w48 : fw m st.data.dmem 48 = bP m
  w56 : fw m st.data.dmem 56 = BitVec.ofNat 64 i
  acc : Acc c m i (j - loN m i) st.data.dmem

/-- The fold done (495). -/
structure A495 (k : Nat) (c : Cf) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 495)
  it : It c m i st
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 i
  r14 : st.data.regs.get64 .r14 = bP m
  acc : Acc c m i (hiN m i - loN m i) st.data.dmem

/-- Back from the first copy (507): the output at 6752. -/
structure A507 (k : Nat) (c : Cf) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 507)
  it : It c m i st
  rbx : st.data.regs.get64 .rbx = outB m + BitVec.ofNat 64 i * 5184#64
  r13 : st.data.regs.get64 .r13 = F m + BitVec.ofNat 64 1568
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i + 1
  r15 : st.data.regs.get64 .r15 = bP m
  cp : ∀ w < 648, fw m st.data.dmem (6752 + 8 * w) = outV c m i w

/-- Back from the second copy (513): item `i` done. -/
structure A513 (k : Nat) (c : Cf) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 513)
  ge : sOf m ≤ i
  lt : i < eOf m
  rsp : rspOf st.data = F m + BitVec.ofNat 64 32
  r12 : st.data.regs.get64 .r12 = 0
  fx : Fx m st
  dn : Dn c m (i + 1) st.data.dmem
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (i + 1)
  r13 : st.data.regs.get64 .r13 = F m + BitVec.ofNat 64 1568
  r14 : st.data.regs.get64 .r14 = nP m
  r15 : st.data.regs.get64 .r15 = bP m

/-- The exit (516): every item done. -/
structure X516 (k : Nat) (c : Cf) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 516)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 32
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (ws m) st.data
  dn : Dn c m (eOf m) st.data.dmem

/-- **The fold's body**, from task `j`'s head to the next task's or past the block's last, under its own precondition
`BP`: the hypothesis the task loop's contract takes. -/
def BodyOk (k : Nat) (c : Cf) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j st, T48 k c m i j st →
    Eventually (step1 Host.exe) (fun st' => T48 k c m i (j + 1) st' ∨ A495 k c m i st') st

end

/-! ## Geometry -/

theorem geo {m : MachineData} (h : 93888 ≤ (rspOf m).toNat) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (F m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 92032 ∧
      (T0 m).toNat = (rspOf m).toNat - 93888 := by
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsa, ?_, by unfold T0; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega⟩
  unfold F
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
  omega

theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

section

/-- The places of the frame, the saves and the stack: the callees' frames (1776 bytes below the frame) inside it. -/
theorem gp {m : MachineData} (hpre : Pre m) :
    (F m).toNat % 32 = 0 ∧ (T0 m).toNat + 1776 ≤ (F m).toNat ∧ (F m).toNat + 92032 ≤ (SA m).toNat ∧
      (SA m).toNat + 48 = (rspOf m).toNat ∧ (T0 m).toNat + 93888 = (rspOf m).toNat ∧
      (T0 m).toNat + 93896 ≤ 2 ^ 64 := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  omega

theorem f_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 92032) :
    (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := by
  obtain ⟨-, -, h2, h3, -, h5⟩ := gp hpre
  rw [toNat_add_ofNat _ _ (by omega)]

theorem mapF {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (F m) 92032 ∧ NoWrap (F m) 92032 := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk, by unfold NoWrap; omega⟩

theorem mapSA {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (SA m) 56 ∧ NoWrap (SA m) 56 := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk, by unfold NoWrap; omega⟩

/-- A read region apart from the stack and the slots keeps its words. -/
theorem rdW {m : MachineData} {d : DataMem} {i : Nat} (hpre : Pre m) (hi : i ≤ eOf m)
    (hf : SameOutside m.dmem d (Wr m i))
    {a : BitVec 64} {n : Nat} (hna : NoWrap a n) (hk : Apart a n (T0 m) 93896) (ho : Apart a n (outS m) (oN m))
    {o : Nat} (hon : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  have k0 := hpre.kNw
  have o0 := hpre.oNw
  unfold NoWrap at k0 o0 hna
  unfold Apart at hk ho
  unfold oN at ho o0
  refine hf.word fun j hj h => ?_
  have ha : (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = a.toNat + o + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have : 5184 * (i - sOf m) ≤ 5184 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
  rcases h with h | h
  · rw [inRange_iff (by omega), ha] at h; omega
  · rw [inRange_iff (by omega), ha] at h; omega

end

end

end X86.Pilot.NC4Model
