module

public import X86.Pilot.GkrMsgVal
public import X86.Pilot.LayerMulAdd
public import X86.Pilot.MulUnreduced
public import X86.Pilot.AccReduce

/-!
# `gkr::add_message`: the model and the contract

The Rust (`add_message(group, eq, acc)`): with `g[j] = lanes(|p| group[8 p + j])`, the products of the left pair
(children 0 and 1, `eq` scaling child 0) and of the right pair (children 2 and 3) by coefficient, then six unreduced
Karatsuba products added into `acc` (`message`). Vectors are words: an `F128x8` (`V8`) by element and word, an `Acc8`
(`A8`) by element, coefficient and half, as `F128x8::mul_unreduced` lays them out (`accOff`).

`Val.ev` evaluates a frame value's word `w` of chunk `k` over the entry's inputs. A point between calls (`At`) holds the
frame's chunks (`Live`), the caller's words (`CallFrame`, the pushes and the return address from RSP - 48), the frame as
the only bytes changed (`Fr`), RSP, RBX (`acc`), RBP and the registers the next walk reads.
-/

namespace X86.Pilot.GkrMsgModel

open X86.Sym X86.Pilot.GkrMsgVal
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-! ## The Rust -/

/-- An `F128x8`: word `h` of element `e`. -/
abbrev V8 := Nat → Nat → BitVec 64
/-- An `Acc8`: half `q` of coefficient `c` of element `e`'s unreduced product. -/
abbrev A8 := Nat → Nat → Nat → BitVec 64

def add8 (a b : V8) : V8 := fun e h => a e h ^^^ b e h
/-- `a * b`: `mul_unreduced` then `reduce`, element by element. -/
def mul8 (a b : V8) : V8 := fun e c => mulE (a e 0) (a e 1) (b e 0) (b e 1) c
def mulU8 (a b : V8) : A8 := fun e c q => (kar c (a e 0) (a e 1) (b e 0) (b e 1)).extractLsb' (64 * q) 64
def addA (a b : A8) : A8 := fun e c q => a e c q ^^^ b e c q

/-- `add_message`'s four terms, `[q(0) + q(1), c2, c3, c4]`, before they are added into `acc`. -/
def message (eq : V8) (g : Nat → V8) (i : Nat) : A8 :=
  let a0 := mul8 eq (g 0)
  let d0 := mul8 eq (add8 (g 0) (g 4))
  let left0 := mul8 a0 (g 1)
  let left2 := mul8 d0 (add8 (g 1) (g 5))
  let left1 := add8 (add8 (mul8 (add8 a0 d0) (g 5)) left0) left2
  let right0 := mul8 (g 2) (g 3)
  let right2 := mul8 (add8 (g 2) (g 6)) (add8 (g 3) (g 7))
  let right1 := add8 (add8 (mul8 (g 6) (g 7)) right0) right2
  let c0 := mulU8 left0 right0
  let c4 := mulU8 left2 right2
  let middle := mulU8 left1 right1
  let atOne := mulU8 (add8 (add8 left0 left1) left2) (add8 (add8 right0 right1) right2)
  let crossEven := mulU8 (add8 left0 left2) (add8 right0 right2)
  let crossHigh := mulU8 (add8 left1 left2) (add8 right1 right2)
  match i with
  | 0 => addA c0 atOne
  | 1 => addA (addA (addA crossEven c0) c4) middle
  | 2 => addA (addA crossHigh middle) c4
  | _ => c4

/-- Word `(e, c, q)`'s offset in an `Acc8`. -/
def accOff (e c q : Nat) : Nat := 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q

def grpP (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def eqP (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def accP (m : MachineData) : BitVec 64 := m.regs.get64 .rdx

/-- `g[j]`, `eq` and `acc[i]` as the entry's memory has them. -/
def gOf (m : MachineData) (j : Nat) : V8 := fun e h => word m.dmem (grpP m + BitVec.ofNat 64 (16 * (8 * e + j) + 8 * h))
def eqOf (m : MachineData) : V8 := fun e h => word m.dmem (eqP m + BitVec.ofNat 64 (16 * e + 8 * h))
def accOf (m : MachineData) (i : Nat) : A8 := fun e c q =>
  word m.dmem (accP m + BitVec.ofNat 64 (256 * i + accOff e c q))

/-! ## A frame value's words -/

/-- Word `w` of chunk `k` of a frame value, over the entry's inputs. -/
def _root_.X86.Pilot.GkrMsgVal.Val.ev (m : MachineData) : Val → Nat → Nat → BitVec 64
  | .g j, k, w => word m.dmem (grpP m + BitVec.ofNat 64 (16 * (8 * (2 * k + w / 2) + j) + 8 * (w % 2)))
  | .eq, k, w => word m.dmem (eqP m + BitVec.ofNat 64 (32 * k + 8 * w))
  | .acc i, k, w => word m.dmem (accP m + BitVec.ofNat 64 (256 * i + 32 * k + 8 * w))
  | .add a b, k, w => a.ev m k w ^^^ b.ev m k w
  | .mul a b, k, w => mulE (a.ev m k (2 * (w / 2))) (a.ev m k (2 * (w / 2) + 1)) (b.ev m k (2 * (w / 2)))
      (b.ev m k (2 * (w / 2) + 1)) (w % 2)
  | .mulU a b, k, w => (kar (k % 2) (a.ev m (k / 2) (2 * (w / 2))) (a.ev m (k / 2) (2 * (w / 2) + 1))
      (b.ev m (k / 2) (2 * (w / 2))) (b.ev m (k / 2) (2 * (w / 2) + 1))).extractLsb' (64 * (w % 2)) 64

/-- An `F128x8` value as words by element, an `Acc8` value by element, coefficient and half. -/
def _root_.X86.Pilot.GkrMsgVal.Val.v8 (m : MachineData) (v : Val) : V8 := fun e h =>
  v.ev m (e / 2) (2 * (e % 2) + h)
def _root_.X86.Pilot.GkrMsgVal.Val.a8 (m : MachineData) (v : Val) : A8 := fun e c q =>
  v.ev m (2 * (e / 2) + c) (2 * (e % 2) + q)

/-! ## Geometry -/

/-- The pushes' base, RSP - 48; the frame (region 0), 4800 bytes below the 32-byte aligned base. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 4800

/-- The walks' regions. -/
def R (m : MachineData) : List (BitVec 64 × Nat) :=
  [(G m, 4800), (eqP m, 128), (accP m, 1024), (grpP m, 1024), (SA m, 56)]

def baseR (m : MachineData) (r : Nat) : BitVec 64 := ((R m)[r]?.map Prod.fst).getD 0

/-- The bytes the function writes besides `acc`: the frame and the pushes. -/
def Fr (m : MachineData) (p : BitVec 64) : Prop := InRange (G m) 4800 p ∨ InRange (SA m) 48 p

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, m.regs.get64 .rbx), (8, m.regs.get64 .r12), (16, m.regs.get64 .r13), (24, m.regs.get64 .r14),
    (32, m.regs.get64 .r15), (40, m.regs.get64 .rbp), (48, word m.dmem (rspOf m))]

section
variable [XHostV]

/-- `G_SPILL`, `Acc8::reduce`'s table. -/
def T : BitVec 64 := AccReduce.T

/-- The precondition: the stack 4896 bytes from the frame's base (it covers the frame, the pushes and the return
address); `eq` (32-byte aligned), `acc` (32-byte aligned) and `group` data memory; `G_SPILL`'s words; all apart. -/
structure Pre (m : MachineData) : Prop where
  kLo : 4896 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (G m) 4896
  kNw : NoWrap (G m) 4896
  eMap : Mapped m.dmem (eqP m) 128
  eNw : NoWrap (eqP m) 128
  aMap : Mapped m.dmem (accP m) 1024
  aNw : NoWrap (accP m) 1024
  gMap : Mapped m.dmem (grpP m) 1024
  gNw : NoWrap (grpP m) 1024
  eAl : (eqP m).toNat % 32 = 0
  aAl : (accP m).toNat % 32 = 0
  tMap : Mapped m.dmem T 16
  tNw : NoWrap T 16
  t0 : word m.dmem T = BitVec.ofNat 64 G0
  t1 : word m.dmem (T + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  eK : Apart (eqP m) 128 (G m) 4896
  aK : Apart (accP m) 1024 (G m) 4896
  gK : Apart (grpP m) 1024 (G m) 4896
  tK : Apart T 16 (G m) 4896
  ea : Apart (eqP m) 128 (accP m) 1024
  eg : Apart (eqP m) 128 (grpP m) 1024
  ag : Apart (accP m) 1024 (grpP m) 1024

/-- The postcondition: `acc[i] += message[i]`; every byte but `acc`'s, the frame's and the pushes' as it was; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ i < 4, ∀ e < 8, ∀ c < 2, ∀ q < 2, word m'.dmem (accP m + BitVec.ofNat 64 (256 * i + accOff e c q)) =
    accOf m i e c q ^^^ message (eqOf m) (gOf m) i e c q) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (accP m) 1024 p ∨ Fr m p) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The frame's chunks hold their values. -/
def Live (m : MachineData) (L : List Chunk) (d : DataMem) : Prop :=
  ∀ c ∈ L, ∀ w < 4, word d (G m + BitVec.ofNat 64 (c.1 + 8 * w)) = c.2.1.ev m c.2.2 w

/-- What a walk's start needs. -/
structure Start (kk : Nat) (m : MachineData) (a : Nat) (L : List Chunk) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + a)
  cf : CallFrame m (SA m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (Fr m)
  live : Live m L st.data.dmem

/-- A point between calls, at directive `a`. -/
structure At (kk : Nat) (m : MachineData) (a : Nat) (L : List Chunk) (rg : List (Reg64 × Nat × Nat))
    (st : MachineState) : Prop where
  start : Start kk m a L st
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  rbx : st.data.regs.get64 .rbx = accP m
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  regs : ∀ p ∈ rg, st.data.regs.get64 p.1 = baseR m p.2.1 + BitVec.ofNat 64 p.2.2

/-- The walks' environment, the return address after the call at `b`. -/
def E (kk : Nat) (m : MachineData) (st : MachineState) (b : Nat) : Env :=
  Env.ofMachine st.data (R m) (fun _ => 0) (Host.addrOf (kk + b)).toBitVec

end

end

end X86.Pilot.GkrMsgModel
