module

public import X86.Auto.ViewSpec
public import X86.Auto.LMA

/-!
# `keccak_gkr::layer::position_round` (`Layer_position_round_e793e44d`): the contract as views

`position_round(t, kappa)` (RDI the result `[F128; 4]`, RSI `t`'s base, RDX its length, RCX and R8 `kappa`'s words):
over each whole chunk of eight `F128`s `e[0..8]` of `t`, with `line(k) = [e[k], e[k] + e[4 + k]]`, `a = kappa
line(1) + [kappa + line(2)[0], line(2)[1]] line(3)` (three coefficients), and `h += line(0) a` (four coefficients),
the polynomial products of `mul_add`. `PreV`: the frame with `mul_add`'s window, the result owned; the chunks read
(the first `128 (len / 8)` bytes of `t`) and `mul`'s table read-only. `PostV`: only the frame below the return slot
and the result written, the result the model's `h`.
-/

namespace X86.Auto.PRound

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

section
variable [XHostV] [AllocModel]

abbrev P : Type := BitVec 64 × BitVec 64

def outP (m : MachineData) : BitVec 64 := reg m .rdi
def tP (m : MachineData) : BitVec 64 := reg m .rsi
def nT (m : MachineData) : Nat := (reg m .rdx).toNat
/-- The chunks. -/
def nCh (m : MachineData) : Nat := nT m / 8
def kap (m : MachineData) : P := (reg m .rcx, reg m .r8)
/-- The frame: six pushes, the locals, `mul_add`'s window, below the return slot. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 368
def T : BitVec 64 := LMA.T

def own (m : MachineData) : List Rng := [(W m, 376), (outP m, 64)]
def ro (m : MachineData) : List Rng := [(tP m, 128 * nCh m), (T, 16)]

/-- Element `k` of chunk `p`. -/
def elt (m : MachineData) (p k : Nat) : P :=
  (word m.dmem (tP m + BitVec.ofNat 64 (128 * p + 16 * k)), word m.dmem (tP m + BitVec.ofNat 64 (128 * p + 16 * k + 8)))

/-- `acc += a * b` after `n` rows of `a`: `acc[i + t] += a[i] b[t]`, `t < nb`. -/
def mAddR (acc a b : Nat → P) (nb : Nat) : Nat → Nat → P
  | 0, j => acc j
  | n + 1, j => pxor (mAddR acc a b nb n j)
      (if n ≤ j ∧ j - n < nb then mulP (a n).1 (a n).2 (b (j - n)).1 (b (j - n)).2 else (0, 0))

/-- `line(k)` of chunk `p`: `[e[k], e[k] + e[4 + k]]`. -/
def lineP (m : MachineData) (p k : Nat) (i : Nat) : P := if i = 0 then elt m p k else pxor (elt m p k) (elt m p (k + 4))
def kapV (m : MachineData) (_ : Nat) : P := kap m
def zeroV (_ : Nat) : P := (0, 0)
/-- `a`: `kappa line(1) + [kappa + line(2)[0], line(2)[1]] line(3)`. -/
def s1 (m : MachineData) (p : Nat) : Nat → P := mAddR zeroV (kapV m) (lineP m p 1) 2 1
def cA (m : MachineData) (p : Nat) (i : Nat) : P := if i = 0 then pxor (kap m) (lineP m p 2 0) else lineP m p 2 1
def s2 (m : MachineData) (p : Nat) : Nat → P := mAddR (s1 m p) (cA m p) (lineP m p 3) 2 2
/-- `h` after chunks `0..n`. -/
def hAfter (m : MachineData) : Nat → Nat → P
  | 0 => zeroV
  | n + 1 => fun j => mAddR (hAfter m n) (lineP m n 0) (s2 m n) 3 2 j

def outW (d : DataMem) (m : MachineData) (j h : Nat) : BitVec 64 := word d (outP m + BitVec.ofNat 64 (16 * j + 8 * h))

structure PreV (m : MachineData) : Prop where
  sep : Sep m.dmem (own m) (ro m)
  sp : 368 ≤ (rspOf m).toNat
  df : m.df = false
  nLt : nT m < 2 ^ 59
  tV : word128 m.dmem T = EqTableSerial.gSpill
  tAl : T.toNat % 2 ^ 4 = 0

def PostV (m m' : MachineData) : Prop :=
  PostN m m' [(W m, 368), (outP m, 64)] ∧
    ∀ j < 4, outW m'.dmem m j 0 = (hAfter m (nCh m) j).1 ∧ outW m'.dmem m j 1 = (hAfter m (nCh m) j).2

end

end

end X86.Auto.PRound
