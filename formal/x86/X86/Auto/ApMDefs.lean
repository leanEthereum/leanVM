module

public import X86.Auto.ViewSpec
public import X86.Auto.LMALoop
public import X86.Pilot.FieldMul
public import X86.Pilot.ReduceMap

/-!
# `ring_switch::apply_map` (`Ring_switch_apply_map_4f483979`): the contract as views

`apply_map(value, challenges)` (RDI, RSI `value`'s limbs, RDX the sixteen challenges, `f = [0, 8)`, `g = [8, 16)`):
`Psi` from the `g_b` on `value`'s Frobenius powers (`acc += c * base; base = base^2`, once per coefficient), then `Phi`
from the `f_p` on `Psi`'s powers `2^(8p)` (eight squarings per coefficient). The square is `mul_wide` per limb and
the reduction of `[s0 ^ s1, s1 << 1]`. `PreV`: the frame with `try_map`'s red zone, owned; the challenges and `mul`'s
table read-only. `PostV`: only the frame below the return slot written, RAX:RDX the result.
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V
open X86.Pilot.LayerMulAdd (mulP pxor)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

abbrev P : Type := BitVec 64 × BitVec 64

/-- `F128` zero. -/
def zeroP : P := (0, 0)

/-- `mul_wide(a, a)`: the carry-less square of a limb. -/
def cl (a : BitVec 64) : BitVec 128 := X86.Model.clmul 0 (0#64 ++ a) (0#64 ++ a)

/-- `F128::square`: `[s0 ^ s1, s1 << 1]` reduced, `s_i` the limbs' squares. -/
def sqP (b : P) : P :=
  let d := cl b.1 ^^^ cl b.2
  let s := cl b.2
  (red64 (d.extractLsb' 0 64) (d.extractLsb' 64 64),
    red64 (s.extractLsb' 0 64 <<< 1) (s.extractLsb' 64 64 <<< 1 ||| s.extractLsb' 0 64 >>> 63))

/-- `n` squarings. -/
def sqn : Nat → P → P
  | 0, b => b
  | n + 1, b => sqP (sqn n b)

section
variable [XHostV] [AllocModel]

def vP (m : MachineData) : P := (reg m .rdi, reg m .rsi)
def chA (m : MachineData) : BitVec 64 := reg m .rdx
/-- The frame: six pushes, the locals, the call's return slot and `try_map`'s red zone, below the return slot. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 280
def T : BitVec 64 := FieldMul.tableAddr

def ownC (m : MachineData) : List Rng := [(W m, 288)]
def roC (m : MachineData) : List Rng := [(chA m, 256), (T, 16)]

/-- Challenge `i`. -/
def chP (m : MachineData) (i : Nat) : P :=
  (word m.dmem (chA m + BitVec.ofNat 64 (16 * i)), word m.dmem (chA m + BitVec.ofNat 64 (16 * i + 8)))

/-- `(acc, base)` of one stage over coefficients `o ..`, `sq` squarings each, after `j` coefficients. -/
def stg (m : MachineData) (o sq : Nat) (b0 : P) : Nat → P × P
  | 0 => (zeroP, b0)
  | j + 1 => (pxor (stg m o sq b0 j).1 (mulP (chP m (o + j)).1 (chP m (o + j)).2 (stg m o sq b0 j).2.1
      (stg m o sq b0 j).2.2), sqn sq (stg m o sq b0 j).2)

/-- `Psi(value)`. -/
def mid (m : MachineData) : P := (stg m 8 1 (vP m) 8).1
/-- `Phi(Psi(value))`: the result. -/
def res (m : MachineData) : P := (stg m 0 8 (mid m) 8).1

omit [XHostV] [AllocModel] in
theorem accS (m : MachineData) (o sq : Nat) (b0 : P) (j : Nat) {a0 a1 c0 c1 : BitVec 64} (e0 e1 : BitVec 64)
    (hacc : (a0, a1) = (stg m o sq b0 j).1) (hbase : (e0, e1) = (stg m o sq b0 j).2)
    (hprod : (c0, c1) = mulP (chP m (o + j)).1 (chP m (o + j)).2 e0 e1) :
    (a0 ^^^ c0, a1 ^^^ c1) = (stg m o sq b0 (j + 1)).1 := by
  show _ = pxor (stg m o sq b0 j).1 (mulP (chP m (o + j)).1 (chP m (o + j)).2 (stg m o sq b0 j).2.1
    (stg m o sq b0 j).2.2)
  have hb1 : (stg m o sq b0 j).2.1 = e0 := (congrArg Prod.fst hbase).symm
  have hb2 : (stg m o sq b0 j).2.2 = e1 := (congrArg Prod.snd hbase).symm
  rw [hb1, hb2, ← hprod, ← hacc]
  rfl

omit [XHostV] [AllocModel] in
theorem baseS (m : MachineData) (o sq : Nat) (b0 : P) (j : Nat) {e0 e1 : BitVec 64}
    (hbase : (e0, e1) = (stg m o sq b0 j).2) : (stg m o sq b0 (j + 1)).2 = sqn sq (e0, e1) := by
  show sqn sq (stg m o sq b0 j).2 = _
  rw [hbase]

structure PreV (m : MachineData) : Prop where
  sep : Sep m.dmem (ownC m) (roC m)
  sp : 280 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  nz : (chA m).toNat ≠ 0
  tC : Apart (chA m) 256 T 16
  tV : word128 m.dmem T = EqTableSerial.gSpill
  tAl : T.toNat % 2 ^ 4 = 0

def PostV (m m' : MachineData) : Prop :=
  PostN m m' [(W m, 280)] ∧ reg m' .rax = (res m).1 ∧ reg m' .rdx = (res m).2

end

end

end X86.Auto.ApM
