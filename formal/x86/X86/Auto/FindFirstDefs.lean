module

public import X86.Auto.FirstNonceV
public import X86.Auto.ViewSpec
public import X86.Pilot.FoldReduceDefs

/-!
# `Sequential::find_first` for `grind_from`: the contract as views

`(0..n).find(|&i| batch(w + i).is_some())` (`Find_first_c2cd4347`): RDI `n`, RSI `batch`'s captures (`&base`, `&lane`,
`&from`, `&bits`), RDX `w`; `batch(b)` is `first_nonce(&base, lane, max(64 b, from)..(64 b).saturating_add(64), 2,
(1 << bits) - 1)`, its predicate `FoldReduce.predV`. `PreV`: the frame with `first_nonce`'s stack window and the
captures and the three words they point to owned (apart), the template and the tables read-only (`Tabs`: the tables'
bytes); `lane < 25`, `bits < 64` (`grind_from`'s assert). `PostV`: only the frame below the return slot written, the
result `Enc (firstIn pred 0 n)`.
-/

namespace X86.Auto.FindFirst

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V
open X86.Pilot.FoldReduce (predV firstIn Enc)
open X86.Pilot.KeccakF (rcL tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L)

@[expose] public section

section
variable [XHostV] [AllocModel]

def nOf (m : MachineData) : Nat := (reg m .rdi).toNat
def bc (m : MachineData) : BitVec 64 := reg m .rsi
def wOf (m : MachineData) : BitVec 64 := reg m .rdx
def tplP (m : MachineData) : BitVec 64 := word m.dmem (bc m)
def laneP (m : MachineData) : BitVec 64 := word m.dmem (bc m + BitVec.ofNat 64 8)
def fromP (m : MachineData) : BitVec 64 := word m.dmem (bc m + BitVec.ofNat 64 16)
def bitsP (m : MachineData) : BitVec 64 := word m.dmem (bc m + BitVec.ofNat 64 24)
def lane (m : MachineData) : Nat := (word m.dmem (laneP m)).toNat
def frm (m : MachineData) : BitVec 64 := word m.dmem (fromP m)
def bits (m : MachineData) : Nat := (wordN m.dmem (bitsP m) 1).toNat
/-- The frame: `first_nonce`'s window, the pushes, the locals. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 2928

/-- The owned cells: the frame with the return slot, the captures, `from`, `lane`, `bits`. -/
def own (m : MachineData) : List Rng := [(W m, 2936), (bc m, 32), (fromP m, 8), (laneP m, 8), (bitsP m, 1)]
/-- The read-only cells: the template, the tables. -/
def ro (m : MachineData) : List Rng := [(tplP m, 200), (tbl rcL, 192), (tbl m0L, 32), (tbl m1L, 32)]

/-- `batch(w + i).is_some()`. -/
def pred (m : MachineData) (i : Nat) : Prop :=
  predV (lanesAt m.dmem (tplP m)) (lane m) (wOf m) (frm m) (bits m) i
open Classical in
noncomputable def predB (m : MachineData) (i : Nat) : Bool := decide (pred m i)
/-- **`find_first`**: the first index of `0..n` whose batch finds a nonce. -/
noncomputable def res (m : MachineData) : Option Nat := firstIn (predB m) 0 (nOf m)

/-- **The precondition as views.** -/
structure PreV (m : MachineData) : Prop where
  sep : Sep m.dmem (own m) (ro m)
  tabs : FirstNonce.Tabs m.dmem
  sp : 2928 ≤ (rspOf m).toNat
  df : m.df = false
  lane25 : lane m < 25
  bits64 : bits m < 64

/-- **The postcondition as views.** -/
def PostV (m m' : MachineData) : Prop := PostN m m' [(W m, 2928)] ∧ Enc (res m) (reg m' .rax) (reg m' .rdx)

end

end

end X86.Auto.FindFirst
