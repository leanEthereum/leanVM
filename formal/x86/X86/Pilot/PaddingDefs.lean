module

public import X86.Pilot.PaddingWalks
public import X86.Pilot.Permute
public import X86.Pilot.Memcpy
public import X86.Pilot.FromElemF64
public import X86.Cfg.Tac2Kit

/-!
# `tables::Table::padding`: the contract

`padding(self) -> Vec<F64>` (`crates/stable_prover/lean_vm_core/src/tables.rs`), the table in SIL, the result
through RDI: for a table but `KECCAK` (5) a tail jump to `vec![F64::ZERO; TABLE_WIDTHS[t]]`, the widths read from
`.Lanon.3825c34f5a8ce124acc549245dc313b3.9`; for `KECCAK` `keccak_padding()`: Keccak-f[1600] of the zero state
(`keccak_f`), `vec![F64::ZERO; 92]`, the state copied (`memcpy`), its 25 lanes into the row from column 40.
-/

namespace X86.Pilot.Padding

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Pilot.ExtKit
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)

@[expose] public section

def keccakL : Label := "_RNvCs2PBT4gprX9H_9keccak2568keccak_f"
def feL : Label := "_RINvXNtNtCsaWpKMZoDXGk_5alloc3vec14spec_from_elemNtNtNtCskB3gjX9qNab_17stable_primitives5field6\
  gf2_643F64NtB3_12SpecFromElem9from_elemNtNtB7_5alloc6GlobalECs0YqWd25m9hN_10stable_pcs"
/-- `TABLE_WIDTHS`. -/
def nL : Label := ".Lanon.3825c34f5a8ce124acc549245dc313b3.9"
def widths : List Nat := [13, 13, 7, 14, 14, 92]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- The table, a byte. -/
def tOf (m : MachineData) : Nat := (reg m .rsi).toNat % 256
def nOf (m : MachineData) : Nat := widths.getD (tOf m) 0

/-- The zero state. -/
def zs : KeccakState := Vector.ofFn fun _ => UInt64.ofBitVec 0

/-- The row's word `i`: Keccak-f[1600] of the zero state's lanes from column 40 for `KECCAK`, else zero. -/
def rowV (m : MachineData) (i : Nat) : BitVec 64 :=
  if tOf m = 5 ∧ 40 ≤ i ∧ i < 65 then (lane (keccakF1600 zs) (i - 40)).toBitVec else 0

/-- The frame: 512 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := MallocKit.R 512 m
/-- The pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(472, reg m .rbx), (480, reg m .r12), (488, reg m .r13), (496, reg m .r14), (504, reg m .r15),
    (512, word m.dmem (rspOf m))]

def capO (m m' : MachineData) : Nat := capW m'.dmem (outOf m)
def ptrO (m m' : MachineData) : BitVec 64 := ptrW m'.dmem (outOf m)

section
variable [AllocModel] [XHost]

/-- The stack: `stack + 1192` bytes below the return address (the callees' windows below the frame). -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 1192)

/-- The precondition: a table (`t < 6`); the stack data memory, not wrapping, apart from the registry, aligned as at
a call; `out`'s 24 bytes data memory, not wrapping, apart from the stack and the registry; DF clear; the widths and
Keccak's round constants, apart from the stack. -/
structure Pre (m : MachineData) : Prop where
  t6 : tOf m < 6
  sp : stack + 1192 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) (stack + 1200)
  wNw : NoWrap (W m) (stack + 1200)
  wG : Apart (W m) (stack + 1200) base size
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W m) (stack + 1200)
  oG : Apart (outOf m) 24 base size
  nMap : Mapped m.dmem (tbl nL) 48
  nNw : NoWrap (tbl nL) 48
  nW : Apart (tbl nL) 48 (W m) (stack + 1200)
  nAt : ∀ t < 6, word m.dmem (tbl nL + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 (widths.getD t 0)
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcW : Apart (tbl rcL) 192 (W m) (stack + 1200)

/-- The postcondition: `out` is a vector of length `nOf` and capacity at least that, its buffer fresh and live, its
first `nOf` words `rowV`; the registry kept but at the buffer and at the dangling 8; every data byte outside `out`,
the registry and the stack as it was; the callee-saved registers and the data memory kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nOf m) ∧ nOf m ≤ capO m m' ∧
    capO m m' * 8 < 2 ^ 63 ∧
    (capO m m' ≠ 0 → ptrO m m' ≠ 0 ∧ Fresh m.dmem m'.dmem (ptrO m m') (capO m m' * 8) ∧
      live m'.dmem (ptrO m m') = some (capO m m' * 8)) ∧
    (∀ i < nOf m, word m'.dmem (ptrO m m' + BitVec.ofNat 64 (8 * i)) = rowV m i) ∧
    (∀ q, q ≠ ptrO m m' → q ≠ 8#64 → (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange base size q ∨
      InRange (W m) (stack + 1192) q ∨ m.dmem.get? q = none) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The stack as numbers. -/
theorem geo {m : MachineData} (hpre : Pre m) :
    (W m).toNat = (rspOf m).toNat - (stack + 1192) ∧ (F m).toNat = (rspOf m).toNat - 512 ∧
      stack + 1192 ≤ (rspOf m).toNat ∧ (W m).toNat + (stack + 1200) ≤ 2 ^ 64 := by
  have h := hpre.sp
  have w := hpre.wNw
  unfold NoWrap at w
  exact ⟨toNat_below h, (toNat_below (x := rspOf m) (c := 512) (by omega_only [h]) : (MallocKit.R 512 m).toNat = _),
    h, by omega_only [w]⟩

omit [AllocModel] [XHost] in
theorem f512 (m : MachineData) : F m + BitVec.ofNat 64 512 = rspOf m := below_add _ _

end

end

end X86.Pilot.Padding
