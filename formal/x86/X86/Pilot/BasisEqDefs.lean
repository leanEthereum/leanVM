module

public import X86.Pilot.BasisEqKit
public import X86.Pilot.FieldMul
public import X86.Pilot.MallocKit
public import X86.Cfg.Tac2
public import X86.Cfg.Tac2Kit

/-!
# `stack_open::basis::eq_part`: the contract

`eq_part(point, offset, bits)` (`crates/stable_prover/pcs/src/stack_open/basis.rs`): `mid = point.len().clamp(start,
end)`, `eq = eq_table_serial(point.get(start..mid).unwrap_or_default())`, `out = vec![0; 1 << (end - start)]`,
`out[at << (mid - start)..][..eq.len()] = eq` with `at = (offset >> mid) & ((1 << (end - mid)) - 1)`, `eq` freed.
LTO passes the output in RDI, `point` in RSI:RDX, `offset` in RCX, `bits` in R8:R9. The model: entry `j` of the
result is `resT m j`, the table `eqT (ptV m) (kOf m)` (`kOf m = mid - start` coordinates from `start`) at `posOf m`,
zero elsewhere. The frame `R 112 m`: the callees' return slot, `eq`'s `Vec` at 16, `out`'s at 40, the pushes from 64,
the return address at 112; the window `W 408 m` below it holds every callee's stack (`from_elem` uses `stack + 296`
bytes below its return address).
-/

namespace X86.Pilot.BasisEq

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El eqT TblAt)

@[expose] public section

/-- The output, `point`, `offset`, `bits`. -/
def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def pP (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
def offOf (m : MachineData) : Nat := (reg m .rcx).toNat
def sOf (m : MachineData) : Nat := (reg m .r8).toNat
def eOf (m : MachineData) : Nat := (reg m .r9).toNat
/-- `mid`, the table's coordinates `mid - start`, its place, the result's length `2^(end - start)`. -/
def midOf (m : MachineData) : Nat := midN (nOf m) (sOf m) (eOf m)
def kOf (m : MachineData) : Nat := midOf m - sOf m
def posOf (m : MachineData) : Nat := posN (offOf m) (sOf m) (midOf m) (eOf m)
def lenR (m : MachineData) : Nat := 2 ^ (eOf m - sOf m)
/-- The table's slice: `point + 16 start`; coordinate `k`'s words. -/
def rS (m : MachineData) : BitVec 64 := pP m + BitVec.ofNat 64 (16 * sOf m)
def ptV (m : MachineData) (k : Nat) : El :=
  (word m.dmem (rS m + BitVec.ofNat 64 (16 * k)), word m.dmem (rS m + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8))
/-- The result's entry `j`. -/
def resT (m : MachineData) (j : Nat) : El :=
  if posOf m ≤ j ∧ j < posOf m + 2 ^ kOf m then eqT (ptV m) (kOf m) (j - posOf m) else (0, 0)

/-- The caller's words in the frame: the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(64, reg m .rbx), (72, reg m .r12), (80, reg m .r13), (88, reg m .r14), (96, reg m .r15), (104, reg m .rbp),
    (112, word m.dmem (rspOf m))]

section
variable [XHostV] [AllocModel]

/-- The precondition: the stack below the return address for every callee (`Stk 408`), aligned as at a call;
`start ≤ end < 64`, `end - start ≤ 58`; the table's slice (for `start ≤ len`), the output's 24 bytes and
`lanes::x86::mul`'s table (`eq_table_serial` reads it) data memory, not wrapping, apart from the stack and the
registry; for `len < start`, the empty slice at 8 apart from the registry. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 408 m
  al : (rspOf m).toNat % 16 = 8
  se : sOf m ≤ eOf m
  e63 : eOf m < 64
  e58 : eOf m - sOf m ≤ 58
  rMap : sOf m ≤ nOf m → Mapped m.dmem (rS m) (16 * kOf m)
  rNw : sOf m ≤ nOf m → NoWrap (rS m) (16 * kOf m)
  rW : sOf m ≤ nOf m → Apart (rS m) (16 * kOf m) (W 408 m) (stack + 416)
  rG : sOf m ≤ nOf m → Apart (rS m) (16 * kOf m) base size
  e8 : nOf m < sOf m → Apart 8#64 0 base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 408 m) (stack + 416)
  oG : Apart (outOf m) 24 base size
  tMap : Mapped m.dmem FieldMul.tableAddr 16
  tNw : NoWrap FieldMul.tableAddr 16
  tAl : FieldMul.tableAddr.toNat % 16 = 0
  t0 : word m.dmem FieldMul.tableAddr = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  t1 : word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  tW : Apart FieldMul.tableAddr 16 (W 408 m) (stack + 416)
  tG : Apart FieldMul.tableAddr 16 base size

/-- The result's capacity and pointer. -/
def capO (m m' : MachineData) : Nat := (word m'.dmem (outOf m)).toNat
def ptrO (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The postcondition: the output a vector of length `2^(end - start)`, capacity at least that, its buffer fresh and
live, its entries `resT m`; the registry kept at data memory but at the buffer; every data byte outside the output, the
registry and the stack below the return address as it was; the callee-saved registers and data memory kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenR m) ∧ lenR m ≤ capO m m' ∧
    capO m m' * 16 < 2 ^ 63 ∧ ptrO m m' ≠ 0 ∧ Fresh m.dmem m'.dmem (ptrO m m') (capO m m' * 16) ∧
    live m'.dmem (ptrO m m') = some (capO m m' * 16) ∧
    TblAt m'.dmem (ptrO m m') (resT m) (lenR m) ∧
    (∀ q, q ≠ ptrO m m' → (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange base size q ∨
      InRange (W 408 m) (stack + 408) q ∨ m.dmem.get? q = none) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## Places as numbers -/

theorem geo {m : MachineData} (hpre : Pre m) :
    stack + 408 ≤ (rspOf m).toNat ∧ (W 408 m).toNat = (rspOf m).toNat - (stack + 408) ∧
      (R 112 m).toNat = (rspOf m).toNat - 112 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have hs := hpre.stk
  have hs0 := hs.sp
  have hw := hs.wNw
  unfold NoWrap at hw
  have e1 : (W 408 m).toNat = (rspOf m).toNat - (stack + 408) := toNat_below hs0
  exact ⟨hs0, e1, toNat_below (by omega), by omega⟩

/-- A part of the window, the frame and the return address. -/
theorem win_part {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 408) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped d b n ∧ NoWrap b n := by
  obtain ⟨g0, g1, -, -⟩ := geo hpre
  exact part_ok hpre.stk.wMap hpre.stk.wNw hk (by omega) (by omega)

/-- The frame: mapped, not wrapping. -/
theorem frame_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (R 112 m) 120 ∧ NoWrap (R 112 m) 120 := by
  obtain ⟨g0, -, g2, -⟩ := geo hpre
  exact win_part hpre hk (by omega) (by omega)

/-- The frame apart from the registry. -/
theorem apartRG {m : MachineData} (hpre : Pre m) : Apart (R 112 m) 120 base size := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have wG := hpre.stk.wG
  unfold Apart at wG ⊢
  rw [g2]
  rw [g1] at wG
  omega

/-- A range apart from the window is apart from the frame and the return address. -/
theorem apartR {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat}
    (ha : Apart a n (W 408 m) (stack + 416)) : Apart a n (R 112 m) 120 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  unfold Apart at ha ⊢
  omega

/-- A byte of a range inside the window's first `L` bytes is a byte of them. -/
theorem inW_sub {m : MachineData} (hpre : Pre m) {L : Nat} (hL : L ≤ stack + 416) {b a : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 408) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat - (stack + 408) + L)
    (h : InRange b n a) : InRange (W 408 m) L a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by omega), g1]
  omega

/-- The registry kept by a change in the frame. -/
theorem live_frame {m : MachineData} (hpre : Pre m) {d d' : DataMem} {L : Nat} (hL : L ≤ 120)
    (hf : SameOutside d d' (InRange (R 112 m) L)) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun _ hi h =>
    not_inRange_of_apart ((apartRG hpre).symm.mono (Nat.le_refl _) hL) base_nw
      ((frame_ok hpre fun _ h => h).2.mono hL) hi h

end

end

end X86.Pilot.BasisEq
