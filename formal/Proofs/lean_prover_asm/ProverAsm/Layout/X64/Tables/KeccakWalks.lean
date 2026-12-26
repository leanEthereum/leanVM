module

public import ProverAsm.Layout.X64.Tables.CallocPad
public meta import ProverAsm.Layout.X64.Tables.CallocPad
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding

/-!
# `KeccakTable::padding`'s walks
-/

namespace ProverAsm.Layout.X64.Tables.Keccak

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Statement.Build.X64 ProverAsm.Layout.X64.Tables
open ProverX64V3Clmul.Witness.TablePadding (code)

@[expose] public section

/-- The tables the loop reads: the zero state's permutation's lanes and `OUTPUT_WINDOWS`. -/
def padTabs : List (Label × List UInt8) := keccakPaddingTables ++ keccakWindowsTables.take 1

/-- The little-endian number of the bytes `bs`. -/
def leNat (bs : List UInt8) : Nat := ((List.range bs.length).map fun i ↦ (bs.getD i 0).toNat * 256 ^ i).sum

/-- A table's bytes as known 8-byte words of region `r`. -/
def knownWords (r : Nat) (bs : List UInt8) : List Write :=
  (List.range (bs.length / 8)).map fun j ↦ ⟨r, 8 * j, 8, .lit (leNat ((bs.drop (8 * j)).take 8))⟩

/-- At entry: region 0 the 512 bytes below RSP and the return address, region 1 `out` (RDI), region 2 `calloc`'s
GOT slot. -/
def entryK : SState := gotEntry 512

/-- At `calloc`'s return: RSP 8 bytes into the frame. -/
def backK : SState := init [520] [(.rsp, .ptr 0 8)]

/-- The loop's state: the frame, the buffer (RAX, 1096 bytes), the tables read-only at their labels, known. -/
def loopK : SState :=
  { initRo ((List.range padTabs.length).map (· + 2)) ([520, 1096] ++ padTabs.map (·.2.length))
      [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)] (padTabs.zipIdx.map fun (t, i) ↦ (t.1, i + 2))
      ((List.range keccakPaddingTables.length).map fun i ↦ alignFact (i + 2) 32) with
    known := padTabs.zipIdx.flatMap fun (t, i) ↦ knownWords (i + 2) t.2 }

/-- Before `out`'s stores: the frame, `out` (R14). -/
def outK : SState := init [520, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

end

set_option Elab.async false

sym_walk wA := run code (jumpTable code) [] 0 entryK
sym_walk wB := run code (jumpTable code) [10] 8 backK
sym_walk wC := run code (jumpTable code) [85] 10 loopK
sym_walk wD := run code (jumpTable code) [] 85 outK

@[expose] public section

/-- A byte a write list gives a region's byte `i` at: a literal write's byte, or `0` (the buffer's initial byte) where
none covers it; none for a write of another value. -/
def litByte? : Option (Sym × Nat) → Option UInt8
  | some (.lit w, t) => some (byteOf (BitVec.ofNat 64 w) t)
  | some _ => none
  | none => some 0

/-- `KECCAK`'s padding row's bytes. -/
def padBytes : List UInt8 :=
  ProverAsm.Model.Witness.Tables.TableKind.keccak.padding.toList.flatMap LeanVM.Parameters.K.toBytes

end


public section

theorem wA_ok : wA.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 496, 8, .reg .rbx⟩, ⟨0, 504, 8, .reg .r14⟩] ∧
    wA.S0.reg .rsp = some (.ptr 0 0) ∧ wA.S0.reg .rdi = some (.lit 1096) ∧ wA.S0.reg .rsi = some (.lit 1) ∧
    wA.S0.reg .r14 = some (.ptr 1 0) ∧ ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], wA.S0.reg q = some (.reg q) := by
  decide +kernel

theorem wB_ok : wB.S1.mem = [] ∧ wB.S1.reg .rsp = some (.ptr 0 8) ∧
    ∀ q ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], wB.S1.reg q = some (.reg q) := by
  decide +kernel

theorem wC_ok : wC.S0.reg .rsp = some (.ptr 0 8) ∧ wC.S0.reg .rbx = some (.ptr 1 0) ∧
    (∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], wC.S0.reg q = some (.reg q)) ∧
    ∀ w ∈ wC.S0.mem, (w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 496) ∨ (w.r = 1 ∧ w.off + w.n ≤ 1096) := by
  decide +kernel

/-! The padding row's bytes, in four parts of 274: a kernel check for each bounds its memory. -/

theorem wC_row0 : ∀ i < 274, litByte? (findWrite 1 i wC.S0.mem) = some (padBytes.getD i 0) := by
  decide +kernel
theorem wC_row1 : ∀ i < 274, litByte? (findWrite 1 (274 + i) wC.S0.mem) = some (padBytes.getD (274 + i) 0) := by
  decide +kernel
theorem wC_row2 : ∀ i < 274, litByte? (findWrite 1 (548 + i) wC.S0.mem) = some (padBytes.getD (548 + i) 0) := by
  decide +kernel
theorem wC_row3 : ∀ i < 274, litByte? (findWrite 1 (822 + i) wC.S0.mem) = some (padBytes.getD (822 + i) 0) := by
  decide +kernel

/-- **The loop writes the padding row**: each byte of the buffer the walk leaves is the row's. -/
theorem wC_row (i : Nat) (hi : i < 1096) : litByte? (findWrite 1 i wC.S0.mem) = some (padBytes.getD i 0) := by
  rcases Nat.lt_or_ge i 274 with h0 | h0
  · exact wC_row0 i h0
  rcases Nat.lt_or_ge i 548 with h1 | h1
  · have h := wC_row1 (i - 274) (by omega)
    rwa [show 274 + (i - 274) = i by omega] at h
  rcases Nat.lt_or_ge i 822 with h2 | h2
  · have h := wC_row2 (i - 548) (by omega)
    rwa [show 548 + (i - 548) = i by omega] at h
  · have h := wC_row3 (i - 822) (by omega)
    rwa [show 822 + (i - 822) = i by omega] at h

theorem wD_ok : wD.S0.mem = [⟨1, 16, 8, .lit 137⟩, ⟨1, 8, 8, .reg .rbx⟩, ⟨1, 0, 8, .lit 137⟩] ∧
    wD.S0.reg .rsp = some (.ptr 0 520) ∧ wD.S0.reg .rax = some (.ptr 1 0) ∧
    wD.S0.reg .rbx = some (.load 0 496 8) ∧ wD.S0.reg .r14 = some (.load 0 504 8) ∧
    ∀ q ∈ [Reg64.rbp, .r12, .r13, .r15], wD.S0.reg q = some (.reg q) := by
  decide +kernel

end

end ProverAsm.Layout.X64.Tables.Keccak
