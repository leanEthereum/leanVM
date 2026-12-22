module

public import NativeRustcVmX64.Ring.Target.Model
public import NativeRustcVmX64.Sumcheck.Common
public import Bridge.NativeRustcVmX64.Code.Vm.RingTarget
public import Bridge.NativeRustcVmX64.Code.Vm.RingPsi.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWSqIter.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PolyEval.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.RingTarget
public meta import Elf.X64.Sym.Tactic
public meta import NativeRustcVmX64.Transcript.Glue
public meta import NativeRustcVmX64.Ring.Target.Model
import Mathlib.Tactic.FinCases
public meta import NativeRustcVmX64.Sumcheck.Common

/-! Symbolic certificates for the exact x86-64 target: the image loop and the unrolled turns. -/
namespace NativeRustcVmX64.Ring.Target

open NativeRustcVmX64.Sumcheck (WordW)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.RingTarget

@[expose] public section

abbrev slots : Slots := [(1704, .rbp), (1696, .r15), (1688, .r14), (1680, .r13), (1672, .r12), (1664, .rbx)]
abbrev entryS : SState := init [1720] [(.rsp, .ptr 0 1712)]
abbrev cursor : Sym := .bin .add .W64 (.reg .r15) (.reg .r14)

def imgReadS : SState := init [1720, 24] [(.rsp, .ptr 0 8), (.r13, .ptr 0 8), (.r12, .ptr 0 88)] [] []
  [(cursor, 1, 0), (.bin .add .W64 cursor (.lit 8), 1, 8), (.bin .add .W64 cursor (.lit 16), 1, 16)]

def imgStoreS (i : Nat) : SState :=
  init [1720] [(.rsp, .ptr 0 8), (.r14, .lit (24 * i))]

abbrev imgBranch (i : Nat) : SBool := .lit (i + 1 != 64)

/-- The non-machine atoms denote the two external pointers and the results of earlier calls. -/
def stableExpr : Sym → Bool
  | .lit _ | .var _ | .ptr 0 _ => true
  | .bin _ _ a b => stableExpr a && stableExpr b
  | _ => false

def value (j k : Nat) : Sym := .var (2 + 3 * j + k)
def words (o j : Nat) : List Write :=
  [⟨0, o, 8, value j 0⟩, ⟨0, o + 8, 8, value j 1⟩, ⟨0, o + 16, 8, value j 2⟩]

def outputOffset (j : Nat) : Nat := match op j with
  | .rotate | .evaluate => 8
  | .power => 88
  | .multiply => 56

def secondOutput (j : Nat) : Option Nat := match op j with
  | .rotate => some 32
  | .power => some 8
  | _ => none

def outputs (j : Nat) : List Write := words (outputOffset j) j ++ ((secondOutput j).toList.flatMap (fun o ↦ words o j))

def prior (j : Nat) (w : Write) : Bool :=
  decide (8 ≤ w.off) && (outputs j).all (fun u ↦ decide (w.off + w.n ≤ u.off ∨ u.off + u.n ≤ w.off))

def keptReg (A : SState) (r : Reg64) : Sym :=
  if calleeSaved r then (A.reg r).filter stableExpr |>.getD (.reg r) else .reg r

def nextTemplate (j : Nat) (A : SState) : SState :=
  { init [1720] ((.rsp, .ptr 0 8) :: allRegs.map fun r ↦ (r, keptReg A r)) with
    mem := outputs j ++ A.mem.filter (prior j) }

def turnStart : SState := { init [1720] [(.rsp, .ptr 0 8), (.rbp, .var 0)] with mem := [⟨0, 120, 8, .var 1⟩] }

def callBlocks : Array (Nat × List Directive) := #[
  (b3Offset, b3), (b4Offset, b4), (b5Offset, b5), (b6Offset, b6),
  (b7Offset, b7), (b8Offset, b8), (b9Offset, b9), (b10Offset, b10),
  (b11Offset, b11), (b12Offset, b12), (b13Offset, b13), (b14Offset, b14),
  (b15Offset, b15), (b16Offset, b16), (b17Offset, b17), (b18Offset, b18),
  (b19Offset, b19), (b20Offset, b20), (b21Offset, b21), (b22Offset, b22),
  (b23Offset, b23), (b24Offset, b24), (b25Offset, b25), (b26Offset, b26),
  (b27Offset, b27), (b28Offset, b28), (b29Offset, b29), (b30Offset, b30),
  (b31Offset, b31), (b32Offset, b32), (b33Offset, b33), (b34Offset, b34)
]

abbrev callB (j : Fin 32) := (callBlocks[j.val]).2
abbrev callO (j : Fin 32) := (callBlocks[j.val]).1
abbrev endO (j : Fin 32) := if h : j.val + 1 < 32 then callO ⟨j.val + 1, h⟩ else b35Offset

def callLabel (j : Nat) : Label := match op j with
  | .rotate | .power => NativeRustcVmX64.Vm.EWSqIter.entryLabel
  | .evaluate => NativeRustcVmX64.Vm.PolyEval.entryLabel
  | .multiply => NativeRustcVmX64.Vm.EWMul.entryLabel

def input (j : Nat) : SState := match j with
  | 0 => turnStart
  | j + 1 => if h : j < 32 then nextTemplate j (after (callB ⟨j, h⟩) (input j)) else input j

abbrev argI (j : Nat) : Sym := match op j with
  | .rotate => .lit 8
  | .evaluate => .ptr 0 128
  | .power => .lit (8 * p j)
  | .multiply => if p j = 0 then .var 0 else .bin .add .W64 (.var 0) (.lit (24 * p j))

abbrev argII (j : Nat) : Sym := match op j with
  | .rotate => .ptr 0 32
  | .evaluate => .lit 64
  | .power => .ptr 0 8
  | .multiply => .ptr 0 88

abbrev inputEW (j : Nat) : Nat := match op j with
  | .rotate | .evaluate => 32
  | .power => 8
  | .multiply => 88

abbrev limb (j k : Nat) : Sym :=
  if j = 0 then .lit (if k = 0 then 2 else 0)
  else value (if op j = .rotate then j - 4 else j - 1) k

def accSym (k : Nat) : Nat → Sym
  | 0 => value 3 k
  | j + 1 => .bin .xor .W64 (accSym k j) (value (mulIndex (j + 1)) k)

def retS : SState := { input 32 with regions := [1720, 24], aliases := [(.var 1, 1, 0)] }

def Mn (j : Fin 32) (A : SState) : Prop :=
  MidOk 1712 0 slots A = true ∧
  (∀ w ∈ A.mem, w.r = 0 ∧ w.off + w.n ≤ 128 ∧ (8 ≤ w.off → stableExpr w.v = true)) ∧
  (∀ w ∈ A.mem, w.n = 8 ∧ w.off % 8 = 0) ∧
  A.reg .rdi = some (.ptr 0 (outputOffset j)) ∧
  A.reg .rsi = some (argI j) ∧ A.reg .rdx = some (argII j) ∧
  (op j = .evaluate → A.reg .rcx = some (.ptr 0 32)) ∧
  WordW 0 (inputEW j) (limb j 0) A ∧ WordW 0 (inputEW j + 8) (limb j 1) A ∧
  WordW 0 (inputEW j + 16) (limb j 2) A

instance (j : Fin 32) (A : SState) : Decidable (Mn j A) := by unfold Mn; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 imgReadS
sym_block run_b35 := exec b35 retS

sym_block turn0 := exec (callB 0) (input 0)
sym_block turn1 := exec (callB 1) (input 1)
sym_block turn2 := exec (callB 2) (input 2)
sym_block turn3 := exec (callB 3) (input 3)
sym_block turn4 := exec (callB 4) (input 4)
sym_block turn5 := exec (callB 5) (input 5)
sym_block turn6 := exec (callB 6) (input 6)
sym_block turn7 := exec (callB 7) (input 7)
sym_block turn8 := exec (callB 8) (input 8)
sym_block turn9 := exec (callB 9) (input 9)
sym_block turn10 := exec (callB 10) (input 10)
sym_block turn11 := exec (callB 11) (input 11)
sym_block turn12 := exec (callB 12) (input 12)
sym_block turn13 := exec (callB 13) (input 13)
sym_block turn14 := exec (callB 14) (input 14)
sym_block turn15 := exec (callB 15) (input 15)
sym_block turn16 := exec (callB 16) (input 16)
sym_block turn17 := exec (callB 17) (input 17)
sym_block turn18 := exec (callB 18) (input 18)
sym_block turn19 := exec (callB 19) (input 19)
sym_block turn20 := exec (callB 20) (input 20)
sym_block turn21 := exec (callB 21) (input 21)
sym_block turn22 := exec (callB 22) (input 22)
sym_block turn23 := exec (callB 23) (input 23)
sym_block turn24 := exec (callB 24) (input 24)
sym_block turn25 := exec (callB 25) (input 25)
sym_block turn26 := exec (callB 26) (input 26)
sym_block turn27 := exec (callB 27) (input 27)
sym_block turn28 := exec (callB 28) (input 28)
sym_block turn29 := exec (callB 29) (input 29)
sym_block turn30 := exec (callB 30) (input 30)
sym_block turn31 := exec (callB 31) (input 31)

public section

theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .fall) := run_b0.trans (by rw [after_eq run_b0])

theorem ok_b0 : let A := after b0 entryS
    ProOk 1712 8 slots A = true ∧ (∀ w ∈ A.mem, w.r = 0) ∧
    WordW 0 120 (.reg .rdi) A ∧ A.reg .rbp = some (.reg .rdx) ∧ A.reg .rbx = some (.reg .rcx) ∧
    A.reg .r15 = some (.reg .rsi) ∧ A.reg .r14 = some (.lit 0) ∧ A.reg .r12 = some (.ptr 0 88) ∧
    A.reg .r13 = some (.ptr 0 8) := by
  dsimp only; rw [after_eq run_b0]; native_decide

theorem exit_b1 : exec b1 imgReadS = some (after b1 imgReadS, .call NativeRustcVmX64.Vm.RingPsi.entryLabel) :=
  run_b1.trans (by rw [after_eq run_b1])

theorem ok_b1 : let A := after b1 imgReadS
    MidOk 1712 0 slots A = true ∧ (∀ w ∈ A.mem, w.r = 0 ∧ w.off + w.n ≤ 32) ∧
    WordW 0 8 (.load 1 0 8) A ∧ WordW 0 16 (.load 1 8 8) A ∧ WordW 0 24 (.load 1 16 8) A ∧
    A.reg .rdi = some (.ptr 0 88) ∧ A.reg .rsi = some (.ptr 0 8) ∧ A.reg .rdx = some (.reg .rbx) ∧
    A.reg .r12 = some (.ptr 0 88) ∧ A.reg .r13 = some (.ptr 0 8) ∧
    A.reg .r14 = some (.reg .r14) ∧ A.reg .r15 = some (.reg .r15) ∧
    A.reg .rbp = some (.reg .rbp) ∧ A.reg .rbx = some (.reg .rbx) := by
  dsimp only; rw [after_eq run_b1]; native_decide

/-- The stores copy a full 24-byte image and advance the byte cursor. -/
theorem imgStoreCert (i : Fin 64) : let S := imgStoreS i; let A := after b2 S
    exec b2 S = some (A, .cond (imgBranch i) label_1) ∧ MidOk 1712 8 slots A = true ∧
    (∀ w ∈ A.mem, w.r = 0 ∧ 128 + 24 * i.val ≤ w.off ∧ w.off + w.n ≤ 128 + 24 * (i.val + 1)) ∧
    WordW 0 (128 + 24 * i.val) (.load 0 88 8) A ∧
    WordW 0 (128 + 24 * i.val + 8) (.load 0 96 8) A ∧
    WordW 0 (128 + 24 * i.val + 16) (.load 0 104 8) A ∧
    A.reg .r14 = some (.lit (24 * (i.val + 1))) ∧
    A.reg .r12 = some (.reg .r12) ∧ A.reg .r13 = some (.reg .r13) ∧
    A.reg .r15 = some (.reg .r15) ∧ A.reg .rbp = some (.reg .rbp) ∧ A.reg .rbx = some (.reg .rbx) := by
  revert i
  native_decide

theorem call_run (j : Fin 32) : exec (callB j) (input j) = some (after (callB j) (input j), .call (callLabel j)) := by
  fin_cases j
  · change exec (callB 0) (input 0) = some (after (callB 0) (input 0), .call (callLabel 0))
    exact turn0.trans (by rw [after_eq turn0]; rfl)
  · change exec (callB 1) (input 1) = some (after (callB 1) (input 1), .call (callLabel 1))
    exact turn1.trans (by rw [after_eq turn1]; rfl)
  · change exec (callB 2) (input 2) = some (after (callB 2) (input 2), .call (callLabel 2))
    exact turn2.trans (by rw [after_eq turn2]; rfl)
  · change exec (callB 3) (input 3) = some (after (callB 3) (input 3), .call (callLabel 3))
    exact turn3.trans (by rw [after_eq turn3]; rfl)
  · change exec (callB 4) (input 4) = some (after (callB 4) (input 4), .call (callLabel 4))
    exact turn4.trans (by rw [after_eq turn4]; rfl)
  · change exec (callB 5) (input 5) = some (after (callB 5) (input 5), .call (callLabel 5))
    exact turn5.trans (by rw [after_eq turn5]; rfl)
  · change exec (callB 6) (input 6) = some (after (callB 6) (input 6), .call (callLabel 6))
    exact turn6.trans (by rw [after_eq turn6]; rfl)
  · change exec (callB 7) (input 7) = some (after (callB 7) (input 7), .call (callLabel 7))
    exact turn7.trans (by rw [after_eq turn7]; rfl)
  · change exec (callB 8) (input 8) = some (after (callB 8) (input 8), .call (callLabel 8))
    exact turn8.trans (by rw [after_eq turn8]; rfl)
  · change exec (callB 9) (input 9) = some (after (callB 9) (input 9), .call (callLabel 9))
    exact turn9.trans (by rw [after_eq turn9]; rfl)
  · change exec (callB 10) (input 10) = some (after (callB 10) (input 10), .call (callLabel 10))
    exact turn10.trans (by rw [after_eq turn10]; rfl)
  · change exec (callB 11) (input 11) = some (after (callB 11) (input 11), .call (callLabel 11))
    exact turn11.trans (by rw [after_eq turn11]; rfl)
  · change exec (callB 12) (input 12) = some (after (callB 12) (input 12), .call (callLabel 12))
    exact turn12.trans (by rw [after_eq turn12]; rfl)
  · change exec (callB 13) (input 13) = some (after (callB 13) (input 13), .call (callLabel 13))
    exact turn13.trans (by rw [after_eq turn13]; rfl)
  · change exec (callB 14) (input 14) = some (after (callB 14) (input 14), .call (callLabel 14))
    exact turn14.trans (by rw [after_eq turn14]; rfl)
  · change exec (callB 15) (input 15) = some (after (callB 15) (input 15), .call (callLabel 15))
    exact turn15.trans (by rw [after_eq turn15]; rfl)
  · change exec (callB 16) (input 16) = some (after (callB 16) (input 16), .call (callLabel 16))
    exact turn16.trans (by rw [after_eq turn16]; rfl)
  · change exec (callB 17) (input 17) = some (after (callB 17) (input 17), .call (callLabel 17))
    exact turn17.trans (by rw [after_eq turn17]; rfl)
  · change exec (callB 18) (input 18) = some (after (callB 18) (input 18), .call (callLabel 18))
    exact turn18.trans (by rw [after_eq turn18]; rfl)
  · change exec (callB 19) (input 19) = some (after (callB 19) (input 19), .call (callLabel 19))
    exact turn19.trans (by rw [after_eq turn19]; rfl)
  · change exec (callB 20) (input 20) = some (after (callB 20) (input 20), .call (callLabel 20))
    exact turn20.trans (by rw [after_eq turn20]; rfl)
  · change exec (callB 21) (input 21) = some (after (callB 21) (input 21), .call (callLabel 21))
    exact turn21.trans (by rw [after_eq turn21]; rfl)
  · change exec (callB 22) (input 22) = some (after (callB 22) (input 22), .call (callLabel 22))
    exact turn22.trans (by rw [after_eq turn22]; rfl)
  · change exec (callB 23) (input 23) = some (after (callB 23) (input 23), .call (callLabel 23))
    exact turn23.trans (by rw [after_eq turn23]; rfl)
  · change exec (callB 24) (input 24) = some (after (callB 24) (input 24), .call (callLabel 24))
    exact turn24.trans (by rw [after_eq turn24]; rfl)
  · change exec (callB 25) (input 25) = some (after (callB 25) (input 25), .call (callLabel 25))
    exact turn25.trans (by rw [after_eq turn25]; rfl)
  · change exec (callB 26) (input 26) = some (after (callB 26) (input 26), .call (callLabel 26))
    exact turn26.trans (by rw [after_eq turn26]; rfl)
  · change exec (callB 27) (input 27) = some (after (callB 27) (input 27), .call (callLabel 27))
    exact turn27.trans (by rw [after_eq turn27]; rfl)
  · change exec (callB 28) (input 28) = some (after (callB 28) (input 28), .call (callLabel 28))
    exact turn28.trans (by rw [after_eq turn28]; rfl)
  · change exec (callB 29) (input 29) = some (after (callB 29) (input 29), .call (callLabel 29))
    exact turn29.trans (by rw [after_eq turn29]; rfl)
  · change exec (callB 30) (input 30) = some (after (callB 30) (input 30), .call (callLabel 30))
    exact turn30.trans (by rw [after_eq turn30]; rfl)
  · change exec (callB 31) (input 31) = some (after (callB 31) (input 31), .call (callLabel 31))
    exact turn31.trans (by rw [after_eq turn31]; rfl)

theorem call_ok (j : Fin 32) : Mn j (after (callB j) (input j)) := by
  fin_cases j
  · change Mn 0 (after (callB 0) (input 0))
    rw [after_eq turn0]; native_decide
  · change Mn 1 (after (callB 1) (input 1))
    rw [after_eq turn1]; native_decide
  · change Mn 2 (after (callB 2) (input 2))
    rw [after_eq turn2]; native_decide
  · change Mn 3 (after (callB 3) (input 3))
    rw [after_eq turn3]; native_decide
  · change Mn 4 (after (callB 4) (input 4))
    rw [after_eq turn4]; native_decide
  · change Mn 5 (after (callB 5) (input 5))
    rw [after_eq turn5]; native_decide
  · change Mn 6 (after (callB 6) (input 6))
    rw [after_eq turn6]; native_decide
  · change Mn 7 (after (callB 7) (input 7))
    rw [after_eq turn7]; native_decide
  · change Mn 8 (after (callB 8) (input 8))
    rw [after_eq turn8]; native_decide
  · change Mn 9 (after (callB 9) (input 9))
    rw [after_eq turn9]; native_decide
  · change Mn 10 (after (callB 10) (input 10))
    rw [after_eq turn10]; native_decide
  · change Mn 11 (after (callB 11) (input 11))
    rw [after_eq turn11]; native_decide
  · change Mn 12 (after (callB 12) (input 12))
    rw [after_eq turn12]; native_decide
  · change Mn 13 (after (callB 13) (input 13))
    rw [after_eq turn13]; native_decide
  · change Mn 14 (after (callB 14) (input 14))
    rw [after_eq turn14]; native_decide
  · change Mn 15 (after (callB 15) (input 15))
    rw [after_eq turn15]; native_decide
  · change Mn 16 (after (callB 16) (input 16))
    rw [after_eq turn16]; native_decide
  · change Mn 17 (after (callB 17) (input 17))
    rw [after_eq turn17]; native_decide
  · change Mn 18 (after (callB 18) (input 18))
    rw [after_eq turn18]; native_decide
  · change Mn 19 (after (callB 19) (input 19))
    rw [after_eq turn19]; native_decide
  · change Mn 20 (after (callB 20) (input 20))
    rw [after_eq turn20]; native_decide
  · change Mn 21 (after (callB 21) (input 21))
    rw [after_eq turn21]; native_decide
  · change Mn 22 (after (callB 22) (input 22))
    rw [after_eq turn22]; native_decide
  · change Mn 23 (after (callB 23) (input 23))
    rw [after_eq turn23]; native_decide
  · change Mn 24 (after (callB 24) (input 24))
    rw [after_eq turn24]; native_decide
  · change Mn 25 (after (callB 25) (input 25))
    rw [after_eq turn25]; native_decide
  · change Mn 26 (after (callB 26) (input 26))
    rw [after_eq turn26]; native_decide
  · change Mn 27 (after (callB 27) (input 27))
    rw [after_eq turn27]; native_decide
  · change Mn 28 (after (callB 28) (input 28))
    rw [after_eq turn28]; native_decide
  · change Mn 29 (after (callB 29) (input 29))
    rw [after_eq turn29]; native_decide
  · change Mn 30 (after (callB 30) (input 30))
    rw [after_eq turn30]; native_decide
  · change Mn 31 (after (callB 31) (input 31))
    rw [after_eq turn31]; native_decide

theorem call_place (j : Fin 32) : (callB j).IsInfixAt code (callO j) := by
  fin_cases j
  · exact b3_in_code
  · exact b4_in_code
  · exact b5_in_code
  · exact b6_in_code
  · exact b7_in_code
  · exact b8_in_code
  · exact b9_in_code
  · exact b10_in_code
  · exact b11_in_code
  · exact b12_in_code
  · exact b13_in_code
  · exact b14_in_code
  · exact b15_in_code
  · exact b16_in_code
  · exact b17_in_code
  · exact b18_in_code
  · exact b19_in_code
  · exact b20_in_code
  · exact b21_in_code
  · exact b22_in_code
  · exact b23_in_code
  · exact b24_in_code
  · exact b25_in_code
  · exact b26_in_code
  · exact b27_in_code
  · exact b28_in_code
  · exact b29_in_code
  · exact b30_in_code
  · exact b31_in_code
  · exact b32_in_code
  · exact b33_in_code
  · exact b34_in_code

theorem call_nonempty (j : Fin 32) : callB j ≠ [] := by revert j; native_decide

theorem call_next (j : Fin 32) : callO j + (callB j).length = endO j := by revert j; native_decide

theorem exit_b35 : exec b35 retS = some (after b35 retS, .ret (.load 0 1712 8)) :=
  run_b35.trans (by rw [after_eq run_b35])

theorem ok_b35 : let A := after b35 retS
    EpiOk 1712 slots A = true ∧ (∀ w ∈ A.mem, (w.r = 0 ∧ w.off + w.n ≤ 128) ∨ (w.r = 1 ∧ w.off + w.n ≤ 24)) ∧
    WordW 1 0 (accSym 0 7) A ∧ WordW 1 8 (accSym 1 7) A ∧ WordW 1 16 (accSym 2 7) A := by
  dsimp only; rw [after_eq run_b35]; native_decide

end
end NativeRustcVmX64.Ring.Target
