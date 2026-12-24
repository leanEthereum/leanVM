module

public import ProverAsm.Keccak.X64.ScalarCut

/-!
# The cuts of the verifier's `keccak_f`

`verifier::hash::keccak_f` (`Bridge.ProverX64V3Clmul.Code.Verifier.HashKeccakF`) runs the 24 rounds of
Keccak-f[1600] on the 200 bytes at RDI, one round a turn of its loop (`.LBB1147_1`, directive 62). It
pushes six registers and takes 304 bytes of locals, and its spills reach 128 bytes below RSP (the red
zone): a stack of 480 bytes (`fsz`). Its prologue copies the round constants to its locals, and the
loop reads round `k`'s from there (`96(%rsp,%rax,8)`, RAX the counter `2 + k`).

Its cuts (`Sym.Cfg`): the entry (`Scalar`'s, with this stack), the prologue after `subq $304, %rsp`
(`pro`, directive 8, where the round constants become region 2, before their copy), and the loop's
head in turn `k` (`head k`). At a head each lane is a ghost (`20 + i` for lane `i`, at `headLoc`) and
each copied round constant one (`50 + i`, at offset `240 + 8 i` of the frame); the counter is a
literal. There are no column parities at a head: the turn computes them.

The model is `Scalar`'s: `afterRounds`, a round `modelRound` from the lanes, here with the round
constant the ghost and the parities the lanes' (`vModel`).
-/

namespace ProverAsm.Keccak.X64.Verifier

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Keccak
open ProverAsm.Statement ProverAsm.Statement.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak
open Scalar (SLoc locSym sigmaOf lanesNF lanesG afterRounds inputOf rcAlias rcAt modelRound exitV Xf PreAt)

@[expose] public section

/-! ## The cuts -/

/-- `verifier::hash::keccak_f`. -/
def verifierKeccakFSym : Label := "_RNvNtCs2L9M1WNSt1a_8verifier4hash8keccak_f"

/-- The stack below RSP: six pushes, 304 bytes of locals and the 128-byte red zone. -/
def fsz : Nat := 48 + 304 + 128

/-- Where the lanes are at the loop's head: each location with its lane (a slot an offset of the
frame, RSP at 128). -/
def headLoc : List (SLoc × Nat) :=
  [(.reg .r13, 0), (.slot 96, 1), (.slot 88, 2), (.reg .r9, 3), (.slot 104, 4), (.reg .rbp, 5),
    (.reg .r14, 6), (.slot 40, 7), (.reg .rcx, 8), (.slot 32, 9), (.reg .r8, 10), (.slot 48, 11),
    (.reg .r12, 12), (.reg .rbx, 13), (.slot 0, 14), (.reg .rdx, 15), (.reg .r11, 16), (.reg .r10, 17),
    (.slot 16, 18), (.slot 24, 19), (.slot 112, 20), (.slot 64, 21), (.slot 80, 22), (.slot 72, 23),
    (.slot 8, 24)]

/-- The frame's words every cut after the prologue's pushes knows: the return address and the six
pushed registers. -/
def frameWords : List Write :=
  [⟨0, 480, 8, .var 16⟩, ⟨0, 472, 8, .var 7⟩, ⟨0, 464, 8, .var 15⟩, ⟨0, 456, 8, .var 14⟩,
    ⟨0, 448, 8, .var 13⟩, ⟨0, 440, 8, .var 12⟩, ⟨0, 432, 8, .var 1⟩]

/-- The ghost of the copied round constant `i`. -/
def rcG (i : Nat) : Nat := 50 + i

/-- The copied round constants, at `240 + 8 i`. -/
def rcWords : List Write := (List.range 24).map fun i => ⟨0, 240 + 8 * i, 8, .var (rcG i)⟩

/-- The regions of `pro` and a head: the frame, the state, the round constants. -/
def cutRs : List (Nat × Nat) := [(17, fsz + 8), (5, 200), (18, 192)]

/-- The prologue after its pushes and `subq $304, %rsp`: RSP 128 into the frame, RDI the state. -/
def pro : Cut where
  i := 8
  rs := cutRs
  regs := [(.rsp, .ptr 0 128), (.rdi, .ptr 1 0)]
  words := frameWords
  aliases := rcAlias
  ro := [2]

/-- The loop's head in turn `k`: the counter `2 + k` in RAX, the state's pointer at 168. -/
def head (k : Nat) : Cut where
  i := 62
  rs := cutRs
  regs := (.rsp, .ptr 0 128) :: (.rax, .lit (2 + k)) :: headLoc.filterMap fun p => match p.1 with
      | .reg r => some (r, .var (20 + p.2))
      | .slot _ => none
  words := frameWords ++ ⟨0, 168, 8, .ptr 1 0⟩ :: rcWords ++ headLoc.filterMap fun p => match p.1 with
      | .slot o => some ⟨0, o, 8, .var (20 + p.2)⟩
      | .reg _ => none
  aliases := rcAlias
  ro := [2]

/-- The entry: the frame, `fsz` bytes and the return address, and the state at RDI. -/
def entry : Cut := Cut.entry fsz [(5, 200)]

/-- Where the walks stop. -/
def cuts : List Nat := [8, 62]

/-- The writes of a walk: the frame's first `fsz` bytes. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 0, fsz)]

/-- The writes of the last walk: the frame's first `fsz` bytes and the state. -/
def limX : List (Nat × Nat × Nat) := [(0, 0, fsz), (1, 0, 200)]

/-! ## The checks -/

/-- The model's round `k` from a head: the round constant ghost `rcG k`, the parities the lanes'. -/
def vModel (k : Nat) : Vector NF 25 :=
  (modelRound (.atom (.var (rcG k))) (parities (nfOps .zero) lanesNF)).1

/-- The substitution to `pro`: the round constants' label. -/
def σP : List (Nat × Sym) := [(18, .label rcLabel)]

/-- **The prologue's pushes**: the entry's leaf is at `pro` under `σP`. -/
def ProChk (S : SState) : Prop := edgeOk σP entry pro 2 S lim0 = true

instance (S : SState) : Decidable (ProChk S) := inferInstanceAs (Decidable (_ = _))

/-- The substitution to the head before the first round: each lane and each copied round constant
the leaf's at its location. -/
def σ0 (S : SState) : List (Nat × Sym) :=
  sigmaOf S headLoc [] ++ (List.range 24).map fun i => (rcG i, locSym S (.slot (240 + 8 * i)))

/-- **The loop's entry**: the prologue's leaf is at `head 0` under `σ`, which keeps ghost 18, takes
each lane from the state and each round constant from the table. -/
def EntryChk (σ : List (Nat × Sym)) (S : SState) : Prop :=
  edgeOk σ pro (head 0) 3 S lim0 = true ∧ σ.lookup 18 = none ∧
    (∀ i < 25, sv σ (20 + i) = .load 1 (8 * i) 8) ∧
    ∀ i < 24, sv σ (rcG i) = .load 2 (8 * i) 8

instance (σ : List (Nat × Sym)) (S : SState) : Decidable (EntryChk σ S) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- **A turn**: the leaf of the walk from `head k` is at `head (k + 1)` under `σ`, which keeps ghost
18 and the round constants, its lanes round `k` of the head's (up to the order of ANDs' operands). -/
def RoundChk (σ : List (Nat × Sym)) (k : Nat) (S : SState) : Prop :=
  edgeOk σ (head k) (head (k + 1)) 3 S lim0 = true ∧ σ.lookup 18 = none ∧
    (∀ i < 24, σ.lookup (rcG i) = none) ∧
    ∀ i (h : i < 25), NF.beq (toNF (sv σ (20 + i))).canonAnd (vModel k)[i].canonAnd = true

instance (σ : List (Nat × Sym)) (k : Nat) (S : SState) : Decidable (RoundChk σ k S) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- **The return**: the last turn's leaf returns, and each lane of the state is written whole, the
model's last round. -/
def ExitChk (S : SState) : Prop :=
  exitOk fsz (head 23) S (.var 16) limX = true ∧
    ∀ j (h : j < 25), (∀ t < 8, findWrite 1 (8 * j + t) S.mem = some (exitV S j, t)) ∧
      NF.beq (toNF (exitV S j)).canonAnd (vModel 23)[j].canonAnd = true

instance (S : SState) : Decidable (ExitChk S) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## The invariants -/

/-- What the prologue may write: the frame's first `fsz` bytes (not the state, which a head's `Xf`
adds). -/
def Xp (g : Nat → BitVec 64) (a : BitVec 64) : Prop := InRange (g 17) fsz a

/-- At `pro`: ghost 18 the round constants' label. -/
def ProFact [Kraken.Labels] (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = rcAt ∧ d.df = m0.df

/-- **The invariant before round `k`**: ghost 18 the round constants' label, the copied round
constants theirs, the lanes the first `k` rounds of the entry's state. -/
def Fact [Kraken.Labels] (m0 : MachineData) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  k < 24 ∧ g 18 = rcAt ∧ (∀ i < 24, g (rcG i) = (keccakRC.getD i 0).toBitVec) ∧
    lanesG g = afterRounds (inputOf m0) k ∧ d.df = m0.df

end

end ProverAsm.Keccak.X64.Verifier
