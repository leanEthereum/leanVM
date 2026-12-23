module

public import Elf.X64.Sym.Cfg.At
public import ProverAsm.Keccak.X64.Layout
public import NativeRustcX64.KeccakF.Bytes
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import ProverAsm.Keccak.X64.ScalarIn

/-!
# The cuts of the scalar `keccak_f` of the `x86v3clmul` tier

`keccak256_x86v3clmul::keccak_f` (`Bridge.ProverX64V3Clmul.Code.Keccak.Keccak256KeccakF`) runs
the 24 rounds of Keccak-f[1600] on the 200 bytes at RDI, two rounds a turn of its loop
(`.LKeccak256KeccakF_1`, directive 74), the turn's second round from directive 251. Its cuts
(`Sym.Cfg`): the entry (`entry`: the frame, 280 bytes below RSP and the return address, and the
state at RDI), the loop's head in turn `k` (`head k`) and the second round's start (`mid k`). At a
head or a mid each lane is a ghost (`20 + i` for lane `i`, at `headLoc`, `midLoc`) and each column
parity one (`45 + x`, at `headPar`, `midPar`); the round constants' table is region 2, its base
ghost 18, which `rcAlias` places at its label; the turn's counter is a literal (`8 + 16 k`).

`node j` is the cut after `j` rounds, and `Fact m0 j` its invariant: the lanes are the first `j`
rounds of `keccakF1600` on the entry's state (`afterRounds`), the parities theirs. An edge from
one to the next (`round_edge`) holds when the walk's leaf checks (`EdgeChk`: the edge's template
and each lane's and parity's normal form against the model's round, `NfOk`); `entry_edge` and
`exit_post` are the loop's entry and its return, by `EntryChk` and `ExitChk`.
-/

namespace ProverAsm.Keccak.X64.Scalar

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Keccak
open ProverAsm.Statement ProverAsm.Statement.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

@[expose] public section

/-! ## The cuts -/

/-- Where a lane is at a cut: a register or an 8-byte slot of the frame (region 0). -/
inductive SLoc where
  | reg (r : Reg64)
  | slot (off : Nat)
  deriving DecidableEq

/-- Where the lanes are at the loop's head: each location with its lane. -/
def headLoc : List (SLoc × Nat) :=
  [(.reg .r12, 0), (.slot 120, 1), (.slot 144, 2), (.reg .r10, 3), (.slot 104, 4), (.slot 128, 5),
    (.slot 0, 6), (.slot 16, 7), (.slot 136, 8), (.slot 8, 9), (.reg .r8, 10), (.slot 48, 11),
    (.reg .r15, 12), (.slot 40, 13), (.slot 96, 14), (.slot 112, 15), (.reg .r9, 16),
    (.slot 72, 17), (.reg .r11, 18), (.slot 64, 19), (.slot 56, 20), (.slot 24, 21),
    (.reg .r14, 22), (.slot 32, 23), (.reg .rbp, 24)]

/-- The registers of the column parities at the loop's head, column `x` the `x`th. -/
def headPar : List Reg64 := [.rcx, .rax, .r13, .rdx, .rsi]

/-- Where the lanes are at the second round's start (lanes 0 and 21 in two places). -/
def midLoc : List (SLoc × Nat) :=
  [(.reg .r12, 0), (.slot 224, 0), (.slot 88, 1), (.slot 184, 2), (.slot 0, 3), (.slot 200, 4),
    (.slot 192, 5), (.slot 80, 6), (.slot 168, 7), (.slot 176, 8), (.slot 8, 9), (.slot 16, 10),
    (.slot 56, 11), (.reg .r11, 12), (.slot 40, 13), (.slot 64, 14), (.slot 32, 15),
    (.reg .rbx, 16), (.slot 72, 17), (.reg .r8, 18), (.slot 48, 19), (.reg .r9, 20),
    (.reg .r15, 21), (.slot 160, 21), (.reg .rdi, 22), (.reg .r13, 23), (.reg .rax, 24)]

/-- The registers of the column parities at the second round's start. -/
def midPar : List Reg64 := [.rdx, .r14, .rsi, .rcx, .rbp]

/-- The frame's words a head or a mid knows: the return address and the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 280, 8, .var 16⟩, ⟨0, 272, 8, .var 7⟩, ⟨0, 264, 8, .var 15⟩, ⟨0, 256, 8, .var 14⟩,
    ⟨0, 248, 8, .var 13⟩, ⟨0, 240, 8, .var 12⟩, ⟨0, 232, 8, .var 1⟩]

/-- The regions of a head or a mid: the frame, the state, the round constants. -/
def cutRs : List (Nat × Nat) := [(17, 288), (5, 200), (18, 192)]

/-- The round constants' label is region 2's base. -/
def rcAlias : List (Sym × Nat × Int) := [(.label rcLabel, 2, 0)]

/-- A head or a mid at directive `i`: RSP 128 into the frame, the lanes at `L`, the parities in
`P`, the turn's counter `ctr` at offset 152, the state's pointer at 208. -/
def mkCut (i : Nat) (L : List (SLoc × Nat)) (P : List Reg64) (ctr : Nat) : Cut where
  i := i
  rs := cutRs
  regs := (.rsp, .ptr 0 128) :: (L.filterMap fun p => match p.1 with
      | .reg r => some (r, .var (20 + p.2))
      | .slot _ => none) ++ P.zipIdx.map fun p => (p.1, .var (45 + p.2))
  words := frameWords ++ [⟨0, 152, 8, .lit ctr⟩, ⟨0, 208, 8, .ptr 1 0⟩] ++
    L.filterMap fun p => match p.1 with
      | .slot o => some ⟨0, o, 8, .var (20 + p.2)⟩
      | .reg _ => none
  aliases := rcAlias
  ro := [2]

/-- The loop's head in turn `k`. -/
def head (k : Nat) : Cut := mkCut 74 headLoc headPar (8 + 16 * k)

/-- The second round's start in turn `k`. -/
def mid (k : Nat) : Cut := mkCut 251 midLoc midPar (8 + 16 * k)

/-- The cut after `j` rounds. -/
def node (j : Nat) : Cut := if j % 2 = 0 then head (j / 2) else mid (j / 2)

/-- The entry: the frame, 280 bytes and the return address, and the state at RDI. -/
def entry : Cut := Cut.entry 280 [(5, 200)]

/-- Where the walks stop. -/
def cuts : List Nat := [74, 251]

/-- The writes of a turn: the frame's first 280 bytes. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 0, 280)]

/-- The writes of the last walk: the frame's first 280 bytes and the state. -/
def limX : List (Nat × Nat × Nat) := [(0, 0, 280), (1, 0, 200)]

/-- A location's value in a leaf. -/
def locSym (S : SState) : SLoc → Sym
  | .reg r => (S.reg r).getD (.lit 0)
  | .slot o => loadSym (S.mem ++ S.known) 0 o 8

/-- The substitution to a cut whose lanes are at `L` and parities in `P`: each ghost the leaf's
value at its (first) location. -/
def sigmaOf (S : SState) (L : List (SLoc × Nat)) (P : List Reg64) : List (Nat × Sym) :=
  ((List.range 25).map fun j =>
      (20 + j, locSym S (((L.find? (·.2 == j)).map (·.1)).getD (.reg .rax)))) ++
    P.zipIdx.map fun p => (45 + p.2, locSym S (.reg p.1))

/-! ## The checks -/

/-- The lanes at a cut, in the normal form. -/
def lanesNF : Vector NF 25 := Vector.ofFn fun i => .atom (.var (20 + i.val))

/-- The parities at a cut, in the normal form. -/
def parNF : Vector NF 5 := Vector.ofFn fun x => .atom (.var (45 + x.val))

/-- A normal form with each AND's operands in key order (`lexLe`): normal forms equal up to the
order of ANDs' operands have one, so that a check compares a lane computing `c &&& ~~~b` with the
model's `~~~b &&& c`. -/
def _root_.ProverAsm.Keccak.X64.NF.canonAnd : NF → NF
  | .xor a r => .xor a.canonAnd r.canonAnd
  | .rol x n => .rol x.canonAnd n
  | .and a b =>
    let a' := a.canonAnd
    let b' := b.canonAnd
    if lexLe a'.key b'.key then .and a' b' else .and b' a'
  | .not a => .not a.canonAnd
  | .shl x n => .shl x.canonAnd n
  | .shr x n => .shr x.canonAnd n
  | t => t

/-- The model's round from a cut's lanes, the round constant `rc` and the column parities `par`. -/
def modelRound (rc : NF) (par : Vector NF 5) : Vector NF 25 × Vector NF 5 :=
  round (nfOps rc) 5 lanesNF lanesNF par 0

/-- The model's round from a cut, the round constant at offset `o` of the table, the parities the cut's. -/
def modelR (o : Nat) : Vector NF 25 × Vector NF 5 := modelRound (.atom (.load 2 o 8)) parNF

/-- The substitution's lanes are the model's round, its parities those of the round's output. -/
def NfOk (σ : List (Nat × Sym)) (o : Nat) : Prop :=
  (∀ i (h : i < 25), NF.beq (toNF (sv σ (20 + i))) (modelR o).1[i] = true) ∧
    ∀ x (h : x < 5), NF.beq (toNF (sv σ (45 + x))) (parities (nfOps .zero) (modelR o).1)[x] = true

instance (σ : List (Nat × Sym)) (o : Nat) : Decidable (NfOk σ o) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **An edge between rounds**: the leaf `S` of a walk from `A` is at `B` under `σ`, which keeps
ghost 18, and is a round further, the round constant at offset `o`. -/
def EdgeChk (σ : List (Nat × Sym)) (A B : Cut) (S : SState) (o : Nat) : Prop :=
  edgeOk σ A B 3 S lim0 = true ∧ σ.lookup 18 = none ∧ NfOk σ o

instance (σ : List (Nat × Sym)) (A B : Cut) (S : SState) (o : Nat) :
    Decidable (EdgeChk σ A B S o) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The entry's lanes, in the normal form. -/
def inNF : Vector NF 25 := Vector.ofFn fun i => .atom (.load 1 (8 * i.val) 8)

/-- **The loop's entry**: the prologue's leaf is at `head 0` under `σ`, which places the round
constants' region at the label, takes each lane from the state and each parity from them. -/
def EntryChk (σ : List (Nat × Sym)) (S : SState) : Prop :=
  edgeOk σ entry (head 0) 2 S lim0 = true ∧ σ.lookup 18 = some (.label rcLabel) ∧
    (∀ i (h : i < 25), sv σ (20 + i) = .load 1 (8 * i) 8) ∧
    ∀ x (h : x < 5), NF.beq (toNF (sv σ (45 + x))) (parities (nfOps .zero) inNF)[x] = true

instance (σ : List (Nat × Sym)) (S : SState) : Decidable (EntryChk σ S) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The value the leaf's newest write at lane `j` of the state wrote. -/
def exitV (S : SState) (j : Nat) : Sym := ((findWrite 1 (8 * j) S.mem).map (·.1)).getD (.lit 0)

/-- **The return**: the last walk's leaf returns, and each lane of the state is written whole, the
model's last round. -/
def ExitChk (S : SState) : Prop :=
  exitOk 280 (mid 11) S (.var 16) limX = true ∧
    ∀ j (h : j < 25), (∀ t < 8, findWrite 1 (8 * j + t) S.mem = some (exitV S j, t)) ∧
      NF.beq (toNF (exitV S j)) (modelR 184).1[j] = true

instance (S : SState) : Decidable (ExitChk S) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## The invariant -/

/-- The lanes at a cut, from its ghosts. -/
def lanesG (g : Nat → BitVec 64) : KeccakState := Vector.ofFn fun i => UInt64.ofBitVec (g (20 + i.val))

/-- The parities at a cut, from its ghosts. -/
def parG (g : Nat → BitVec 64) : Vector UInt64 5 := Vector.ofFn fun x => UInt64.ofBitVec (g (45 + x.val))

/-- The state at the entry: the 200 bytes at RDI. -/
def inputOf (m0 : MachineData) : KeccakState := lanesOf (bytesOf m0.dmem (reg m0 .rdi) 200)

/-- The first `j` rounds of Keccak-f[1600]. -/
def afterRounds (a : KeccakState) (j : Nat) : KeccakState := (keccakRC.take j).foldl roundLanes a

/-- What `keccak_f` may write: the frame's first `n` bytes (`n` its stack) and the state. -/
def Xf (n : Nat) (g : Nat → BitVec 64) (a : BitVec 64) : Prop := InRange (g 17) n a ∨ InRange (g 5) 200 a

/-- **The invariant after `j` rounds**: ghost 18 the round constants' label, the lanes the first
`j` rounds of the entry's state, the parities theirs. -/
def Fact [Kraken.Labels] (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  j < 24 ∧ g 18 = (Kraken.label! rcLabel).toBitVec ∧ lanesG g = afterRounds (inputOf m0) j ∧
    parG g = parities u64Ops (lanesG g) ∧ d.df = m0.df

end

/-! ## Rounds -/

public section

theorem keccakRC_length : keccakRC.length = 24 := rfl

theorem afterRounds_zero (a : KeccakState) : afterRounds a 0 = a := rfl

theorem afterRounds_succ (a : KeccakState) {j : Nat} (hj : j < 24) :
    afterRounds a (j + 1) = roundLanes (afterRounds a j) (keccakRC.getD j 0) := by
  rw [afterRounds, afterRounds, List.take_add_one, List.foldl_append,
    List.getElem?_eq_getElem (by rw [keccakRC_length]; omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [keccakRC_length]; omega)]
  rfl

theorem afterRounds_24 (a : KeccakState) : afterRounds a 24 = keccakF1600 a := by
  rw [afterRounds, List.take_of_length_le (by rw [keccakRC_length]), keccakF1600_eq_foldl]

section
variable [Kraken.Labels] {E : Env}

theorem rel_lanesNF : ∀ i (h : i < 25), Rel E lanesNF[i] (lanesG E.vars)[i] := by
  intro i h
  simp [Rel, lanesNF, lanesG, NF.eval, Sym.eval]

/-- **The model's round has, lane by lane, the round's value**, given its round constant's and its parities'. -/
theorem rel_modelRound {rcN : NF} {rc : UInt64} (hrc : Rel E rcN rc) {par : Vector NF 5}
    (hpar : ∀ x (h : x < 5), Rel E par[x] (parities u64Ops (lanesG E.vars))[x]) :
    ∀ i (h : i < 25), Rel E (modelRound rcN par).1[i] (roundLanes (lanesG E.vars) rc)[i] := by
  intro i h
  rw [modelRound, ← round_nfOps_rc _ _ _ _ rc, ← round_u64_fst (lanesG E.vars) (lanesG E.vars) rc]
  exact round_rel hrc rel_lanesNF hpar i h

/-- The model's round has, lane by lane, the round's value. -/
theorem rel_modelR {o : Nat} {rc : UInt64} (hrc : E.load 2 o 8 = rc.toBitVec)
    (hpar : parG E.vars = parities u64Ops (lanesG E.vars)) :
    ∀ i (h : i < 25), Rel E (modelR o).1[i] (roundLanes (lanesG E.vars) rc)[i] :=
  rel_modelRound (show Rel E (.atom (.load 2 o 8)) rc from hrc) fun x hx => by
    rw [← hpar]
    simp [Rel, parNF, parG, NF.eval, Sym.eval]

theorem _root_.ProverAsm.Keccak.X64.NF.eval_canonAnd (E : Env) :
    ∀ x : NF, x.canonAnd.eval E = x.eval E
  | .atom _ | .zero => rfl
  | .xor a r => by simp only [NF.canonAnd, NF.eval, NF.eval_canonAnd E a, NF.eval_canonAnd E r]
  | .rol x n => by simp only [NF.canonAnd, NF.eval, NF.eval_canonAnd E x]
  | .and a b => by
    simp only [NF.canonAnd]
    split
    · simp only [NF.eval, NF.eval_canonAnd E a, NF.eval_canonAnd E b]
    · simp only [NF.eval, NF.eval_canonAnd E a, NF.eval_canonAnd E b]
      exact BitVec.and_comm _ _
  | .not a => by simp only [NF.canonAnd, NF.eval, NF.eval_canonAnd E a]
  | .shl x n => by simp only [NF.canonAnd, NF.eval, NF.eval_canonAnd E x]
  | .shr x n => by simp only [NF.canonAnd, NF.eval, NF.eval_canonAnd E x]

/-- **A lane whose normal form is the model's round** up to the order of ANDs' operands has the
round's value, given the round constant's and the parities'. -/
theorem lane_of_nfRound {rcN : NF} {rc : UInt64} (hrc : Rel E rcN rc) {par : Vector NF 5}
    (hpar : ∀ x (h : x < 5), Rel E par[x] (parities u64Ops (lanesG E.vars))[x]) {s : Sym} {i : Nat}
    (h : i < 25) (hnf : NF.beq (toNF s).canonAnd (modelRound rcN par).1[i].canonAnd = true) :
    s.eval E = (roundLanes (lanesG E.vars) rc)[i].toBitVec := by
  rw [← eval_toNF, ← NF.eval_canonAnd, NF.eq_of_beq hnf, NF.eval_canonAnd]
  exact rel_modelRound hrc hpar i h

/-- **A lane whose normal form is the model's round** has the round's value. -/
theorem lane_of_nf {o : Nat} {rc : UInt64} (hrc : E.load 2 o 8 = rc.toBitVec)
    (hpar : parG E.vars = parities u64Ops (lanesG E.vars)) {s : Sym} {i : Nat} (h : i < 25)
    (hnf : NF.beq (toNF s) (modelR o).1[i] = true) :
    s.eval E = (roundLanes (lanesG E.vars) rc)[i].toBitVec := by
  rw [← eval_toNF, NF.eq_of_beq hnf]
  exact rel_modelR hrc hpar i h

/-- **A round's edge, on the lanes**: the lanes the substitution gives, each the model's round in
the normal form up to the order of ANDs' operands, are a round further. -/
theorem lanes_of_nfRound {σ : List (Nat × Sym)} {rcN : NF} {rc : UInt64} (hrc : Rel E rcN rc)
    {par : Vector NF 5} (hpar : ∀ x (h : x < 5), Rel E par[x] (parities u64Ops (lanesG E.vars))[x])
    (hnf : ∀ i (h : i < 25), NF.beq (toNF (sv σ (20 + i))).canonAnd (modelRound rcN par).1[i].canonAnd = true) :
    lanesG (gOf σ E) = roundLanes (lanesG E.vars) rc := by
  apply Vector.ext
  intro i h
  simp only [lanesG, Vector.getElem_ofFn, gOf]
  rw [lane_of_nfRound hrc hpar h (hnf i h)]
  rfl

/-- **A round's edge, on values**: the lanes the substitution gives are a round further, its
parities theirs. -/
theorem lanes_round {σ : List (Nat × Sym)} {o : Nat} {rc : UInt64}
    (hrc : E.load 2 o 8 = rc.toBitVec) (hpar : parG E.vars = parities u64Ops (lanesG E.vars))
    (hnf : NfOk σ o) :
    lanesG (gOf σ E) = roundLanes (lanesG E.vars) rc ∧
      parG (gOf σ E) = parities u64Ops (lanesG (gOf σ E)) := by
  have hl : lanesG (gOf σ E) = roundLanes (lanesG E.vars) rc := by
    apply Vector.ext
    intro i h
    simp only [lanesG, Vector.getElem_ofFn, gOf]
    rw [lane_of_nf hrc hpar h (hnf.1 i h)]
    rfl
  refine ⟨hl, ?_⟩
  rw [hl]
  apply Vector.ext
  intro x h
  simp only [parG, Vector.getElem_ofFn, gOf]
  rw [← eval_toNF, NF.eq_of_beq (hnf.2 x h), rel_parities E (rel_modelR hrc hpar) .zero x h]

end

/-! ## The precondition's memory -/

theorem rcBytes_length : Statement.Keccak.rcBytes.length = 192 := by
  rw [show Statement.Keccak.rcBytes = Native.Keccak.wordsBytes keccakRC from rfl,
    Native.Keccak.Proof.length_wordsBytes, keccakRC_length]

/-- A byte of `[a, a + n)` is outside bytes apart from them. -/
theorem not_inRange_of_apart {a b p : BitVec 64} {n n' : Nat} (hb : NoWrap b n') (hap : Apart a n b n')
    (h1 : a.toNat ≤ p.toNat) (h2 : p.toNat < a.toNat + n) : ¬InRange b n' p := by
  rw [inRange_iff hb]
  unfold Apart at hap
  omega

section
variable [Kraken.Labels] {m0 : MachineData}

/-- `Statement.Keccak.KeccakFPre` with a stack of `n` bytes below RSP: the scalar `keccak_f`'s (`n` its
`keccakFStack`) and the verifier's (`VerifierKeccakFPre`), one statement on the same round constants. -/
abbrev PreAt (n : Nat) (m : MachineData) : Prop :=
  m.df = false ∧ StackOk m n ∧ TablesAt m n Statement.Keccak.keccakFTables ∧
    BufAt m n (reg m .rdi) 200 ∧ ApartTables (reg m .rdi) 200 Statement.Keccak.keccakFTables

/-- What `PreAt n` says of the stack: its `n` bytes below RSP and the return address, as bytes that do
not wrap. -/
theorem pre_stack {n : Nat} (hpre : PreAt n m0) :
    (stackOf m0 n).toNat = (rspOf m0).toNat - n ∧ NoWrap (stackOf m0 n) (n + 8) ∧
      Mapped m0.dmem (stackOf m0 n) (n + 8) := by
  obtain ⟨-, ⟨h1, h2, h3⟩, -⟩ := hpre
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 (rspOf m0).isLt)
  have h : (stackOf m0 n).toNat = (rspOf m0).toNat - n := by
    rw [stackOf, toNat_sub_of_le _ _ (by rw [hn]; exact h1), hn]
  exact ⟨h, by unfold NoWrap; omega, h3⟩

/-- What `PreAt n` says of the state at RDI. -/
theorem pre_state {n : Nat} (hpre : PreAt n m0) :
    Mapped m0.dmem (reg m0 .rdi) 200 ∧ NoWrap (reg m0 .rdi) 200 ∧
      Apart (reg m0 .rdi) 200 (stackOf m0 n) (n + 8) :=
  hpre.2.2.2.1

/-- What `PreAt n` says of the round constants. -/
theorem pre_table {n : Nat} (hpre : PreAt n m0) :
    BytesAt m0.dmem rcAt Statement.Keccak.rcBytes ∧ Mapped m0.dmem rcAt 192 ∧ NoWrap rcAt 192 ∧
      Apart rcAt 192 (stackOf m0 n) (n + 8) ∧ Apart (reg m0 .rdi) 200 rcAt 192 := by
  obtain ⟨⟨hb, -⟩, hmap, hnw, hap⟩ := hpre.2.2.1 (rcLabel, Statement.Keccak.rcBytes) (List.mem_singleton_self _)
  exact ⟨hb, hmap, hnw, hap, hpre.2.2.2.2 (rcLabel, Statement.Keccak.rcBytes) (List.mem_singleton_self _)⟩

end

/-! ## The machine -/

/-- The regions of a cut with a frame of `a` bytes, the state and the round constants. -/
theorem cut_regions {c : Cut} {a : Nat} (hc : c.rs = [(17, a), (5, 200), (18, 192)]) (g : Nat → BitVec 64)
    (d : MachineData) (ret : BitVec 64) : (c.env g d ret).regions = [(g 17, a), (g 5, 200), (g 18, 192)] := by
  show c.regions g = _
  rw [Cut.regions, hc]
  rfl

theorem cut_base2 {c : Cut} {a : Nat} (hc : c.rs = [(17, a), (5, 200), (18, 192)]) (g : Nat → BitVec 64) (d : MachineData)
    (ret : BitVec 64) : (c.env g d ret).base 2 = g 18 := by
  simp [Env.base, cut_regions hc]

/-- A cut's alias of the round constants holds when ghost 18 is their address. -/
theorem alias_ok [Kraken.Labels] {c : Cut} {a : Nat} (hc : c.rs = [(17, a), (5, 200), (18, 192)])
    (ha : c.aliases = rcAlias)
    {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64} (h : g 18 = rcAt) :
    ∀ q ∈ c.aliases, q.1.eval (c.env g d ret) = (c.env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [ha, rcAlias, List.mem_singleton] at hq
  subst hq
  show rcAt = _ + BitVec.ofInt 64 0
  rw [cut_base2 hc, h, BitVec.ofInt_ofNat, BitVec.add_zero]

theorem rdi_eq {m0 : MachineData} {n : Nat} {g : Nat → BitVec 64} (hf : Fixed m0 n g) : g 5 = reg m0 .rdi :=
  hf.regs .rdi

theorem frame_eq {m0 : MachineData} {n : Nat} {g : Nat → BitVec 64} (hf : Fixed m0 n g) :
    g 17 = stackOf m0 n :=
  hf.base_eq

section
variable [Host] {k : Nat} {m0 : MachineData}

/-- The round constants stay at their label: `keccak_f` writes only its frame and the state. -/
theorem table_kept {n : Nat} (hpre : PreAt n m0) {d : DataMem} {g : Nat → BitVec 64} (hf : Fixed m0 n g)
    (hfr : SameOutside m0.dmem d (Xf n g)) : BytesAt d rcAt Statement.Keccak.rcBytes := by
  obtain ⟨hb, -, hnw, hap, hap'⟩ := pre_table hpre
  obtain ⟨-, hsnw, -⟩ := pre_stack hpre
  obtain ⟨-, hrnw, -⟩ := pre_state hpre
  intro i hi
  rw [rcBytes_length] at hi
  have hp : (rcAt + BitVec.ofNat 64 i).toNat = rcAt.toNat + i :=
    toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)
  rw [hfr _ ?_, hb i (by rw [rcBytes_length]; exact hi)]
  rintro (h | h)
  · rw [frame_eq hf] at h
    exact not_inRange_of_apart (a := rcAt) (n := 192) (n' := n) (by unfold NoWrap at hsnw ⊢; omega)
      (by unfold Apart at hap ⊢; omega) (by omega) (by omega) h
  · rw [rdi_eq hf] at h
    exact not_inRange_of_apart (a := rcAt) (n := 192) hrnw (by unfold Apart at hap' ⊢; omega) (by omega) (by omega) h

omit [Host] in
/-- A write of a walk within the frame's first `n` bytes is in `Xf n`. -/
theorem xf_of_lim {n : Nat} {c : Cut} (hc : c.rs[0]? = some (17, n + 8)) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} (hwf : (c.env g d ret).WFRo) {g' : Nat → BitVec 64}
    (h17 : g' 17 = g 17) (h5 : g' 5 = g 5) {a : BitVec 64}
    (ha : Xf n g a ∨ InLim (c.env g d ret) [(0, 0, n)] a) : Xf n g' a := by
  have hr : (c.env g d ret).regions[0]? = some (g 17, n + 8) := by
    show (c.regions g)[0]? = _
    rw [Cut.regions_get, hc]
    rfl
  unfold Xf
  rw [h17, h5]
  rcases ha with ha | ha
  · exact ha
  · have := hwf.noWrap 0 _ _ hr
    exact .inl (inLim_single hr (by unfold NoWrap; omega) ha)

/-- **An edge between rounds**: from a cut after `j` rounds, a leaf `EdgeChk` passes is at `B`
after `j + 1`. -/
theorem round_edge {A B : Cut} {j : Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    {S : SState} {σ : List (Nat × Sym)} (hAr : A.rs = cutRs) (hBr : B.rs = cutRs)
    (hBa : B.aliases = rcAlias) (hBb : B.bounds = []) (hpre : Statement.Keccak.KeccakFPre m0)
    (hA : At k m0 280 A (Xf 280) (Fact m0 j) g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hc : EdgeChk σ A B S (8 * j)) (hj : j + 1 < 24) :
    At k m0 280 B (Xf 280) (Fact m0 (j + 1)) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hok, h18, hnf⟩ := hc
  obtain ⟨-, hg18, hlanes, hpar, hdf⟩ := hA.p
  have hfx : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1
  have hb2 : (A.envAt k g st.data).base 2 = rcAt := (cut_base2 hAr _ _ _).trans hg18
  have hrc : (A.envAt k g st.data).load 2 (8 * j) 8 = (keccakRC.getD j 0).toBitVec :=
    NativeRustcX64.KeccakF.load_rc (by rw [hb2]; exact table_kept hpre hA.fixed hA.frame) (by omega)
  have hv : (A.envAt k g st.data).vars = g := rfl
  obtain ⟨hl', hp'⟩ := lanes_round hrc (by rw [hv]; exact hpar) hnf
  rw [hv] at hl'
  have hg : ∀ i < 18, gOf σ (A.envAt k g st.data) i = g i := fun i hi => by
    simp only [gOf, fixed_sv hfx hi]
    rfl
  have hg18' : gOf σ (A.envAt k g st.data) 18 = g 18 := by
    simp only [gOf, sv, h18, Option.getD_none]
    rfl
  exact hA.next hm hpc hok (fresh_none (by rw [hBr]; decide))
    (alias_ok hBr hBa (hg18'.trans hg18)) (fun q hq => by rw [hBb] at hq; cases hq)
    (fun a ha => xf_of_lim (by rw [hAr]; rfl) hA.wf (hg 17 (by decide)) (hg 5 (by decide)) ha)
    ⟨by omega, hg18'.trans hg18, by rw [hl', hlanes, afterRounds_succ _ (by omega)], hp', hm.df.trans hdf⟩

omit [Host] in
/-- The entry's regions: the frame and the state. -/
theorem entry_regions (g : Nat → BitVec 64) (d : MachineData) (ret : BitVec 64) :
    (entry.env g d ret).regions = [(g 17, 288), (g 5, 200)] := rfl

/-- **The entry's environment is well formed**: the frame of a `keccak_f` with `n` bytes of stack and the
state are mapped, do not wrap and are apart. -/
theorem wf_entry {n : Nat} (hpre : PreAt n m0) :
    ((Cut.entry n [(5, 200)]).envAt k (fixedG m0 n) m0).WF := by
  obtain ⟨hs, hsnw, hsmap⟩ := pre_stack hpre
  obtain ⟨hrmap, hrnw, hap⟩ := pre_state hpre
  have h17 : fixedG m0 n 17 = stackOf m0 n := rfl
  have h5 : fixedG m0 n 5 = reg m0 .rdi := fixedG_reg m0 n .rdi
  have hr : ((Cut.entry n [(5, 200)]).envAt k (fixedG m0 n) m0).regions =
      [(stackOf m0 n, n + 8), (reg m0 .rdi, 200)] := by
    rw [← h17, ← h5]
    rfl
  refine ⟨fun r b sz hb => ?_, fun r b sz hb => ?_, fun r r' b b' sz sz' hne hb hb' => ?_⟩ <;>
    rw [hr] at hb <;> try rw [hr] at hb'
  · match r, hb with
    | 0, hb => cases hb; exact hsnw
    | 1, hb => cases hb; exact hrnw
  · match r, hb with
    | 0, hb => cases hb; exact hsmap
    | 1, hb => cases hb; exact hrmap
  · unfold Apart at hap
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ | 1, 1, _, _ => exact absurd rfl hne

/-- **The round constants, a region new at an edge**, are mapped, do not wrap and are apart from the
frame and the state. -/
theorem fresh_table {n : Nat} (hpre : PreAt n m0) {B : Cut} {g' : Nat → BitVec 64}
    (hr : B.regions g' = [(g' 17, n + 8), (g' 5, 200), (g' 18, 192)]) (h17 : g' 17 = stackOf m0 n)
    (h5 : g' 5 = reg m0 .rdi) (h18 : g' 18 = rcAt) : Fresh m0 B g' 2 := by
  obtain ⟨-, hmap, hnw, hap, hap'⟩ := pre_table hpre
  intro r hr2 b sz hb
  rw [hr] at hb
  match r, hr2, hb with
  | 2, _, hb =>
    cases hb
    rw [h18]
    refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 _ => ?_⟩
    rw [hr] at hb2
    match r2, hne, hb2 with
    | 0, _, hb2 =>
      cases hb2
      rw [h17]
      exact hap
    | 1, _, hb2 =>
      cases hb2
      rw [h5]
      unfold Apart at hap' ⊢
      omega
    | 2, hne, _ => exact absurd rfl hne
    | r2 + 3, _, hb2 => simp at hb2
  | r + 3, _, hb => simp at hb

/-- **The loop's entry**: the prologue's leaf, by `EntryChk`, is at the head before the first
round. -/
theorem entry_edge {st' : MachineState} {S : SState} {σ : List (Nat × Sym)}
    (hpre : Statement.Keccak.KeccakFPre m0)
    (hA : At k m0 280 entry (Xf 280) (fun _ _ => True) (fixedG m0 280) ⟨m0, Host.addrOf k⟩)
    (hm : Match (entry.envAt k (fixedG m0 280) m0) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (head 0).i)) (hc : EntryChk σ S) :
    At k m0 280 (head 0) (Xf 280) (Fact m0 0) (gOf σ (entry.envAt k (fixedG m0 280) m0)) st' := by
  obtain ⟨hok, h18, hld, hpar⟩ := hc
  set E := entry.envAt k (fixedG m0 280) m0
  have hfx : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1
  have hg : ∀ i < 18, gOf σ E i = fixedG m0 280 i := fun i hi => by
    simp only [gOf, fixed_sv hfx hi]
    rfl
  have hg18 : gOf σ E 18 = rcAt := by
    simp only [gOf, sv, h18, Option.getD_some]
    rfl
  have hE5 : E.base 1 = reg m0 .rdi := fixedG_reg m0 280 .rdi
  have hlane : ∀ i (h : i < 25), Rel E inNF[i] (inputOf m0)[i] := fun i h => by
    simp only [Rel, inNF, Vector.getElem_ofFn, NF.eval, Sym.eval]
    rw [NativeRustcX64.KeccakF.load_lane h, hE5, lane_eq _ _ h]
    rfl
  have hl : lanesG (gOf σ E) = inputOf m0 := by
    apply Vector.ext
    intro i h
    have := hlane i h
    simp only [Rel, inNF, Vector.getElem_ofFn, NF.eval] at this
    simp only [lanesG, Vector.getElem_ofFn, gOf, hld i h, this]
  have hr : ∀ g' : Nat → BitVec 64, ((head 0).regions g') =
      [(g' 17, 288), (g' 5, 200), (g' 18, 192)] := fun g' => rfl
  refine hA.next hm hpc hok (fresh_table (n := 280) hpre (hr _) (hg 17 (by decide))
      ((hg 5 (by decide)).trans (fixedG_reg m0 280 .rdi)) hg18) (alias_ok rfl rfl hg18) (fun q hq => by cases hq)
    (fun a ha => xf_of_lim rfl hA.wf (hg 17 (by decide)) (hg 5 (by decide)) ha)
    ⟨by decide, hg18, hl, ?_, hm.df⟩
  · rw [hl]
    apply Vector.ext
    intro x h
    simp only [parG, Vector.getElem_ofFn, gOf]
    rw [← eval_toNF, NF.eq_of_beq (hpar x h), rel_parities E hlane .zero x h]

/-- The return of a `keccak_f` with `n` bytes of stack, without the direction flag. -/
abbrev PostAt (n : Nat) (m0 m : MachineData) : Prop :=
  BytesAt m.dmem (reg m0 .rdi) (Statement.Transcript.lanesBytes (keccakF1600 (inputOf m0))) ∧
    Statement.Keccak.Frame n (InRange (reg m0 .rdi) 200) m0 m

/-- `keccak_f`'s return, without the direction flag. -/
abbrev Post (m0 m : MachineData) : Prop := PostAt Statement.Keccak.keccakFStack m0 m

/-- **The state's bytes at a return**: each lane of the state (region 1) written whole by the leaf, with
the value of lane `j` of `out`. -/
theorem exit_bytes {E : Env} {S : SState} {d : MachineData} {b : BitVec 64} {out : KeccakState}
    (hm : Match E S d) (hreg : E.regions[1]? = some (b, 200))
    (hw : ∀ j < 25, ∀ t < 8, findWrite 1 (8 * j + t) S.mem = some (exitV S j, t))
    (hv : ∀ j (h : j < 25), (exitV S j).eval E = out[j].toBitVec) :
    BytesAt d.dmem b (Statement.Transcript.lanesBytes out) := by
  refine NativeRustcX64.KeccakF.bytesAt_stateBytes fun j hj t ht => ?_
  simp only [List.length_map, List.length_range] at ht
  have hmem := hm.mem 1 b 200 hreg (8 * j + t) (by omega)
  rw [memByte, hw j hj t ht] at hmem
  dsimp only at hmem
  rw [List.getElem_map, List.getElem_range, addr_add, hmem, hv j hj, lane_eq _ _ hj]

omit [Host] in
/-- **What a return wrote**: the frame's first `n` bytes and the state, the leaf's writes within them. -/
theorem exit_frame {n : Nat} {E : Env} {g : Nat → BitVec 64} (hreg0 : E.regions[0]? = some (g 17, n + 8))
    (hreg1 : E.regions[1]? = some (g 5, 200)) (hnw0 : NoWrap (g 17) n) (hnw1 : NoWrap (g 5) 200)
    {q : BitVec 64} (hq : Xf n g q ∨ InLim E [(0, 0, n), (1, 0, 200)] q) :
    InRange (g 5) 200 q ∨ InRange (g 17) n q := by
  rcases hq with (h | h) | ⟨p, hp, b, sz, hb, hlo, hhi⟩
  · exact .inr h
  · exact .inl h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inr (inLim_single hreg0 hnw0 ⟨_, List.mem_singleton_self _, b, sz, hb, hlo, hhi⟩)
    · exact .inl (inLim_single hreg1 hnw1 ⟨_, List.mem_singleton_self _, b, sz, hb, hlo, hhi⟩)

/-- **The return**: from the cut after 23 rounds, a `ret` leaf `ExitChk` passes returns with the
state's 200 bytes Keccak-f[1600] of the entry's, having written only them and the frame. -/
theorem exit_post {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hpre : Statement.Keccak.KeccakFPre m0) (hA : At k m0 280 (mid 11) (Xf 280) (Fact m0 23) g st)
    (hm : Match ((mid 11).envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((mid 11).envAt k g st.data)))
    (hc : ExitChk S) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Post m0 st'.data ∧ st'.data.df = m0.df := by
  obtain ⟨hx, hlanes⟩ := hc
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hx
  obtain ⟨-, hg18, hl, hpar, hdf⟩ := hA.p
  set E := (mid 11).envAt k g st.data
  have hreg : E.regions = [(g 17, 288), (g 5, 200), (g 18, 192)] := cut_regions rfl _ _ _
  have hb2 : E.base 2 = rcAt := (cut_base2 rfl _ _ _).trans hg18
  have hrc : E.load 2 184 8 = (keccakRC.getD 23 0).toBitVec :=
    NativeRustcX64.KeccakF.load_rc (i := 23) (by rw [hb2]; exact table_kept hpre hA.fixed hA.frame)
      (by decide)
  have hv : E.vars = g := rfl
  have hout : roundLanes (lanesG E.vars) (keccakRC.getD 23 0) = keccakF1600 (inputOf m0) := by
    rw [hv, hl, ← afterRounds_succ _ (by decide), afterRounds_24]
  have hnw0 : NoWrap (g 17) 280 := by
    have := hA.wf.noWrap 0 _ _ (show E.regions[0]? = _ by rw [hreg]; rfl)
    unfold NoWrap
    omega
  have hnw1 : NoWrap (g 5) 200 := hA.wf.noWrap 1 _ _ (show E.regions[1]? = _ by rw [hreg]; rfl)
  refine ⟨h1, h2, ⟨?_, ?_, h3⟩, hm.df.trans hdf⟩
  · rw [← rdi_eq hA.fixed]
    exact exit_bytes hm (by rw [hreg]; rfl) (fun j hj => (hlanes j hj).1) fun j hj => by
      rw [lane_of_nf hrc (by rw [hv]; exact hpar) hj (hlanes j hj).2, hout]
  · refine h4.mono fun q hq => ?_
    rw [show Statement.Keccak.keccakFStack = 280 from rfl, ← frame_eq hA.fixed, ← rdi_eq hA.fixed]
    exact exit_frame (n := 280) (show E.regions[0]? = _ by rw [hreg]; rfl)
      (show E.regions[1]? = _ by rw [hreg]; rfl) hnw0 hnw1 hq

end

end

end ProverAsm.Keccak.X64.Scalar
