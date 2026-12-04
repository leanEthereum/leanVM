/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.Cuts

  **The cut predicates of `verify_stacked_opening`** (the map `campaign/faithful/maps/verify_stacked_opening.md`,
  section 5), at the program counters where its parts (`Parts.lean`, A1 to A22) meet: the entry C0 (label 0), a
  level's head C2 (147), a fold round's head C3 (304) and its three inner cuts C3a, C3b, C3c (368, 525, 546), the
  rounds' exit C4 (181), a non-final level after `Subspace::new` C5 (620), after its reads C6 (734), the batched loop's
  head C7 (799) and its middle C7a (885), its exit C8 (919), the two glued pushes C9, C10 (976, 1072), the next level's
  set-up C10a (1194), the final level after `Subspace::new` C11 (1466), after its reads C12 (1719), the checks' head
  C13 (1736), their exit C14 (1804), after `sumcheck` and closure 1 C15 (1899), the terminal weight C16 (1929); and the
  exits: the drops `D0` to `D3` (1556, 1561, 1569, 1571), `M` (1326), `XC` (1427), `XS` (1446) and `X` (1449). The
  map has no C1: A1 runs from C0 to C2. The executor's pc is twice the label.

  Each cut names the frame's words and the registers the next part reads, the ghost allocator with the blocks in use
  (the function's own blocks `own`, fresh, and the caller's `X.live`) and the top's bound `τ + δ`, the transcript at
  the cut's Model state `t'`, and the rest of the Model's run from `t'` (`Rest`: the function's Model run from the
  entry's state equals the rest's from `t'`, the rests copied from `Model.whirLevelsRust` in `Tails.lean`). `δ` is the
  partial sum of `vsoP`'s terms along the path to the cut (`prefixP` and the level's terms, W1's peak convention), but
  for `alphas`' and `glued`'s growth, which `Lv` adds as spent so far (`grownP` of the cut's own lengths).

  `capture.py --cut w2-*` (`contracts/whir2_cuts.py`) checks the Python twin of each at every visit on the fixtures.

  ## Main definitions

  * `Ctx`, `Rest`, `Fr`, `ArgsE`, `Args`, `ValsAt`, `ScAt`, `CfAt`, `Cf1`, `LcAt`, `RdAt`, `Hp`, `Tr`
  * `prefixP` (with `aBefore`, `muOf`, `prevOf`, `levelP`, `baseP`), `grownP`
  * `C0At`, `C2At`, `C3At`, `C3aAt`, `C3bAt`, `C3cAt`, `C4At`, `C5At`, `C6At`, `C7At`, `C7aAt`, `C8At`, `C9At`,
    `C10At`, `C10aAt`, `C11At`, `C12At`, `C13At`, `C14At`, `C15At`, `C16At`
  * `ResOk`, `ResErr`, `ResNoFail`, `Res`, `D0At`, `D1At`, `D2At`, `D3At`, `MAt`, `XCAt`, `XSAt`, `XAt`
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.Contract
import Rv64mcFaithful.ProofF.Whir.StackedOpening.Tails
import Rv64mcFaithful.ProofF.Whir.Repr
import Rv64mcFaithful.ProofF.StackedOpening.Chain
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (powersP multilinearEvalEP)
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open _root_.Rv64mc.ProofF.StackedOpening (Mid blkS blkJ blocks blkG vecBlocks)
open LeanVM.Protocol.Verifier (FoldRound)

/-- **One call of `verify_stacked_opening`**: the entry's registers and memory and the contract's ghosts (the
transcript's state and its proof's blocks, the root's bytes, the claims and their blocks, the blocks in use, the
top's bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  t : Model.TState
  bs : List Hole
  d : List (BitVec 8)
  cs : List (Model.StackWeightRust × E)
  cb : List Hole
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: the entry's `sp - 0x380`. -/
def sp : Word := X.regs .x2 + 0xfffffffffffffc80#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- The claims' count. -/
def n : Nat := X.cs.length

/-- `stack_log`. -/
def logN : Nat := (X.regs .x12).toNat

/-- `log_inv_rate`. -/
def rate : Nat := (X.regs .x13).toNat

/-- The entry's write set (`VsoC`'s). -/
def Wr : Word → Prop := HeapW X.env X.live [] VsoOut X.regs X.m

/-- The function's Model run from the entry's state. -/
def run : Option (Unit × Model.TState) := vsoRun X.t X.d X.cs X.regs

end Ctx

/-- The ladder's `(fold, rate)` pairs. -/
def pairsOf (cfg : Model.WhirConfigRust) : List (Nat × Nat) := cfg.folds.zip cfg.logInvRates

/-! ## The Model -/

/-- **The rest of the run from `t'` is `k`**: the function's Model run from the entry's state is `k`'s from `t'`. -/
def Rest (X : Ctx) (k : Model.TM Unit) (t' : Model.TState) : Prop := X.run = k.run t'

/-- **The panic from `t'` is `P`** (`BoolVerdict`'s side, WFcommon rule 18: a part keeps it apart from the `Ok`
path): the call panics (`vsoFail`) exactly where the rest does from `t'`, `P` the panic of the cut's `Rest`
(`Tails.lean`'s fragment of the same name with `Fail`). -/
def PRest (X : Ctx) (P : Model.TState → Prop) (t' : Model.TState) : Prop := vsoFail X.t X.d X.cs X.regs ↔ P t'

/-- **The level `ℓ`'s rest**: `Model.whirLevelsRust` from `ℓ` with the locals `s`. -/
def levelRest (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) :
    Model.TM Unit :=
  Model.whirLevelsRust X.logN cfg (basisRust X.cs sc) ℓ ((pairsOf cfg).drop ℓ) s

/-- `levelRest`'s panic. -/
def levelFail (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) :
    Model.TState → Prop :=
  levelsFail X.logN cfg (basisRust X.cs sc) ℓ ((pairsOf cfg).drop ℓ) s

/-- The next level's panic, as a non-final level's fragments take it. -/
def nextOf (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) : Model.WhirLocals → Model.TState → Prop :=
  levelFail X cfg sc (ℓ + 1)

/-- The folds of level `ℓ`. -/
def foldOf (cfg : Model.WhirConfigRust) (ℓ : Nat) : Nat := cfg.folds.getD ℓ 0

/-- The rate of level `ℓ`. -/
def rateOf (cfg : Model.WhirConfigRust) (ℓ : Nat) : Nat := cfg.logInvRates.getD ℓ 0

/-- **The config's shape**: `derive_config` gave `cfg`, its three lists of one length `L ≥ 1` (`DeriveConfigC`'s
post), and `ℓ` a level. -/
def LvOk (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) : Prop :=
  Model.deriveConfigRust X.logN X.rate = some cfg ∧ cfg.logInvRates.length = cfg.folds.length ∧
    cfg.queries.length = cfg.folds.length ∧ ℓ < cfg.folds.length

/-! ## The budget -/

/-- The alphas before level `ℓ`. Every cut states `|alphas|` through it: `aBefore ℓ` at C2, plus `j` in the rounds,
plus `f` after them, so a cut's budget in `X.logN - |al|` is `vsoP`'s in `muOf`. -/
def aBefore (cfg : Model.WhirConfigRust) (ℓ : Nat) : Nat := (cfg.folds.take ℓ).sum

/-- `μ` at level `ℓ`: the variables left after its rounds. -/
def muOf (logN : Nat) (cfg : Model.WhirConfigRust) (ℓ : Nat) : Nat := logN - (aBefore cfg ℓ + foldOf cfg ℓ)

/-- The earlier levels' `(μ, q)`. -/
def prevOf (logN : Nat) (cfg : Model.WhirConfigRust) (ℓ : Nat) : List (Nat × Nat) :=
  (List.range ℓ).map fun k => (muOf logN cfg k, cfg.queries.getD k 0)

/-- **Level `ℓ`'s term of `vsoP`** (`levelsP`'s summand). -/
def levelP (logN : Nat) (cfg : Model.WhirConfigRust) (cs : List (Model.StackWeightRust × E)) (ℓ : Nat) : Nat :=
  if ℓ = cfg.folds.length - 1 then
    finalP cs ℓ (foldOf cfg ℓ) (muOf logN cfg ℓ) (cfg.queries.getD ℓ 0) (aBefore cfg ℓ + foldOf cfg ℓ)
      (prevOf logN cfg ℓ)
  else nonFinalP ℓ (foldOf cfg ℓ) (muOf logN cfg ℓ) (cfg.queries.getD ℓ 0)

/-- **`vsoP`'s terms before the levels but the growth**: `values`, `scales`, `derive_config`. -/
def baseP (n : Nat) : Nat := allocP (GenF.Layouts.E.byteSize * n) + powersP n + 256

/-- **The growth spent so far**: `alphas`' buffers to `na` alphas and `glued`'s to `ng` claims. `Lv` adds it to a
cut's `δ` for the cut's own `|alphas|` and `|glued|`, so each push charges exactly its buffer; `vsoP`'s growth
constants bound it (`|alphas| ≤ Σ folds`, `|glued| ≤ 2 (L - 1)`, both growths monotone). -/
def grownP (na ng : Nat) : Nat := collectP na + growGluedP ng

/-- **The budget at level `ℓ`'s head** but the growth: `baseP` and the earlier levels' terms. -/
def prefixP (logN : Nat) (cfg : Model.WhirConfigRust) (cs : List (Model.StackWeightRust × E)) (ℓ : Nat) : Nat :=
  baseP cs.length + ((List.range ℓ).map (levelP logN cfg cs)).sum

/-! ## The frame -/

/-- **The frame** after the prologue: `sp`, the thirteen saved registers; the memory outside the entry's write set
kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0x378) = X.regs .x1 ∧ M.getMem (X.at_ 0x370) = X.regs .x8 ∧
    M.getMem (X.at_ 0x368) = X.regs .x9 ∧ M.getMem (X.at_ 0x360) = X.regs .x18 ∧
    M.getMem (X.at_ 0x358) = X.regs .x19 ∧ M.getMem (X.at_ 0x350) = X.regs .x20 ∧
    M.getMem (X.at_ 0x348) = X.regs .x21 ∧ M.getMem (X.at_ 0x340) = X.regs .x22 ∧
    M.getMem (X.at_ 0x338) = X.regs .x23 ∧ M.getMem (X.at_ 0x330) = X.regs .x24 ∧
    M.getMem (X.at_ 0x328) = X.regs .x25 ∧ M.getMem (X.at_ 0x320) = X.regs .x26 ∧
    M.getMem (X.at_ 0x318) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The arguments' first slots** (labels 0 to 23): `a1`, `a2`, `a5`, `16 a5`. -/
def ArgsE (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0xe0) = X.regs .x11 ∧ M.getMem (X.at_ 0xf8) = X.regs .x12 ∧
    M.getMem (X.at_ 0x110) = X.regs .x15 ∧ M.getMem (X.at_ 0xf0) = BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.n)

/-- **The arguments' slots**: `ArgsE`, then (labels 144, 145) the allocator's static and `a0`. -/
def Args (X : Ctx) (M : MachineState) : Prop :=
  ArgsE X M ∧ M.getMem (X.at_ 0x100) = X.regs .x10 ∧ M.getMem (X.at_ 0x120) = BitVec.ofNat 64 X.env.alloc.heap

/-- **`values`** (labels 24 to 50): the buffer at the pointer in `0x108` (capacity `n` in `0x110`), owning `bV`
(`Chain.blkG`'s block), holding the claims' values. -/
def ValsAt (X : Ctx) (M : MachineState) (bV : List Hole) : Prop :=
  BufH (M.getMem (X.at_ 0x108)) (GenF.Layouts.E.byteSize * X.n) bV ∧
    (M.getMem (X.at_ 0x108)).toNat + GenF.Layouts.E.byteSize * X.n < 2 ^ 64 ∧
    EListAtH M (M.getMem (X.at_ 0x108)) (X.cs.map fun c => Model.limbs c.2)

/-- **`scales`** at `0x1f0` owning `bS`, and closure 1's environment `(claims, n, &scales)` at `0x208`. -/
def ScAt (X : Ctx) (M : MachineState) (sc : List E) (bS : List Hole) : Prop :=
  EVecAtH M (X.at_ 0x1f0) (sc.map Model.limbs) bS ∧ M.getMem (X.at_ 0x208) = X.regs .x14 ∧
    M.getMem (X.at_ 0x210) = X.regs .x15 ∧ M.getMem (X.at_ 0x218) = X.at_ 0x1f0

/-- **A buffer of `cap` elements of `sz` bytes at `ptr`** owning `bs`, holding `xs` by `ElemAt` (a `Vec` whose header
the frame keeps in slots of its own). -/
def BodyAtH {α : Type} (sz : Nat) (ElemAt : MachineState → Word → α → Prop) (M : MachineState) (cap : Nat)
    (ptr : Word) (xs : List α) (bs : List Hole) : Prop :=
  xs.length ≤ cap ∧ cap < 2 ^ 64 ∧ ptr.toNat + sz * cap < 2 ^ 64 ∧ BufH ptr (sz * cap) bs ∧
    ∀ k (h : k < xs.length), ElemAt M (ptr + BitVec.ofNat 64 (sz * k)) xs[k]

/-- **A `Vec` whose capacity, pointer and (optionally) length are the slots `c`, `p`, `l`**. -/
def SlotsVecH {α : Type} (sz : Nat) (ElemAt : MachineState → Word → α → Prop) (X : Ctx) (M : MachineState)
    (c p : Nat) (l : Option Nat) (xs : List α) (bs : List Hole) : Prop :=
  ∃ cap, M.getMem (X.at_ c) = BitVec.ofNat 64 cap ∧
    (l.elim True fun l => M.getMem (X.at_ l) = BitVec.ofNat 64 xs.length) ∧
    BodyAtH sz ElemAt M cap (M.getMem (X.at_ p)) xs bs

/-- A `usize` element. -/
def UsizeAt (M : MachineState) (a : Word) (k : Nat) : Prop := k < 2 ^ 64 ∧ M.getMem a = BitVec.ofNat 64 k

/-- **The config** (labels 97 to 146), its fields copied to the frame: `log_inv_rates` (capacity `0xa0`, pointer
`0xd8`) owning `bR`, `folds` (`0xd0`, `0xb8`, length `0xb0`) owning `bF`, `queries`' pointer `0x98` (static data);
`min |log_inv_rates| |folds|` in `0x88` (the zip's length, labels 116 to 122), `|folds| - 1` in `0x60`, `|queries|`
in `0x258` and `|queries| + 1` in `0x90`. -/
def CfAt (X : Ctx) (M : MachineState) (cfg : Model.WhirConfigRust) (bR bF : List Hole) : Prop :=
  SlotsVecH 8 UsizeAt X M 0xa0 0xd8 none cfg.logInvRates bR ∧
    SlotsVecH 8 UsizeAt X M 0xd0 0xb8 (some 0xb0) cfg.folds bF ∧
    (∀ k (h : k < cfg.queries.length),
      (M.getMem (X.at_ 0x98) + BitVec.ofNat 64 (8 * k), BitVec.ofNat 64 cfg.queries[k]) ∈ X.env.data) ∧
    M.getMem (X.at_ 0x88) = BitVec.ofNat 64 (min cfg.logInvRates.length cfg.folds.length) ∧
    M.getMem (X.at_ 0x60) = BitVec.ofNat 64 (cfg.folds.length - 1) ∧
    M.getMem (X.at_ 0x258) = BitVec.ofNat 64 cfg.queries.length ∧
    M.getMem (X.at_ 0x90) = BitVec.ofNat 64 (cfg.queries.length + 1)

/-- **The slots a level's set-up writes** (labels 171 to 177; at level 0's head not yet): `0x7ff..f8` in `0x78`,
`|queries|` in `0x80`, `ℓ + 1` in `0xc0` (`0xc0` holds `ℓ` at the head of `ℓ ≥ 1`, written by the level before). -/
def Cf1 (X : Ctx) (M : MachineState) (cfg : Model.WhirConfigRust) (c0 : Nat) : Prop :=
  M.getMem (X.at_ 0x78) = 0x7ffffffffffffff8#64 ∧ M.getMem (X.at_ 0x80) = BitVec.ofNat 64 cfg.queries.length ∧
    M.getMem (X.at_ 0xc0) = BitVec.ofNat 64 c0

/-- **A `GluedClaim`** at `a` owning `bs`: its weight (`GluedWeightAtH`), `scalar`, `fold_start`. -/
def GluedClaimAtH (M : MachineState) (a : Word) (g : Model.GluedClaimRust) (bs : List Hole) : Prop :=
  GluedWeightAtH M (a + BitVec.ofNat 64 GenF.Layouts.GluedClaim.weight) g.weight bs ∧
    EAtH M (a + BitVec.ofNat 64 GenF.Layouts.GluedClaim.scalar) (Model.limbs g.scalar) ∧ g.foldStart < 2 ^ 64 ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.GluedClaim.fold_start) = BitVec.ofNat 64 g.foldStart

/-- **The level's locals** but the claim: `ℓ` in `0xe8`, `alphas` at `0x260` owning `bA`, `glued` at `0x278` owning
`bG` (its buffer, then every claim's vectors), each capacity the one its pushes from empty reach (`collectCap`: `0`,
then `4`, doubling; `alphas`' that of `|alphas| + ga`, `ga = 1` between its `grow_one` and the push it makes room
for), the current root's 32 bytes at `a1`. -/
def LcAt (X : Ctx) (M : MachineState) (ℓ : Nat) (alphas : List E) (glued : List Model.GluedClaimRust)
    (root : List (BitVec 8)) (bA bG : List Hole) (ga : Nat := 0) : Prop :=
  M.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ ∧ EVecAtH M (X.at_ 0x260) (alphas.map Model.limbs) bA ∧
    M.getMem (X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap (alphas.length + ga)) ∧
    VecAtH GenF.Layouts.GluedClaim.byteSize GluedClaimAtH M (X.at_ 0x278) glued bG ∧
    M.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap glued.length) ∧
    DigestAtH M (X.regs .x11) root

/-- A `FoldRound`: `alpha`, `beta`. -/
def FoldRoundAtH (M : MachineState) (a : Word) (r : FoldRound) : Prop :=
  EAtH M (a + BitVec.ofNat 64 GenF.Layouts.FoldRound.alpha) (Model.limbs r.alpha) ∧
    EAtH M (a + BitVec.ofNat 64 GenF.Layouts.FoldRound.beta) (Model.limbs r.beta)

/-- **`rounds`** at `0x290` (capacity `f`) owning `bRd`. -/
def RdAt (X : Ctx) (M : MachineState) (f : Nat) (rounds : List FoldRound) (bRd : List Hole) : Prop :=
  PVecAtH GenF.Layouts.FoldRound.byteSize FoldRoundAtH M (X.at_ 0x290) rounds bRd ∧
    M.getMem (X.at_ 0x290) = BitVec.ofNat 64 f

/-- **The ghost allocator** with the function's blocks `own` (fresh) and the caller's in use, the top at most
`τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (own : List Hole) (δ : Nat) : Prop :=
  ∃ h lv, AllocAt X.env.alloc M h lv ∧ lv.Perm (own ++ X.live) ∧ (∀ b ∈ own, b ∉ X.live) ∧
    h.list.hi ≤ X.τ + δ

/-- **The transcript at `t'`**, owning the entry's proof blocks, its proof where it was. -/
def Tr (X : Ctx) (M : MachineState) (t' : Model.TState) : Prop :=
  TranscriptAtH X.env M (X.regs .x10) t' X.bs ∧ proofAddr M (X.regs .x10) = proofAddr X.m (X.regs .x10)

/-- **What every cut from C2 on keeps** (the map's `VFr`): the frame, the arguments, `values`, `scales`, the config,
the claims' header and buffers outside the write set (`FrameW`), and `x23`, `x24`, `x25` (the allocator's static,
`-1`, the transcript) where `regs` says so. -/
def VFr (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (r : Reg → Word) (M : MachineState)
    (bV bS bR bF : List Hole) : Prop :=
  Fr X r M ∧ Args X M ∧ ValsAt X M bV ∧ ScAt X M sc bS ∧ CfAt X M cfg bR bF

/-- `x23`, `x24`, `x25`: the allocator's static, `-1`, the transcript (labels 147 to 620). -/
def Kp (X : Ctx) (r : Reg → Word) : Prop :=
  r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x24 = 0xffffffffffffffff#64 ∧ r .x25 = X.regs .x10

/-- A claim in two registers. -/
def EReg (r : Reg → Word) (lo hi : Reg) (e : E) : Prop := r lo = (Model.limbs e).1 ∧ r hi = (Model.limbs e).2

/-- A claim in two slots. -/
def ESl (X : Ctx) (M : MachineState) (lo hi : Nat) (e : E) : Prop :=
  M.getMem (X.at_ lo) = (Model.limbs e).1 ∧ M.getMem (X.at_ hi) = (Model.limbs e).2

/-- **A word's place**: a frame slot or a register. -/
inductive Pl
  | sl (o : Nat)
  | rg (q : Reg)

/-- The word at a place. -/
def Pl.get (X : Ctx) (r : Reg → Word) (M : MachineState) : Pl → Word
  | .sl o => M.getMem (X.at_ o)
  | .rg q => r q

/-- **A carry-less product `v` at a pair of places**, low half first. -/
def ClAt (X : Ctx) (r : Reg → Word) (M : MachineState) (p : Pl × Pl) (v : BitVec 128) : Prop :=
  p.1.get X r M = v.setWidth 64 ∧ p.2.get X r M = (v >>> 64).setWidth 64

/-- **The Karatsuba pieces of `a * b`, unreduced**: `clmul` of the low limbs at `p0`, of the high limbs at `p1`, of
the limbs' sums at `p2`. -/
def KaraAt (X : Ctx) (r : Reg → Word) (M : MachineState) (a b : E) (p0 p1 p2 : Pl × Pl) : Prop :=
  ClAt X r M p0 (Model.clmul (Model.limbs a).1 (Model.limbs b).1) ∧
    ClAt X r M p1 (Model.clmul (Model.limbs a).2 (Model.limbs b).2) ∧
    ClAt X r M p2 (Model.clmul ((Model.limbs a).1 ^^^ (Model.limbs a).2) ((Model.limbs b).1 ^^^ (Model.limbs b).2))

/-- **`0x178` copies the rounds' pointer** (outside a round's body). -/
def RpAt (X : Ctx) (M : MachineState) : Prop := M.getMem (X.at_ 0x178) = M.getMem (X.at_ 0x298)

/-- **The subspace's inverses' copy** (labels 620 on): their pointer and capacity in `0x130`, `0x138`, eight times the
capacity (the size their drop frees) in `0x40`. -/
def JAt (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x130) = M.getMem (X.at_ 0x240) ∧ M.getMem (X.at_ 0x138) = M.getMem (X.at_ 0x238) ∧
    M.getMem (X.at_ 0x40) = 8#64 * M.getMem (X.at_ 0x138)

/-- **The level's counts after its rounds**: `|al|` in `0x170`, `f` in `0x1d8` where given, `8 (μ + 1)` in `0x40`,
`μ` in `0x160`. -/
def LvlAt (X : Ctx) (M : MachineState) (al : List E) (f : Option Nat) (mu : Nat) : Prop :=
  M.getMem (X.at_ 0x170) = BitVec.ofNat 64 al.length ∧
    f.elim True (fun f => M.getMem (X.at_ 0x1d8) = BitVec.ofNat 64 f) ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 (8 * (mu + 1)) ∧ M.getMem (X.at_ 0x160) = BitVec.ofNat 64 mu

/-! ## C0 -/

/-- **C0, the entry** (label 0): the contract's `Pre`, the entry's registers and memory. -/
def C0At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r = X.regs ∧ M = X.m ∧ VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m ∧
    (∃ h, AllocAt X.env.alloc X.m h X.live ∧ h.list.hi ≤ X.τ)

/-! ## A level's head and its rounds -/

/-- **A glued claim fits** at level `ℓ` with `alphas`: its `fold_start` at most `|alphas|` (so `&point[fold_start..]`
at labels 1905, 1906 is in bounds), and a `Queries` weight is an earlier non-final level `k`'s (`k ≤ ℓ`): its
`message_log` that level's `μ` (`muOf`) and its queries that level's count, so its evaluation's peak is a term of
`vsoP`'s `prevOf` sum. -/
def GluedFits (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (alphas : List E) (g : Model.GluedClaimRust) : Prop :=
  g.foldStart ≤ alphas.length ∧ ∀ ml qs qw, g.weight = .queries ml qs qw →
    ∃ k, k < ℓ + 1 ∧ k + 1 < cfg.folds.length ∧ ml = muOf X.logN cfg k ∧ qs.length = cfg.queries.getD k 0

/-- **What every cut of level `ℓ` keeps**: `VFr`, the config's shape, every glued claim fitting (`GluedFits`), the
level's locals, `Cf1` (unless at level
0's head), the blocks `own` (the function's: `values`, `scales`, the config's, `alphas`', `glued`'s and the level's
`more`) in use and the top at most `τ + δ + grownP (|alphas| + ga) |glued|`, the transcript at `t'`. `ga` is `1`
only at C3c, after `alphas`' `grow_one` (label 588, A5's) and before the push. -/
def Lv (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (alphas : List E)
    (glued : List Model.GluedClaimRust) (root : List (BitVec 8)) (more : List Hole) (δ : Nat) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) (ga : Nat := 0) : Prop :=
  LvOk X cfg ℓ ∧ (∀ g ∈ glued, GluedFits X cfg ℓ alphas g) ∧
    ∃ bV bS bR bF bA bG, VFr X cfg sc r M bV bS bR bF ∧ LcAt X M ℓ alphas glued root bA bG ga ∧
    Hp X M (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more) (δ + grownP (alphas.length + ga) glued.length) ∧ Tr X M t'

/-- **C2, level `ℓ`'s head** (label 147): the locals `s`, the claim in `x22`, `x20`; `x27 = f`, `x16 = r`,
`x10 = ℓ + 1`, `x13 = 32 f`, `x14 = L`, `x9 = 0x7ff..f8`; the rest `levelRest ℓ s` from `t'`. -/
def C2At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Lv X cfg sc ℓ s.alphas s.glued s.currentRoot [] (prefixP X.logN cfg X.cs ℓ) t' r M ∧
    (ℓ = 0 ∨ Cf1 X M cfg ℓ) ∧ Kp X r ∧ EReg r .x22 .x20 s.claim ∧
    r .x27 = BitVec.ofNat 64 (foldOf cfg ℓ) ∧ r .x16 = BitVec.ofNat 64 (rateOf cfg ℓ) ∧
    r .x10 = BitVec.ofNat 64 (ℓ + 1) ∧ r .x13 = BitVec.ofNat 64 (GenF.Layouts.FoldRound.byteSize * foldOf cfg ℓ) ∧
    r .x14 = BitVec.ofNat 64 cfg.folds.length ∧ r .x9 = 0x7ffffffffffffff8#64 ∧ s.alphas.length = aBefore cfg ℓ ∧
    s.glued.length = 2 * ℓ ∧
    Rest X (levelRest X cfg sc ℓ s) t' ∧ PRest X (levelFail X cfg sc ℓ s) t'

/-- The level's rest after its first `j` rounds, from `(c, al)` with the rounds `rs` done. -/
def roundsRestOf (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat)
    (c : E) (al : List E) (rs : List FoldRound) : Model.TM Unit :=
  roundsRest X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) (rateOf cfg ℓ) ((pairsOf cfg).drop (ℓ + 1)) s
    (foldOf cfg ℓ - j) c al rs

/-- `roundsRestOf`'s panic. -/
def roundsFailOf (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat)
    (c : E) (al : List E) (rs : List FoldRound) : Model.TState → Prop :=
  roundsFail X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) (rateOf cfg ℓ) (nextOf X cfg sc ℓ) s
    (foldOf cfg ℓ - j) c al rs

/-- **The rounds' frame** at level `ℓ` (labels 171 to 177): `Cf1`, `r` in `0xa8`, `f` in `0xc8`, the cached
`|alphas|` in `0x170`. -/
def RF (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (M : MachineState) : Prop :=
  Cf1 X M cfg (ℓ + 1) ∧ M.getMem (X.at_ 0xa8) = BitVec.ofNat 64 (rateOf cfg ℓ) ∧
    M.getMem (X.at_ 0xc8) = BitVec.ofNat 64 (foldOf cfg ℓ)

/-- The budget of round `j`'s head: `prefixP`, `rounds`' buffer, `j` tables. -/
def roundP (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ j : Nat) : Nat :=
  prefixP X.logN cfg X.cs ℓ + allocP (GenF.Layouts.FoldRound.byteSize * foldOf cfg ℓ) + j * collectP 4

/-- **C3 `FR j`, round `j`'s head** (label 304): `j < f` rounds done from the level's head `s`, giving
`(c, s.alphas ++ as_j, rs)` (`alphas` at `0x260`, `rounds` at `0x290` of length `j`), the claim in `x22`, `x20`,
`x27 = f - j`; the rest `roundsRestOf j`. -/
def C3At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  j < foldOf cfg ℓ ∧ (∃ bRd, Lv X cfg sc ℓ al s.glued s.currentRoot bRd (roundP X cfg ℓ j) t' r M ∧
    RdAt X M (foldOf cfg ℓ) rs bRd) ∧ rs.length = j ∧ RF X cfg ℓ M ∧ Kp X r ∧ EReg r .x22 .x20 c ∧
    r .x27 = BitVec.ofNat 64 (foldOf cfg ℓ - j) ∧ RpAt X M ∧ al.length = aBefore cfg ℓ + j ∧
    s.glued.length = 2 * ℓ ∧ Rest X (roundsRestOf X cfg sc ℓ s j c al rs) t' ∧
    PRest X (roundsFailOf X cfg sc ℓ s j c al rs) t'

/-- **A round's values** (labels 304 to 367): `table = [u0, w, c0, c1]`, `alpha`, `beta`, and the claim folded. -/
def roundClaim (c : E) (table : List E) (alpha beta : E) : E :=
  table.getD 0 0 + beta * table.getD 2 0 +
    alpha * (table.getD 0 0 + c + alpha * table.getD 1 0 + beta * (table.getD 2 0 + table.getD 3 0))

/-- **What C3a, C3b and C3c keep**: round `j`'s table read (owning `bT`, at `0x118`), `alpha` and `beta` sampled,
the claim `c` in `0x1d0`, `0x1c8`, `u0` in `0x1e0`, `0x1e8`, `c1`'s high limb in `0x178`, `f - j` in `0x1b8`, the rest
the next round's with `alpha` pushed and the round done (the claim's formula is pure). -/
def RoundIn (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (table : List E) (alpha beta : E) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) (ga : Nat := 0) : Prop :=
  j < foldOf cfg ℓ ∧ table.length = 4 ∧
    (∃ bRd bT, Lv X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bT) (roundP X cfg ℓ (j + 1)) t' r M ga ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧
      SlotsVecH GenF.Layouts.E.byteSize (fun M a e => EAtH M a (Model.limbs e)) X M 0x1c0 0x118 none table bT) ∧
    rs.length = j ∧ RF X cfg ℓ M ∧ ESl X M 0x1d0 0x1c8 c ∧ ESl X M 0x1e0 0x1e8 (table.getD 0 0) ∧
    M.getMem (X.at_ 0x178) = (Model.limbs (table.getD 3 0)).2 ∧
    M.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 (foldOf cfg ℓ - j) ∧ al.length = aBefore cfg ℓ + j ∧
    s.glued.length = 2 * ℓ ∧
    Rest X (roundsRestOf X cfg sc ℓ s (j + 1) (roundClaim c table alpha beta) (al ++ [alpha])
      (rs ++ [⟨alpha, beta⟩])) t' ∧
    PRest X (roundsFailOf X cfg sc ℓ s (j + 1) (roundClaim c table alpha beta) (al ++ [alpha])
      (rs ++ [⟨alpha, beta⟩])) t'

/-- **C3a** (label 368): `RoundIn`, `alpha` in `x8`, `x27`, `beta` in `x23`, `x9`, the table's `w` in `x19`, `x21`
and `c0` in `x26`, `x18`, `c1`'s low limb in `0x190`. -/
def C3aAt (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (table : List E) (alpha beta : E) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  RoundIn X cfg sc ℓ s j c al rs table alpha beta t' r M ∧ EReg r .x8 .x27 alpha ∧ EReg r .x23 .x9 beta ∧
    EReg r .x19 .x21 (table.getD 1 0) ∧ EReg r .x26 .x18 (table.getD 2 0) ∧
    M.getMem (X.at_ 0x190) = (Model.limbs (table.getD 3 0)).1 ∧ r .x24 = 0xffffffffffffffff#64 ∧
    r .x25 = X.regs .x10

/-- The round's inner sum `u0 + c + alpha w + beta (c0 + c1)`, which `alpha` multiplies in `roundClaim`. -/
def innerOf (c : E) (table : List E) (alpha beta : E) : E :=
  table.getD 0 0 + c + alpha * table.getD 1 0 + beta * (table.getD 2 0 + table.getD 3 0)

/-- **`beta * c0`'s Karatsuba pieces** (labels 386 to 302 of the next round's reduction): `0x188`, `0x1b0`; `0x1a0`,
`0x1a8`; `0x198`, `0x180`. -/
def BetaC0At (X : Ctx) (r : Reg → Word) (M : MachineState) (table : List E) (beta : E) : Prop :=
  KaraAt X r M beta (table.getD 2 0) (.sl 0x188, .sl 0x1b0) (.sl 0x1a0, .sl 0x1a8) (.sl 0x198, .sl 0x180)

/-- **C3b** (label 525): `RoundIn`, `alpha` in `x24`, `x27` (its limbs' sum in `0x170`), `beta`'s high limb in `x23`
(low in `0x190`), the inner sum in `x19`, `x20`, `beta * c0`'s pieces. -/
def C3bAt (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (table : List E) (alpha beta : E) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  RoundIn X cfg sc ℓ s j c al rs table alpha beta t' r M ∧ EReg r .x24 .x27 alpha ∧
    M.getMem (X.at_ 0x170) = (Model.limbs alpha).1 ^^^ (Model.limbs alpha).2 ∧ r .x23 = (Model.limbs beta).2 ∧
    M.getMem (X.at_ 0x190) = (Model.limbs beta).1 ∧ EReg r .x19 .x20 (innerOf c table alpha beta) ∧
    BetaC0At X r M table beta

/-- **C3c** (label 546): `RoundIn` with room made for the push (`ga = 1`: reached from 545 directly or through
`grow_one` at 588), `alpha` in `x24`, `x27`, `beta`'s high limb in `x23` (low in `0x190`), `|al|` in
`x8` (`alphas`' length before the push), `alpha` times the inner sum's pieces in `x9`, `x18`; `x21`, `x26`; `x20`,
`x19`, `beta * c0`'s pieces. -/
def C3cAt (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (j : Nat) (c : E)
    (al : List E) (rs : List FoldRound) (table : List E) (alpha beta : E) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  RoundIn X cfg sc ℓ s j c al rs table alpha beta t' r M 1 ∧ EReg r .x24 .x27 alpha ∧
    r .x23 = (Model.limbs beta).2 ∧ M.getMem (X.at_ 0x190) = (Model.limbs beta).1 ∧
    r .x8 = BitVec.ofNat 64 al.length ∧
    KaraAt X r M alpha (innerOf c table alpha beta) (.rg .x9, .rg .x18) (.rg .x21, .rg .x26) (.rg .x20, .rg .x19) ∧
    BetaC0At X r M table beta

/-! ## After the rounds -/

/-- The level's rest after its rounds, from `(c, al, rs)`. -/
def afterRoundsOf (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) : Model.TM Unit :=
  afterRounds X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) (rateOf cfg ℓ) ((pairsOf cfg).drop (ℓ + 1)) s c al rs

/-- `afterRoundsOf`'s panic. -/
def afterRoundsFailOf (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) : Model.TState → Prop :=
  afterRoundsFail X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) (rateOf cfg ℓ) (nextOf X cfg sc ℓ) s c al rs

/-- **C4, the rounds' exit** (label 181): `f` rounds done, `(c, al, rs)`, the claim in `x22`, `x20` and `0x1d0`,
`0x1c8`, `|al|` in `0x170`, `f` in `0x1d8`, `x27 = 0`, `RpAt`; the rest `afterRoundsOf`. -/
def C4At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  (∃ bRd, Lv X cfg sc ℓ al s.glued s.currentRoot bRd (roundP X cfg ℓ (foldOf cfg ℓ)) t' r M ∧
    RdAt X M (foldOf cfg ℓ) rs bRd) ∧ rs.length = foldOf cfg ℓ ∧ RF X cfg ℓ M ∧ Kp X r ∧ EReg r .x22 .x20 c ∧
    M.getMem (X.at_ 0x170) = BitVec.ofNat 64 al.length ∧ M.getMem (X.at_ 0x1d8) = BitVec.ofNat 64 (foldOf cfg ℓ) ∧
    r .x27 = 0#64 ∧ RpAt X M ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ ∧
    Rest X (afterRoundsOf X cfg sc ℓ s c al rs) t' ∧
    PRest X (afterRoundsFailOf X cfg sc ℓ s c al rs) t'

/-- `μ`, `block_length` and `leaf_words` of a level after its rounds. -/
def blOf (logN rate : Nat) (al : List E) : Word := 1#64 <<< ((logN - al.length + rate) % 64)

/-- **What C5 and C11 keep**: the level after its rounds, `Subspace::new(μ) = some sub` at `0x220` owning `bSub`;
`μ` in `x9` and `0x160`, `8 (μ + 1)` in `0x40`, `block_length` in `x20`, `leaf_words` in `x18`, the rounds' pointer
in `x21`, the claim in `0x1d0`, `0x1c8` and its low limb in `x22`; `RpAt`, `JAt`, `LvlAt`. -/
def Sub (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Model.SubspaceRust.new (X.logN - al.length) = some sub ∧
    (∃ bRd bSub, Lv X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub)
      (prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length)) t' r M ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub) ∧
    rs.length = foldOf cfg ℓ ∧ RF X cfg ℓ M ∧ Kp X r ∧ ESl X M 0x1d0 0x1c8 c ∧ r .x22 = (Model.limbs c).1 ∧
    r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧ M.getMem (X.at_ 0x160) = BitVec.ofNat 64 (X.logN - al.length) ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 (8 * (X.logN - al.length + 1)) ∧
    r .x20 = blOf X.logN (rateOf cfg ℓ) al ∧
    r .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ)) ∧ r .x21 = M.getMem (X.at_ 0x298) ∧ RpAt X M ∧ JAt X M ∧
    LvlAt X M al (some (foldOf cfg ℓ)) (X.logN - al.length) ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧
    s.glued.length = 2 * ℓ

/-- **C5, a non-final level after `Subspace::new`** (label 620): `Sub`, `ℓ ≠ L - 1`; the rest `nonFinalBody`. -/
def C5At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Sub X cfg sc ℓ s c al rs sub t' r M ∧ ℓ ≠ cfg.folds.length - 1 ∧
    Rest X (nonFinalBody X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) ((pairsOf cfg).drop (ℓ + 1)) s c al rs
      (X.logN - al.length) sub (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))) t' ∧
    PRest X (nonFinalBodyFail (nextOf X cfg sc ℓ) cfg ℓ (foldOf cfg ℓ) s c al rs (X.logN - al.length) sub
      (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))) t'

/-- **C11, the final level after `Subspace::new`** (label 1466): `Sub`, `ℓ = L - 1`, `f` in `x12`; the rest
`finalBody`. -/
def C11At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (t' : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Sub X cfg sc ℓ s c al rs sub t' r M ∧ ℓ = cfg.folds.length - 1 ∧ r .x12 = BitVec.ofNat 64 (foldOf cfg ℓ) ∧
    Rest X (finalBody cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) s c al rs (X.logN - al.length) sub
      (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))) t' ∧
    PRest X (finalBodyFail cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) s c al rs (X.logN - al.length) sub
      (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))) t'

/-! ## A non-final level's reads and its batched queries -/

/-- **A non-final level's reads** (`nonFinalBody` from `commit` to `merkle`). -/
structure Reads where
  nextRoot : List (BitVec 8)
  high : List E
  oodPoint : List E
  oodValue : E
  queries : List (BitVec 64)
  lambda : E
  words : List (List (BitVec 64))

/-- The query weights: `powers(lambda, |queries|)`. -/
def Reads.qw (R : Reads) : List E := (Model.powersM (Model.limbs R.lambda) R.queries.length).map Model.ofLimbsW

/-- `E` as a `Vec` element. -/
def EEl (M : MachineState) (a : Word) (e : E) : Prop := EAtH M a (Model.limbs e)

/-- A `u64` element. -/
def WEl (M : MachineState) (a : Word) (w : Word) : Prop := M.getMem a = w

/-- **`next_root`'s 32 bytes as four words in the frame**, `0x48`, `0x50`, `0x58`, `0x30`, 8 bytes each. -/
def RootWordsAt (X : Ctx) (M : MachineState) (root : List (BitVec 8)) : Prop :=
  root.length = GenF.Layouts.Digest.byteSize ∧ BytesAt M (X.at_ 0x48) (root.take 8) ∧
    BytesAt M (X.at_ 0x50) ((root.drop 8).take 8) ∧ BytesAt M (X.at_ 0x58) ((root.drop 16).take 8) ∧
    BytesAt M (X.at_ 0x30) (root.drop 24)

/-- **The reads in the frame** (labels 620 to 733), owning `bH` (halves), `bHi` (high), `bO` (the OOD point), `bQ`
(queries), `bW` (weights), `bWd` (words): the halves' `Vec` (capacity `0x128`, pointer `0x0`), `next_root`'s words in
`0x48`, `0x50`, `0x58`, `0x30`, `high` (`0xa8`, `0x158`, `0x150`), the OOD point (`0x70`, `0xc8`, `0x68`) and value
(`0x8`, `0x28`), `lambda` (`0x10`, `0x18`), the queries (`0x38`, `0x148`, `0x140`), the weights at `0x2e8`, the words
(`0x20`, `0x118`, each a slice into a proof block). -/
def ReadsAt (X : Ctx) (M : MachineState) (R : Reads) (bH bHi bO bQ bW bWd : List Hole) : Prop :=
  (∃ hv, hv.length = 2 ∧ SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH) ∧
    RootWordsAt X M R.nextRoot ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) R.high bHi ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) R.oodPoint bO ∧
    ESl X M 0x8 0x28 R.oodValue ∧ ESl X M 0x10 0x18 R.lambda ∧
    SlotsVecH 8 WEl X M 0x38 0x148 (some 0x140) R.queries bQ ∧
    EVecAtH M (X.at_ 0x2e8) (R.qw.map Model.limbs) bW ∧
    SlotsVecH GenF.Layouts.SliceE.byteSize (KSliceAtH X.bs) X M 0x20 0x118 none R.words bWd

/-- The budget after a non-final level's reads (C6). -/
def readsP (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) : Nat :=
  prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) + collectP 2 + collectP (foldOf cfg ℓ) +
    readOodP (X.logN - al.length) + allocP (8 * cfg.queries.getD ℓ 0) + powersP (cfg.queries.getD ℓ 0) +
    merkleP (leafWordsOf ℓ (foldOf cfg ℓ)) (cfg.queries.getD ℓ 0)

/-- **What C6 to C8 keep**: the level after its rounds and `Subspace::new`, the reads, the blocks `ex` (C7a's `what`);
the claim in `0x1d0`, `0x1c8`, `Cf1`, `RpAt`, `JAt`, `LvlAt`. -/
def NF (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (ex : List Hole) (δ : Nat)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Model.SubspaceRust.new (X.logN - al.length) = some sub ∧ ℓ ≠ cfg.folds.length - 1 ∧
    (∃ bRd bSub bH bHi bO bQ bW bWd, Lv X cfg sc ℓ al s.glued s.currentRoot
      (bRd ++ bSub ++ bH ++ bHi ++ bO ++ bQ ++ bW ++ bWd ++ ex) δ t' r M ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧
      ReadsAt X M R bH bHi bO bQ bW bWd) ∧
    rs.length = foldOf cfg ℓ ∧ Cf1 X M cfg (ℓ + 1) ∧ ESl X M 0x1d0 0x1c8 c ∧ RpAt X M ∧ JAt X M ∧
    LvlAt X M al (some (foldOf cfg ℓ)) (X.logN - al.length) ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧
    s.glued.length = 2 * ℓ ∧ R.queries.length = cfg.queries.getD ℓ 0 ∧ R.high.length = foldOf cfg ℓ ∧
    R.oodPoint.length = X.logN - al.length ∧ R.words.length = R.queries.length ∧
    ∀ w ∈ R.words, w.length = leafWordsOf ℓ (foldOf cfg ℓ)

/-- The rest of a non-final level once `batched`'s prefix `b` is known after `k` queries. -/
def batchedRest (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b : E) : Model.TM Unit := do
  let batched ← Model.TM.ofOption ((((R.queries.zip R.words).zip R.qw).drop k).foldlM
    (Model.batchedStep sub (X.logN - al.length) (Model.lanesOfRust ℓ) rs R.high) b)
  glueRest X.logN cfg (basisRust X.cs sc) ℓ ((pairsOf cfg).drop (ℓ + 1)) s c al (X.logN - al.length) R.nextRoot
    R.oodPoint R.oodValue R.queries R.lambda R.qw batched

/-- `batchedRest`'s panic: the queries' from `k` (a `none` is a panic), or `glueRest`'s. -/
def batchedRestFail (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b : E) :
    Model.TState → Prop :=
  match (((R.queries.zip R.words).zip R.qw).drop k).foldlM
      (Model.batchedStep sub (X.logN - al.length) (Model.lanesOfRust ℓ) rs R.high) b with
  | none => fun _ => True
  | some batched => glueFail (nextOf X cfg sc ℓ) s c al (X.logN - al.length) R.nextRoot R.oodPoint R.oodValue
      R.queries R.lambda R.qw batched

/-- **C6, after the reads** (label 734): `NF`, `ALLOC` in `x23`, `x28`, `-1` in `x24`, `|queries|` in `x19`,
`|words|` in `x25`, `μ` in `x9`; the rest `batchedRest 0 0`
(`afterReads`). -/
def C6At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  NF X cfg sc ℓ s c al rs sub R [] (readsP X cfg ℓ al) t' r M ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧
    r .x24 = 0xffffffffffffffff#64 ∧ r .x28 = BitVec.ofNat 64 X.env.alloc.heap ∧
    r .x19 = BitVec.ofNat 64 R.queries.length ∧ r .x25 = BitVec.ofNat 64 R.words.length ∧
    r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧
    Rest X (afterReads X.logN cfg (basisRust X.cs sc) ℓ ((pairsOf cfg).drop (ℓ + 1)) s c al rs
      (X.logN - al.length) sub R.nextRoot R.high R.oodPoint R.oodValue R.queries R.lambda R.qw R.words) t' ∧
    PRest X (afterReadsFail (nextOf X cfg sc ℓ) ℓ s c al rs (X.logN - al.length) sub R.nextRoot R.high R.oodPoint
      R.oodValue R.queries R.lambda R.qw R.words) t'

/-- **The query loop's cursors at query `k`** at the places `pq`, `pw`, `pqw`: into the queries (from `0x148`), the
opened rows (from `0x118`), the weights (from `0x2f0`). -/
def CursAt (X : Ctx) (r : Reg → Word) (M : MachineState) (k : Nat) (pq pw pqw : Pl) : Prop :=
  pq.get X r M = M.getMem (X.at_ 0x148) + BitVec.ofNat 64 (8 * k) ∧
    pw.get X r M = M.getMem (X.at_ 0x118) + BitVec.ofNat 64 (16 * k) ∧
    pqw.get X r M = M.getMem (X.at_ 0x2f0) + BitVec.ofNat 64 (16 * k)

/-- **C7 `BInv k`, the batched loop's head** (label 799): `k < |queries|` queries batched to `b` in `x8`, `x27`
(`0` at `k = 0`), `μ` in `x9`, `-1` in `x24`, `ALLOC` in `x28`, `8 (|queries| - k)` in `x23`, `16 (|queries| - k)` in
`x10`, `x12`, the cursors in `x30`, `x29`, `x7`; the rest `batchedRest k b`. -/
def C7At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b : E)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  NF X cfg sc ℓ s c al rs sub R [] (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length)) t' r M ∧
    k < R.queries.length ∧ EReg r .x8 .x27 b ∧ (k = 0 → b = 0) ∧
    r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧ r .x24 = 0xffffffffffffffff#64 ∧
    r .x28 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x23 = BitVec.ofNat 64 (8 * (R.queries.length - k)) ∧
    r .x10 = BitVec.ofNat 64 (16 * (R.queries.length - k)) ∧ r .x12 = r .x10 ∧
    CursAt X r M k (.rg .x30) (.rg .x29) (.rg .x7) ∧
    Rest X (batchedRest X cfg sc ℓ s c al rs sub R k b) t' ∧ PRest X (batchedRestFail X cfg sc ℓ s c al rs sub R k b) t'

/-- A `K` element as a word. -/
def KEl (M : MachineState) (a : Word) (x : BF64) : Prop := M.getMem a = x.toBitVec

/-- **C7a, a query's middle** (label 885): query `k`'s `subspace.at(x)` (`what`, its capacity in `0x300`) at
`x18` owning `bWh`; its `fold_row` value plus correction `v` in `x9`, `x24`, which `batchedStep` adds to `b` (in
`0x1e0`, `0x1e8`) with `lambda^k` (in `x20`, `x21`); `16 (|queries| - k)` in `0x1a8`, `0x1b0`, `8 (|queries| - k)` in
`0x1b8`, the cursors in `0x198`, `0x1a0`, `0x1c0`; the rest `batchedRest (k + 1)` from `b + lambda^k v`. -/
def C7aAt (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b v : E)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  k < R.queries.length ∧
    (∃ bWh, NF X cfg sc ℓ s c al rs sub R bWh
        (readsP X cfg ℓ al + (k + 1) * queryNFP (foldOf cfg ℓ) (X.logN - al.length)) t' r M ∧
      let what := sub.at (BF64.ofBitVec (R.queries.getD k 0))
      ∃ cw, M.getMem (X.at_ 0x300) = BitVec.ofNat 64 cw ∧ BodyAtH 8 KEl M cw (r .x18) what bWh) ∧
    Model.batchedStep sub (X.logN - al.length) (Model.lanesOfRust ℓ) rs R.high b
      ((R.queries.getD k 0, R.words.getD k []), R.qw.getD k 0) = some (b + R.qw.getD k 0 * v) ∧
    EReg r .x9 .x24 v ∧ EReg r .x20 .x21 (R.qw.getD k 0) ∧ ESl X M 0x1e0 0x1e8 b ∧
    M.getMem (X.at_ 0x1a8) = BitVec.ofNat 64 (16 * (R.queries.length - k)) ∧
    M.getMem (X.at_ 0x1b0) = M.getMem (X.at_ 0x1a8) ∧
    M.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 (8 * (R.queries.length - k)) ∧
    CursAt X r M k (.sl 0x198) (.sl 0x1a0) (.sl 0x1c0) ∧
    Rest X (batchedRest X cfg sc ℓ s c al rs sub R (k + 1) (b + R.qw.getD k 0 * v)) t' ∧
    PRest X (batchedRestFail X cfg sc ℓ s c al rs sub R (k + 1) (b + R.qw.getD k 0 * v)) t'

/-- **C8, the batched loop's exit** (label 919): `batched` in `x8`, `x27`, `μ` in `x9`, `-1` in `x24`, `ALLOC` in
`x28`; the rest `glueRest`. -/
def C8At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (b : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  NF X cfg sc ℓ s c al rs sub R [] (prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ) t' r M ∧
    EReg r .x8 .x27 b ∧ r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧ r .x24 = 0xffffffffffffffff#64 ∧
    r .x28 = BitVec.ofNat 64 X.env.alloc.heap ∧
    Rest X (glueRest X.logN cfg (basisRust X.cs sc) ℓ ((pairsOf cfg).drop (ℓ + 1)) s c al (X.logN - al.length)
      R.nextRoot R.oodPoint R.oodValue R.queries R.lambda R.qw b) t' ∧
    PRest X (glueFail (nextOf X cfg sc ℓ) s c al (X.logN - al.length) R.nextRoot R.oodPoint R.oodValue R.queries
      R.lambda R.qw b) t'

/-- **The next level's locals** after the glue: `glueRest`'s `⟨claim, alphas, glued, nextRoot⟩`. -/
def glued' (s : Model.WhirLocals) (al : List E) (mu : Nat) (R : Reads) : List Model.GluedClaimRust :=
  s.glued ++ [⟨R.lambda, al.length, .ood R.oodPoint⟩] ++ [⟨R.lambda * R.lambda, al.length, .queries mu R.queries R.qw⟩]

/-- The claim after the glue. -/
def claim' (c : E) (R : Reads) (b : E) : E := c + R.lambda * R.oodValue + R.lambda * R.lambda * b

/-- **`lambda * ood_value`'s Karatsuba pieces** (labels 976 to 1194): `0x1c0`, `0x1e8`; `x18`, `0x1e0`; `0x1d8`,
`0x1b8`. -/
def LamOodAt (X : Ctx) (r : Reg → Word) (M : MachineState) (R : Reads) : Prop :=
  KaraAt X r M R.lambda R.oodValue (.sl 0x1c0, .sl 0x1e8) (.rg .x18, .sl 0x1e0) (.sl 0x1d8, .sl 0x1b8)

/-- **`lambda^2 * batched`'s Karatsuba pieces** (labels 1072 to 1194): `0x1a8`, `0x1b0`; `x20`, `x24`; `x8`, `x27`. -/
def Lam2BAt (X : Ctx) (r : Reg → Word) (M : MachineState) (R : Reads) (b : E) : Prop :=
  KaraAt X r M (R.lambda * R.lambda) b (.sl 0x1a8, .sl 0x1b0) (.rg .x20, .rg .x24) (.rg .x8, .rg .x27)

/-- **The glue's frame** (C9, C10): `glued` is `s.glued ++ pushed`; the level's blocks less the words' (freed) and
the OOD point's (moved into `glued`), the queries' and weights' still owned where `keepQW` (C9; at C10 moved into
`glued`), the halves', `high`'s and the subspace's still in use; `Cf1`, the claim in `0x1d0`, `0x1c8`, `next_root`'s
words in `0x48`, `0x50`, `0x58`, `0x30`, `RpAt`, `JAt`, `LvlAt` (without `f`), `80 |s.glued|` in `0x1a0`, and
`|R.queries|`, which C10's `GluedFits` reads, and the OOD value in `0x8`, `0x28` and `lambda` in `0x10`, `0x18`,
which C10a reads. -/
def Gl (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E) (al : List E)
    (pushed : List Model.GluedClaimRust) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (keepQW : Bool)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bRd bSub bH bHi bQ bW, Lv X cfg sc ℓ al (s.glued ++ pushed) s.currentRoot
      (bRd ++ bSub ++ bH ++ bHi ++ (if keepQW then bQ ++ bW else []))
      (prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ) t' r M ∧
    RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧
    (∃ hv, hv.length = 2 ∧ SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH) ∧
    (∃ hi, SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) hi bHi) ∧
    (keepQW = false ∨ SlotsVecH 8 WEl X M 0x38 0x148 (some 0x140) R.queries bQ ∧
      EVecAtH M (X.at_ 0x2e8) (R.qw.map Model.limbs) bW) ∧
    Cf1 X M cfg (ℓ + 1) ∧ ESl X M 0x1d0 0x1c8 c ∧
    RootWordsAt X M R.nextRoot ∧
    RpAt X M ∧ JAt X M ∧ LvlAt X M al none (X.logN - al.length) ∧
    M.getMem (X.at_ 0x1a0) = BitVec.ofNat 64 (GenF.Layouts.GluedClaim.byteSize * s.glued.length) ∧
    al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ ∧ R.queries.length = cfg.queries.getD ℓ 0 ∧
    ESl X M 0x8 0x28 R.oodValue ∧ ESl X M 0x10 0x18 R.lambda

/-- **C9, after the OOD claim's push** (label 976): `Gl` with the OOD claim pushed, the queries and weights kept;
`lambda` in `x19`, `x21` (its limbs' sum in `x9`), the OOD value in `x20`, `x22`, `batched` in `x8`, `x27`, `|s.glued|`
in `x23` (and plus one in `x26`), `|alphas|` in `x25`, `μ` in `x11`, `LamOodAt`; the rest the next level's. -/
def C9At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (b : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Gl X cfg sc ℓ s c al [⟨R.lambda, al.length, .ood R.oodPoint⟩] rs sub R true t' r M ∧
    ℓ ≠ cfg.folds.length - 1 ∧ EReg r .x19 .x21 R.lambda ∧ EReg r .x20 .x22 R.oodValue ∧ EReg r .x8 .x27 b ∧
    r .x23 = BitVec.ofNat 64 s.glued.length ∧ r .x26 = BitVec.ofNat 64 (s.glued.length + 1) ∧
    r .x25 = BitVec.ofNat 64 al.length ∧ r .x11 = BitVec.ofNat 64 (X.logN - al.length) ∧
    r .x9 = (Model.limbs R.lambda).1 ^^^ (Model.limbs R.lambda).2 ∧ LamOodAt X r M R ∧
    Rest X (levelRest X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t' ∧
    PRest X (levelFail X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t'

/-- **C10, after the queries' claim's push** (label 1072): `Gl` with both claims pushed; the queries' count in
`x13`, `x14`, `μ` in `x11`, `|alphas|` in `x25`, `lambda^2` in `x22`, `x21`, `glued`'s pointer in `x9`,
`|s.glued| + 2` in `x19`, `Lam2BAt`, `LamOodAt`; the rest the next level's. -/
def C10At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (b : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Gl X cfg sc ℓ s c al (glued' ⟨0, [], [], []⟩ al (X.logN - al.length) R) rs sub R false t' r M ∧
    ℓ ≠ cfg.folds.length - 1 ∧ r .x13 = BitVec.ofNat 64 R.queries.length ∧ r .x14 = r .x13 ∧
    r .x11 = BitVec.ofNat 64 (X.logN - al.length) ∧ r .x25 = BitVec.ofNat 64 al.length ∧
    EReg r .x22 .x21 (R.lambda * R.lambda) ∧ r .x9 = M.getMem (X.at_ 0x280) ∧
    r .x19 = BitVec.ofNat 64 (s.glued.length + 2) ∧ Lam2BAt X r M R b ∧ LamOodAt X r M R ∧
    Rest X (levelRest X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t' ∧
    PRest X (levelFail X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t'

/-- **C10a, the next level's set-up** (label 1194): the halves, `high`, the rounds and the subspace freed, the root's
32 bytes `next_root`; `Cf1`, the claim in `0x1d0`, `0x1c8`, the OOD value in `0x8`, `0x28`, `lambda` in `0x10`,
`0x18`; `32 f` in `x11`, `μ + 1` in `x21`, `|alphas|` in `x25`, `glued`'s pointer in `x9`, `|s.glued| + 2` in `x19`,
`ALLOC` in `x23`, `80 |s.glued|` in `0x1a0`, `Lam2BAt`, `LamOodAt`; the rest the next level's. -/
def C10aAt (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (R : Reads) (b : E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Lv X cfg sc ℓ al (glued' s al (X.logN - al.length) R) R.nextRoot []
      (prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ) t' r M ∧ ℓ ≠ cfg.folds.length - 1 ∧
    Cf1 X M cfg (ℓ + 1) ∧ ESl X M 0x1d0 0x1c8 c ∧ ESl X M 0x8 0x28 R.oodValue ∧ ESl X M 0x10 0x18 R.lambda ∧
    r .x11 = BitVec.ofNat 64 (GenF.Layouts.FoldRound.byteSize * foldOf cfg ℓ) ∧
    r .x21 = BitVec.ofNat 64 (X.logN - al.length + 1) ∧ r .x25 = BitVec.ofNat 64 al.length ∧
    r .x9 = M.getMem (X.at_ 0x280) ∧ r .x19 = BitVec.ofNat 64 (s.glued.length + 2) ∧
    r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧
    M.getMem (X.at_ 0x1a0) = BitVec.ofNat 64 (GenF.Layouts.GluedClaim.byteSize * s.glued.length) ∧
    Lam2BAt X r M R b ∧ LamOodAt X r M R ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ ∧
    Rest X (levelRest X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t' ∧
    PRest X (levelFail X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩) t'

/-! ## The final level -/

/-- **The final level's reads** (`finalBody` from `folded` to `merkle`). -/
structure FReads where
  folded : List E
  queries : List (BitVec 64)
  words : List (List (BitVec 64))

/-- The budget after the final level's reads (C12). -/
def freadsP (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) : Nat :=
  prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) +
    collectP (2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ) + allocP (8 * cfg.queries.getD ℓ 0) +
    merkleP (leafWordsOf ℓ (foldOf cfg ℓ)) (cfg.queries.getD ℓ 0)

/-- **`folded`**: its buffer at `x24`, capacity in `0x128`, owning `bFo`; its length in `x8`. -/
def FoAt (X : Ctx) (r : Reg → Word) (M : MachineState) (folded : List E) (bFo : List Hole) : Prop :=
  BodyAtH GenF.Layouts.E.byteSize EEl M (M.getMem (X.at_ 0x128)).toNat (r .x24) folded bFo ∧
    r .x8 = BitVec.ofNat 64 folded.length

/-- **What C12 to C14 keep**: the final level after its rounds and `Subspace::new`; `folded` (`FoAt`), the queries
at `x26` (their capacity in `x27`), the words (capacity in `0x1e8`, pointer in `0x1c0` or at C12 and C14 in `x20`, each
a slice into a proof block) where owned, owning `bFo`, `bQ`, `bWd`; `|folded| = 2^μ + f` (`next_scalars`' count);
`RF`, the claim in `0x1d0`, `0x1c8`, `2^μ` in `0x1e0`, `RpAt`, `JAt`, `LvlAt`. -/
def FN (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (wordsOwned : Bool)
    (wp : Option Reg) (δ : Nat) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Model.SubspaceRust.new (X.logN - al.length) = some sub ∧ ℓ = cfg.folds.length - 1 ∧
    (∃ bRd bSub bFo bQ bWd, Lv X cfg sc ℓ al s.glued s.currentRoot
      (bRd ++ bSub ++ bFo ++ bQ ++ (if wordsOwned then bWd else [])) δ t' r M ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ FoAt X r M F.folded bFo ∧
      (∃ qc, r .x27 = BitVec.ofNat 64 qc ∧ BodyAtH 8 WEl M qc (r .x26) F.queries bQ) ∧
      (wordsOwned = false ∨ ∃ cap, M.getMem (X.at_ 0x1e8) = BitVec.ofNat 64 cap ∧
        BodyAtH GenF.Layouts.SliceE.byteSize (KSliceAtH X.bs) M cap
          (wp.elim (M.getMem (X.at_ 0x1c0)) r) F.words bWd)) ∧
    rs.length = foldOf cfg ℓ ∧ F.folded.length = 2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ ∧ RF X cfg ℓ M ∧
    ESl X M 0x1d0 0x1c8 c ∧
    M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)) ∧ RpAt X M ∧ JAt X M ∧
    LvlAt X M al (some (foldOf cfg ℓ)) (X.logN - al.length) ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧
    s.glued.length = 2 * ℓ ∧ F.queries.length = cfg.queries.getD ℓ 0 ∧ F.words.length = F.queries.length ∧
    ∀ w ∈ F.words, w.length = leafWordsOf ℓ (foldOf cfg ℓ)

/-- The rest of the final level after its reads. -/
def afterMerkleOf (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) : Model.TM Unit :=
  afterMerkleF cfg (basisRust X.cs sc) ℓ s.glued c al rs (X.logN - al.length) sub F.folded F.queries F.words

/-- `afterMerkleOf`'s panic. -/
def afterMerkleFailOf (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) : Model.TState → Prop :=
  afterMerkleFFail cfg (basisRust X.cs sc) ℓ s.glued c al rs (X.logN - al.length) sub F.folded F.queries F.words

/-- **C12, after the final level's reads** (label 1719): `FN` (the words' pointer in `x20`), `|queries|` in `x9`,
`|words|` in `x22`, the words' capacity (also in `0x1e8`) in `x10`, the claim's low limb in `x21`, `ALLOC` in
`x23`, the transcript in `x25`; the rest `afterMerkleF`. -/
def C12At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  FN X cfg sc ℓ s c al rs sub F true (some .x20) (freadsP X cfg ℓ al) t' r M ∧
    r .x9 = BitVec.ofNat 64 F.queries.length ∧ r .x22 = BitVec.ofNat 64 F.words.length ∧
    r .x10 = M.getMem (X.at_ 0x1e8) ∧
    r .x21 = (Model.limbs c).1 ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10 ∧
    Rest X (afterMerkleOf X cfg sc ℓ s c al rs sub F) t' ∧ PRest X (afterMerkleFailOf X cfg sc ℓ s c al rs sub F) t'

/-- **C13 `FC k`, the checks' head** (label 1736): checked (`1` in `0x1b8`), `k < |queries|` checks passed,
`16 (|queries| - k)` in `x22`, `8 (|queries| - k)` in `x21`, `ALLOC + 8` in `x9`, the cursors
into the words and the queries in `x23`, `x25`; the rest the checks from `k`, then `afterChecks`. -/
def C13At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (k : Nat) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  FN X cfg sc ℓ s c al rs sub F true none
      (freadsP X cfg ℓ al + k * queryFP (foldOf cfg ℓ) (X.logN - al.length)) t' r M ∧
    t'.checked = true ∧ k < F.queries.length ∧
    r .x22 = BitVec.ofNat 64 (16 * (F.queries.length - k)) ∧ r .x21 = BitVec.ofNat 64 (8 * (F.queries.length - k)) ∧
    r .x9 = BitVec.ofNat 64 (X.env.alloc.heap + 8) ∧ M.getMem (X.at_ 0x1b8) = 1#64 ∧
    r .x23 = M.getMem (X.at_ 0x1c0) + BitVec.ofNat 64 (16 * k) ∧ r .x25 = r .x26 + BitVec.ofNat 64 (8 * k) ∧
    Rest X (do
      Model.TM.ofOption (((F.queries.zip F.words).drop k).forM fun qr => do
        let value ← Model.foldRowRust (Model.lanesOfRust ℓ qr.2) (BF64.ofBitVec qr.1) rs
        let expected ← Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec qr.1))
        if value = expected then pure () else none)
      afterChecks cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded c) t' ∧
    PRest X (Then (Model.TM.ofOption (((F.queries.zip F.words).drop k).forM fun qr => do
        let value ← Model.foldRowRust (Model.lanesOfRust ℓ qr.2) (BF64.ofBitVec qr.1) rs
        let expected ← Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec qr.1))
        if value = expected then pure () else none))
      (fun _ => checksFail sub (Model.lanesOfRust ℓ) rs F.folded ((F.queries.zip F.words).drop k))
      fun _ => afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c) t'

/-- **C14, the checks' exit** (label 1804): checked or not (the flag in `x19`), the words freed where checked (their
pointer in `x20` either way), the claim's low limb in `x21`, `ALLOC` in
`x23`, the transcript in `x25`; the rest `afterChecks`. -/
def C14At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  FN X cfg sc ℓ s c al rs sub F (!t'.checked) (some .x20)
      (freadsP X cfg ℓ al + (cfg.queries.getD ℓ 0) * queryFP (foldOf cfg ℓ) (X.logN - al.length)) t' r M ∧
    r .x19 = (if t'.checked then 1#64 else 0#64) ∧ (t'.checked = false ∨ r .x20 = M.getMem (X.at_ 0x1c0)) ∧
    r .x21 = (Model.limbs c).1 ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10 ∧
    Rest X (afterChecks cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded c) t' ∧
    PRest X (afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c) t'

/-- The budget after closure 1 (C15). -/
def c15P (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) : Nat :=
  freadsP X cfg ℓ al + (cfg.queries.getD ℓ 0) * queryFP (foldOf cfg ℓ) (X.logN - al.length) +
    allocP (GenF.Layouts.OptionE.byteSize * (X.logN - al.length)) + sumcheckP 3 (X.logN - al.length) +
    2 * allocP (GenF.Layouts.E.byteSize * (al.length + (X.logN - al.length))) +
    closure1P (al.length + (X.logN - al.length)) X.cs

/-- **What C15 and C16 keep**: after `sumcheck` (`tail`, the claim `c'` in `0x1c8`, `0x1d8`), checked (`1` in
`0x1b8`); the level's locals with the rounds, the subspace, `folded` (`FoAt`), the queries (pointer in `0x1d0`,
their capacity in `x27`), the point `alphas ++ tail` at `0x2a8` (its pointer also in `x9`, its length in `x18`)
and `tail` (pointer in `0xc8`, length in `0x68`, capacity in `x22`) owned; `|folded| = 2^μ + f` and `|tail| = μ` (so
`&folded[..1 << μ]` at 1930 is in bounds and `multilinear_eval` at 1937 returns `Ok`); `2^μ` in `0x1e0`, `8 (μ + 1)`
in `0x40`, `RpAt`, `JAt`. -/
def Term (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (tail : List E) (c' : E) (δ : Nat)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  t'.checked = true ∧ Model.SubspaceRust.new (X.logN - al.length) = some sub ∧ ℓ = cfg.folds.length - 1 ∧
    (∃ bRd bSub bFo bQ bPt bTl qc tc,
      Lv X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bFo ++ bQ ++ bPt ++ bTl) δ t' r M ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ FoAt X r M F.folded bFo ∧
      r .x27 = BitVec.ofNat 64 qc ∧ BodyAtH 8 WEl M qc (M.getMem (X.at_ 0x1d0)) F.queries bQ ∧
      EVecAtH M (X.at_ 0x2a8) ((al ++ tail).map Model.limbs) bPt ∧
      r .x22 = BitVec.ofNat 64 tc ∧ BodyAtH GenF.Layouts.E.byteSize EEl M tc (M.getMem (X.at_ 0xc8)) tail bTl) ∧
    r .x9 = M.getMem (X.at_ 0x2b0) ∧
    r .x18 = BitVec.ofNat 64 (al ++ tail).length ∧ M.getMem (X.at_ 0x68) = BitVec.ofNat 64 tail.length ∧
    F.folded.length = 2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ ∧ tail.length = X.logN - al.length ∧
    ESl X M 0x1c8 0x1d8 c' ∧ M.getMem (X.at_ 0x1b8) = 1#64 ∧
    M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)) ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 (8 * (X.logN - al.length + 1)) ∧
    RpAt X M ∧ JAt X M ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧
    s.glued.length = 2 * ℓ

/-- **C15, after closure 1** (label 1899): `Term`, closure 1's value `w0` in `x19`, `x20`; the rest the glued claims'
sum from `w0`, then the residual. -/
def C15At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (tail : List E) (c' w0 : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Term X cfg sc ℓ s al rs sub F tail c' (c15P X cfg ℓ al) t' r M ∧ EReg r .x19 .x20 w0 ∧
    Rest X (do
      let weight ← Model.TM.ofOption (s.glued.foldlM (fun weight g => do
        let value ← g.weight.evaluate ((al ++ tail).drop g.foldStart)
        pure (weight + g.scalar * value)) w0)
      residualRest (X.logN - al.length) F.folded tail c' weight) t' ∧
    PRest X (fun _ => gluedSumFail (al ++ tail) s.glued) t'

/-- **C16, the terminal weight** (label 1929): `w` in `x19`, `x20`; the rest `residualRest`. -/
def C16At (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (tail : List E) (c' w : E) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Term X cfg sc ℓ s al rs sub F tail c'
      (c15P X cfg ℓ al + ((prevOf X.logN cfg ℓ).map fun p => subspaceP p.1 p.2).sum) t' r M ∧
    EReg r .x19 .x20 w ∧ Rest X (residualRest (X.logN - al.length) F.folded tail c' w) t' ∧ PRest X (fun _ => False) t'

/-! ## The exits -/

/-- **The result word's `Ok` side** (the soundness path): an `Ok` word only where the Model is `some`, with the
transcript at its final state. -/
def ResOk (X : Ctx) (w : Word) (M : MachineState) : Prop :=
  w = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag → ∃ t', X.run = some ((), t') ∧ Tr X M t'

/-- **The result word's `Err` side, the Model** (WFcommon rule 18: only `CompleteVerdict` needs it): another word
only where the Model is `none`. -/
def ResErr (X : Ctx) (w : Word) : Prop :=
  w ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag → X.run = none

/-- **The result word's `Err` side, the panic** (WFcommon rule 18: only `BoolVerdict` needs it): another word only
where the run does not panic. -/
def ResNoFail (X : Ctx) (w : Word) : Prop :=
  w ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag → ¬ vsoFail X.t X.d X.cs X.regs

/-- **The result word `w`, two-sided**: `ResOk`, `ResErr` and `ResNoFail`, kept apart so that a proof of the `Ok`
side never uses the `Err` side's Model facts, nor `CompleteVerdict`'s the panic's. Equivalent to `Ok` and the
transcript where the Model is `some`, another word where it is `none` and the run does not panic. -/
def Res (X : Ctx) (w : Word) (M : MachineState) : Prop := ResOk X w M ∧ ResErr X w ∧ ResNoFail X w

/-- **What the drops keep** (the pilot's `Mid` with the frame's memory as its `M0`): the saved registers, the
frame outside the write set, the blocks `rem` still to free, `x8`, `x9`, `x22` as given, `glued`'s pointer in `0x280`
and its length at most its capacity (`Chain.drop_ok`'s hypotheses), the result `w` (`Res`). No bound on the top:
from the drops on the code only frees, so no stop follows, and `VsoC`'s post (`live' = live`) needs none. -/
def Dr (X : Ctx) (rem : List Hole) (v8 v9 v22 w : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Mid X.env X.sp M X.live v8 v9 v22 rem r M ∧ Res X w M

/-- The glued drop's hypotheses (`Chain.drop_ok`): `glued`'s length at most its capacity, its size in range. -/
def GlOk (X : Ctx) (M : MachineState) : Prop :=
  (M.getMem (X.at_ 0x288)).toNat ≤ (M.getMem (X.at_ 0x278)).toNat ∧ 80 * (M.getMem (X.at_ 0x278)).toNat < 2 ^ 64

/-- **`M`** (label 1326): the result in `x22`, the rounds' pointer in `x21`; to free `Chain.blocks`. -/
def MAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ v8 w9, Dr X (blocks M X.sp (r .x21) (M.getMem (X.at_ 0x280))) v8 w9 (r .x22) (r .x22) r M ∧ GlOk X M

/-- **`D3`** (label 1571): the result in `x22`, the inverses' size in `x18`; to free the subspace's roots, `blkJ`,
`Chain.blocks`. -/
def D3At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ v8 v9, Dr X (blkS M X.sp 0x220 0x228 3 ++ (blkJ M X.sp (r .x18) ++ blocks M X.sp (r .x21) (M.getMem (X.at_ 0x280))))
    v8 v9 (r .x22) (r .x22) r M ∧ GlOk X M

/-- **`D0`** (label 1556): the result in `x9`; to free the halves' (or `folded`'s) `Vec` at `0x128`, `0x0`, then as
`D3`. -/
def D0At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ v8 v22, Dr X (blkS M X.sp 0x128 0 4 ++ (blkS M X.sp 0x220 0x228 3 ++
    (blkJ M X.sp (r .x18) ++ blocks M X.sp (r .x21) (M.getMem (X.at_ 0x280))))) v8 (r .x9) v22 (r .x9) r M ∧ GlOk X M

/-- **`D1`** (label 1561): as `D0`, the first `Vec` given by its capacity (nonzero) in `x13` and pointer in `x11`
rather than by the slots: from `D0` they are loaded from `0x128`, `0x0`, from the final level (2052) `x11` is
`folded`'s pointer while `0x0` still holds a freed level's halves. -/
def D1At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ v8 v22, Dr X (vecBlocks (r .x13) (r .x11) (r .x13 <<< 4) ++ (blkS M X.sp 0x220 0x228 3 ++
    (blkJ M X.sp (r .x18) ++ blocks M X.sp (r .x21) (M.getMem (X.at_ 0x280))))) v8 (r .x9) v22 (r .x9) r M ∧
    GlOk X M ∧ r .x13 ≠ 0#64

/-- **`D2`** (label 1569): the halves freed, the result in `x9`; to free as `D3`. -/
def D2At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ v8 v22, Dr X (blkS M X.sp 0x220 0x228 3 ++
      (blkJ M X.sp (r .x18) ++ blocks M X.sp (r .x21) (M.getMem (X.at_ 0x280))))
    v8 (r .x9) v22 (r .x9) r M ∧ GlOk X M

/-- **`XC`** (label 1427, `derive_config`'s `Err`): the result in `x9`; to free `scales` and `values`. -/
def XCAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ v8 v22, Dr X (blkS M X.sp 0x1f0 0x1f8 4 ++ blkG M X.sp) v8 (r .x9) v22 (r .x9) r M ∧
    Model.deriveConfigRust X.logN X.rate = none

/-- **`XS`** (label 1446, more than 512 claims): `values` freed but `used` not yet lowered (`AllocPend` by `16 n`,
in `x11`), the result `29` in `x9`. -/
def XSAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ ArgsE X M ∧ r .x9 = 29#64 ∧ Res X (r .x9) M ∧ 512 < X.n ∧
    r .x11 = BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.n) ∧
    r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧
    ∃ h, Rv64mc.ProofF.StackedOpening.AllocPend X.env.alloc M h X.live (GenF.Layouts.E.byteSize * X.n)

/-- **`X`** (label 1449): every block freed, the result in `x9` (`x22` holds it on every path but `XS`'s). -/
def XAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ v8 v22, Dr X [] v8 (r .x9) v22 (r .x9) r M

end Rv64mc.ProofF.Whir.StackedOpening
