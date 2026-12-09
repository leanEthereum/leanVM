/-
  LeanVM.Guest.CoreMode.Fam.RefTable

  The reference's table of chain states: its run's `KECCAK` outputs in the order of the chains (`ksRef`), the token
  word of each step, and the one table that `KeccakChainExact`, `RetokOk` and `RefTok.exact` read.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKeccak
public import LeanVM.Guest.CoreMode.Fam.RefValid
import LeanVM.Parameters.Generator

/-!
# One table of chain states

The order is the run's: its `KECCAK` steps, by index `j` in time (`kIdx`), in the order of the chains the token map
`τ` names (`ksRef`, `keccakOrder`), step `j` at position `orderPos ks j`, the order `ValidOfTok`'s rows follow
(`orderRows`).

* `chainOut ks S`: row `q` holds the output `S` of the step at position `q`; `chainRd read ks S` the free reader of
  `read` with that table, of `ks.size` rows.
* `tokWord ks j = g^(orderPos ks j + 1)`: the token word of step `j`, the word `RetokOk` puts at each cell `τ` gives
  `j`. It names `S j` on the table (`tokenOf_tokWord`), and only it when the table has at most `2^30` rows
  (`tokenOf_tokWord_eq`).
* On the reference: `Ref.chainRd` is the table `KeccakChainExact` asks for (`keccakChainExact_of_chain`,
  `keccakChainExact_of_chainFns`); on a re-tokened image a token cell holds the word naming its creator's output
  (`tokenOf_retok`), so a linked `KECCAK` exact on the table continues `S` of the step `τ` names (`prev_of_retok`),
  `RefTok.exact`'s previous state (`refPrev`).

What gives the B1 side its token words: the word of a token cell is `tokWord` of its creator, so B1's obligation
is only that its outputs are the sponge of its inputs and of the state its token word names on `chainRd`
(`KeccakChainExactFn`), not the choice of the words.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Prover.Exec (Ctx KStep kPred ChainOk keccakOrder keccakOrder_mem keccakOrder_nodup positionsOf_getD)

@[expose] public section

/-- Row `q` of the table of the chains `ks`: the output `S` of the step at position `q`. -/
def chainOut (ks : Array KStep) (S : ℕ → KeccakState) (q : ℕ) : KeccakState := S ((keccakOrder ks).getD q 0)

/-- **The free reader of `read` with the table of the chains `ks`**, outputs `S`. -/
def chainRd (read : K → Option E) (ks : Array KStep) (S : ℕ → KeccakState) : Reader :=
  ⟨read, ks.size, chainOut ks S, true⟩

/-- **The token word of step `j`** in the order of the chains `ks`: `g^(orderPos ks j + 1)`. -/
def tokWord (ks : Array KStep) (j : ℕ) : E := ofK (addressOfIndex (orderPos ks j + 1))

variable {ks : Array KStep} {S : ℕ → KeccakState} {j : ℕ}

/-- Step `j` sits at its position in the order. -/
theorem getElem?_orderPos (hc : ChainOk ks) (hj : j < ks.size) : (keccakOrder ks)[orderPos ks j]? = some j := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ((keccakOrder_mem hc).mpr hj)
  have e : orderPos ks j = i :=
    positionsOf_getD (keccakOrder_nodup hc) (fun y hy => (keccakOrder_mem hc).mp hy) hi
  rw [e]
  exact hi

/-- A step's position is a row of the table. -/
theorem orderPos_lt (hc : ChainOk ks) (hj : j < ks.size) : orderPos ks j < ks.size := by
  have h := (List.getElem?_eq_some_iff.mp (getElem?_orderPos hc hj)).1
  have hl := (LeanVM.Prover.Exec.keccakOrder_perm hc).length_eq
  rw [List.length_range] at hl
  omega

/-- The row at a step's position holds its output. -/
theorem chainOut_orderPos (hc : ChainOk ks) (hj : j < ks.size) : chainOut ks S (orderPos ks j) = S j := by
  simp [chainOut, List.getD_eq_getElem?_getD, getElem?_orderPos hc hj]

/-- **A step's token word names its output** on the table. -/
theorem tokenOf_tokWord (hc : ChainOk ks) (hj : j < ks.size) (read : K → Option E) :
    (chainRd read ks S).TokenOf (tokWord ks j) (S j) :=
  ⟨orderPos ks j, orderPos_lt hc hj, rfl, chainOut_orderPos hc hj⟩

/-- **A step's token word names only its output**, on a table of at most `2^30` rows. -/
theorem tokenOf_tokWord_eq (hc : ChainOk ks) (hj : j < ks.size) (hN : ks.size ≤ 2 ^ 30) {read : K → Option E}
    {S' : KeccakState} (h : (chainRd read ks S).TokenOf (tokWord ks j) S') : S' = S j := by
  obtain ⟨q, hq, hw, rfl⟩ := h
  have hp := orderPos_lt hc hj
  change q < ks.size at hq
  have e := gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega)
    (ofK_injective hw).symm
  have hq' : q = orderPos ks j := by omega
  rw [hq']
  exact chainOut_orderPos hc hj

/-! ## The reference's table -/

/-- **The reference's table of chain states**: its run's `KECCAK` steps in the order of the chains `τ` names
(`ksRef`), outputs `S`. -/
noncomputable abbrev Ref.chainRd (r : Ref) (C : Ctx) (τ : ℕ → Option ℕ) (S : ℕ → KeccakState)
    (Vh : ℕ → Vector UInt8 18) : Reader :=
  EndExec.chainRd r.img.read (ksRef guestProgram C r.img τ Vh r.n) S

/-- **`KeccakChainExact` on the reference's table**: every node of the reference tree exact on it, the run of at
most `2^30` `KECCAK` steps. -/
theorem keccakChainExact_of_chain {r : Ref} {C : Ctx} {τ : ℕ → Option ℕ} {S : ℕ → KeccakState}
    {Vh : ℕ → Vector UInt8 18} (hlen : (keccakStepsInRun guestProgram r.img r.n Registers.initial).length ≤ 2 ^ 30)
    (h : r.T.Every (KeccakExactAt coreProgram (r.chainRd C τ S Vh))) : KeccakChainExact r :=
  keccakChainExact_of_every (N := (ksRef guestProgram C r.img τ Vh r.n).size)
    (out := chainOut (ksRef guestProgram C r.img τ Vh r.n) S) (by rw [size_ksRef]; exact hlen) h

/-- **`KeccakChainExact` from the functions' obligations on the reference's table**, on the tree `t` of
`Ref.Ok.tree`. -/
theorem keccakChainExact_of_chainFns {r : Ref} {C : Ctx} {τ : ℕ → Option ℕ} {S : ℕ → KeccakState}
    {Vh : ℕ → Vector UInt8 18} (hlen : (keccakStepsInRun guestProgram r.img r.n Registers.initial).length ≤ 2 ^ 30)
    {t : Memory.Tree} {ν : ℕ → FnId → Val → V → E}
    (hT : r.T = t.retemp coreProgram B2C.fs ν (0, t.block B2C.fs coreProgram.loop))
    (h : ∀ f ∈ keccakFns, KeccakChainExactFn (r.chainRd C τ S Vh) t f) : KeccakChainExact r :=
  keccakChainExact_of_fns (N := (ksRef guestProgram C r.img τ Vh r.n).size)
    (out := chainOut (ksRef guestProgram C r.img τ Vh r.n) S) (by rw [size_ksRef]; exact hlen) hT h

/-- **A re-tokened image's token cell holds the word naming its creator's output** on the table. -/
theorem tokenOf_retok {r : Ref} {τ : ℕ → Option ℕ} (hret : RetokOk r τ ks) (hc : ChainOk ks) {c : ℕ}
    (hτ : τ c = some j) (hj : j < ks.size) :
    r.img.read (addressOfIndex c) = some (tokWord ks j) ∧ (chainRd r.img.read ks S).TokenOf (tokWord ks j) (S j) :=
  ⟨hret c j hτ, tokenOf_tokWord hc hj _⟩

/-- **The state a linked `KECCAK` continues on a re-tokened image** is the output of the step `τ` names at its
token cell, when its token word, the word of that cell, names it on the table. -/
theorem prev_of_retok {r : Ref} {τ : ℕ → Option ℕ} (hret : RetokOk r τ ks) (hc : ChainOk ks)
    (hN : ks.size ≤ 2 ^ 30) {c : ℕ} (hτ : τ c = some j) (hj : j < ks.size) {x : E}
    (hx : r.img.read (addressOfIndex c) = some x) {prev : KeccakState}
    (h : (chainRd r.img.read ks S).TokenOf x prev) : prev = S j := by
  rw [hret c j hτ, Option.some.injEq] at hx
  rw [← hx] at h
  exact tokenOf_tokWord_eq hc hj hN h

/-! ## To be proved: the re-tokening and the token map

Stated, no theorem assumes them. -/

/-- **The reference run typed by `τ`** (`Mode.RefTok.typed`): each instruction of its first `n` steps, at its frame
below `maxCells`, reads or
writes as a word only cells `τ` gives no token, a copy's two cells one token or none (`Mode.OpTyped`). The core
route's "token slots hold only tokens" typing is to give it. -/
def RunTyped (r : Ref) (C : Ctx) (τ : ℕ → Option ℕ) : Prop :=
  ∀ k < r.n, ∀ pc fp op, fp < LeanVM.Prover.Exec.maxCells →
    run guestProgram r.img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ → C.ops[pc]? = some op → Mode.OpTyped τ (LeanVM.Prover.Exec.refMem r.img) fp (Mode.kIdx guestProgram r.img k) op

/-- **A run typed by `τ` reads no token word**: an image agreeing with the reference's off the cells `τ` gives a
token, holding one word at the cells of each token, runs as the reference does, on a reference of at most `2^28`
words whose run takes its `n` steps at frames below `maxCells`. Generic in the image: the ISA's `KECCAK` step reads
nothing, every other read of a token cell is a copy's. The run must take its steps: a failed step's guard can read
two words of one token. The frames must be the executor's: a `DEREF` whose pointer cell lies past `2^64 - 1` at
every exponent of its frame reads `0` on `refMem`, so `Mode.OpTyped` says nothing of the cell it reads. -/
def RunRetok : Prop :=
  ∀ (r : Ref) (C : Ctx) (τ : ℕ → Option ℕ) {κ' : ℕ} (img' : MemoryImage κ'),
    Ctx.of guestProgram r.adv = .ok C → RunTyped r C τ → r.κ ≤ 28 →
    run guestProgram r.img r.n Registers.initial ≠ none →
    (∀ k < r.n, ∀ rg : Registers K, run guestProgram r.img k Registers.initial = some rg →
      ∃ fp < LeanVM.Prover.Exec.maxCells, rg.fp = g ^ fp) →
    (∀ c, τ c = none → img'.read (addressOfIndex c) = r.img.read (addressOfIndex c)) →
    (∀ c c' w, τ c = some w → τ c' = some w →
      (img'.read (addressOfIndex c)).isSome ∧ img'.read (addressOfIndex c) = img'.read (addressOfIndex c')) →
    ∀ k ≤ r.n, run guestProgram img' k Registers.initial = run guestProgram r.img k Registers.initial

/-- **What `Ref.Ok` asks of a reference but its run's validity and tokens**: `Ref.Ok`'s fields `rel`, `lim`,
`kids`, `tree`, `name`, `honest`, `hintWords`, `extra`, `pops`. -/
structure Ref.OkPre (r : Ref) : Prop where
  rel : LeanVM.Node.NodeRelation LeanVM.Guest.End.bytecode r.iv r.s r.w
  lim : GuestLimits r.s r.w
  kids : ChildrenOk LeanVM.Guest.End.bytecode r.iv r.w
  tree : ∃ (t : Memory.Tree) (ν : ℕ → FnId → Val → V → E), t.Valid coreProgram r.rd0 [] [] ∧
    t.BufsOk coreProgram ∧ t.Placed coreProgram B2C.fs B2C.cert (0, t.block B2C.fs coreProgram.loop) ∧
    t.LoadsIn coreProgram B2C.fs B2C.cert (fun i => i < 2) (0, t.block B2C.fs coreProgram.loop) ∧
    t.HintsIn coreProgram B2C.fs B2C.cert (fun i => i < 2) (0, t.block B2C.fs coreProgram.loop) ∧
    t.Every (ExactAt coreProgram r.rd0) ∧
    r.T = t.retemp coreProgram B2C.fs ν (0, t.block B2C.fs coreProgram.loop)
  name : r.T.name = fn_idx% «main»
  honest : ∃ rd, HonestAt coreProgram B2C.fs B2C.H B2C.C r.hdr r.T B2C.cert rd [] [] ∧
    HonestX coreProgram B2C.fs B2C.H B2C.C r.hdr r.T rd [] [] r.X
  hintWords : ∀ a ∈ hintWords coreProgram B2C.fs B2C.H r.hdr r.T, ∃ v, r.rd0 a = some v ∧ r.img.read a = some v
  extra : ∀ I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ f σ bufs kids, I.t = .node f σ bufs kids →
    ∀ v ∈ (I.t.events coreProgram).flatMap Ev.uses, ∀ c, (refExtra f).lookup v.idx = some c →
      I.fp + c < 2 ^ 30 ∧ r.img.read (Parameters.addressOfIndex (I.fp + c)) = some (σ v)
  pops : SameStreams (r.T.pops coreProgram r.rd0) (Hints.honestPushes LeanVM.Guest.End.bytecode r.iv r.s r.w)

/-- **The re-tokening**: a reference whose run `τ` types has one of the same node, steps and log-size, its image
the reference's off the token cells and each token cell holding the token word of its creator in the order of the
chains (`RetokOk`, `tokWord`), with `Ref.OkPre` kept. Its tree re-chooses the values of the token variables only:
a token value flows through copies, loads, arguments, returns and `KECCAK` token cells alone (`RunTyped` at the
image, the core route's typing at the tree), so validity on the free reader, placement, exactness and the pops
hold with every token word replaced by its creator's. -/
def RetokExists : Prop :=
  ∀ (r : Ref) (C : Ctx) (τ : ℕ → Option ℕ) (Vh : ℕ → Vector UInt8 18),
    Ctx.of guestProgram r.adv = .ok C → RunTyped r C τ → r.OkPre →
    run guestProgram r.img r.n Registers.initial ≠ none →
    ∃ r' : Ref, r'.iv = r.iv ∧ r'.s = r.s ∧ r'.w = r.w ∧ r'.n = r.n ∧ r'.κ = r.κ ∧
      (∀ c, τ c = none → r'.img.read (addressOfIndex c) = r.img.read (addressOfIndex c)) ∧
      (∀ k ≤ r.n, run guestProgram r'.img k Registers.initial = run guestProgram r.img k Registers.initial) ∧
      RetokOk r' τ (ksRef guestProgram C r'.img τ Vh r'.n) ∧ r'.OkPre

/-- **The token map of a reference**: on a reference whose run halts, a map `τ` naming at each cell the `KECCAK`
step whose token the tree places there (the creator of its token variable), typing the run, each token continued
once and after its creation, the hints' cells and the public input's holding none: `Mode.RefTok` but `exact`. -/
def TauExists : Prop :=
  ∀ (r : Ref) (C : Ctx), Ctx.of guestProgram r.adv = .ok C → r.OkPre →
    run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram) →
    ∃ τ : ℕ → Option ℕ, RunTyped r C τ ∧
      (∀ k k' w, Mode.ContAt guestProgram C r.img τ k w → Mode.ContAt guestProgram C r.img τ k' w → k = k') ∧
      (∀ k w, Mode.ContAt guestProgram C r.img τ k w → w < Mode.kIdx guestProgram r.img k) ∧
      (∀ s, (∀ c v, s.mem.get c = some v → LeanVM.Prover.Exec.refMem r.img c = v) →
        (∃ k < r.n, run guestProgram r.img k Registers.initial = some ⟨g ^ s.pc, g ^ s.fp⟩) →
        ∀ h ∈ (C.hints[s.pc]?).getD [], ∀ c, Mode.HintDests s h c → τ c = none) ∧
      τ 0 = none ∧ τ 1 = none

end

end LeanVM.Guest.EndExec
