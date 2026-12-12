/-
  LeanVM.Guest.B1.VerifySub.Segments

  An honest child's accepted deferring run, cut into the segments `verify_sub`'s callees run: the
  completeness direction of `Sound.lean`'s composition.
-/

module

public import LeanVM.Guest.B1.VerifySub.Ends
public import LeanVM.Guest.B1.Whir.CompleteIface
import LeanVM.Guest.B1.VerifySub.Sizes
public import LeanVM.Guest.B1.Bits.Tables
public import LeanVM.Guest.AcceptableChild
public import LeanVM.Guest.B1.VerifySub.AcceptRun
public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.B1.Whir.Interface
import LeanVM.Guest.B1.VerifySub.RunId
import LeanVM.Guest.B1.Common.Run
import LeanVM.Protocol.WithHashBridge

/-!
# The caller's exponent tables

`vsExpLin sqE`: the words a caller of `verify_sub` holds at `g^sqE`, the exponent table and its
window section (`expTabAllWords`). `verify_sub`'s completeness is bounded, by its callees' trees
(`Whir/CRecHosPE`'s `verify_sub_completeBTSE`): no statement at every frame size remains.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.B1.Main

@[expose] public section

/-- The caller's exponent tables at `g^sqE`: the exponent table and its window section. -/
def vsExpLin (sqE : ℕ) : Main.Layout := [(sqE, expTabAllWords)]

end
end LeanVM.Guest.B1.VerifySub

/-!
# The segments of an honest child's run

`readSizes_inv`: the announced sizes' run reads `eOfNat logMem`, the row counts, `eOfNat r` and
returns `layoutOf bytecode logMem rows` (the guest's bytecode of `2^23` words). `child_announced`: the
run's sizes are `Verifier.announcedLayoutAndRate`'s, so the bound `minChildStackLog ≤ stackLog`
applies. `commitStack_runId`: the stack's commitment reads the root's two words.

`ChildSegs`: on an accepted run, the child's stream is the concatenation of the segments' words
along `flatPre` (Split.lean's `deferredFlat`): the announced sizes, the stack's root, the
out-of-domain sample, the bus's challenges, its GKR, the tables, the `KECCAK` claims' batch and reduction, the ring
switch, then the stacked opening from the batching challenge's state, each a carried run
(`RunsTo`); the opening a `RunsWith` with `open_stacked`'s hypothesis (`StepsAgree`) and an end
passing the terminal's check. `child_segments`: every
child with the per-child hypotheses has them.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Reads -/

/-- A read's run. -/
theorem runId_readE {st : TypedState} {x : E} {st' : TypedState}
    (h : runId VerifierProgram.readScalar st = some (x, st')) :
    st.stream = x :: st'.stream ∧ st.sponge.ground = none := by
  obtain ⟨⟨S, P, g⟩, stream, os, R⟩ := st
  match stream, g, h with
  | [], _, h => exact absurd h (by rintro ⟨⟩)
  | _ :: _, some _, h => exact absurd h (by rintro ⟨⟩)
  | y :: ys, none, h =>
    have e : runId VerifierProgram.readScalar ⟨⟨S, P, none⟩, y :: ys, os, R⟩ =
        some (y, ⟨Id.run (Compile.absorb keccakF1600 ⟨S, P, none⟩ y dsObserve), ys, os, R⟩) := rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

theorem runId_readN : ∀ (n : ℕ) (st : TypedState) (xs : List E)
    (st' : TypedState), runId (VerifierProgram.readScalars n) st = some (xs, st') →
      st.stream = xs ++ st'.stream ∧ xs.length = n
  | 0, st, xs, st', h => by
    have e : runId (VerifierProgram.readScalars 0) st = some ([], st) := rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | n + 1, st, xs, st', h => by
    simp only [VerifierProgram.readScalars, VerifierProgram.bind_eq, VerifierProgram.pure_eq] at h
    obtain ⟨x, s1, h1, h⟩ := runId_bind_some h
    obtain ⟨ys, s2, h2, h⟩ := runId_bind_some h
    have e : runId (VerifierProgram.ret (x :: ys)) s2 = some (x :: ys, s2) := rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨e1, -⟩ := runId_readE h1
    obtain ⟨e2, l2⟩ := runId_readN n s1 ys s2 h2
    exact ⟨by rw [e1, e2, List.cons_append], by simp [l2]⟩

theorem runId_ret_inv {α : Type} {a b : α} {st st' : TypedState}
    (h : runId (VerifierProgram.ret a) st = some (b, st')) : b = a ∧ st' = st := by
  have e : runId (VerifierProgram.ret a) st = some (a, st) := rfl
  rw [e, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem word_eOfNat_of {v : E} (h : v.limb 1 = 0 ∧ v.limb 2 = 0) :
    v = eOfNat (kToNat (v.limb 0)) := by
  apply E.ext
  intro i
  fin_cases i
  · simp [eOfNat, ofBits_kToNat]
  · simp [eOfNat, h.1]
  · simp [eOfNat, h.2]

/-- **The announced sizes' run**: the words `eOfNat logMem`, the row counts, `eOfNat r`, and the
layout `layoutOf bytecode logMem rows`. -/
theorem readSizes_inv {bytecode : List K} (hbl : bytecode.length = 2 ^ 23)
    {st : TypedState} {L : Layout} {r : ℕ} {st' : TypedState}
    (h : runId (readAnnouncedSizes bytecode) st = some ((L, r), st')) :
    ∃ (logMem : ℕ) (rowsN : List ℕ),
      st.stream = (eOfNat logMem :: rowsN.map eOfNat ++ [eOfNat r]) ++ st'.stream ∧
      L = Tables.layoutOf bytecode logMem rowsN ∧ 1 ≤ logMem ∧ logMem ≤ 30 ∧
      rowsN.length = Tables.nTables ∧ (∀ n ∈ rowsN, n ≤ 2 ^ 30) ∧ 1 ≤ r ∧ r ≤ 4 ∧
      Whir.minLogStack ≤ L.stackLog ∧ L.stackLog ≤ Whir.maxLogStack := by
  rw [readAnnouncedSizes_eq] at h
  simp only [VerifierProgram.bind_eq] at h
  obtain ⟨xs, s1, h1, h⟩ := runId_bind_some h
  obtain ⟨hs1, hl⟩ := runId_readN _ _ _ _ h1
  cases hx : sizesOf bytecode xs with
  | none => rw [hx] at h; exact absurd h (by rintro ⟨⟩)
  | some x =>
  rw [hx] at h
  obtain ⟨rfl, rfl⟩ := runId_ret_inv (a := x) h
  obtain ⟨hall, hr1, hr4, hrate, hL', hst1, hst2⟩ := sizesOf_spec hx
  dsimp only at hr1 hr4 hrate hL' hst1 hst2
  subst hrate
  have hr := And.intro hr1 hr4
  have hst := And.intro hst1 hst2
  clear hr1 hr4 hst1 hst2 hx h
  have hl8 : xs.length = 8 := by rw [hl]; rfl
  match xs, hl8, hall, hs1, hL', hr with
  | [v0, v1, v2, v3, v4, v5, v6, v7], _, hall, hs1, hL', hr =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      at hall
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hall
    set rowsN := [kToNat (v1.limb 0), kToNat (v2.limb 0), kToNat (v3.limb 0), kToNat (v4.limb 0),
      kToNat (v5.limb 0), kToNat (v6.limb 0)] with hrowsN
    have hrows : ((([v0, v1, v2, v3, v4, v5, v6, v7].drop 1).take tables.length).map
        fun value ↦ kToNat (value.limb 0)) = rowsN := rfl
    have e7 : [v0, v1, v2, v3, v4, v5, v6, v7].getLastD 0 = v7 := rfl
    simp only [List.headD_cons, hrows, e7] at hL' hr hst ⊢
    have hcond := hL'
    unfold buildLayout minLogMem maxLogMem at hcond
    rw [hbl, show log2Strict (2 ^ 23) = some 23 by decide] at hcond
    simp only at hcond
    split at hcond
    · rename_i hc
      obtain ⟨-, h16, h30, hall30, -, hlen⟩ := hc
      have hlen' : rowsN.length = Tables.nTables := by rw [hlen]; rfl
      have hr30 : ∀ n ∈ rowsN, n ≤ 2 ^ 30 := by simpa using hall30
      have hLe := buildLayout_eq hbl h16 h30 hlen' hr30
      rw [hL'] at hLe
      obtain rfl := Option.some.inj hLe
      refine ⟨kToNat (v0.limb 0), rowsN, ?_, rfl, h16, h30, hlen', hr30, hr.1, hr.2, hst.1, hst.2⟩
      rw [hs1, ← word_eOfNat_of a0, ← word_eOfNat_of a7]
      simp only [hrowsN, List.map_cons, List.map_nil, ← word_eOfNat_of a1,
        ← word_eOfNat_of a2, ← word_eOfNat_of a3, ← word_eOfNat_of a4,
        ← word_eOfNat_of a5, ← word_eOfNat_of a6]
      rfl
    · simp at hcond

/-! ## The announced sizes are `Verifier.announcedLayoutAndRate`'s -/

/-- Only reads (the run is a parse of the stream). -/
def ReadOnlyA {α : Type} : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, ReadOnlyA (k x)
  | .sample _ => False
  | .grind _ _ => False
  | .commit _ _ _ _ => False
  | .query _ _ _ => False

/-- **Only reads.** Irreducible, as `NoCommit`. -/
@[irreducible] def ReadOnly {α : Type} (p : VerifierProgram α) : Prop := ReadOnlyA p

theorem readOnly_iff {α : Type} (p : VerifierProgram α) : ReadOnly p ↔ ReadOnlyA p := by
  unfold ReadOnly; rfl

theorem ReadOnly.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : ReadOnly p) (hf : ∀ a, ReadOnly (f a)) : ReadOnly (p.bind f) := by
  rw [readOnly_iff] at hp ⊢
  have hf' : ∀ a, ReadOnlyA (f a) := fun a ↦ (readOnly_iff _).1 (hf a)
  clear hf
  induction p with
  | ret a => exact hf' a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample _ _ => exact hp.elim
  | grind _ _ _ => exact hp.elim
  | commit _ _ _ _ _ => exact hp.elim
  | query _ _ _ _ => exact hp.elim

theorem readOnly_ret {α : Type} (a : α) : ReadOnly (VerifierProgram.ret a) :=
  (readOnly_iff _).2 trivial

theorem readOnly_fail {α : Type} : ReadOnly (VerifierProgram.fail : VerifierProgram α) :=
  (readOnly_iff _).2 trivial

theorem readOnly_readN : ∀ n, ReadOnly (VerifierProgram.readScalars n)
  | 0 => readOnly_ret _
  | n + 1 => by
    simp only [VerifierProgram.readScalars, VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine ReadOnly.bind ((readOnly_iff _).2 fun _ ↦ trivial) fun _ ↦ ?_
    exact ReadOnly.bind (readOnly_readN n) fun _ ↦ readOnly_ret _

theorem readOnly_liftOption {α : Type} (o : Option α) : ReadOnly (Verifier.liftOption o) := by
  cases o
  · exact readOnly_fail
  · exact readOnly_ret _

theorem readOnly_readSizes (bytecode : List K) : ReadOnly (readAnnouncedSizes bytecode) := by
  rw [readAnnouncedSizes_eq]
  exact ReadOnly.bind (readOnly_readN _) fun _ ↦ readOnly_liftOption _

/-- A run on the bytes that only reads returns what the bytes give, whatever the hashes and the
sponge with nothing waiting. -/
theorem ReadOnlyA.runBytes_eq {α : Type} (p : VerifierProgram α) : ReadOnlyA p →
    ∀ (H H' : Bytes → Id Digest256) (F F' : KeccakState → Id KeccakState) (sp sp' : Sponge),
      sp.ground = none → sp'.ground = none → ∀ (bytes : Bytes)
      (R R' : List (Digest256 × ℕ × ℕ × ℕ)) (rd rd' : Read),
      (Compile.runWithHash (m := Id) H F p ⟨sp, bytes, R, rd⟩).map (·.1) =
        (Compile.runWithHash (m := Id) H' F' p ⟨sp', bytes, R', rd'⟩).map (·.1) := by
  induction p with
  | ret a => intros; rfl
  | fail => intros; rfl
  | read k ih =>
    intro hp H H' F F' sp sp' hg hg' bytes R R' rd rd'
    obtain ⟨S, P, g⟩ := sp
    obtain ⟨S', P', g'⟩ := sp'
    simp only at hg hg'
    subst hg hg'
    rcases ht : takeScalar bytes with _ | ⟨x, rest⟩
    · simp only [Compile.runWithHash, ht]
    · simp only [Compile.runWithHash, ht]
      exact ih x (hp x) H H' F F' _ _ (absorb_ground _ _ _ _) (absorb_ground _ _ _ _) rest R R'
        _ _
  | sample _ _ => intro hp; exact hp.elim
  | grind _ _ _ => intro hp; exact hp.elim
  | commit _ _ _ _ _ => intro hp; exact hp.elim
  | query _ _ _ _ => intro hp; exact hp.elim

/-- **A child's announced sizes are those its typed run reads.** -/
theorem child_announced {bytecode : List K} {iv : Digest256} {c : Node.Child}
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement) c.freshClaim c.proof =
      true) {L : Layout} {r : ℕ} {st1 : TypedState}
    (hA : runId (readAnnouncedSizes bytecode) (Coverage.childVerifierStart bytecode iv c) =
      some ((L, r), st1)) :
    Verifier.announcedLayoutAndRate bytecode c.proof = some (L, r) := by
  obtain ⟨s, -, hrun, -, hread, -⟩ := child_accepts hvd
  rw [deferred_pre] at hrun
  unfold flatPre at hrun
  rw [VerifierProgram.bind_assoc, Compile.runWithHash_bind] at hrun
  obtain ⟨⟨a, s1⟩, hA', hrest⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨xs1, os1, h11, h12, hrun1⟩ := runTyped_of_run keccak256 keccakF1600 _ _ _ hA'
  obtain ⟨xs2, os2, h21, h22, -⟩ := runTyped_of_run keccak256 keccakF1600 _ _ _ hrest
  have hs : s.read.scalars = xs1 ++ xs2 := h21.trans (congrArg (· ++ xs2) h11)
  have ho : s.read.openings = os1 ++ os2 := h22.trans (congrArg (· ++ os2) h12)
  rw [Coverage.childVerifierStart_of_read hread, hs, ho] at hA
  obtain rfl : a = (L, r) := (Prod.mk.inj (Option.some.inj ((hrun1 xs2 os2).symm.trans hA))).1
  have e := ReadOnlyA.runBytes_eq _ ((readOnly_iff _).1 (readOnly_readSizes bytecode))
    (fun _ ↦ default) keccak256 (fun _ ↦ default) keccakF1600 ⟨default, [], none⟩
    ⟨keccakF1600 (seedInput iv (Node.statementDigest iv c.statement)), [], none⟩ rfl rfl c.proof
    [] [] {} {}
  unfold Verifier.announcedLayoutAndRate
  rw [runPure_eq_withHash]
  refine e.trans ?_
  change (Compile.runWithHash (m := Id) keccak256 keccakF1600 (readAnnouncedSizes bytecode)
    (Coverage.childBytesStart iv c)).map (·.1) = _
  rw [hA']
  rfl

/-! ## The stack's root -/

/-- **The stack's commitment**: two words, the root their digest, absorbed. -/
theorem commitStack_runId {μ r lanes : ℕ} {st : TypedState} {u : Unit}
    {st' : TypedState} (h : runId (commitStack μ r lanes) st = some (u, st')) :
    ∃ x0 x1 : E, st.stream = x0 :: x1 :: st'.stream ∧ st.sponge.ground = none ∧
      st'.sponge = Id.run (Compile.absorb keccakF1600
        (Id.run (Compile.absorb keccakF1600 st.sponge x0 dsObserve)) x1 dsObserve) ∧
      st'.roots = st.roots ++ [(digestFromHalves (x0, x1), Whir.stackRow μ r lanes)] ∧
      st'.openings = st.openings := by
  cases hc : Whir.ladder μ r with
  | none =>
    unfold commitStack at h
    rw [hc] at h
    exact absurd h (by rintro ⟨⟩)
  | some cfg =>
    cases cfg with
    | nil =>
      unfold commitStack at h
      rw [hc] at h
      exact absurd h (by rintro ⟨⟩)
    | cons level rest =>
      rw [Whir.commitStack_eq lanes hc] at h
      obtain ⟨⟨S, P, g⟩, stream, os, R⟩ := st
      match stream, g, h with
      | [], _, h => exact absurd h (by rintro ⟨⟩)
      | [_], _, h => exact absurd h (by rintro ⟨⟩)
      | _ :: _ :: _, some _, h => exact absurd h (by rintro ⟨⟩)
      | x0 :: x1 :: xs, none, h =>
        by_cases hz : x0.limb 2 = 0 ∧ x1.limb 2 = 0
        swap
        · simp only [VerifierProgram.readCommitment, runId, runTyped, hz, ↓reduceIte] at h
          exact absurd h (by rintro ⟨⟩)
        have e : runId (VerifierProgram.readCommitment (Whir.stackShape μ r).1
            (Whir.stackShape μ r).2 lanes) ⟨⟨S, P, none⟩, x0 :: x1 :: xs, os, R⟩ =
            some ((), ⟨Id.run (Compile.absorb keccakF1600 (Id.run (Compile.absorb keccakF1600
              ⟨S, P, none⟩ x0 dsObserve)) x1 dsObserve), xs, os,
              R ++ [(digestFromHalves (x0, x1), Whir.stackRow μ r lanes)]⟩) := by
          simp only [VerifierProgram.readCommitment, runId, runTyped, hz, and_self, ↓reduceIte]
          rfl
        rw [e, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨x0, x1, rfl, rfl, rfl, rfl, rfl⟩

/-- **The stack's commitment reads two `KECCAK` cells**: the run checks the halves' top limbs. -/
theorem commitStack_limbs {μ r lanes : ℕ} {st : TypedState} {u : Unit}
    {st' : TypedState} (h : runId (commitStack μ r lanes) st = some (u, st')) :
    ∃ x0 x1 : E, st.stream = x0 :: x1 :: st'.stream ∧ x0.limb 2 = 0 ∧ x1.limb 2 = 0 := by
  obtain ⟨x0, x1, hs, -⟩ := commitStack_runId h
  refine ⟨x0, x1, hs, ?_⟩
  by_contra hz
  cases hc : Whir.ladder μ r with
  | none => unfold commitStack at h; rw [hc] at h; exact absurd h (by rintro ⟨⟩)
  | some cfg =>
    cases cfg with
    | nil => unfold commitStack at h; rw [hc] at h; exact absurd h (by rintro ⟨⟩)
    | cons level rest =>
      rw [Whir.commitStack_eq lanes hc] at h
      obtain ⟨⟨S, P, g⟩, stream, os, R⟩ := st
      simp only at hs
      subst hs
      cases g with
      | some _ => exact absurd h (by rintro ⟨⟩)
      | none =>
        simp only [VerifierProgram.readCommitment, runId, runTyped, hz, ↓reduceIte] at h
        exact absurd h (by rintro ⟨⟩)

/-! ## The segments -/

/-- The carried sponge the child's run starts from. -/
def seedFs (iv pi : Digest256) : Fs := ⟨keccakF1600 (seedInput iv pi), []⟩

/-- The announced words: the memory's log-size, the row counts, the rate. -/
def sizeWords (logMem : ℕ) (rowsN : List ℕ) (rate : ℕ) : List E :=
  eOfNat logMem :: rowsN.map eOfNat ++ [eOfNat rate]

/-- The claims on `KECCAK`'s virtual columns, which `keccakPhaseClaims` gives the shift. -/
def keccakVirt (claims : List ColumnClaim) : List ColumnClaim :=
  claims.filter fun c ↦ c.column ∈ keccakVirtualColumns

/-- **An honest child's accepted run, cut into `verify_sub`'s segments** (`pi` the child's
statement's digest): the announced sizes, the stack's root, the out-of-domain sample, the bus's
challenges, its GKR, the tables, the `KECCAK` claims' batch and reduction, the ring switch, then the stacked opening
from the batching challenge's state. -/
structure ChildSegs (bytecode : List K) (iv : Digest256) (c : Node.Child) : Type where
  /-- The memory's log-size, the tables' row counts, the rate. -/
  logMem : ℕ
  rowsN : List ℕ
  rate : ℕ
  /-- The layout. -/
  layout : Layout
  hlayout : layout = Tables.layoutOf bytecode logMem rowsN
  hlm1 : 1 ≤ logMem
  h30 : logMem ≤ 30
  hrowsL : rowsN.length = Tables.nTables
  hrows30 : ∀ n ∈ rowsN, n ≤ 2 ^ 30
  hr1 : 1 ≤ rate
  hr4 : rate ≤ 4
  hmu20 : 20 ≤ layout.stackLog
  hmu30 : layout.stackLog ≤ 30
  /-- The announced sizes. -/
  s1 : Fs
  runS : RunsTo (readAnnouncedSizes bytecode) (seedFs iv (Node.statementDigest iv c.statement))
    (sizeWords logMem rowsN rate) (layout, rate) s1
  /-- The stack's root. -/
  x0 : E
  x1 : E
  root : Digest256
  hroot : digestFromHalves (x0, x1) = root
  /-- The root's halves are `KECCAK` cells. -/
  hx01 : x0.limb 2 = 0 ∧ x1.limb 2 = 0
  /-- The out-of-domain sample. -/
  xsO : List E
  ood : StackClaim
  s2 : Fs
  runO : RunsTo (readOod layout.stackLog) ((s1.absorb x0 dsObserve).absorb x1 dsObserve) xsO ood s2
  /-- The bus's depth, challenges and GKR. -/
  hdepth : busDepth layout < 64
  xsB : List E
  wb : List E × E
  s3 : Fs
  runB : RunsTo busChallenges s2 xsB wb s3
  xsG : List E
  rG : E × List E × List E
  s4 : Fs
  runG : RunsTo (Tables.gkrPhase (busDepth layout)) s3 xsG rG s4
  /-- The bus's rest, the tables, the public input. -/
  xsT : List E
  bus : BusResult
  claims : List ColumnClaim
  s5 : Fs
  runT : RunsTo (Tables.tablesSeg (claimedBytecodeValue c.freshClaim) layout
    (Node.statementDigest iv c.statement) wb.1 wb.2 rG.2.1 rG.2.2) s4 xsT (bus, claims) s5
  /-- The output lanes' check and the Keccak reduction. -/
  xsK : List E
  kc : List ColumnClaim × List E × List E
  s6 : Fs
  runK : RunsTo (keccakPhaseClaims layout claims) s5 xsK kc s6
  /-- The claims the reduction keeps: the non-virtual ones. -/
  hkc1 : kc.1 = claims.filter fun c ↦ c.column ∉ keccakVirtualColumns
  /-- The same segment cut in two: the `KECCAK` claims' batch, then the reduction's. -/
  xsKc : List E
  kcw : (List E × E) × (List E × E)
  sKc : Fs
  runKc : RunsTo (keccakClaims
    ((List.range keccakOutputWords).map fun w ↦ ((keccakVirt claims).map (·.value)).getD w 0)
    ((List.range keccakInputWords).map fun v ↦
      ((keccakVirt claims).map (·.value)).getD (keccakInw - keccakOut + v) 0)) s5 xsKc kcw sKc
  xsKk : List E
  runKk : RunsTo (verifyKeccak (layout.tableLogHeights.getD opKeccak 0)
    ((keccakVirt claims).headD default).point kcw.1 kcw.2) sKc xsKk (kc.2.1, kc.2.2) s6
  hxsK : xsK = xsKc ++ xsKk
  /-- The ring switch. -/
  xsR : List E
  rs : E × (List E → E)
  s7 : Fs
  runR : RunsTo (ringSwitch kc.2.1 kc.2.2) s6 xsR rs s7
  /-- The stacked opening's claims. -/
  hcl : (stackClaims layout kc.1 rs.1 rs.2 ood).length ≤ maxStackedClaims
  /-- The stacked opening: from the batching challenge's state, on the stream's rest and the
  proof's openings, with openings agreeing in the caps, to an end passing the terminal's check. -/
  xsW : List E
  w : Whir.WhirEnd
  s' : Fs
  roots' : List (Digest256 × ℕ × ℕ × ℕ)
  runW : Whir.RunsWith (Whir.whirOpen layout.stackLog rate
    (batchTarget (stackClaims layout kc.1 rs.1 rs.2 ood) s7.squeeze.1))
    ⟨s7.perm, []⟩ xsW (Coverage.childOpenings bytecode iv c)
    [(root, Whir.stackRow layout.stackLog rate layout.stackLanes)] w s' roots'
  agreeW : Whir.StepsAgree layout.stackLog rate layout.stackLanes
    (batchTarget (stackClaims layout kc.1 rs.1 rs.2 ood) s7.squeeze.1) s7.perm xsW
    (Coverage.childOpenings bytecode iv c) root
  acc : w.Accepts (batchBasis (stackClaims layout kc.1 rs.1 rs.2 ood) s7.squeeze.1)
  /-- The stream is the segments' words. -/
  hstream : Coverage.childStream bytecode iv c = sizeWords logMem rowsN rate ++ [x0, x1] ++ xsO ++
    xsB ++ xsG ++ xsT ++ xsK ++ xsR ++ xsW
  /-- The announced sizes are `Verifier.announcedLayoutAndRate`'s. -/
  hann : Verifier.announcedLayoutAndRate bytecode c.proof = some (layout, rate)
  /-- The deferring verifier reads the child's proof. -/
  hread : (Coverage.childRead bytecode iv c).isSome

/-! ## Cutting the run -/

/-- A segment's carried run, from a sponge with nothing waiting to one with nothing waiting. -/
theorem seg_runsTo {α : Type} {p : VerifierProgram α} (hp : NoCommit p) (he : EndsClear p)
    {st : TypedState} {a : α} {st' : TypedState} (hg : st.sponge.ground = none)
    (h : runId p st = some (a, st')) :
    ∃ xs, st.stream = xs ++ st'.stream ∧ st'.openings = st.openings ∧ st'.roots = st.roots ∧
      st'.sponge.ground = none ∧
      RunsTo p (Tables.fsOfT st.sponge) xs a (Tables.fsOfT st'.sponge) := by
  have hs : Tables.TCar (Tables.fsOfT st.sponge) none st.sponge := ⟨rfl, rfl, hg⟩
  obtain ⟨sp, T, O, R⟩ := st
  obtain ⟨xs, hT, hO, hR, hG⟩ := runsG_of_runId hp hs h
  have hg' := he _ a st' hg h
  rw [hg'] at hG
  exact ⟨xs, hT, hO, hR, hg', hG.toRunsTo⟩

/-- The carried sponge of a Spec sponge with nothing waiting carries it. -/
theorem carries_fsOfT {sp : Sponge} (hg : sp.ground = none) : (Tables.fsOfT sp).Carries sp :=
  ⟨rfl, rfl, hg⟩

/-- The stack's log-size (`hmu30` weakened). -/
theorem ChildSegs.hmu32 {bytecode : List K} {iv : Digest256} {c : Node.Child}
    (S : ChildSegs bytecode iv c) : S.layout.stackLog ≤ 32 := by have := S.hmu30; omega

/-- **An honest child's run, in segments** (the per-child hypotheses; the guest's bytecode of
`2^23` words). -/
theorem child_segments {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) (iv : Digest256)
    (c : Node.Child)
    (hmu : ∀ layout r, Verifier.announcedLayoutAndRate bytecode c.proof = some (layout, r) →
      Coverage.minChildStackLog ≤ layout.stackLog)
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement)
      c.freshClaim c.proof = true)
    (hcaps : ∀ b ∈ Limits.queryStepsOf
      (deferringVerifierProgram c.freshClaim bytecode (Node.statementDigest iv c.statement))
      (Coverage.childVerifierStart bytecode iv c), Limits.OpeningsAgree b.1 b.2) :
    Nonempty (ChildSegs bytecode iv c) := by
  obtain ⟨q, stq, t, hpre, hop, ht1, ht2, hclaim⟩ := accept_deferred hvd
  have hpre0 := hpre
  unfold flatPre at hpre
  -- the announced sizes
  obtain ⟨ls, st1, hA, h⟩ := runId_bind_some hpre
  obtain ⟨L, r⟩ := ls
  obtain ⟨logMem, rowsN, hsA, hL, hlm1, h30, hrowsL, hrows30, hr1, hr4, -, hst30⟩ :=
    readSizes_inv hbl hA
  obtain ⟨xs1, hxs1, hO1, hR1, hg1, runS⟩ :=
    seg_runsTo (noCommit_readSizes _) (endsClear_readSizes _) rfl hA
  have exs1 : xs1 = sizeWords logMem rowsN r := by
    have := hsA.symm.trans hxs1
    exact (List.append_cancel_right this).symm
  subst exs1
  have hann : Verifier.announcedLayoutAndRate bytecode c.proof = some (L, r) :=
    child_announced hvd hA
  have hmu20 : 20 ≤ L.stackLog := hmu L r hann
  -- the stack's root
  obtain ⟨u, st2, hB, h⟩ := runId_bind_some h
  obtain ⟨x0, x1, hsB, -, hspB, hrB, hoB⟩ := commitStack_runId hB
  obtain ⟨y0, y1, hsB', hy0, hy1⟩ := commitStack_limbs hB
  have hx01 : x0.limb 2 = 0 ∧ x1.limb 2 = 0 := by
    rw [hsB] at hsB'
    simp only [List.cons.injEq] at hsB'
    rw [hsB'.1, hsB'.2.1]
    exact ⟨hy0, hy1⟩
  have hg2 : st2.sponge.ground = none := by
    rw [hspB, absorb_ground, absorb_ground]; exact hg1
  have hc2 : (((Tables.fsOfT st1.sponge).absorb x0 dsObserve).absorb x1 dsObserve).Carries st2.sponge := by
    have := carries_absorb (carries_absorb (carries_fsOfT hg1) x0 dsObserve) x1 dsObserve
    rwa [← hspB] at this
  -- the out-of-domain sample
  obtain ⟨ood, st3, hC, h⟩ := runId_bind_some h
  obtain ⟨xsO, hxsO, hO3, hR3, hg3, runO⟩ :=
    seg_runsTo (noCommit_readOod _) (endsAny_readOod _).clear hg2 hC
  -- the bus's depth
  obtain ⟨hdepth, h⟩ := runId_require_bind h
  -- the bus's challenges
  obtain ⟨wb, st4, hD, h⟩ := runId_bind_some h
  obtain ⟨xsB, hxsB, hO4, hR4, hg4, runB⟩ :=
    seg_runsTo noCommit_busChallenges endsAny_busChallenges.clear hg3 hD
  -- the bus's GKR
  obtain ⟨rG, st5, hE, h⟩ := runId_bind_some h
  obtain ⟨xsG, hxsG, hO5, hR5, hg5, runG⟩ :=
    seg_runsTo (noCommit_gkrPhase _) (endsClear_gkrPhase _) hg4 hE
  -- the tables
  obtain ⟨bc, st6, hF, h⟩ := runId_bind_some h
  obtain ⟨bus, claims⟩ := bc
  obtain ⟨xsT, hxsT, hO6, hR6, hg6, runT⟩ :=
    seg_runsTo (noCommit_tablesSeg _ _ _ _ _ _) (endsAny_tablesSeg _ _ _ _ _ _ _).clear hg5 hF
  -- the Keccak reduction
  obtain ⟨kc, st7, hG, h⟩ := runId_bind_some h
  obtain ⟨xsK, hxsK, hO7, hR7, hg7, runK⟩ :=
    seg_runsTo (noCommit_keccakPhaseClaims _ _) (endsAny_keccakPhaseClaims _ _).clear hg6 hG
  -- the claims' batch and the reduction
  unfold keccakPhaseClaims at hG
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq] at hG
  obtain ⟨-, hG⟩ := runId_require_bind hG
  obtain ⟨kcw, stKc, hKc, hG⟩ := runId_bind_some hG
  obtain ⟨xsKc, hxsKc, -, -, hgKc, runKc⟩ :=
    seg_runsTo (noCommit_keccakClaims _ _) (endsAny_keccakClaims _ _).clear hg6 hKc
  obtain ⟨o1, i1⟩ := kcw
  obtain ⟨kp, stKk, hKk, hG⟩ := runId_bind_some hG
  obtain ⟨xsKk, hxsKk, -, -, -, runKk⟩ :=
    seg_runsTo (noCommit_verifyKeccak _ _ _ _) (endsAny_verifyKeccak _ _ _ _).clear hgKc hKk
  obtain ⟨pt, sl⟩ := kp
  obtain ⟨hkc, hst7⟩ := runId_ret_inv hG
  subst hst7
  have e : (pt, sl) = (kc.2.1, kc.2.2) := by rw [hkc]
  rw [e] at runKk
  have hxsK2 : xsK = xsKc ++ xsKk := by
    have e := hxsK
    rw [hxsKc, hxsKk, ← List.append_assoc] at e
    exact (List.append_cancel_right e).symm
  -- the ring switch
  obtain ⟨rs, st8, hH, h⟩ := runId_bind_some h
  obtain ⟨xsR, hxsR, hO8, hR8, hg8, runR⟩ :=
    seg_runsTo (noCommit_ringSwitch _ _) (endsAny_ringSwitch _ _).clear hg7 hH
  obtain ⟨hq, hst⟩ := runId_ret_inv h
  subst q
  subst stq
  simp only at hclaim
  -- the stacked opening
  simp only at hop
  obtain ⟨hcl, w, hW, hacc⟩ := opening_run hop
  set s7 := Tables.fsOfT st8.sponge with hs7
  have hc8 : s7.Carries st8.sponge := carries_fsOfT hg8
  obtain ⟨hlam, -⟩ := carries_squeeze hc8
  have hsq : Id.run (squeeze keccakF1600 st8.sponge) = (s7.squeeze.1, ⟨s7.perm, [], none⟩) := by
    rw [Keccak.squeeze_id st8.sponge hg8, perm_eq hc8]
    rfl
  rw [hsq] at hW hacc
  have hcS : (⟨s7.perm, []⟩ : Fs).Carries ⟨s7.perm, [], none⟩ := ⟨rfl, rfl, rfl⟩
  have hO : st8.openings = Coverage.childOpenings bytecode iv c := by
    rw [hO8, hO7, hO6, hO5, hO4, hO3, hoB, hO1]; rfl
  have hR : st8.roots = [(digestFromHalves (x0, x1), Whir.stackRow L.stackLog r L.stackLanes)] := by
    rw [hR8, hR7, hR6, hR5, hR4, hR3, hrB, hR1]; rfl
  obtain ⟨sp8, stream8, os8, roots8⟩ := st8
  simp only at hO hR hW hxsR
  subst hO hR
  have runW := runsWith_of_runId hcS hW ht1 ht2 (endsAny_whirOpen _ _ _ _ _ _ hW)
  -- the caps
  have agreeW : Whir.StepsAgree L.stackLog r L.stackLanes
      (batchTarget (stackClaims L kc.1 rs.1 rs.2 ood) s7.squeeze.1) s7.perm stream8
      (Coverage.childOpenings bytecode iv c) (digestFromHalves (x0, x1)) := by
    intro b hb
    apply hcaps
    have hvs := hop
    rw [deferred_pre, queryStepsOf_bind _ _ _ _ _ hpre0]
    refine List.mem_append_right _ ?_
    rw [queryStepsOf_bind _ _ _ _ _ hvs]
    refine List.mem_append_left _ ?_
    have hreq : runId (VerifierProgram.require (StackedOk (stackClaims L kc.1 rs.1 rs.2 ood)))
        ⟨sp8, stream8, (Coverage.childOpenings bytecode iv c), [(digestFromHalves (x0, x1),
          Whir.stackRow L.stackLog r L.stackLanes)]⟩ =
        some ((), ⟨sp8, stream8, (Coverage.childOpenings bytecode iv c), [(digestFromHalves (x0, x1),
          Whir.stackRow L.stackLog r L.stackLanes)]⟩) := by
      unfold VerifierProgram.require
      simp only [stackedOk_of hcl, ↓reduceIte]
      rfl
    rw [verifyStackedOpening_split, queryStepsOf_bind _ _ _ _ _ hreq]
    refine List.mem_append_right _ ?_
    change b ∈ Limits.queryStepsOf ((Whir.whirOpen L.stackLog r (batchTarget
      (stackClaims L kc.1 rs.1 rs.2 ood) (Id.run (squeeze keccakF1600 sp8)).1)).bind _)
      ⟨(Id.run (squeeze keccakF1600 sp8)).2, stream8, (Coverage.childOpenings bytecode iv c), _⟩
    rw [hsq, queryStepsOf_bind _ _ _ _ _ hW]
    exact List.mem_append_left _ hb
  refine ⟨⟨logMem, rowsN, r, L, hL, hlm1, h30, hrowsL, hrows30, hr1, hr4, hmu20, hst30,
    Tables.fsOfT st1.sponge, runS, x0, x1, _, rfl, hx01, xsO, ood, Tables.fsOfT st3.sponge,
    runO.congr_start hc2.1.symm hc2.2.1.symm, hdepth, xsB, wb, _, runB, xsG, rG, _, runG, xsT, bus, claims, _,
    RunsTo.tablesSeg_claimed runT hclaim, xsK, kc, _, runK, by rw [hkc], xsKc, _, _, runKc, xsKk, runKk, hxsK2, xsR, rs, s7, runR, hcl, stream8, w, _, _,
    runW,
    agreeW, hacc, ?_, hann, childRead_isSome hvd⟩⟩
  have h0 : Coverage.childStream bytecode iv c =
    (Coverage.childVerifierStart bytecode iv c).stream := rfl
  rw [h0, hxs1, hsB, hxsO, hxsB, hxsG, hxsT, hxsK, hxsR]
  simp only [List.append_assoc, List.cons_append, List.nil_append, sizeWords]

end
end LeanVM.Guest.B1.VerifySub
