/-
  Guest.Functions.Common.Run

  The carried sponge's operations are the Spec's, and the Spec's programs run on it: `RunsTo`
  composes, and reads, samples and proofs of work are its steps.
-/

module

public import Guest.Functions.Common.Sponge
import Zkvm.FiatShamir.WithHash
import Guest.Value.Tower
import Isa.Semantics.Lemmas
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Common.KernelRfl

/-!
# Runs on the carried sponge

* `perm_eq`: the Spec's permutation input of a sponge the guest carries as `s` permutes to
  `s.perm`; `permOf_carried`: so does the guest's `KECCAK` over the waiting scalars' rate cells and
  the state's `capOf` (`fs_perm`), whose atom `holds_keccak_fs` and `keccakHolds_fs` read as the
  thirteen cells of `permOf` of its inputs; `carries_absorb`, `carries_squeeze`:
  `Fs.absorb` and `Fs.squeeze` are `absorb` and `squeeze` (`Spec/Common/Verifier/Transcript.lean`,
  at `Id` and `keccakF1600`) on the carried sponge.
* `RunsTo.bind`, `runsTo_ret`: runs compose (`RunsToG.bindFrom`, `RunsFromG.bind` through a ground challenge); `runsTo_readE`, `runsTo_readN`, `runsTo_sampleE`,
  `runsTo_sampleN`: the Spec's reads and samples as runs on the carried sponge
  (`Fs.absorb … dsObserve`, `Fs.squeeze`).
* `runsToG_grind`: a proof of work, the nonce absorbed with `dsPowNonce` and permuted, `powOk`
  of the permutation's lane `2`, its challenge left ground; `runsFromG_sample` returns it.
* `grindSample bits`, `grindWords bits n`, `runsTo_grindSample`: a grind of `bits` then a
  challenge (`fs_grind_squeeze`) is `Fs.grindSqueeze`, reading the nonce unless `bits = 0`.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile Iop Snark LeanVM.Protocol.Verifier
  Common Common.Transcript

@[expose] public section

/-! ## The operations -/

/-- The cells of the permutation input: the rate cells of the waiting scalars, then the state's
`capOf`. -/
theorem stateOfCells_carried (S : KeccakState) (pend : List (E × ℕ)) :
    stateOfCells (cells13 (rateOf pend ++ capOf S)) false = duplexInput ⟨S, pend, none⟩ := by
  apply Keccak.stateOfCells_duplex
  · intro c hc
    simp only [cells13, rateOf]
    rw [List.getD_append _ _ _ _ (by simpa using hc), List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hc]
    rfl
  · intro c hc
    fin_cases c <;> simp_all [cells13, rateOf, capOf]

/-- **The guest's permutation of a sponge is the carried sponge's**: the rate cells of the waiting
scalars and the state's `capOf` permute to `Fs.perm`. -/
theorem permOf_carried (S : KeccakState) (pend : List (E × ℕ)) :
    permOf (rateOf pend ++ capOf S) = (⟨S, pend⟩ : Fs).perm := by
  rw [permOf, stateOfCells_carried]
  rfl

/-- Two states with one `capOf` permute alike. -/
theorem perm_congr_capOf {S S' : KeccakState} (h : capOf S = capOf S') (pend : List (E × ℕ)) :
    (⟨S, pend⟩ : Fs).perm = (⟨S', pend⟩ : Fs).perm := by
  rw [← permOf_carried, ← permOf_carried, h]

/-- **The carried sponge permutes as the Spec's.** -/
theorem perm_eq {s : Fs} {sp : Sponge} (h : s.Carries sp) : keccakF1600 (duplexInput sp) = s.perm := by
  obtain ⟨st, p, g⟩ := sp
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h2 h3
  exact perm_congr_capOf h1 _

/-- The thirteen cells a permutation from five loaded words `ws` reads: the waiting scalars' rate
cells, then the words. -/
def loadedCells (pend : List (E × ℕ)) (ws : List E) (c : Fin 13) : E :=
  if c.val < 8 then Keccak.rateCell pend c.val else ws.getD (c.val - 8) 0

theorem stateOfCells_loadedCells (ws : List E) (pend : List (E × ℕ)) :
    stateOfCells (loadedCells pend ws) false = duplexInput ⟨ofCap ws, pend, none⟩ := by
  kernel_rfl

/-- The words of a permutation's five loads permute as a state of them (`ofCap`). -/
theorem stateOfCells_ofCap (ws : List E) (pend : List (E × ℕ)) :
    stateOfCells (cells13 (rateOf pend ++ ws)) false = duplexInput ⟨ofCap ws, pend, none⟩ := by
  have h : cells13 (rateOf pend ++ ws) = loadedCells pend ws := by
    funext c
    unfold cells13 loadedCells
    split
    · rw [List.getD_append _ _ _ _ (by simpa [rateOf] using ‹_›), List.getD_eq_getElem?_getD,
        rateOf, List.getElem?_map, List.getElem?_range ‹_›]
      rfl
    · rw [List.getD_append_right _ _ _ _ (by simp [rateOf]; omega)]
      simp [rateOf]
  rw [h, stateOfCells_loadedCells]

/-- **A permutation from five loaded words** is the carried sponge's of `ofCap` of them. -/
theorem permOf_ofCap (ws : List E) (pend : List (E × ℕ)) :
    permOf (rateOf pend ++ ws) = (⟨ofCap ws, pend⟩ : Fs).perm := by
  rw [permOf, stateOfCells_ofCap]
  rfl

/-- A state's capacity, loaded, is its capacity: `ofCap` of it permutes as the state. -/
theorem capOf_ofCap_capOf (S : KeccakState) : capOf (ofCap (capOf S)) = capOf S := by
  kernel_rfl

/-- The flags of the guest's Fiat-Shamir permutation (`keccak(..., state=sp)`, `fs_perm`): the
state written whole, both layouts even, no value slot. -/
abbrev fsFlags : KeccakFlags := ⟨{ outAll := true }, by decide⟩

/-- **The Fiat-Shamir permutation's relation**: its four slot words are zero and its output run
holds the thirteen cells, in the even layout, of `permOf` of the first thirteen words it reads. -/
theorem keccakHolds_fs {ins outs : List E} :
    KeccakHolds fsFlags ins outs ↔ (∀ k : Fin 4, ins.getD (13 + k.val) 0 = 0) ∧
      ∀ c : Fin 13, outs.getD c.val 0 = cellsOfState (permOf ins) false c := by
  unfold KeccakHolds KeccakWrites keccakInput
  simp only [Bool.false_eq_true, ite_false, KeccakFlagBits.written, ite_true]
  by_cases h : ∀ k : Fin 4, ins.getD (13 + k.val) 0 = 0
  · have h' : ∀ k : Fin 4, cellsOf ins (Fin.natAdd 13 k) = 0 := fun k ↦ h k
    have hs : (fun c : Fin 13 ↦ cellsOf ins (c.castLE (by decide))) = cells13 ins := rfl
    simp [h', hs, permOf]
    exact fun _ k ↦ by simpa [List.getD_eq_getElem?_getD] using h k
  · have h' : ¬∀ k : Fin 4, cellsOf ins (Fin.natAdd 13 k) = 0 := fun h' ↦ h fun k ↦ h' k
    simp [h']
    exact fun hk ↦ absurd (fun k ↦ by simpa [List.getD_eq_getElem?_getD] using hk k) h

/-- **`fs_perm`'s atom holds** exactly when its four slot values are zero and its thirteen output
values are the cells of `permOf` of its first thirteen input words. -/
theorem holds_keccak_fs {rd : Reader} {σ : Val} {ins outs : List V} (hi : ins.length = 17)
    (ho : outs.length = 13) :
    (Atom.keccak ins outs fsFlags).Holds rd σ ↔
      (∀ k : Fin 4, σ (ins[13 + k.val]'(by omega)) = 0) ∧
        ∀ c : Fin 13, σ (outs[c.val]'(by omega)) = cellsOfState (permOf (ins.map σ)) false c := by
  simp only [Atom.Holds, hi, ho, keccakOutCount, KeccakFlagBits.written, ite_true, true_and,
    keccakHolds_fs]
  refine and_congr (forall_congr' fun k ↦ ?_) (forall_congr' fun c ↦ ?_)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    rfl

/-- **`Fs.absorb` is `absorb`.** -/
theorem carries_absorb {s : Fs} {sp : Sponge} (h : s.Carries sp) (x : E) (t : ℕ) :
    (s.absorb x t).Carries (Id.run (Common.Transcript.absorb (m := Id) keccakF1600 sp x t)) := by
  have hp := perm_eq h
  obtain ⟨h1, h2, h3⟩ := h
  unfold Fs.absorb
  split_ifs with hl
  · rw [Keccak.absorb_id_full sp x t (by rw [h2]; exact hl), hp]
    generalize s.perm = S
    exact ⟨rfl, rfl, h3⟩
  · obtain ⟨st, p, g⟩ := sp
    simp only at h1 h2 h3
    subst h2 h3
    have : Common.Transcript.absorb (m := Id) keccakF1600 ⟨st, s.pend, none⟩ x t =
        ⟨st, s.pend ++ [(x, t)], none⟩ := by
      unfold Common.Transcript.absorb
      rw [ite_eq_right (show ¬ s.pend.length = rateScalars from hl)]
      rfl
    rw [this]
    exact ⟨h1, rfl, rfl⟩

/-- **`Fs.squeeze` is `squeeze`.** -/
theorem carries_squeeze {s : Fs} {sp : Sponge} (h : s.Carries sp) :
    (Id.run (Common.Transcript.squeeze (m := Id) keccakF1600 sp)).1 = s.squeeze.1 ∧
      s.squeeze.2.Carries (Id.run (Common.Transcript.squeeze (m := Id) keccakF1600 sp)).2 := by
  have hp := perm_eq h
  rw [Keccak.squeeze_id sp h.2.2, hp]
  simp only [Fs.squeeze]
  generalize s.perm = S
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Sponges with one capacity

A permutation reads only the capacity of the state it continues (`perm_congr_capOf`), so two
sponges with one capacity and one queue (`Fs.Sim`) give the same challenges and, after a
permutation, the same sponge. A function's meaning starts from the words it loaded through its
pointer (`Fs.ofWords`); through a pointer naming `S` that sponge is `Sim` to `⟨S, []⟩`
(`sim_ofWords`). -/

/-- The sponge of the five words a function loads through its pointer, nothing waiting. -/
def Fs.ofWords (ws : List E) : Fs := ⟨ofCap ws, []⟩

/-- Two sponges with one capacity and one queue. -/
def Fs.Sim (s t : Fs) : Prop := capOf s.state = capOf t.state ∧ s.pend = t.pend

theorem Fs.Sim.refl (s : Fs) : s.Sim s := ⟨rfl, rfl⟩

theorem Fs.Sim.symm {s t : Fs} (h : s.Sim t) : t.Sim s := ⟨h.1.symm, h.2.symm⟩

theorem Fs.Sim.trans {s t u : Fs} (h : s.Sim t) (h' : t.Sim u) : s.Sim u :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem Fs.Sim.perm {s t : Fs} (h : s.Sim t) : s.perm = t.perm := by
  obtain ⟨S, p⟩ := s
  obtain ⟨T, q⟩ := t
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  subst h2
  exact perm_congr_capOf h1 p

theorem Fs.Sim.absorb {s t : Fs} (h : s.Sim t) (x : E) (tag : ℕ) :
    (s.absorb x tag).Sim (t.absorb x tag) := by
  unfold Fs.absorb
  rw [h.2]
  split
  · rw [h.perm]
    exact Fs.Sim.refl _
  · exact ⟨h.1, rfl⟩

theorem Fs.Sim.absorbAll {s t : Fs} (h : s.Sim t) (xs : List E) (tag : ℕ) :
    (s.absorbAll xs tag).Sim (t.absorbAll xs tag) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons x xs ih => exact ih (h.absorb x tag)

theorem Fs.Sim.squeeze {s t : Fs} (h : s.Sim t) : s.squeeze = t.squeeze := by
  simp only [Fs.squeeze, h.perm]

theorem Fs.Sim.squeezeN {s t : Fs} (h : s.Sim t) (n : ℕ) :
    (s.squeezeN n).1 = (t.squeezeN n).1 ∧ (s.squeezeN n).2.Sim (t.squeezeN n).2 := by
  cases n with
  | zero => exact ⟨rfl, h⟩
  | succ n =>
    simp only [Fs.squeezeN, h.squeeze]
    exact ⟨trivial, Fs.Sim.refl _⟩

theorem Fs.Sim.nonceState {s t : Fs} (h : s.Sim t) (n : E) : s.nonceState n = t.nonceState n :=
  (h.absorb n dsPowNonce).perm

theorem Fs.Sim.grindSqueeze {s t : Fs} (h : s.Sim t) (bits : ℕ) (n : E) :
    s.grindSqueeze bits n = t.grindSqueeze bits n := by
  simp only [Fs.grindSqueeze, h.squeeze, h.nonceState]

theorem Fs.Sim.grindOk {s t : Fs} (h : s.Sim t) (bits : ℕ) (n : E) :
    s.GrindOk bits n ↔ t.GrindOk bits n := by
  simp only [Fs.GrindOk, h.nonceState]

/-- **The words loaded through a pointer naming `S`** are a sponge `Sim` to `S`'s. -/
theorem sim_ofWords (S : KeccakState) : (Fs.ofWords (capOf S)).Sim ⟨S, []⟩ :=
  ⟨capOf_ofCap_capOf S, rfl⟩

/-- A pointer names a sponge through its capacity alone. -/
theorem PtrOf.congr {rd : Reader} {p : E} {S S' : KeccakState} (h : PtrOf rd p S)
    (hc : capOf S = capOf S') : PtrOf rd p S' := by
  rw [PtrOf, ← hc]
  exact h

/-! ## Composing runs -/

theorem prog_bind_eq {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) : p >>= f =
    p.bind f := rfl

theorem run_bind {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (st :
    TypedState) :
    runId (p.bind f) st = (runId p st).bind (fun r => runId (f r.1) r.2) :=
  runTyped_bind keccak256 keccakF1600 p f st

theorem runsTo_ret {α : Type} (a : α) (s : Fs) : RunsTo (pure a : VerifierProgram α) s [] a s :=
  fun sp h _ _ _ => ⟨sp, h, rfl⟩

theorem RunsTo.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β} {s s1 s2 : Fs}
    {xs ys : List E}
    {a : α} {b : β} (h1 : RunsTo p s xs a s1) (h2 : RunsTo (f a) s1 ys b s2) :
    RunsTo (p >>= f) s (xs ++ ys) b s2 := by
  intro sp hs rest os roots
  obtain ⟨sp1, hs1, e1⟩ := h1 sp hs (ys ++ rest) os roots
  obtain ⟨sp2, hs2, e2⟩ := h2 sp1 hs1 rest os roots
  refine ⟨sp2, hs2, ?_⟩
  rw [prog_bind_eq, run_bind, List.append_assoc, e1]
  exact e2

theorem RunsTo.of_eq {α : Type} {p : VerifierProgram α} {s s' t t' : Fs} {xs xs' : List E} {a
    a' : α}
    (h : RunsTo p s xs a t) (hs : s = s') (hx : xs = xs') (ha : a = a') (ht : t = t') :
    RunsTo p s' xs' a' t' := by
  subst hs hx ha ht; exact h

/-- A run depends on the sponge it starts from only through its capacity and waiting scalars. -/
theorem RunsTo.congr_start {α : Type} {p : VerifierProgram α} {s s0 t : Fs} {xs : List E} {a : α}
    (h : RunsTo p s xs a t) (hc : capOf s0.state = capOf s.state) (hp : s0.pend = s.pend) :
    RunsTo p s0 xs a t :=
  fun sp hs ↦ h sp ⟨hs.1.trans hc, hs.2.1.trans hp, hs.2.2⟩

/-- A run's final sponge matters only through its capacity and waiting scalars. -/
theorem RunsTo.congr_end {α : Type} {p : VerifierProgram α} {s t t0 : Fs} {xs : List E} {a : α}
    (h : RunsTo p s xs a t) (hc : capOf t.state = capOf t0.state) (hp : t.pend = t0.pend) :
    RunsTo p s xs a t0 := by
  intro sp hs rest os roots
  obtain ⟨sp', h1, h2⟩ := h sp hs rest os roots
  exact ⟨sp', ⟨h1.1.trans hc, h1.2.1.trans hp, h1.2.2⟩, h2⟩

/-- **A run from the words loaded through a pointer naming `S`** is a run from `S`. -/
theorem RunsTo.of_ofCap {α : Type} {p : VerifierProgram α} {S : KeccakState} {pend : List (E × ℕ)}
    {t : Fs} {xs : List E} {a : α} (h : RunsTo p ⟨ofCap (capOf S), pend⟩ xs a t) :
    RunsTo p ⟨S, pend⟩ xs a t :=
  h.congr_start (capOf_ofCap_capOf S).symm rfl

/-- A run from a sponge is a run from any `Sim` one. -/
theorem RunsTo.sim {α : Type} {p : VerifierProgram α} {s s0 t t0 : Fs} {xs : List E} {a : α}
    (h : RunsTo p s xs a t) (hs : s0.Sim s) (ht : t.Sim t0) : RunsTo p s0 xs a t0 :=
  (h.congr_start hs.1 hs.2).congr_end ht.1 ht.2

/-! ## The steps -/

/-- **A read** absorbs the stream word with `dsObserve`. -/
theorem runsTo_readE (s : Fs) (x : E) : RunsTo VerifierProgram.readScalar s [x] x (s.absorb x
    dsObserve) := by
  intro sp hs rest os roots
  obtain ⟨st, p, g⟩ := sp
  have h3 : g = none := hs.2.2
  subst h3
  exact ⟨_, carries_absorb hs x dsObserve, rfl⟩

/-- **A sample** squeezes. -/
theorem runsTo_sampleE (s : Fs) : RunsTo VerifierProgram.sampleChallenge s [] s.squeeze.1
    s.squeeze.2 := by
  intro sp hs rest os roots
  obtain ⟨e1, e2⟩ := carries_squeeze hs
  refine ⟨_, e2, ?_⟩
  simp only [runId, VerifierProgram.sampleChallenge, runTyped, List.nil_append]
  rw [← e1]
  rfl

theorem runsTo_readN (s : Fs) (xs : List E) :
    RunsTo (VerifierProgram.readScalars xs.length) s xs xs (s.absorbAll xs dsObserve) := by
  induction xs generalizing s with
  | nil => exact runsTo_ret _ _
  | cons x xs ih =>
    have h := (runsTo_readE s x).bind (f := fun x => do let xs ← VerifierProgram.readScalars xs.length; return x :: xs)
      ((ih (s.absorb x dsObserve)).bind (f := fun xs => (pure (x :: xs) : VerifierProgram (List E)))
        (runsTo_ret (x :: xs) _))
    simpa [VerifierProgram.readScalars, Fs.absorbAll, List.foldl] using h

theorem runsTo_sampleN (n : ℕ) (s : Fs) :
    RunsTo (VerifierProgram.sampleChallenges n) s [] (s.squeezeN n).1 (s.squeezeN n).2 := by
  induction n generalizing s with
  | zero => exact runsTo_ret _ _
  | succ n ih =>
    have h := (runsTo_sampleE s).bind (f := fun x => do let xs ← VerifierProgram.sampleChallenges n; return x :: xs)
      ((ih s.squeeze.2).bind (f := fun xs => (pure (s.squeeze.1 :: xs) : VerifierProgram (List E)))
        (runsTo_ret _ _))
    simpa [VerifierProgram.sampleChallenges, Fs.squeezeN] using h

/-! ## Through a ground challenge -/

theorem RunsToG.bindFrom {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {s s2 : Fs} {xs ys : List E} {a : α} {b : β} {S : KeccakState} {c : E}
    (h1 : RunsToG p s xs a S c) (h2 : RunsFromG (f a) S c ys b s2) :
    RunsTo (p >>= f) s (xs ++ ys) b s2 := by
  intro sp hs rest os roots
  obtain ⟨sp1, hs1, e1⟩ := h1 sp hs (ys ++ rest) os roots
  obtain ⟨sp2, hs2, e2⟩ := h2 sp1 hs1 rest os roots
  refine ⟨sp2, hs2, ?_⟩
  rw [prog_bind_eq, run_bind, List.append_assoc, e1]
  exact e2

theorem RunsFromG.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {s1 s2 : Fs} {xs ys : List E} {a : α} {b : β} {S : KeccakState} {c : E}
    (h1 : RunsFromG p S c xs a s1) (h2 : RunsTo (f a) s1 ys b s2) :
    RunsFromG (p >>= f) S c (xs ++ ys) b s2 := by
  intro sp hs rest os roots
  obtain ⟨sp1, hs1, e1⟩ := h1 sp hs (ys ++ rest) os roots
  obtain ⟨sp2, hs2, e2⟩ := h2 sp1 hs1 rest os roots
  refine ⟨sp2, hs2, ?_⟩
  rw [prog_bind_eq, run_bind, List.append_assoc, e1]
  exact e2

/-- The Spec's grind, at any hash and permutation: the nonce absorbed, the permutation, its lane
`2` checked and its challenge ground (stated over a variable `F`, so that `rfl` cannot unfold
Keccak-f). -/
theorem runWithHash_grind (H : List UInt8 → Digest256) (F : KeccakState → KeccakState) (bits : ℕ)
    {α : Type} (k : VerifierProgram α) (st : KeccakState) (p : List (E × ℕ)) (n : E)
    (rest : List E) (os : List (List Opening)) (roots : List (Digest256 × ℕ × ℕ × ℕ)) :
    runTyped (m := Id) H F (.grind bits k) ⟨⟨st, p, none⟩, n :: rest, os, roots⟩ =
      if powOk bits (Keccak.lane (F (duplexInput
          (Id.run (Common.Transcript.absorb (m := Id) F ⟨st, p, none⟩ n dsPowNonce)))) 2) = true then
        runTyped (m := Id) H F k ⟨⟨F (duplexInput
          (Id.run (Common.Transcript.absorb (m := Id) F ⟨st, p, none⟩ n dsPowNonce))), [],
          some (challengeOf (F (duplexInput
            (Id.run (Common.Transcript.absorb (m := Id) F ⟨st, p, none⟩ n dsPowNonce)))))⟩, rest, os, roots⟩
      else none := rfl

/-- The Spec's grind from a carried sponge (`absorbNonce`): the nonce absorbed, the permutation,
its lane `2` checked and its challenge ground. -/
theorem run_grind_carried (bits : ℕ) {α : Type} (k : VerifierProgram α) {s : Fs} {sp : Sponge}
    (hs : s.Carries sp) (n : E) (rest : List E) (os : List (List Opening))
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) :
    runId (.grind bits k) ⟨sp, n :: rest, os, roots⟩ =
      if powOk bits (Keccak.lane (s.nonceState n) 2) = true then
        runId k ⟨⟨s.nonceState n, [], some (challengeOf (s.nonceState n))⟩, rest, os, roots⟩
      else none := by
  have ha := carries_absorb hs n dsPowNonce
  have hp := perm_eq ha
  obtain ⟨st, p, g⟩ := sp
  have h3 : g = none := hs.2.2
  subst h3
  rw [Fs.nonceState, runId, runWithHash_grind, hp]

/-- **A proof of work** of `bits ≠ 0`: the nonce read, absorbed with `dsPowNonce` and permuted,
`powOk` of the permutation's lane `2`; the permutation's challenge is ground. -/
theorem runsToG_grind {bits : ℕ} (hb : bits ≠ 0) (s : Fs) (n : E)
    (hok : powOk bits (Keccak.lane (s.nonceState n) 2) = true) :
    RunsToG (VerifierProgram.grindProofOfWork bits) s [n] () (s.nonceState n)
      (challengeOf (s.nonceState n)) := by
  intro sp hs rest os roots
  refine ⟨⟨s.nonceState n, [], some (challengeOf (s.nonceState n))⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  rw [VerifierProgram.grindProofOfWork, ite_eq_right hb, List.cons_append, List.nil_append,
    run_grind_carried bits _ hs n rest os roots, ite_eq_left hok]
  rfl

/-- **A sample returns the ground challenge.** -/
theorem runsFromG_sample (S : KeccakState) (c : E) :
    RunsFromG VerifierProgram.sampleChallenge S c [] c ⟨S, []⟩ := by
  intro sp hs rest os roots
  obtain ⟨st, p, g⟩ := sp
  obtain ⟨h1, h2, h3⟩ := hs
  simp only at h1 h2 h3
  subst h2 h3
  exact ⟨_, ⟨h1, rfl, rfl⟩, rfl⟩

/-- A grind of `bits` then a challenge (`fs_grind_squeeze`). -/
def grindSample (bits : ℕ) : VerifierProgram E := do
  VerifierProgram.grindProofOfWork bits
  VerifierProgram.sampleChallenge

/-- The stream words `grindSample bits` reads: the nonce, unless `bits = 0`. -/
def grindWords (bits : ℕ) (n : E) : List E := if bits = 0 then [] else [n]

/-- **A grind then a challenge is `Fs.grindSqueeze`**: at zero bits a plain squeeze, otherwise the
nonce's permutation, its challenge and state, when its proof of work passes. -/
theorem runsTo_grindSample (bits : ℕ) (s : Fs) (n : E) (hok : s.GrindOk bits n) :
    RunsTo (grindSample bits) s (grindWords bits n) (s.grindSqueeze bits n).1
      (s.grindSqueeze bits n).2 := by
  by_cases hb : bits = 0
  · subst hb
    exact runsTo_sampleE s
  · have hok' : powOk bits (Keccak.lane (s.nonceState n) 2) = true := hok.resolve_left hb
    have h := (runsToG_grind hb s n hok').bindFrom
      (f := fun _ => VerifierProgram.sampleChallenge) (runsFromG_sample _ _)
    rw [Fs.grindSqueeze_pos s hb n]
    simpa [grindWords, grindSample, hb] using h

/-! ## Cells of waiting scalars and permutations -/

/-- The rate cells of the waiting scalars, scalar by scalar (`Keccak.scalarCells`). -/
def pendCells (pend : List (E × ℕ)) : List E :=
  pend.flatMap fun p => [(Keccak.scalarCells p.1 p.2).1, (Keccak.scalarCells p.1 p.2).2]

/-- The rate cells of up to four waiting scalars: their cells, then zeros. -/
theorem rateOf_eq_cells (pend : List (E × ℕ)) (h : pend.length ≤ 4) :
    rateOf pend = pendCells pend ++ List.replicate (8 - 2 * pend.length) 0 := by
  match pend, h with
  | [], _ => simp [rateOf, List.range_succ, Keccak.rateCell, Common.Transcript.pendingLanes, pendCells,
      zero_eq_ofLimbs]
  | [a], _ => simp [rateOf, List.range_succ, Keccak.rateCell, Common.Transcript.pendingLanes, pendCells,
      Keccak.scalarCells, zero_eq_ofLimbs, ofLimbs_limb]
  | [a, b], _ => simp [rateOf, List.range_succ, Keccak.rateCell, Common.Transcript.pendingLanes, pendCells,
      Keccak.scalarCells, zero_eq_ofLimbs, ofLimbs_limb]
  | [a, b, c], _ => simp [rateOf, List.range_succ, Keccak.rateCell, Common.Transcript.pendingLanes,
      pendCells, Keccak.scalarCells, zero_eq_ofLimbs, ofLimbs_limb]
  | [a, b, c, d], _ => simp [rateOf, List.range_succ, Keccak.rateCell, Common.Transcript.pendingLanes,
      pendCells, Keccak.scalarCells, ofLimbs_limb]

/-- Absorbing below a full queue appends. -/
theorem absorbAll_short (s : Fs) (xs : List E) (t : ℕ) (h : s.pend.length + xs.length ≤ 4) :
    s.absorbAll xs t = ⟨s.state, s.pend ++ xs.map (·, t)⟩ := by
  induction xs generalizing s with
  | nil => simp [Fs.absorbAll]
  | cons x xs ih =>
    simp only [List.length_cons] at h
    have hl : s.pend.length ≠ rateScalars := by unfold rateScalars; omega
    simp only [Fs.absorbAll, List.foldl_cons] at ih ⊢
    rw [show s.absorb x t = ⟨s.state, s.pend ++ [(x, t)]⟩ by simp [Fs.absorb, hl],
      ih _ (by simp; omega)]
    simp

/-- A sponge's next permutation, its cells written out. -/
theorem perm_eq_cells (s : Fs) (h : s.pend.length ≤ 4) :
    s.perm = permOf (pendCells s.pend ++ List.replicate (8 - 2 * s.pend.length) 0 ++ capOf s.state) := by
  rw [← rateOf_eq_cells _ h, permOf_carried]

end
end LeanVM.Guest.Functions
