/-
  LeanVM.Protocol.EndToEnd.Sound.Moves

  The prover moves a verifier program allows: a structural predicate on programs of the verifier
  language (the bits of its proofs of work, whether it reads commitments, what it returns, and
  that a challenge follows each proof of work), its rules, and its instances on every phase of
  leanVM's verifier program.
-/

module

public import LeanVM.Protocol.Compile.SpecRules.Grind
import LeanVM.Protocol.Verifier.Phases
public import LeanVM.Protocol.Verifier.BusEv
import LeanVM.Facts.Layout
public import LeanVM.Protocol.Verifier.KeccakPack
public import LeanVM.Protocol.Compile.Spec
import LeanVM.ToMathlib.List
public import LeanVM.Protocol.RunWithHash

/-!
# The prover moves of the leanVM verifier

`Moves g c Q G p` says that every proof of work `p` checks has its bits in `g` and is followed at
once by a challenge, inside `p` or, where `p` returns right after it a value satisfying `G`, by
the follower; that `p` reads a commitment only if `c` holds; and that every value `p` returns
satisfies `Q`. It is structural, with no arithmetic, and composes through `bind` (`Moves.seq`):
the follower of a return right after a proof of work must start with a challenge
(`VerifierProgram.StartsSample`). It survives along histories (`Moves.after`). Its uses:

* `Moves.grindThenSample`: a whole program whose returns need no follower (`G := False`) has
  `GrindThenSample`, the property the random-oracle theorem's grind step reads
  (`LeanVM.Protocol.Compile.Prog`): the challenge after a proof of work is drawn by the grind's own
  permutation;
* `Moves.reach_commits`: a sub-program that reads no commitment (`c := False`) adds none to a run,
  so the words its openings answer from are the ones committed before it;
* `Moves.grindBits_le`: on a program whose proofs of work have at most `B` bits, every reachable
  history ends with a proof of work of at most `B` bits.

The instances follow `leanVmVerifierProgram` (`Statement/Verifier/Lib.lean`) phase by phase. The
only proofs of work are WHIR's query grinds, of `grindCap` bits (`Whir.queryGrindingBits`), each
followed by its level's first query sample (every deployed level queries, `ladder_queries_pos`).
Every other phase grinds nothing, so its moves hold at every bound; the opening's hold at every
bound `B ≥ grindCap` (`moves_*_le`), and the `G64` forms are those at `B = 64`, the cap at which the
random-oracle theorem discounts a group (`grindBits_le_of_reachable`).

`Rows Q p` is the like predicate for the rows a proof carries of a commitment's leaves: every
commitment of `p` carries at most a leaf's width (the stack's its committed lanes, a deeper
level's the whole leaf), so the whole program has `RowsFit` (`rows_leanVmProgram`), which the
random-oracle theorem's opening step reads.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram

@[expose] public section

variable {α β : Type}

/-! ## The predicate -/

/-- Every prover move of `p` is allowed, every proof of work followed by a challenge, and every
return satisfies `Q`: see the module docstring. -/
def Moves (g : ℕ → Prop) (c : Prop) (Q G : α → Prop) : VerifierProgram α → Prop
  | .ret a => Q a
  | .fail => True
  | .read k => ∀ x, Moves g c Q G (k x)
  | .sample k => ∀ x, Moves g c Q G (k x)
  | .grind b k => g b ∧ k.StartsSample G ∧ Moves g c Q G k
  | .commit _ _ _ k => c ∧ Moves g c Q G k
  | .query _ _ k => ∀ rows, Moves g c Q G (k rows)

/-- The moves of a phase that returns anything and may end on a proof of work. -/
abbrev MovesOK (g : ℕ → Prop) (c : Prop) (p : VerifierProgram α) : Prop :=
  Moves g c (fun _ ↦ True) (fun _ ↦ True) p

namespace Moves

variable {g : ℕ → Prop} {c : Prop} {Q G : α → Prop}

/-- Monotonicity. -/
theorem mono {g' : ℕ → Prop} {c' : Prop} {Q' G' : α → Prop} (hg : ∀ b, g b → g' b)
    (hc : c → c') (hQ : ∀ a, Q a → Q' a) (hG : ∀ a, G a → G' a) :
    ∀ {p : VerifierProgram α}, Moves g c Q G p → Moves g' c' Q' G' p
  | .ret a, h => hQ a h
  | .fail, _ => trivial
  | .read _, h => fun x ↦ mono hg hc hQ hG (h x)
  | .sample _, h => fun x ↦ mono hg hc hQ hG (h x)
  | .grind b _, h => ⟨hg b h.1, h.2.1.mono hG, mono hg hc hQ hG h.2.2⟩
  | .commit _ _ _ _, h => ⟨hc h.1, mono hg hc hQ hG h.2⟩
  | .query _ _ _, h => fun rows ↦ mono hg hc hQ hG (h rows)

/-- **Sequencing**: the follower runs on every value `p` returns, and starts with a challenge
where `p` returns right after a proof of work. -/
theorem bind {Q' G' : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : Moves g c Q G p) (hf : ∀ a, Q a → Moves g c Q' G' (f a))
    (hs : ∀ a, Q a → G a → (f a).StartsSample G') : Moves g c Q' G' (p.bind f) := by
  induction p with
  | ret a => exact hf a hp
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun x ↦ ih x (hp x)
  | grind b k ih =>
    refine ⟨hp.1, ?_, ih hp.2.2⟩
    obtain ⟨-, hk, hm⟩ := hp
    cases k with
    | sample k' => trivial
    | ret a => exact hs a hm hk
    | _ => exact hk.elim
  | commit ht w r k ih => exact ⟨hp.1, ih hp.2⟩
  | query i ps k ih => exact fun rows ↦ ih rows (hp rows)

/-- Sequencing in `do` notation. -/
theorem seq {Q' G' : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : Moves g c Q G p) (hf : ∀ a, Q a → Moves g c Q' G' (f a))
    (hs : ∀ a, Q a → G a → (f a).StartsSample G') : Moves g c Q' G' (p >>= f) :=
  bind hp hf hs

/-- Sequencing after a part that never returns right after a proof of work. -/
theorem seq' {Q' G' : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : Moves g c Q (fun _ ↦ False) p) (hf : ∀ a, Q a → Moves g c Q' G' (f a)) :
    Moves g c Q' G' (p >>= f) :=
  bind hp hf fun _ _ h ↦ h.elim

theorem fail : Moves g c Q G (VerifierProgram.fail : VerifierProgram α) := trivial

theorem pure {a : α} (h : Q a) : Moves g c Q G (Pure.pure a : VerifierProgram α) := h

theorem ret {a : α} (h : Q a) : Moves g c Q G (VerifierProgram.ret a) := h

theorem readE {G : E → Prop} : Moves g c (fun _ ↦ True) G readScalar := fun _ ↦ trivial

theorem sampleE {G : E → Prop} : Moves g c (fun _ ↦ True) G sampleChallenge := fun _ ↦ trivial

/-- `n` reads, `n` values. -/
theorem readN : ∀ n, Moves g c (fun xs ↦ xs.length = n) (fun _ ↦ False) (readScalars n)
  | 0 => rfl
  | n + 1 => seq' readE fun _ _ ↦ seq' (readN n) fun xs hxs ↦ by
      change (_ :: xs).length = n + 1
      rw [List.length_cons, hxs]

/-- `n` samples, `n` values. -/
theorem sampleN : ∀ n, Moves g c (fun xs ↦ xs.length = n) (fun _ ↦ False) (sampleChallenges n)
  | 0 => rfl
  | n + 1 => seq' sampleE fun _ _ ↦ seq' (sampleN n) fun xs hxs ↦ by
      change (_ :: xs).length = n + 1
      rw [List.length_cons, hxs]

/-- A check. -/
theorem require (q : Prop) [Decidable q] :
    Moves g c (fun _ ↦ q) (fun _ ↦ False) (VerifierProgram.require q) := by
  unfold VerifierProgram.require
  split
  · exact ‹q›
  · trivial

/-- A pure step that may fail returns the option's value. -/
theorem liftOption (o : Option α) : Moves g c (fun a ↦ o = some a) (fun _ ↦ False)
    (Verifier.liftOption o) := by
  cases o
  · trivial
  · rfl

/-- A pure step that may fail, its value unconstrained. -/
theorem liftAny (o : Option α) : Moves g c (fun _ ↦ True) G (Verifier.liftOption o) :=
  (liftOption o).mono (fun _ h ↦ h) id (fun _ _ ↦ trivial) (fun _ h ↦ h.elim)

/-- A proof of work. -/
theorem grindP {b : ℕ} (hb : b ≠ 0 → g b) :
    Moves g c (fun _ ↦ True) (fun _ ↦ True) (grindProofOfWork b) := by
  unfold grindProofOfWork
  split_ifs with h
  · trivial
  · exact ⟨hb h, trivial, trivial⟩

/-- A commitment. -/
theorem commitP (hc : c) (ht w r : ℕ) :
    Moves g c (fun _ ↦ True) (fun _ ↦ False) (readCommitment ht w r) := ⟨hc, trivial⟩

/-- An opening. -/
theorem queryP (i : ℕ) (ps : List ℕ) :
    Moves g c (fun _ ↦ True) (fun _ ↦ False) (queryOpenings i ps) := fun _ ↦ trivial

/-- A conditional. -/
theorem ite {q : Prop} [Decidable q] {p p' : VerifierProgram α} (hp : q → Moves g c Q G p)
    (hp' : ¬ q → Moves g c Q G p') : Moves g c Q G (if q then p else p') := by
  split
  · exact hp ‹_›
  · exact hp' ‹_›

/-! ## Challenges first -/

theorem startsSample_sampleChallenge {R : β → Prop} (k : E → VerifierProgram β) :
    (sampleChallenge >>= k).StartsSample R := trivial

theorem startsSample_sampleChallenges {R : β → Prop} {n : ℕ} (hn : n ≠ 0)
    (k : List E → VerifierProgram β) : (sampleChallenges n >>= k).StartsSample R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  trivial

/-! ## Along histories -/

/-- The program after a history of an allowed program is allowed. -/
theorem after {p : VerifierProgram α} (hp : Moves g c Q G p) :
    ∀ {l : List Ev} {q : VerifierProgram α}, p.after l = some q → Moves g c Q G q := by
  induction p with
  | ret a | fail =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp [VerifierProgram.after] at h
  | read k ih | sample k ih | query i ps k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact ih _ (hp _) h
  | grind b k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hp.2.2 h
      · cases h
  | commit ht w r k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hp.2 h
      · cases h

/-- **A challenge follows every proof of work** of a program that never returns right after one. -/
theorem grindThenSample {P : VerifierProgram α} (hP : Moves g c Q (fun _ ↦ False) P) :
    GrindThenSample P := by
  intro l b k h
  have hs := (hP.after h).2.1
  cases k with
  | sample k' => exact ⟨k', rfl⟩
  | ret a => exact hs.elim
  | _ => exact hs.elim

/-- The commitments of a history extended by one event. -/
private theorem commits_snoc (l : List Ev) (e : Ev) :
    commits (l ++ [e]) = commits l ++ commits [e] := by
  induction l with
  | nil => rfl
  | cons e' l ih => cases e' <;> simp [commits, ih]

/-- A program without commitments commits nothing along a run. -/
theorem reach_commits {p : VerifierProgram α} (hp : Moves g False Q G p) {h₀ l : List Ev}
    (hl : p.Reach h₀ l) : commits l = [] := by
  induction hl with
  | nil => rfl
  | read x _ _ ih => simp [commits_snoc, ih, commits]
  | sample c _ _ ih => simp [commits_snoc, ih, commits]
  | grind _ _ ih => simp [commits_snoc, ih, commits]
  | commit word _ ha _ _ => exact ((hp.after ha).1).elim
  | query _ _ _ ih => simp [commits_snoc, ih, commits]

/-- Along a reachable history, the last proof of work's bits are at most `B`. -/
theorem grindBits_le {B : ℕ} {P : VerifierProgram α} (hP : Moves (· ≤ B) c Q G P) {h : List Ev}
    (hh : P.Reachable h) : grindBits h ≤ B := by
  cases hh with
  | nil => simp [grindBits]
  | read x _ _ => simp [grindBits]
  | sample x _ _ => simp [grindBits]
  | grind _ ha => simpa [grindBits] using (hP.after ha).1
  | commit word _ _ _ => simp [grindBits]
  | query _ _ _ => simp [grindBits]

end Moves

/-! ## The grinds' widths -/

/-- The proofs of work the leanVM verifier checks: at most `64` bits. -/
abbrev G64 : ℕ → Prop := (· ≤ 64)

/-- The bits of the protocol's only proofs of work, WHIR's query grinds. -/
def grindCap : ℕ := Whir.queryGrindingBits

/-- A grind of at most `grindCap` bits is within the bound (`hb` by `decide`). -/
theorem le_of_le_grindCap {b B : ℕ} (hB : grindCap ≤ B) (hb : b ≤ grindCap) : b ≤ B := hb.trans hB

/-- The phases that commit nothing, as moves of the whole program. -/
theorem Moves.liftTrue {g : ℕ → Prop} {p : VerifierProgram α} {Q : α → Prop}
    (h : Moves g False Q (fun _ ↦ False) p) : Moves g True Q (fun _ ↦ False) p :=
  h.mono (fun _ h ↦ h) False.elim (fun _ h ↦ h) (fun _ h ↦ h)

section Phases

/- The phases' programs are large closed terms; `Moves` is kept folded so that elaborating a
rule's conclusion does not unfold the program it is about. -/
attribute [local irreducible] Moves

/-!
## The phases

Every phase but WHIR's opening grinds nothing, so its moves hold at every bound `g`; the opening's
query grinds have `grindCap` bits, at every bound `B ≥ grindCap` (`moves_*_le`). The forms at `G64`
below are the instances at `64`.
-/

variable {g : ℕ → Prop} {B : ℕ}

/-! ### Sumcheck and the bus -/

theorem moves_sumcheckRoundPoly (count : ℕ) (claim : E) (eq : Option E) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (sumcheckRoundPoly count claim eq) := by
  cases eq with
  | none =>
    exact Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.pure trivial
  | some r => exact Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.pure trivial

theorem moves_sumcheck (count : ℕ) : ∀ (claim : E) (eqs : List (Option E)),
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (sumcheck claim count eqs)
  | _, [] => Moves.pure trivial
  | claim, e :: es =>
    Moves.seq' (moves_sumcheckRoundPoly count claim e) fun _ _ ↦
      Moves.seq' Moves.sampleE fun _ _ ↦
        Moves.seq' (moves_sumcheck count _ es) fun r _ ↦ by
          obtain ⟨point, final⟩ := r
          exact Moves.pure trivial

theorem moves_gkrStep (step : ℕ) (s : GkrState) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (gkrStep step s) := by
  refine Moves.seq' Moves.sampleE fun _ _ ↦ Moves.seq' (moves_sumcheck _ _ _) fun r _ ↦ ?_
  obtain ⟨x, claim⟩ := r
  exact Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.readN _) fun _ _ ↦
    Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
      Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.pure trivial

theorem moves_gkrLayers : ∀ (n : ℕ) (s : GkrState),
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (gkrLayers n s)
  | 0, _ => Moves.pure trivial
  | 1, s => Moves.seq' (moves_gkrStep 1 s) fun t _ ↦ moves_gkrLayers 0 t
  | n + 2, s => by
    simp only [gkrLayers]
    split
    · exact Moves.seq' (moves_gkrStep 1 s) fun t _ ↦ moves_gkrLayers (n + 1) t
    · exact Moves.seq' (moves_gkrStep 2 s) fun t _ ↦ moves_gkrLayers n t

theorem moves_verifyGkrGrandProducts (depth : ℕ) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (verifyGkrGrandProducts depth) :=
  Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
    Moves.seq' (moves_gkrLayers depth _) fun _ _ ↦ Moves.pure trivial

theorem moves_bytecodeShare (weights bytecodeLow : List E) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (bytecodeShare weights bytecodeLow) := by
  refine Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' (moves_sumcheck _ _ _) fun r _ ↦ ?_
  obtain ⟨slotPoint, claim⟩ := r
  exact Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦ Moves.pure trivial

/-- **The bus.** -/
theorem moves_verifyBusBalance (layout : Layout) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (verifyBusBalance layout) := by
  refine Moves.seq' (Moves.require _) fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦
    Moves.seq' Moves.sampleE fun _ _ ↦ Moves.seq' (moves_verifyGkrGrandProducts _) fun r _ ↦ ?_
  obtain ⟨countRoot, point, treeValues⟩ := r
  refine Moves.seq' (Moves.require _) fun _ _ ↦ Moves.seq' (Moves.readN 3) fun _ _ ↦
    Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
      Moves.seq' (moves_bytecodeShare _ _) fun _ _ ↦ Moves.pure trivial

/-- **The bus with its bytecode check**, for a check that makes no prover move. -/
theorem moves_verifyBusBalanceEv {ev : List K → List E → E → VerifierProgram Unit}
    (hb : ∀ w p v, Moves g False (fun _ ↦ True) (fun _ ↦ False) (ev w p v)) (layout : Layout) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (verifyBusBalanceEv ev layout) :=
  Moves.seq' (moves_verifyBusBalance layout) fun _ _ ↦ Moves.seq' (hb _ _ _) fun _ _ ↦
    Moves.pure trivial

/-! ### The sizes, the table sumcheck and the public input -/

/-- **The announced sizes**: reads; the stack has between `minLogStack` and `maxLogStack`
variables, and the layout is the one `buildLayout` gives at the sizes read. -/
theorem moves_readSizes_le (bytecode : List K) :
    Moves g False (fun a ↦ Whir.minLogStack ≤ a.1.stackLog ∧ a.1.stackLog ≤ Whir.maxLogStack ∧
      ∃ logMemory tableRows, buildLayout bytecode logMemory tableRows = some a.1) (fun _ ↦ False)
      (readAnnouncedSizes bytecode) := by
  rw [readAnnouncedSizes_eq]
  exact Moves.seq' (Moves.readN _) fun _ _ ↦ (Moves.liftOption _).mono (fun _ h ↦ h) id
    (fun _ hx ↦ ⟨(sizesOf_spec hx).stack_ge, (sizesOf_spec hx).stack_le, _, _, (sizesOf_spec hx).layout⟩)
    (fun _ h ↦ h)

/-- **The announced sizes**: reads; the stack has at least `minLogStack` variables. -/
theorem moves_readSizes (bytecode : List K) :
    Moves g False (fun a ↦ Whir.minLogStack ≤ a.1.stackLog) (fun _ ↦ False)
      (readAnnouncedSizes bytecode) :=
  (moves_readSizes_le bytecode).mono (fun _ h ↦ h) id (fun _ h ↦ h.1) (fun _ h ↦ h)

theorem moves_tableTerms (constraintPowers formPowers point : List E) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E),
      Moves g False (fun _ ↦ True) (fun _ ↦ False)
        (tableTerms constraintPowers formPowers point rows cursor final)
  | [], _, _ => Moves.pure trivial
  | (table, height, forms, weight) :: rest, cursor, final =>
    Moves.seq' (Moves.readN _) fun _ _ ↦
      Moves.seq' (moves_tableTerms constraintPowers formPowers point rest _ _) fun r _ ↦ by
        obtain ⟨final, rows⟩ := r
        exact Moves.pure trivial

theorem moves_tableSumcheck (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False)
      (tableSumcheck heights busForms constraintPowers formPowers equalityPoint target) := by
  refine Moves.seq' (moves_sumcheck _ _ _) fun r _ ↦ ?_
  obtain ⟨challenges, claim⟩ := r
  refine Moves.seq' (moves_tableTerms _ _ _ _ _ _) fun r _ ↦ ?_
  obtain ⟨final, evaluations⟩ := r
  exact Moves.seq' (Moves.require _) fun _ _ ↦ Moves.pure trivial

theorem moves_tablePhase (layout : Layout) (bus : BusResult) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (tablePhase layout bus) :=
  Moves.seq' Moves.sampleE fun _ _ ↦ moves_tableSumcheck _ _ _ _ _ _

theorem moves_publicInputPhase (layout : Layout) (publicInput : Digest256) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (publicInputPhase layout publicInput) := by
  rw [publicInputPhase_eq]
  exact Moves.seq' Moves.sampleE fun _ _ ↦ Moves.liftAny _

/-! ### The Keccak reduction and ring switching -/

theorem moves_keccakPackRounds : ∀ (rs : List E) (value : E),
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (keccakPackRounds rs value)
  | [], _ => Moves.pure trivial
  | r :: rs, value =>
    Moves.seq' (moves_sumcheckRoundPoly _ _ _) fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
      Moves.seq' (moves_keccakPackRounds rs _) fun r _ ↦ by
        obtain ⟨value, point⟩ := r
        exact Moves.pure trivial

theorem moves_verifyKeccakLayer (logSteps step : ℕ) (claim : KeccakClaim) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (verifyKeccakLayer logSteps step claim) := by
  rw [verifyKeccakLayer_packed]
  refine Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
    Moves.seq' Moves.sampleE fun _ _ ↦ Moves.seq' (moves_keccakPackRounds _ _) fun r _ ↦ ?_
  obtain ⟨value, point⟩ := r
  refine Moves.seq' (moves_sumcheck _ _ _) fun r _ ↦ ?_
  obtain ⟨localPoint, value⟩ := r
  exact Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
    Moves.seq' Moves.sampleE fun _ _ ↦ Moves.pure trivial

theorem moves_keccakLayers (logSteps : ℕ) :
    ∀ (steps : List ℕ) (claim : KeccakClaim),
      Moves g False (fun _ ↦ True) (fun _ ↦ False) (keccakLayers logSteps steps claim)
  | [], _ => Moves.pure trivial
  | step :: steps, claim =>
    Moves.seq' (moves_verifyKeccakLayer logSteps step claim) fun c _ ↦
      moves_keccakLayers logSteps steps c

/-- **The Keccak reduction.** -/
theorem moves_verifyKeccak (logSteps : ℕ) (inst : List E) (output inputs : List E × E) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (verifyKeccak logSteps inst output inputs) := by
  refine Moves.seq' (Moves.sampleN _) fun segment _ ↦ Moves.seq' Moves.readE fun committed _ ↦ ?_
  refine Moves.seq' (moves_keccakLayers _ _ _) fun claim _ ↦
    Moves.seq' Moves.sampleE fun gamma _ ↦ Moves.seq' (moves_sumcheck _ _ _) fun r _ ↦ ?_
  obtain ⟨point, value⟩ := r
  exact Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
    Moves.pure trivial

/-- **The batch of the `KECCAK` table's claims**: its samples. -/
theorem moves_keccakClaims (out input : List E) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (keccakClaims out input) := by
  unfold keccakClaims
  exact Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.pure trivial

theorem moves_keccakPhase (layout : Layout) (evaluations : List (List E × List E)) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (keccakPhase layout evaluations) := by
  unfold keccakPhase
  split
  refine Moves.seq' (moves_keccakClaims _ _) fun r _ ↦ ?_
  obtain ⟨output, inputs⟩ := r
  exact moves_verifyKeccak _ _ _ _

/-- **Ring switching**: the map's sixteen challenges. -/
theorem moves_ringSwitch (point s : List E) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (ringSwitch point s) := by
  rw [ringSwitch_eq]
  exact Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.liftAny _

/-! ### The WHIR opening -/

/-- A level's fold rounds append one challenge each. -/
theorem moves_sumcheck_len (count : ℕ) : ∀ (claim : E) (eqs : List (Option E)),
    Moves g False (fun r ↦ r.1.length = eqs.length) (fun _ ↦ False) (sumcheck claim count eqs)
  | _, [] => Moves.pure rfl
  | claim, e :: es =>
    Moves.seq' (moves_sumcheckRoundPoly count claim e) fun _ _ ↦
      Moves.seq' Moves.sampleE fun _ _ ↦
        Moves.seq' (moves_sumcheck_len count _ es) fun r hr ↦ by
          obtain ⟨point, final⟩ := r
          exact Moves.pure (by simp only [List.length_cons] at hr ⊢; omega)

theorem moves_sampleQueriesAux (depth : ℕ) : ∀ (fuel remaining : ℕ),
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (sampleQueriesAux depth fuel remaining)
  | 0, _ => Moves.pure trivial
  | fuel + 1, _ =>
    Moves.ite (fun _ ↦ Moves.pure trivial) fun _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
      Moves.seq' (moves_sampleQueriesAux depth fuel _) fun _ _ ↦ Moves.pure trivial

/-- The query positions of a level that queries start with a challenge. -/
theorem startsSample_sampleQueries {R : β → Prop} {depth count : ℕ} (hc : count ≠ 0)
    (k : List ℕ → VerifierProgram β) : (sampleQueries depth count >>= k).StartsSample R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  unfold sampleQueries sampleQueriesAux
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  trivial

/-- **The WHIR levels**: each level's query grind is followed by its first query sample. -/
theorem moves_whirLevels_le (hB : grindCap ≤ B) (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ∀ (index : ℕ) (levels : List Whir.Level), (∀ l ∈ levels, l.queries ≠ 0) → ∀ (s : WhirState),
      Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
        (whirLevels logN laneFolds evaluateBasis index levels s)
  | _, [], _, _ => Moves.fail
  | index, level :: rest, hq, s => by
    have hq0 : level.queries ≠ 0 := hq level List.mem_cons_self
    refine Moves.seq' (Moves.liftTrue (moves_sumcheck _ _ _)) fun r _ ↦ ?_
    obtain ⟨alphas, claim⟩ := r
    cases rest with
    | nil =>
      exact Moves.seq' (Moves.readN _) fun _ _ ↦
        Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB le_rfl)
          (fun _ _ ↦ Moves.seq' (Moves.liftTrue (moves_sampleQueriesAux _ _ _)) fun _ _ ↦
            Moves.seq' (Moves.queryP _ _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
              Moves.seq' (Moves.liftTrue (moves_sumcheck _ _ _)) fun r _ ↦ by
                obtain ⟨tail, claim⟩ := r
                exact (Moves.require _).mono (fun _ h ↦ h) id (fun _ _ ↦ trivial) (fun _ h ↦ h))
          fun _ _ _ ↦ startsSample_sampleQueries hq0 _
    | cons next rest' =>
      exact Moves.seq' (Moves.commitP trivial _ _ _) fun _ _ ↦
        Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
          Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB le_rfl)
            (fun _ _ ↦ Moves.seq' (Moves.liftTrue (moves_sampleQueriesAux _ _ _))
              fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
                Moves.seq' (Moves.queryP _ _) fun _ _ ↦
                  moves_whirLevels_le hB logN laneFolds evaluateBasis (index + 1) (next :: rest')
                    (fun l hl ↦ hq l (List.mem_cons_of_mem _ hl)) _)
            fun _ _ _ ↦ startsSample_sampleQueries hq0 _

/-- Every count of the query table is positive. -/
theorem queryTable_pos : ∀ row ∈ Whir.queryTable, ∀ r ∈ row, ∀ q ∈ r, q ≠ 0 := by
  decide

/-- Every count the table gives a shape is positive. -/
theorem queryTable_getD_pos (i j : ℕ) : ∀ q ∈ (Whir.queryTable.getD i []).getD j [], q ≠ 0 := by
  intro q hq
  rcases List.getD_mem_or Whir.queryTable i [] with hrow | hrow
  · rcases List.getD_mem_or (Whir.queryTable.getD i []) j [] with hr | hr
    · exact queryTable_pos _ hrow _ hr q hq
    · rw [hr] at hq; simp at hq
  · rw [hrow] at hq; simp at hq

/-- **Every level of a deployed ladder queries.** -/
theorem ladder_queries_pos {μ R : ℕ} {config : List Whir.Level} (h : Whir.ladder μ R = some config) :
    ∀ l ∈ config, l.queries ≠ 0 := by
  unfold Whir.ladder at h
  dsimp only at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  subst h
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  simp only [List.getElem_zipWith]
  simp only [List.length_zipWith] at hi
  exact queryTable_getD_pos _ _ _ (List.getElem_mem (by omega))

theorem moves_verifyWhir_le (hB : grindCap ≤ B) (logN logInvRate : ℕ) (target : E)
    (evaluateBasis : List E → E) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
      (verifyWhir logN logInvRate target evaluateBasis) :=
  Moves.seq' (Moves.liftOption _) fun _ h ↦
    moves_whirLevels_le hB _ _ _ _ _ (ladder_queries_pos h) _

theorem moves_commitStack (logN logInvRate lanes : ℕ) :
    Moves g True (fun _ ↦ True) (fun _ ↦ False) (commitStack logN logInvRate lanes) := by
  rw [commitStack_eq]
  exact Moves.seq' (Moves.liftOption _) fun _ _ ↦ Moves.commitP trivial _ _ _

/-- The commitment's out-of-domain sample: its point and its value. -/
theorem moves_readOod (stackLog : ℕ) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (readOod stackLog) := by
  rw [readOod_eq]
  exact Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦ Moves.liftAny _

theorem moves_verifyStackedOpening_le (hB : grindCap ≤ B) (stackLog logInvRate : ℕ)
    (claims : List StackClaim) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
      (verifyStackedOpening stackLog logInvRate claims) := by
  rw [verifyStackedOpening_nf]
  exact Moves.seq' ((Moves.require _).mono (fun _ h ↦ h) False.elim (fun _ _ ↦ trivial)
    (fun _ h ↦ h)) fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦ moves_verifyWhir_le hB _ _ _ _

/-! ### The whole program -/

/-- **`verify_execution`**, for a check of the fixed polynomial's value that makes no prover
move. -/
theorem moves_verifyExecution_le (hB : grindCap ≤ B)
    {bytecodeValue : List K → List E → E → VerifierProgram Unit}
    (hb : ∀ w p v, Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (bytecodeValue w p v))
    (bytecode : List K) (publicInput : Digest256) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
      (verifyExecution bytecodeValue bytecode publicInput) := by
  refine Moves.seq' (Moves.liftTrue (moves_readSizes bytecode)) fun p _ ↦ ?_
  obtain ⟨layout, logInverseRate⟩ := p
  refine Moves.seq' (moves_commitStack _ _ _) fun _ _ ↦
    Moves.seq' (Moves.liftTrue (moves_readOod _)) fun _ _ ↦
    Moves.seq' (Moves.liftTrue (moves_verifyBusBalance layout)) fun bus _ ↦
      Moves.seq' (Moves.liftTrue (moves_tablePhase layout bus)) fun _ _ ↦
        Moves.seq' (Moves.liftTrue (moves_publicInputPhase layout publicInput)) fun _ _ ↦
          Moves.seq' (Moves.liftTrue (moves_keccakPhase _ _)) fun r _ ↦ ?_
  obtain ⟨point, slices⟩ := r
  refine Moves.seq' (Moves.liftTrue (moves_ringSwitch point slices)) fun r _ ↦ ?_
  obtain ⟨target, weight⟩ := r
  exact Moves.seq' (moves_verifyStackedOpening_le hB _ _ _) fun _ _ ↦ Moves.liftTrue (hb _ _ _)

theorem moves_computedBytecodeValue (w : List K) (p : List E) (v : E) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (computedBytecodeValue w p v) :=
  (Moves.require _).mono (fun _ h ↦ h) id (fun _ _ ↦ trivial) (fun _ h ↦ h)

/-- **The leanVM verifier program's moves**, every grind at most `B` bits. -/
theorem moves_leanVmProgram_le (hB : grindCap ≤ B) (bytecode : List K) (publicInput : Digest256) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
      (leanVmVerifierProgram bytecode publicInput) :=
  Moves.seq' (moves_verifyExecution_le hB moves_computedBytecodeValue bytecode publicInput)
    fun _ _ ↦ Moves.pure trivial

/-! ## At `64` bits -/

/-- The phases that commit nothing, as moves of the whole program. -/
theorem Moves.lift {p : VerifierProgram α} {Q : α → Prop}
    (h : Moves G64 False Q (fun _ ↦ False) p) : Moves G64 True Q (fun _ ↦ False) p :=
  h.liftTrue

/-- **`verify_execution`**, for a check of the fixed polynomial's value that makes no prover
move. -/
theorem moves_verifyExecution {bytecodeValue : List K → List E → E → VerifierProgram Unit}
    (hb : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (bytecodeValue w p v))
    (bytecode : List K) (publicInput : Digest256) :
    Moves G64 True (fun _ ↦ True) (fun _ ↦ False)
      (verifyExecution bytecodeValue bytecode publicInput) :=
  moves_verifyExecution_le (by decide) hb bytecode publicInput

end Phases

/-- **The leanVM verifier program's moves.** -/
theorem moves_leanVmProgram (bytecode : List K) (publicInput : Digest256) :
    Moves G64 True (fun _ ↦ True) (fun _ ↦ False) (leanVmVerifierProgram bytecode publicInput) :=
  moves_leanVmProgram_le (by decide) bytecode publicInput

/-! ## The rows of the commitments -/

/-- Every commitment `p` reads carries rows that fit its leaves, and every value it returns
satisfies `Q`: `RowsFit`, by the program's structure. -/
def Rows (Q : α → Prop) : VerifierProgram α → Prop
  | .ret a => Q a
  | .fail => True
  | .read k => ∀ x, Rows Q (k x)
  | .sample k => ∀ x, Rows Q (k x)
  | .grind _ k => Rows Q k
  | .commit _ w r k => r ≤ w ∧ Rows Q k
  | .query _ _ k => ∀ rows, Rows Q (k rows)

namespace Rows

variable {Q : α → Prop}

/-- Sequencing: the follower runs on every value `p` returns. -/
theorem bind {Q' : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : Rows Q p) (hf : ∀ a, Q a → Rows Q' (f a)) : Rows Q' (p >>= f) := by
  show Rows Q' (p.bind f)
  induction p with
  | ret a => exact hf a hp
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun x ↦ ih x (hp x)
  | grind b k ih => exact ih hp
  | commit ht w r k ih => exact ⟨hp.1, ih hp.2⟩
  | query i ps k ih => exact fun rows ↦ ih rows (hp rows)

/-- A return. -/
theorem ret {a : α} (h : Q a) : Rows Q (VerifierProgram.ret a) := h

/-- A proof of work. -/
theorem grindP (b : ℕ) : Rows (fun _ ↦ True) (grindProofOfWork b) := by
  unfold grindProofOfWork
  split <;> trivial

/-- A commitment whose proofs carry at most a leaf. -/
theorem commitP {ht w r : ℕ} (h : r ≤ w) : Rows (fun _ ↦ True) (readCommitment ht w r) :=
  ⟨h, trivial⟩

/-- The program after a history. -/
theorem after {p : VerifierProgram α} (hp : Rows Q p) :
    ∀ {l : List Ev} {q : VerifierProgram α}, p.after l = some q → Rows Q q := by
  induction p with
  | ret a | fail =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp [VerifierProgram.after] at h
  | read k ih | sample k ih | query i ps k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact ih _ (hp _) h
  | grind b k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hp h
      · cases h
  | commit ht w r k ih =>
    intro l q h
    rcases l with _ | ⟨e, l⟩
    · simp only [VerifierProgram.after, Option.some.injEq] at h
      exact h ▸ hp
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hp.2 h
      · cases h

/-- **The rows fit along every run.** -/
theorem rowsFit {P : VerifierProgram α} (hP : Rows Q P) : RowsFit P :=
  fun _ _ _ _ _ ha ↦ (hP.after ha).1

end Rows

/-- A program that reads no commitment. -/
theorem Moves.rows {Q : α → Prop} {p : VerifierProgram α}
    (h : Moves G64 False Q (fun _ ↦ False) p) : Rows Q p := by
  induction p with
  | ret a => exact h
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (h x)
  | sample k ih => exact fun x ↦ ih x (h x)
  | grind b k ih => exact ih h.2.2
  | commit ht w r k ih => exact h.1.elim
  | query i ps k ih => exact fun rows ↦ ih rows (h rows)

/-- The ladder's first level folds the lanes. -/
theorem ladder_head_fold {μ R : ℕ} {level : Whir.Level} {rest : List Whir.Level}
    (h : Whir.ladder μ R = some (level :: rest)) : level.fold = Whir.initialFold := by
  unfold Whir.ladder at h
  dsimp only at h
  split_ifs at h
  simp only [Option.some.injEq, Whir.ladderShape] at h
  rcases hq : (Whir.queryTable.getD (R - 1) []).getD (μ - Whir.minLogStack) [] with _ | ⟨q, qs⟩
  · rw [hq] at h
    simp at h
  · rw [hq, List.zipWith_cons_cons, List.cons.injEq] at h
    rw [← h.1]

/-- **The stack's root** carries its committed lanes, at most a leaf's. -/
theorem rows_commitStack (logN logInvRate : ℕ) {lanes : ℕ} (h : lanes ≤ 2 ^ Whir.initialFold) :
    Rows (fun _ ↦ True) (commitStack logN logInvRate lanes) := by
  rw [commitStack_eq]
  refine Rows.bind (Moves.liftOption _).rows fun shape hs ↦ ?_
  obtain ⟨level, rest, hl, rfl⟩ := commitShapeOf_spec hs
  exact Rows.commitP (by rw [ladder_head_fold hl]; exact h)

/-- **The WHIR levels**: every level's commitment carries whole leaves. -/
theorem rows_whirLevels (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ∀ (index : ℕ) (levels : List Whir.Level) (s : WhirState),
      Rows (fun _ ↦ True) (whirLevels logN laneFolds evaluateBasis index levels s)
  | _, [], _ => trivial
  | index, level :: rest, s => by
    refine Rows.bind (moves_sumcheck _ _ _).rows fun r _ ↦ ?_
    obtain ⟨alphas, claim⟩ := r
    cases rest with
    | nil =>
      exact Rows.bind (Moves.readN _).rows fun _ _ ↦
        Rows.bind (Rows.grindP _) fun _ _ ↦
          Rows.bind (moves_sampleQueriesAux _ _ _).rows fun _ _ ↦
            Rows.bind (Moves.queryP _ _).rows fun _ _ ↦
              Rows.bind (Moves.require _).rows fun _ _ ↦
                Rows.bind (moves_sumcheck _ _ _).rows fun r _ ↦ by
                  obtain ⟨tail, claim⟩ := r
                  exact ((Moves.require _).mono (fun _ h ↦ h) id (fun _ _ ↦ trivial)
                    (fun _ h ↦ h)).rows
    | cons next rest' =>
      exact Rows.bind (Rows.commitP le_rfl) fun _ _ ↦
        Rows.bind (Moves.sampleN _).rows fun _ _ ↦
          Rows.bind Moves.readE.rows fun _ _ ↦
            Rows.bind (Rows.grindP _) fun _ _ ↦
              Rows.bind (moves_sampleQueriesAux _ _ _).rows fun _ _ ↦
                Rows.bind Moves.sampleE.rows fun _ _ ↦
                  Rows.bind (Moves.queryP _ _).rows fun _ _ ↦
                    rows_whirLevels logN laneFolds evaluateBasis (index + 1) (next :: rest') _

theorem rows_verifyStackedOpening (stackLog logInvRate : ℕ) (claims : List StackClaim) :
    Rows (fun _ ↦ True) (verifyStackedOpening stackLog logInvRate claims) := by
  rw [verifyStackedOpening_nf]
  exact Rows.bind (Moves.require _).rows fun _ _ ↦ Rows.bind Moves.sampleE.rows fun _ _ ↦
    Rows.bind (Moves.liftOption _).rows fun _ _ ↦ rows_whirLevels _ _ _ _ _ _

-- `Rows` and `Moves` are kept folded: unfolding them on the program would run the phases.
attribute [local irreducible] Rows Moves in
/-- **`verify_execution`'s commitments carry rows that fit**, for a check of the fixed
polynomial's value that makes no prover move. -/
theorem rows_verifyExecution {bytecodeValue : List K → List E → E → VerifierProgram Unit}
    (hb : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (bytecodeValue w p v))
    (bytecode : List K) (publicInput : Digest256) :
    Rows (fun _ ↦ True) (verifyExecution bytecodeValue bytecode publicInput) := by
  refine Rows.bind (Moves.rows (moves_readSizes_le bytecode)) fun p hp ↦ ?_
  obtain ⟨layout, logInverseRate⟩ := p
  obtain ⟨-, -, logMemory, tableRows, hbuild⟩ := hp
  refine Rows.bind (rows_commitStack _ _ (buildLayout_stackLanes_le hbuild)) fun _ _ ↦
    Rows.bind (Moves.rows (moves_readOod (g := G64) _)) fun _ _ ↦
    Rows.bind (Moves.rows (moves_verifyBusBalance layout)) fun bus _ ↦
      Rows.bind (Moves.rows (moves_tablePhase layout bus)) fun _ _ ↦
        Rows.bind (Moves.rows (moves_publicInputPhase layout publicInput)) fun _ _ ↦
          Rows.bind (Moves.rows (moves_keccakPhase _ _)) fun r _ ↦ ?_
  obtain ⟨point, slices⟩ := r
  refine Rows.bind (Moves.rows (moves_ringSwitch point slices)) fun r _ ↦ ?_
  obtain ⟨target, weight⟩ := r
  exact Rows.bind (rows_verifyStackedOpening _ _ _) fun _ _ ↦ Moves.rows (hb _ _ _)

/-- The leanVM verifier program's commitments carry rows that fit. -/
theorem rows_leanVmProgram (bytecode : List K) (publicInput : Digest256) :
    Rows (fun _ ↦ True) (leanVmVerifierProgram bytecode publicInput) :=
  Rows.bind (rows_verifyExecution moves_computedBytecodeValue bytecode publicInput) fun _ _ ↦
    (trivial : Rows (fun _ ↦ True) (VerifierProgram.ret true))

/-- **A challenge follows every proof of work of the leanVM verifier.** -/
theorem grindThenSample_leanVmProgram (bytecode : List K) (publicInput : Digest256) :
    GrindThenSample (leanVmVerifierProgram bytecode publicInput) :=
  (moves_leanVmProgram bytecode publicInput).grindThenSample

/-- **Every reachable history of the leanVM verifier ends with a proof of work of at most 64
bits.** -/
theorem grindBits_le_of_reachable (bytecode : List K) (publicInput : Digest256) {h : List Ev}
    (hh : (leanVmVerifierProgram bytecode publicInput).Reachable h) : grindBits h ≤ 64 :=
  (moves_leanVmProgram bytecode publicInput).grindBits_le hh

end
end LeanVM.Protocol.EndToEnd.Sound
