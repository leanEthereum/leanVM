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

The instances follow `leanVmVerifierProgram` (`Statement/Verifier/Lib.lean`)
phase by phase. Every grind is followed by a challenge: the sumcheck rounds' grinds by the round's
challenge, the bus's by the slot weights, a GKR step's by its combiner and its `y`, the table
phase's by `ξ`, the Keccak reduction's by its segment and `γ`, ring switching's by its map,
WHIR's fold grinds by `(α, β)`, its query grinds by the first query sample (every
deployed level queries, `ladder_queries_pos`; a non-final level's `λ` follows its positions), a
later level's OOD grind by its point (a non-final level leaves it a variable,
`ladder_oodVarsPos`), and the commitment's OOD grind by its point, which has at least `minLogStack` coordinates (`readAnnouncedSizes`
checks it). Every grind has at most `64` bits (`grindingBits_le_sixtyFour`): the theorem
`grindBits_le_of_reachable` is the cap at which the random-oracle theorem discounts a group.

The instances hold at every bound `B ≥ grindCap` (`moves_*_le`), the bus's grind bounded at the layout
(`BusGrindLE`); the `G64` forms are those at `B = 64`. On a program's own bytecode the bus's grind
has at most `27` bits, and so has every grind (`Complete.moves_leanVm_twentySeven`).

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

/-- A grind of `grindingBits N` bits has at most `64` bits for `N ≤ 2^67`. -/
theorem grindingBits_le_sixtyFour {N : ℕ} (hN : N ≤ 2 ^ 67) : grindingBits N ≤ 64 := by
  unfold grindingBits
  split_ifs with h
  · omega
  · have : Nat.log2 (N - 1) < 67 := (Nat.log2_lt (by omega)).2 (by omega)
    simp only [securityBits]
    omega

/-- The proofs of work the leanVM verifier checks: at most `64` bits. -/
abbrev G64 : ℕ → Prop := (· ≤ 64)

/-- A grind of `grindingBits N` bits has at most `B` bits for `N ≤ 2^(B+3)`. -/
theorem grindingBits_le_of {N B : ℕ} (hN : N ≤ 2 ^ (B + 3)) : grindingBits N ≤ B := by
  unfold grindingBits
  split_ifs with h
  · omega
  · have : Nat.log2 (N - 1) < B + 3 := (Nat.log2_lt (by omega)).2 (by omega)
    simp only [securityBits]
    omega

/-- The bound every grind of the protocol's own takes: the derived grinds' `17` (a count up to
`2^20`) and the fixed grinds of WHIR and the batching (`Whir.queryGrindingBits`, …). -/
def grindCap : ℕ :=
  max 17 (max Whir.queryGrindingBits (max Whir.foldGrindingBits (max Whir.batchGrindingBits Whir.oodGrindingBits)))

theorem seventeen_le_grindCap : 17 ≤ grindCap := le_max_left _ _

theorem le_two_pow_of_le {n B : ℕ} (hB : grindCap ≤ B) (hn : n ≤ 2 ^ 20) : n ≤ 2 ^ (B + 3) :=
  hn.trans (Nat.pow_le_pow_right (by norm_num) (by have := seventeen_le_grindCap; omega))

/-- A fixed grind is within the bound (`hb` by `decide`, whatever the constants). -/
theorem le_of_le_grindCap {b B : ℕ} (hB : grindCap ≤ B) (hb : b ≤ grindCap) : b ≤ B := hb.trans hB

/-- The bus's grind has at most `B` bits at `layout`, once its depth is checked. -/
def BusGrindLE (B : ℕ) (layout : Layout) : Prop :=
  (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth < 64 →
    busGrindingBits (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth ≤ B

theorem busGrindLE_sixtyFour (layout : Layout) : BusGrindLE 64 layout := fun _ ↦
  grindingBits_le_sixtyFour (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The phases that commit nothing, as moves of the whole program. -/
theorem Moves.liftTrue {g : ℕ → Prop} {p : VerifierProgram α} {Q : α → Prop}
    (h : Moves g False Q (fun _ ↦ False) p) : Moves g True Q (fun _ ↦ False) p :=
  h.mono (fun _ h ↦ h) False.elim (fun _ h ↦ h) (fun _ h ↦ h)

section Phases

/- The phases' programs are large closed terms; `Moves` is kept folded so that elaborating a
rule's conclusion does not unfold the program it is about. -/
attribute [local irreducible] Moves

/-!
## Every grind at most `B` bits, `grindCap ≤ B`

Every grind but the bus's has at most `grindCap` bits; the bus's is bounded at the layout
(`BusGrindLE`). The forms at `G64` below are the instances at `B = 64`.
-/

variable {B : ℕ}

/-! ### Sumcheck and the bus -/

theorem moves_sumcheckRoundPoly_le {count : ℕ} (hc : count ≤ 2 ^ (B + 3)) (claim : E)
    (eq : Option E) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ True) (sumcheckRoundPoly count claim eq) := by
  have h1 : 1 ≤ 2 ^ (B + 3) := Nat.one_le_two_pow
  cases eq with
  | none =>
    exact Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' (Moves.readN _) fun _ _ ↦
      Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (by omega)) (fun _ _ ↦
        Moves.pure trivial) fun _ _ _ ↦ trivial
  | some r =>
    exact Moves.seq' (Moves.readN _) fun _ _ ↦
      Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (by omega)) (fun _ _ ↦
        Moves.pure trivial) fun _ _ _ ↦ trivial

theorem moves_sumcheck_le {count : ℕ} (hc : count ≤ 2 ^ (B + 3)) :
    ∀ (claim : E) (eqs : List (Option E)),
      Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (sumcheck claim count eqs)
  | _, [] => Moves.pure trivial
  | claim, e :: es =>
    Moves.seq (moves_sumcheckRoundPoly_le hc claim e)
      (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
        Moves.seq' (moves_sumcheck_le hc _ es) fun r _ ↦ by
          obtain ⟨point, final⟩ := r
          exact Moves.pure trivial)
      fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

theorem moves_gkrStep_le (hB : grindCap ≤ B) {step : ℕ} (h1 : 1 ≤ step) (h2 : step ≤ 2) (last : Bool)
    (s : GkrState) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (gkrStep step last s) := by
  have hpow : 2 ^ step + 1 ≤ 2 ^ (B + 3) := by
    have : 2 ^ step ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) h2
    exact le_two_pow_of_le hB (by omega)
  refine Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (le_two_pow_of_le hB (by decide)))
    (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
      Moves.seq' (moves_sumcheck_le hpow _ _) fun r _ ↦ ?_)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenge _
  obtain ⟨x, claim⟩ := r
  refine Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.readN _) fun _ _ ↦
    Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
      Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (le_two_pow_of_le hB ?_))
        (fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.pure trivial)
        fun _ _ _ ↦ Moves.startsSample_sampleChallenges (by omega) _
  split <;> omega

theorem moves_gkrLayers_le (hB : grindCap ≤ B) : ∀ (n : ℕ) (s : GkrState),
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (gkrLayers n s)
  | 0, _ => Moves.pure trivial
  | 1, s => Moves.seq' (moves_gkrStep_le hB le_rfl (by norm_num) true s) fun t _ ↦
      moves_gkrLayers_le hB 0 t
  | n + 2, s => by
    simp only [gkrLayers]
    split
    · exact Moves.seq' (moves_gkrStep_le hB le_rfl (by norm_num) false s) fun t _ ↦
        moves_gkrLayers_le hB (n + 1) t
    · exact Moves.seq' (moves_gkrStep_le hB (by norm_num) le_rfl (n = 0) s) fun t _ ↦
        moves_gkrLayers_le hB n t

theorem moves_verifyGkrGrandProducts_le (hB : grindCap ≤ B) (depth : ℕ) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (verifyGkrGrandProducts depth) :=
  Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
    Moves.seq' (moves_gkrLayers_le hB depth _) fun _ _ ↦ Moves.pure trivial

theorem moves_bytecodeShare_le (hB : grindCap ≤ B) (weights bytecodeLow : List E) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (bytecodeShare weights bytecodeLow) := by
  refine Moves.seq' Moves.readE fun _ _ ↦
    Moves.seq' (moves_sumcheck_le (le_two_pow_of_le hB (by norm_num)) _ _) fun r _ ↦ ?_
  obtain ⟨slotPoint, claim⟩ := r
  exact Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦ Moves.pure trivial

/-- **The bus**, at a layout whose bus grind has at most `B` bits. -/
theorem moves_verifyBusBalance_le (hB : grindCap ≤ B) (layout : Layout) (hl : BusGrindLE B layout) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (verifyBusBalance layout) := by
  refine Moves.seq' (Moves.require _) fun _ hd ↦
    Moves.seq (Moves.grindP fun _ ↦ hl hd)
      (fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
        Moves.seq' (moves_verifyGkrGrandProducts_le hB _) fun r _ ↦ ?_)
      fun _ _ _ ↦ Moves.startsSample_sampleChallenges (by simp [busBits]) _
  obtain ⟨countRoot, point, treeValues⟩ := r
  refine Moves.seq' (Moves.require _) fun _ _ ↦ Moves.seq' (Moves.readN 2) fun _ _ ↦
    Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
      Moves.seq' (moves_bytecodeShare_le hB _ _) fun _ _ ↦ Moves.pure trivial

/-! ### The sizes, the table sumcheck and the public input -/

/-- **The announced sizes**: reads; the stack has between `minLogStack` and `maxLogStack`
variables, and the layout is the one `buildLayout` gives at the sizes read. -/
theorem moves_readSizes_le {g : ℕ → Prop} (bytecode : List K) :
    Moves g False (fun a ↦ Whir.minLogStack ≤ a.1.stackLog ∧ a.1.stackLog ≤ Whir.maxLogStack ∧
      ∃ logMemory tableRows, buildLayout bytecode logMemory tableRows = some a.1) (fun _ ↦ False)
      (readAnnouncedSizes bytecode) := by
  rw [readAnnouncedSizes_eq]
  exact Moves.seq' (Moves.readN _) fun _ _ ↦ (Moves.liftOption _).mono (fun _ h ↦ h) id
    (fun _ hx ↦ ⟨(sizesOf_spec hx).stack_ge, (sizesOf_spec hx).stack_le, _, _, (sizesOf_spec hx).layout⟩)
    (fun _ h ↦ h)

theorem moves_mapM {β : Type} (f : β → VerifierProgram E)
    (hf : ∀ a, Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (f a)) :
    ∀ l : List β, Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact Moves.pure trivial
  | a :: l => by
    rw [List.mapM_cons]
    exact Moves.seq' (hf a) fun _ _ ↦ Moves.seq' (moves_mapM f hf l) fun _ _ ↦ Moves.pure trivial

/-- A table's evaluations: reads, and the index the verifier evaluates. -/
theorem moves_readTableEvaluations (table : Table) (point : List E) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (readTableEvaluations table point) := by
  unfold readTableEvaluations
  refine moves_mapM _ (fun l ↦ ?_) _
  split
  · exact Moves.readE
  · exact Moves.pure trivial

theorem moves_tableTerms_le (constraintPowers formPowers point : List E) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E),
      Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False)
        (tableTerms constraintPowers formPowers point rows cursor final)
  | [], _, _ => Moves.pure trivial
  | (table, height, forms, weight) :: rest, cursor, final =>
    Moves.seq' (moves_readTableEvaluations _ _) fun _ _ ↦
      Moves.seq' (moves_tableTerms_le constraintPowers formPowers point rest _ _) fun r _ ↦ by
        obtain ⟨final, rows⟩ := r
        exact Moves.pure trivial

theorem moves_tableSumcheck_le (hB : grindCap ≤ B) (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False)
      (tableSumcheck heights busForms constraintPowers formPowers equalityPoint target) := by
  refine Moves.seq' (moves_sumcheck_le (le_two_pow_of_le hB (by norm_num)) _ _) fun r _ ↦ ?_
  obtain ⟨challenges, claim⟩ := r
  refine Moves.seq' (moves_tableTerms_le _ _ _ _ _ _) fun r _ ↦ ?_
  obtain ⟨final, evaluations⟩ := r
  exact Moves.seq' (Moves.require _) fun _ _ ↦ Moves.pure trivial

theorem moves_tablePhase_le (hB : grindCap ≤ B) (layout : Layout) (bus : BusResult) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (tablePhase layout bus) :=
  Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (le_two_pow_of_le hB (by decide)))
    (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦ moves_tableSumcheck_le hB _ _ _ _ _ _)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

theorem moves_publicInputPhase_le (layout : Layout) (publicInput : Digest256) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (publicInputPhase layout publicInput) := by
  rw [publicInputPhase_eq]
  exact Moves.seq' Moves.sampleE fun _ _ ↦ Moves.liftAny _

/-! ### The Keccak reduction and ring switching -/

theorem moves_keccakPackRounds_le (hB : grindCap ≤ B) : ∀ (rs : List E) (value : E),
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (keccakPackRounds rs value)
  | [], _ => Moves.pure trivial
  | r :: rs, value =>
    Moves.seq (moves_sumcheckRoundPoly_le (le_two_pow_of_le hB (by norm_num)) _ _)
      (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
        Moves.seq' (moves_keccakPackRounds_le hB rs _) fun r _ ↦ by
          obtain ⟨value, point⟩ := r
          exact Moves.pure trivial)
      fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

theorem moves_verifyKeccakLayer_le (hB : grindCap ≤ B) (logSteps step : ℕ) (claim : KeccakClaim) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (verifyKeccakLayer logSteps step claim) := by
  rw [verifyKeccakLayer_packed]
  refine Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
    Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (le_two_pow_of_le hB (by decide)))
      (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
        Moves.seq' (moves_keccakPackRounds_le hB _ _) fun r _ ↦ ?_)
      fun _ _ _ ↦ Moves.startsSample_sampleChallenge _
  obtain ⟨value, point⟩ := r
  refine Moves.seq' (moves_sumcheck_le (le_two_pow_of_le hB (by norm_num)) _ _) fun r _ ↦ ?_
  obtain ⟨localPoint, value⟩ := r
  exact Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
    Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (le_two_pow_of_le hB (by decide)))
      (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦ Moves.pure trivial)
      fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

theorem moves_keccakLayers_le (hB : grindCap ≤ B) (logSteps : ℕ) :
    ∀ (steps : List ℕ) (claim : KeccakClaim),
      Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (keccakLayers logSteps steps claim)
  | [], _ => Moves.pure trivial
  | step :: steps, claim =>
    Moves.seq' (moves_verifyKeccakLayer_le hB logSteps step claim) fun c _ ↦
      moves_keccakLayers_le hB logSteps steps c

theorem moves_verifyKeccak_le (hB : grindCap ≤ B) (logSteps : ℕ) (inst : List E)
    (output inputs : List E × E) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (verifyKeccak logSteps inst output inputs) := by
  refine Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (le_two_pow_of_le hB (by decide)))
    (fun _ _ ↦ ?_) fun _ _ _ ↦ Moves.startsSample_sampleChallenges (by decide) _
  refine Moves.seq' (Moves.sampleN _) fun segment _ ↦ Moves.seq' Moves.readE fun committed _ ↦ ?_
  refine Moves.seq' (moves_keccakLayers_le hB _ _ _) fun claim _ ↦ ?_
  refine Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (le_two_pow_of_le hB (by decide)))
    (fun _ _ ↦ Moves.seq' Moves.sampleE fun gamma _ ↦ ?_)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenge _
  refine Moves.seq' (moves_sumcheck_le (le_two_pow_of_le hB (by norm_num)) _ _) fun r _ ↦ ?_
  obtain ⟨point, value⟩ := r
  exact Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
    Moves.pure trivial

/-- **The shift sumcheck**: a batching sample, a sumcheck of degree `2` (no grind), and the input
words' value. -/
theorem moves_verifyShift_le (hB : grindCap ≤ B) (tau out input prev : List E) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (verifyShift tau out input prev) := by
  unfold verifyShift
  refine Moves.seq' (Moves.sampleN _) fun _ _ ↦ ?_
  refine Moves.seq' (moves_sumcheck_le (le_two_pow_of_le hB (by norm_num)) _ _) fun r _ ↦ ?_
  obtain ⟨point, value⟩ := r
  exact Moves.seq' Moves.readE fun _ _ ↦ Moves.pure trivial

theorem moves_keccakPhase_le (hB : grindCap ≤ B) (layout : Layout)
    (evaluations : List (List E × List E)) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (keccakPhase layout evaluations) := by
  unfold keccakPhase
  split
  refine Moves.seq' (moves_verifyShift_le hB _ _ _ _) fun r _ ↦ ?_
  obtain ⟨inst, output, inputs⟩ := r
  exact moves_verifyKeccak_le hB _ _ _ _

theorem moves_ringSwitch_le (hB : grindCap ≤ B) (point s : List E) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (ringSwitch point s) := by
  rw [ringSwitch_eq]
  exact Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB (by decide))
    (fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.liftAny _)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenges (by decide) _

/-! ### The WHIR opening -/

theorem moves_foldRound_le (hB : grindCap ≤ B) (s : WhirState) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (foldRound s) :=
  Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
    Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
        Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB (by decide))
          (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
            Moves.pure trivial)
          fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

theorem moves_foldRounds_le (hB : grindCap ≤ B) : ∀ (n : ℕ) (s : WhirState),
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (foldRounds n s)
  | 0, _ => Moves.pure trivial
  | n + 1, s => Moves.seq' (moves_foldRound_le hB s) fun r _ ↦ by
      obtain ⟨s, round⟩ := r
      exact Moves.seq' (moves_foldRounds_le hB n s) fun r _ ↦ by
        obtain ⟨s, rounds⟩ := r
        exact Moves.pure trivial

/-- A fold round appends one challenge. -/
theorem moves_foldRound_len_le (hB : grindCap ≤ B) (s : WhirState) :
    Moves (· ≤ B) False (fun r ↦ r.1.alphas.length = s.alphas.length + 1) (fun _ ↦ False)
      (foldRound s) :=
  Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
    Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
        Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB (by decide))
          (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
            Moves.pure (by simp))
          fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

/-- A level's fold rounds append one challenge each. -/
theorem moves_foldRounds_len_le (hB : grindCap ≤ B) : ∀ (n : ℕ) (s : WhirState),
    Moves (· ≤ B) False (fun r ↦ r.1.alphas.length = s.alphas.length + n) (fun _ ↦ False)
      (foldRounds n s)
  | 0, _ => Moves.pure (by simp)
  | n + 1, s => Moves.seq' (moves_foldRound_len_le hB s) fun r hr ↦ by
      obtain ⟨s', round⟩ := r
      exact Moves.seq' (moves_foldRounds_len_le hB n s') fun r' hr' ↦ by
        obtain ⟨s'', rounds⟩ := r'
        exact Moves.pure (by simp only at hr hr' ⊢; omega)

/-- Every non-final level of a ladder leaves a variable for its out-of-domain point. -/
def oodVarsPos : ℕ → List Whir.Level → Bool
  | _, [] => true
  | _, [_] => true
  | μ, level :: rest => decide (μ - level.fold ≠ 0) && oodVarsPos (μ - level.fold) rest

/-- `oodVarsPos` of a shape's ladder, `true` where there is none. -/
def oodVarsOK (μ R : ℕ) : Bool :=
  match Whir.ladder μ R with
  | some config => oodVarsPos μ config
  | none => true

theorem oodVarsOK_all : ∀ μ < Whir.maxLogStack + 1, ∀ R < 5, oodVarsOK μ R = true := by
  decide +kernel

/-- **Every deployed ladder leaves its out-of-domain point a variable.** -/
theorem ladder_oodVarsPos {μ R : ℕ} {config : List Whir.Level}
    (h : Whir.ladder μ R = some config) : oodVarsPos μ config = true := by
  have hadm : Whir.Admissible μ R := by
    unfold Whir.ladder at h
    split_ifs at h with ha
    · exact ha
  have key := oodVarsOK_all μ (Nat.lt_succ_of_le hadm.2.1) R (Nat.lt_succ_of_le hadm.2.2.2)
  simpa only [oodVarsOK, h] using key

theorem moves_sampleQueriesAux_le (depth : ℕ) : ∀ (fuel remaining : ℕ),
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (sampleQueriesAux depth fuel remaining)
  | 0, _ => Moves.pure trivial
  | fuel + 1, _ =>
    Moves.ite (fun _ ↦ Moves.pure trivial) fun _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
      Moves.seq' (moves_sampleQueriesAux_le depth fuel _) fun _ _ ↦ Moves.pure trivial

/-- The query positions of a level that queries start with a challenge. -/
theorem startsSample_sampleQueries {R : β → Prop} {depth count : ℕ} (hc : count ≠ 0)
    (k : List ℕ → VerifierProgram β) : (sampleQueries depth count >>= k).StartsSample R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  unfold sampleQueries sampleQueriesAux
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  trivial

theorem moves_whirLevels_le (hB : grindCap ≤ B) (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ∀ (index : ℕ) (levels : List Whir.Level), (∀ l ∈ levels, l.queries ≠ 0) → ∀ (μ : ℕ),
      oodVarsPos μ levels = true → ∀ (s : WhirState), logN - s.alphas.length = μ →
      Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
        (whirLevels logN laneFolds evaluateBasis index levels s)
  | _, [], _, _, _, _, _ => Moves.fail
  | index, level :: rest, hq, μ, hpos, s, hμ => by
    have hq0 : level.queries ≠ 0 := hq level List.mem_cons_self
    refine Moves.seq' (Moves.liftTrue (moves_foldRounds_len_le hB level.fold s)) fun r hr ↦ ?_
    obtain ⟨s', rounds⟩ := r
    simp only at hr
    cases rest with
    | nil =>
      exact Moves.seq' (Moves.readN _) fun _ _ ↦
        Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB (by decide))
          (fun _ _ ↦ Moves.seq' (Moves.liftTrue (moves_sampleQueriesAux_le _ _ _)) fun _ _ ↦
            Moves.seq' (Moves.queryP _ _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
              Moves.seq' (Moves.liftTrue (moves_sumcheck_le (le_two_pow_of_le hB (by norm_num))
                _ _)) fun r _ ↦ by
                obtain ⟨tail, claim⟩ := r
                exact (Moves.require _).mono (fun _ h ↦ h) id (fun _ _ ↦ trivial) (fun _ h ↦ h))
          fun _ _ _ ↦ startsSample_sampleQueries hq0 _
    | cons next rest' =>
      simp only [oodVarsPos, Bool.and_eq_true, decide_eq_true_eq] at hpos
      have hmu : logN - s'.alphas.length ≠ 0 := by omega
      exact Moves.seq' (Moves.commitP trivial _ _ _) fun _ _ ↦
        Moves.seq' (Moves.readN _) fun _ _ ↦
          Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB (by decide))
            (fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
              Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB (by decide))
                (fun _ _ ↦ Moves.seq' (Moves.liftTrue (moves_sampleQueriesAux_le _ _ _))
                  fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
                    Moves.seq' (Moves.queryP _ _) fun _ _ ↦
                      moves_whirLevels_le hB logN laneFolds evaluateBasis (index + 1)
                        (next :: rest')
                        (fun l hl ↦ hq l (List.mem_cons_of_mem _ hl)) _ hpos.2 _
                        (by show logN - s'.alphas.length = μ - level.fold; omega))
                fun _ _ _ ↦ startsSample_sampleQueries hq0 _)
            fun _ _ _ ↦ Moves.startsSample_sampleChallenges hmu _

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
    moves_whirLevels_le hB _ _ _ _ _ (ladder_queries_pos h) _ (ladder_oodVarsPos h) _ (by simp)

theorem moves_commitStack_le (logN logInvRate lanes : ℕ) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False) (commitStack logN logInvRate lanes) := by
  rw [commitStack_eq]
  exact Moves.seq' (Moves.liftOption _) fun _ _ ↦ Moves.commitP trivial _ _ _

theorem moves_readOod_le (hB : grindCap ≤ B) {stackLog : ℕ} (h : stackLog ≠ 0) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (readOod stackLog) := by
  rw [readOod_eq]
  exact Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB (by decide))
    (fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
      Moves.liftAny _)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenges h _

theorem moves_verifyStackedOpening_le (hB : grindCap ≤ B) (stackLog logInvRate : ℕ)
    (claims : List StackClaim) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
      (verifyStackedOpening stackLog logInvRate claims) := by
  rw [verifyStackedOpening_nf]
  exact Moves.seq' ((Moves.require _).mono (fun _ h ↦ h) False.elim (fun _ _ ↦ trivial) (fun _ h ↦ h)) fun _ _ ↦
    Moves.seq' Moves.sampleE fun _ _ ↦ moves_verifyWhir_le hB _ _ _ _

/-! ### The whole program -/

/-- **`verify_execution`**, for a check of the fixed polynomial's value that makes no prover
move, where every layout the sizes can build has its bus grind at most `B` bits. -/
theorem moves_verifyExecution_le (hB : grindCap ≤ B)
    {bytecodeValue : List K → List E → E → VerifierProgram Unit}
    (hb : ∀ w p v, Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (bytecodeValue w p v))
    (bytecode : List K) (publicInput : Digest256)
    (hl : ∀ logMemory tableRows layout, buildLayout bytecode logMemory tableRows = some layout →
      layout.stackLog ≤ Whir.maxLogStack → BusGrindLE B layout) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
      (verifyExecution bytecodeValue bytecode publicInput) := by
  refine Moves.seq' (Moves.liftTrue (moves_readSizes_le bytecode)) fun p hp ↦ ?_
  obtain ⟨layout, logInverseRate⟩ := p
  obtain ⟨hmin, hmax, logMemory, tableRows, hbuild⟩ := hp
  have h0 : layout.stackLog ≠ 0 := by
    have : Whir.minLogStack ≤ layout.stackLog := hmin
    simp only [Whir.minLogStack] at this
    omega
  refine Moves.seq' (moves_commitStack_le _ _ _) fun _ _ ↦
    Moves.seq' (Moves.liftTrue (moves_readOod_le hB h0)) fun _ _ ↦
      Moves.seq' (Moves.liftTrue (moves_verifyBusBalance_le hB layout
        (hl _ _ _ hbuild hmax))) fun bus _ ↦
        Moves.seq' (Moves.liftTrue (moves_tablePhase_le hB layout bus)) fun _ _ ↦
          Moves.seq' (Moves.liftTrue (moves_publicInputPhase_le layout publicInput)) fun _ _ ↦
            Moves.seq' (Moves.liftTrue (moves_keccakPhase_le hB _ _)) fun r _ ↦ ?_
  obtain ⟨point, slices⟩ := r
  refine Moves.seq' (Moves.liftTrue (moves_ringSwitch_le hB point slices)) fun r _ ↦ ?_
  obtain ⟨target, weight⟩ := r
  exact Moves.seq' (moves_verifyStackedOpening_le hB _ _ _) fun _ _ ↦ Moves.liftTrue (hb _ _ _)

theorem moves_computedBytecodeValue_le {g : ℕ → Prop} (w : List K) (p : List E) (v : E) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (computedBytecodeValue w p v) :=
  (Moves.require _).mono (fun _ h ↦ h) id (fun _ _ ↦ trivial) (fun _ h ↦ h)

/-- **The leanVM verifier program's moves**, every grind at most `B` bits where every layout the
sizes can build has its bus grind at most `B` bits. -/
theorem moves_leanVmProgram_le (hB : grindCap ≤ B) (bytecode : List K) (publicInput : Digest256)
    (hl : ∀ logMemory tableRows layout, buildLayout bytecode logMemory tableRows = some layout →
      layout.stackLog ≤ Whir.maxLogStack → BusGrindLE B layout) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
      (leanVmVerifierProgram bytecode publicInput) :=
  Moves.seq' (moves_verifyExecution_le hB moves_computedBytecodeValue_le bytecode publicInput hl)
    fun _ _ ↦ Moves.pure trivial

/-! ## At `64` bits -/

theorem moves_sumcheck {count : ℕ} (hc : count ≤ 2 ^ 67) (claim : E) (eqs : List (Option E)) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (sumcheck claim count eqs) :=
  moves_sumcheck_le hc claim eqs

/-- **The bus.** -/
theorem moves_verifyBusBalance (layout : Layout) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (verifyBusBalance layout) :=
  moves_verifyBusBalance_le (by decide) layout (busGrindLE_sixtyFour layout)

/-- **The bus with its bytecode check**, for a check that makes no prover move. -/
theorem moves_verifyBusBalanceEv {ev : List K → List E → E → VerifierProgram Unit}
    (hb : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v)) (layout : Layout) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (verifyBusBalanceEv ev layout) :=
  Moves.seq' (moves_verifyBusBalance layout) fun _ _ ↦ Moves.seq' (hb _ _ _) fun _ _ ↦ Moves.pure trivial

/-- **The announced sizes**: reads; the stack has at least `minLogStack` variables. -/
theorem moves_readSizes (bytecode : List K) :
    Moves G64 False (fun a ↦ Whir.minLogStack ≤ a.1.stackLog) (fun _ ↦ False)
      (readAnnouncedSizes bytecode) :=
  (moves_readSizes_le bytecode).mono (fun _ h ↦ h) id (fun _ h ↦ h.1) (fun _ h ↦ h)

/-- **The table phase**: its grind followed by `ξ`. -/
theorem moves_tablePhase (layout : Layout) (bus : BusResult) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (tablePhase layout bus) :=
  moves_tablePhase_le (by decide) layout bus

theorem moves_publicInputPhase (layout : Layout) (publicInput : Digest256) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (publicInputPhase layout publicInput) :=
  moves_publicInputPhase_le layout publicInput

/-- **The Keccak reduction**: its first grind followed by the segment. -/
theorem moves_verifyKeccak (logSteps : ℕ) (inst : List E) (output inputs : List E × E) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (verifyKeccak logSteps inst output inputs) :=
  moves_verifyKeccak_le (by decide) logSteps inst output inputs

theorem moves_keccakPhase (layout : Layout) (evaluations : List (List E × List E)) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (keccakPhase layout evaluations) :=
  moves_keccakPhase_le (by decide) layout evaluations

/-- **Ring switching**: its grind followed by the map's sixteen challenges. -/
theorem moves_ringSwitch (point s : List E) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ringSwitch point s) :=
  moves_ringSwitch_le (by decide) point s

/-- The phases that commit nothing, as moves of the whole program. -/
theorem Moves.lift {p : VerifierProgram α} {Q : α → Prop}
    (h : Moves G64 False Q (fun _ ↦ False) p) : Moves G64 True Q (fun _ ↦ False) p :=
  h.liftTrue

theorem moves_foldRounds (n : ℕ) (s : WhirState) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (foldRounds n s) :=
  moves_foldRounds_le (by decide) n s

theorem moves_sampleQueriesAux (depth fuel remaining : ℕ) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (sampleQueriesAux depth fuel remaining) :=
  moves_sampleQueriesAux_le depth fuel remaining

/-- **`verify_execution`**, for a check of the fixed polynomial's value that makes no prover
move. -/
theorem moves_verifyExecution {bytecodeValue : List K → List E → E → VerifierProgram Unit}
    (hb : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (bytecodeValue w p v))
    (bytecode : List K) (publicInput : Digest256) :
    Moves G64 True (fun _ ↦ True) (fun _ ↦ False)
      (verifyExecution bytecodeValue bytecode publicInput) :=
  moves_verifyExecution_le (by decide) hb bytecode publicInput
    fun _ _ layout _ _ ↦ busGrindLE_sixtyFour layout

theorem moves_computedBytecodeValue (w : List K) (p : List E) (v : E) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (computedBytecodeValue w p v) :=
  moves_computedBytecodeValue_le w p v

end Phases

/-- **The leanVM verifier program's moves.** -/
theorem moves_leanVmProgram (bytecode : List K) (publicInput : Digest256) :
    Moves G64 True (fun _ ↦ True) (fun _ ↦ False) (leanVmVerifierProgram bytecode publicInput) :=
  Moves.seq' (moves_verifyExecution moves_computedBytecodeValue bytecode publicInput) fun _ _ ↦
    Moves.pure trivial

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
    refine Rows.bind (moves_foldRounds level.fold s).rows fun r _ ↦ ?_
    obtain ⟨s', rounds⟩ := r
    cases rest with
    | nil =>
      exact Rows.bind (Moves.readN _).rows fun _ _ ↦
        Rows.bind (Rows.grindP _) fun _ _ ↦
          Rows.bind (moves_sampleQueriesAux _ _ _).rows fun _ _ ↦
            Rows.bind (Moves.queryP _ _).rows fun _ _ ↦
              Rows.bind (Moves.require _).rows fun _ _ ↦
                Rows.bind (moves_sumcheck (by norm_num) _ _).rows fun r _ ↦ by
                  obtain ⟨tail, claim⟩ := r
                  exact ((Moves.require _).mono (fun _ h ↦ h) id (fun _ _ ↦ trivial)
                    (fun _ h ↦ h)).rows
    | cons next rest' =>
      exact Rows.bind (Rows.commitP le_rfl) fun _ _ ↦
        Rows.bind (Moves.readN _).rows fun _ _ ↦
          Rows.bind (Rows.grindP _) fun _ _ ↦
            Rows.bind (Moves.sampleN _).rows fun _ _ ↦
              Rows.bind Moves.readE.rows fun _ _ ↦
                Rows.bind (Rows.grindP _) fun _ _ ↦
                  Rows.bind (moves_sampleQueriesAux _ _ _).rows fun _ _ ↦
                    Rows.bind Moves.sampleE.rows fun _ _ ↦
                      Rows.bind (Moves.queryP _ _).rows fun _ _ ↦
                        rows_whirLevels logN laneFolds evaluateBasis (index + 1)
                          (next :: rest') _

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
  obtain ⟨hmin, -, logMemory, tableRows, hbuild⟩ := hp
  have h0 : layout.stackLog ≠ 0 := by
    have : Whir.minLogStack ≤ layout.stackLog := hmin
    simp only [Whir.minLogStack] at this
    omega
  refine Rows.bind (rows_commitStack _ _ (buildLayout_stackLanes_le hbuild)) fun _ _ ↦
    Rows.bind (Moves.rows (moves_readOod_le (B := 64) (by decide) h0)) fun _ _ ↦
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
