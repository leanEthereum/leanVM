module

public import LeanVM.Pcs.Zk.Steps.MerkleBadAlike
public import LeanVM.Pcs.Zk.Mask
public import LeanVM.Prover.Mle

/-!
# The honest prover's program asks the same moves on every input of the levels' lengths

The order of the honest prover's moves (`proveWhir`) depends on its data only through lengths:
the scalars of a round are always two, and the disclosed lane of the base case has as many cells
as the folded lane and the mask lane have. This file proves `alike_proveWhir`, by
`Alike.bind` along the program: the tables the two runs fold have the same sizes, the weights are
the same, since no table of lanes enters them.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanPcs.Prover

/-! ## Alike scripts -/

namespace Alike

variable {α β γ δ : Type} {R : γ → δ → Prop} {Q : α → β → Prop}

/-- A script, then a continuation, in alike scripts. -/
theorem bind {S : Script α} {S' : Script β} {f : α → Script γ} {f' : β → Script δ}
    (h : Alike Q S S') (hf : ∀ a b, Q a b → Alike R (f a) (f' b)) :
    Alike R (S >>= f) (S' >>= f') := by
  induction h with
  | ret hq => exact hf _ _ hq
  | send _ ih => exact .send ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit ih
  | query _ ih => exact .query ih

end Alike

/-- Sending lists of the same length. -/
theorem alike_sendList : ∀ {xs ys : List E}, xs.length = ys.length →
    Alike (fun _ _ ↦ True) (Script.sendList xs) (Script.sendList ys)
  | [], [], _ => .ret trivial
  | _ :: xs, _ :: ys, h => .send (alike_sendList (xs := xs) (ys := ys) (by simpa using h))
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Sending one scalar. -/
theorem alike_sendE (x y : E) : Alike (fun _ _ ↦ True) (Script.sendE x) (Script.sendE y) :=
  .send (.ret trivial)

/-- Receiving one challenge. -/
theorem alike_sampleE : Alike (· = ·) Script.sampleE Script.sampleE :=
  .sample fun _ ↦ .ret rfl

/-- Receiving `n` challenges. -/
theorem alike_sampleN : ∀ n, Alike (· = ·) (Script.sampleN n) (Script.sampleN n)
  | 0 => .ret rfl
  | n + 1 => Alike.bind alike_sampleE fun _ _ h ↦ by
    subst h
    exact Alike.bind (alike_sampleN n) fun _ _ h' ↦ by subst h'; exact .ret rfl

/-- A grind. -/
theorem alike_grindBits (bits : Nat) :
    Alike (fun _ _ ↦ True) (Script.grindBits bits) (Script.grindBits bits) := by
  unfold Script.grindBits
  split
  · exact .ret trivial
  · exact .grind (.ret trivial)

/-- Committing a matrix. -/
theorem alike_commitS (w w' : Word) :
    Alike (fun _ _ ↦ True) (Script.commitS w) (Script.commitS w') :=
  .commit (.ret trivial)

/-- Receiving opened rows. -/
theorem alike_queryS : Alike (fun _ _ ↦ True) Script.queryS Script.queryS :=
  .query fun _ _ ↦ .ret trivial

/-- Following a program that reads nothing. -/
theorem alike_follow {α : Type} [Inhabited α] :
    ∀ V : VerifierProgram α, Alike (· = ·) (Script.follow V) (Script.follow V)
  | .ret _ => .ret rfl
  | .fail => .ret rfl
  | .read _ => .ret rfl
  | .sample k => .sample fun c ↦ alike_follow (k c)
  | .grind _ k => .grind (alike_follow k)
  | .commit _ _ _ _ => .ret rfl
  | .query _ _ _ => .ret rfl

/-! ## The sumcheck rounds -/

/-- **A sumcheck prover on two states** whose rounds have the same length on the wire, the folds
preserving `P`: alike scripts, with the same challenges and `P` on the last states. -/
theorem alike_sumcheckBy {σ σ' : Type} (round : σ → List E) (fold : σ → E → σ)
    (round' : σ' → List E) (fold' : σ' → E → σ') (P : σ → σ' → Prop)
    (hr : ∀ st st', P st st' → ∀ mode, (LeanVM.Prover.wire mode (round st)).length =
      (LeanVM.Prover.wire mode (round' st')).length)
    (hf : ∀ st st', P st st' → ∀ c, P (fold st c) (fold' st' c)) :
    ∀ (modes : List (Option E)) (st : σ) (st' : σ'), P st st' →
      Alike (fun r r' ↦ r.1 = r'.1 ∧ P r.2 r'.2)
        (LeanVM.Prover.sumcheckBy round fold modes st)
        (LeanVM.Prover.sumcheckBy round' fold' modes st')
  | [], _, _, h => .ret ⟨rfl, h⟩
  | mode :: modes, st, st', h => by
    unfold LeanVM.Prover.sumcheckBy
    refine Alike.bind (alike_sendList (hr st st' h mode)) fun _ _ _ ↦ ?_
    refine Alike.bind alike_sampleE fun c _ hc ↦ ?_
    subst hc
    refine Alike.bind (alike_sumcheckBy round fold round' fold' P hr hf modes _ _ (hf st st' h c))
      fun r r' hrr ↦ ?_
    exact .ret ⟨by simp [hrr.1], hrr.2⟩

/-- The tables the product rounds fold: the same weight, and polynomials of the same size. -/
def SameTables (r r' : Array E × Array E) : Prop := r.1 = r'.1 ∧ r.2.size = r'.2.size

/-- **Fold rounds on the same weight and polynomials of the same size** are alike scripts that
leave the same weight and polynomials of the same size. -/
theorem alike_foldRoundsA (k : Nat) {w w' p p' : Array E} (hw : w = w') (hp : p.size = p'.size) :
    Alike SameTables (LeanVM.Prover.foldRoundsA k w p) (LeanVM.Prover.foldRoundsA k w' p') := by
  unfold LeanVM.Prover.foldRoundsA
  refine Alike.bind (alike_sumcheckBy LeanVM.Prover.prodRound LeanVM.Prover.prodFold
    LeanVM.Prover.prodRound LeanVM.Prover.prodFold SameTables ?_ ?_ _ (w, p) (w', p')
    ⟨hw, hp⟩) fun r r' h ↦ .ret h.2
  · intro st st' _ mode
    cases mode <;> simp [LeanVM.Prover.wire, LeanVM.Prover.length_prodRound]
  · intro st st' h c
    exact ⟨by simp [LeanVM.Prover.prodFold, h.1], by
      simp [LeanVM.Prover.prodFold, Mask.size_foldPairsA, h.2]⟩

/-- The size of the cell-major table of lanes. -/
theorem size_cellMajor (lanes : List (List E)) :
    (Prover.cellMajor lanes).size = (lanes.getD 0 []).length * lanes.length := by
  simp [Prover.cellMajor, List.length_flatMap, List.getD_eq_getElem?_getD,
    Array.getD_eq_getD_getElem?]

/-- Lanes of the same lengths have cell-major tables of the same size. -/
theorem size_cellMajor_congr {lanes lanes' : List (List E)}
    (h : lanes.map List.length = lanes'.map List.length) :
    (Prover.cellMajor lanes).size = (Prover.cellMajor lanes').size := by
  have h0 : (lanes.getD 0 []).length = (lanes'.getD 0 []).length := by
    rcases lanes with _ | ⟨a, l⟩ <;> rcases lanes' with _ | ⟨a', l'⟩ <;> simp_all
  have h1 : lanes.length = lanes'.length := by simpa using congrArg List.length h
  rw [size_cellMajor, size_cellMajor, h0, h1]

/-- **The rounds of a level** on the same claim weights and lanes of the same lengths. -/
theorem alike_sumcheckRounds (level : Level) {lanes lanes' : List (List E)}
    (weightsOf : E → List (List E)) (h : lanes.map List.length = lanes'.map List.length) :
    Alike SameTables (Prover.sumcheckRounds level lanes weightsOf)
      (Prover.sumcheckRounds level lanes' weightsOf) := by
  unfold Prover.sumcheckRounds
  refine Alike.bind (alike_sendE _ _) fun _ _ _ ↦ ?_
  refine Alike.bind alike_sampleE fun e _ he ↦ ?_
  subst he
  exact alike_foldRoundsA _ rfl (size_cellMajor_congr h)

/-! ## The code switch and the base case -/

/-- The lanes of a level, in `E`, have `laneLen` cells each, whatever the message. -/
theorem map_length_levelLanes (level : Level) (message : Array E) (r : LaneRandomness E)
    (h : r.WellFormed level) :
    (levelLanes level message r).map List.length =
      List.replicate (2 ^ level.fold) level.laneLen := by
  obtain ⟨seeds, sigma⟩ := r
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  have hseeds : Mask.SeedShape level seeds := fun u hu ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h2 _ (List.getElem_mem _)
  rw [List.eq_replicate_iff]
  refine ⟨by simp [Mask.length_levelLanes], fun n hn ↦ ?_⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hn
  exact Mask.levelLanes_lane_length level message seeds sigma hseeds ⟨h3, h4⟩ l hl

/-- The lanes of the first level, in `K` and read in `E`, have `laneLen` cells each. -/
theorem map_length_levelLanes_ofK (level : Level) (message : Array K) (r : LaneRandomness K)
    (h : r.WellFormed level) :
    ((levelLanes level message r).map (·.map ofK)).map List.length =
      List.replicate (2 ^ level.fold) level.laneLen := by
  obtain ⟨seeds, sigma⟩ := r
  rw [Mask.levelLanes_map_ofK]
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  refine map_length_levelLanes level _ ⟨_, _⟩ ⟨by simpa using h1, ?_, by simpa using h3, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    simp [h2 t ht]
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    simp [h4 t ht]

/-- **A code switch** after rounds that left the same weight, on next coins of the same shape:
the next lanes have the same lengths and the same weights. -/
theorem alike_codeSwitch (level next : Level) {folded folded' : Array E × Array E}
    (randomness randomness' : SwitchRandomness) (h1 : folded.1 = folded'.1)
    (hn : randomness.nextRandomness.WellFormed next)
    (hn' : randomness'.nextRandomness.WellFormed next) :
    Alike (fun r r' ↦ r.1.map List.length = r'.1.map List.length ∧ r.2 = r'.2)
      (Prover.codeSwitch level next folded randomness)
      (Prover.codeSwitch level next folded' randomness') := by
  obtain ⟨w, p⟩ := folded
  obtain ⟨w', p'⟩ := folded'
  simp only at h1
  subst h1
  unfold Prover.codeSwitch
  dsimp only
  refine Alike.bind (alike_commitS _ _) fun _ _ _ ↦ ?_
  refine Alike.bind (alike_sampleN _) fun ood _ h ↦ ?_
  subst h
  refine Alike.bind (alike_sampleN _) fun betas _ h ↦ ?_
  subst h
  refine Alike.bind (alike_sendE _ _) fun _ _ _ ↦ ?_
  refine Alike.bind (alike_grindBits _) fun _ _ _ ↦ ?_
  refine Alike.bind (alike_follow _) fun qs _ h ↦ ?_
  subst h
  refine Alike.bind alike_sampleE fun lam _ h ↦ ?_
  subst h
  refine Alike.bind alike_queryS fun _ _ _ ↦ ?_
  exact .ret ⟨by rw [map_length_levelLanes _ _ _ hn, map_length_levelLanes _ _ _ hn'], rfl⟩

/-- **The base case** on the same weight, folded lanes of the same size and mask lanes of the
same length. -/
theorem alike_baseCase (level : Level) {folded folded' : Array E × Array E} {g g' : List E}
    (h1 : folded.1 = folded'.1) (h2 : folded.2.size = folded'.2.size)
    (hg : g.length = g'.length) :
    Alike (fun _ _ ↦ True) (Prover.baseCase level folded g)
      (Prover.baseCase level folded' g') := by
  obtain ⟨w, p⟩ := folded
  obtain ⟨w', p'⟩ := folded'
  simp only at h1 h2
  subst h1
  unfold Prover.baseCase
  dsimp only
  refine Alike.bind (alike_sendE _ _) fun _ _ _ ↦ ?_
  refine Alike.bind alike_sampleE fun γ _ h ↦ ?_
  subst h
  refine Alike.bind (alike_sendList (by simp [hg, h2])) fun _ _ _ ↦ ?_
  refine Alike.bind (alike_grindBits _) fun _ _ _ ↦ ?_
  refine Alike.bind (alike_follow _) fun _ _ h ↦ ?_
  refine Alike.bind (alike_foldRoundsA _ rfl (by simp [hg, h2])) fun _ _ _ ↦ ?_
  exact Alike.bind alike_queryS fun _ _ _ ↦ .ret trivial

/-! ## The levels -/

/-- **The levels of the prover** on lanes of the same lengths, mask lanes of the same length and
the same weights, with coins of the levels' lengths. -/
theorem alike_whirLevels : ∀ (levels : List Level) (coins coins' : List SwitchRandomness)
    (lanes lanes' : List (List E)) (g g' : List E) (weightsOf : E → List (List E)),
    CoinsWellFormed levels coins → CoinsWellFormed levels coins' →
    lanes.map List.length = lanes'.map List.length → g.length = g'.length →
    Alike (fun _ _ ↦ True) (Prover.whirLevels levels coins lanes g weightsOf)
      (Prover.whirLevels levels coins' lanes' g' weightsOf)
  | [], _, _, _, _, _, _, _, _, _, _, _ => by
    rw [Prover.whirLevels, Prover.whirLevels]; exact .ret trivial
  | [level], _, _, _, _, _, _, weightsOf, _, _, hl, hg => by
    rw [Prover.whirLevels, Prover.whirLevels]
    exact Alike.bind (alike_sumcheckRounds level weightsOf hl) fun _ _ hf ↦
      alike_baseCase level hf.1 hf.2 hg
  | _ :: _ :: _, [], _, _, _, _, _, _, hc, _, _, _ => (hc : False).elim
  | _ :: _ :: _, _ :: _, [], _, _, _, _, _, _, hc', _, _ => (hc' : False).elim
  | level :: next :: rest, r :: cs, r' :: cs', lanes, lanes', _, _, weightsOf, hc, hc', hl, _ => by
    obtain ⟨hr, hrest⟩ := hc
    obtain ⟨hr', hrest'⟩ := hc'
    rw [Prover.whirLevels, Prover.whirLevels]
    refine Alike.bind (alike_sumcheckRounds level weightsOf hl) fun f f' hf ↦ ?_
    refine Alike.bind (alike_codeSwitch level next r r' hf.1 hr.2.1 hr'.2.1) fun x x' hx ↦ ?_
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := x'
    obtain ⟨hx1, hx2⟩ := hx
    simp only at hx1 hx2
    subst hx2
    exact alike_whirLevels (next :: rest) cs cs' a a' r.baseCaseMask r'.baseCaseMask _ hrest
      hrest' hx1 (hr.2.2.trans hr'.2.2.symm)

/-- **The honest prover's program on two inputs of the levels' lengths asks moves of the same
kinds in the same order.** -/
theorem alike_proveWhir {n : Nat} (first : Level) (rest : List Level)
    (claims : List (List E × E)) {a b : ProverInput n} (ha : a.WellFormed (first :: rest))
    (hb : b.WellFormed (first :: rest)) :
    Alike (fun _ _ ↦ True)
      (proveWhir (first :: rest) (levelLanes first a.words.toArray a.randomness) claims a.coins)
      (proveWhir (first :: rest) (levelLanes first b.words.toArray b.randomness) claims
        b.coins) := by
  refine alike_whirLevels (first :: rest) a.coins b.coins _ _ [] [] _ ha.2 hb.2 ?_ rfl
  rw [map_length_levelLanes_ofK _ _ _ ha.1, map_length_levelLanes_ofK _ _ _ hb.1]

/-- **The moves the honest prover reaches are fixed by its messages**: two inputs of the levels'
lengths that send the same messages against the answers of a history reach the same moves after
it. -/
theorem reaches_iff_of_messages {n : Nat} (first : Level) (rest : List Level)
    (claims : List (List E × E)) {a b : ProverInput n} (ha : a.WellFormed (first :: rest))
    (hb : b.WellFormed (first :: rest)) (history : History)
    (hm : iopMessages (first :: rest) claims (answersOf history) a =
      iopMessages (first :: rest) claims (answersOf history) b) (move : Move Unit) :
    (inputStrategy (first :: rest) first claims a).Reaches history move ↔
      (inputStrategy (first :: rest) first claims b).Reaches history move :=
  ⟨reaches_of_alike (alike_proveWhir first rest claims ha hb) _ _ history [] hm,
    reaches_of_alike (alike_proveWhir first rest claims hb ha) _ _ history [] hm.symm⟩

/-- **The histories the honest prover follows are fixed by its messages**: two inputs of the
levels' lengths that send the same messages against the answers of a history follow it
together. -/
theorem follows_iff_of_messages {n : Nat} (first : Level) (rest : List Level)
    (claims : List (List E × E)) {a b : ProverInput n} (ha : a.WellFormed (first :: rest))
    (hb : b.WellFormed (first :: rest)) (history : History)
    (hm : iopMessages (first :: rest) claims (answersOf history) a =
      iopMessages (first :: rest) claims (answersOf history) b) :
    (inputStrategy (first :: rest) first claims a).Follows history () ↔
      (inputStrategy (first :: rest) first claims b).Follows history () := by
  constructor
  · intro h
    obtain ⟨_, -, h'⟩ :=
      follows_of_alike (alike_proveWhir first rest claims ha hb) _ _ history [] hm h
    exact h'
  · intro h
    obtain ⟨_, -, h'⟩ :=
      follows_of_alike (alike_proveWhir first rest claims hb ha) _ _ history [] hm.symm h
    exact h'

end LeanPcs.Zk

end
