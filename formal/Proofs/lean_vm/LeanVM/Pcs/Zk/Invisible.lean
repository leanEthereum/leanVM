module

public import LeanVM.Pcs.Zk.AlgInterface
public import LeanVM.Pcs.Zk.Stop.Defs
import Common.FieldLaws
import LeanVM.Prover.Mle
import LeanVM.ToMathlib.Array
import Mathlib.Tactic.Ring

/-!
# An invisible table does not change the prover's moves

The honest prover's moves on a table are a function of what level `0` shows: the six round
messages, the table folded by the six fold challenges, and the rows opened at the queried
positions. All three are linear in the table over `K`, so a table and its sum with an invisible
one (`Invisible`) make the same moves along every history within the challenges of the invisible
table (`Within`), up to the first fold challenge of level `0` in `K`, where the script returns
(`tableMoves`).

* `ArrayPlus` and the sums: `stackTableA`, `foldPairsA`, `prodRound` and the NTT are additive.
* `Same`: two computations are followed alike along a history. `moves_same` runs a script on two
  lists of committed matrices that differ at the first only, at positions it does not open.
* `ground_same`: the stopped fold rounds of level `0`, by induction on the rounds.
* `tableMoves_add_invisible`: the result.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script stackWordFast stackTableA basisTableA prodRound prodFold foldPairsA wire
  nttStage ntt stackCodes)

/-! ## Sums of arrays -/

/-- **An array is the sum of two arrays** of its size, entry by entry. -/
def ArrayPlus {A : Type} [Add A] [Zero A] (t a b : Array A) : Prop :=
  t.size = a.size ∧ a.size = b.size ∧ ∀ i, t.getD i 0 = a.getD i 0 + b.getD i 0

/-- The sum of two arrays built entry by entry is built from the sums. -/
theorem ArrayPlus.ofFn {A : Type} [AddZeroClass A] {n : Nat} {f g h : Fin n → A}
    (hh : ∀ i, f i = g i + h i) : ArrayPlus (Array.ofFn f) (Array.ofFn g) (Array.ofFn h) := by
  refine ⟨by simp, by simp, fun i ↦ ?_⟩
  by_cases hi : i < n
  · rw [Array.getD_ofFn _ hi, Array.getD_ofFn _ hi, Array.getD_ofFn _ hi]
    exact hh _
  · simp [Array.getD_eq_getD_getElem?, hi]

/-- An entry past the end of an array is zero. -/
theorem getD_of_size_le {A : Type} [Zero A] {t : Array A} {i : Nat} (h : t.size ≤ i) :
    t.getD i 0 = 0 := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

/-- The entries of the sum of two vectors of words. -/
theorem addWords_getD {n : Nat} (a b : Vector K n) (i : Nat) :
    (addWords a b).toArray.getD i 0 = a.toArray.getD i 0 + b.toArray.getD i 0 := by
  by_cases hi : i < n
  · simp [addWords, Array.getD_eq_getD_getElem?, hi]
  · simp [Array.getD_eq_getD_getElem?, hi]

/-- The table of the stack is additive in the stack. -/
theorem arrayPlus_stackTableA {m : Nat} (a b : Vector K (2 ^ m)) :
    ArrayPlus (stackTableA m (addWords a b).toArray) (stackTableA m a.toArray)
      (stackTableA m b.toArray) := by
  unfold stackTableA
  exact ArrayPlus.ofFn fun i ↦ by rw [addWords_getD]; exact map_add ofKHom _ _

/-- A fold is additive. -/
theorem ArrayPlus.foldPairsA (r : E) {t a b : Array E} (h : ArrayPlus t a b) :
    ArrayPlus (foldPairsA r t) (foldPairsA r a) (foldPairsA r b) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hs : ∀ s : Array E, (LeanVM.Prover.foldPairsA r s).size = s.size / 2 := fun s ↦ by
    simp [LeanVM.Prover.foldPairsA]
  refine ⟨by rw [hs, hs, h₁], by rw [hs, hs, h₂], fun i ↦ ?_⟩
  by_cases hi : i < t.size / 2
  · rw [LeanVM.Prover.getD_foldPairsA r t hi, LeanVM.Prover.getD_foldPairsA r a (h₁ ▸ hi),
      LeanVM.Prover.getD_foldPairsA r b (h₂ ▸ h₁ ▸ hi), h₃, h₃]
    ring
  · rw [getD_of_size_le (by rw [hs]; omega), getD_of_size_le (by rw [hs]; omega),
      getD_of_size_le (by rw [hs]; omega), add_zero]

/-- The coefficients of the round polynomial are additive in the folded table. -/
theorem prodRound_getD_plus (w : Array E) {p a b : Array E}
    (h : ∀ i, p.getD i 0 = a.getD i 0 + b.getD i 0) (j : Nat) :
    (prodRound (w, p)).getD j 0 = (prodRound (w, a)).getD j 0 + (prodRound (w, b)).getD j 0 := by
  rw [LeanVM.Prover.getD_prodRound, LeanVM.Prover.getD_prodRound, LeanVM.Prover.getD_prodRound,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [h]
  rcases j with _ | _ | _ | j <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] <;> ring

/-- **A message of the sum is the message of the first table**, if the second table's is zero. -/
theorem wire_prodRound_plus (w : Array E) {p a b : Array E}
    (h : ∀ i, p.getD i 0 = a.getD i 0 + b.getD i 0)
    (hb : ∀ x ∈ wire none (prodRound (w, b)), x = 0) :
    wire none (prodRound (w, p)) = wire none (prodRound (w, a)) := by
  obtain ⟨a₀, a₁, a₂, ha⟩ := List.length_eq_three.mp (LeanVM.Prover.length_prodRound (w, a))
  obtain ⟨b₀, b₁, b₂, hb'⟩ := List.length_eq_three.mp (LeanVM.Prover.length_prodRound (w, b))
  obtain ⟨p₀, p₁, p₂, hp⟩ := List.length_eq_three.mp (LeanVM.Prover.length_prodRound (w, p))
  have e₀ := prodRound_getD_plus w h 0
  have e₂ := prodRound_getD_plus w h 2
  rw [ha, hb', hp] at e₀ e₂
  simp only [List.getD_cons_zero, List.getD_cons_succ] at e₀ e₂
  have z₀ : b₀ = 0 := hb _ (by rw [hb']; simp [wire])
  have z₂ : b₂ = 0 := hb _ (by rw [hb']; simp [wire])
  rw [hp, ha]
  simp [wire, e₀, e₂, z₀, z₂]

/-- **An array that is a sum with a zero array is the first.** -/
theorem ArrayPlus.eq_of_zero {t a b : Array E} (h : ArrayPlus t a b)
    (hb : ∀ x ∈ b.toList, x = 0) : t = a := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine Array.ext h₁ fun i hi₁ hi₂ ↦ ?_
  have hbi : i < b.size := by omega
  have hz : b[i] = 0 := hb _ (by simp)
  have := h₃ i
  simpa [Array.getD_eq_getD_getElem?, hi₁, hi₂, hbi, hz] using this

/-! ## The rows are additive -/

/-- A stage of the transform is additive. -/
private def halfOf (N pi pi₁ : Nat) (tw a : Array K) : Array K :=
  Array.ofFn (n := 2 ^ (N - 1)) fun q ↦
    let b := q.val / pi
    tw.getD b 0 * a.getD (b * pi₁ + pi + q.val % pi) 0

private theorem arrayPlus_halfOf (N pi pi₁ : Nat) (tw : Array K) {t a b : Array K}
    (h : ArrayPlus t a b) :
    ArrayPlus (halfOf N pi pi₁ tw t) (halfOf N pi pi₁ tw a) (halfOf N pi pi₁ tw b) := by
  unfold halfOf
  exact ArrayPlus.ofFn fun q ↦ by dsimp only; rw [h.2.2, mul_add]

private theorem arrayPlus_nttStageAt (N pi pi₁ : Nat) (tw : Array K) {t a b : Array K}
    (h : ArrayPlus t a b) :
    ArrayPlus (nttStage.nttStageAt N pi pi₁ tw t) (nttStage.nttStageAt N pi pi₁ tw a)
      (nttStage.nttStageAt N pi pi₁ tw b) := by
  have key : ∀ s : Array K, nttStage.nttStageAt N pi pi₁ tw s = Array.ofFn (n := 2 ^ N) fun p ↦
      let b := p.val / pi₁
      let r := p.val % pi₁
      let j := r % pi
      let lo := b * pi₁ + j
      let u := s.getD lo 0 + (halfOf N pi pi₁ tw s).getD (b * pi + j) 0
      if r < pi then u else u + s.getD (lo + pi) 0 := fun s ↦ rfl
  have hh := arrayPlus_halfOf N pi pi₁ tw h
  rw [key, key, key]
  refine ArrayPlus.ofFn fun p ↦ ?_
  dsimp only
  simp only [h.2.2, hh.2.2]
  split_ifs <;> ring

private theorem arrayPlus_ntt_go (tws : Array (Array K)) (κ R : Nat) :
    ∀ (i : Nat) {t a b : Array K}, ArrayPlus t a b →
      ArrayPlus (ntt.go tws κ R i t) (ntt.go tws κ R i a) (ntt.go tws κ R i b)
  | 0, _, _, _, h => by simpa only [ntt.go] using h
  | i + 1, _, _, _, h => by
    simp only [ntt.go]
    exact arrayPlus_ntt_go tws κ R i (arrayPlus_nttStageAt (κ + R) (2 ^ i) (2 ^ (i + 1))
      (tws.getD i #[]) h)

private theorem arrayPlus_ntt (tws : Array (Array K)) (κ R : Nat) {t a b : Array K}
    (h : ArrayPlus t a b) :
    ArrayPlus (ntt tws κ R t) (ntt tws κ R a) (ntt tws κ R b) := by
  unfold ntt
  exact arrayPlus_ntt_go tws κ R κ (ArrayPlus.ofFn fun p ↦ h.2.2 _)

/-- The codeword of each lane of the stack is additive in the stack. -/
theorem stackCodes_getD_add (m R : Nat) (a b : Vector K (2 ^ m)) {u : Nat} (hu : u < 64) (x : Nat) :
    ((stackCodes m R (addWords a b).toArray).getD u #[]).getD x 0 =
      ((stackCodes m R a.toArray).getD u #[]).getD x 0 +
        ((stackCodes m R b.toArray).getD u #[]).getD x 0 := by
  simp only [stackCodes]
  rw [Array.getD_ofFn _ hu, Array.getD_ofFn _ hu, Array.getD_ofFn _ hu]
  exact (arrayPlus_ntt _ _ _ (ArrayPlus.ofFn fun v ↦ addWords_getD a b _)).2.2 x

/-- **The row of the sum is the row of the first table** at a position where the second table's
row is zero. -/
theorem stackWordFast_add_eq {m R : Nat} (a b : Vector K (2 ^ m)) {x : Nat}
    (hb : ∀ y ∈ stackWordFast m R b.toArray x, y = 0) :
    stackWordFast m R (addWords a b).toArray x = stackWordFast m R a.toArray x := by
  simp only [stackWordFast, stackWordFast.stackWordOf] at hb ⊢
  refine congrArg List.reverse (List.map_congr_left fun u hu ↦ ?_)
  have hu' : u < 64 := by simpa using hu
  rw [stackCodes_getD_add m R a b hu', hb _ (List.mem_reverse.mpr (List.mem_map_of_mem hu)),
    add_zero]

/-! ## Computations followed alike -/

/-- **Two computations are followed alike along a history**: they follow it to the same results and
reach the same moves after it. -/
def Same {Q : Type} {A : Q → Type} {α : Type} (c₁ c₂ : Rpm.Free Q A α)
    (h : Rpm.Free.Transcript Q A) : Prop :=
  (∀ a, c₁.Follows h a ↔ c₂.Follows h a) ∧ ∀ q, c₁.Reaches h q ↔ c₂.Reaches h q

/-- **Two computations that ask one move are followed alike** along the histories with a property,
if their continuations are, along what is left of each. -/
theorem same_query {Q : Type} {A : Q → Type} {α : Type} {q : Q} {k₁ k₂ : A q → Rpm.Free Q A α}
    (P : Rpm.Free.Transcript Q A → Prop)
    (hk : ∀ r t, P (⟨q, r⟩ :: t) → Same (k₁ r) (k₂ r) t) :
    ∀ h, P h → Same (.query q k₁) (.query q k₂) h
  | [], _ =>
    ⟨fun _ ↦ iff_of_false Rpm.Free.not_follows_query_nil Rpm.Free.not_follows_query_nil,
      fun q' ↦ by simp only [Rpm.Free.reaches_query_nil_iff]⟩
  | ⟨q', r⟩ :: t, hP => by
    by_cases hq : q' = q
    · subst hq
      have := hk r t hP
      exact ⟨fun a ↦ by
          rw [Rpm.Free.follows_query_cons_self_iff, Rpm.Free.follows_query_cons_self_iff]
          exact this.1 a,
        fun q'' ↦ by
          rw [Rpm.Free.reaches_query_cons_self_iff, Rpm.Free.reaches_query_cons_self_iff]
          exact this.2 q''⟩
    · exact ⟨fun a ↦ iff_of_false (Rpm.Free.not_follows_query_cons_of_ne hq)
          (Rpm.Free.not_follows_query_cons_of_ne hq),
        fun q'' ↦ iff_of_false (Rpm.Free.not_reaches_query_cons_of_ne hq)
          (Rpm.Free.not_reaches_query_cons_of_ne hq)⟩

/-- **Each opening of the committed matrix `0` in a history is at positions of `queries`.** -/
def Within0 (queries : List Nat) (history : History) : Prop :=
  ∀ ps : List Nat, (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer) ∈ history →
    ∀ x ∈ ps, x ∈ queries

theorem Within0.tail {queries : List Nat} {y : (q : Move Word) × q.Answer} {t : History}
    (h : Within0 queries (y :: t)) : Within0 queries t :=
  fun ps hmem x hx ↦ h ps (List.mem_cons_of_mem _ hmem) x hx

/-- **A script on two lists of committed matrices** that differ at the first matrix, at positions
outside `queries` only, is followed alike along the histories that open the first matrix inside
`queries`. -/
theorem moves_same (queries : List Nat) (a₁ a₂ : Word) (hrows : ∀ x ∈ queries, a₁ x = a₂ x) :
    ∀ {α : Type} (S : Script α) (rest : List Word) (h : History), Within0 queries h →
      Same (S.moves id (a₁ :: rest)) (S.moves id (a₂ :: rest)) h := by
  intro α S
  induction S with
  | ret a => exact fun _ _ _ ↦ ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
  | send x k ih =>
    exact fun rest h hw ↦ same_query (Within0 queries) (fun r t hP ↦ ih rest t hP.tail) h hw
  | sample k ih =>
    intro rest h hw
    refine same_query (Within0 queries) (fun r t hP ↦ ?_) h hw
    exact ih r rest t hP.tail
  | grind k ih =>
    exact fun rest h hw ↦ same_query (Within0 queries) (fun r t hP ↦ ih rest t hP.tail) h hw
  | commit word k ih =>
    exact fun rest h hw ↦ same_query (Within0 queries)
      (fun r t hP ↦ ih (rest ++ [word]) t hP.tail) h hw
  | query k ih =>
    intro rest h hw
    refine same_query (Within0 queries) (fun opening t hP ↦ ?_) h hw
    obtain ⟨i, ps⟩ := opening
    dsimp only
    have hr : ps.map ((a₁ :: rest).getD i fun _ ↦ []) = ps.map ((a₂ :: rest).getD i fun _ ↦ []) := by
      refine List.map_congr_left fun x hx ↦ ?_
      cases i with
      | zero => exact hrows x (hP ps (List.mem_cons_self ..) x hx)
      | succ j => simp
    rw [hr]
    exact same_query (Within0 queries) (fun r t' hP' ↦ ih _ rest t' hP'.tail) t hP.tail

/-! ## The fold rounds of level `0` -/

theorem script_bind_assoc {α β γ : Type} (S : Script α) (f : α → Script β) (g : β → Script γ) :
    (S.bind f).bind g = S.bind fun a ↦ (f a).bind g := by
  induction S with
  | ret a => rfl
  | send x k ih => simp only [Script.bind, ih]
  | sample k ih => simp only [Script.bind, ih]
  | grind k ih => simp only [Script.bind, ih]
  | commit w k ih => simp only [Script.bind, ih]
  | query k ih => simp only [Script.bind, ih]

/-- The scalars a script sends do not change how it is followed. -/
theorem sends_same (queries : List Nat) (a₁ a₂ : Word) (rest : List Word)
    (P : History → Prop) (hP : ∀ x r t, P (⟨.send x, r⟩ :: t) → P t)
    (F₁ F₂ : Unit → Script Unit)
    (hF : ∀ h, P h → Same ((F₁ ()).moves id (a₁ :: rest)) ((F₂ ()).moves id (a₂ :: rest)) h) :
    ∀ (xs : List E) (h : History), P h →
      Same (((Script.sendList xs).bind F₁).moves id (a₁ :: rest))
        (((Script.sendList xs).bind F₂).moves id (a₂ :: rest)) h
  | [], h, hh => hF h hh
  | x :: xs, h, hh =>
    same_query P (fun r t hP' ↦ sends_same queries a₁ a₂ rest P hP F₁ F₂ hF xs t (hP x r t hP'))
      h hh

/-- A proof of work does not change how a script is followed. -/
theorem grind_same (bits : Nat) (a₁ a₂ : Word) (rest : List Word)
    (P : History → Prop) (hP : ∀ r t, P (⟨.grind, r⟩ :: t) → P t)
    (F₁ F₂ : Unit → Script Unit)
    (hF : ∀ h, P h → Same ((F₁ ()).moves id (a₁ :: rest)) ((F₂ ()).moves id (a₂ :: rest)) h)
    (h : History) (hh : P h) :
    Same (((Script.grindBits bits).bind F₁).moves id (a₁ :: rest))
      (((Script.grindBits bits).bind F₂).moves id (a₂ :: rest)) h := by
  by_cases hb : bits = 0
  · have : Script.grindBits bits = Script.ret () := by simp [Script.grindBits, hb]
    rw [this]
    exact hF h hh
  · have : Script.grindBits bits = Script.grind (Script.ret ()) := by simp [Script.grindBits, hb]
    rw [this]
    exact same_query P (fun r t hP' ↦ hF t (hP r t hP')) h hh

theorem challengesOf_send (x : E) (r : Move.Answer (Move.send x : Move Word)) (t : History) :
    challengesOf (⟨.send x, r⟩ :: t) = challengesOf t := by simp [challengesOf]

theorem challengesOf_grind (r : Move.Answer (Move.grind : Move Word)) (t : History) :
    challengesOf (⟨.grind, r⟩ :: t) = challengesOf t := by simp [challengesOf]

theorem challengesOf_sample_zero (c : E) (t : History) :
    (challengesOf (⟨.sample, c⟩ :: t))[0]? = some c := rfl

theorem groundFoldRounds_succ (bits k : Nat) (w p : Array E) :
    LeanPcs.Prover.groundFoldRounds bits (k + 1) w p =
      (Script.sendList (wire none (prodRound (w, p)))).bind fun _ ↦
        (Script.grindBits bits).bind fun _ ↦ Script.sampleE.bind fun α ↦
          LeanPcs.Prover.groundFoldRounds bits k (prodFold (w, p) α).1 (prodFold (w, p) α).2 := rfl

theorem level0Fold_take_succ {m : Nat} (epsilon : E) (point oodPoint : List E)
    (table : Vector K (2 ^ m)) (alphas : List E) {i : Nat} {c : E} (hc : alphas[i]? = some c) :
    level0Fold epsilon point oodPoint table (alphas.take (i + 1)) =
      prodFold (level0Fold epsilon point oodPoint table (alphas.take i)) c := by
  simp only [level0Fold, List.take_add_one, hc, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- The stopped script of scalars sent, then a continuation: the scalars, then the stopped
continuation. -/
theorem stopScript_sendList_bind {β : Type} [Inhabited β] (s n : Nat) (F : Unit → Script β) :
    ∀ xs : List E, stopScript s n ((Script.sendList xs).bind F) =
      (Script.sendList xs).bind fun u ↦ stopScript s n (F u)
  | [] => rfl
  | x :: xs => congrArg (Script.send x) (stopScript_sendList_bind s n F xs)

/-- The stopped script of a proof of work, then a continuation: the proof of work, then the
stopped continuation. -/
theorem stopScript_grindBits_bind {β : Type} [Inhabited β] (s n bits : Nat)
    (F : Unit → Script β) :
    stopScript s n ((Script.grindBits bits).bind F) =
      (Script.grindBits bits).bind fun u ↦ stopScript s n (F u) := by
  by_cases hb : bits = 0
  · have : Script.grindBits bits = Script.ret () := by simp [Script.grindBits, hb]
    rw [this]
    rfl
  · have : Script.grindBits bits = Script.grind (Script.ret ()) := by
      simp [Script.grindBits, hb]
    rw [this]
    rfl

/-- **Two stopped scripts that ask a checked challenge are followed alike**, if their stopped
continuations are at each challenge outside `K`: at a challenge in `K` both return. -/
theorem same_stop_sample (G₁ G₂ : E → Script Unit) (ws₁ ws₂ : List Word) (k : Nat)
    (P : History → Prop)
    (hk : ∀ c t, P (⟨.sample, c⟩ :: t) → inK c = false →
      Same ((stopScript 0 k (G₁ c)).moves id ws₁) ((stopScript 0 k (G₂ c)).moves id ws₂) t) :
    ∀ h, P h → Same ((stopScript 0 (k + 1) (Script.sampleE.bind G₁)).moves id ws₁)
      ((stopScript 0 (k + 1) (Script.sampleE.bind G₂)).moves id ws₂) h := by
  intro h hh
  refine same_query P (fun c t hP' ↦ ?_) h hh
  change E at c
  show Same ((if inK c then Script.ret default else stopScript 0 k (G₁ c)).moves id ws₁)
    ((if inK c then Script.ret default else stopScript 0 k (G₂ c)).moves id ws₂) t
  by_cases hK : inK c = true
  · rw [ite_eq_left hK, ite_eq_left hK]
    exact ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
  · rw [ite_eq_right hK, ite_eq_right hK]
    exact hk c t hP' (by simpa using hK)

/-- **The fold challenges so far are the first of `alphas`**, from the `i`-th, for `k` more, up
to the first in `K`, and the matrix `0` is opened inside `queries`. -/
def LevelP (queries : List Nat) (alphas : List E) (i k : Nat) (h : History) : Prop :=
  (∀ j < k, ∀ c, (challengesOf h)[j]? = some c →
    (∀ j' ≤ j, ∀ c', (challengesOf h)[j']? = some c' → inK c' = false) →
    alphas[i + j]? = some c) ∧ Within0 queries h

/-- **The stopped fold rounds of level `0`** on two tables whose folded tables differ by a table
`q` with zero messages and a zero end are followed alike, as `ground_same`. -/
theorem ground_same (bits : Nat) (cont : Array E × Array E → Script Unit)
    (queries : List Nat) (a₁ a₂ : Word) (rest : List Word) (hrows : ∀ x ∈ queries, a₁ x = a₂ x)
    (epsilon : E) (point oodPoint : List E) {m : Nat} (delta : Vector K (2 ^ m))
    (alphas : List E)
    (hr : ∀ i < Whir.initialFold, ∀ x ∈ LeanVM.Prover.wire none (LeanVM.Prover.prodRound
      (level0Fold epsilon point oodPoint delta (alphas.take i))), x = 0)
    (hf : ∀ x ∈ (level0Fold epsilon point oodPoint delta
      (alphas.take Whir.initialFold)).2.toList, x = 0) :
    ∀ (k i : Nat) (w p q p₂ : Array E) (h : History), i + k = Whir.initialFold →
      (w, q) = level0Fold epsilon point oodPoint delta (alphas.take i) → ArrayPlus p₂ p q →
      LevelP queries alphas i k h →
      Same ((stopScript 0 k ((LeanPcs.Prover.groundFoldRounds bits k w p).bind cont)).moves id
          (a₁ :: rest))
        ((stopScript 0 k ((LeanPcs.Prover.groundFoldRounds bits k w p₂).bind cont)).moves id
          (a₂ :: rest)) h := by
  intro k
  induction k with
  | zero =>
    intro i w p q p₂ h hik hst hplus hP
    have hi : i = Whir.initialFold := by omega
    subst hi
    have hq : ∀ x ∈ q.toList, x = 0 := by
      have := hf
      rw [← hst] at this
      exact this
    rw [stopScript_zero, stopScript_zero, hplus.eq_of_zero hq]
    exact moves_same queries a₁ a₂ hrows (cont (w, p)) rest h hP.2
  | succ k ih =>
    intro i w p q p₂ h hik hst hplus hP
    have hi6 : i < Whir.initialFold := by omega
    have hmsg := wire_prodRound_plus w hplus.2.2 (by
      have := hr i hi6
      rwa [← hst] at this)
    rw [groundFoldRounds_succ, groundFoldRounds_succ, hmsg]
    simp only [script_bind_assoc]
    rw [stopScript_sendList_bind, stopScript_sendList_bind]
    have hsend : ∀ x r t, LevelP queries alphas i (k + 1) (⟨.send x, r⟩ :: t) →
        LevelP queries alphas i (k + 1) t := by
      intro x r t hP'
      refine ⟨fun j hj c hc hg ↦ hP'.1 j hj c (by rwa [challengesOf_send]) fun j' hj' c' hc' ↦
        hg j' hj' c' (by rwa [challengesOf_send] at hc'), hP'.2.tail⟩
    have hgrind : ∀ r t, LevelP queries alphas i (k + 1) (⟨.grind, r⟩ :: t) →
        LevelP queries alphas i (k + 1) t := by
      intro r t hP'
      refine ⟨fun j hj c hc hg ↦ hP'.1 j hj c (by rwa [challengesOf_grind]) fun j' hj' c' hc' ↦
        hg j' hj' c' (by rwa [challengesOf_grind] at hc'), hP'.2.tail⟩
    refine sends_same queries a₁ a₂ rest (LevelP queries alphas i (k + 1)) hsend _ _
      (fun h hh ↦ ?_) _ h hP
    rw [stopScript_grindBits_bind, stopScript_grindBits_bind]
    refine grind_same bits a₁ a₂ rest (LevelP queries alphas i (k + 1)) hgrind _ _
      (fun h hh ↦ ?_) h hh
    refine same_stop_sample _ _ _ _ k (LevelP queries alphas i (k + 1))
      (fun c t hP' hcK ↦ ?_) h hh
    have hc : alphas[i]? = some c :=
      hP'.1 0 (by omega) c (challengesOf_sample_zero c t) fun j' hj' c' hc' ↦ by
        obtain rfl : j' = 0 := by omega
        obtain rfl : c = c' := Option.some.inj ((challengesOf_sample_zero c t).symm.trans hc')
        exact hcK
    have hst' : ((LeanVM.Prover.prodFold (w, p) c).1, (LeanVM.Prover.prodFold (w, q) c).2) =
        level0Fold epsilon point oodPoint delta (alphas.take (i + 1)) := by
      rw [level0Fold_take_succ epsilon point oodPoint delta alphas hc, ← hst]
      rfl
    refine ih (i + 1) (LeanVM.Prover.prodFold (w, p) c).1 (LeanVM.Prover.prodFold (w, p) c).2
      (LeanVM.Prover.prodFold (w, q) c).2 (LeanVM.Prover.prodFold (w, p₂) c).2 t (by omega) hst'
      (hplus.foldPairsA c) ⟨fun j hj c' hc' hg ↦ ?_, hP'.2.tail⟩
    have := hP'.1 (j + 1) (by omega) c' hc' fun j' hj' c'' hc'' ↦ by
      rcases j' with _ | j'
      · obtain rfl : c = c'' :=
          Option.some.inj ((challengesOf_sample_zero c t).symm.trans hc'')
        exact hcK
      · exact hg j' (by omega) c'' hc''
    rwa [show i + (j + 1) = i + 1 + j by omega] at this

/-! ## The result -/

/-- **A history is within the challenges `coins` up to its first fold challenge of level `0` in
`K`**: its first challenge is `ε`; each of its next six is the fold challenge of `coins`, if it
and those before it are outside `K`; and each opening of the committed matrix `0` it asks is at
positions of `coins.queries`. -/
def Within (coins : Level0Coins) (history : History) : Prop :=
  (∀ c, (challengesOf history)[0]? = some c → c = coins.epsilon) ∧
  (∀ j c, j < Whir.initialFold → (challengesOf history)[j + 1]? = some c →
    (∀ i ≤ j, ∀ c', (challengesOf history)[i + 1]? = some c' → inK c' = false) →
    coins.alphas[j]? = some c) ∧
  ∀ ps : List Nat, (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer) ∈ history →
    ∀ x ∈ ps, x ∈ coins.queries

/-- **The prover's moves on a table, stopped**: `tableMoves` of the script that returns at the
first fold challenge of level `0` in `K`. -/
def tableMoves (levels : List LeanPcs.Level) (m logInvRate : Nat) (point oodPoint : List E)
    (table : Vector K (2 ^ m)) : Rpm.Free (Move Word) Move.Answer Unit :=
  (stopScript 1 Whir.initialFold
    (LeanPcs.Prover.proveWhir levels m table.toArray point oodPoint)).moves id
    [stackWordFast m logInvRate table.toArray]

/-- **Challenges that a history is within up to its first fold challenge in `K`, its prefixes
are within.** -/
theorem Within.of_prefix {coins : Level0Coins} {h' h : History} (hp : h' <+: h)
    (hw : Within coins h) : Within coins h' := by
  obtain ⟨t, rfl⟩ := hp
  have hc : challengesOf (h' ++ t) = challengesOf h' ++ challengesOf t := by
    rw [challengesOf, challengesOf, challengesOf, List.filterMap_append]
  have hget : ∀ (j : Nat) (c : E), (challengesOf h')[j]? = some c →
      (challengesOf (h' ++ t))[j]? = some c := fun j c hj ↦ by
    rw [hc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
    exact hj
  have hback : ∀ (i j : Nat) (c c' : E), i ≤ j → (challengesOf h')[j]? = some c →
      (challengesOf (h' ++ t))[i]? = some c' → (challengesOf h')[i]? = some c' :=
    fun i j c c' hij hj hi ↦ by
      have hlt : i < (challengesOf h').length :=
        lt_of_le_of_lt hij (List.getElem?_eq_some_iff.mp hj).1
      rwa [hc, List.getElem?_append_left hlt] at hi
  exact ⟨fun c hj ↦ hw.1 c (hget 0 c hj),
    fun j c hlt hj hK ↦ hw.2.1 j c hlt (hget (j + 1) c hj) fun i hi c' hc' ↦
      hK i hi c' (hback (i + 1) (j + 1) c c' (by omega) hj hc'),
    fun ps hmem ↦ hw.2.2 ps (List.mem_append_left _ hmem)⟩

theorem exists_levelsA_tail (mu : Nat) (level : Whir.Level) (bits : Nat) (rest : List LeanPcs.Level) :
    ∃ K : Array E × Array E → Script Unit, ∀ w p,
      LeanPcs.Prover.levelsA mu (⟨level, bits⟩ :: rest) w p =
        (LeanPcs.Prover.groundFoldRounds bits level.fold w p).bind K :=
  ⟨_, fun _ _ ↦ rfl⟩

/-- **Adding an invisible table keeps the stopped moves** along every history within the
challenges up to its first fold challenge of level `0` in `K`. -/
theorem tableMoves_add_invisible {m logInvRate : Nat} (first : LeanPcs.Level)
    (rest : List LeanPcs.Level) (hfold : first.whir.fold = Whir.initialFold)
    (point oodPoint : List E) (coins : Level0Coins) (table delta : Vector K (2 ^ m))
    (hinv : Invisible m logInvRate point oodPoint coins delta) (history : History)
    (hwithin : Within coins history) :
    Same (tableMoves (first :: rest) m logInvRate point oodPoint table)
      (tableMoves (first :: rest) m logInvRate point oodPoint (addWords table delta))
      history := by
  obtain ⟨level, bits⟩ := first
  obtain ⟨cont, hK⟩ := exists_levelsA_tail m level bits rest
  have hsample : ∀ t : Vector K (2 ^ m),
      tableMoves (⟨level, bits⟩ :: rest) m logInvRate point oodPoint t =
        .query .sample fun c ↦ (stopScript 0 Whir.initialFold
          ((LeanPcs.Prover.groundFoldRounds bits level.fold
            (LeanVM.Prover.basisTableA m [1, c] [.ood point 0, .ood oodPoint 0])
            (LeanVM.Prover.stackTableA m t.toArray)).bind cont)).moves id
            [stackWordFast m logInvRate t.toArray] := fun t ↦ by
    unfold tableMoves LeanPcs.Prover.proveWhir
    simp only [hK]
    rfl
  have hfold' : level.fold = Whir.initialFold := hfold
  rw [hsample, hsample]
  refine same_query (Within coins) (fun c t hP ↦ ?_) history hwithin
  change E at c
  have hc : c = coins.epsilon := hP.1 c (challengesOf_sample_zero c t)
  subst hc
  rw [hfold']
  refine ground_same bits cont coins.queries _ _ [] (fun x hx ↦
    (stackWordFast_add_eq table delta (hinv.rows x hx)).symm) coins.epsilon point oodPoint delta
    coins.alphas (fun i hi ↦ hinv.rounds i hi) hinv.folded Whir.initialFold 0 _ _ _ _ t
    (by omega) rfl (arrayPlus_stackTableA table delta) ⟨fun j hj c' hc' hg ↦ ?_,
      fun ps hmem x hx ↦ ?_⟩
  · have := hP.2.1 j c' hj hc' fun i hi c'' hc'' ↦ hg i hi c'' hc''
    simpa using this
  · exact hP.2.2 ps (List.mem_cons_of_mem _ hmem) x hx

end LeanPcs.Zk

end
