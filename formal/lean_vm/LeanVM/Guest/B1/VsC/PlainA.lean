/-
  LeanVM.Guest.B1.VsC.PlainA

  `keccak_plain_rounds`' two specializations complete placed, storing their challenges into their
  caller's `point`.
-/

module

public import LeanVM.Guest.B1.VsC.KRoundsA
public import LeanVM.Guest.B1.KeccakGkr.Plain

/-!
# `keccak_plain_rounds`, placed

`keccak_plain_rounds__L6_L0` and `__L4_L1` (the template `plainBody k0 n`,
`KeccakGkr/Plain.lean`) have no words of their own: they read the `3n` stream words at the cursor
(each round's `c₀`, `c₂` and nonce) and the window table `tabs` (each round's inlined
`grind_check` of one bit), and store round `i`'s challenge at `point[i]`, in their caller's array.
On every memory holding the stream words, the window table and the honest challenges
(`plainRun`'s) at `point`, defined below `2^11`, the forward evaluation on the oracle `plW` (the
grinds' honest windows) holds every atom (`callAtA_fwdH`): the atoms outside the grinds by their
equations and the memory (`plNG`, `plOkA`); the rounds compute `plainRun`, their grinds passing on
the honest nonces (`plRound_step`, `plain_chainC`), so the stored words are `plainRun`'s and each
grind's word is the honest one, at which its `grind_check` holds and is exact. One proof for both
specializations (`plain_placedG`), the template's shape facts one kernel decision each.
-/

namespace LeanVM.Guest.B1.VsC

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.Complete LeanVM.Guest.B1.Fwd LeanVM.Guest.Value LeanVM.Guest
open LeanVM.Guest.B1.VerifySub
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The template's parts -/

/-- Round `i`'s statements before its `grind_check`. -/
def plPre (k i : ℕ) : List Stmt :=
  fsNextT (.n 7) (3 * i) (plainA k i) ++ fsNextT (.n 7) (3 * i + 1) (plainA k i + 3) ++
    fsNonceT (.n 7) (3 * i + 2) (plainA k i + 6) ++ plainMid k i ++
    [keccakA (plainIns k i) ((List.range 13).map fun j ↦ .n (plainO i + j))]

/-- Round `i`'s inlined `grind_check`. -/
def plGc (i : ℕ) : List Stmt := gcInlineT 1 (plainO i + 13) (.n (plainO i + 1)) (.n 10)

/-- Round `i`'s statements after it: the claim, the store. -/
def plPost (k i : ℕ) : List Stmt :=
  [.atom (.add (.n (plainO i + 77)) (plainVIn i) (.n (plainA k i + 3))),
    .atom (.load (.n (plainO i)) (.n 9) i),
    .atom (.mul (.n (plainO i + 78)) (.n (plainO i)) (.n (plainA k i + 3))),
    .atom (.add (.n (plainO i + 79)) (.n (plainO i + 77)) (.n (plainO i + 78))),
    .atom (.mul (.n (plainO i + 80)) (.n (plainO i)) (.n (plainO i + 79))),
    .atom (.add (.n (plainO i + 81)) (.n (plainA k i)) (.n (plainO i + 80)))]

theorem plainRound_split (k i : ℕ) : plainRound k i = plPre k i ++ plGc i ++ plPost k i := rfl

/-- The statements outside the grinds. -/
def plNG (k n : ℕ) : List Stmt :=
  plainHead k ++ ((List.range n).map fun i ↦ plPre k i ++ plPost k i).flatten ++ plainTail n

/-- Round `i`'s store: its challenge at `point[i]`. -/
def plStore (i : ℕ) : Atom := .load (.n (plainO i)) (.n 9) i

/-- The stores of `plainBody k n`. -/
def plStores (n : ℕ) : List Atom := (List.range n).map plStore

/-- What the kernel checks of a plain template: a straight leaf; outside the grinds its loads
through the cursor and `point`, and no hint; no allocation; its stores the challenges'; its
returns `plainRets n`. -/
def plOkA (k n : ℕ) : Bool :=
  leafChecks 11 (plainBody k n) &&
    (atomsOf (plNG k n)).all (loadOkB [(7, 3 * n), (9, n), (9, n)]) &&
    (atomsOf (plainBody k n)).all (fun a => !atomAllocB a) &&
    storesOf 11 (plainBody k n) == plStores n && retOf (plainBody k n) == some (plainRets n)

theorem mem_plainBody {k n : ℕ} {a : Atom} (h : Stmt.atom a ∈ plainBody k n) :
    Stmt.atom a ∈ plNG k n ∨ ∃ i < n, Stmt.atom a ∈ plGc i := by
  simp only [plainBody, plainPre, plNG, List.mem_append, List.mem_flatten, List.mem_map,
    List.mem_range, List.mem_singleton, reduceCtorEq, or_false] at h ⊢
  rcases h with (h | ⟨l, ⟨i, hi, rfl⟩, h⟩) | h
  · exact Or.inl (Or.inl (Or.inl h))
  · rw [plainRound_split, List.mem_append, List.mem_append] at h
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (Or.inr ⟨_, ⟨i, hi, rfl⟩, List.mem_append_left _ h⟩))
    · exact Or.inr ⟨i, hi, h⟩
    · exact Or.inl (Or.inl (Or.inr ⟨_, ⟨i, hi, rfl⟩, List.mem_append_right _ h⟩))
  · exact Or.inl (Or.inr h)

theorem mem_plainBody_gc {k n i : ℕ} (hi : i < n) {s : Stmt} (h : s ∈ plGc i) :
    s ∈ plainBody k n := by
  simp only [plainBody, plainPre, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨_, ⟨i, hi, rfl⟩, by rw [plainRound_split]; simp [h]⟩))

theorem mem_plainBody_ng {k n : ℕ} {s : Stmt} (h : s ∈ plNG k n) : s ∈ plainBody k n := by
  simp only [plainBody, plainPre, plNG, List.mem_append, List.mem_flatten, List.mem_map,
    List.mem_range] at h ⊢
  rcases h with (h | ⟨l, ⟨i, hi, rfl⟩, h⟩) | h
  · exact Or.inl (Or.inl (Or.inl h))
  · refine Or.inl (Or.inl (Or.inr ⟨_, ⟨i, hi, rfl⟩, ?_⟩))
    rw [plainRound_split]
    simp only [List.mem_append] at h ⊢
    tauto
  · exact Or.inl (Or.inr h)

theorem mem_plNG_round {k n i : ℕ} (hi : i < n) {s : Stmt} (h : s ∈ plPre k i ∨ s ∈ plPost k i) :
    s ∈ plNG k n := by
  simp only [plNG, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨_, ⟨i, hi, rfl⟩, by simpa only [List.mem_append] using h⟩)

theorem mem_plNG_head {k n : ℕ} {s : Stmt} (h : s ∈ plainHead k) : s ∈ plNG k n := by
  simp only [plNG, List.mem_append]
  exact Or.inl (Or.inl h)

theorem mem_plNG_tail {k n : ℕ} {s : Stmt} (h : s ∈ plainTail n) : s ∈ plNG k n := by
  simp only [plNG, List.mem_append]
  exact Or.inr h

/-! ## A round, completely -/

section Round

variable {rd : Reader} {σ : Val}

/-- The sponge before round `q`'s words: the start (the waiting scalar `w` with `k0 = 1`), then
round `q - 1`'s capacity. -/
def plSt (σ : Val) (k0 : ℕ) (w : E) (q : ℕ) : Fs :=
  if q = 0 then plainStart k0 ((plainCap 0).map σ) w else ⟨(plainCap q).map σ, []⟩

theorem plSt_succ (k0 : ℕ) (w : E) (q : ℕ) : plSt σ k0 w (q + 1) = ⟨(plainCap (q + 1)).map σ, []⟩ := by
  simp [plSt]

theorem plPre_fsNext {k i off b : ℕ} (hm : ∀ s ∈ fsNextT (.n 7) off b, s ∈ plPre k i)
    (H : ∀ a, Stmt.atom a ∈ plPre k i → (∀ d o, a ≠ .load d (.n 9) o) → a.Holds rd σ) :
    LoadHolds rd (σ (.n 7)) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsObserve :=
  fsNextT_facts fun a ha ↦ H a (hm _ ha) fun d o he ↦ by
    subst he; simp [fsNextT, fsPackT] at ha

/-- **Round `i`'s reads and packed words**, from its atoms before the grind. -/
theorem plRound_packs {k i : ℕ}
    (H : ∀ a, Stmt.atom a ∈ plPre k i → (∀ d o, a ≠ .load d (.n 9) o) → a.Holds rd σ) :
    (LoadHolds rd (σ (.n 7)) (3 * i) (σ (.n (plainA k i))) ∧
      FsPackOk σ (.n (plainA k i)) (plainA k i + 1) dsObserve) ∧
    (LoadHolds rd (σ (.n 7)) (3 * i + 1) (σ (.n (plainA k i + 3))) ∧
      FsPackOk σ (.n (plainA k i + 3)) (plainA k i + 3 + 1) dsObserve) ∧
    (LoadHolds rd (σ (.n 7)) (3 * i + 2) (σ (.n (plainA k i + 6))) ∧
      FsPackOk σ (.n (plainA k i + 6)) (plainA k i + 6 + 1) dsPowNonce) := by
  refine ⟨plPre_fsNext (fun s hs ↦ by simp [plPre, hs]) H,
    plPre_fsNext (fun s hs ↦ by simp [plPre, hs]) H, ?_⟩
  exact fsNonceT_facts fun a ha ↦ H a (by simp [plPre, ha]) fun d o he ↦ by
    subst he; simp [fsNonceT, fsPackT] at ha

/-- **A round's permutation and claim**: on a sponge `s` whose cells the permutation reads (the
waiting scalars' and the nonce's rate cells and the capacity), its grind passing, the grind's word
is the nonce's permutation's cell `1`, the grind's squeeze is the challenge and the capacity
after, and the claim is the round polynomial's value. -/
theorem plRound_factsG {k i : ℕ}
    (H : ∀ a, (Stmt.atom a ∈ plPre k i ∨ Stmt.atom a ∈ plPost k i) →
      (∀ d o, a ≠ .load d (.n 9) o) → a.Holds rd σ) {s : Fs}
    (hlen : s.pend.length ≠ rateScalars)
    (hin : (plainIns k i).map σ = rateOf (s.pend ++ [(σ (.n (plainA k i + 6)), dsPowNonce)]) ++ s.cap)
    (hok : s.GrindOk grindBits2 (σ (.n (plainA k i + 6)))) :
    σ (.n (plainO i + 1)) = cellsOfState (s.nonceState (σ (.n (plainA k i + 6)))) false
        ⟨1, by omega⟩ ∧
      s.grindSqueeze grindBits2 (σ (.n (plainA k i + 6))) =
        (σ (.n (plainO i)), ⟨(capV (plainO i + 8)).map σ, []⟩) ∧
      σ (.n (plainO i + 81)) = σ (.n (plainA k i)) + σ (.n (plainO i)) *
        ((σ (plainVIn i) + σ (.n (plainA k i + 3))) + σ (.n (plainO i)) * σ (.n (plainA k i + 3))) := by
  have Hq : ∀ a, Stmt.atom a ∈ plPost k i → (∀ d o, a ≠ .load d (.n 9) o) → a.Holds rd σ :=
    fun a ha hn ↦ H a (Or.inr ha) hn
  have hk : (Atom.keccak (plainIns k i) ((List.range 13).map fun j ↦ .n (plainO i + j)) false
      false).Holds rd σ := H _ (Or.inl (by simp [plPre, keccakA])) (by simp)
  have q0 := grind_atom_ok (bits := grindBits2) (by rw [grindBits2_eq]; decide) hlen hk hin hok
  have e77 : σ (.n (plainO i + 77)) = σ (plainVIn i) + σ (.n (plainA k i + 3)) :=
    Hq (.add (.n (plainO i + 77)) (plainVIn i) (.n (plainA k i + 3))) (by simp [plPost]) (by simp)
  have e78 : σ (.n (plainO i + 78)) = σ (.n (plainO i)) * σ (.n (plainA k i + 3)) :=
    Hq (.mul (.n (plainO i + 78)) (.n (plainO i)) (.n (plainA k i + 3))) (by simp [plPost]) (by simp)
  have e79 : σ (.n (plainO i + 79)) = σ (.n (plainO i + 77)) + σ (.n (plainO i + 78)) :=
    Hq (.add (.n (plainO i + 79)) (.n (plainO i + 77)) (.n (plainO i + 78))) (by simp [plPost])
      (by simp)
  have e80 : σ (.n (plainO i + 80)) = σ (.n (plainO i)) * σ (.n (plainO i + 79)) :=
    Hq (.mul (.n (plainO i + 80)) (.n (plainO i)) (.n (plainO i + 79))) (by simp [plPost]) (by simp)
  have e81 : σ (.n (plainO i + 81)) = σ (.n (plainA k i)) + σ (.n (plainO i + 80)) :=
    Hq (.add (.n (plainO i + 81)) (.n (plainA k i)) (.n (plainO i + 80))) (by simp [plPost])
      (by simp)
  refine ⟨q0.1, ?_, by rw [e81, e80, e79, e78, e77]⟩
  rw [q0.2]
  simp [capV, Nat.add_assoc]

/-- The words round `q` reads. -/
def plMsg (σ : Val) (k q : ℕ) : E × E × E :=
  (σ (.n (plainA k q)), σ (.n (plainA k q + 3)), σ (.n (plainA k q + 6)))

/-- **Round `q` on the carried sponge**: its grind passing, its grind's word is the nonce's
permutation's cell `1`, its squeeze the challenge and the next round's sponge, its claim the round
polynomial's value. -/
theorem plRound_step {k0 q : ℕ} {w : E}
    (H : ∀ a, (Stmt.atom a ∈ plPre k0 q ∨ Stmt.atom a ∈ plPost k0 q) →
      (∀ d o, a ≠ .load d (.n 9) o) → a.Holds rd σ)
    (hp : k0 = 1 → (σ (.n 16), σ (.n 17)) = Keccak.scalarCells w dsObserve)
    (h16 : k0 = 1 → (σ (.n 16), σ (.n 17)) = (σ (.n 5), σ (.n 6)))
    (hok : ((plSt σ k0 w q).absorbAll [σ (.n (plainA k0 q)), σ (.n (plainA k0 q + 3))]
      dsObserve).GrindOk grindBits2 (σ (.n (plainA k0 q + 6)))) :
    σ (.n (plainO q + 1)) = cellsOfState (((plSt σ k0 w q).absorbAll [σ (.n (plainA k0 q)),
        σ (.n (plainA k0 q + 3))] dsObserve).nonceState (σ (.n (plainA k0 q + 6)))) false
        ⟨1, by omega⟩ ∧
      ((plSt σ k0 w q).absorbAll [σ (.n (plainA k0 q)), σ (.n (plainA k0 q + 3))]
        dsObserve).grindSqueeze grindBits2 (σ (.n (plainA k0 q + 6))) =
        (σ (.n (plainO q)), ⟨(plainCap (q + 1)).map σ, []⟩) ∧
      σ (.n (plainA k0 q)) + σ (.n (plainO q)) * ((σ (plainVIn q) + σ (.n (plainA k0 q + 3))) +
        σ (.n (plainO q)) * σ (.n (plainA k0 q + 3))) = σ (plainVIn (q + 1)) := by
  have Hp : ∀ a, Stmt.atom a ∈ plPre k0 q → (∀ d o, a ≠ .load d (.n 9) o) → a.Holds rd σ :=
    fun a ha hn ↦ H a (Or.inl ha) hn
  obtain ⟨⟨-, p0⟩, ⟨-, p2⟩, ⟨-, pn⟩⟩ := plRound_packs Hp
  have s0 := fsNext_scalar p0
  have s2 := fsNext_scalar p2
  have sn := fsNonce_scalar pn
  have fin : ∀ {s : Fs}, s.pend.length ≠ rateScalars →
      (plainIns k0 q).map σ = rateOf (s.pend ++ [(σ (.n (plainA k0 q + 6)), dsPowNonce)]) ++ s.cap →
      s.GrindOk grindBits2 (σ (.n (plainA k0 q + 6))) →
      σ (.n (plainO q + 1)) = cellsOfState (s.nonceState (σ (.n (plainA k0 q + 6)))) false
        ⟨1, by omega⟩ ∧
      s.grindSqueeze grindBits2 (σ (.n (plainA k0 q + 6))) =
        (σ (.n (plainO q)), ⟨(plainCap (q + 1)).map σ, []⟩) ∧
      σ (.n (plainA k0 q)) + σ (.n (plainO q)) * ((σ (plainVIn q) + σ (.n (plainA k0 q + 3))) +
        σ (.n (plainO q)) * σ (.n (plainA k0 q + 3))) = σ (plainVIn (q + 1)) := by
    intro s hlen hin hok
    obtain ⟨h1, h2, h3⟩ := plRound_factsG H hlen hin hok
    exact ⟨h1, by rw [h2, plainCap_succ], by rw [plainVIn_succ, h3]⟩
  by_cases hq : k0 = 1 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := hq
    have hst : (plSt σ 1 w 0).absorbAll [σ (.n (plainA 1 0)), σ (.n (plainA 1 0 + 3))] dsObserve =
        ⟨(capV 11).map σ, [(w, dsObserve), (σ (.n (plainA 1 0)), dsObserve),
          (σ (.n (plainA 1 0 + 3)), dsObserve)]⟩ := rfl
    rw [hst] at hok ⊢
    refine fin (by simp [rateScalars]) ?_ hok
    have e16 := hp rfl
    simp only [plainIns, plainA, and_self, ↓reduceIte] at s0 s2 sn ⊢
    dsimp only [List.cons_append, List.nil_append]
    rw [rateOf_four, ← e16, ← s0, ← s2, ← sn]
    rfl
  · have hz : σ (.n (plainA k0 q + 9)) = 0 ∧ σ (.n (plainA k0 q + 10)) = 0 := by
      have m : ∀ j, Stmt.atom (.const (.n j) (word 0 0)) ∈ plainMid k0 q → σ (.n j) = 0 := by
        intro j hj
        have := Hp (.const (.n j) (word 0 0)) (by simp [plPre, hj]) (by simp)
        simpa [Atom.Holds, word_zero] using this
      exact ⟨m _ (by simp [plainMid, hq]), m _ (by simp [plainMid, hq])⟩
    have hst : (plSt σ k0 w q).absorbAll [σ (.n (plainA k0 q)), σ (.n (plainA k0 q + 3))] dsObserve =
        ⟨(plainCap q).map σ, [(σ (.n (plainA k0 q)), dsObserve),
          (σ (.n (plainA k0 q + 3)), dsObserve)]⟩ := by
      by_cases h0 : q = 0
      · subst h0
        have hk1 : k0 ≠ 1 := fun h ↦ hq ⟨h, rfl⟩
        simp [plSt, plainStart, hk1, Fs.absorbAll, Fs.absorb, rateScalars]
      · simp [plSt, h0, Fs.absorbAll, Fs.absorb, rateScalars]
    rw [hst] at hok ⊢
    refine fin (by simp [rateScalars]) ?_ hok
    have hins : plainIns k0 q = [.n (plainA k0 q + 1), .n (plainA k0 q + 2), .n (plainA k0 q + 4),
        .n (plainA k0 q + 5), .n (plainA k0 q + 7), .n (plainA k0 q + 8), .n (plainA k0 q + 9),
        .n (plainA k0 q + 10)] ++ plainCap q := by simp [plainIns, hq]
    rw [hins]
    dsimp only [List.cons_append, List.nil_append]
    rw [rateOf_three, ← s0, ← s2, ← sn]
    simp only [List.map_cons, hz.1, hz.2]
    rfl

theorem grinds2_consP (m : E × E × E) (ms : List (E × E × E)) :
    grinds2 (m :: ms) = ([m.1, m.2.1], m.2.2) :: grinds2 ms := rfl

/-- **The rounds chained**, their grinds passing: rounds `k ..< k + m` run `plainRun` from round
`k`'s claim and sponge, each grind's word the nonce's permutation's cell `1`. -/
theorem plain_chainC {k0 N : ℕ} {w : E}
    (H : ∀ q < N, ∀ a, (Stmt.atom a ∈ plPre k0 q ∨ Stmt.atom a ∈ plPost k0 q) →
      (∀ d o, a ≠ .load d (.n 9) o) → a.Holds rd σ)
    (hp : k0 = 1 → (σ (.n 16), σ (.n 17)) = Keccak.scalarCells w dsObserve)
    (h16 : k0 = 1 → (σ (.n 16), σ (.n 17)) = (σ (.n 5), σ (.n 6))) :
    ∀ m k : ℕ, k + m ≤ N →
    GrindsOk grindBits2 (grinds2 ((List.range' k m).map (plMsg σ k0))) (plSt σ k0 w k) →
    plainRun ((List.range' k m).map (plMsg σ k0)) (σ (plainVIn k)) (plSt σ k0 w k) =
      ((List.range' k m).map fun q ↦ σ (.n (plainO q)), σ (plainVIn (k + m)), plSt σ k0 w (k + m)) ∧
    ∀ q, k ≤ q → q < k + m →
      σ (.n (plainO q + 1)) = cellsOfState (((plSt σ k0 w q).absorbAll [σ (.n (plainA k0 q)),
        σ (.n (plainA k0 q + 3))] dsObserve).nonceState (σ (.n (plainA k0 q + 6)))) false
        ⟨1, by omega⟩ ∧
      ((plSt σ k0 w q).absorbAll [σ (.n (plainA k0 q)), σ (.n (plainA k0 q + 3))]
        dsObserve).GrindOk grindBits2 (σ (.n (plainA k0 q + 6)))
  | 0, k, _, _ => ⟨rfl, fun q h1 h2 ↦ absurd h2 (by omega)⟩
  | m + 1, k, hle, hg => by
    rw [List.range'_succ, List.map_cons, grinds2_consP] at hg
    obtain ⟨hok, hg'⟩ := hg
    obtain ⟨h1, hsq, hv⟩ := plRound_step (H k (by omega)) hp h16 hok
    simp only [plMsg] at hg'
    rw [hsq, ← plSt_succ (σ := σ) k0 w k] at hg'
    obtain ⟨ih, ihq⟩ := plain_chainC H hp h16 m (k + 1) (by omega) hg'
    refine ⟨?_, fun q hq1 hq2 ↦ ?_⟩
    · rw [List.range'_succ, List.map_cons, List.map_cons,
        show plMsg σ k0 k = (σ (.n (plainA k0 k)), σ (.n (plainA k0 k + 3)),
          σ (.n (plainA k0 k + 6))) from rfl,
        plainRun_step hsq hv, ← plSt_succ (σ := σ) k0 w k, ih,
        show k + 1 + m = k + (m + 1) by omega]
    · rcases Nat.eq_or_lt_of_le hq1 with rfl | hq1
      · exact ⟨h1, hok⟩
      · exact ihq q (by omega) (by omega)

end Round

/-! ## Placed -/

variable {fs : String → ℕ} {al : String → Bool} {cert : String → V → ℕ}

/-- `keccak_plain_rounds`' returns on the honest run. -/
noncomputable def plainRetsW (k0 n : ℕ) (rounds : List (E × E × E)) (value cur w : E) (f : List E) :
    List E :=
  (plainRun rounds value (plainStart k0 f w)).2.2.cap ++
    [cur * gen ^ (3 * n), (plainRun rounds value (plainStart k0 f w)).2.1]

/-- What `keccak_plain_rounds` needs of the memory: the window table, the stream words and the
honest challenges. -/
def PlainPre (k0 : ℕ) (cur pt tabs value w : E) (f : List E) (rounds : List (E × E × E))
    (rd : Reader) : Prop :=
  WinTabs rd tabs ∧ ReadsAt rd cur (rounds.flatMap fun c ↦ [c.1, c.2.1, c.2.2]) ∧
    ReadsAt rd pt (plainRun rounds value (plainStart k0 f w)).1

/-- The words `keccak_plain_rounds` reads and writes lie in the region `R`: the stream words, the
challenges and the window table. -/
def PlainRegion (cur pt tabs : E) (n : ℕ) (R : ℕ → Prop) : Prop :=
  (∀ t < 3 * n, ∃ m, cur.limb 0 * addressOfIndex t = addressOfIndex m ∧ R m) ∧
    (∀ t < n, ∃ m, pt.limb 0 * addressOfIndex t = addressOfIndex m ∧ R m) ∧
    ∀ t < 2 ^ winTabBits, ∃ m, tabs.limb 0 * addressOfIndex t = addressOfIndex m ∧ R m

theorem plainRun_len : ∀ (rounds : List (E × E × E)) (v : E) (s : Fs),
    (plainRun rounds v s).1.length = rounds.length
  | [], _, _ => rfl
  | (_, _, _) :: rest, v, s => by simp only [plainRun, List.length_cons, plainRun_len rest]

/-- Round `q`'s grind's word on the honest run: its nonce's permutation's cell `1`. -/
noncomputable def plGw (rounds : List (E × E × E)) (v : E) (s0 : Fs) (q : ℕ) : E :=
  cellsOfState ((((plainRun (rounds.take q) v s0).2.2).absorbAll [(rounds.getD q default).1,
    (rounds.getD q default).2.1] dsObserve).nonceState (rounds.getD q default).2.2) false
    ⟨1, by omega⟩

/-- **The oracle**: round `q`'s `grind_check`'s honest windows at its window values
`plainO q + 13 + j` (`40 + 93q + j`). -/
noncomputable def plW (rounds : List (E × E × E)) (v : E) (s0 : Fs) (i : ℕ) : E :=
  gcWin 1 (plGw rounds v s0 ((i - 40) / 93)) ((i - 40) % 93)

theorem loadOkB2 {a b n1 n2 : ℕ} {d q : V} {off : ℕ}
    (h : loadOkB [(a, n1), (b, n2), (b, n2)] (.load d q off) = true) :
    (q = .n a ∧ off < n1) ∨ (q = .n b ∧ off < n2) := by
  rcases loadOkB3 h with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr h

set_option maxHeartbeats 4000000 in
/-- **A plain template completes placed**: on the stream words (their grinds passing on the honest
nonces), the window table and the honest challenges, its words in the region `R`, with `k0 = 1` the
waiting scalar `w`'s rate cells `p0`, `p1`. -/
theorem plain_placedG {k : ℕ} (hk : 11 ≤ k) {name : String} {fn : Fn} {k0 n : ℕ} (hn1 : 1 ≤ n)
    (hn6 : n ≤ 6) (hfind : coreProgram.find? name = some fn) (hparams : fn.params = plainParams)
    (hbody : fn.body = plainBody k0 n) (hok : plOkA k0 n = true)
    {f0 f1 f2 f3 f4 p0 p1 cur value pt tabs w : E} {rounds : List (E × E × E)}
    (hw : k0 = 1 → (p0, p1) = Keccak.scalarCells w dsObserve) (hrl : rounds.length = n)
    (hgr : GrindsOk grindBits2 (grinds2 rounds) (plainStart k0 [f0, f1, f2, f3, f4] w))
    {R : ℕ → Prop} (hR : PlainRegion cur pt tabs n R) (fp c0 : ℕ) :
    CallAtA fs al cert k name [f0, f1, f2, f3, f4, p0, p1, cur, value, pt, tabs]
      (plainRetsW k0 n rounds value cur w [f0, f1, f2, f3, f4]) R (fun _ => False) (fun _ => True)
      (PlainPre k0 cur pt tabs value w [f0, f1, f2, f3, f4] rounds) PostQuiet (fs name) fp c0 c0 := by
  simp only [plOkA, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hck, hng⟩, hna⟩, hSeq⟩, hret⟩ := hok
  have hlp : coreProgram.loop name = false :=
    loop_false_of_ret (hfind := hfind) (by rw [hbody, plainBody]) (by simp [plainRets])
  set f : List E := [f0, f1, f2, f3, f4] with hf
  set args : List E := [f0, f1, f2, f3, f4, p0, p1, cur, value, pt, tabs] with hargs
  have hck' : leafChecks args.length fn.body = true := by rw [hbody]; exact hck
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (by
    simp only [leafChecks, Bool.and_eq_true] at hck'; exact hck'.1.1)
  have e := callAtA_fwdH (fs := fs) (al := al) (cert := cert) (k := k) (R := R) (D := fun _ => False)
    (Out := fun _ => True) (fp := fp) (c := c0) (rets := plainRetsW k0 n rounds value cur w f)
    (plW rounds value (plainStart k0 f w)) [] [] hfind hlp (by rw [hparams]; rfl) hck'
    ⟨by simp, List.Pairwise.nil⟩ (fun _ _ => trivial) (fun _ h => h.elim)
    (Pre := PlainPre k0 cur pt tabs value w f rounds)
    fun rd hlow _ ⟨htab, hcur, hpt⟩ σ hσ => ?_
  · simpa using e
  set S := storesOf args.length fn.body with hS
  have hSr : S = plStores n := by rw [hS, hbody]; exact hSeq
  have hG : ∀ a, Stmt.atom a ∈ fn.body → Good rd S (plW rounds value (plainStart k0 f w)) σ a :=
    fun a ha => hσ ▸ fwd_good hc' a ha
  have hσp : ∀ i (hi : i < 11), σ (.n i) = args.getD i 0 := fun i hi => by
    rw [hσ]; exact fwd_param hc' (by simpa [hargs] using hi)
  have hσ7 : σ (.n 7) = cur := hσp 7 (by omega)
  have hσ8 : σ (.n 8) = value := hσp 8 (by omega)
  have hσ9 : σ (.n 9) = pt := hσp 9 (by omega)
  have hσ10 : σ (.n 10) = tabs := hσp 10 (by omega)
  have hrc := gcRc_of_lowDef hk hlow
  have hchl : (plainRun rounds value (plainStart k0 f w)).1.length = n := by rw [plainRun_len, hrl]
  have hcl3 : (rounds.flatMap fun m ↦ [m.1, m.2.1, m.2.2]).length = 3 * n := by
    rw [length_flatMap_triples, hrl]
  -- The atoms outside the grinds, but the stores, hold.
  have hNG : ∀ a, Stmt.atom a ∈ plNG k0 n → a ∉ S → a.Holds rd σ := fun a ha haS => by
    have hok' := List.all_eq_true.mp hng a (mem_atomsOf' ha)
    refine atom_holds_ng (hG a (hbody ▸ mem_plainBody_ng ha)) fun hn => ?_
    cases a with
    | load d q off =>
      simp only [Side, haS, ↓reduceIte]
      rcases loadOkB2 hok' with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
      · rw [hσ7]; exact ⟨(hcur off (by omega)).1, by rw [(hcur off (by omega)).2]; rfl⟩
      · rw [hσ9]; exact ⟨(hpt off (by omega)).1, by rw [(hpt off (by omega)).2]; rfl⟩
    | hint => simp [loadOkB] at hok'
    | _ => simp only [loadOkB, hn, Bool.not_true, Bool.false_eq_true] at hok'
  have notS : ∀ a : Atom, (∀ d o, a ≠ .load d (.n 9) o) → a ∉ S := fun a h hm => by
    rw [hSr] at hm
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hm
    exact h _ _ rfl
  have Hr : ∀ q < n, ∀ a, (Stmt.atom a ∈ plPre k0 q ∨ Stmt.atom a ∈ plPost k0 q) →
      (∀ d o, a ≠ .load d (.n 9) o) → a.Holds rd σ := fun q hq a ha hn =>
    hNG a (mem_plNG_round hq ha) (notS a hn)
  -- The head: the capacity and the waiting word's cells.
  have Hhead : ∀ a, Stmt.atom a ∈ plainHead k0 → a.Holds rd σ := fun a ha ↦
    hNG a (mem_plNG_head ha) (notS a (by
      intro d o he; subst he
      simp only [plainHead, List.mem_append, List.mem_map, List.mem_range] at ha
      rcases ha with ⟨j, -, hj⟩ | ha
      · cases hj
      · split at ha <;> simp at ha))
  have hcopy : ∀ j < 5, σ (.n (11 + j)) = σ (.n j) := fun j hj ↦
    Hhead (.copy (.n (11 + j)) (.n j)) (by
      simp only [plainHead, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨j, hj, rfl⟩)
  have hcap0 : (plainCap 0).map σ = f := by
    simp only [plainCap, ↓reduceIte, capV, List.map_cons, List.map_nil]
    rw [show (11 : ℕ) = 11 + 0 from rfl, hcopy 0 (by omega), hcopy 1 (by omega),
      hcopy 2 (by omega), hcopy 3 (by omega), hcopy 4 (by omega), hσp 0 (by omega),
      hσp 1 (by omega), hσp 2 (by omega), hσp 3 (by omega), hσp 4 (by omega)]
    rfl
  have h16 : k0 = 1 → (σ (.n 16), σ (.n 17)) = (σ (.n 5), σ (.n 6)) := by
    rintro rfl
    rw [Hhead (.copy (.n 16) (.n 5)) (by simp [plainHead]),
      Hhead (.copy (.n 17) (.n 6)) (by simp [plainHead])]
  have hp : k0 = 1 → (σ (.n 16), σ (.n 17)) = Keccak.scalarCells w dsObserve := fun h ↦ by
    rw [h16 h, hσp 5 (by omega), hσp 6 (by omega)]
    exact hw h
  have hst0 : plSt σ k0 w 0 = plainStart k0 f w := by simp [plSt, hcap0]
  -- The words read are `rounds`.
  have hmsσ : (List.range n).map (plMsg σ k0) = rounds := by
    refine flatMap_triples_inj _ _ (readsAt_eq (p := cur) (rd := rd) ?_ hcur
      (by rw [length_flatMap_triples, length_flatMap_triples, hrl]; simp))
    rw [← hσ7]
    exact readsAt_triples n fun q hq ↦ by
      obtain ⟨⟨l0, -⟩, ⟨l2, -⟩, ⟨ln, -⟩⟩ := plRound_packs (fun a ha hn ↦ Hr q hq a (Or.inl ha) hn)
      exact ⟨l0, l2, ln⟩
  -- The rounds run, their grinds passing.
  have hgrσ : ∀ q ≤ n, GrindsOk grindBits2 (grinds2 ((List.range' 0 q).map (plMsg σ k0)))
      (plSt σ k0 w 0) := fun q hq ↦ by
    rw [hst0]
    refine grindsOk_prefix _ (grinds2 ((List.range' q (n - q)).map (plMsg σ k0))) _ ?_
    have hr : List.range' 0 q ++ List.range' q (n - q) = List.range n := by
      rw [List.range_eq_range']
      simpa [Nat.add_sub_cancel' hq] using List.range'_append (s := 0) (m := q) (n := n - q) (step := 1)
    have e : grinds2 ((List.range' 0 q).map (plMsg σ k0)) ++
        grinds2 ((List.range' q (n - q)).map (plMsg σ k0)) = grinds2 rounds := by
      rw [← hmsσ, ← hr]
      simp only [grinds2, List.map_append]
    rw [e]
    exact hgr
  have hch := plain_chainC Hr hp h16 n 0 (by omega) (hgrσ n le_rfl)
  have hrun := hch.1
  rw [Nat.zero_add, hst0, show plainVIn 0 = .n 8 from rfl, hσ8, ← List.range_eq_range', hmsσ] at hrun
  -- Each grind's word is the oracle's.
  have hgw : ∀ q < n, plGw rounds value (plainStart k0 f w) q = σ (.n (plainO q + 1)) := fun q hq ↦ by
    have hrq := (plain_chainC Hr hp h16 q 0 (by omega) (hgrσ q hq.le)).1
    rw [Nat.zero_add, hst0, show plainVIn 0 = .n 8 from rfl, hσ8, ← List.range_eq_range'] at hrq
    have e2 : rounds.take q = (List.range q).map (plMsg σ k0) := by
      rw [← hmsσ, take_map_range _ hq.le]
    have e3 : rounds.getD q default = plMsg σ k0 q := by
      rw [← hmsσ, List.getD_eq_getElem _ _ (by simpa using hq)]
      simp
    rw [plGw, e2, hrq, e3, (hch.2 q (by omega) (by omega)).1]
    rfl
  -- The grinds hold.
  have hgc : ∀ q < n, ∀ a, Stmt.atom a ∈ plGc q → a.Holds rd σ ∧ a.Exact rd σ ∧
      (∀ d p off, a = .load d p off → ∃ e < 2 ^ 11, σ p = tabs * gen ^ e) := by
    intro q hq
    have hgs : ∀ s ∈ gcInlineT 1 (plainO q + 13) (.n (plainO q + 1)) (.n 10),
        GoodS rd S (plW rounds value (plainStart k0 f w)) σ s := fun s hs ↦ by
      obtain ⟨a, rfl⟩ := gcInlineT_atoms' (by omega) _ _ _ s hs
      exact hG a (hbody ▸ mem_plainBody_gc hq hs)
    have hSg : ∀ a ∈ S, loadInto (plainO q + 13) (plainO q + 13 + (gcLen 1 - 2)) a = false := by
      intro a ha
      rw [hSr] at ha
      obtain ⟨q', -, rfl⟩ := List.mem_map.mp ha
      simp only [plStore, loadInto, decide_eq_false_iff_not, show gcLen 1 = 66 by decide]
      show ¬ (plainO q + 13 ≤ plainO q' ∧ plainO q' < plainO q + 13 + (66 - 2))
      unfold plainO
      omega
    have ht : WinTabs rd (σ (.n 10)) := by rw [hσ10]; exact htab
    have hwin : ∀ j ≤ gcW 1, plW rounds value (plainStart k0 f w) (plainO q + 13 + j) =
        gcWin 1 (σ (.n (plainO q + 1))) j := by
      intro j hj
      have hj5 : j ≤ 5 := lt_of_le_of_lt hj (by decide) |> Nat.le_of_lt_succ
      rw [plW, show (plainO q + 13 + j - 40) / 93 = q by unfold plainO; omega,
        show (plainO q + 13 + j - 40) % 93 = j by unfold plainO; omega, hgw q hq]
    have hlow' : ((σ (.n (plainO q + 1))).limb 0).lane.toNat % 2 ^ 1 = 0 := by
      obtain ⟨h1, hok⟩ := hch.2 q (by omega) (by omega)
      rw [h1]
      have := grind_low (by rw [grindBits2_eq]; decide) hok
      rwa [grindBits2_eq] at this
    have hH := gcAtoms_holds (by decide) (by omega) (by simp) (by simp) hgs hSg hrc ht hwin hlow'
    have hV := gcInline_vals_of_good (by decide) (by simp) (by simp) hgs hSg hrc ht hwin
    have hP := gcPtrs_of_good (by decide) (by simp) (by simp) hgs hSg hrc ht hwin
    intro a ha
    refine ⟨hH a ha, ?_, fun d p off he ↦ ?_⟩
    · obtain ⟨a', e', hx⟩ := gcInline_exact_of_vals (rd0 := rd) (by decide) hV _ ha
      cases e'
      exact hx rd
    · subst he
      rw [← hσ10]
      exact hP p (gc_load_ptr gcLoadsB_1 ha).1
  -- The stores.
  have hstore : ∀ q < n, (plStore q).Holds rd σ := fun q hq ↦ by
    have := hpt q (by rw [hchl]; exact hq)
    show LoadHolds rd (σ (.n 9)) q (σ (.n (plainO q)))
    rw [hσ9]
    simp only [hrun, List.getElem_map, List.getElem_range] at this
    exact this
  have hall : ∀ a, Stmt.atom a ∈ fn.body → a.Holds rd σ := fun a ha => by
    rcases mem_plainBody (hbody ▸ ha) with h | ⟨q, hq, h⟩
    · by_cases haS : a ∈ S
      · rw [hSr] at haS
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp haS
        exact hstore q (List.mem_range.mp hq)
      · exact hNG a h haS
    · exact (hgc q hq a h).1
  refine ⟨hall, fun a ha => ?_, fun vs hvs => ?_, ?_, ?_, fun A hA => ?_⟩
  · rcases mem_plainBody (hbody ▸ ha) with h | ⟨q, hq, h⟩
    · have := List.all_eq_true.mp hng a (mem_atomsOf' h)
      cases a with
      | hint hh => simp [loadOkB] at this
      | _ => trivial
    · exact (hgc q hq a h).2.1
  · -- the returns
    rw [hbody, hret, Option.some.injEq] at hvs
    subst hvs
    have Htail : ∀ a, Stmt.atom a ∈ plainTail n → a.Holds rd σ := fun a ha ↦
      hall a (hbody ▸ mem_plainBody_ng (mem_plNG_tail ha))
    simp only [plainRetsW, hrun]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [plainTail, Nat.add_sub_cancel, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at Htail
    have t : ∀ j < 5, σ (.n (plainTl (n' + 1) + j)) = σ (.n (plainO n' + 8 + j)) := fun j hj ↦
      Htail (.copy (.n (plainTl (n' + 1) + j)) (.n (plainO n' + 8 + j))) (Or.inl ⟨j, hj, rfl⟩)
    have c5 : σ (.n (plainTl (n' + 1) + 5)) = word (2 ^ (3 * (n' + 1))) 0 :=
      Htail (.const (.n (plainTl (n' + 1) + 5)) (word (2 ^ (3 * (n' + 1))) 0))
        (Or.inr (Or.inl rfl))
    have m6 : σ (.n (plainTl (n' + 1) + 6)) = σ (.n 7) * σ (.n (plainTl (n' + 1) + 5)) :=
      Htail (.mul (.n (plainTl (n' + 1) + 6)) (.n 7) (.n (plainTl (n' + 1) + 5)))
        (Or.inr (Or.inr (Or.inl rfl)))
    have c7 : σ (.n (plainTl (n' + 1) + 7)) = σ (.n (plainTl (n' + 1) + 6)) :=
      Htail (.copy (.n (plainTl (n' + 1) + 7)) (.n (plainTl (n' + 1) + 6)))
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have c8 : σ (.n (plainTl (n' + 1) + 8)) = σ (.n (plainO n' + 81)) :=
      Htail (.copy (.n (plainTl (n' + 1) + 8)) (.n (plainO n' + 81)))
        (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    simp only [plSt_succ, plainRets, plainCap_succ, plainVIn_succ, capV, List.map_cons, List.map_nil,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append]
    rw [c8, c7, m6, c5, word_two_pow (by omega), t 0 (by omega), t 1 (by omega), t 2 (by omega),
      t 3 (by omega), t 4 (by omega), hσ7]
  · rw [hbody]; exact allocs_atoms _ hna
  · rw [hbody, allocDsts_atoms hna]; rfl
  · obtain ⟨d, q, off, hm, rfl⟩ := mem_loadAddrs hA
    have hm' : Stmt.atom (.load d q off) ∈ fn.body := mem_of_mem_atomsOf hm
    rcases mem_plainBody (hbody ▸ hm') with hng' | ⟨q'', hq'', hgc'⟩
    · rcases loadOkB2 (List.all_eq_true.mp hng _ (mem_atomsOf' hng')) with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
      · obtain ⟨m, he, hRm⟩ := hR.1 off ho; exact ⟨m, by rw [hσ7, he], Or.inr hRm⟩
      · obtain ⟨m, he, hRm⟩ := hR.2.1 off ho; exact ⟨m, by rw [hσ9, he], Or.inr hRm⟩
    · obtain ⟨e, he, hpe⟩ := (hgc q'' hq'' _ hgc').2.2 d q off rfl
      have hoff := (gc_load_ptr gcLoadsB_1 hgc').2
      subst hoff
      obtain ⟨m, hm2, hRm⟩ := hR.2.2 (e + 0)
        (show e + 0 < 2 ^ winTabBits by norm_num [winTabBits]; omega)
      exact ⟨m, by rw [hpe, addr_genK, hm2], Or.inr hRm⟩

/-! ## The two specializations -/

set_option maxRecDepth 100000 in
theorem p60_ok : plOkA 0 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem p41_ok : plOkA 1 4 = true := by decide +kernel

/-- **`keccak_plain_rounds__L6_L0` completes placed**: on the six rounds' words at the cursor (their
grinds passing), the window table and the honest challenges at `point`, it returns `plainRun`'s
capacity, the cursor past the `18` words and the claim, with no words of its own. -/
theorem plain60_placed {k : ℕ} (hk : 11 ≤ k) {f0 f1 f2 f3 f4 p0 p1 cur value pt tabs w : E}
    {rounds : List (E × E × E)} (hrl : rounds.length = 6)
    (hgr : GrindsOk grindBits2 (grinds2 rounds) (plainStart 0 [f0, f1, f2, f3, f4] w))
    {R : ℕ → Prop} (hR : PlainRegion cur pt tabs 6 R) (fp c0 : ℕ) :
    CallAtA fs al cert k "keccak_plain_rounds__L6_L0" [f0, f1, f2, f3, f4, p0, p1, cur, value, pt, tabs]
      (plainRetsW 0 6 rounds value cur w [f0, f1, f2, f3, f4]) R (fun _ => False) (fun _ => True)
      (PlainPre 0 cur pt tabs value w [f0, f1, f2, f3, f4] rounds) PostQuiet
      (fs "keccak_plain_rounds__L6_L0") fp c0 c0 :=
  plain_placedG hk (by decide) (by decide) find_plain60 rfl body60 p60_ok
    (fun h ↦ absurd h (by decide)) hrl hgr hR fp c0

/-- **`keccak_plain_rounds__L4_L1` completes placed**, its cells `p0`, `p1` the waiting scalar `w`'s. -/
theorem plain41_placed {k : ℕ} (hk : 11 ≤ k) {f0 f1 f2 f3 f4 p0 p1 cur value pt tabs w : E}
    {rounds : List (E × E × E)} (hw : (p0, p1) = Keccak.scalarCells w dsObserve)
    (hrl : rounds.length = 4)
    (hgr : GrindsOk grindBits2 (grinds2 rounds) (plainStart 1 [f0, f1, f2, f3, f4] w))
    {R : ℕ → Prop} (hR : PlainRegion cur pt tabs 4 R) (fp c0 : ℕ) :
    CallAtA fs al cert k "keccak_plain_rounds__L4_L1" [f0, f1, f2, f3, f4, p0, p1, cur, value, pt, tabs]
      (plainRetsW 1 4 rounds value cur w [f0, f1, f2, f3, f4]) R (fun _ => False) (fun _ => True)
      (PlainPre 1 cur pt tabs value w [f0, f1, f2, f3, f4] rounds) PostQuiet
      (fs "keccak_plain_rounds__L4_L1") fp c0 c0 :=
  plain_placedG hk (by decide) (by decide) find_plain41 rfl body41 p41_ok (fun _ ↦ hw) hrl hgr hR
    fp c0

end
end LeanVM.Guest.B1.VsC
