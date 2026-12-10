/-
  LeanVM.Guest.B1.KeccakGkr.PackFree

  The pack rounds' loops, completely, on a free reader: an iteration whose record, coordinates,
  stream words and challenges are in memory, its next record written, holds.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.PackLoop
public import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
import LeanVM.Guest.B1.KeccakGkr.PlainComplete
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# The pack rounds' loops on a free reader

On a free reader each permutation holds whatever words it writes, so an iteration holds for any
challenges, which the guest stores at the point, and any token, which it stores in the next
record. `Pack8Free`: an iteration of the eight-round loop as memory holds it, the next claim
`packCl` of the coordinates, the stream words and the challenges; `pack8_free` gives the loop's
relation from it and the next iteration's. `PackRemFree`, `packRem_free`: the remainder loop.
The valuation is the body evaluated (`Fwd.ev`) with the challenges and the next token as the
oracle's words at the permutations' outputs (`pack8W`, `packRemW`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-! ## A round -/

/-- **A round on a free reader**: on a valuation satisfying its equations, its coordinate and
words in memory and its challenge's slot holding the permutation's output `c`, every atom holds. -/
theorem packRound_free (hf : rd.free = true) {pp cu pt : V} {q b c z : ℕ} {pre : List Stmt}
    {tok cl : V} (hbc : b + 7 ≤ c)
    (hg : ∀ s ∈ packRoundT pp cu pt q b c pre z tok cl, GoodS rd S w σ s)
    (hpre : ∀ a, Stmt.atom a ∈ pre → a.Holds rd σ)
    (s1 : Atom.load (.n b) pp q ∉ S) (s2 : Atom.load (.n (b + 1)) cu (2 * q) ∉ S)
    (s3 : Atom.load (.n (b + 4)) cu (2 * q + 1) ∉ S) (s4 : Atom.load (.n c) pt q ∈ S)
    {r g1 g2 : E} (lr : LoadHolds rd (σ pp) q r) (lg1 : LoadHolds rd (σ cu) (2 * q) g1)
    (lg2 : LoadHolds rd (σ cu) (2 * q + 1) g2) (lch : LoadHolds rd (σ pt) q (σ (.n c))) :
    ∀ a, Stmt.atom a ∈ packRoundT pp cu pt q b c pre z tok cl → a.Holds rd σ := by
  have g0 : Good rd S w σ (.load (.n b) pp q) := hg (.atom (.load (.n b) pp q)) (by simp [packRoundT])
  have m1 : ∀ s ∈ fsNextT cu (2 * q) (b + 1), s ∈ packRoundT pp cu pt q b c pre z tok cl :=
    fun s hs ↦ by simp only [packRoundT, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr hs))))
  have m2 : ∀ s ∈ fsNextT cu (2 * q + 1) (b + 4), s ∈ packRoundT pp cu pt q b c pre z tok cl :=
    fun s hs ↦ by simp only [packRoundT, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hs)))
  obtain ⟨-, -, H1⟩ := fsNext_complete (C := fun _ _ _ ↦ True) (fun s hs ↦ hg s (m1 s hs)) s2 lg1
  obtain ⟨-, -, H2⟩ := fsNext_complete (C := fun _ _ _ ↦ True) (fun s hs ↦ hg s (m2 s hs)) s3 lg2
  have H1' := ((holdsList_atoms (fsNextT_atoms cu (2 * q) (b + 1)) True (fun _ ↦ False)).1
    (H1 trivial)).1
  have H2' := ((holdsList_atoms (fsNextT_atoms cu (2 * q + 1) (b + 4)) True (fun _ ↦ False)).1
    (H2 trivial)).1
  have gk : Good rd S w σ (.keccak (permIns 2 [.n (b + 2), .n (b + 3), .n (b + 5), .n (b + 6)] z)
      tok [.n c, .n (c + 1), .n (c + 2)] 0 fsFlags) :=
    hg (.atom (.keccak (permIns 2 [.n (b + 2), .n (b + 3), .n (b + 5), .n (b + 6)] z) tok
      [.n c, .n (c + 1), .n (c + 2)] 0 fsFlags)) (by simp [packRoundT, permA])
  have gt : ∀ x, Stmt.atom x ∈ [Stmt.atom (.load (.n c) pt q),
      .atom (.add (.n (c + 3)) (.n b) (.n c)),
      .atom (.mul (.n (c + 4)) (.n (c + 3)) (.n (b + 1))),
      .atom (.add (.n (c + 5)) cl (.n (c + 4))),
      .atom (.mul (.n (c + 6)) (.n c) (.n c)),
      .atom (.add (.n (c + 7)) (.n b) (.n (c + 6))),
      .atom (.mul (.n (c + 8)) (.n (c + 7)) (.n (b + 4))),
      .atom (.add (.n (c + 9)) (.n (c + 5)) (.n (c + 8)))] → Good rd S w σ x :=
    fun x hx ↦ hg (.atom x) (by simp only [packRoundT, List.mem_append]; exact Or.inr hx)
  intro a ha
  simp only [packRoundT, List.mem_append] at ha
  rcases ha with (((((ha | ha) | ha) | ha) | ha) | ha)
  · simp only [List.mem_singleton, Stmt.atom.injEq] at ha
    subst ha
    exact holds_read s1 g0 lr
  · exact H1' a ha
  · exact H2' a ha
  · exact hpre a ha
  · simp only [permA, List.mem_singleton, Stmt.atom.injEq] at ha
    subst ha
    exact keccakA_complete hf gk
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact holds_store s4 (gt _ (by simp)) lch
    · exact holds_of_pure rfl (gt _ (by simp))
    · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gt _ (by simp))
    · exact holds_of_pure rfl (gt _ (by simp))
    · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gt _ (by simp))
    · exact holds_of_pure rfl (gt _ (by simp))
    · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gt _ (by simp))
    · exact holds_of_pure rfl (gt _ (by simp))

/-! ## The eight-round loop -/

/-- The normalized claim after `k` rounds on the coordinates `rs`, the messages `ms` and the
challenges `chs`: `cl + (r + c)·g₁ + (r + c²)·g₂` a round. -/
def packCl (rs : List E) (ms : List (E × E)) (chs : List E) (cl : E) : ℕ → E
  | 0 => cl
  | k + 1 => packCl rs ms chs cl k + (rs.getD k 0 + chs.getD k 0) * (ms.getD k (0, 0)).1 +
      (rs.getD k 0 + chs.getD k 0 * chs.getD k 0) * (ms.getD k (0, 0)).2

/-- **An iteration of the eight-round loop at `x`, as memory holds it**: the record `rounds·x`,
eight coordinates at `prev_point·x⁸`, sixteen stream words at the record's cursor, any eight
challenges at `point·x⁸`, and the next record with any token, the cursor `16` words on and the
claim `packCl`. -/
def Pack8Free (rd : Reader) (rec pp pt x : E) : Prop :=
  ∃ (t cur claim t' : E) (rs : List E) (ms : List (E × E)) (chs : List E),
    RoundRec rd (rec * x) 0 t cur claim ∧ rs.length = 8 ∧ ms.length = 8 ∧ chs.length = 8 ∧
      ReadsAt rd (pp * x ^ 8) rs ∧ ReadsAt rd cur (ms.flatMap fun m ↦ [m.1, m.2]) ∧
      ReadsAt rd (pt * x ^ 8) chs ∧ RoundRec rd (rec * x) 1 t' (cur * gen ^ 16) (packCl rs ms chs claim 8)

/-- The oracle of the eight-round block: round `q`'s challenge at its output `pkC q`, the next
token at `149`. -/
def pack8W (chs : List E) (t' : E) (i : ℕ) : E :=
  if i = 149 then t' else if 28 ≤ i ∧ (i - 28) % 17 = 0 then chs.getD ((i - 28) / 17) 0 else 0

/-- The eight-round block's stores: the challenges, the next record. -/
def pack8S : List Atom :=
  (List.range 8).map (fun q ↦ Atom.load (.n (pkC q)) (.n 14) q) ++
    [.load (.n 149) (.n 6) 1, .load (.n 158) (.n 6) 12, .load (.n 156) (.n 6) 23]

theorem pack8_chk : Fwd.chk 6 pack8Pre = some 164 := by decide +kernel

theorem pack8_stores : storesOf 6 pack8Pre = pack8S := by decide +kernel

theorem pack8S_round : ∀ q < 8, Atom.load (.n (pkB q)) (.n 10) q ∉ pack8S ∧
    Atom.load (.n (pkB q + 1)) (.n 16) (2 * q) ∉ pack8S ∧
    Atom.load (.n (pkB q + 4)) (.n 16) (2 * q + 1) ∉ pack8S ∧
    Atom.load (.n (pkC q)) (.n 14) q ∈ pack8S := by decide +kernel

theorem pk8_mem_roundS {q : ℕ} (hq : q < 8) : ∀ s ∈ pkRound q, s ∈ pack8Pre := fun _ ha ↦
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatten.2 ⟨pkRound q, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩, ha⟩))

theorem pack8W_c {chs : List E} {t' : E} {q : ℕ} (hq : q < 8) :
    pack8W chs t' (pkC q) = chs.getD q 0 := by
  unfold pack8W pkC
  split_ifs with h1 h2
  · omega
  · congr 1
    omega
  · omega

/-- **The eight-round loop's block on a free reader**: from an iteration as memory holds it, the
honest valuation makes every atom of the block hold; its guard and next counter. -/
theorem pack8Block_free (hf : rd.free = true) {x N rec pp pt tb : E}
    (hs : Pack8Free rd rec pp pt x) :
    ∃ σ : Val, [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] =
        [x, N, rec, pp, pt, tb] ∧
      (∀ a, Stmt.atom a ∈ pack8Pre → a.Holds rd σ) ∧ σ (.n 161) = x * gen + N ∧
      σ (.n 163) = x * gen := by
  obtain ⟨t, cur, claim, t', rs, ms, chs, ⟨l0, lcur, lclm⟩, hrl, hml, hcl, hrs, hms, hchs,
    ⟨lt', lcur', lclm'⟩⟩ := hs
  set l : List E := [x, N, rec, pp, pt, tb] with hl
  have g := (ev_spec rd (pack8W chs t') pack8Pre l pack8_chk).2.2
  have pq : ∀ i (hi : i < 6), Val.ofArgs (ev rd (pack8W chs t') l pack8Pre) (.n i) = l.getD i 0 :=
    fun i hi ↦ ev_params rd (pack8W chs t') (l := l) pack8_chk (by simpa [hl] using hi)
  rw [show l.length = 6 from rfl, pack8_stores] at g
  generalize Val.ofArgs (ev rd (pack8W chs t') l pack8Pre) = σ at g pq
  have p0 : σ (.n 0) = x := pq 0 (by omega)
  have p1 : σ (.n 1) = N := pq 1 (by omega)
  have p2 : σ (.n 2) = rec := pq 2 (by omega)
  have p3 : σ (.n 3) = pp := pq 3 (by omega)
  have p4 : σ (.n 4) = pt := pq 4 (by omega)
  have p5 : σ (.n 5) = tb := pq 5 (by omega)
  have gH : ∀ a, Stmt.atom a ∈ pk8Head → Good rd pack8S (pack8W chs t') σ a := fun a ha ↦
    g _ (List.mem_append_left _ (List.mem_append_left _ ha))
  have gT : ∀ a, Stmt.atom a ∈ pk8Tail → Good rd pack8S (pack8W chs t') σ a := fun a ha ↦
    g _ (List.mem_append_right _ ha)
  -- the head
  have e6 : σ (.n 6) = σ (.n 2) * σ (.n 0) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e7 : σ (.n 7) = σ (.n 0) * σ (.n 0) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e8 : σ (.n 8) = σ (.n 7) * σ (.n 7) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e9 : σ (.n 9) = σ (.n 8) * σ (.n 8) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e10 : σ (.n 10) = σ (.n 3) * σ (.n 9) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e11 : σ (.n 11) = σ (.n 0) * σ (.n 0) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e12 : σ (.n 12) = σ (.n 11) * σ (.n 11) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e13 : σ (.n 13) = σ (.n 12) * σ (.n 12) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e14 : σ (.n 14) = σ (.n 4) * σ (.n 13) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have v6 : σ (.n 6) = rec * x := by rw [e6, p2, p0]
  have v10 : σ (.n 10) = pp * x ^ 8 := by rw [e10, p3, gen_pow_eight_of _ _ _ _ e7 e8 e9, p0]
  have v14 : σ (.n 14) = pt * x ^ 8 := by rw [e14, p4, gen_pow_eight_of _ _ _ _ e11 e12 e13, p0]
  have v16 : σ (.n 16) = cur :=
    load_val (gH (.load (.n 16) (.n 6) 11) (by simp [pk8Head])) (by decide) (by rw [v6]; exact lcur)
  have v17 : σ (.n 17) = claim :=
    load_val (gH (.load (.n 17) (.n 6) 22) (by simp [pk8Head])) (by decide) (by rw [v6]; exact lclm)
  -- the rounds
  have hpre : ∀ k < 8, ∀ a, Stmt.atom a ∈ pkPre k → a.Holds rd σ := by
    intro k hk a ha
    have hp : pureB a = true := by
      unfold pkPre at ha
      split at ha
      · simp only [padRunT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
        rcases ha with rfl | rfl | rfl <;> rfl
      · simp at ha
    exact holds_of_pure hp (show Good rd pack8S (pack8W chs t') σ a from
      g (.atom a) (pk8_mem_roundS hk _ (by
        simp only [pkRound, packRoundT, List.mem_append]
        exact Or.inl (Or.inl (Or.inr ha)))))
  have z : ∀ v ∈ [26, 27], σ (.n v) = 0 := by
    intro v hv
    have := g (.atom (.const (.n v) (word 0 0))) (pk8_mem_roundS (q := 0) (by omega) _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp [pkRound, packRoundT, pkPre, padRunT]))
    simpa [GoodS, Good, word_zero] using this
  have key : ∀ k ≤ 8, σ (.n (pkCl k)) = packCl rs ms chs claim k ∧
      ∀ q < k, ∀ a, Stmt.atom a ∈ pkRound q → a.Holds rd σ := by
    intro k hk
    induction k with
    | zero => exact ⟨v17, fun q hq ↦ absurd hq (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨el, hr⟩ := ih (by omega)
      have hk8 : k < 8 := by omega
      obtain ⟨n1, n2, n3, n4⟩ := pack8S_round k hk8
      obtain ⟨lg1, lg2⟩ := pairs_of_readsAt (p := cur) ms 0 (by simpa using hms) k (by omega)
      simp only [Nat.zero_add] at lg1 lg2
      have lr : LoadHolds rd (σ (.n 10)) k (rs.getD k 0) := by
        rw [v10, List.getD_eq_getElem _ _ (by omega)]; exact hrs k (by omega)
      have gk : Good rd pack8S (pack8W chs t') σ (.keccak (permIns 2 [.n (pkB k + 2),
          .n (pkB k + 3), .n (pkB k + 5), .n (pkB k + 6)] 26) (.n (pkTok k))
          [.n (pkC k), .n (pkC k + 1), .n (pkC k + 2)] 0 fsFlags) :=
        g (.atom (.keccak (permIns 2 [.n (pkB k + 2), .n (pkB k + 3), .n (pkB k + 5),
          .n (pkB k + 6)] 26) (.n (pkTok k)) [.n (pkC k), .n (pkC k + 1), .n (pkC k + 2)] 0
          fsFlags)) (pk8_mem_roundS hk8 _ (by simp [pkRound, packRoundT, permA]))
      have ec : σ (.n (pkC k)) = chs.getD k 0 := by
        rw [gk.2.2 _ (by simp), V.n, pack8W_c hk8]
      have lch : LoadHolds rd (σ (.n 14)) k (σ (.n (pkC k))) := by
        rw [v14, ec, List.getD_eq_getElem _ _ (by omega)]; exact hchs k (by omega)
      have Hk := packRound_free hf (pp := .n 10) (cu := .n 16) (pt := .n 14) (q := k) (b := pkB k)
        (c := pkC k) (pre := pkPre k) (z := 26) (tok := .n (pkTok k)) (cl := .n (pkCl k))
        (by unfold pkB pkC; split <;> omega) (fun s hs ↦ g s (pk8_mem_roundS hk8 s hs))
        (hpre k hk8) n1 n2 n3 n4 lr (by rw [v16]; exact lg1) (by rw [v16]; exact lg2) lch
      have F := packRound_facts Hk (z 26 (by simp)) (z 27 (by simp))
      refine ⟨?_, fun q hq a ha ↦ ?_⟩
      · rw [show pkCl (k + 1) = pkC k + 9 by simp [pkCl], F.2.2.2.2.2, el,
          loadHolds_unique F.1 lr, loadHolds_unique F.2.1 (by rw [v16]; exact lg1),
          loadHolds_unique F.2.2.1 (by rw [v16]; exact lg2), ec]
        rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
        · exact hr q hq a ha
        · exact Hk a ha
  obtain ⟨kl, kr⟩ := key 8 le_rfl
  -- the tail
  have e157 : σ (.n 157) = word 65536 0 := gT (.const (.n 157) (word 65536 0)) (by simp [pk8Tail])
  have e158 : σ (.n 158) = σ (.n 16) * σ (.n 157) := good_mul (by decide) (gT _ (by simp [pk8Tail]))
  have v158 : σ (.n 158) = cur * gen ^ 16 := by
    rw [e158, e157, v16, show (65536 : ℕ) = 2 ^ 16 from rfl, word_two_pow (by decide)]
  have e149 : σ (.n 149) = t' := by
    have gk : Good rd pack8S (pack8W chs t') σ (.keccak (permIns 2 [.n (pkB 7 + 2),
        .n (pkB 7 + 3), .n (pkB 7 + 5), .n (pkB 7 + 6)] 26) (.n (pkTok 7))
        [.n (pkC 7), .n (pkC 7 + 1), .n (pkC 7 + 2)] 0 fsFlags) :=
      g (.atom (.keccak (permIns 2 [.n (pkB 7 + 2), .n (pkB 7 + 3), .n (pkB 7 + 5),
        .n (pkB 7 + 6)] 26) (.n (pkTok 7)) [.n (pkC 7), .n (pkC 7 + 1), .n (pkC 7 + 2)] 0
        fsFlags)) (pk8_mem_roundS (q := 7) (by omega) _ (by simp [pkRound, packRoundT, permA]))
    rw [gk.2.2 (.n 149) (by simp [pkC])]
    rfl
  have e159 : σ (.n 159) = word 2 0 := gT (.const (.n 159) (word 2 0)) (by simp [pk8Tail])
  have e160 : σ (.n 160) = σ (.n 0) * σ (.n 159) := good_mul (by decide) (gT _ (by simp [pk8Tail]))
  have e161 : σ (.n 161) = σ (.n 160) + σ (.n 1) :=
    gT (.add (.n 161) (.n 160) (.n 1)) (by simp [pk8Tail])
  have e162 : σ (.n 162) = word 2 0 := gT (.const (.n 162) (word 2 0)) (by simp [pk8Tail])
  have e163 : σ (.n 163) = σ (.n 0) * σ (.n 162) := good_mul (by decide) (gT _ (by simp [pk8Tail]))
  refine ⟨σ, by rw [p0, p1, p2, p3, p4, p5], ?_, by rw [e161, e160, e159, p0, p1, word_gen],
    by rw [e163, e162, p0, word_gen]⟩
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · rcases List.mem_append.1 ha with ha | ha
    · have hm := ha
      simp only [pk8Head, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      any_goals exact holds_mul (by decide) (gH _ hm)
      · exact holds_read (by decide) (gH _ hm) (by rw [v6]; exact l0)
      · exact holds_read (by decide) (gH _ hm) (by rw [v6]; exact lcur)
      · exact holds_read (by decide) (gH _ hm) (by rw [v6]; exact lclm)
    · obtain ⟨_, hm, ha⟩ := List.mem_flatten.1 ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      exact kr q (List.mem_range.1 hq) a ha
  · have hm := ha
    simp only [pk8Tail, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact holds_store (by decide) (gT _ hm) (by rw [v6, e149]; exact lt')
    · exact e157
    · exact holds_mul (by decide) (gT _ hm)
    · exact holds_store (by decide) (gT _ hm) (by rw [v6, v158]; exact lcur')
    · exact holds_store (by decide) (gT _ hm) (by rw [v6, show (156 : ℕ) = pkCl 8 from rfl, kl]; exact lclm')
    · exact e159
    · exact holds_mul (by decide) (gT _ hm)
    · exact e161
    · exact e162
    · exact holds_mul (by decide) (gT _ hm)

/-- **The eight-round loop on a free reader**: an iteration as memory holds it, and the next
iteration's relation when the guard is not zero, give the loop's relation at `x`. -/
theorem pack8_free (hf : rd.free = true) {name : FnId} {fn : Fn}
    (hfind : coreProgram.find? name = some fn) (hb : fn.body = pack8T name)
    (hp : fn.params = loopParams) {d : ℕ} {x N rec pp pt tb : E} (hs : Pack8Free rd rec pp pt x)
    (hK : IsInK (x * gen + N))
    (hnext : x * gen + N ≠ 0 → coreProgram.relN rd d name [x * gen, N, rec, pp, pt, tb] []) :
    coreProgram.relN rd (d + 1) name [x, N, rec, pp, pt, tb] [] := by
  obtain ⟨σ, hpar, H, e161, e163⟩ := pack8Block_free (N := N) (tb := tb) hf hs
  refine ⟨fn, hfind, σ, ?_, ?_⟩
  · rw [hp]; exact hpar
  · rw [hb, pack8T, holdsList_append]
    refine (holdsList_atoms (allAtoms_of_all pack8Pre_atoms) _ _).2 ⟨H, ?_⟩
    simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
    have hpar' := hpar
    simp only [List.cons.injEq, and_true] at hpar'
    obtain ⟨-, r1, r2, r3, r4, r5⟩ := hpar'
    refine ⟨by rw [e161]; exact hK, fun hne ↦ ?_, trivial⟩
    rw [e163, r1, r2, r3, r4, r5]
    exact hnext (by rw [← e161]; exact hne)


/-! ## The remainder loop -/

/-- **An iteration of the remainder loop at `x`, as memory holds it**: the record `rounds·x`, the
coordinate at `prev_point·x`, two stream words at the record's cursor, any challenge at
`point·x`, and the next record with any token, the cursor `2` words on and the claim after the
round. -/
def PackRemFree (rd : Reader) (rec pp pt x : E) : Prop :=
  ∃ (t cur claim r g1 g2 ch t' : E),
    RoundRec rd (rec * x) 0 t cur claim ∧ LoadHolds rd (pp * x) 0 r ∧ ReadsAt rd cur [g1, g2] ∧
      LoadHolds rd (pt * x) 0 ch ∧
      RoundRec rd (rec * x) 1 t' (cur * gen ^ 2) (claim + (r + ch) * g1 + (r + ch * ch) * g2)

/-- The oracle of the remainder block: the challenge at `20`, the next token at `22`. -/
def packRemW (ch t' : E) (i : ℕ) : E := if i = 20 then ch else if i = 22 then t' else 0

/-- The remainder block's stores: the challenge, the next record. -/
def packRemS : List Atom :=
  [.load (.n 20) (.n 23) 0, .load (.n 22) (.n 6) 1, .load (.n 26) (.n 6) 12,
    .load (.n 33) (.n 6) 23]

theorem packRem_chk : Fwd.chk 6 packRemPre = some 39 := by decide +kernel

theorem packRem_stores : storesOf 6 packRemPre = packRemS := by decide +kernel

/-- **The remainder loop's block on a free reader**: from an iteration as memory holds it, the
honest valuation makes every atom of the block hold; its guard and next counter. -/
theorem packRemBlock_free (hf : rd.free = true) {x N rec pp tb pt : E}
    (hs : PackRemFree rd rec pp pt x) :
    ∃ σ : Val, [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] =
        [x, N, rec, pp, tb, pt] ∧
      (∀ a, Stmt.atom a ∈ packRemPre → a.Holds rd σ) ∧ σ (.n 36) = x * gen + N ∧
      σ (.n 38) = x * gen := by
  obtain ⟨t, cur, claim, r, g1, g2, ch, t', ⟨l0, lcur, lclm⟩, lr, hg12, lch,
    ⟨lt', lcur', lclm'⟩⟩ := hs
  set l : List E := [x, N, rec, pp, tb, pt] with hl
  have g := (ev_spec rd (packRemW ch t') packRemPre l packRem_chk).2.2
  have pq : ∀ i (hi : i < 6), Val.ofArgs (ev rd (packRemW ch t') l packRemPre) (.n i) =
      l.getD i 0 :=
    fun i hi ↦ ev_params rd (packRemW ch t') (l := l) packRem_chk (by simpa [hl] using hi)
  rw [show l.length = 6 from rfl, packRem_stores] at g
  generalize Val.ofArgs (ev rd (packRemW ch t') l packRemPre) = σ at g pq
  have p0 : σ (.n 0) = x := pq 0 (by omega)
  have p1 : σ (.n 1) = N := pq 1 (by omega)
  have p2 : σ (.n 2) = rec := pq 2 (by omega)
  have p3 : σ (.n 3) = pp := pq 3 (by omega)
  have p4 : σ (.n 4) = tb := pq 4 (by omega)
  have p5 : σ (.n 5) = pt := pq 5 (by omega)
  have G : ∀ a, Stmt.atom a ∈ packRemPre → Good rd packRemS (packRemW ch t') σ a :=
    fun a ha ↦ g (.atom a) ha
  have g1L : LoadHolds rd cur 0 g1 := hg12 0 (by simp)
  have g2L : LoadHolds rd cur 1 g2 := hg12 1 (by simp)
  have e6 : σ (.n 6) = σ (.n 2) * σ (.n 0) := good_mul (by decide) (G _ (by simp [packRemPre]))
  have e7 : σ (.n 7) = σ (.n 3) * σ (.n 0) := good_mul (by decide) (G _ (by simp [packRemPre]))
  have v6 : σ (.n 6) = rec * x := by rw [e6, p2, p0]
  have v7 : σ (.n 7) = pp * x := by rw [e7, p3, p0]
  have v8 : σ (.n 8) = r :=
    load_val (G (.load (.n 8) (.n 7) 0) (by simp [packRemPre])) (by decide) (by rw [v7]; exact lr)
  have v10 : σ (.n 10) = cur :=
    load_val (G (.load (.n 10) (.n 6) 11) (by simp [packRemPre])) (by decide) (by rw [v6]; exact lcur)
  have v11 : σ (.n 11) = g1 :=
    load_val (G (.load (.n 11) (.n 10) 0) (by simp [packRemPre, fsNextT])) (by decide)
      (by rw [v10]; exact g1L)
  have v14 : σ (.n 14) = g2 :=
    load_val (G (.load (.n 14) (.n 10) 1) (by simp [packRemPre, fsNextT])) (by decide)
      (by rw [v10]; exact g2L)
  have v27 : σ (.n 27) = claim :=
    load_val (G (.load (.n 27) (.n 6) 22) (by simp [packRemPre])) (by decide) (by rw [v6]; exact lclm)
  have gk := G (.keccak (permIns 2 [.n 12, .n 13, .n 15, .n 16] 18) (.n 9) [.n 20, .n 21, .n 22] 0
    fsFlags) (by simp [packRemPre, permA])
  have v20 : σ (.n 20) = ch := by rw [gk.2.2 _ (by simp)]; rfl
  have v22 : σ (.n 22) = t' := by rw [gk.2.2 _ (by simp)]; rfl
  have e23 : σ (.n 23) = σ (.n 5) * σ (.n 0) := good_mul (by decide) (G _ (by simp [packRemPre]))
  have e24 : σ (.n 24) = σ (.n 8) + σ (.n 20) :=
    G (.add (.n 24) (.n 8) (.n 20)) (by simp [packRemPre])
  have e25 : σ (.n 25) = word 4 0 := G (.const (.n 25) (word 4 0)) (by simp [packRemPre])
  have e26 : σ (.n 26) = σ (.n 10) * σ (.n 25) := good_mul (by decide) (G _ (by simp [packRemPre]))
  have e28 : σ (.n 28) = σ (.n 24) * σ (.n 11) := good_mul (by decide) (G _ (by simp [packRemPre]))
  have e29 : σ (.n 29) = σ (.n 27) + σ (.n 28) :=
    G (.add (.n 29) (.n 27) (.n 28)) (by simp [packRemPre])
  have e30 : σ (.n 30) = σ (.n 20) * σ (.n 20) := good_mul (by decide) (G _ (by simp [packRemPre]))
  have e31 : σ (.n 31) = σ (.n 8) + σ (.n 30) :=
    G (.add (.n 31) (.n 8) (.n 30)) (by simp [packRemPre])
  have e32 : σ (.n 32) = σ (.n 31) * σ (.n 14) := good_mul (by decide) (G _ (by simp [packRemPre]))
  have e33 : σ (.n 33) = σ (.n 29) + σ (.n 32) :=
    G (.add (.n 33) (.n 29) (.n 32)) (by simp [packRemPre])
  have e34 : σ (.n 34) = word 2 0 := G (.const (.n 34) (word 2 0)) (by simp [packRemPre])
  have e35 : σ (.n 35) = σ (.n 0) * σ (.n 34) := good_mul (by decide) (G _ (by simp [packRemPre]))
  have e36 : σ (.n 36) = σ (.n 35) + σ (.n 1) :=
    G (.add (.n 36) (.n 35) (.n 1)) (by simp [packRemPre])
  have e37 : σ (.n 37) = word 2 0 := G (.const (.n 37) (word 2 0)) (by simp [packRemPre])
  have e38 : σ (.n 38) = σ (.n 0) * σ (.n 37) := good_mul (by decide) (G _ (by simp [packRemPre]))
  have v26 : σ (.n 26) = cur * gen ^ 2 := by
    rw [e26, e25, v10, show (4 : ℕ) = 2 ^ 2 from rfl, word_two_pow (by decide)]
  have v33 : σ (.n 33) = claim + (r + ch) * g1 + (r + ch * ch) * g2 := by
    rw [e33, e32, e31, e30, e29, e28, e24, v8, v11, v14, v20, v27]
  refine ⟨σ, by rw [p0, p1, p2, p3, p4, p5], ?_, by rw [e36, e35, e34, p0, p1, word_gen],
    by rw [e38, e37, p0, word_gen]⟩
  intro a ha
  have hm := ha
  simp only [packRemPre, fsNextT, fsPackT, padRunT, permA, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  any_goals exact holds_mul (by decide) (G _ hm)
  any_goals exact holds_of_pure rfl (G _ hm)
  · exact holds_read (by decide) (G _ hm) (by rw [v7]; exact lr)
  · exact holds_read (by decide) (G _ hm) (by rw [v6]; exact l0)
  · exact holds_read (by decide) (G _ hm) (by rw [v6]; exact lcur)
  · exact holds_read (by decide) (G _ hm) (by rw [v10]; exact g1L)
  · exact holds_read (by decide) (G _ hm) (by rw [v10]; exact g2L)
  · exact keccakA_complete hf (G _ hm)
  · exact holds_store (by decide) (G _ hm) (by rw [e23, p5, p0, v20]; exact lch)
  · exact holds_store (by decide) (G _ hm) (by rw [v6, v22]; exact lt')
  · exact holds_store (by decide) (G _ hm) (by rw [v6, v26]; exact lcur')
  · exact holds_read (by decide) (G _ hm) (by rw [v6]; exact lclm)
  · exact holds_store (by decide) (G _ hm) (by rw [v6, v33]; exact lclm')

/-- **The remainder loop on a free reader**: an iteration as memory holds it, and the next
iteration's relation when the guard is not zero, give the loop's relation at `x`. -/
theorem packRem_free (hf : rd.free = true) {name : FnId} {fn : Fn}
    (hfind : coreProgram.find? name = some fn) (hb : fn.body = packRemT name)
    (hp : fn.params = loopParams) {d : ℕ} {x N rec pp tb pt : E} (hs : PackRemFree rd rec pp pt x)
    (hK : IsInK (x * gen + N))
    (hnext : x * gen + N ≠ 0 → coreProgram.relN rd d name [x * gen, N, rec, pp, tb, pt] []) :
    coreProgram.relN rd (d + 1) name [x, N, rec, pp, tb, pt] [] := by
  obtain ⟨σ, hpar, H, e36, e38⟩ := packRemBlock_free (N := N) (tb := tb) hf hs
  refine ⟨fn, hfind, σ, ?_, ?_⟩
  · rw [hp]; exact hpar
  · rw [hb, packRemT, holdsList_append]
    refine (holdsList_atoms (allAtoms_of_all packRemPre_atoms) _ _).2 ⟨H, ?_⟩
    simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
    have hpar' := hpar
    simp only [List.cons.injEq, and_true] at hpar'
    obtain ⟨-, r1, r2, r3, r4, r5⟩ := hpar'
    refine ⟨by rw [e36]; exact hK, fun hne ↦ ?_, trivial⟩
    rw [e38, r1, r2, r3, r4, r5]
    exact hnext (by rw [← e36]; exact hne)


/-! ## The loops, iteration by iteration -/

theorem isInK_gen_pow (k : ℕ) : IsInK (gen ^ k) := (isInK_iff _).mpr ⟨_, gen_pow_eq_ofK k⟩

/-- The guard after a loop's last iteration, `g^m + g^m`. -/
theorem loop_last {j m : ℕ} (hj : j + 1 = m) : gen ^ j * gen + gen ^ m = 0 := by
  rw [← pow_succ, hj]; exact e_add_self _

/-- **The eight-round loop on a free reader**, from iteration `j` of `m`: the iterations from
`j` as memory holds them give the loop's relation. -/
theorem pack8Loop_free (hf : rd.free = true) {first : ℕ} (hfirst : first < 2) {m : ℕ}
    {rec pp pt tb : E} (hs : ∀ j < m, Pack8Free rd rec pp pt (gen ^ j)) :
    ∀ k j, j + k + 1 = m →
      coreProgram.relN rd (k + 1) (packLoopName first) [gen ^ j, gen ^ m, rec, pp, pt, tb] [] := by
  obtain ⟨fn, hfind, hb, hp⟩ := find_pack8 hfirst
  intro k
  induction k with
  | zero =>
    intro j hj
    exact pack8_free hf hfind hb hp (hs j (by omega))
      (isInK_add (by rw [← pow_succ]; exact isInK_gen_pow _) (isInK_gen_pow _))
      (fun hne ↦ absurd (loop_last (by omega)) hne)
  | succ k ih =>
    intro j hj
    refine pack8_free hf hfind hb hp (hs j (by omega))
      (isInK_add (by rw [← pow_succ]; exact isInK_gen_pow _) (isInK_gen_pow _)) fun _ ↦ ?_
    rw [← pow_succ]
    exact ih (j + 1) (by omega)

/-- **The eight-round loop on a free reader**, from its first iteration (`x = 1`) to `m > 0`. -/
theorem pack8Loop_rel (hf : rd.free = true) {first : ℕ} (hfirst : first < 2) {m : ℕ} (h0 : 0 < m)
    {rec pp pt tb : E} (hs : ∀ j < m, Pack8Free rd rec pp pt (gen ^ j)) :
    coreProgram.Rel rd (packLoopName first) [1, gen ^ m, rec, pp, pt, tb] [] :=
  ⟨m, by simpa [show m - 1 + 1 = m by omega] using
    pack8Loop_free hf hfirst hs (m - 1) 0 (by omega)⟩

/-- **The remainder loop on a free reader**, from iteration `j` of `m`. -/
theorem packRemLoop_free (hf : rd.free = true) {first : ℕ} (hfirst : first < 2) {m : ℕ}
    {rec pp pt tb : E} (hs : ∀ j < m, PackRemFree rd rec pp pt (gen ^ j)) :
    ∀ k j, j + k + 1 = m →
      coreProgram.relN rd (k + 1) (remLoopName first) [gen ^ j, gen ^ m, rec, pp, tb, pt] [] := by
  obtain ⟨fn, hfind, hb, hp⟩ := find_packRem hfirst
  intro k
  induction k with
  | zero =>
    intro j hj
    exact packRem_free hf hfind hb hp (hs j (by omega))
      (isInK_add (by rw [← pow_succ]; exact isInK_gen_pow _) (isInK_gen_pow _))
      (fun hne ↦ absurd (loop_last (by omega)) hne)
  | succ k ih =>
    intro j hj
    refine packRem_free hf hfind hb hp (hs j (by omega))
      (isInK_add (by rw [← pow_succ]; exact isInK_gen_pow _) (isInK_gen_pow _)) fun _ ↦ ?_
    rw [← pow_succ]
    exact ih (j + 1) (by omega)

/-- **The remainder loop on a free reader**, from its first iteration (`x = 1`) to `m > 0`. -/
theorem packRemLoop_rel (hf : rd.free = true) {first : ℕ} (hfirst : first < 2) {m : ℕ} (h0 : 0 < m)
    {rec pp pt tb : E} (hs : ∀ j < m, PackRemFree rd rec pp pt (gen ^ j)) :
    coreProgram.Rel rd (remLoopName first) [1, gen ^ m, rec, pp, tb, pt] [] :=
  ⟨m, by simpa [show m - 1 + 1 = m by omega] using
    packRemLoop_free hf hfirst hs (m - 1) 0 (by omega)⟩

end
end LeanVM.Guest.B1.VerifySub
