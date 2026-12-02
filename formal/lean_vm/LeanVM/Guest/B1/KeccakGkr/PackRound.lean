/-
  LeanVM.Guest.B1.KeccakGkr.PackRound

  An equality-mode round of a layer's pack and segment, as the guest's statements compute it, and
  rounds chained into `packRunF`.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.Plain
public import LeanVM.Guest.B1.KeccakGkr.LayerSpec

/-!
# An equality-mode round

`packRoundT`: round `q` reads its coordinate `prev_point[q]`, the two coefficients `g₁`, `g₂`
(`fs_next`) and the nonce (`fs_absorb_nonce`'s pack), grinds `grindBits3 = 2` bits on the
capacity with two zero rate cells (`grind_check` inlined), stores the challenge at `point[q]` and
computes the next normalized claim `claim + (r + c)·g₁ + (r + c²)·g₂` (`packRound_facts`:
`eqRound`). `EqChain`: rounds chained by `eqRound`, their grinds passing, which `packRunF` runs
(`packRunF_of_chain`). From the archive's `PackLoop` (tag `formal-bus-archive`), whose loops
`layer_rounds` replaced.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## Rounds chained -/

/-- The capacity cells from `b`. -/
def cap5 (b : ℕ) : List V := [.n b, .n (b + 1), .n (b + 2), .n (b + 3), .n (b + 4)]

/-- Rounds chained by `eqRound`: from the normalized claim `cl` and capacity `cap`, the
coordinates `rs` and messages `ms` (`g₁`, `g₂`, the nonce), every grind passing, give the
challenges `chs`, final claim `cl'` and capacity `cap'`. -/
def EqChain : List E → List (E × E × E) → E → List E → List E → E → List E → Prop
  | [], [], cl, cap, chs, cl', cap' => chs = [] ∧ cl' = cl ∧ cap' = cap
  | r :: rs, (g1, g2, n) :: ms, cl, cap, chs, cl', cap' =>
      ((⟨cap, []⟩ : Fs).absorbAll [g1, g2] dsObserve).GrindOk grindBits3 n ∧
      ∃ (ch cl1 : E) (cap1 chs' : List E),
        eqRound ⟨cap, []⟩ g1 g2 r cl n = (ch, cl1, ⟨cap1, []⟩) ∧ chs = ch :: chs' ∧
          EqChain rs ms cl1 cap1 chs' cl' cap'
  | _, _, _, _, _, _, _ => False

/-- A round of `packRunF` is `eqRound`. -/
theorem packRunF_cons (r g1 g2 n v : E) (rs : List E) (ms : List (E × E × E)) (s : Fs) :
    packRunF (r :: rs) ((g1, g2, n) :: ms) v s =
      (((packRunF rs ms (eqRound s g1 g2 r v n).2.1 (eqRound s g1 g2 r v n).2.2).1.1,
        (eqRound s g1 g2 r v n).1 ::
          (packRunF rs ms (eqRound s g1 g2 r v n).2.1 (eqRound s g1 g2 r v n).2.2).1.2),
        (packRunF rs ms (eqRound s g1 g2 r v n).2.1 (eqRound s g1 g2 r v n).2.2).2) := by
  have e : polyEval [v + r * sumE [g1, g2], g1, g2]
      ((s.absorbAll [g1, g2] dsObserve).grindSqueeze grindBits3 n).1 =
        (eqRound s g1 g2 r v n).2.1 := by
    simp only [eqRound, polyEval, sumE, List.foldl, List.foldr]
    ring
  simp only [packRunF]
  rw [e]
  rfl

/-- `packRunF` runs a chain, and its grinds pass. -/
theorem packRunF_of_chain : ∀ (rs : List E) (ms : List (E × E × E)) (cl : E) (cap chs : List E)
    (cl' : E) (cap' : List E), EqChain rs ms cl cap chs cl' cap' →
    packRunF rs ms cl ⟨cap, []⟩ = ((cl', chs), ⟨cap', []⟩) ∧
      GrindsOk grindBits3 (grinds2 ms) ⟨cap, []⟩
  | [], [], _, _, _, _, _, h => by
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, trivial⟩
  | r :: rs, (g1, g2, n) :: ms, cl, cap, chs, cl', cap', h => by
    obtain ⟨hok, ch, cl1, cap1, chs', he, rfl, hc⟩ := h
    have ih := packRunF_of_chain rs ms cl1 cap1 chs' cl' cap' hc
    have hsq : ((⟨cap, []⟩ : Fs).absorbAll [g1, g2] dsObserve).grindSqueeze grindBits3 n =
        (ch, ⟨cap1, []⟩) := by
      have := congrArg (fun x : E × E × Fs ↦ (x.1, x.2.2)) he
      simpa [eqRound] using this
    refine ⟨?_, hok, ?_⟩
    · rw [packRunF_cons, he]
      simp only
      rw [ih.1]
    · rw [hsq]
      exact ih.2
  | [], _ :: _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, _, h => h.elim

theorem packEqChain_length : ∀ {rs : List E} {ms : List (E × E × E)} {cl : E} {cap chs : List E}
    {cl' : E} {cap' : List E}, EqChain rs ms cl cap chs cl' cap' →
    ms.length = rs.length ∧ chs.length = rs.length
  | [], [], _, _, _, _, _, h => by obtain ⟨rfl, -⟩ := h; simp
  | _ :: _, (_, _, _) :: _, _, _, _, _, _, h => by
    obtain ⟨-, _, _, _, _, -, rfl, hc⟩ := h
    have := packEqChain_length hc
    simp [this.1, this.2]
  | [], _ :: _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, _, h => h.elim

/-! ## A round -/

/-- Round `q` from the value `b`: the coordinate, `g₁`, `g₂` and the nonce read, two zero rate
cells, the permutation (outputs from `c`), `grind_check` of two bits on its output `c + 1` (its
own values `c + 13 .. c + 76`), the challenge stored and the next normalized claim (`c + 83`). -/
def packRoundT (pp cu pt tabs : V) (q b c : ℕ) (cap : List V) (cl : V) : List Stmt :=
  [.atom (.load (.n b) pp q)] ++ fsNextT cu (3 * q) (b + 1) ++ fsNextT cu (3 * q + 1) (b + 4) ++
    fsNonceT cu (3 * q + 2) (b + 7) ++
  [.atom (.const (.n (b + 10)) (word 0 0)), .atom (.const (.n (b + 11)) (word 0 0)),
    keccakA ([.n (b + 2), .n (b + 3), .n (b + 5), .n (b + 6), .n (b + 8), .n (b + 9),
      .n (b + 10), .n (b + 11)] ++ cap) ((List.range 13).map fun k ↦ .n (c + k))] ++
  gcInlineT 2 (c + 13) (.n (c + 1)) tabs ++
  [.atom (.load (.n c) pt q), .atom (.add (.n (c + 77)) (.n b) (.n c)),
    .atom (.mul (.n (c + 78)) (.n (c + 77)) (.n (b + 1))),
    .atom (.add (.n (c + 79)) cl (.n (c + 78))),
    .atom (.mul (.n (c + 80)) (.n c) (.n c)),
    .atom (.add (.n (c + 81)) (.n b) (.n (c + 80))),
    .atom (.mul (.n (c + 82)) (.n (c + 81)) (.n (b + 4))),
    .atom (.add (.n (c + 83)) (.n (c + 79)) (.n (c + 82)))]

theorem challengeT_atoms (s0 : V) (b : ℕ) : AllAtoms (challengeT s0 b) := by
  intro s hs
  simp only [challengeT, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  exact ⟨_, rfl⟩

theorem fsNextT_facts {cu : V} {off b : ℕ} (H : ∀ a, Stmt.atom a ∈ fsNextT cu off b → a.Holds rd σ) :
    LoadHolds rd (σ cu) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsObserve :=
  ((holds_fsNextT (C := fun _ _ _ ↦ True) cu off b True (fun _ ↦ False)).1
    ((holdsList_atoms (fsNextT_atoms cu off b) True _).2 ⟨H, trivial⟩)).1

theorem fsNonceT_facts {cu : V} {off b : ℕ}
    (H : ∀ a, Stmt.atom a ∈ fsNonceT cu off b → a.Holds rd σ) :
    LoadHolds rd (σ cu) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsPowNonce :=
  ((holds_fsNonceT (C := fun _ _ _ ↦ True) cu off b True (fun _ ↦ False)).1
    ((holdsList_atoms (fsNonceT_atoms cu off b) True _).2 ⟨H, trivial⟩)).1

/-- `grind_check` inlined, as atoms that hold, passes where it is sound. -/
theorem gcInline_facts {b o : ℕ} (hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6) {w tabs : V}
    (hG : GcSoundOn rd b) (ht : WinTabs rd (σ tabs))
    (H : ∀ a, Stmt.atom a ∈ gcInlineT b o w tabs → a.Holds rd σ) :
    ((σ w).limb 0).lane.toNat % 2 ^ b = 0 :=
  (hG (C := fun _ _ _ ↦ True) (next := True) (kret := fun _ ↦ False) ht
    ((holdsList_atoms (gcInlineT_atoms' hb o w tabs) True _).2 ⟨H, trivial⟩)).1

theorem challengeT_facts {s0 : V} {b : ℕ}
    (H : ∀ a, Stmt.atom a ∈ challengeT s0 b → a.Holds rd σ) : ChallengeOk σ s0 b :=
  ((holds_challengeT (C := fun _ _ _ ↦ True) s0 b True (fun _ ↦ False)).1
    ((holdsList_atoms (challengeT_atoms s0 b) True _).2 ⟨H, trivial⟩)).1

/-- **A round's facts**, where `grind_check` of two bits is sound: the coordinate, the two words
and the nonce read, the grind passing, and `eqRound` of them on the capacity: the challenge
(stored at `pt[q]`), the normalized claim and the capacity after. -/
theorem packRound_facts {pp cu pt tabs : V} {q b c : ℕ} {cap : List V} {cl : V}
    (hG : GcSoundOn rd 2) (ht : WinTabs rd (σ tabs))
    (H : ∀ a, Stmt.atom a ∈ packRoundT pp cu pt tabs q b c cap cl → a.Holds rd σ)
    (hc : c = b + 12) :
    LoadHolds rd (σ pp) q (σ (.n b)) ∧ LoadHolds rd (σ cu) (3 * q) (σ (.n (b + 1))) ∧
      LoadHolds rd (σ cu) (3 * q + 1) (σ (.n (b + 4))) ∧
      LoadHolds rd (σ cu) (3 * q + 2) (σ (.n (b + 7))) ∧ LoadHolds rd (σ pt) q (σ (.n c)) ∧
      ((⟨cap.map σ, []⟩ : Fs).absorbAll [σ (.n (b + 1)), σ (.n (b + 4))] dsObserve).GrindOk
        grindBits3 (σ (.n (b + 7))) ∧
      eqRound ⟨cap.map σ, []⟩ (σ (.n (b + 1))) (σ (.n (b + 4))) (σ (.n b)) (σ cl)
          (σ (.n (b + 7))) = (σ (.n c), σ (.n (c + 83)), ⟨(cap5 (c + 8)).map σ, []⟩) := by
  have mem : ∀ l : List Stmt, (∀ s ∈ l, s ∈ packRoundT pp cu pt tabs q b c cap cl) →
      ∀ a, Stmt.atom a ∈ l → a.Holds rd σ := fun l hl a ha ↦ H a (hl _ ha)
  have m1 := mem (fsNextT cu (3 * q) (b + 1)) fun s hs ↦ by
    simp [packRoundT, hs]
  have m2 := mem (fsNextT cu (3 * q + 1) (b + 4)) fun s hs ↦ by
    simp [packRoundT, hs]
  have mn := mem (fsNonceT cu (3 * q + 2) (b + 7)) fun s hs ↦ by
    simp [packRoundT, hs]
  have mg := mem (gcInlineT 2 (c + 13) (.n (c + 1)) tabs) fun s hs ↦ by
    simp [packRoundT, hs]
  have hk : (Atom.keccak ([V.n (b + 2), .n (b + 3), .n (b + 5), .n (b + 6), .n (b + 8),
      .n (b + 9), .n (b + 10), .n (b + 11)] ++ cap)
      ((List.range 13).map fun k ↦ .n (c + k)) false false).Holds rd σ :=
    H _ (by simp [packRoundT, keccakA])
  have z0 : σ (.n (b + 10)) = 0 := by
    have := H (.const (.n (b + 10)) (word 0 0)) (by simp [packRoundT])
    simpa [Atom.Holds, word_zero] using this
  have z1 : σ (.n (b + 11)) = 0 := by
    have := H (.const (.n (b + 11)) (word 0 0)) (by simp [packRoundT])
    simpa [Atom.Holds, word_zero] using this
  have l0 : LoadHolds rd (σ pp) q (σ (.n b)) := H (.load (.n b) pp q) (by simp [packRoundT])
  obtain ⟨l1, p1⟩ := fsNextT_facts m1
  obtain ⟨l2, p2⟩ := fsNextT_facts m2
  obtain ⟨ln, pn⟩ := fsNonceT_facts mn
  have pow := gcInline_facts (by omega) hG ht mg
  have s1 := fsNext_scalar p1
  have s2 := fsNext_scalar p2
  have sn := fsNonce_scalar pn
  have habs : (⟨cap.map σ, []⟩ : Fs).absorbAll [σ (.n (b + 1)), σ (.n (b + 4))] dsObserve =
      ⟨cap.map σ, [(σ (.n (b + 1)), dsObserve), (σ (.n (b + 4)), dsObserve)]⟩ := rfl
  have q0 := grind_atom (s := ⟨cap.map σ, [(σ (.n (b + 1)), dsObserve), (σ (.n (b + 4)), dsObserve)]⟩)
    (n := σ (.n (b + 7))) (bits := grindBits3) (by rw [grindBits3_eq]; decide)
    (by simp [rateScalars]) hk (by
      dsimp only [List.cons_append, List.nil_append]
      rw [rateOf_three, ← s1, ← s2, ← sn]
      simp only [List.map_cons, z0, z1]
      rfl) (by rw [grindBits3_eq]; exact pow)
  rw [← habs] at q0
  have l3 : LoadHolds rd (σ pt) q (σ (.n c)) := H (.load (.n c) pt q) (by simp [packRoundT])
  have e77 : σ (.n (c + 77)) = σ (.n b) + σ (.n c) := H (.add (.n (c + 77)) (.n b) (.n c)) (by simp [packRoundT])
  have e78 : σ (.n (c + 78)) = σ (.n (c + 77)) * σ (.n (b + 1)) := H (.mul (.n (c + 78)) (.n (c + 77)) (.n (b + 1))) (by simp [packRoundT])
  have e79 : σ (.n (c + 79)) = σ cl + σ (.n (c + 78)) := H (.add (.n (c + 79)) cl (.n (c + 78))) (by simp [packRoundT])
  have e80 : σ (.n (c + 80)) = σ (.n c) * σ (.n c) := H (.mul (.n (c + 80)) (.n c) (.n c)) (by simp [packRoundT])
  have e81 : σ (.n (c + 81)) = σ (.n b) + σ (.n (c + 80)) := H (.add (.n (c + 81)) (.n b) (.n (c + 80))) (by simp [packRoundT])
  have e82 : σ (.n (c + 82)) = σ (.n (c + 81)) * σ (.n (b + 4)) := H (.mul (.n (c + 82)) (.n (c + 81)) (.n (b + 4))) (by simp [packRoundT])
  have e83 : σ (.n (c + 83)) = σ (.n (c + 79)) + σ (.n (c + 82)) := H (.add (.n (c + 83)) (.n (c + 79)) (.n (c + 82))) (by simp [packRoundT])
  subst hc
  refine ⟨l0, l1, l2, ln, l3, q0.1, ?_⟩
  simp only [eqRound]
  rw [q0.2]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  simp only
  rw [e83, e82, e81, e80, e79, e78, e77]

end
end LeanVM.Guest.B1.VerifySub
