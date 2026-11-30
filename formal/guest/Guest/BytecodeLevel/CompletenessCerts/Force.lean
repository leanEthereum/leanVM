/-
  Guest.BytecodeLevel.CompletenessCerts.Force

  The facts a block cites are in force where the path takes it: the ancestors of a taken block are
  taken, a taken block's statements run, and each record in its scope holds on the memory.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.Walked
public import Guest.BytecodeLevel.CompletenessCerts.Scope
public import Isa.Parameters.Generator
public import Guest.BytecodeLevel.CompletenessCerts.SoundRow
public import Guest.Checked.PowTree

/-!
# Taken blocks

A position that runs, top-level in an arm, runs because its branch runs and picks that arm
(`runs_up`); the positions a running statement runs are the block's (`runs_lift`). With the walk's
layout (`Walked`), a taken block's parent is taken (`taken_par`), so every ancestor is
(`Taken.anc`), and a taken block's top-level statements run (`Taken.runs`).
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Memory
  LeanVM.Guest.Local

@[expose] public section

/-- Statement `s` at `q` picks, under `σ`, its arm of context `c'`. -/
def PickArm (σ : Val) (s : Stmt) (q : ℕ) (c' : Ctx) : Prop :=
  (∃ x z n, s = .ite x z n ∧ ((σ x = 0 ∧ c' = ⟨q + 1 + sizeL z, q, q + 1⟩) ∨
    (σ x ≠ 0 ∧ c' = ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩))) ∨
  (∃ x arms k, s = .match_ x arms ∧ k < arms.length ∧ σ x = ofK (addressOfIndex k) ∧
    c' = ⟨armAt q arms k + sizeL (arms.getD k []), q, armAt q arms k⟩)

section Pos

variable {σ : Val}

mutual
/-- **A running position top-level in an arm**: its branch runs and picks the arm. -/
theorem runs_up : ∀ {c : Ctx} {p : ℕ} {ss : List Stmt} {y : ℕ} {s' : Stmt} {c' : Ctx},
    AtL c p ss y s' c' → RunsL σ p ss y →
      c' = c ∨ ∃ s0 c0, AtL c p ss c'.t s0 c0 ∧ RunsL σ p ss c'.t ∧ PickArm σ s0 c'.t c'
  | _, _, _ :: _, _, _, _, .head .., _ => .inl rfl
  | c, p, s :: ss, y, s', c', .inside h, hy => by
      have hr := atS_range h
      simp only [RunsL] at hy
      rcases hy with hy | ⟨-, hy⟩
      · rcases runsS_up h hy with ⟨ht, ha⟩ | ⟨s0, c0, h0, hr0, ha⟩
        · rw [ht]; exact .inr ⟨s, c, .head c p s ss, .inl (runsS_self σ p s), ha⟩
        · exact .inr ⟨s0, c0, .inside h0, .inl hr0, ha⟩
      · have := runsL_range hy; omega
  | c, p, s :: ss, y, s', c', .tail h, hy => by
      have hr := atL_range h
      simp only [RunsL] at hy
      rcases hy with hy | ⟨hf, hy⟩
      · have := runsS_range hy; omega
      · rcases runs_up h hy with h' | ⟨s0, c0, h0, hr0, ha⟩
        · exact .inl h'
        · exact .inr ⟨s0, c0, .tail h0, .inr ⟨hf, hr0⟩, ha⟩

theorem runsS_up : ∀ {p : ℕ} {s : Stmt} {y : ℕ} {s' : Stmt} {c' : Ctx},
    AtS p s y s' c' → RunsS σ p s y →
      (c'.t = p ∧ PickArm σ s p c') ∨ ∃ s0 c0, AtS p s c'.t s0 c0 ∧ RunsS σ p s c'.t ∧ PickArm σ s0 c'.t c'
  | p, .ite x z n, y, s', c', .zero h, hy => by
      have hr := atL_range h
      simp only [RunsS] at hy
      rcases hy with rfl | ⟨h0, hy⟩ | ⟨-, hy⟩
      · omega
      · rcases runs_up h hy with rfl | ⟨s0, c0, h1, hr1, ha⟩
        · exact .inl ⟨rfl, .inl ⟨x, z, n, rfl, .inl ⟨h0, rfl⟩⟩⟩
        · exact .inr ⟨s0, c0, .zero h1, by simp only [RunsS]; exact .inr (.inl ⟨h0, hr1⟩), ha⟩
      · have := runsL_range hy; omega
  | p, .ite x z n, y, s', c', .nonzero h, hy => by
      have hr := atL_range h
      simp only [RunsS] at hy
      rcases hy with rfl | ⟨-, hy⟩ | ⟨h0, hy⟩
      · omega
      · have := runsL_range hy; omega
      · rcases runs_up h hy with rfl | ⟨s0, c0, h1, hr1, ha⟩
        · exact .inl ⟨rfl, .inl ⟨x, z, n, rfl, .inr ⟨h0, rfl⟩⟩⟩
        · exact .inr ⟨s0, c0, .nonzero h1, by simp only [RunsS]; exact .inr (.inr ⟨h0, hr1⟩), ha⟩
  | p, .match_ x arms, y, s', c', .arm h, hy => by
      have hr := atA_range h
      simp only [RunsS] at hy
      rcases hy with rfl | hy
      · omega
      · rcases runsA_up h hy with ⟨ht, k, hk, hx, hc⟩ | ⟨s0, c0, h1, hr1, ha⟩
        · refine .inl ⟨ht, .inr ⟨x, arms, k, rfl, hk, by simpa using hx, ?_⟩⟩
          rw [hc, armAt]
        · exact .inr ⟨s0, c0, .arm h1, by simp only [RunsS]; exact .inr hr1, ha⟩

theorem runsA_up : ∀ {t a : ℕ} {bs : List (List Stmt)} {y : ℕ} {s' : Stmt} {c' : Ctx} {x : V} {j : ℕ},
    AtA t a bs y s' c' → RunsA σ x j a bs y →
      (c'.t = t ∧ ∃ k < bs.length, σ x = ofK (addressOfIndex (j + k)) ∧
        c' = ⟨a + sizeA (bs.take k) + sizeL (bs.getD k []), t, a + sizeA (bs.take k)⟩) ∨
      ∃ s0 c0, AtA t a bs c'.t s0 c0 ∧ RunsA σ x j a bs c'.t ∧ PickArm σ s0 c'.t c'
  | t, a, b :: bs, y, s', c', x, j, .here h, hy => by
      have hr := atL_range h
      simp only [RunsA] at hy
      rcases hy with ⟨h0, hy⟩ | ⟨-, hy⟩
      · rcases runs_up h hy with rfl | ⟨s0, c0, h1, hr1, ha⟩
        · exact .inl ⟨rfl, 0, by simp, by simpa using h0, by simp [sizeA]⟩
        · exact .inr ⟨s0, c0, .here h1, by simp only [RunsA]; exact .inl ⟨h0, hr1⟩, ha⟩
      · have := runsA_range hy; omega
  | t, a, b :: bs, y, s', c', x, j, .next h, hy => by
      have hr := atA_range h
      simp only [RunsA] at hy
      rcases hy with ⟨-, hy⟩ | ⟨h0, hy⟩
      · have := runsL_range hy; omega
      · rcases runsA_up h hy with ⟨ht, k, hk, hx, hc⟩ | ⟨s0, c0, h1, hr1, ha⟩
        · refine .inl ⟨ht, k + 1, by simpa using hk, by rw [hx]; congr 2; omega, ?_⟩
          rw [hc]; simp only [List.take_succ_cons, sizeA, List.getD_cons_succ]; congr 1 <;> omega
        · exact .inr ⟨s0, c0, .next h1, by simp only [RunsA]; exact .inr ⟨h0, hr1⟩, ha⟩
end

mutual
/-- **The positions a running statement runs**, the block runs. -/
theorem runs_lift : ∀ {c : Ctx} {p : ℕ} {ss : List Stmt} {q : ℕ} {s : Stmt} {c' : Ctx} {y : ℕ},
    AtL c p ss q s c' → RunsL σ p ss q → RunsS σ q s y → RunsL σ p ss y
  | _, _, _ :: _, _, _, _, _, .head .., _, hy => .inl hy
  | c, p, s :: ss, q, s', c', y, .inside h, hq, hy => by
      have hr := atS_range h
      simp only [RunsL] at hq
      rcases hq with hq | ⟨-, hq⟩
      · exact .inl (runsS_lift h hq hy)
      · have := runsL_range hq; omega
  | c, p, s :: ss, q, s', c', y, .tail h, hq, hy => by
      have hr := atL_range h
      simp only [RunsL] at hq
      rcases hq with hq | ⟨hf, hq⟩
      · have := runsS_range hq; omega
      · exact .inr ⟨hf, runs_lift h hq hy⟩

theorem runsS_lift : ∀ {p : ℕ} {s : Stmt} {q : ℕ} {s' : Stmt} {c' : Ctx} {y : ℕ},
    AtS p s q s' c' → RunsS σ p s q → RunsS σ q s' y → RunsS σ p s y
  | p, .ite x z n, q, s', c', y, .zero h, hq, hy => by
      have hr := atL_range h
      simp only [RunsS] at hq ⊢
      rcases hq with rfl | ⟨h0, hq⟩ | ⟨-, hq⟩
      · omega
      · exact .inr (.inl ⟨h0, runs_lift h hq hy⟩)
      · have := runsL_range hq; omega
  | p, .ite x z n, q, s', c', y, .nonzero h, hq, hy => by
      have hr := atL_range h
      simp only [RunsS] at hq ⊢
      rcases hq with rfl | ⟨-, hq⟩ | ⟨h0, hq⟩
      · omega
      · have := runsL_range hq; omega
      · exact .inr (.inr ⟨h0, runs_lift h hq hy⟩)
  | p, .match_ x arms, q, s', c', y, .arm h, hq, hy => by
      have hr := atA_range h
      simp only [RunsS] at hq ⊢
      rcases hq with rfl | hq
      · omega
      · exact .inr (runsA_lift h hq hy)

theorem runsA_lift : ∀ {t a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s' : Stmt} {c' : Ctx} {x : V} {j y : ℕ},
    AtA t a bs q s' c' → RunsA σ x j a bs q → RunsS σ q s' y → RunsA σ x j a bs y
  | t, a, b :: bs, q, s', c', x, j, y, .here h, hq, hy => by
      have hr := atL_range h
      simp only [RunsA] at hq ⊢
      rcases hq with ⟨h0, hq⟩ | ⟨-, hq⟩
      · exact .inl ⟨h0, runs_lift h hq hy⟩
      · have := runsA_range hq; omega
  | t, a, b :: bs, q, s', c', x, j, y, .next h, hq, hy => by
      have hr := atA_range h
      simp only [RunsA] at hq ⊢
      rcases hq with ⟨-, hq⟩ | ⟨h0, hq⟩
      · have := runsL_range hq; omega
      · exact .inr ⟨h0, runsA_lift h hq hy⟩
end

end Pos

mutual
/-- **A position holds one statement**, in one context. -/
theorem atL_det : ∀ {c : Ctx} {p : ℕ} {ss : List Stmt} {q : ℕ} {s1 s2 : Stmt} {c1 c2 : Ctx},
    AtL c p ss q s1 c1 → AtL c p ss q s2 c2 → s1 = s2 ∧ c1 = c2
  | _, _, _ :: _, _, _, _, _, _, .head .., .head .. => ⟨rfl, rfl⟩
  | _, _, _ :: _, _, _, _, _, _, .head .., .inside h => by have := atS_range h; omega
  | _, _, s :: _, _, _, _, _, _, .head .., .tail h => by
      have := atL_range h; have := size_pos s; omega
  | _, _, _ :: _, _, _, _, _, _, .inside h, .head .. => by have := atS_range h; omega
  | _, _, _ :: _, _, _, _, _, _, .inside h, .inside h' => atS_det h h'
  | _, _, _ :: _, _, _, _, _, _, .inside h, .tail h' => by have := atS_range h; have := atL_range h'; omega
  | _, _, s :: _, _, _, _, _, _, .tail h, .head .. => by
      have := atL_range h; have := size_pos s; omega
  | _, _, _ :: _, _, _, _, _, _, .tail h, .inside h' => by have := atS_range h'; have := atL_range h; omega
  | _, _, _ :: _, _, _, _, _, _, .tail h, .tail h' => atL_det h h'

theorem atS_det : ∀ {p : ℕ} {s : Stmt} {q : ℕ} {s1 s2 : Stmt} {c1 c2 : Ctx},
    AtS p s q s1 c1 → AtS p s q s2 c2 → s1 = s2 ∧ c1 = c2
  | _, .ite .., _, _, _, _, _, .zero h, .zero h' => atL_det h h'
  | _, .ite .., _, _, _, _, _, .zero h, .nonzero h' => by have := atL_range h; have := atL_range h'; omega
  | _, .ite .., _, _, _, _, _, .nonzero h, .zero h' => by have := atL_range h; have := atL_range h'; omega
  | _, .ite .., _, _, _, _, _, .nonzero h, .nonzero h' => atL_det h h'
  | _, .match_ .., _, _, _, _, _, .arm h, .arm h' => atA_det h h'

theorem atA_det : ∀ {t a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s1 s2 : Stmt} {c1 c2 : Ctx},
    AtA t a bs q s1 c1 → AtA t a bs q s2 c2 → s1 = s2 ∧ c1 = c2
  | _, _, _ :: _, _, _, _, _, _, .here h, .here h' => atL_det h h'
  | _, _, _ :: _, _, _, _, _, _, .here h, .next h' => by have := atL_range h; have := atA_range h'; omega
  | _, _, _ :: _, _, _, _, _, _, .next h, .here h' => by have := atL_range h'; have := atA_range h; omega
  | _, _, _ :: _, _, _, _, _, _, .next h, .next h' => atA_det h h'
end

/-! ## Arms -/

theorem sizeA_take_le : ∀ (bs : List (List Stmt)) (k : ℕ), k < bs.length → ∀ k', k < k' →
    sizeA (bs.take k) + sizeL (bs.getD k []) ≤ sizeA (bs.take k')
  | _, _, _, 0, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | b :: bs, 0, _, _ + 1, _ => by
      simp only [List.take_zero, List.take_succ_cons, sizeA, List.getD_cons_zero]; omega
  | b :: bs, k + 1, h, k' + 1, hk => by
      simp only [List.take_succ_cons, sizeA, List.getD_cons_succ]
      have := sizeA_take_le bs k (by simp only [List.length_cons] at h; omega) k' (by omega); omega

/-- Two arms of one context, the first not empty, are one. -/
theorem armAt_inj {q k k' : ℕ} {arms : List (List Stmt)} (hk : k < arms.length) (hk' : k' < arms.length)
    (ha : armAt q arms k = armAt q arms k')
    (he : armAt q arms k + sizeL (arms.getD k []) = armAt q arms k' + sizeL (arms.getD k' []))
    (hne : 0 < sizeL (arms.getD k [])) : k = k' := by
  unfold armAt at ha he
  rcases lt_trichotomy k k' with h | h | h
  · have := sizeA_take_le arms k hk k' h; omega
  · exact h
  · have := sizeA_take_le arms k' hk' k h; omega

/-- The branch picking an arm of context `c` (the walk's shape of it, `Walked.arm`) picks it by
its kind and index. -/
theorem picks_of {σ : Val} {s : Stmt} {q kd k : ℕ} {c : Ctx}
    (hs : (∃ x z m, s = .ite x z m ∧ (kd = kindZero ∧ c = ⟨q + 1 + sizeL z, q, q + 1⟩ ∨
        kd = kindNonzero ∧ c = ⟨q + 1 + sizeL z + sizeL m, q, q + 1 + sizeL z⟩)) ∨
      (∃ x arms, s = .match_ x arms ∧ kd = kindArm ∧ k < arms.length ∧
        c = ⟨armAt q arms k + sizeL (arms.getD k []), q, armAt q arms k⟩))
    (ha : PickArm σ s q c) (hne : c.a < c.e) : Picks σ s kd k := by
  rcases hs with ⟨x, z, m, rfl, ⟨hk, hc⟩ | ⟨hk, hc⟩⟩ | ⟨x, arms, rfl, hk, hlt, hc⟩
  · rcases ha with ⟨x', z', m', he, ⟨h0, hc'⟩ | ⟨h0, hc'⟩⟩ | ⟨_, _, _, he, -⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Stmt.ite.inj he
      exact .inl ⟨hk, h0⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Stmt.ite.inj he
      rw [hc] at hc' hne; simp only [Ctx.mk.injEq] at hc' hne; omega
    · cases he
  · rcases ha with ⟨x', z', m', he, ⟨h0, hc'⟩ | ⟨h0, hc'⟩⟩ | ⟨_, _, _, he, -⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Stmt.ite.inj he
      rw [hc] at hc' hne; simp only [Ctx.mk.injEq] at hc' hne; omega
    · obtain ⟨rfl, rfl, rfl⟩ := Stmt.ite.inj he
      exact .inr ⟨hk, h0⟩
    · cases he
  · rcases ha with ⟨_, _, _, he, -⟩ | ⟨x', arms', k', he, hk', hx, hc'⟩
    · cases he
    · obtain ⟨rfl, rfl⟩ := Stmt.match_.inj he
      rw [hc] at hc' hne; simp only [Ctx.mk.injEq] at hc' hne
      obtain rfl := armAt_inj hlt hk' hc'.2.2 hc'.1 (by omega)
      exact ⟨hk, hx⟩

/-- The arms from the `j`-th run the first position of arm `k`, the first `σ x` selects, if it
is not empty. -/
theorem runsA_pick {σ : Val} {x : V} : ∀ (bs : List (List Stmt)) (j p k : ℕ), k < bs.length →
    (∀ i < k, σ x ≠ ofK (addressOfIndex (j + i))) → σ x = ofK (addressOfIndex (j + k)) →
    0 < sizeL (bs.getD k []) → RunsA σ x j p bs (p + sizeA (bs.take k))
  | [], _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | b :: bs, j, p, 0, _, _, hx, hne => by
      simp only [List.getD_cons_zero] at hne
      obtain ⟨s, ss, rfl⟩ : ∃ s ss, b = s :: ss := by
        cases b with
        | nil => simp [sizeL] at hne
        | cons s ss => exact ⟨s, ss, rfl⟩
      simp only [RunsA, List.take_zero, sizeA, Nat.add_zero]
      exact .inl ⟨by simpa using hx, .inl (runsS_self σ p s)⟩
  | b :: bs, j, p, k + 1, hk, hlt, hx, hne => by
      simp only [RunsA, List.take_succ_cons, sizeA]
      refine .inr ⟨by simpa using hlt 0 (by omega), ?_⟩
      have := runsA_pick bs (j + 1) (p + sizeL b) k (by simpa using hk)
        (fun i hi ↦ by rw [show j + 1 + i = j + (i + 1) by omega]; exact hlt _ (by omega))
        (by rw [hx]; congr 2; omega) (by simpa using hne)
      rwa [show p + sizeL b + sizeA (List.take k bs) = p + (sizeL b + sizeA (List.take k bs)) by omega] at this

/-! ## Taken blocks -/

section Taken

variable {X : SX} {body : List Stmt} {σ : Val}

theorem hiOf_eq (D : CD) (b : ℕ) : hiOf D b = (D.L.blk b).hi := by
  rw [hiOf, gv_eq, bits_fld]; rfl

theorem anc_iff {D : CD} {b B : ℕ} : anc D b B = true ↔ b < D.L.nb ∧ b ≤ B ∧ B < (D.L.blk b).hi := by
  simp only [anc, hiOf_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, and_assoc]

theorem arm_lt (L : Layout) (b : ℕ) : (L.blk b).arm < 4096 := Nat.mod_lt _ (by decide)

/-- An arm's first position is past its branch. -/
theorem Walked.arm_a (hW : Walked X body) {b : ℕ} (h0 : 0 < b) (hb : b < X.D.L.nb) :
    (X.D.L.blk b).br < (X.D.L.blk b).ctx.a := by
  obtain ⟨s, -, h⟩ := hW.arm b h0 hb
  rcases h with ⟨x, z, m, -, ⟨-, hc⟩ | ⟨-, hc⟩⟩ | ⟨x, arms, -, -, -, hc⟩ <;> rw [hc] <;> simp only [armAt] <;> omega

/-- A position top-level in an arm lies in the arm. -/
theorem Walked.at_in (hW : Walked X body) {b q : ℕ} {s : Stmt} (h0 : 0 < b) (hb : b < X.D.L.nb)
    (hq : AtL (bodyCtx (sizeL body)) 0 body q s (X.D.L.blk b).ctx) :
    (X.D.L.blk b).ctx.a ≤ q ∧ q < (X.D.L.blk b).ctx.e := by
  have := hW.arm_a h0 hb
  rcases atL_ctx hq with hc | hc
  · rw [hc] at this; simp [bodyCtx] at this
  · exact ⟨hc.2.2.1, hc.2.2.2.1⟩

/-- **A taken block's parent is taken.** -/
theorem Walked.taken_par (hW : Walked X body) {B : ℕ} (hB : Taken X.D.L σ body B) (h0 : 0 < B) :
    Taken X.D.L σ body (X.D.L.blk B).par := by
  obtain ⟨hb, hB0 | ⟨s, c, hs, hr, -⟩⟩ := hB
  · omega
  have hn := hW.nest B h0 hb
  refine ⟨by omega, ?_⟩
  rcases Nat.eq_zero_or_pos (X.D.L.blk B).par with hP | hP
  · exact .inl hP
  right
  obtain ⟨s', hs', -⟩ := hW.arm B h0 hb
  obtain ⟨rfl, rfl⟩ := atL_det hs hs'
  have hin := hW.at_in hP (by omega) hs'
  rcases runs_up hs' hr with hc | ⟨s0, c0, h1, hr1, ha⟩
  · have := hW.arm_a hP (by omega); rw [hc] at this; simp [bodyCtx] at this
  · obtain ⟨sP, hsP, hshape⟩ := hW.arm _ hP (by omega)
    obtain ⟨rfl, rfl⟩ := atL_det h1 hsP
    exact ⟨s0, _, hsP, hr1, picks_of hshape ha (by omega)⟩

/-- **The ancestors of a taken block are taken.** -/
theorem Taken.anc (hW : Walked X body) (hok : X.D.L.ok = true) {b B : ℕ} (ha : anc X.D b B = true)
    (hB : Taken X.D.L σ body B) : Taken X.D.L σ body b := by
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    obtain ⟨hb, h1, h2⟩ := anc_iff.1 ha
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact hB
    · have h0 : 0 < B := by omega
      have hp := Layout.anc_par hok hb hlt h2
      exact ih _ (hW.nest B h0 hB.1).1 (anc_iff.2 ⟨hb, hp.1, hp.2⟩) (hW.taken_par hB h0)

/-- A taken arm's first position runs, if the arm is not empty. -/
theorem Walked.taken_first (hW : Walked X body) {B : ℕ} (hB : Taken X.D.L σ body B) (h0 : 0 < B)
    (hne : (X.D.L.blk B).ctx.a < (X.D.L.blk B).ctx.e) : RunsL σ 0 body (X.D.L.blk B).ctx.a := by
  obtain ⟨hb, hB0 | ⟨s, c, hs, hr, hp⟩⟩ := hB
  · omega
  obtain ⟨s', hs', hshape⟩ := hW.arm B h0 hb
  obtain ⟨rfl, rfl⟩ := atL_det hs hs'
  refine runs_lift hs' hr ?_
  generalize hc : (X.D.L.blk B).ctx = c at hne hshape
  have hk := arm_lt X.D.L B
  generalize (X.D.L.blk B).arm = k at hk hp hshape
  generalize (X.D.L.blk B).kind = kd at hp hshape
  generalize (X.D.L.blk B).br = q at hp hshape ⊢
  rcases hshape with ⟨x, z, m, rfl, ⟨hk', rfl⟩ | ⟨hk', rfl⟩⟩ | ⟨x, arms, rfl, hk', hlt, rfl⟩
  · rcases hp with ⟨-, h0⟩ | ⟨h, -⟩
    · obtain ⟨t, ts, rfl⟩ : ∃ t ts, z = t :: ts := by
        cases z with
        | nil => simp [sizeL] at hne
        | cons t ts => exact ⟨t, ts, rfl⟩
      exact .inr (.inl ⟨h0, .inl (runsS_self σ _ t)⟩)
    · rw [hk'] at h; cases h
  · rcases hp with ⟨h, -⟩ | ⟨-, h0⟩
    · rw [hk'] at h; cases h
    · obtain ⟨t, ts, rfl⟩ : ∃ t ts, m = t :: ts := by
        cases m with
        | nil => simp [sizeL] at hne
        | cons t ts => exact ⟨t, ts, rfl⟩
      exact .inr (.inr ⟨h0, .inl (runsS_self σ _ t)⟩)
  · obtain ⟨-, hx⟩ := hp
    simp only at hne
    have := runsA_pick (σ := σ) (x := x) arms 0 (q + 1) k hlt
      (fun i hi h ↦ by
        rw [hx] at h
        have := gpow_injOn (Set.mem_Iio.2 (show k < 2 ^ 64 - 1 by omega))
          (Set.mem_Iio.2 (show 0 + i < 2 ^ 64 - 1 by omega)) (ofK_injective h)
        omega)
      (by simpa using hx) (by omega)
    exact .inr this

/-- **A taken block's top-level statements run**, on a path that returns only at its end. -/
theorem Taken.runs (hW : Walked X body) (hf : Fine body) {es : List Ev} {vs : List V}
    (hw : walk σ body = .ret es vs) {B : ℕ} (hB : Taken X.D.L σ body B) {q : ℕ} {s : Stmt}
    (hq : AtL (bodyCtx (sizeL body)) 0 body q s (X.D.L.blk B).ctx) : RunsL σ 0 body q := by
  rcases Nat.eq_zero_or_pos B with rfl | h0
  · rw [hW.root.1] at hq
    obtain ⟨s0, ss, rfl⟩ : ∃ s0 ss, body = s0 :: ss := by
      cases body with
      | nil => have := atL_range hq; simp [sizeL] at this
      | cons s0 ss => exact ⟨s0, ss, rfl⟩
    exact scope_body hf hw rfl hq (y := 0) (.inl (runsS_self σ 0 s0)) (.inl rfl)
  · have hin := hW.at_in h0 hB.1 hq
    exact scope_body hf hw rfl hq (hW.taken_first hB h0 (by omega)) (.inr ⟨le_rfl, by omega⟩)

end Taken

/-! ## The function's checks -/

theorem fine_of_lastOkS : ∀ {ss : List Stmt}, lastOkS ss = true → Fine ss
  | [], h => absurd h Bool.false_ne_true
  | [s], h => by
      cases s
      case ret vs => exact ⟨.inr ⟨⟨vs, rfl⟩, rfl⟩, trivial⟩
      all_goals exact absurd h (by rw [Bool.not_eq_true]; exact Bool.and_false _)
  | s :: t :: ts, h => by
      have h' : lastOkS (s :: t :: ts) = (Stmt.noRet s && lastOkS (t :: ts)) := by cases s <;> rfl
      rw [h', Bool.and_eq_true] at h
      exact ⟨.inl h.1, fine_of_lastOkS h.2⟩

theorem pinOk_spec {X : SX} (h : pinOk X = true) :
    (X.main = true ∨ X.D.fs = X.fs) ∧ X.D.entry = X.entry ∧ X.D.main = X.main := by
  simp only [pinOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.beq_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2⟩

theorem tabsOk_spec {X : SX} (h : tabsOk X = true) :
    ptBelow wStat X.D.stat X.fs = true ∧ statRun X X.fs 0 X.P.stat = true ∧
      selfRun X (X.cs.length + 1) 0 = true := by
  unfold tabsOk at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.2⟩

theorem tabsOk_fs {X : SX} (h : tabsOk X = true) : X.fs ≤ 65536 := by
  unfold tabsOk at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact h.1.1.1.1.1.1.1.1

theorem pcRec_eq (pc : BytecodeLevel.PC) : BytecodeLevel.PC.rec (motive := fun _ ↦ ℕ)
    (fun k0 k1 ↦ Nat.add (Nat.mul 4 (Nat.add k0 (Nat.mul (Nat.pow 2 64) k1))) 2) (fun e ↦ Nat.add (Nat.mul 4 e) 1) pc =
    pcCode pc := by
  cases pc <;> rfl

/-- **The fixed cells' table is `Plumb.stat`.** -/
theorem statRun_spec (X : SX) : ∀ (k o : ℕ) (ps : List (ℕ × BytecodeLevel.PC)), statRun X k o ps = true →
    ∀ o', o ≤ o' → o' < o + k → statC X.D o' = 0 ∨ ∃ p ∈ ps, p.1 = o' ∧ 2 ≤ o' ∧ statC X.D o' = pcCode p.2 ∧
      ∀ k0 k1, p.2 = .k k0 k1 → k0 < 2 ^ 64
  | 0, _, _, _, _, h1, h2 => absurd h2 (by omega)
  | k + 1, o, ps, h, o', h1, h2 => by
    have e : statRun X (k + 1) o ps = natSeq (statC X.D o) (fun s ↦
      List.rec (motive := fun _ ↦ Bool) (Nat.beq s 0 && statRun X k (Nat.add o 1) [])
        (fun p ps' _ ↦ bif Nat.beq p.1 o then
            Nat.beq s (bif Nat.ble 2 o then
              BytecodeLevel.PC.rec (motive := fun _ ↦ ℕ) (fun k0 k1 ↦ Nat.add (Nat.mul 4 (Nat.add k0 (Nat.mul (Nat.pow 2 64) k1))) 2)
                (fun e ↦ Nat.add (Nat.mul 4 e) 1) p.2 else 0) &&
              BytecodeLevel.PC.rec (motive := fun _ ↦ Bool) (fun k0 _ ↦ Nat.blt k0 18446744073709551616) (fun _ ↦ true) p.2 &&
              statRun X k (Nat.add o 1) ps'
          else Nat.beq s 0 && statRun X k (Nat.add o 1) (p :: ps')) ps) := rfl
    rw [e, natSeq_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · cases ps with
      | nil => simp only [Bool.and_eq_true] at h; exact .inl (beq_t h.1)
      | cons p ps' =>
        cases hp : Nat.beq p.1 o
        · simp only [hp, Bool.cond_false, Bool.and_eq_true] at h; exact .inl (beq_t h.1)
        · simp only [hp, Bool.cond_true, Bool.and_eq_true, pcRec_eq] at h
          cases h2 : Nat.ble 2 o
          · rw [h2, Bool.cond_false] at h; exact .inl (beq_t h.1.1)
          · rw [h2, Bool.cond_true] at h
            refine .inr ⟨p, List.mem_cons_self, beq_t hp, Nat.le_of_ble_eq_true h2, beq_t h.1.1, fun k0 k1 hk ↦ ?_⟩
            have h3 := h.1.2
            rw [hk] at h3
            exact Nat.blt_eq.mp h3
    · cases ps with
      | nil =>
        simp only [Bool.and_eq_true] at h
        rcases statRun_spec X k (o + 1) [] h.2 o' (by omega) (by omega) with h' | ⟨p, hp, -⟩
        · exact .inl h'
        · cases hp
      | cons p ps' =>
        cases hp : Nat.beq p.1 o
        · simp only [hp, Bool.cond_false, Bool.and_eq_true] at h
          exact statRun_spec X k (o + 1) _ h.2 o' (by omega) (by omega)
        · simp only [hp, Bool.cond_true, Bool.and_eq_true] at h
          rcases statRun_spec X k (o + 1) ps' h.2 o' (by omega) (by omega) with h' | ⟨q, hq, h'⟩
          · exact .inl h'
          · exact .inr ⟨q, List.mem_cons_of_mem _ hq, h'⟩

/-! ## The facts in force -/

section Force

variable {κ : ℕ} {L : MemoryImage κ} {j fp : ℕ} {σ : Val} {es : List Ev} {vs : List V} {kfps : List ℕ}
  {hdr : E × E} {X : SX} {B : ℕ}

theorem ev_in {body : List Stmt} {q : ℕ} {s : Stmt} {c : Ctx} {e : Ev}
    (hq : AtL (bodyCtx (sizeL body)) 0 body q s c) (hr : RunsL σ 0 body q) (hw : walk σ body = .ret es vs)
    (he : walk1 σ s ≠ .stuck → e ∈ (walk1 σ s).evs) : e ∈ es := by
  have := ev_L hq hr (by rw [hw]; exact Out.noConfusion) he
  rw [hw] at this
  exact this

theorem force_pows : Data.powTree.Ok := PowTree.ok_of_okW Checked.powTree_ok

theorem force_hdr (hF : FrameHolds L j fp σ es vs kfps hdr) (hp : pinOk X = true) (hm : X.main = (j == 1)) :
    ∀ o, o ≤ 1 → ∃ v, rd L fp o = some v ∧ (X.D.main = false → IsInK v) :=
  hdr_of_frame hF fun h e ↦ by rw [(pinOk_spec hp).2.2, hm, e] at h; cases h

theorem force_stat (hF : FrameHolds L j fp σ es vs kfps hdr) (ht : tabsOk X = true) (hP : X.P = plumbOf j)
    (hfs : X.fs = fsN j) : ∀ o, StatHolds L fp o (statC X.D o) := by
  obtain ⟨hb, hr, -⟩ := tabsOk_spec ht
  refine stat_of_frame hF fun o ↦ ?_
  rcases Nat.lt_or_ge o X.fs with ho | ho
  · rcases statRun_spec X _ 0 _ hr o (Nat.zero_le _) (by omega) with h | ⟨p, hp, h1, h2, h3, hk⟩
    · exact .inl h
    · rw [hP] at hp; exact .inr ⟨p, hp, h1, h2, hfs ▸ ho, h3, hk⟩
  · exact .inl (ptBelow_sound hb ho)

/-- **An atom in scope holds.** -/
theorem force_atom (hW : Walked X (coreOf j).body) (hok : X.D.L.ok = true) (hl : lastOkS (coreOf j).body = true)
    (hw : walk σ (coreOf j).body = .ret es vs) (hev : ∀ e ∈ es, e.Holds L.read σ)
    (hF : FrameHolds L j fp σ es vs kfps hdr) (hv : vcOk X.vc (certOf j).locs = true)
    (hfs : X.fs = fsN j) (hnx : X.nx = nxOf j) (hB : Taken X.D.L σ (coreOf j).body B) (a : ℕ) :
    AtomHolds L fp X.D (atomIn X.D B a) := by
  have k0 : kind 0 = 0 := by simp [kind, bits_eq]
  unfold atomIn
  cases hA : anc X.D (bits (atomRow X.D a) 104 16) B
  · exact atomHolds_zero k0
  rw [Bool.cond_true]
  by_cases h0 : kind (atomRow X.D a) = 0
  · exact atomHolds_zero h0
  have hr0 : atomRow X.D a ≠ 0 := fun h ↦ h0 (by rw [h, k0])
  obtain ⟨a', c, hq⟩ := hW.row a hr0
  obtain ⟨st, -, hc, -, -, hstep⟩ := hW.pos a _ c hq
  rcases hstep with ⟨a'', he, st', hs⟩ | ⟨hn, -⟩
  · cases he
    have hblk : bits (atomRow X.D a) 104 16 = st.B := by
      unfold atomStep at hs
      cases hc1 : (Nat.beq (atomRow X.D a) 0 || Nat.beq (bits (atomRow X.D a) 104 16) st.B)
      · rw [hc1, Bool.cond_false] at hs; cases hs
      · simp only [Bool.or_eq_true] at hc1
        rcases hc1 with h | h
        · exact absurd (beq_t h) hr0
        · exact beq_t h
    rw [hblk] at hA
    have hT := Taken.anc hW hok hA hB
    have hq' := hq
    rw [← hc] at hq'
    have hin := ev_in hq' (Taken.runs hW (fine_of_lastOkS hl) hw hT hq') hw (e := .atom a')
      fun _ ↦ List.mem_singleton_self _
    obtain ⟨hrec, hfr⟩ := atomRow_cells hv (hW.rows a a' c hq) h0
    exact atomHolds_of hrec (BytecodeLevel.locC_holds hF (locAll_ok j) hev hin (by rwa [hfs, hnx] at hfr))
  · exact absurd rfl (hn a')

end Force

end

end LeanVM.Guest.BytecodeLevel.CompletenessCerts
