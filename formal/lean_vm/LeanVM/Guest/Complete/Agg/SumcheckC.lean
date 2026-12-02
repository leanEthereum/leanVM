module

public import LeanVM.Guest.B1.Sumcheck.Batch
public import LeanVM.Guest.B1.VsC.RoundsC1
public import LeanVM.Guest.B1.VsC.RoundsLastC
public import LeanVM.Guest.B1.Main.Aggregate
public import LeanVM.Guest.B1.VsC.RoundsLastA1
import LeanVM.Guest.CoreRef

/-!
# `batch_sumcheck__L25` completes

Each round of the batching sumcheck inlines `grind_check` at `ROUND2_GRIND_BITS = 1` bit, whose
hints hold only when the round's proof of work passes. On a memory holding the rounds' words at
`msgs`, the honest challenges at `point` and the window tables at `tabs`, and on which every round's
proof of work passes (`bsOk`), the body's forward evaluation (`fwdVal`) with the windows of round
`r`'s grind word (`bsWord`, `winOracle`) holds every atom, its hints exact (`bsRound_complete`, a
round; `bs_complete`, the function), on a memory defined on its first `2^11` words (the windows'
range checks). Its loads are the rounds' words, the challenges' stores and `grind_check`'s reads of
the window table (`bs_loads`).
-/

namespace LeanVM.Guest.Complete.Agg

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1 LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Link LeanVM.Guest.B1.VsC

@[expose] public section

/-! ## A round -/

/-- A round's grind word: lane `1` of the nonce's permutation, from the sponge before the round and
its three words. -/
noncomputable def bsWord (s : Fs) (g : E × E × E) : E :=
  cellsOfState (((s.absorb g.1 dsObserve).absorb g.2.1 dsObserve).nonceState g.2.2) false ⟨1, by norm_num⟩

/-- **The atoms of a round needing a side condition**: a read of its words, the store of its
challenge, a product, or an atom of the inlined `grind_check`. -/
theorem bsRoundT_side {r : ℕ} {a : Atom} (ha : Stmt.atom a ∈ bsRoundT r) (hn : needsSide a = true ∨ ∃ h, a = .hint h) :
    (∃ d i, a = .load d (.n 5) (3 * r + i) ∧ i < 3) ∨ a = .load (.n (bsO r + 11)) (.n 7) r ∨
      (∃ d x y, a = .mul d x y) ∨ Stmt.atom a ∈ gcInlineT 1 (bsO r + 24) (.n (bsO r + 12)) (.n 8) := by
  unfold bsRoundT at ha
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with ((h | h | h | h | h | h | h | h | h | h | h | h) | h) |
      (h | h | h | h | h | h | h | h)
  all_goals first
    | exact Or.inr (Or.inr (Or.inr h))
    | (subst h; exact Or.inl ⟨_, 0, rfl, by norm_num⟩)
    | (subst h; exact Or.inl ⟨_, 1, rfl, by norm_num⟩)
    | (subst h; exact Or.inl ⟨_, 2, rfl, by norm_num⟩)
    | (subst h; exact Or.inr (Or.inl rfl))
    | (subst h; exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩)))
    | (subst h; simp [needsSide] at hn)

/-- **A round of the batching sumcheck holds on its forward valuation**, from the round's three
words at `msgs` and its challenge at `point`, its proof of work passing on the sponge before it, the
windows' oracle the honest one; its hints are exact, and `grind_check`'s table reads are table
words. -/
theorem bsRound_complete {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {r : ℕ}
    (hG : ∀ a, Stmt.atom a ∈ bsRoundT r → Good rd S w σ a)
    (hmf : ∀ d x y, Stmt.atom (.mul d x y) ∈ bsRoundT r → x.idx < d.idx ∧ y.idx < d.idx)
    (hS5 : ∀ d i, Atom.load d (.n 5) i ∉ S)
    {s : Fs} (hp : s.pend = []) (hc : (bsCap r).map (σ ∘ .n) = s.cap) {g : E × E × E}
    (h0 : LoadHolds rd (σ (.n 5)) (3 * r) g.1) (h1 : LoadHolds rd (σ (.n 5)) (3 * r + 1) g.2.1)
    (h2 : LoadHolds rd (σ (.n 5)) (3 * r + 2) g.2.2)
    (hok : ((s.absorb g.1 dsObserve).absorb g.2.1 dsObserve).GrindOk (grindingBits 2) g.2.2)
    (hy : LoadHolds rd (σ (.n 7)) r
      (((s.absorb g.1 dsObserve).absorb g.2.1 dsObserve).grindSqueeze (grindingBits 2) g.2.2).1)
    (hSg : ∀ a ∈ S, loadInto (bsO r + 24) (bsO r + 24 + (gcLen 1 - 2)) a = false)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (σ (.n 8)))
    (hwin : ∀ j ≤ gcW 1, w (bsO r + 24 + j) = gcWin 1 (bsWord s g) j) :
    (∀ a, Stmt.atom a ∈ bsRoundT r → a.Holds rd σ ∧ ∀ rd', a.Exact rd' σ) ∧
      ∀ p ∈ gcPtrs 1 (bsO r + 24), ∃ e < 2 ^ 11, σ p = σ (.n 8) * gen ^ e := by
  obtain ⟨g1, gi, n⟩ := g
  simp only at h0 h1 h2 hok hy hwin
  have hb1 : (1 : ℕ) ∈ grindBitsDeployed := by decide
  have hg2 : grindingBits 2 = 1 := by decide
  rw [hg2] at hok hy
  -- one atom at a time, given its side condition
  have one : ∀ a, Stmt.atom a ∈ bsRoundT r → (needsSide a = true → a.Holds rd σ ∨ Side rd S σ a) →
      a.Holds rd σ := fun a ha hs ↦
    atoms_holds (atoms := [a]) (S := S) (w := w)
      (fun c hc => by rw [List.mem_singleton.mp hc]; exact hG a ha)
      (fun c hc hn => by rw [List.mem_singleton.mp hc] at hn ⊢; exact hs hn) a List.mem_cons_self
  have noSide : ∀ a, Stmt.atom a ∈ bsRoundT r → needsSide a = false → a.Holds rd σ := fun a ha hn ↦
    one a ha fun h ↦ absurd h (by simp [hn])
  have rd5 : ∀ d i, i < 3 → ∀ x, LoadHolds rd (σ (.n 5)) (3 * r + i) x →
      Stmt.atom (.load d (.n 5) (3 * r + i)) ∈ bsRoundT r → σ d = x ∧ LoadHolds rd (σ (.n 5)) (3 * r + i) (σ d) :=
    fun d i _ x hx ha ↦ by
      have e := good_load_eq hx (hG _ ha) (hS5 d _)
      exact ⟨e, e ▸ hx⟩
  -- the round's words
  obtain ⟨e0, -⟩ := rd5 (.n (bsO r)) 0 (by norm_num) g1 (by simpa using h0) (by simp [bsRoundT])
  obtain ⟨e3, -⟩ := rd5 (.n (bsO r + 3)) 1 (by norm_num) gi h1 (by simp [bsRoundT])
  obtain ⟨e6, -⟩ := rd5 (.n (bsO r + 6)) 2 (by norm_num) n h2 (by simp [bsRoundT])
  -- the atoms before the grind
  have hpre : ∀ a, Stmt.atom a ∈ bsRoundT r → a ≠ .load (.n (bsO r + 11)) (.n 7) r →
      Stmt.atom a ∉ gcInlineT 1 (bsO r + 24) (.n (bsO r + 12)) (.n 8) → a.Holds rd σ := by
    intro a ha hne hng
    refine one a ha fun hn ↦ ?_
    rcases bsRoundT_side ha (Or.inl hn) with ⟨d, i, rfl, hi⟩ | h | ⟨d, x, y, rfl⟩ | h
    · refine Or.inr ?_
      simp only [Side, hS5 d _, ↓reduceIte]
      interval_cases i
      · simp only [Nat.add_zero]; exact ⟨h0.1, by rw [h0.2]; rfl⟩
      · exact ⟨h1.1, by rw [h1.2]; rfl⟩
      · exact ⟨h2.1, by rw [h2.2]; rfl⟩
    · exact absurd h hne
    · simp [needsSide, hmf d x y ha] at hn
    · exact absurd h hng
  -- the permutation, its word
  set s1 := (s.absorb g1 dsObserve).absorb gi dsObserve with hs1d
  have hs1 : s1 = ⟨s.cap, [(g1, dsObserve), (gi, dsObserve)]⟩ := by
    obtain ⟨cp, pd⟩ := s
    simp only at hp
    subst hp
    simp [hs1d, Fs.absorb, rateScalars]
  have hT : s1.absorb n dsPowNonce = ⟨s.cap, [(g1, dsObserve), (gi, dsObserve), (n, dsPowNonce)]⟩ := by
    rw [hs1]; simp [Fs.absorb, rateScalars]
  have pa : ∀ a ∈ [Atom.copy (.n (bsO r + 1)) (.n (bsO r)), .const (.n (bsO r + 2)) (word 0 1),
      .copy (.n (bsO r + 4)) (.n (bsO r + 3)), .const (.n (bsO r + 5)) (word 0 1),
      .copy (.n (bsO r + 7)) (.n (bsO r + 6)), .const (.n (bsO r + 8)) (word 0 4),
      .const (.n (bsO r + 9)) (word 0 0), .const (.n (bsO r + 10)) (word 0 0),
      .keccak ([bsO r + 1, bsO r + 2, bsO r + 4, bsO r + 5, bsO r + 7, bsO r + 8, bsO r + 9,
        bsO r + 10].map V.n ++ (bsCap r).map V.n) ((List.range 13).map fun j ↦ .n (bsO r + 11 + j)) false false],
      a.Holds rd σ := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact noSide _ (by simp [bsRoundT]) rfl
  have a1 := pa (.copy (.n (bsO r + 1)) (.n (bsO r))) (by simp)
  have a2 := pa (.const (.n (bsO r + 2)) (word 0 1)) (by simp)
  have a4 := pa (.copy (.n (bsO r + 4)) (.n (bsO r + 3))) (by simp)
  have a5 := pa (.const (.n (bsO r + 5)) (word 0 1)) (by simp)
  have a7 := pa (.copy (.n (bsO r + 7)) (.n (bsO r + 6))) (by simp)
  have a8 := pa (.const (.n (bsO r + 8)) (word 0 4)) (by simp)
  have a9 := pa (.const (.n (bsO r + 9)) (word 0 0)) (by simp)
  have a10 := pa (.const (.n (bsO r + 10)) (word 0 0)) (by simp)
  have ak := pa (.keccak ([bsO r + 1, bsO r + 2, bsO r + 4, bsO r + 5, bsO r + 7, bsO r + 8, bsO r + 9,
        bsO r + 10].map V.n ++ (bsCap r).map V.n) ((List.range 13).map fun j ↦ .n (bsO r + 11 + j)) false false)
    (by simp)
  simp only [Atom.Holds] at a1 a2 a4 a5 a7 a8 a9 a10
  rw [word_zero] at a9 a10
  have hck := keccakA_fs (s := s1.absorb n dsPowNonce) ak (by rw [hT]; simp) (by
    rw [hT, ← hc]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, a1, a2, a4, a5, a7, a8, a9, a10,
      e0, e3, e6]
    rfl)
  have ho := outs_cells_of hck
  have hns : (s1.absorb n dsPowNonce).perm = s1.nonceState n := rfl
  rw [hns] at ho
  have h12 : σ (.n (bsO r + 12)) = bsWord s (g1, gi, n) := ho 1 (by norm_num)
  have hy11 : σ (.n (bsO r + 11)) = (s1.grindSqueeze 1 n).1 := by
    rw [Fs.grindSqueeze_pos s1 one_ne_zero n, show σ (.n (bsO r + 11)) = _ from ho 0 (by norm_num),
      Keccak.challengeOf_cells]
    rfl
  -- the grind
  have hpow : ((σ (.n (bsO r + 12))).limb 0).lane.toNat % 2 ^ 1 = 0 := by
    rw [h12, bsWord]; exact (grindOk_iff one_ne_zero n).mp hok
  have hgi : ∀ st ∈ gcInlineT 1 (bsO r + 24) (.n (bsO r + 12)) (.n 8), GoodS rd S w σ st := by
    intro st hst
    obtain ⟨a, rfl⟩ := gcInlineT_atoms 1 (bsO r + 24) _ _ st hst
    exact hG a (by unfold bsRoundT; exact List.mem_append_left _ (List.mem_append_right _ hst))
  have hvals := gcInlineO_vals_of_shape (off := 0) (gcShape_of_mem hb1) (o := bsO r + 24)
    (w := .n (bsO r + 12)) (tabs := .n 8)
    (by show bsO r + 12 < bsO r + 24; omega) (by show 8 < bsO r + 24; unfold bsO; omega)
    hgi hSg hrc (by rwa [pow_zero, mul_one]) (fun j hj => by rw [hwin j hj, h12])
  have hgH : Stmt.HoldsList (fun _ _ _ => True) rd σ
      (gcInlineT 1 (bsO r + 24) (.n (bsO r + 12)) (.n 8)) True (fun _ => True) :=
    gcInline_complete_of hrc hb1 ht hpow hvals trivial
  have hgA := ((holdsList_atoms (gcInlineT_atoms _ _ _ _) _ _).mp hgH).1
  -- every atom
  have hA : ∀ a, Stmt.atom a ∈ bsRoundT r → a.Holds rd σ := by
    intro a ha
    by_cases hg : Stmt.atom a ∈ gcInlineT 1 (bsO r + 24) (.n (bsO r + 12)) (.n 8)
    · exact hgA a hg
    by_cases hl : a = .load (.n (bsO r + 11)) (.n 7) r
    · subst hl
      refine one _ ha fun _ ↦ Or.inl ?_
      show LoadHolds rd (σ (.n 7)) r (σ (.n (bsO r + 11)))
      rw [hy11]; exact hy
    · exact hpre a ha hl hg
  have hEx : ∀ a, Stmt.atom a ∈ bsRoundT r → ∀ rd', a.Exact rd' σ := by
    intro a ha rd'
    cases a with
    | hint h =>
      rcases bsRoundT_side ha (Or.inr ⟨h, rfl⟩) with ⟨_, _, h', _⟩ | h' | ⟨_, _, _, h'⟩ | hg
      · cases h'
      · cases h'
      · cases h'
      · obtain ⟨a', e, hx⟩ := gcInline_exact_of_shape (gcShape_of_mem hb1).1 hvals _ hg
        cases e
        exact hx rd'
    | _ => trivial
  exact ⟨fun a ha => ⟨hA a ha, hEx a ha⟩, gcPtrs_of_vals (gcShape_of_mem hb1) hvals⟩

/-! ## The rounds' run, round by round -/

/-- `bsRun` one round further. -/
theorem bsRun_snoc : ∀ (l : List (E × E × E)) (g : E × E × E) (c : E) (s : Fs),
    bsRun (l ++ [g]) c s =
      ((((bsRun l c s).1.1 ++ [((((bsRun l c s).2.absorb g.1 dsObserve).absorb g.2.1 dsObserve).grindSqueeze
          (grindingBits 2) g.2.2).1]),
        (g.2.1 * ((((bsRun l c s).2.absorb g.1 dsObserve).absorb g.2.1 dsObserve).grindSqueeze
            (grindingBits 2) g.2.2).1 + (((bsRun l c s).1.2 + g.1) + g.1 + g.2.1)) *
          ((((bsRun l c s).2.absorb g.1 dsObserve).absorb g.2.1 dsObserve).grindSqueeze
            (grindingBits 2) g.2.2).1 + ((bsRun l c s).1.2 + g.1)),
        ((((bsRun l c s).2.absorb g.1 dsObserve).absorb g.2.1 dsObserve).grindSqueeze
          (grindingBits 2) g.2.2).2)
  | [], _, _, _ => rfl
  | (g1, gi, n) :: l, g, c, s => by
    simp only [List.cons_append, bsRun]
    rw [bsRun_snoc l g]

/-- Round `r`'s proof of work, from `bsOk`. -/
theorem bsOk_at : ∀ (l : List (E × E × E)) (c : E) (s : Fs), bsOk l c s → ∀ r (hr : r < l.length),
    (((bsRun (l.take r) c s).2.absorb l[r].1 dsObserve).absorb l[r].2.1 dsObserve).GrindOk (grindingBits 2) l[r].2.2
  | [], _, _, _, r, hr => absurd hr (by simp)
  | (g1, gi, n) :: l, c, s, ⟨h0, h⟩, 0, _ => h0
  | (g1, gi, n) :: l, c, s, ⟨_, h⟩, r + 1, hr => by
    simpa [bsRun] using bsOk_at l _ _ h r (by simpa using hr)

/-- Round `r`'s challenge, the `r`-th of `bsRun`'s. -/
theorem bsRun_challenge : ∀ (l : List (E × E × E)) (c : E) (s : Fs) (r : ℕ) (hr : r < l.length),
    (bsRun l c s).1.1[r]'(by rw [Main.bsRun_len]; exact hr) =
      ((((bsRun (l.take r) c s).2.absorb l[r].1 dsObserve).absorb l[r].2.1 dsObserve).grindSqueeze
        (grindingBits 2) l[r].2.2).1
  | [], _, _, r, hr => absurd hr (by simp)
  | (g1, gi, n) :: l, c, s, 0, _ => by simp [bsRun]
  | (g1, gi, n) :: l, c, s, r + 1, hr => by
    simpa [bsRun] using bsRun_challenge l _ _ r (by simpa using hr)

/-- The rounds the memory holds at `msgs`. -/
noncomputable def bsMemRounds (rd : Reader) (msgs : E) : List (E × E × E) :=
  (List.range 25).map fun r ↦ (rdAt rd msgs (3 * r), rdAt rd msgs (3 * r + 1), rdAt rd msgs (3 * r + 2))

theorem bsMemRounds_eq {rd : Reader} {msgs : E} {rounds : List (E × E × E)} (hl : rounds.length = 25)
    (h : ReadsAt rd msgs (rounds.flatMap fun g ↦ [g.1, g.2.1, g.2.2])) : rounds = bsMemRounds rd msgs := by
  have hlen : (rounds.flatMap fun g ↦ [g.1, g.2.1, g.2.2]).length = 75 := by
    simp [List.length_flatMap, hl]
  refine List.ext_getElem (by simp [hl, bsMemRounds]) fun k h1 h2 ↦ ?_
  obtain ⟨e0, e1, e2⟩ := Main.triples_getD rounds k
  have l0 := h (3 * k) (by omega)
  have l1 := h (3 * k + 1) (by omega)
  have l2 := h (3 * k + 2) (by omega)
  rw [← List.getD_eq_getElem _ 0, e0] at l0
  rw [← List.getD_eq_getElem _ 0, e1] at l1
  rw [← List.getD_eq_getElem _ 0, e2] at l2
  simp only [bsMemRounds, List.getElem_map, List.getElem_range]
  rw [rdAt_of_loadHolds l0, rdAt_of_loadHolds l1, rdAt_of_loadHolds l2, List.getD_eq_getElem _ _ h1]

/-- The rounds' grind words' oracle: round `r`'s windows at `bsO r + 24`, of its word on the sponge
the rounds before it leave. -/
noncomputable def bsPs (rd : Reader) (msgs running : E) (cap : List E) : List (ℕ × E) :=
  (List.range 25).map fun r ↦ (bsO r + 24,
    bsWord (bsRun ((bsMemRounds rd msgs).take r) running ⟨cap, []⟩).2 ((bsMemRounds rd msgs).getD r 0))

/-- What the kernel checks of `batch_sumcheck`'s body: its forward shape, its products forward, no
witness hint, its stores through `point` only, none into a grind's values. -/
def bsChecks : Bool :=
  (chk 9 (bsBody 25)).isSome && (atomsOf (bsAtoms 25)).all (fun a => mulFwdB a && VsC.atomQuiet a) &&
    (storesOf 9 (bsBody 25)).all (fun a => match a with | .load _ p _ => decide (p = .n 7) | _ => false) &&
    (storesOf 9 (bsBody 25)).all (fun a => (List.range 25).all fun r =>
      !loadInto (bsO r + 24) (bsO r + 24 + (gcLen 1 - 2)) a) &&
    decide (((List.range 25).map fun r ↦ bsO r + 24).Pairwise (fun x y => x + gcW 1 < y))

set_option maxRecDepth 100000 in
theorem bs_checks : bsChecks = true := by decide +kernel

theorem find_bsC : coreProgram.find? "batch_sumcheck__L25" = some fn% «batch_sumcheck__L25» :=
  coreProgram_find?_at (j := idx% «batch_sumcheck__L25») rfl

/-- **`batch_sumcheck__L25`'s forward evaluation** where its meaning holds with the window tables at
`tabs`, on a memory defined on its first `2^11` words at least: its parameters and returns, every
atom holding and exact, and its loads the rounds' words, the challenges' stores and the window
table's words. -/
theorem bs_facts {kd : ℕ} (hkd : 11 ≤ kd) {f : Fn}
    (hparams : f.params = [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8])
    {f0 f1 f2 f3 f4 msgs running point tabs : E} {rets : List E} (rd : Reader) (hlow : LowDef kd rd)
    (hP : MeaningBatchSumcheck 25 rd [f0, f1, f2, f3, f4, msgs, running, point, tabs] rets ∧ WinTabs rd tabs) :
    f.params.map (fwdVal rd (winOracle 1 (bsPs rd msgs running [f0, f1, f2, f3, f4]))
        [f0, f1, f2, f3, f4, msgs, running, point, tabs] (bsBody 25)) = [f0, f1, f2, f3, f4, msgs, running, point, tabs] ∧
      ((List.range 6).map fun j ↦ V.n (bsO 25 + j)).map (fwdVal rd (winOracle 1 (bsPs rd msgs running [f0, f1, f2, f3, f4]))
        [f0, f1, f2, f3, f4, msgs, running, point, tabs] (bsBody 25)) = rets ∧
      (∀ a, Stmt.atom a ∈ bsAtoms 25 → a.Holds rd (fwdVal rd (winOracle 1 (bsPs rd msgs running [f0, f1, f2, f3, f4]))
          [f0, f1, f2, f3, f4, msgs, running, point, tabs] (bsBody 25)) ∧
        a.Exact rd (fwdVal rd (winOracle 1 (bsPs rd msgs running [f0, f1, f2, f3, f4]))
          [f0, f1, f2, f3, f4, msgs, running, point, tabs] (bsBody 25))) ∧
      ∀ d p off, Atom.load d p off ∈ atomsOf (bsAtoms 25) → (p = .n 5 ∧ off < 75) ∨ (p = .n 7 ∧ off < 25) ∨
        (off = 0 ∧ ∃ e < 2 ^ 11, fwdVal rd (winOracle 1 (bsPs rd msgs running [f0, f1, f2, f3, f4]))
          [f0, f1, f2, f3, f4, msgs, running, point, tabs] (bsBody 25) p = tabs * gen ^ e) := by
    have hck := bs_checks
    simp only [bsChecks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hck
    obtain ⟨⟨⟨⟨hc, hat⟩, hst⟩, hsg⟩, hog⟩ := hck
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp hc
    replace hc : chk [f0, f1, f2, f3, f4, msgs, running, point, tabs].length (bsBody 25) = some c' := hc
    let cap0 : List E := [f0, f1, f2, f3, f4]
    simp only [MeaningBatchSumcheck] at hP
    obtain ⟨⟨rounds, hrl, hrd, hpt, hrets, hokW⟩, hwt⟩ := hP
    have hok := hokW hwt
    have hrm := bsMemRounds_eq hrl hrd
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = fwdVal rd (winOracle 1 (bsPs rd msgs running cap0))
      [f0, f1, f2, f3, f4, msgs, running, point, tabs] (bsBody 25) := ⟨_, rfl⟩
    rw [← hσ]
    have G : ∀ a, Stmt.atom a ∈ (bsBody 25) →
        Good rd (storesOf 9 (bsBody 25)) (winOracle 1 (bsPs rd msgs running cap0)) σ a :=
      fun a ha ↦ by rw [hσ]; exact fwd_good hc a ha
    have par : ∀ i (hi : i < 9), σ (.n i) = [f0, f1, f2, f3, f4, msgs, running, point, tabs].getD i 0 :=
      fun i hi ↦ by rw [hσ]; exact fwd_param hc (by simpa using hi)
    have hmem : ∀ a, Stmt.atom a ∈ bsAtoms 25 → Stmt.atom a ∈ (bsBody 25) := fun a ha ↦
      List.mem_append_left _ ha
    have p5 : σ (.n 5) = msgs := par 5 (by norm_num)
    have p7 : σ (.n 7) = point := par 7 (by norm_num)
    have hS : ∀ d p off, Atom.load d p off ∈ storesOf 9 (bsBody 25) → p = .n 7 := by
      intro d p off h
      simpa using hst _ h
    -- the head copies and the starting sponge
    have hcopy : ∀ j < 5, σ (.n (9 + j)) = σ (.n j) := fun j hj ↦
      G (.copy (.n (9 + j)) (.n j)) (hmem _ (by
        unfold bsAtoms
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))))
    have hmA : ∀ r < 25, ∀ a, Stmt.atom a ∈ bsRoundT r → Stmt.atom a ∈ bsAtoms 25 :=
      fun r hr a ha ↦ by
        unfold bsAtoms
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩, ha⟩)))
    have hmR : ∀ r < 25, ∀ a, Stmt.atom a ∈ bsRoundT r → Stmt.atom a ∈ (bsBody 25) :=
      fun r hr a ha ↦ hmem a (hmA r hr a ha)
    have hrc := hrc_of_lowDef hlow hkd
    have hwt8 : WinTabs rd (σ (.n 8)) := by rw [par 8 (by norm_num)]; exact hwt
    -- the rounds, by induction
    have R : ∀ r ≤ 25, (∀ j < r, (∀ a, Stmt.atom a ∈ bsRoundT j → a.Holds rd σ ∧ ∀ rd', a.Exact rd' σ) ∧
          ∀ p ∈ gcPtrs 1 (bsO j + 24), ∃ e < 2 ^ 11, σ p = σ (.n 8) * gen ^ e) ∧
        (bsCap r).map (σ ∘ .n) = (bsRun (rounds.take r) running ⟨cap0, []⟩).2.cap ∧
        (bsRun (rounds.take r) running ⟨cap0, []⟩).2.pend = [] ∧
        σ (.n (bsCl r)) = (bsRun (rounds.take r) running ⟨cap0, []⟩).1.2 := by
      intro r hr
      induction r with
      | zero =>
        refine ⟨fun j hj ↦ absurd hj (by omega), ?_, rfl, ?_⟩
        · simp only [bsCap, ↓reduceIte, List.map_cons, List.map_nil, Function.comp_apply, List.take_zero,
            bsRun]
          rw [hcopy 0 (by norm_num), hcopy 1 (by norm_num), hcopy 2 (by norm_num), hcopy 3 (by norm_num),
            hcopy 4 (by norm_num), par 0 (by norm_num), par 1 (by norm_num), par 2 (by norm_num),
            par 3 (by norm_num), par 4 (by norm_num)]
          rfl
        · simp only [bsCl, ↓reduceIte, List.take_zero, bsRun]
          rw [par 6 (by norm_num)]; rfl
      | succ r ih =>
        obtain ⟨hA, hcap, hpend, hcl⟩ := ih (by omega)
        have hr' : r < rounds.length := by omega
        set st := bsRun (rounds.take r) running ⟨cap0, []⟩ with hstd
        have h0 := hrd (3 * r) (by simp [List.length_flatMap, hrl]; omega)
        have h1 := hrd (3 * r + 1) (by simp [List.length_flatMap, hrl]; omega)
        have h2 := hrd (3 * r + 2) (by simp [List.length_flatMap, hrl]; omega)
        obtain ⟨e0, e1, e2⟩ := Main.triples_getD rounds r
        rw [← List.getD_eq_getElem _ 0, e0, List.getD_eq_getElem _ _ hr'] at h0
        rw [← List.getD_eq_getElem _ 0, e1, List.getD_eq_getElem _ _ hr'] at h1
        rw [← List.getD_eq_getElem _ 0, e2, List.getD_eq_getElem _ _ hr'] at h2
        rw [← p5] at h0 h1 h2
        have hy := hpt r (by rw [Main.bsRun_len]; exact hr')
        rw [bsRun_challenge rounds running _ r hr', ← p7] at hy
        have hokr := bsOk_at rounds running _ hok r hr'
        have hwin : ∀ j ≤ gcW 1, winOracle 1 (bsPs rd msgs running cap0) (bsO r + 24 + j) =
            gcWin 1 (bsWord st.2 rounds[r]) j := by
          intro j hj
          have hps : ((bsPs rd msgs running cap0).map Prod.fst).Pairwise (fun x y => x + gcW 1 < y) := by
            simpa [bsPs, List.map_map, Function.comp_def] using hog
          refine (winOracle_at hps (List.mem_map.mpr ⟨r, List.mem_range.mpr (by omega), rfl⟩) hj).trans ?_
          rw [← hrm, List.getD_eq_getElem _ _ hr']
        obtain ⟨hR, hptr⟩ := bsRound_complete (S := storesOf 9 (bsBody 25)) (r := r)
          (fun a ha ↦ G a (hmR r (by omega) a ha))
          (fun d x y ha ↦ by
            have := (hat _ (mem_atomsOf' (hmA r (by omega) _ ha))).1
            simpa [mulFwdB] using this)
          (fun d i h ↦ by have := hS _ _ _ h; simp at this) hpend hcap h0 h1 h2 hokr hy
          (fun a ha ↦ by simpa using hsg a ha r (List.mem_range.mpr (by omega))) hrc hwt8 hwin
        obtain ⟨-, -, -, -, hcap', hpend', hcl', hy', -⟩ := bsRound_sound (fun a ha ↦ (hR a ha).1) hpend hcap
        have e0' := good_load_eq h0 (G (.load (.n (bsO r)) (.n 5) (3 * r))
          (hmR r (by omega) _ (by simp [bsRoundT]))) (fun h ↦ by have := hS _ _ _ h; simp at this)
        have e3' := good_load_eq h1 (G (.load (.n (bsO r + 3)) (.n 5) (3 * r + 1))
          (hmR r (by omega) _ (by simp [bsRoundT]))) (fun h ↦ by have := hS _ _ _ h; simp at this)
        have e6' := good_load_eq h2 (G (.load (.n (bsO r + 6)) (.n 5) (3 * r + 2))
          (hmR r (by omega) _ (by simp [bsRoundT]))) (fun h ↦ by have := hS _ _ _ h; simp at this)
        rw [e0', e3', e6'] at hcap' hpend' hy'
        rw [e0', e3'] at hcl'
        rw [hcl] at hcl'
        have htake : rounds.take (r + 1) = rounds.take r ++ [rounds[r]] := List.take_succ_eq_append_getElem hr'
        refine ⟨fun j hj ↦ ?_, ?_, ?_, ?_⟩
        · rcases Nat.lt_or_ge j r with h | h
          · exact hA j h
          · obtain rfl : j = r := by omega
            exact ⟨hR, hptr⟩
        · rw [htake, bsRun_snoc]; exact hcap'
        · rw [htake, bsRun_snoc]; exact hpend'
        · rw [htake, bsRun_snoc, hcl', hy']
    obtain ⟨hA, hcap, -, hcl⟩ := R 25 le_rfl
    rw [List.take_of_length_le (by omega)] at hcap hcl
    have hf : ∀ j < 5, σ (.n (bsO 25 + j)) = σ (.n ((bsCap 25).getD j 0)) := fun j hj ↦
      G (.copy (.n (bsO 25 + j)) (.n ((bsCap 25).getD j 0))) (hmem _ (by
        unfold bsAtoms
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))
    have hf5 : σ (.n (bsO 25 + 5)) = σ (.n (bsCl 25)) :=
      G (.copy (.n (bsO 25 + 5)) (.n (bsCl 25))) (hmem _ (by unfold bsAtoms; simp))
    have p8 : σ (.n 8) = tabs := par 8 (by norm_num)
    refine ⟨?_, ?_, fun a ha ↦ ?_, fun d p off hm ↦ ?_⟩
    · rw [hparams]
      simp only [List.map_cons, List.map_nil]
      rw [par 0 (by norm_num), par 1 (by norm_num), par 2 (by norm_num), par 3 (by norm_num), par 4 (by norm_num),
        par 5 (by norm_num), par 6 (by norm_num), par 7 (by norm_num), par 8 (by norm_num)]
      rfl
    · rw [hrets, ← hcap, ← hcl]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil]
      rw [hf 0 (by norm_num), hf 1 (by norm_num), hf 2 (by norm_num), hf 3 (by norm_num), hf 4 (by norm_num), hf5]
      simp [bsCap, List.range_succ]
    · unfold bsAtoms at ha
      simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_range, List.mem_singleton] at ha
      rcases ha with ((⟨j, hj, he⟩ | ⟨_, ⟨r, hr, rfl⟩, hr'⟩) | ⟨j, hj, he⟩) | he
      · cases he
        exact ⟨hcopy j hj, trivial⟩
      · exact ⟨((hA r hr).1 a hr').1, ((hA r hr).1 a hr').2 rd⟩
      · cases he
        exact ⟨hf j hj, trivial⟩
      · cases he
        exact ⟨hf5, trivial⟩
    · have hm' := mem_of_mem_atomsOf hm
      unfold bsAtoms at hm'
      simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_range, List.mem_singleton] at hm'
      rcases hm' with ((⟨j, -, he⟩ | ⟨_, ⟨r, hr, rfl⟩, hr'⟩) | ⟨j, -, he⟩) | he
      · cases he
      · rcases bsRoundT_side hr' (Or.inl rfl) with ⟨d', i, he, hi⟩ | he | ⟨_, _, _, he⟩ | hg
        · obtain ⟨rfl, rfl, rfl⟩ := Atom.load.inj he
          exact Or.inl ⟨rfl, by omega⟩
        · obtain ⟨rfl, rfl, rfl⟩ := Atom.load.inj he
          exact Or.inr (Or.inl ⟨rfl, hr⟩)
        · cases he
        · obtain ⟨rfl, hp⟩ := gcInlineT_load (by decide) hg
          obtain ⟨e, he, hpe⟩ := (hA r hr).2 p hp
          exact Or.inr (Or.inr ⟨rfl, e, he, by rw [hpe, p8]⟩)
      · cases he
      · cases he

/-- **`batch_sumcheck__L25` completes** with no words of its own, where its meaning holds with the
window tables at `tabs` (so every round's proof of work passes), on a memory defined on its first
`2^11` words at least (the grinds' range checks). -/
theorem bs_complete_of {kd : ℕ} (hkd : 11 ≤ kd) {f : Fn}
    (hfind : coreProgram.find? "batch_sumcheck__L25" = some f) (hbody : f.body = bsBody 25)
    (hparams : f.params = [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8]) (args rets : List E) :
    CallCompletes0 kd "batch_sumcheck__L25" args rets
      (fun rd ↦ MeaningBatchSumcheck 25 rd args rets ∧ WinTabs rd (args.getD 8 0)) PostQuiet := by
  match args with
  | [f0, f1, f2, f3, f4, msgs, running, point, tabs] =>
    have hq : (atomsOf (bsAtoms 25)).all VsC.atomQuiet = true := by
      have hck := bs_checks
      simp only [bsChecks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hck
      exact List.all_eq_true.mpr fun a ha ↦ (hck.1.1.1.2 a ha).2
    refine callCompletes0_straightRd (fun rd => fwdVal rd (winOracle 1 (bsPs rd msgs running [f0, f1, f2, f3, f4]))
      [f0, f1, f2, f3, f4, msgs, running, point, tabs] (bsBody 25)) hfind hbody
      (bsAtoms_atoms 25) hq fun rd hlow hP => ?_
    obtain ⟨h1, h2, h3, -⟩ := bs_facts hkd hparams rd hlow hP
    exact ⟨h1, h2, h3⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    intro _ _ hP
    exact absurd hP.1 (by simp [MeaningBatchSumcheck])

/-- **`batch_sumcheck__L25` completes** with no words of its own, where its meaning holds with the
window tables at `tabs` (so every round's proof of work passes), on a memory defined on its first
`2^11` words at least (the grinds' range checks). -/
theorem bs_complete {kd : ℕ} (hkd : 11 ≤ kd) (args rets : List E) :
    CallCompletes0 kd "batch_sumcheck__L25" args rets
      (fun rd ↦ MeaningBatchSumcheck 25 rd args rets ∧ WinTabs rd (args.getD 8 0)) PostQuiet :=
  bs_complete_of hkd find_bsC batch_sumcheck_body rfl args rets

/-! ## Placed -/

set_option maxRecDepth 100000 in
theorem bs_leaf : ((retOf (bsBody 25)).isSome && (atomsOf (bsBody 25)).all leafAtomOk) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bs_noAlloc : (atomsOf (bsBody 25)).all (fun a => !atomAllocB a) = true := by decide +kernel

theorem bs_notLoop : coreProgram.loop "batch_sumcheck__L25" = false := by decide +kernel

/-- **`batch_sumcheck__L25` completes placed** at every frame, ending at its cursor, on a memory
defined on its first `2^11` words at least: its loads are the rounds' `75` words at `msgs`, its `25`
challenges' cells at `point` and the window table's `2^11` words at `tabs`, in the region `R`. -/
theorem bs_placed {fs : String → ℕ} {al : String → Bool} {cert : String → V → ℕ} {kd : ℕ} (hkd : 11 ≤ kd)
    {R : ℕ → Prop} {f0 f1 f2 f3 f4 msgs running point tabs : E} {rets : List E}
    (hRm : ∀ off < 75, ∃ i, msgs.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i)
    (hRp : ∀ off < 25, ∃ i, point.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i)
    (hRt : ∀ t < 2 ^ 11, ∃ i, tabs.limb 0 * addressOfIndex t = addressOfIndex i ∧ R i) (fp c : ℕ) :
    CallAtA fs al cert kd "batch_sumcheck__L25" [f0, f1, f2, f3, f4, msgs, running, point, tabs] rets R
      (fun _ => False) (fun _ => True)
      (fun rd ↦ MeaningBatchSumcheck 25 rd [f0, f1, f2, f3, f4, msgs, running, point, tabs] rets ∧
        WinTabs rd tabs) PostQuiet (fs "batch_sumcheck__L25") fp c c := by
  have hsum : c + ([] : List ℕ).sum = c := by simp
  rw [← hsum]
  have hb : (fn% «batch_sumcheck__L25»).body = bsBody 25 := batch_sumcheck_body
  refine callAtA_straight (fun rd => fwdVal rd (winOracle 1 (bsPs rd msgs running [f0, f1, f2, f3, f4]))
      [f0, f1, f2, f3, f4, msgs, running, point, tabs] (bsBody 25)) [] [] find_bsC bs_notLoop
    (by rw [hb]; exact bs_leaf) ⟨by simp, List.Pairwise.nil⟩ (fun _ _ => trivial) (fun _ h => h.elim)
    fun rd hlow _ hP => ?_
  obtain ⟨h1, h2, h3, h4⟩ := bs_facts hkd (f := fn% «batch_sumcheck__L25») rfl rd hlow hP
  set σ := fwdVal rd (winOracle 1 (bsPs rd msgs running [f0, f1, f2, f3, f4]))
    [f0, f1, f2, f3, f4, msgs, running, point, tabs] (bsBody 25) with hσ
  have hck := bs_checks
  simp only [bsChecks, Bool.and_eq_true] at hck
  obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp hck.1.1.1.1
  replace hc : chk [f0, f1, f2, f3, f4, msgs, running, point, tabs].length (bsBody 25) = some c' := hc
  have par : ∀ i (hi : i < 9), σ (.n i) = [f0, f1, f2, f3, f4, msgs, running, point, tabs].getD i 0 :=
    fun i hi ↦ by rw [hσ]; exact fwd_param hc (by simpa using hi)
  have hatoms : atomsOf (fn% «batch_sumcheck__L25»).body = atomsOf (bsAtoms 25) := by
    rw [hb, bsBody, atomsOf_append_ret]
  have hnoal := bs_noAlloc
  rw [← hb] at hnoal
  refine ⟨h1, fun vs hvs => ?_, fun a ha => ?_, ?_, ?_, fun A hA => ?_⟩
  · rw [hb, bsBody] at hvs
    obtain ⟨ss, he, -⟩ := retOf_spec hvs
    have := (List.append_inj' he rfl).2
    simp only [List.cons.injEq, Stmt.ret.injEq, and_true] at this
    rw [← this]; exact h2
  · rw [hb, bsBody] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h3 a ha
    · simp at ha
  · exact LeanVM.Guest.Memory.allocs_atoms _ hnoal
  · rw [LeanVM.Guest.Memory.allocDsts_atoms hnoal]; rfl
  · obtain ⟨d, q, off, hm, rfl⟩ := mem_loadAddrs hA
    rw [hatoms] at hm
    rcases h4 d q off hm with ⟨rfl, hoff⟩ | ⟨rfl, hoff⟩ | ⟨rfl, e, he, hq⟩
    · obtain ⟨i, hi, hRi⟩ := hRm off hoff
      exact ⟨i, by rw [show σ (.n 5) = msgs from par 5 (by norm_num)]; exact hi, Or.inr hRi⟩
    · obtain ⟨i, hi, hRi⟩ := hRp off hoff
      exact ⟨i, by rw [show σ (.n 7) = point from par 7 (by norm_num)]; exact hi, Or.inr hRi⟩
    · obtain ⟨i, hi, hRi⟩ := hRt e he
      exact ⟨i, by rw [hq]; exact addr_mul_gen_pow (by rw [Nat.add_zero]; exact hi), Or.inr hRi⟩

end
end LeanVM.Guest.Complete.Agg
