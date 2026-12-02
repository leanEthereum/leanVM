/-
  LeanVM.Guest.B1.Sumcheck.Batch

  B1 for `batch_sumcheck`: the claim-batching sumcheck, its rounds by induction.
-/

module

public import LeanVM.Guest.B1.Sumcheck.Meaning
public import LeanVM.Guest.B1.Link.RoundSound
public import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.CoreRef

/-!
# `batch_sumcheck`

`batch_sumcheck(fs0..fs4, msgs, running, point, tabs, 25)` (`guests/lean_ethereum.py`) copies the
carried capacity, then per round `r` reads `g(1)`, `g(∞)` and the round's nonce at `msgs[3r ..]`,
absorbs the first two and the nonce (`fs_grind_squeeze` at `ROUND2_GRIND_BITS = 1` bit: one
permutation, `grind_check` inlined on its cell `1`), stores the permutation's cell `0`, the
challenge, at `point[r]` and folds the degree-two round; it returns the last capacity and claim.

The body is a template (`bsBody`), checked by the kernel against the core IR
(`batch_sumcheck_body`): round `r` (`bsRoundT r`) from the value `bsO r`, on the capacity values
`bsCap r` and the claim value `bsCl r`. `bsRound_sound`: one round is `bsRun`'s step, its proof of
work from `grind_check`'s soundness (`Link.GcSound1`) with the window tables at `tabs`;
`bsFrom_sound` chains them; `batch_sumcheck_sound` is the function's meaning.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Link

@[expose] public section

/-! ## The template -/

/-- Round `r`'s first value. -/
def bsO (r : ℕ) : ℕ := 14 + 95 * r

/-- The capacity values before round `r`: the parameters' copies, then the last permutation's. -/
def bsCap (r : ℕ) : List ℕ :=
  if r = 0 then [9, 10, 11, 12, 13] else (List.range 5).map fun j ↦ bsO (r - 1) + 19 + j

/-- The claim value before round `r`: the parameter `running`, then the last fold. -/
def bsCl (r : ℕ) : ℕ := if r = 0 then 6 else bsO (r - 1) + 94

/-- **Round `r`**: the three words read and their rate cells, the permutation, `grind_check` at one
bit on its cell `1`, the challenge stored, the fold. -/
def bsRoundT (r : ℕ) : List Stmt :=
  let o := bsO r
  [.atom (.load (.n o) (.n 5) (3 * r)), .atom (.copy (.n (o + 1)) (.n o)), .atom (.const (.n (o + 2)) (word 0 1)),
    .atom (.load (.n (o + 3)) (.n 5) (3 * r + 1)), .atom (.copy (.n (o + 4)) (.n (o + 3))),
    .atom (.const (.n (o + 5)) (word 0 1)),
    .atom (.load (.n (o + 6)) (.n 5) (3 * r + 2)), .atom (.copy (.n (o + 7)) (.n (o + 6))),
    .atom (.const (.n (o + 8)) (word 0 4)), .atom (.const (.n (o + 9)) (word 0 0)),
    .atom (.const (.n (o + 10)) (word 0 0)),
    .atom (.keccak ([o + 1, o + 2, o + 4, o + 5, o + 7, o + 8, o + 9, o + 10].map V.n ++ (bsCap r).map V.n)
      ((List.range 13).map fun j ↦ .n (o + 11 + j)) false false)] ++
  gcInlineT 1 (o + 24) (.n (o + 12)) (.n 8) ++
  [.atom (.load (.n (o + 11)) (.n 7) r), .atom (.add (.n (o + 88)) (.n (bsCl r)) (.n o)),
    .atom (.add (.n (o + 89)) (.n (o + 88)) (.n o)), .atom (.add (.n (o + 90)) (.n (o + 89)) (.n (o + 3))),
    .atom (.mul (.n (o + 91)) (.n (o + 3)) (.n (o + 11))), .atom (.add (.n (o + 92)) (.n (o + 91)) (.n (o + 90))),
    .atom (.mul (.n (o + 93)) (.n (o + 92)) (.n (o + 11))), .atom (.add (.n (o + 94)) (.n (o + 93)) (.n (o + 88)))]

/-- The body's atoms before its return: the capacity copied, `n` rounds, the results copied. -/
def bsAtoms (n : ℕ) : List Stmt :=
  ((List.range 5).map fun j ↦ Stmt.atom (.copy (.n (9 + j)) (.n j))) ++
  ((List.range n).map bsRoundT).flatten ++
  ((List.range 5).map fun j ↦ Stmt.atom (.copy (.n (bsO n + j)) (.n ((bsCap n).getD j 0)))) ++
  [.atom (.copy (.n (bsO n + 5)) (.n (bsCl n)))]

/-- **`batch_sumcheck__L{n}`'s body.** -/
def bsBody (n : ℕ) : List Stmt := bsAtoms n ++ [.ret ((List.range 6).map fun j ↦ .n (bsO n + j))]

set_option maxRecDepth 100000 in
theorem batch_sumcheck_body : Fn.body (fn% «batch_sumcheck__L25») = bsBody 25 :=
  stmtsEqb_sound (by decide +kernel)

theorem bsRoundT_atoms (r : ℕ) : AllAtoms (bsRoundT r) := by
  unfold bsRoundT
  refine allAtoms_append (allAtoms_append ?_ (gcInlineT_atoms _ _ _ _)) ?_ <;>
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem bsAtoms_atoms (n : ℕ) : AllAtoms (bsAtoms n) := by
  unfold bsAtoms
  refine allAtoms_append (allAtoms_append (allAtoms_append ?_ ?_) ?_) (allAtoms_cons allAtoms_nil)
  · intro s hs; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs; exact ⟨_, rfl⟩
  · intro s hs
    obtain ⟨l, hl, hs⟩ := List.mem_flatten.mp hs
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hl
    exact bsRoundT_atoms r s hs
  · intro s hs; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs; exact ⟨_, rfl⟩

/-! ## A round -/

theorem bsCap_succ (r : ℕ) : bsCap (r + 1) = (List.range 5).map fun j ↦ bsO r + 19 + j := by
  simp [bsCap]

theorem bsCl_succ (r : ℕ) : bsCl (r + 1) = bsO r + 94 := by simp [bsCl]

theorem bsCap_length (r : ℕ) : (bsCap r).length = 5 := by
  unfold bsCap; split <;> simp

theorem grindingBits_two' : grindingBits 2 = 1 := by decide

/-- **One round of `batch_sumcheck` is a step of `bsRun`**: its three words at `msgs[3r ..]`, the
challenge the carried sponge's after absorbing two and grinding on the third, stored at
`point[r]`, the capacity after it the next round's, the claim folded; with `grind_check` sound and
the window tables at `tabs`, the proof of work passes. -/
theorem bsRound_sound {rd : Reader} {σ : Val} {r : ℕ} (hA : ∀ a, Stmt.atom a ∈ bsRoundT r → a.Holds rd σ)
    {s : Fs} (hp : s.pend = []) (hc : (bsCap r).map (σ ∘ .n) = s.cap) :
    LoadHolds rd (σ (.n 5)) (3 * r) (σ (.n (bsO r))) ∧
      LoadHolds rd (σ (.n 5)) (3 * r + 1) (σ (.n (bsO r + 3))) ∧
      LoadHolds rd (σ (.n 5)) (3 * r + 2) (σ (.n (bsO r + 6))) ∧
      LoadHolds rd (σ (.n 7)) r (((s.absorb (σ (.n (bsO r))) dsObserve).absorb (σ (.n (bsO r + 3)))
        dsObserve).grindSqueeze (grindingBits 2) (σ (.n (bsO r + 6)))).1 ∧
      (bsCap (r + 1)).map (σ ∘ .n) = (((s.absorb (σ (.n (bsO r))) dsObserve).absorb (σ (.n (bsO r + 3)))
        dsObserve).grindSqueeze (grindingBits 2) (σ (.n (bsO r + 6)))).2.cap ∧
      (((s.absorb (σ (.n (bsO r))) dsObserve).absorb (σ (.n (bsO r + 3)))
        dsObserve).grindSqueeze (grindingBits 2) (σ (.n (bsO r + 6)))).2.pend = [] ∧
      σ (.n (bsCl (r + 1))) = (σ (.n (bsO r + 3)) * σ (.n (bsO r + 11)) + ((σ (.n (bsCl r)) + σ (.n (bsO r))) +
        σ (.n (bsO r)) + σ (.n (bsO r + 3)))) * σ (.n (bsO r + 11)) + (σ (.n (bsCl r)) + σ (.n (bsO r))) ∧
      σ (.n (bsO r + 11)) = (((s.absorb (σ (.n (bsO r))) dsObserve).absorb (σ (.n (bsO r + 3)))
        dsObserve).grindSqueeze (grindingBits 2) (σ (.n (bsO r + 6)))).1 ∧
      (GcSound1 rd → WinTabs rd (σ (.n 8)) →
        ((s.absorb (σ (.n (bsO r))) dsObserve).absorb (σ (.n (bsO r + 3))) dsObserve).GrindOk (grindingBits 2)
          (σ (.n (bsO r + 6)))) := by
  have a1 := hA (.copy (.n (bsO r + 1)) (.n (bsO r))) (by simp [bsRoundT])
  have a2 := hA (.const (.n (bsO r + 2)) (word 0 1)) (by simp [bsRoundT])
  have a4 := hA (.copy (.n (bsO r + 4)) (.n (bsO r + 3))) (by simp [bsRoundT])
  have a5 := hA (.const (.n (bsO r + 5)) (word 0 1)) (by simp [bsRoundT])
  have a7 := hA (.copy (.n (bsO r + 7)) (.n (bsO r + 6))) (by simp [bsRoundT])
  have a8 := hA (.const (.n (bsO r + 8)) (word 0 4)) (by simp [bsRoundT])
  have a9 := hA (.const (.n (bsO r + 9)) (word 0 0)) (by simp [bsRoundT])
  have a10 := hA (.const (.n (bsO r + 10)) (word 0 0)) (by simp [bsRoundT])
  have l0 := hA (.load (.n (bsO r)) (.n 5) (3 * r)) (by simp [bsRoundT])
  have l3 := hA (.load (.n (bsO r + 3)) (.n 5) (3 * r + 1)) (by simp [bsRoundT])
  have l6 := hA (.load (.n (bsO r + 6)) (.n 5) (3 * r + 2)) (by simp [bsRoundT])
  have lp := hA (.load (.n (bsO r + 11)) (.n 7) r) (by simp [bsRoundT])
  have f88 := hA (.add (.n (bsO r + 88)) (.n (bsCl r)) (.n (bsO r))) (by simp [bsRoundT])
  have f89 := hA (.add (.n (bsO r + 89)) (.n (bsO r + 88)) (.n (bsO r))) (by simp [bsRoundT])
  have f90 := hA (.add (.n (bsO r + 90)) (.n (bsO r + 89)) (.n (bsO r + 3))) (by simp [bsRoundT])
  have f91 := hA (.mul (.n (bsO r + 91)) (.n (bsO r + 3)) (.n (bsO r + 11))) (by simp [bsRoundT])
  have f92 := hA (.add (.n (bsO r + 92)) (.n (bsO r + 91)) (.n (bsO r + 90))) (by simp [bsRoundT])
  have f93 := hA (.mul (.n (bsO r + 93)) (.n (bsO r + 92)) (.n (bsO r + 11))) (by simp [bsRoundT])
  have f94 := hA (.add (.n (bsO r + 94)) (.n (bsO r + 93)) (.n (bsO r + 88))) (by simp [bsRoundT])
  have ak := hA (.keccak ([bsO r + 1, bsO r + 2, bsO r + 4, bsO r + 5, bsO r + 7, bsO r + 8, bsO r + 9,
      bsO r + 10].map V.n ++ (bsCap r).map V.n) ((List.range 13).map fun j ↦ .n (bsO r + 11 + j)) false false)
    (by simp [bsRoundT])
  simp only [Atom.Holds] at a1 a2 a4 a5 a7 a8 a9 a10 l0 l3 l6 lp f88 f89 f90 f91 f92 f93 f94
  rw [word_zero] at a9 a10
  set g1 := σ (.n (bsO r))
  set gi := σ (.n (bsO r + 3))
  set n := σ (.n (bsO r + 6))
  set s1 := (s.absorb g1 dsObserve).absorb gi dsObserve with hs1d
  have hs1 : s1 = ⟨s.cap, [(g1, dsObserve), (gi, dsObserve)]⟩ := by
    obtain ⟨c, p⟩ := s
    simp only at hp
    subst hp
    simp [hs1d, Fs.absorb, rateScalars]
  have hT : s1.absorb n dsPowNonce = ⟨s.cap, [(g1, dsObserve), (gi, dsObserve), (n, dsPowNonce)]⟩ := by
    rw [hs1]; simp [Fs.absorb, rateScalars]
  have hck := keccakA_fs (s := s1.absorb n dsPowNonce) ak (by rw [hT]; simp) (by
    rw [hT, ← hc]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, a1, a2, a4, a5, a7, a8, a9, a10]
    rfl)
  have ho := outs_cells_of hck
  have hns : (s1.absorb n dsPowNonce).perm = s1.nonceState n := rfl
  rw [hns] at ho
  have hg0 : grindingBits 2 ≠ 0 := by rw [grindingBits_two']; exact one_ne_zero
  have hy : σ (.n (bsO r + 11)) = (s1.grindSqueeze (grindingBits 2) n).1 := by
    rw [Fs.grindSqueeze_pos s1 hg0 n, show σ (.n (bsO r + 11)) = _ from ho 0 (by norm_num),
      Keccak.challengeOf_cells]
    rfl
  refine ⟨l0, l3, l6, by rw [← hy]; exact lp, ?_, by rw [Fs.grindSqueeze_pos s1 hg0 n], ?_, hy, ?_⟩
  · rw [Fs.grindSqueeze_pos s1 hg0 n, bsCap_succ]
    have hcap := capOf_outs ho
    have e : ((List.range 5).map fun j ↦ bsO r + 11 + 8 + j) = (List.range 5).map fun j ↦ bsO r + 19 + j :=
      List.map_congr_left fun j _ ↦ by omega
    rw [e] at hcap
    simp only [hcap, List.map_map]
    rfl
  · rw [bsCl_succ, f94, f93, f92, f91, f90, f89, f88]
  · intro hgc hw
    have hpow := hgc (o := bsO r + 24) (w := .n (bsO r + 12)) (tabs := .n 8) hw fun a ha ↦ hA a (by
      unfold bsRoundT; exact List.mem_append_left _ (List.mem_append_right _ ha))
    have h12 : σ (.n (bsO r + 12)) = cellsOfState (s1.nonceState n) false ⟨1, by norm_num⟩ := ho 1 (by norm_num)
    rw [h12] at hpow
    rw [grindingBits_two']
    exact (grindOk_iff one_ne_zero n).mpr hpow

/-! ## The rounds -/

/-- A run from `p·g^j`, read one word at a time. -/
private theorem readsAt_cons {rd : Reader} {p x : E} {j : ℕ} {xs : List E} :
    ReadsAt rd (p * gen ^ j) (x :: xs) ↔
      LoadHolds rd p j x ∧ ReadsAt rd (p * gen ^ (j + 1)) xs := by
  simp only [ReadsAt, List.length_cons, Nat.forall_lt_succ_left', List.getElem_cons_zero,
    List.getElem_cons_succ, loadHolds_mul_gen_pow, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

/-- **Rounds `k ..< k + m` are `m` steps of `bsRun`** from the sponge the capacity values hold, their
words at `msgs[3k ..]`, their challenges at `point[k ..]`. -/
theorem bsFrom_sound {rd : Reader} {σ : Val} : ∀ (m k : ℕ),
    (∀ j < m, ∀ a, Stmt.atom a ∈ bsRoundT (k + j) → a.Holds rd σ) →
    ∀ s : Fs, s.pend = [] → (bsCap k).map (σ ∘ .n) = s.cap →
      ∃ rounds : List (E × E × E), rounds.length = m ∧
        ReadsAt rd (σ (.n 5) * gen ^ (3 * k)) (rounds.flatMap fun g ↦ [g.1, g.2.1, g.2.2]) ∧
        ReadsAt rd (σ (.n 7) * gen ^ k) (bsRun rounds (σ (.n (bsCl k))) s).1.1 ∧
        (bsCap (k + m)).map (σ ∘ .n) = (bsRun rounds (σ (.n (bsCl k))) s).2.cap ∧
        (bsRun rounds (σ (.n (bsCl k))) s).2.pend = [] ∧
        σ (.n (bsCl (k + m))) = (bsRun rounds (σ (.n (bsCl k))) s).1.2 ∧
        (GcSound1 rd → WinTabs rd (σ (.n 8)) → bsOk rounds (σ (.n (bsCl k))) s)
  | 0, k, _, s, hp, hc => ⟨[], rfl, readsAt_nil _ _, readsAt_nil _ _, hc, hp, rfl, fun _ _ ↦ trivial⟩
  | m + 1, k, hA, s, hp, hc => by
    have h0 : ∀ a, Stmt.atom a ∈ bsRoundT k → a.Holds rd σ := by simpa using hA 0 (by omega)
    obtain ⟨l0, l3, l6, lp, hcap, hpend, hcl, hy, hok⟩ := bsRound_sound h0 hp hc
    obtain ⟨rest, hrl, hrd, hpt, hcap', hpend', hcl', hok'⟩ := bsFrom_sound m (k + 1)
      (fun j hj a ha ↦ hA (j + 1) (by omega) a (by rwa [show k + (j + 1) = k + 1 + j by omega])) _ hpend hcap
    refine ⟨(σ (.n (bsO k)), σ (.n (bsO k + 3)), σ (.n (bsO k + 6))) :: rest, by simp [hrl], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      refine readsAt_cons.mpr ⟨by simpa using l0, readsAt_cons.mpr ⟨l3, readsAt_cons.mpr ⟨l6, ?_⟩⟩⟩
      simpa only [show 3 * k + 1 + 1 + 1 = 3 * (k + 1) by omega] using hrd
    · simp only [bsRun]
      rw [← hy, ← hcl]
      refine readsAt_cons.mpr ⟨by simpa [hy] using lp, ?_⟩
      exact hpt
    · simp only [bsRun]
      rw [← hy, ← hcl, show k + (m + 1) = k + 1 + m by omega]
      exact hcap'
    · simp only [bsRun]
      rw [← hy, ← hcl]
      exact hpend'
    · simp only [bsRun]
      rw [← hy, ← hcl, show k + (m + 1) = k + 1 + m by omega]
      exact hcl'
    · intro hgc hw
      simp only [bsOk]
      rw [← hy, ← hcl]
      exact ⟨hok hgc hw, hok' hgc hw⟩

/-- **`batch_sumcheck__L25`'s core IR is its meaning**, `grind_check` sound on the memory. -/
theorem batch_sumcheck_sound (rd : Reader) (hgc : GcSound1 rd) (args rets : List E) :
    coreProgram.Rel rd "batch_sumcheck__L25" args rets → MeaningBatchSumcheck 25 rd args rets := by
  rw [rel_iff_sem (coreProgram_find?_at (j := idx% «batch_sumcheck__L25») rfl), batch_sumcheck_body,
    show (fn% «batch_sumcheck__L25»).params = [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8] from rfl]
  rintro ⟨σ, rfl, h⟩
  rw [bsBody, holdsList_append, holdsList_atoms (bsAtoms_atoms 25)] at h
  obtain ⟨hA, hret⟩ := h
  simp only [Stmt.HoldsList, Stmt.Holds, List.map_map] at hret
  have mem : ∀ a, Stmt.atom a ∈ bsAtoms 25 → a.Holds rd σ := hA
  have hc : ∀ j < 5, σ (.n (9 + j)) = σ (.n j) := fun j hj ↦ by
    have := mem (.copy (.n (9 + j)) (.n j)) (by
      unfold bsAtoms
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))
    simpa [Atom.Holds] using this
  have hr : ∀ j < 25, ∀ a, Stmt.atom a ∈ bsRoundT (0 + j) → a.Holds rd σ := fun j hj a ha ↦
    mem a (by
      unfold bsAtoms
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, by simpa using ha⟩))))
  obtain ⟨rounds, hrl, hrd, hpt, hcap, -, hcl, hok⟩ := bsFrom_sound 25 0 hr
    ⟨[σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)], []⟩ rfl (by
      simp only [bsCap, ↓reduceIte, List.map_cons, List.map_nil, Function.comp_apply]
      rw [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num), hc 3 (by norm_num),
        hc 4 (by norm_num)])
  have hf : ∀ j < 5, σ (.n (bsO 25 + j)) = σ (.n ((bsCap 25).getD j 0)) := fun j hj ↦ by
    have := mem (.copy (.n (bsO 25 + j)) (.n ((bsCap 25).getD j 0))) (by
      unfold bsAtoms
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
    simpa [Atom.Holds] using this
  have hf5 : σ (.n (bsO 25 + 5)) = σ (.n (bsCl 25)) := by
    have := mem (.copy (.n (bsO 25 + 5)) (.n (bsCl 25))) (by unfold bsAtoms; simp)
    simpa [Atom.Holds] using this
  have e6 : bsCl 0 = 6 := rfl
  rw [e6] at hpt hcap hcl hok
  rw [Nat.zero_add] at hcap hcl
  simp only [List.map_cons, List.map_nil, MeaningBatchSumcheck]
  refine ⟨rounds, hrl, by simpa using hrd, by simpa using hpt, ?_, fun hw ↦ hok hgc hw⟩
  rw [← hret, ← hcap, ← hcl]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
    Function.comp_apply]
  rw [hf 0 (by norm_num), hf 1 (by norm_num), hf 2 (by norm_num), hf 3 (by norm_num), hf 4 (by norm_num), hf5]
  simp [bsCap, List.range_succ]

end
end LeanVM.Guest.B1
