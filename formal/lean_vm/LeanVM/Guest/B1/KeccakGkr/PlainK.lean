/-
  LeanVM.Guest.B1.KeccakGkr.PlainK

  `keccak_plain_rounds`' two specializations, complete where `verify_keccak` places them, by nodes whose
  permutations write the Spec's words.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkKids
public import LeanVM.Guest.B1.KeccakGkr.VkKD
public import LeanVM.Guest.B1.Fs.LeafPlaced
public import LeanVM.Guest.B1.KeccakGkr.VkKNode
public import LeanVM.Guest.B1.Common.KSpecHeap
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
import LeanVM.Guest.B1.KeccakGkr.Plain
import LeanVM.Guest.B1.KeccakGkr.PlainCompleteIn
import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.B1.Fwd.Canon
import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.Exact.FreeVk
import LeanVM.Guest.KernelLit
import LeanVM.Guest.Memory.RetokScope
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# `keccak_plain_rounds`' nodes

`keccak_plain_rounds__L{n}` is `n` rounds then a return. Round `j` (`prRound`) loads `c₀`, `c₂` at `cursor·g^(2j)`,
permutes them (`prSpec j`, continuing the token of round `j - 1`, the parameter `fs0` for the first), stores its
challenge at `point·g^j` and computes the next claim; its first value is `prb j`, its permutation's outputs
`14 + 14j`, `14 + 14j + 1`, `14 + 14j + 2`. The kernel checks each body against this template (`prAtoms`, `prRet`)
and its chains (`plain4Chains`, `plain6Chains`) against the rounds' permutations.

`pr_node`: on a free reader holding the stream words at the cursor and `plainRun`'s challenges at the point, the
forward evaluation of the body (`Fwd.ev`) with the Spec's words as the permutations' outputs (`prW`: round `j`'s
permutation `prP`'s challenge and second cell, tokens `0`) runs the body to the token `0`, the cursor `2n` words on
and `plainRun`'s claim, and its chain writes its sponges' words from the starting sponge's state.

`plain4_completeKS`, `plain6_completeKS` (and `plain4_completeK`, `plain6_completeK`, by trees of `exKT`):
`plain4_complete`, `plain6_complete` by such nodes, the chain of `__L4` from the state after the layers' squeeze
(`D.g.2`), that of `__L6` from the state after the opening's first `τ` rounds.

`plain_kspec`: on a node whose permutations' outputs are the Spec's (`prP`), the decoration giving `fs0` the starting
sponge's state, each permutation's token its output and the returned token (`14 n + 8`, a copy of the last) the
last output makes the node `KNode` and meets every edge clause, no token load and no callee.
`plain4_completeKSH`, `plain6_completeKSH`: the specializations complete by trees of `exKT` decorated so.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.Lift LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-! ## The template -/

/-- Round `j`'s first value: its `c₀` (`5`, after the parameters, in the first round). -/
def prb (j : ℕ) : ℕ := if j = 0 then 5 else 8 + 14 * j

/-- The token round `j` continues: the parameter `fs0`, then round `j - 1`'s. -/
def prt (j : ℕ) : ℕ := if j = 0 then 0 else 2 + 14 * j

/-- The claim round `j` starts from: the parameter `value`, then round `j - 1`'s. -/
def prc (j : ℕ) : ℕ := if j = 0 then 2 else 7 + 14 * j

/-- **Round `j`'s permutation**: `c₀`, `c₂` and their tags, continuing `prt j`. -/
def prSpec (j : ℕ) : PermSpec :=
  ⟨[(.n (prb j + 1), .n (prb j + 2), 1), (.n (prb j + 4), .n (prb j + 5), 1)],
    [.n 12, .n 12, .n 12, .n 13, .n 12], .n (prt j), .n (14 + 14 * j), .n (14 + 14 * j + 1),
    .n (14 + 14 * j + 2)⟩

/-- Round `j`'s loads of `c₀`, `c₂`, their copies and tags. -/
def prA (j : ℕ) : List Atom :=
  [.load (.n (prb j)) (.n 1) (2 * j), .copy (.n (prb j + 1)) (.n (prb j)), .const (.n (prb j + 2)) (word 0 1),
    .load (.n (prb j + 3)) (.n 1) (2 * j + 1), .copy (.n (prb j + 4)) (.n (prb j + 3)),
    .const (.n (prb j + 5)) (word 0 1)]

/-- The first round's other constants. -/
def prZ (j : ℕ) : List Atom :=
  if j = 0 then [.const (.n 11) (word 1 0), .const (.n 12) (word 0 0), .const (.n 13) (word 0 0)] else []

/-- Round `j`'s permutation, its challenge's store and the next claim. -/
def prB (j : ℕ) : List Atom :=
  [(prSpec j).atom, .add (.n (14 + 14 * j + 3)) (.n (prc j)) (.n (prb j + 3)), .load (.n (14 + 14 * j)) (.n 3) j,
    .mul (.n (14 + 14 * j + 4)) (.n (14 + 14 * j)) (.n (prb j + 3)),
    .add (.n (14 + 14 * j + 5)) (.n (14 + 14 * j + 3)) (.n (14 + 14 * j + 4)),
    .mul (.n (14 + 14 * j + 6)) (.n (14 + 14 * j)) (.n (14 + 14 * j + 5)),
    .add (.n (14 + 14 * j + 7)) (.n (prb j)) (.n (14 + 14 * j + 6))]

/-- **Round `j`.** -/
def prRound (j : ℕ) : List Atom := prA j ++ prZ j ++ prB j

/-- The returned token, cursor and claim. -/
def prTail (n : ℕ) : List Atom :=
  [.copy (.n (14 * n + 8)) (.n (14 * n + 2)), .const (.n (14 * n + 9)) (word (2 ^ (2 * n)) 0),
    .mul (.n (14 * n + 10)) (.n 1) (.n (14 * n + 9)), .copy (.n (14 * n + 11)) (.n (14 * n + 10)),
    .copy (.n (14 * n + 12)) (.n (14 * n + 7))]

/-- **`n` rounds' atoms**, then the return's. -/
def prAtoms (n : ℕ) : List Atom := (List.range n).flatMap prRound ++ prTail n

/-- The returned values. -/
def prRet (n : ℕ) : List V := [.n (14 * n + 8), .n (14 * n + 11), .n (14 * n + 12)]

/-! ## The Spec's rounds -/

/-- The Spec's sponge after the first `j` rounds. -/
def prSt (ms : List (E × E)) (v : E) (s : Fs) (j : ℕ) : Fs := (plainRun (ms.take j) v s).2.2

/-- **Round `j`'s permutation**: the state after `j` rounds, round `j`'s stream words absorbed. -/
def prP (ms : List (E × E)) (v : E) (s : Fs) (j : ℕ) : KeccakState :=
  (⟨(prSt ms v s j).state, [((ms.getD j (0, 0)).1, dsObserve), ((ms.getD j (0, 0)).2, dsObserve)]⟩ : Fs).perm

/-- **The permutations' outputs**: round `j`'s challenge and second cell of `P j`, every token `0`. -/
def prW (P : ℕ → KeccakState) (i : ℕ) : E :=
  if 14 ≤ i ∧ (i - 14) % 14 = 0 then challengeOf (P ((i - 14) / 14))
  else if 14 ≤ i ∧ (i - 14) % 14 = 1 then powCell (P ((i - 14) / 14)) else 0

theorem prW_c (P : ℕ → KeccakState) (j : ℕ) : prW P (14 + 14 * j) = challengeOf (P j) := by
  unfold prW
  split_ifs with h0
  · rw [show (14 + 14 * j - 14) / 14 = j by omega]
  all_goals exact absurd ⟨by omega, by omega⟩ h0

theorem prW_d (P : ℕ → KeccakState) (j : ℕ) : prW P (14 + 14 * j + 1) = powCell (P j) := by
  unfold prW
  split_ifs with h0 h1
  · exact absurd h0.2 (by omega)
  · rw [show (14 + 14 * j + 1 - 14) / 14 = j by omega]
  · exact absurd ⟨by omega, by omega⟩ h1

theorem prW_t (P : ℕ → KeccakState) (j : ℕ) : prW P (14 + 14 * j + 2) = 0 := by
  unfold prW
  split_ifs with h0 h1
  · exact absurd h0.2 (by omega)
  · exact absurd h1.2 (by omega)
  · rfl

/-- After a round nothing waits. -/
theorem plainRun_pend_nil : ∀ (ms : List (E × E)) (v : E) (s : Fs), s.pend = [] → (plainRun ms v s).2.2.pend = []
  | [], _, _, h => h
  | (_, _) :: ms, _, _, _ => plainRun_pend_nil ms _ _ rfl

/-- One round from a sponge with nothing waiting. -/
theorem plainRun_one {v c0 c2 : E} {s : Fs} (hs : s.pend = []) :
    plainRun [(c0, c2)] v s =
      ([challengeOf (⟨s.state, [(c0, dsObserve), (c2, dsObserve)]⟩ : Fs).perm],
        c0 + challengeOf (⟨s.state, [(c0, dsObserve), (c2, dsObserve)]⟩ : Fs).perm *
          ((v + c2) + challengeOf (⟨s.state, [(c0, dsObserve), (c2, dsObserve)]⟩ : Fs).perm * c2),
        ⟨(⟨s.state, [(c0, dsObserve), (c2, dsObserve)]⟩ : Fs).perm, []⟩) := by
  obtain ⟨S, p⟩ := s
  subst hs
  simp only [plainRun, Fs.absorb, Fs.squeeze, List.length_nil, List.length_cons, List.nil_append,
    List.cons_append, rateScalars, Nat.reduceEqDiff, ↓reduceIte, zero_add]

/-- **Round `j`**, after the first `j`. -/
theorem plainRun_take_succ {ms : List (E × E)} {j : ℕ} (hj : j < ms.length) (v : E) {s : Fs}
    (hs : s.pend = []) :
    plainRun (ms.take (j + 1)) v s = ((plainRun (ms.take j) v s).1 ++ [challengeOf (prP ms v s j)],
      (ms.getD j (0, 0)).1 + challengeOf (prP ms v s j) * (((plainRun (ms.take j) v s).2.1 +
        (ms.getD j (0, 0)).2) + challengeOf (prP ms v s j) * (ms.getD j (0, 0)).2),
      ⟨prP ms v s j, []⟩) := by
  have e1 : ms.take (j + 1) = ms.take j ++ [ms.getD j (0, 0)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]
    rfl
  have hp := plainRun_pend_nil (ms.take j) v s hs
  rw [e1, plainRun_append]
  simp only [prP, prSt]
  generalize plainRun (ms.take j) v s = r at hp ⊢
  generalize ms.getD j (0, 0) = m
  obtain ⟨c0, c2⟩ := m
  rw [plainRun_one hp]

theorem prSt_succ {ms : List (E × E)} {j : ℕ} (hj : j < ms.length) (v : E) {s : Fs} (hs : s.pend = []) :
    prSt ms v s (j + 1) = ⟨prP ms v s j, []⟩ := by
  rw [prSt, plainRun_take_succ hj v hs]

/-- **The challenges**: round `j`'s is its permutation's. -/
theorem plainRun_getD {ms : List (E × E)} {j : ℕ} (hj : j < ms.length) (v : E) {s : Fs} (hs : s.pend = []) :
    (plainRun ms v s).1.getD j 0 = challengeOf (prP ms v s j) := by
  have hl : (plainRun (ms.take j) v s).1.length = j := by
    rw [plainRun_length, List.length_take]; omega
  conv_lhs => rw [← List.take_append_drop (j + 1) ms, plainRun_append]
  dsimp only
  rw [plainRun_take_succ hj v hs, List.getD_append _ _ _ _ (by simp [hl]),
    List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
  rfl

/-- Round `j`'s stream words. -/
theorem pairs_load {rd : Reader} {p : E} {ms : List (E × E)} (h : ReadsAt rd p (ms.flatMap fun m ↦ [m.1, m.2]))
    {j : ℕ} (hj : j < ms.length) :
    LoadHolds rd p (2 * j) (ms.getD j (0, 0)).1 ∧ LoadHolds rd p (2 * j + 1) (ms.getD j (0, 0)).2 := by
  have h2 := (pairs_split (k := j) hj.le h).2
  rw [List.drop_eq_getElem_cons hj, List.flatMap_cons, readsAt_append] at h2
  have a := h2.1 0 (by simp)
  have b := h2.1 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, loadHolds_mul_gen_pow] at a b
  rw [List.getD_eq_getElem _ _ hj]
  exact ⟨by simpa using a, b⟩

/-! ## A round -/

/-- **A round of the evaluated body**: its loads read `c₀`, `c₂`, its permutation's outputs are the oracle's, its
claim the next, and its atoms hold. -/
theorem pr_round {rd : Reader} {S : List Atom} {W : ℕ → E} {σ : Val} (hf : rd.free = true) {j : ℕ}
    (hG : ∀ a ∈ prRound j, Good rd S W σ a) (hS : ∀ d off, Atom.load d (.n 1) off ∉ S)
    (hSo : Atom.load (.n (14 + 14 * j)) (.n 3) j ∈ S) {c0 c2 : E}
    (h0 : LoadHolds rd (σ (.n 1)) (2 * j) c0) (h2 : LoadHolds rd (σ (.n 1)) (2 * j + 1) c2)
    (hch : LoadHolds rd (σ (.n 3)) j (W (14 + 14 * j))) :
    σ (.n (prb j + 1)) = c0 ∧ σ (.n (prb j + 4)) = c2 ∧ σ (.n (14 + 14 * j)) = W (14 + 14 * j) ∧
      σ (.n (14 + 14 * j + 1)) = W (14 + 14 * j + 1) ∧ σ (.n (14 + 14 * j + 2)) = W (14 + 14 * j + 2) ∧
      σ (.n (14 + 14 * j + 7)) =
        c0 + W (14 + 14 * j) * ((σ (.n (prc j)) + c2) + W (14 + 14 * j) * c2) ∧
      ∀ a ∈ prRound j, a.Holds rd σ := by
  have hb : prb j + 6 ≤ 14 + 14 * j := by unfold prb; split <;> omega
  have gA : ∀ a ∈ prA j, Good rd S W σ a := fun a h ↦ hG a (List.mem_append_left _ (List.mem_append_left _ h))
  have gB : ∀ a ∈ prB j, Good rd S W σ a := fun a h ↦ hG a (List.mem_append_right _ h)
  have v0 : σ (.n (prb j)) = c0 := load_val (gA _ (by simp [prA])) (hS _ _) h0
  have v1 : σ (.n (prb j + 1)) = c0 := by
    rw [show σ (.n (prb j + 1)) = σ (.n (prb j)) from gA (.copy _ _) (by simp [prA]), v0]
  have v3 : σ (.n (prb j + 3)) = c2 := load_val (gA _ (by simp [prA])) (hS _ _) h2
  have v4 : σ (.n (prb j + 4)) = c2 := by
    rw [show σ (.n (prb j + 4)) = σ (.n (prb j + 3)) from gA (.copy _ _) (by simp [prA]), v3]
  have gk : Good rd S W σ (.keccak (prSpec j).msgs (.n (prt j))
      [.n (14 + 14 * j), .n (14 + 14 * j + 1), .n (14 + 14 * j + 2)] 0 fsFlags) :=
    gB _ (by simp [prB, PermSpec.atom, prSpec])
  have vo : σ (.n (14 + 14 * j)) = W (14 + 14 * j) := gk.2.2 _ (by simp)
  have vd : σ (.n (14 + 14 * j + 1)) = W (14 + 14 * j + 1) := gk.2.2 _ (by simp)
  have vt : σ (.n (14 + 14 * j + 2)) = W (14 + 14 * j + 2) := gk.2.2 _ (by simp)
  have e3 : σ (.n (14 + 14 * j + 3)) = σ (.n (prc j)) + σ (.n (prb j + 3)) := gB (.add _ _ _) (by simp [prB])
  have e4 : σ (.n (14 + 14 * j + 4)) = σ (.n (14 + 14 * j)) * σ (.n (prb j + 3)) :=
    good_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gB (.mul _ _ _) (by simp [prB]))
  have e5 : σ (.n (14 + 14 * j + 5)) = σ (.n (14 + 14 * j + 3)) + σ (.n (14 + 14 * j + 4)) :=
    gB (.add _ _ _) (by simp [prB])
  have e6 : σ (.n (14 + 14 * j + 6)) = σ (.n (14 + 14 * j)) * σ (.n (14 + 14 * j + 5)) :=
    good_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gB (.mul _ _ _) (by simp [prB]))
  have e7 : σ (.n (14 + 14 * j + 7)) = σ (.n (prb j)) + σ (.n (14 + 14 * j + 6)) := gB (.add _ _ _) (by simp [prB])
  refine ⟨v1, v4, vo, vd, vt, by rw [e7, e6, e5, e3, e4, v0, v3, vo], fun a ha ↦ ?_⟩
  rcases List.mem_append.mp ha with ha | hb'
  · rcases List.mem_append.mp ha with hA | hZ
    · have hm := hA
      simp only [prA, List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
      · exact holds_read (hS _ _) (gA _ hm) h0
      · exact holds_of_pure rfl (gA _ hm)
      · exact holds_of_pure rfl (gA _ hm)
      · exact holds_read (hS _ _) (gA _ hm) h2
      · exact holds_of_pure rfl (gA _ hm)
      · exact holds_of_pure rfl (gA _ hm)
    · have hg := hG a (List.mem_append_left _ (List.mem_append_right _ hZ))
      unfold prZ at hZ
      split at hZ
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
        rcases hZ with rfl | rfl | rfl <;> exact holds_of_pure rfl hg
      · simp at hZ
  · have hm := hb'
    simp only [prB, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact keccakA_complete hf (gB _ hm)
    · exact holds_of_pure rfl (gB _ hm)
    · exact holds_store hSo (gB _ hm) (by rw [vo]; exact hch)
    · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gB _ hm)
    · exact holds_of_pure rfl (gB _ hm)
    · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gB _ hm)
    · exact holds_of_pure rfl (gB _ hm)

/-! ## The chain -/

/-- **The rounds' chain writes the Spec's words**, from the state after `j` rounds. -/
theorem pr_chain {σ : Val} {ms : List (E × E)} {v : E} {s : Fs} (hs : s.pend = [])
    (hr : ∀ i < ms.length, σ (.n (prb i + 1)) = (ms.getD i (0, 0)).1 ∧
      σ (.n (prb i + 4)) = (ms.getD i (0, 0)).2 ∧ σ (.n (14 + 14 * i)) = challengeOf (prP ms v s i) ∧
      σ (.n (14 + 14 * i + 1)) = powCell (prP ms v s i)) :
    ∀ k j, j + k = ms.length → ChainData σ (prSt ms v s j).state ((List.range' j k).map prSpec)
  | 0, _, _ => trivial
  | k + 1, j, hjk => by
    obtain ⟨e1, e4, ec, ed⟩ := hr j (by omega)
    have hout : (prSpec j).out σ (prSt ms v s j).state = prP ms v s j := by
      simp only [PermSpec.out, PermSpec.pend, prSpec, prP, List.map_cons, List.map_nil, e1, e4, dsObserve]
    have hst : (prSt ms v s (j + 1)).state = prP ms v s j := by rw [prSt_succ (by omega) v hs]
    rw [List.range'_succ, List.map_cons]
    refine ⟨?_, ?_, ?_⟩
    · show σ (.n (14 + 14 * j)) = _
      rw [hout, ec]
    · show σ (.n (14 + 14 * j + 1)) = _
      rw [hout, ed]
    · rw [hout, ← hst]
      exact pr_chain hs hr k (j + 1) (by omega)

/-! ## The node -/

/-- **A specialization's node on a free reader**: with the stream words at the cursor and `plainRun`'s challenges
at the point, the evaluated body runs to the token `0`, the cursor `2n` words on and `plainRun`'s claim, and its
chain writes its sponges' words from the starting sponge's state. -/
theorem pr_node {n : ℕ} (hn : 0 < n) (hn64 : 2 * n < 64) {fn : Fn}
    (hpar : fn.params = [.n 0, .n 1, .n 2, .n 3, .n 4])
    (hbody : fn.body = (prAtoms n).map .atom ++ [.ret (prRet n)])
    (hchk : chk 5 fn.body = some (14 * n + 13))
    (hst : storesOf 5 fn.body = (List.range n).map fun j ↦ .load (.n (14 + 14 * j)) (.n 3) j)
    {rd : Reader} (hf : rd.free = true) (t0 cur v pt tb : E) {ms : List (E × E)} {s : Fs} (hs : s.pend = [])
    (hml : ms.length = n) (hc : ReadsAt rd cur (ms.flatMap fun m ↦ [m.1, m.2]))
    (hp : ReadsAt rd pt (plainRun ms v s).1) :
    ∃ σ es vs, fn.params.map σ = [t0, cur, v, pt, tb] ∧ walk σ fn.body = .ret es vs ∧
      vs.map σ = [0, cur * gen ^ (2 * n), (plainRun ms v s).2.1] ∧ (∀ e ∈ es, e.Holds rd σ) ∧
      ChainsData σ (fun _ ↦ s.state) [(List.range n).map prSpec] ∧
      ∀ i < n, (prSpec i).out σ (prSt ms v s i).state = prP ms v s i := by
  set l : List E := [t0, cur, v, pt, tb] with hl
  set W := prW (prP ms v s) with hW
  have g := (ev_spec rd W fn.body l hchk).2.2
  have pq : ∀ i (hi : i < 5), B1.Val.ofArgs (ev rd W l fn.body) (.n i) = l.getD i 0 :=
    fun i hi ↦ ev_params rd W (l := l) hchk (by simpa [hl] using hi)
  rw [show l.length = 5 from rfl, hst] at g
  generalize B1.Val.ofArgs (ev rd W l fn.body) = σ at g pq
  have p0 : σ (.n 0) = t0 := pq 0 (by omega)
  have p1 : σ (.n 1) = cur := pq 1 (by omega)
  have p2 : σ (.n 2) = v := pq 2 (by omega)
  have p3 : σ (.n 3) = pt := pq 3 (by omega)
  have p4 : σ (.n 4) = tb := pq 4 (by omega)
  set S : List Atom := (List.range n).map fun j ↦ .load (.n (14 + 14 * j)) (.n 3) j with hS
  have G : ∀ a ∈ prAtoms n, Good rd S W σ a := fun a ha ↦
    g (.atom a) (by rw [hbody]; exact List.mem_append_left _ (List.mem_map_of_mem ha))
  have hS1 : ∀ d off, Atom.load d (.n 1) off ∉ S := by
    intro d off h
    obtain ⟨i, -, hi⟩ := List.mem_map.mp h
    simp at hi
  have hR : ∀ j < n, _ := fun j hj ↦
    pr_round (j := j) hf
      (fun a ha ↦ G a (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ha⟩)))
      hS1 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      (c0 := (ms.getD j (0, 0)).1) (c2 := (ms.getD j (0, 0)).2)
      (by rw [p1]; exact (pairs_load hc (by omega)).1) (by rw [p1]; exact (pairs_load hc (by omega)).2)
      (by
        rw [p3, hW, prW_c, ← plainRun_getD (by omega) v hs, List.getD_eq_getElem _ _ (by rw [plainRun_length]; omega)]
        exact hp j _)
  -- the claims
  have hcl : ∀ j ≤ n, σ (.n (prc j)) = (plainRun (ms.take j) v s).2.1 := by
    intro j
    induction j with
    | zero => intro _; rw [show prc 0 = 2 from rfl, p2]; rfl
    | succ j ih =>
      intro hj
      obtain ⟨-, -, -, -, -, h7, -⟩ := hR j (by omega)
      rw [show prc (j + 1) = 14 + 14 * j + 7 by simp [prc]; omega, h7, ih (by omega), hW, prW_c,
        plainRun_take_succ (by omega) v hs]
  have tl : ∀ a ∈ prTail n, Good rd S W σ a := fun a ha ↦ G a (List.mem_append_right _ ha)
  have t8 : σ (.n (14 * n + 8)) = σ (.n (14 * n + 2)) := tl (.copy _ _) (by simp [prTail])
  have t9 : σ (.n (14 * n + 9)) = word (2 ^ (2 * n)) 0 := tl (.const _ _) (by simp [prTail])
  have t10 : σ (.n (14 * n + 10)) = σ (.n 1) * σ (.n (14 * n + 9)) :=
    good_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (tl (.mul _ _ _) (by simp [prTail]))
  have t11 : σ (.n (14 * n + 11)) = σ (.n (14 * n + 10)) := tl (.copy _ _) (by simp [prTail])
  have t12 : σ (.n (14 * n + 12)) = σ (.n (14 * n + 7)) := tl (.copy _ _) (by simp [prTail])
  have tok : σ (.n (14 * n + 2)) = 0 := by
    obtain ⟨-, -, -, -, ht, -⟩ := hR (n - 1) (by omega)
    rw [show 14 * n + 2 = 14 + 14 * (n - 1) + 2 by omega, ht, hW, prW_t]
  refine ⟨σ, (prAtoms n).map Ev.atom, prRet n, by rw [hpar]; simp [p0, p1, p2, p3, p4, hl], by
    rw [hbody]; exact walk_atoms σ _ _, ?_, ?_, ?_, fun i hi ↦ ?_⟩
  · simp only [prRet, List.map_cons, List.map_nil]
    rw [t8, tok, t11, t10, t9, p1, word_two_pow hn64, t12,
      show 14 * n + 7 = prc n by simp [prc, Nat.pos_iff_ne_zero.mp hn]; omega, hcl n le_rfl,
      List.take_of_length_le (by omega)]
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨j, hj, ha⟩ := List.mem_flatMap.mp ha
      exact (hR j (List.mem_range.mp hj)).2.2.2.2.2.2 a ha
    · have hm := ha
      simp only [prTail, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact holds_of_pure rfl (tl _ hm)
      · exact holds_of_pure rfl (tl _ hm)
      · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (tl _ hm)
      · exact holds_of_pure rfl (tl _ hm)
      · exact holds_of_pure rfl (tl _ hm)
  · intro k hk
    obtain rfl : k = 0 := by simp at hk; omega
    have H := pr_chain (σ := σ) (ms := ms) (v := v) hs (fun i hi ↦ by
      obtain ⟨e1, e4, ec, ed, -⟩ := hR i (by omega)
      exact ⟨e1, e4, by rw [ec, hW, prW_c], by rw [ed, hW, prW_d]⟩) n 0 (by omega)
    rw [← List.range_eq_range'] at H
    exact H
  · obtain ⟨e1, e4, -⟩ := hR i hi
    simp only [PermSpec.out, PermSpec.pend, prSpec, prP, List.map_cons, List.map_nil, e1, e4, dsObserve]

/-! ## The two specializations -/

private kernel_rfl plain4_body : (Fn.«keccak_plain_rounds__L4».core).body = (prAtoms 4).map .atom ++ [.ret (prRet 4)]
private kernel_rfl plain6_body : (Fn.«keccak_plain_rounds__L6».core).body = (prAtoms 6).map .atom ++ [.ret (prRet 6)]

private theorem plain4_chk : chk 5 (Fn.«keccak_plain_rounds__L4».core).body = some (14 * 4 + 13) := by
  decide +kernel

private theorem plain6_chk : chk 5 (Fn.«keccak_plain_rounds__L6».core).body = some (14 * 6 + 13) := by
  decide +kernel

private theorem plain4_stores : storesOf 5 (Fn.«keccak_plain_rounds__L4».core).body =
    (List.range 4).map fun j ↦ .load (.n (14 + 14 * j)) (.n 3) j := by
  decide +kernel

private theorem plain6_stores : storesOf 5 (Fn.«keccak_plain_rounds__L6».core).body =
    (List.range 6).map fun j ↦ .load (.n (14 + 14 * j)) (.n 3) j := by
  decide +kernel

private kernel_rfl plain4Chains_eq : plain4Chains = [(List.range 4).map prSpec]
private kernel_rfl plain6Chains_eq : plain6Chains = [(List.range 6).map prSpec]

/-- The specializations' chains, their callers' tags none. -/
theorem kChains_plain : kChains (plainName 4) = plain4Chains ∧ kExt (plainName 4) = [] ∧
    kChains (plainName 6) = plain6Chains ∧ kExt (plainName 6) = [] := by
  have h : ∀ q ∈ plainFam, kChains q.f = q.cs ∧ kExt q.f = q.ext := fun q hq ↦
    kChains_of_mem q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq)))))
  obtain ⟨h4, e4⟩ := h _ (by rw [plainFam]; exact List.mem_cons_self)
  obtain ⟨h6, e6⟩ := h _ (by rw [plainFam]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨h4, e4, h6, e6⟩

/-- A specialization's node whose chain writes the Spec's words from `S` satisfies `KD`. -/
theorem kd_plain {n : ℕ} (hn : n = 4 ∨ n = 6) {σ : Val} {S : KeccakState}
    (h : ChainsData σ (fun _ ↦ S) (kChains (plainName n))) : KD (plainName n) σ := by
  obtain ⟨-, e4, -, e6⟩ := kChains_plain
  refine ⟨⟨_, h⟩, fun _ a ha ↦ ?_⟩
  rcases hn with rfl | rfl
  · rw [e4] at ha; simp at ha
  · rw [e6] at ha; simp at ha

/-- A leaf node satisfying `KD`, valid, of a free function, satisfies `exKT`. -/
theorem exKT_leaf {f : FnId} (hg : ExactOk f) {rd : Reader} {σ : Val} {args rets : List E}
    (hv : (Memory.Tree.node f σ [] []).Valid coreProgram rd args rets) (hK : KD f σ) : exKT rd (.node f σ [] []) :=
  ⟨every_exact_of_ok hg hv rfl, Tree.every_node.mpr ⟨hK, trivial⟩⟩

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The plain rounds over the pack's first four coordinates, complete**, by a node whose chain writes the Spec's
words from the state after the layers' squeeze. -/
theorem plain4_completeKS (h : D.Ok) {K : ℕ} (hT : TotalLe coreProgram fs (plainName 4) fun _ ↦ K)
    (κ curE rhoE wtsE zvE slE tbE : ℕ) :
    CompleteAtDTBR fs cert κ (plainName 4) (D.lin curE rhoE wtsE zvE slE tbE)
      [0, ptr (curE + D.lcur 12), D.v0, ptr zvE, ptr tbE]
      (Returns [0, ptr (curE + D.lcur 12 + 8 + 2 * 0), (plainRun (D.ms.take (4 + 0)) D.v0 D.g.2).2.1])
      (fun rd t ↦ exKT rd t ∧ ∃ σ, t = .node (plainName 4) σ [] [] ∧
        ChainsData σ (fun _ ↦ D.g.2.state) (kChains (plainName 4)) ∧
        ∀ i < 4, (prSpec i).out σ (prSt (D.ms.take 4) D.v0 D.g.2 i).state = prP (D.ms.take 4) D.v0 D.g.2 i) K := by
  have hτ := h.1
  have hxl := xs_length h
  have hpl := point_length h
  have hml := ms_length h
  obtain ⟨hk4, -, -, -⟩ := kChains_plain
  refine (completeAtDTBR_of_leafNode (fs := fs) (cert := cert) find_plain4 plain4_leafOk κ hT
    (Q := fun _ σ ↦ ChainsData σ (fun _ ↦ D.g.2.state) (kChains (plainName 4)) ∧
      ∀ i < 4, (prSpec i).out σ (prSt (D.ms.take 4) D.v0 D.g.2 i).state = prP (D.ms.take 4) D.v0 D.g.2 i)
    fun rd hlow hmem ↦ ?_).monoV le_rfl fun rd t _ hv ⟨σ, ht, hQ, hO⟩ ↦ ?_
  · have hX := memL_entry hmem lin_mem.1
    have hZ := memL_entry hmem lin_mem.2
    have h1 := (pairs_split (k := 4) (by omega) (xs_ms h hX).1).1
    have h2 := (list_split (k := 4) (by omega) hZ).1
    rw [← run_take h (by omega)] at h2
    obtain ⟨σ, es, vs, hp, hw, hr, hes, hQ, hO⟩ := pr_node (n := 4) (by norm_num) (by norm_num) rfl plain4_body
      plain4_chk plain4_stores hlow.free_eq 0 (ptr (curE + D.lcur 12)) D.v0 (ptr zvE) (ptr tbE)
      (s := D.g.2) rfl (by simp; omega) h1 h2
    refine ⟨σ, es, vs, hp, hw, ?_, hes, fun A hA ↦ ?_, by rw [hk4, plain4Chains_eq]; exact hQ, hO⟩
    · rw [hr, ptr_gen_pow]
    · have hall : (Out.ret es vs).All (EvLeafOk (plainLoad 4)) := by
        have := walk_leafOk (σ := σ) (Fn.«keccak_plain_rounds__L4».core).body plain4_leafOk
        rwa [hw] at this
      have h3 : σ (.n 1) = ptr (curE + D.lcur 12) := congrArg (·.getD 1 0) hp
      have h5 : σ (.n 3) = ptr zvE := congrArg (·.getD 3 0) hp
      rcases plain_loads hall A hA with ⟨off, ho, rfl⟩ | ⟨off, ho, rfl⟩
      · rw [h3, ← ptr_gen_pow]
        exact inR_entry lin_mem.1 (by omega)
      · rw [h5, show ptr zvE = ptr zvE * gen ^ 0 by simp]
        exact inR_entry lin_mem.2 (by omega)
  · subst ht
    exact ⟨exKT_leaf (.free plain4_exactFree) hv (kd_plain (.inl rfl) hQ), σ, rfl, hQ, hO⟩

/-- **The plain rounds over the pack's first four coordinates, complete** by trees of `exKT`. -/
theorem plain4_completeK (h : D.Ok) {K : ℕ} (hT : TotalLe coreProgram fs (plainName 4) fun _ ↦ K)
    (κ curE rhoE wtsE zvE slE tbE : ℕ) :
    CompleteAtDTBR fs cert κ (plainName 4) (D.lin curE rhoE wtsE zvE slE tbE)
      [0, ptr (curE + D.lcur 12), D.v0, ptr zvE, ptr tbE]
      (Returns [0, ptr (curE + D.lcur 12 + 8 + 2 * 0), (plainRun (D.ms.take (4 + 0)) D.v0 D.g.2).2.1])
      exKT K :=
  (plain4_completeKS h hT κ curE rhoE wtsE zvE slE tbE).mono le_rfl fun _ _ h ↦ h.1

/-- **The plain rounds over the slot, complete**, by a node whose chain writes the Spec's words from the state
after the opening's first `τ` rounds. -/
theorem plain6_completeKS (h : D.Ok) {K : ℕ} (hT : TotalLe coreProgram fs (plainName 6) fun _ ↦ K)
    (κ curE rhoE wtsE zvE slE tbE : ℕ) :
    CompleteAtDTBR fs cert κ (plainName 6) (D.lin curE rhoE wtsE zvE slE tbE)
      [0, ptr (curE + D.lcur 12 + 8 + 2 * (D.τ - 4)),
        (plainRun (D.ms.take (4 + (D.τ - 4))) D.v0 D.g.2).2.1, ptr zvE * gen ^ D.τ, ptr tbE]
      (Returns [0, ptr (curE + D.lcur 12 + 8 + 2 * (D.τ - 4)) * gen ^ 12, D.P.2.1])
      (fun rd t ↦ exKT rd t ∧ ∃ σ, t = .node (plainName 6) σ [] [] ∧
        ChainsData σ (fun _ ↦ (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.2.state) (kChains (plainName 6)) ∧
        ∀ i < 6, (prSpec i).out σ (prSt (D.ms.drop D.τ) ((plainRun (D.ms.take D.τ) D.v0 D.g.2).2.1)
          (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.2 i).state =
          prP (D.ms.drop D.τ) ((plainRun (D.ms.take D.τ) D.v0 D.g.2).2.1) (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.2 i)
      K := by
  have hτ := h.1
  have hxl := xs_length h
  have hpl := point_length h
  have hml := ms_length h
  obtain ⟨-, -, hk6, -⟩ := kChains_plain
  rw [show 4 + (D.τ - 4) = D.τ by omega,
    show curE + D.lcur 12 + 8 + 2 * (D.τ - 4) = curE + D.lcur 12 + 2 * D.τ by omega]
  refine (completeAtDTBR_of_leafNode (fs := fs) (cert := cert) find_plain6 plain6_leafOk κ hT
    (Q := fun _ σ ↦ ChainsData σ (fun _ ↦ (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.2.state)
      (kChains (plainName 6)) ∧
      ∀ i < 6, (prSpec i).out σ (prSt (D.ms.drop D.τ) ((plainRun (D.ms.take D.τ) D.v0 D.g.2).2.1)
        (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.2 i).state =
        prP (D.ms.drop D.τ) ((plainRun (D.ms.take D.τ) D.v0 D.g.2).2.1) (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.2 i)
    fun rd hlow hmem ↦ ?_).monoV le_rfl fun rd t _ hv ⟨σ, ht, hQ, hO⟩ ↦ ?_
  · have hX := memL_entry hmem lin_mem.1
    have hZ := memL_entry hmem lin_mem.2
    have h1 := (pairs_split (k := D.τ) (by omega) (xs_ms h hX).1).2
    rw [ptr_gen_pow] at h1
    have h2 := (list_split (k := D.τ) (by omega) hZ).2
    obtain ⟨hd1, hd2⟩ := run_drop h (n := D.τ) (by omega)
    rw [← hd1] at h2
    obtain ⟨σ, es, vs, hp, hw, hr, hes, hQ, hO⟩ := pr_node (n := 6) (by norm_num) (by norm_num) rfl plain6_body
      plain6_chk plain6_stores hlow.free_eq 0 (ptr (curE + D.lcur 12 + 2 * D.τ)) _ (ptr zvE * gen ^ D.τ)
      (ptr tbE) (plainRun_pend_nil _ _ _ rfl) (by simp; omega) h1 h2
    refine ⟨σ, es, vs, hp, hw, ?_, hes, fun A hA ↦ ?_, by rw [hk6, plain6Chains_eq]; exact hQ, hO⟩
    · rw [hr, hd2]
    · have hall : (Out.ret es vs).All (EvLeafOk (plainLoad 6)) := by
        have := walk_leafOk (σ := σ) (Fn.«keccak_plain_rounds__L6».core).body plain6_leafOk
        rwa [hw] at this
      have h3 : σ (.n 1) = ptr (curE + D.lcur 12 + 2 * D.τ) := congrArg (·.getD 1 0) hp
      have h5 : σ (.n 3) = ptr zvE * gen ^ D.τ := congrArg (·.getD 3 0) hp
      rcases plain_loads hall A hA with ⟨off, ho, rfl⟩ | ⟨off, ho, rfl⟩
      · rw [h3, show curE + D.lcur 12 + 2 * D.τ = curE + (D.lcur 12 + 2 * D.τ) by omega, ← ptr_gen_pow]
        exact inR_entry lin_mem.1 (by omega)
      · rw [h5]
        exact inR_entry lin_mem.2 (by omega)
  · subst ht
    exact ⟨exKT_leaf (.free plain6_exactFree) hv (kd_plain (.inr rfl) hQ), σ, rfl, hQ, hO⟩

/-- **The plain rounds over the slot, complete** by trees of `exKT`. -/
theorem plain6_completeK (h : D.Ok) {K : ℕ} (hT : TotalLe coreProgram fs (plainName 6) fun _ ↦ K)
    (κ curE rhoE wtsE zvE slE tbE : ℕ) :
    CompleteAtDTBR fs cert κ (plainName 6) (D.lin curE rhoE wtsE zvE slE tbE)
      [0, ptr (curE + D.lcur 12 + 8 + 2 * (D.τ - 4)),
        (plainRun (D.ms.take (4 + (D.τ - 4))) D.v0 D.g.2).2.1, ptr zvE * gen ^ D.τ, ptr tbE]
      (Returns [0, ptr (curE + D.lcur 12 + 8 + 2 * (D.τ - 4)) * gen ^ 12, D.P.2.1]) exKT K :=
  (plain6_completeKS h hT κ curE rhoE wtsE zvE slE tbE).mono le_rfl fun _ _ h ↦ h.1

end VkData

open LeanVM.Guest.EndExec

/-- **The rounds' tokens at the Spec's states**: a decoration of the rounds from `j` on from the state after `j`
rounds gives round `i`'s token its permutation's output. -/
theorem chainSp_pr {σ : Val} {ms : List (E × E)} {v : E} {s : Fs} (hs : s.pend = []) {sp : V → KeccakState}
    (hO : ∀ i < ms.length, (prSpec i).out σ (prSt ms v s i).state = prP ms v s i) :
    ∀ k j, j + k ≤ ms.length → ChainSp sp σ (prSt ms v s j).state ((List.range' j k).map prSpec) →
      ∀ i, j ≤ i → i < j + k → sp (prSpec i).t' = prP ms v s i
  | 0, _, _, _, _, _, h => by omega
  | k + 1, j, hk, h, i, hi, hik => by
    rw [List.range'_succ, List.map_cons] at h
    obtain ⟨h1, h2⟩ := h
    rw [hO j (by omega)] at h1 h2
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact h1
    · rw [← (show (prSt ms v s (j + 1)).state = prP ms v s j by rw [prSt_succ (by omega) v hs])] at h2
      exact chainSp_pr hs hO k (j + 1) (by omega) h2 i (by omega) (by omega)

/-- **A specialization's node, decorated over every heap**: its chain writing its sponges' words from the starting
sponge's state and its permutations' outputs the Spec's, from that state at `fs0` to the last output at the
returned token. -/
theorem plain_kspec {q : ChainFn} (hq : q ∈ vkChainFns) {n : ℕ} (hn : 0 < n) (hqc : q.cs = [(List.range n).map prSpec])
    (hqe : q.ext = []) (hnf : q.f ∉ freeFns) (hspine : ∀ p ∈ q.cs.flatten, p.atom ∈ Bridge.spine q.fn.body)
    (hkeep : ∀ v ∈ chainKeep q.cs, guestTk q.f v = false) (htok : ∀ v ∈ chainsToks q.cs, guestTk q.f v = true)
    (hnodup : (chainsToks q.cs).Nodup) (hret : V.n (14 * n + 8) ∉ chainsToks q.cs)
    (hpar : q.fn.params = [.n 0, .n 1, .n 2, .n 3, .n 4])
    (hbody : q.fn.body = (prAtoms n).map .atom ++ [.ret (prRet n)])
    (htkp : ∀ i ∈ [1, 2, 3, 4, 14 * n + 11, 14 * n + 12], guestTk q.f (.n i) = false)
    (hloads : tokLoads (guestTk q.f) q.fn.body = [])
    (hcopies : tokCopies (guestTk q.f) q.fn.body = [(.n (14 * n + 8), .n (14 * n + 2))])
    {σ : Val} {rd : Reader} {args rets : List E} (hv : (Memory.Tree.node q.f σ [] []).Valid coreProgram rd args rets)
    {ms : List (E × E)} {v : E} {s : Fs} (hs : s.pend = []) (hml : ms.length = n)
    (hcd : ChainsData σ (fun _ ↦ s.state) q.cs)
    (hO : ∀ i < n, (prSpec i).out σ (prSt ms v s i).state = prP ms v s i) :
    (Memory.Tree.node q.f σ [] []).KSpecHs coreProgram guestTk []
      (fun ins outs ↦ ins 0 = s.state ∧ outs 0 = prP ms v s (n - 1)) := by
  intro H _
  set base : V → KeccakState := fun w ↦ if w = .n (14 * n + 8) then prP ms v s (n - 1) else zeroState
  set sp := spOf (chainsSpL σ (fun _ ↦ s.state) 0 q.cs) base with hspdef
  have hsp : ChainsSp sp σ (fun _ ↦ s.state) q.cs := chainsSp_spOf hnodup base
  have hq0 := (vkChainFns_spec q hq).1
  -- the decoration's values
  have hc0 := hsp 0 (by simp [hqc])
  simp only [hqc, List.getElem_cons_zero] at hc0
  have hs0 : sp (.n 0) = s.state := by
    have := hc0.1 (prSpec 0) (by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [List.range_succ_eq_map])
    simpa [prSpec, prt] using this
  have hlast : sp (.n (14 * n + 2)) = prP ms v s (n - 1) := by
    have h := chainSp_pr (sp := sp) hs (fun i hi ↦ hO i (by omega)) n 0 (by omega)
      (by rw [← List.range_eq_range']; exact hc0.2) (n - 1) (by omega) (by omega)
    rw [show 14 * n + 2 = 14 + 14 * (n - 1) + 2 by omega]
    exact h
  have hret8 : sp (.n (14 * n + 8)) = prP ms v s (n - 1) := by
    rw [hspdef, spOf_base (by rw [chainsSpL_keys]; exact hret)]
    simp [base]
  refine ⟨.node sp [] [], fun ins outs ⟨hi, ho⟩ ↦ ?_⟩
  obtain ⟨fn', hf', -, es, vs, hw, -, -, hkv⟩ := hv
  have hfn : fn' = q.fn := Option.some.inj (hf'.symm.trans hq0)
  subst hfn
  have hw' := hw
  rw [hbody, walk_atoms σ _ _, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  rw [Tree.KSpec]
  refine ⟨KNode.of_chainFn hq hnf hspine hkeep htok (fun a ha ↦ by simp [hqe] at ha)
    (fun _ a ha ↦ by simp [hqe] at ha) hcd hsp, q.fn, _, _, hf', hw, fun i p hip ht ↦ ?_, fun i p hip ht ↦ ?_,
    fun x y hx ht ↦ ?_, fun x p off hx ht ↦ ?_, ?_⟩
  · rw [hpar] at hip
    match i, hip with
    | 0, hip =>
      cases Option.some.inj hip
      rw [hs0, hi]
    | 1, hip => cases Option.some.inj hip; exact absurd ht (by rw [htkp 1 (by simp)]; decide)
    | 2, hip => cases Option.some.inj hip; exact absurd ht (by rw [htkp 2 (by simp)]; decide)
    | 3, hip => cases Option.some.inj hip; exact absurd ht (by rw [htkp 3 (by simp)]; decide)
    | 4, hip => cases Option.some.inj hip; exact absurd ht (by rw [htkp 4 (by simp)]; decide)
  · simp only [prRet] at hip
    match i, hip with
    | 0, hip =>
      cases Option.some.inj hip
      rw [hret8, ho]
    | 1, hip => cases Option.some.inj hip; exact absurd ht (by rw [htkp (14 * n + 11) (by simp)]; decide)
    | 2, hip => cases Option.some.inj hip; exact absurd ht (by rw [htkp (14 * n + 12) (by simp)]; decide)
  · have := mem_tokCopies hw hx ht
    rw [hcopies, List.mem_singleton, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [hret8, hlast]
  · have := mem_tokLoads hw hx ht
    rw [hloads] at this
    exact absurd this List.not_mem_nil
  · cases hc : calls ((prAtoms n).map Ev.atom) with
    | nil => rw [Tree.KSpecKids]; trivial
    | cons c cs => rw [hc] at hkv; exact hkv.elim


/-- **A node calling nothing, loading no token, makes no token access.** -/
theorem accs_nil_of_tokLoads {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hld : tokLoads (guestTk f) fn.body = []) {σ : Val} {rd : Reader} {args rets : List E}
    (hv : (Memory.Tree.node f σ [] []).Valid coreProgram rd args rets) :
    (Memory.Tree.node f σ [] []).accs coreProgram guestTk = [] := by
  refine (accs_noLoad hv fun e he ↦ ?_).trans rfl
  obtain ⟨fn', hf', -, es, vs, hw, -⟩ := hv
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  rw [Memory.events_node hf hw] at he
  cases e with
  | atom a =>
    cases a with
    | load d p off =>
      show guestTk f d = false
      cases ht : guestTk f d
      · rfl
      · have := mem_tokLoads hw he ht
        rw [hld] at this
        exact absurd this List.not_mem_nil
    | _ => exact trivial
  | _ => exact trivial

theorem q4_mem : (⟨fn_idx% «keccak_plain_rounds__L4», fn% «keccak_plain_rounds__L4», [], plain4Chains, plain4Need⟩ :
    ChainFn) ∈ vkChainFns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (by rw [plainFam]; exact List.mem_cons_self)))))

theorem q6_mem : (⟨fn_idx% «keccak_plain_rounds__L6», fn% «keccak_plain_rounds__L6», [], plain6Chains, plain6Need⟩ :
    ChainFn) ∈ vkChainFns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (by rw [plainFam]; exact List.mem_cons_of_mem _ List.mem_cons_self)))))

private theorem plain4_facts :
    (∀ p ∈ plain4Chains.flatten, p.atom ∈ Bridge.spine (fn% «keccak_plain_rounds__L4»).body) ∧
    (∀ v ∈ chainKeep plain4Chains, guestTk fn_idx% «keccak_plain_rounds__L4» v = false) ∧
    (∀ v ∈ chainsToks plain4Chains, guestTk fn_idx% «keccak_plain_rounds__L4» v = true) ∧
    (chainsToks plain4Chains).Nodup ∧ V.n (14 * 4 + 8) ∉ chainsToks plain4Chains ∧
    (∀ i ∈ [1, 2, 3, 4, 14 * 4 + 11, 14 * 4 + 12], guestTk fn_idx% «keccak_plain_rounds__L4» (.n i) = false) ∧
    tokLoads (guestTk fn_idx% «keccak_plain_rounds__L4») (fn% «keccak_plain_rounds__L4»).body = [] ∧
    tokCopies (guestTk fn_idx% «keccak_plain_rounds__L4») (fn% «keccak_plain_rounds__L4»).body =
      [(.n (14 * 4 + 8), .n (14 * 4 + 2))] := by
  decide +kernel

private theorem plain6_facts :
    (∀ p ∈ plain6Chains.flatten, p.atom ∈ Bridge.spine (fn% «keccak_plain_rounds__L6»).body) ∧
    (∀ v ∈ chainKeep plain6Chains, guestTk fn_idx% «keccak_plain_rounds__L6» v = false) ∧
    (∀ v ∈ chainsToks plain6Chains, guestTk fn_idx% «keccak_plain_rounds__L6» v = true) ∧
    (chainsToks plain6Chains).Nodup ∧ V.n (14 * 6 + 8) ∉ chainsToks plain6Chains ∧
    (∀ i ∈ [1, 2, 3, 4, 14 * 6 + 11, 14 * 6 + 12], guestTk fn_idx% «keccak_plain_rounds__L6» (.n i) = false) ∧
    tokLoads (guestTk fn_idx% «keccak_plain_rounds__L6») (fn% «keccak_plain_rounds__L6»).body = [] ∧
    tokCopies (guestTk fn_idx% «keccak_plain_rounds__L6») (fn% «keccak_plain_rounds__L6»).body =
      [(.n (14 * 6 + 8), .n (14 * 6 + 2))] := by
  decide +kernel

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The plain rounds over the pack's first four coordinates, complete**, by trees of `exKT` decorated over every
heap from the state after the layers' squeeze at `fs0` to the state after the opening's first four rounds at the
returned token. -/
theorem plain4_completeKSH (h : D.Ok) {K : ℕ} (hT : TotalLe coreProgram fs (plainName 4) fun _ ↦ K)
    (κ curE rhoE wtsE zvE slE tbE : ℕ) :
    CompleteAtDTBR fs cert κ (plainName 4) (D.lin curE rhoE wtsE zvE slE tbE)
      [0, ptr (curE + D.lcur 12), D.v0, ptr zvE, ptr tbE]
      (Returns [0, ptr (curE + D.lcur 12 + 8 + 2 * 0), (plainRun (D.ms.take (4 + 0)) D.v0 D.g.2).2.1])
      (fun rd t ↦ exKT rd t ∧ t.KSpecHs coreProgram guestTk []
        (fun ins outs ↦ ins 0 = D.g.2.state ∧ outs 0 = prP (D.ms.take 4) D.v0 D.g.2 3) ∧
        t.accs coreProgram guestTk = []) K := by
  have hml := ms_length h
  have hτ := h.1
  obtain ⟨hsp, hkp, htk, hnd, hr, htkp, hld, hcp⟩ := plain4_facts
  obtain ⟨hk4, -, -, -⟩ := kChains_plain
  refine (plain4_completeKS h hT κ curE rhoE wtsE zvE slE tbE).monoV le_rfl
    fun rd t _ hv ⟨hx, σ, ht, hQ, hO⟩ ↦ ⟨hx, ?_, ?_⟩
  all_goals subst ht
  rotate_left
  · exact accs_nil_of_tokLoads (f := plainName 4) find_plain4 hld hv
  rw [hk4] at hQ
  exact plain_kspec q4_mem (n := 4) (by norm_num) plain4Chains_eq rfl (by decide +kernel) hsp hkp htk hnd hr rfl
    plain4_body htkp hld hcp hv (ms := D.ms.take 4) rfl (by simp; omega) hQ hO

/-- **The plain rounds over the slot, complete**, by trees of `exKT` decorated over every heap from the state after
the opening's first `τ` rounds at `fs0` to the state after its last at the returned token. -/
theorem plain6_completeKSH (h : D.Ok) {K : ℕ} (hT : TotalLe coreProgram fs (plainName 6) fun _ ↦ K)
    (κ curE rhoE wtsE zvE slE tbE : ℕ) :
    CompleteAtDTBR fs cert κ (plainName 6) (D.lin curE rhoE wtsE zvE slE tbE)
      [0, ptr (curE + D.lcur 12 + 8 + 2 * (D.τ - 4)),
        (plainRun (D.ms.take (4 + (D.τ - 4))) D.v0 D.g.2).2.1, ptr zvE * gen ^ D.τ, ptr tbE]
      (Returns [0, ptr (curE + D.lcur 12 + 8 + 2 * (D.τ - 4)) * gen ^ 12, D.P.2.1])
      (fun rd t ↦ exKT rd t ∧ t.KSpecHs coreProgram guestTk []
        (fun ins outs ↦ ins 0 = (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.2.state ∧
          outs 0 = prP (D.ms.drop D.τ) ((plainRun (D.ms.take D.τ) D.v0 D.g.2).2.1)
            (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.2 5) ∧ t.accs coreProgram guestTk = []) K := by
  have hml := ms_length h
  have hτ := h.1
  obtain ⟨hsp, hkp, htk, hnd, hr, htkp, hld, hcp⟩ := plain6_facts
  obtain ⟨-, -, hk6, -⟩ := kChains_plain
  refine (plain6_completeKS h hT κ curE rhoE wtsE zvE slE tbE).monoV le_rfl
    fun rd t _ hv ⟨hx, σ, ht, hQ, hO⟩ ↦ ⟨hx, ?_, ?_⟩
  all_goals subst ht
  rotate_left
  · exact accs_nil_of_tokLoads (f := plainName 6) find_plain6 hld hv
  rw [hk6] at hQ
  exact plain_kspec q6_mem (n := 6) (by norm_num) plain6Chains_eq rfl (by decide +kernel) hsp hkp htk hnd hr rfl
    plain6_body htkp hld hcp hv (plainRun_pend_nil _ _ _ rfl) (by simp; omega) hQ hO

end VkData

end
end LeanVM.Guest.B1.VerifySub
