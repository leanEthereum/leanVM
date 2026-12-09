/-
  LeanVM.Guest.B1.Fs.SqueezePointKeccak

  `squeeze_point_from`'s `KECCAK`s are exact: each round's permutation continues the carried sponge.
-/

module

public import LeanVM.Guest.B1.Fs.PermKeccak
public import LeanVM.Guest.B1.Fs.Message
public import LeanVM.Guest.B1.Common.Family
import LeanVM.Guest.Memory.Tree

/-!
# `squeeze_point_from`'s chain

`squeeze_point_from__L{n}` is straight code (`spfBody n`, checked for the 25 deployed `n` by one
kernel evaluation, `spf_family`): it asserts `point[0] = first`, sets the padding run `3`, `4`, `5`,
then in round `i < n - 1` permutes the zero rate from the token `spfTok i` into the values
`3i + 6`, `3i + 7`, `3i + 8` and asserts `point[i + 1]` is the challenge `3i + 6`.

`squeeze_point_from_keccakExact`: a node whose path holds on a reader `rdm` of the memory, whose
point holds the Spec's challenges (`Fs.squeezeN`, from the state `S` its token names), whose
round tokens name the states after each squeeze and whose second cells are the permutations'
(`powCell`), has its `KECCAK`s exact on `rd`. Each round is `keccakExact_perm` on the sponge after
`i` squeezes.

Generic pieces: `walk_atoms_ret` (a body of atoms then a `ret`) and `keccakExactAt_of_find` (a
node's `KECCAK` atoms are those of its walk).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Guest.EndExec

@[expose] public section

/-! ## Generic pieces -/

/-- **A body of atoms then a `ret`** walks to its atoms. -/
theorem walk_atoms_ret (σ : Val) (vs : List V) :
    ∀ as : List Atom, walk σ (as.map .atom ++ [.ret vs]) = .ret (as.map Ev.atom) vs
  | [] => rfl
  | a :: as => by
    rw [List.map_cons, List.cons_append, walk, walk1, walk_atoms_ret σ vs as]
    rfl

/-- **A node's `KECCAK` atoms are those of its walk**: exact ones there make the node exact. -/
theorem keccakExactAt_of_find {f : FnId} {fn : Fn} {rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hf : coreProgram.find? f = some fn) (hw : walk σ fn.body = .ret es vs)
    (h : ∀ a, Ev.atom a ∈ es → a.isKeccak = true → KeccakExact rd σ a) :
    KeccakExactAt coreProgram rd f σ := by
  intro a ha
  rw [Memory.events_node hf hw] at ha
  cases hk : a.isKeccak
  · exact keccakExact_of_not hk
  · exact h a ha hk

/-! ## Squeezes of the carried sponge -/

/-- After `i + 1` squeezes the sponge is the permutation of the one after `i`, nothing waiting. -/
theorem Fs.squeezeN_succ_snd (i : ℕ) : ∀ s : Fs, (s.squeezeN (i + 1)).2 = ⟨(s.squeezeN i).2.perm, []⟩ := by
  induction i with
  | zero => intro s; simp only [Fs.squeezeN, Fs.squeeze]
  | succ i ih => intro s; rw [Fs.squeezeN, ih s.squeeze.2, Fs.squeezeN]

theorem Fs.squeezeN_length : ∀ (m : ℕ) (s : Fs), (s.squeezeN m).1.length = m
  | 0, _ => rfl
  | m + 1, s => by
    simp only [Fs.squeezeN, List.length_cons, Fs.squeezeN_length m s.squeeze.2]

/-- **Challenge `i` of a run of squeezes** is the challenge of the permutation after `i`. -/
theorem Fs.squeezeN_getElem? : ∀ (m : ℕ) (s : Fs) (i : ℕ), i < m →
    (s.squeezeN m).1[i]? = some (challengeOf (s.squeezeN i).2.perm)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, s, 0, _ => by simp only [Fs.squeezeN, Fs.squeeze, List.getElem?_cons_zero]
  | m + 1, s, i + 1, h => by
    simp only [Fs.squeezeN, List.getElem?_cons_succ]
    exact Fs.squeezeN_getElem? m s.squeeze.2 i (by omega)

/-- Nothing waits after a squeeze from a sponge with nothing waiting. -/
theorem Fs.squeezeN_pend (S : KeccakState) : ∀ i, ((⟨S, []⟩ : Fs).squeezeN i).2.pend = []
  | 0 => by simp only [Fs.squeezeN]
  | i + 1 => by rw [Fs.squeezeN_succ_snd]

/-! ## The template -/

/-- Round `i`'s incoming token: the parameter `0`, then the token the round before wrote. -/
def spfTok : ℕ → V
  | 0 => .n 0
  | i + 1 => .n (3 * i + 8)

/-- The message values of a squeeze: the padding run's zeros `4` and `5`. -/
def spfMsgs : List V := [.n 4, .n 4, .n 4, .n 4, .n 4, .n 4, .n 4, .n 5, .n 4]

/-- Round `i`: the permutation of the zero rate, then `point[i + 1]` asserted its challenge. -/
def spfRound (i : ℕ) : List Atom :=
  [.keccak spfMsgs (spfTok i) [.n (3 * i + 6), .n (3 * i + 7), .n (3 * i + 8)] 0 fsFlags,
    .load (.n (3 * i + 6)) (.n 2) (i + 1)]

/-- `squeeze_point_from__L{n}`'s atoms. -/
def spfAtoms (n : ℕ) : List Atom :=
  [.load (.n 1) (.n 2) 0, .const (.n 3) (word 1 0), .const (.n 4) (word 0 0), .const (.n 5) (word 0 0)] ++
    (List.range (n - 1)).flatMap spfRound ++ [.copy (.n (3 * n + 3)) (.n (3 * n + 2))]

/-- `squeeze_point_from__L{n}`'s body. -/
def spfBody (n : ℕ) : List Stmt := (spfAtoms n).map .atom ++ [.ret [.n (3 * n + 3)]]

/-- **The deployed `squeeze_point_from__L{n}` are the template.** -/
theorem spf_family : coreRunB (idxs% «squeeze_point_from__L» 6 31) (fun i ↦ spfName (i + 6))
    (shapeB [.n 0, .n 1, .n 2] fun i ↦ spfBody (i + 6)) = true := by
  decide +kernel

/-! ## The node lemma -/

/-- **A node of the template is exact**, from its values: on a path holding on `rdm`, its round `i`'s
challenge the one of the sponge after `i` squeezes from `S`, its incoming token naming `S`, round `i`'s token
naming the state after `i + 1` squeezes and its second cell the permutation's. -/
theorem spf_keccakExact_ofV {n : ℕ} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hb : fn.body = spfBody n) {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ) {S : KeccakState}
    (hc : ∀ i < n - 1, σ (.n (3 * i + 6)) = challengeOf ((⟨S, []⟩ : Fs).squeezeN i).2.perm)
    (hS : rd.TokenOf (σ (.n 0)) S)
    (htok : ∀ i < n - 1, rd.TokenOf (σ (.n (3 * i + 8))) ((⟨S, []⟩ : Fs).squeezeN (i + 1)).2.state)
    (hpow : ∀ i < n - 1, σ (.n (3 * i + 7)) = powCell ((⟨S, []⟩ : Fs).squeezeN i).2.perm) :
    KeccakExactAt coreProgram rd f σ := by
  have hw0 := hw
  rw [hb, spfBody, walk_atoms_ret] at hw0
  obtain ⟨rfl, -⟩ := Out.ret.inj hw0
  have hat : ∀ a ∈ spfAtoms n, a.Holds rdm σ := fun a ha ↦ hes (.atom a) (List.mem_map_of_mem ha)
  have h4 : σ (.n 4) = 0 := (hat (.const (.n 4) (word 0 0)) (by simp [spfAtoms])).trans word_zero
  have h5 : σ (.n 5) = 0 := (hat (.const (.n 5) (word 0 0)) (by simp [spfAtoms])).trans word_zero
  have hm : spfMsgs.map σ = permMsgs [] := by
    rw [permMsgs_eq [] (by simp)]
    simp [spfMsgs, h4, h5, pendCells]
  refine keccakExactAt_of_find hf hw fun a ha hk ↦ ?_
  obtain ⟨b, ha', he⟩ := List.mem_map.mp ha
  obtain rfl := Ev.atom.inj he
  simp only [spfAtoms, spfRound, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at ha'
  rcases ha' with ((rfl | rfl | rfl | rfl) | ⟨i, hi, rfl | rfl⟩) | rfl <;>
    simp [Atom.isKeccak] at hk
  -- Round `i`: the permutation of the sponge after `i` squeezes.
  have hpend := Fs.squeezeN_pend S i
  refine keccakExact_perm (s := ((⟨S, []⟩ : Fs).squeezeN i).2) (by simp [hpend]) (by rw [hpend]; exact hm)
    ?_ (hc i hi) (hpow i hi) ?_
  · cases i with
    | zero => exact hS
    | succ i => exact htok i (by omega)
  · have h := htok i hi
    rw [Fs.squeezeN_succ_snd] at h
    exact h

/-- Round `i`'s challenge is the one its point holds. -/
theorem spf_challenge {n : ℕ} {fn : Fn} (hb : fn.body = spfBody n) {rdm : Reader} {σ : Val} {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ) {S : KeccakState}
    (hout : ReadsAt rdm (σ (.n 2)) (σ (.n 1) :: ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1)) :
    ∀ i < n - 1, σ (.n (3 * i + 6)) = challengeOf ((⟨S, []⟩ : Fs).squeezeN i).2.perm := by
  intro i hi
  have hw0 := hw
  rw [hb, spfBody, walk_atoms_ret] at hw0
  obtain ⟨rfl, -⟩ := Out.ret.inj hw0
  have hl : LoadHolds rdm (σ (.n 2)) (i + 1) (σ (.n (3 * i + 6))) :=
    hes (.atom (.load (.n (3 * i + 6)) (.n 2) (i + 1))) (List.mem_map_of_mem (by
      simp only [spfAtoms, spfRound, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inr ⟨i, hi, by simp⟩)))
  have hlen : i + 1 < (σ (.n 1) :: ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1).length := by
    rw [List.length_cons, Fs.squeezeN_length]; omega
  have hr := hout (i + 1) hlen
  rw [List.getElem_cons_succ] at hr
  rw [loadHolds_unique hl hr]
  exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (Fs.squeezeN_getElem? _ _ _ hi))

/-- **A node of the template is exact**: on a path holding on `rdm`, its point holding the
challenges of `n - 1` squeezes from `S`, its incoming token naming `S`, round `i`'s token naming the
state after `i + 1` squeezes and its second cell the permutation's. -/
theorem spf_keccakExact_of {n : ℕ} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hb : fn.body = spfBody n) {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ) {S : KeccakState}
    (hout : ReadsAt rdm (σ (.n 2)) (σ (.n 1) :: ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1))
    (hS : rd.TokenOf (σ (.n 0)) S)
    (htok : ∀ i < n - 1, rd.TokenOf (σ (.n (3 * i + 8))) ((⟨S, []⟩ : Fs).squeezeN (i + 1)).2.state)
    (hpow : ∀ i < n - 1, σ (.n (3 * i + 7)) = powCell ((⟨S, []⟩ : Fs).squeezeN i).2.perm) :
    KeccakExactAt coreProgram rd f σ :=
  spf_keccakExact_ofV hf hb hw hes (spf_challenge hb hw hes hout) hS htok hpow

/-- **`squeeze_point_from`'s `KECCAK`s are exact**, at every deployed `n`: on a node whose path
holds on a reader `rdm` of the memory, whose point holds the Spec's challenges from the state `S`
its token names, whose round tokens name the states after each squeeze, whose second cells are the
permutations'. -/
theorem squeeze_point_from_keccakExact {n : ℕ} (hn : n ∈ spfDeployed) {fn : Fn}
    (hf : coreProgram.find? (spfName n) = some fn) {rdm rd : Reader} {σ : Val} {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ) {S : KeccakState}
    (hout : ReadsAt rdm (σ (.n 2)) (σ (.n 1) :: ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1))
    (hS : rd.TokenOf (σ (.n 0)) S)
    (htok : ∀ i < n - 1, rd.TokenOf (σ (.n (3 * i + 8))) ((⟨S, []⟩ : Fs).squeezeN (i + 1)).2.state)
    (hpow : ∀ i < n - 1, σ (.n (3 * i + 7)) = powCell ((⟨S, []⟩ : Fs).squeezeN i).2.perm) :
    KeccakExactAt coreProgram rd (spfName n) σ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
  rw [List.mem_range] at hi
  obtain ⟨fn', hf', -, hb⟩ := coreRunB_shape spf_family (i := i) (by simpa using hi)
  rw [hf] at hf'
  obtain rfl := Option.some.inj hf'
  exact spf_keccakExact_of hf hb hw hes hout hS htok hpow

end
end LeanVM.Guest.B1
