/-
  LeanVM.Guest.B1.Fs.SqueezePointKNode

  `squeeze_point_from`'s node at every re-choice of its tokens and temporaries (`KNode`), decorated (`Tree.KSpec`),
  and complete by that node.
-/

module

public import LeanVM.Guest.B1.Fs.SqueezePointKeccak
public import LeanVM.Guest.B1.Fs.LeafPlaced
public import LeanVM.Guest.B1.Common.KNodeStraight

/-!
# `squeeze_point_from`, decorated

Its token parameter has the incoming state `S`, round `i`'s token the state after `i + 1` squeezes, the returned
copy the last (`spfSp`). Its `KECCAK`s read, besides the path and the tokens, each round's challenge and second cell
(`SpfD`), data values a re-choice keeps (`SpfKinds`): `spf_knode`, `spf_kspec`.

`spf_kidBK`: the callee complete within its bound by the node of the honest valuation (`spfVal`: each round's
permutation writing its sponge's words, every token `t'`), decorated for any heap and any states the caller passes
with the parameter's `S`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- The sponge's state after `i` squeezes from `S`. -/
def spfSt (S : KeccakState) (i : ℕ) : KeccakState := ((⟨S, []⟩ : Fs).squeezeN i).2.state

/-- **`squeeze_point_from__L{n}`'s decoration** from the incoming state `S`: the parameter token `S`, round `i`'s
token `3i + 8` the state after `i + 1` squeezes, the returned copy `3n + 3` the last. -/
def spfSp (n : ℕ) (S : KeccakState) (v : V) : KeccakState :=
  if v.idx = 0 then S else if v.idx = 3 * n + 3 then spfSt S (n - 1) else spfSt S ((v.idx - 5) / 3)

/-- The kinds the node needs: its tokens tokens, its parameters' other words, loaded values and second cells
data. -/
def SpfKinds (tk : FnId → V → Bool) (n : ℕ) : Prop :=
  tk (spfName n) (.n 0) = true ∧ tk (spfName n) (.n 1) = false ∧ tk (spfName n) (.n 2) = false ∧
    ∀ i < n - 1, tk (spfName n) (.n (3 * i + 6)) = false ∧ tk (spfName n) (.n (3 * i + 7)) = false ∧
      tk (spfName n) (.n (3 * i + 8)) = true

/-- Its data: each round's challenge and second cell those of the sponge after `i` squeezes from `S`. -/
def SpfD (n : ℕ) (S : KeccakState) (σ : Val) : Prop :=
  ∀ i < n - 1, σ (.n (3 * i + 6)) = challengeOf ((⟨S, []⟩ : Fs).squeezeN i).2.perm ∧
    σ (.n (3 * i + 7)) = powCell ((⟨S, []⟩ : Fs).squeezeN i).2.perm

theorem spf_shape {n : ℕ} (hn : n ∈ spfDeployed) :
    ∃ fn, coreProgram.find? (spfName n) = some fn ∧ fn.params = [.n 0, .n 1, .n 2] ∧ fn.body = spfBody n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
  rw [List.mem_range] at hi
  exact coreRunB_shape spf_family (i := i) (by simpa using hi)

theorem spf_not_free : ∀ n ∈ spfDeployed, spfName n ∉ freeFns := by decide +kernel

theorem spf_six {n : ℕ} (hn : n ∈ spfDeployed) : 6 ≤ n := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hn
  omega

theorem spf_round_mem {n i : ℕ} (hi : i < n - 1) {a : Atom} (ha : a ∈ spfRound i) : a ∈ spfAtoms n := by
  simp only [spfAtoms, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨i, hi, ha⟩)

theorem spfSp_tok {n i : ℕ} (S : KeccakState) (hi : i < n - 1) : spfSp n S (.n (3 * i + 8)) = spfSt S (i + 1) := by
  have := hi
  simp only [spfSp]
  split_ifs <;> first | (exfalso; omega) | exact congrArg (spfSt S) (by omega)

/-- **`squeeze_point_from__L{n}` is `KNode`** on its decoration from `S`, its rounds' challenges and second cells the
Spec's. -/
theorem spf_knode {n : ℕ} (hn : n ∈ spfDeployed) {tk : FnId → V → Bool} {σ : Val} {S : KeccakState}
    (hK : SpfKinds tk n) (hD : SpfD n S σ) : KNode coreProgram tk (spfName n) σ (spfSp n S) [] := by
  obtain ⟨fn0, hf0, hp0, hb0⟩ := spf_shape hn
  have hb1 : fn0.body = (spfAtoms n).map .atom ++ [.ret [.n (3 * n + 3)]] := hb0
  refine KNode.of_exactAt (spf_not_free n hn) (SpfD n S) hD (fun σ' hσ hd i hi => ?_)
    fun σ' rdm rd fn es vs hf hw hes hd hnm => ?_
  · have hl : Atom.load (.n (3 * i + 6)) (.n 2) (i + 1) ∈ spfAtoms n := spf_round_mem hi (by simp [spfRound])
    have hk : Atom.keccak spfMsgs (spfTok i) [.n (3 * i + 6), .n (3 * i + 7), .n (3 * i + 8)] 0 fsFlags ∈
        spfAtoms n := spf_round_mem hi (by simp [spfRound])
    rw [hσ _ (hK.2.2.2 i hi).1 (not_mem_temps_of_atom hf0 hb1 hl (by simp [atomUses])),
      hσ _ (hK.2.2.2 i hi).2.1 (not_mem_temps_of_atom hf0 hb1 hk (by simp [atomUses]))]
    exact hd i hi
  · rw [hf0] at hf
    cases hf
    have hw0 := hw
    rw [hb0, spfBody, walk_atoms_ret] at hw0
    obtain ⟨rfl, rfl⟩ := Out.ret.inj hw0
    refine spf_keccakExact_ofV hf0 hb0 hw hes (fun i hi => (hd i hi).1) ?_ (fun i hi => ?_) fun i hi => (hd i hi).2
    · have h := hnm (.n 0) hK.1 (Or.inl (by rw [hp0]; simp))
      rwa [spfSp, ite_eq_left rfl] at h
    · have hk : Atom.keccak spfMsgs (spfTok i) [.n (3 * i + 6), .n (3 * i + 7), .n (3 * i + 8)] 0 fsFlags ∈
          spfAtoms n := spf_round_mem hi (by simp [spfRound])
      have h := hnm (.n (3 * i + 8)) (hK.2.2.2 i hi).2.2
        (Or.inr ⟨.atom _, List.mem_map_of_mem hk, by simp [Ev.uses, atomUses]⟩)
      rwa [spfSp_tok S hi] at h

/-- **`squeeze_point_from__L{n}`'s node decorated**: on its states from `S`, its parameter's state `S`, its
returned token's the last squeeze's. -/
theorem spf_kspec {n : ℕ} (hn : n ∈ spfDeployed) {tk : FnId → V → Bool} {H : K → KeccakState} {σ : Val}
    {S : KeccakState} {ins outs : ℕ → KeccakState} (hK : SpfKinds tk n) (hD : SpfD n S σ) (hin : ins 0 = S)
    (hout : outs 0 = spfSt S (n - 1)) :
    (Memory.Tree.node (spfName n) σ [] []).KSpec coreProgram tk H (.node (spfSp n S) [] []) ins outs := by
  obtain ⟨fn0, hf0, hp0, hb0⟩ := spf_shape hn
  have h6 := spf_six hn
  refine kspec_straight (spf_knode hn hK hD) hf0 (by rw [hb0, spfBody]; exact walk_atoms_ret σ _ _)
    (fun i p hp ht => ?_) (fun i p hp _ => ?_) (fun x y hxy _ => ?_) fun x p off hx => ?_
  · rw [hp0] at hp
    rcases i with _ | _ | _ | i
    · obtain rfl : V.n 0 = p := by simpa using hp
      rw [spfSp, ite_eq_left rfl, hin]
    · obtain rfl : V.n 1 = p := by simpa using hp
      rw [hK.2.1] at ht; exact absurd ht Bool.false_ne_true
    · obtain rfl : V.n 2 = p := by simpa using hp
      rw [hK.2.2.1] at ht; exact absurd ht Bool.false_ne_true
    · simp at hp
  · rcases i with _ | i
    · obtain rfl : V.n (3 * n + 3) = p := by simpa using hp
      simp only [spfSp]
      split_ifs <;> first | (exfalso; omega) | exact hout.symm
    · simp at hp
  · simp only [spfAtoms, spfRound, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false] at hxy
    rcases hxy with ((h | h | h | h) | ⟨i, -, h | h⟩) | h <;> cases h
    simp only [spfSp]
    split_ifs <;> first | (exfalso; omega) | exact congrArg (spfSt S) (by omega)
  · simp only [spfAtoms, spfRound, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false] at hx
    rcases hx with ((h | h | h | h) | ⟨i, hi, h | h⟩) | h <;> cases h
    · exact hK.2.1
    · exact (hK.2.2.2 i hi).1

/-! ## The honest node -/

/-- **The honest valuation** of `squeeze_point_from__L{n}` at the arguments `t`, `z`, `p` from `S`: round `i`'s
challenge and second cell those of the sponge after `i` squeezes, every token `t'`. -/
def spfVal (n : ℕ) (S : KeccakState) (t z p t' : E) (v : V) : E :=
  if v.idx = 0 then t else if v.idx = 1 then z else if v.idx = 2 then p else if v.idx = 3 then word 1 0
  else if v.idx < 6 then 0 else if v.idx = 3 * n + 3 then t'
  else if (v.idx - 6) % 3 = 0 then challengeOf ((⟨S, []⟩ : Fs).squeezeN ((v.idx - 6) / 3)).2.perm
  else if (v.idx - 6) % 3 = 1 then powCell ((⟨S, []⟩ : Fs).squeezeN ((v.idx - 6) / 3)).2.perm else t'

theorem spfVal_n {n k : ℕ} {S : KeccakState} {t z p t' : E} :
    spfVal n S t z p t' (.n k) = if k = 0 then t else if k = 1 then z else if k = 2 then p else if k = 3 then
      word 1 0 else if k < 6 then 0 else if k = 3 * n + 3 then t'
      else if (k - 6) % 3 = 0 then challengeOf ((⟨S, []⟩ : Fs).squeezeN ((k - 6) / 3)).2.perm
      else if (k - 6) % 3 = 1 then powCell ((⟨S, []⟩ : Fs).squeezeN ((k - 6) / 3)).2.perm else t' := rfl

theorem spfVal_challenge {n i : ℕ} (hi : i < n - 1) {S : KeccakState} {t z p t' : E} :
    spfVal n S t z p t' (.n (3 * i + 6)) = challengeOf ((⟨S, []⟩ : Fs).squeezeN i).2.perm := by
  rw [spfVal_n]
  split_ifs <;> first | (exfalso; omega) |
    exact congrArg (fun j => challengeOf ((⟨S, []⟩ : Fs).squeezeN j).2.perm) (by omega)

theorem spfVal_pow {n i : ℕ} {S : KeccakState} {t z p t' : E} :
    spfVal n S t z p t' (.n (3 * i + 7)) = powCell ((⟨S, []⟩ : Fs).squeezeN i).2.perm := by
  rw [spfVal_n]
  split_ifs <;> first | (exfalso; omega) |
    exact congrArg (fun j => powCell ((⟨S, []⟩ : Fs).squeezeN j).2.perm) (by omega)

theorem spfVal_tok {n i : ℕ} {S : KeccakState} {t z p t' : E} :
    spfVal n S t z p t' (.n (3 * i + 8)) = t' := by
  rw [spfVal_n]
  split_ifs <;> first | (exfalso; omega) | rfl

theorem spfVal_last {n : ℕ} (hn : 1 ≤ n) {S : KeccakState} {t z p t' : E} :
    spfVal n S t z p t' (.n (3 * n + 3)) = t' := by
  have := hn
  rw [spfVal_n]
  split_ifs <;> first | (exfalso; omega) | rfl

theorem spfVal_d {n : ℕ} {S : KeccakState} {t z p t' : E} : SpfD n S (spfVal n S t z p t') :=
  fun _ hi => ⟨spfVal_challenge hi, spfVal_pow⟩

/-- **The honest valuation's path holds** on a free reader whose point holds `z` and the Spec's challenges. -/
theorem spfVal_holds {n : ℕ} (hn : n ∈ spfDeployed) {S : KeccakState} {t z p t' : E} {rd : Reader}
    (hf : rd.free = true) (hr : ReadsAt rd p (z :: ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1)) :
    ∀ a ∈ spfAtoms n, a.Holds rd (spfVal n S t z p t') := by
  have h6 := spf_six hn
  have hp : spfVal n S t z p t' (.n 2) = p := rfl
  intro a ha
  simp only [spfAtoms, spfRound, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at ha
  rcases ha with ((rfl | rfl | rfl | rfl) | ⟨i, hi, rfl | rfl⟩) | rfl
  · show LoadHolds rd _ 0 _
    rw [hp]
    exact hr 0 (by simp)
  · rfl
  · rfl
  · rfl
  · exact ⟨rfl, by simp, Or.inl hf⟩
  · show LoadHolds rd _ (i + 1) _
    rw [hp, spfVal_challenge hi]
    have hlen : i + 1 < (z :: ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1).length := by
      rw [List.length_cons, Fs.squeezeN_length]; omega
    have h := hr (i + 1) hlen
    rw [List.getElem_cons_succ] at h
    rwa [Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (Fs.squeezeN_getElem? _ _ _ hi))] at h
  · show spfVal n S t z p t' (.n (3 * n + 3)) = spfVal n S t z p t' (.n (3 * n + 2))
    rw [spfVal_last (by omega), show 3 * n + 2 = 3 * (n - 2) + 8 by omega, spfVal_tok]

theorem spf_leafOk {n : ℕ} {fn : Fn} (hb : fn.body = spfBody n) :
    Lift.Stmt.leafOkList Lift.anyAtom fn.body = true := by
  rw [hb, spfBody, Lift.leafOkList_append]
  simp only [Bool.and_eq_true]
  refine ⟨?_, rfl⟩
  suffices h : ∀ as : List Atom, (∀ a ∈ as, atomUnplaced a = true) →
      Lift.Stmt.leafOkList Lift.anyAtom (as.map .atom) = true from h _ fun a ha => by
    simp only [spfAtoms, spfRound, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false] at ha
    rcases ha with ((rfl | rfl | rfl | rfl) | ⟨i, -, rfl | rfl⟩) | rfl <;> rfl
  intro as has
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, Lift.Stmt.leafOkList, Lift.Stmt.leafOk, Lift.anyAtom, Bool.and_true,
      has a List.mem_cons_self, Bool.true_and]
    exact ih fun b hb => has b (List.mem_cons_of_mem _ hb)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`squeeze_point_from__L{n}` complete by its honest node, decorated**: the first challenge and the Spec's
`n - 1` squeezes from `S` read at `p`; the tree the node of `spfVal`, its rounds' challenges and second cells the
Spec's (`SpfD`), so decorated from `S` on any heap. -/
theorem spf_kidBK {n : ℕ} (hn : n ∈ spfDeployed) (κ : ℕ) {B : ℕ}
    (hT : TotalLe coreProgram fs (spfName n) fun _ ↦ B) (S : KeccakState) (t t' z p : E) {Lin : Layout}
    (hR : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd p (z :: ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1)) :
    CompleteAtDTB fs cert κ (spfName n) Lin [t, z, p] (Returns [t'])
      (fun tr => tr = .node (spfName n) (spfVal n S t z p t') [] [] ∧ SpfD n S (spfVal n S t z p t')) B := by
  obtain ⟨fn0, hf0, hp0, hb0⟩ := spf_shape hn
  have h6 := spf_six hn
  refine completeRelB_of_leafT hf0 (spf_leafOk hb0) κ hT (by rw [hp0]; rfl)
    (by rw [hb0, spfBody]; exact walk_atoms_ret _ _ _) ?_ (fun rd hl hL e he => ?_) spfVal_d
  · show [spfVal n S t z p t' (.n (3 * n + 3))] = [t']
    rw [spfVal_last (by omega)]
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact spfVal_holds hn hl.free_eq (hR rd hl hL) a ha

end
end LeanVM.Guest.B1
