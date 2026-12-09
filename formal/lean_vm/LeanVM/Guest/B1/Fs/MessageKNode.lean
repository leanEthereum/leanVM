/-
  LeanVM.Guest.B1.Fs.MessageKNode

  `opening_message`'s node at every re-choice of its tokens and temporaries (`KNode`), and decorated
  (`Tree.KSpec`).
-/

module

public import LeanVM.Guest.B1.Fs.MessageKeccak
public import LeanVM.Guest.B1.Common.KNodeStraight

/-!
# `opening_message`, decorated

`opening_message__L{n}_L1` (`omBody n`) loads scalar `k` of its message (word `k`, then the nonce) into
`omLd k`, absorbs four a block and permutes. Its token parameter has the incoming state `S`, block `j`'s token
`20 + 15j` the state after it, the last block's token and its returned copy the message's state (`omSp`). Its
`KECCAK`s read, besides the path and the tokens, the loaded scalars, the returned challenge and second cell and the
non-last blocks' cells (`OmD`), data values a re-choice keeps (`OmKinds`): `om_knode`, `om_kspec`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Guest.EndExec

@[expose] public section

/-- The value scalar `k` is loaded into. -/
def omLd (k : ℕ) : ℕ := omV (k / 4) + 3 * (k % 4)

/-- **`opening_message__L{n}_L1`'s decoration** from `S`: the parameter token `S`, block `j`'s token the state
after it, the last block's token and its returned copy the message's state. -/
def omSp (n : ℕ) (S : KeccakState) (xs : List E) (nn : E) (v : V) : KeccakState :=
  if v.idx = 0 then S
  else if v.idx = omO n (n / 4) + 2 ∨ v.idx = omO n (n / 4) + 5 then omState S xs (some nn)
  else (omSt S xs nn ((v.idx - 20) / 15)).perm

/-- Its data: the message `xs` of `n` words and the nonce `nn` loaded, the returned challenge and second cell the
message's, each non-last block's cells its permutation's. -/
def OmD (n : ℕ) (S : KeccakState) (xs : List E) (nn : E) (σ : Val) : Prop :=
  xs.length = n ∧ (∀ k ≤ n, σ (.n (omLd k)) = (xs ++ [nn]).getD k 0) ∧
    σ (.n (omO n (n / 4) + 3)) = challengeOf (omState S xs (some nn)) ∧
    σ (.n (omO n (n / 4) + 4)) = powCell (omState S xs (some nn)) ∧
    ∀ j < n / 4, σ (.n (18 + 15 * j)) = challengeOf (omSt S xs nn j).perm ∧
      σ (.n (19 + 15 * j)) = powCell (omSt S xs nn j).perm

/-- The kinds the node needs: its tokens tokens, its other parameters, loaded scalars and their copies, cells and
returned data values. -/
def OmKinds (tk : FnId → V → Bool) (p : ℕ × ℕ) : Prop :=
  tk (omName p) (.n 0) = true ∧ tk (omName p) (.n 1) = false ∧ tk (omName p) (.n 2) = false ∧
    (∀ k ≤ p.1, tk (omName p) (.n (omLd k)) = false ∧ tk (omName p) (.n (omLd k + 1)) = false) ∧
    tk (omName p) (.n (omO p.1 (p.1 / 4) + 2)) = true ∧ tk (omName p) (.n (omO p.1 (p.1 / 4) + 3)) = false ∧
    tk (omName p) (.n (omO p.1 (p.1 / 4) + 4)) = false ∧ tk (omName p) (.n (omO p.1 (p.1 / 4) + 5)) = true ∧
    tk (omName p) (.n (omO p.1 (p.1 / 4) + 8)) = false ∧
    ∀ j < p.1 / 4, tk (omName p) (.n (18 + 15 * j)) = false ∧ tk (omName p) (.n (19 + 15 * j)) = false ∧
      tk (omName p) (.n (20 + 15 * j)) = true

theorem om_shape {p : ℕ × ℕ} (hp : p ∈ omDeployed) :
    ∃ fn, coreProgram.find? (omName p) = some fn ∧ fn.params = [.n 0, .n 1, .n 2] ∧ fn.body = omBody p.1 := by
  obtain ⟨i, hi, rfl⟩ : ∃ i < 6, omDeployed.getD i (0, 0) = p := by
    simp only [omDeployed, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩, ⟨3, by omega, rfl⟩,
      ⟨4, by omega, rfl⟩,
      ⟨5, by omega, rfl⟩]
  exact coreRunB_shape om_family (i := i) (by simpa using hi)

theorem om_not_free : ∀ p ∈ omDeployed, omName p ∉ freeFns := by decide +kernel

theorem om_tmps : ∀ p ∈ omDeployed, ∀ a ∈ omAtoms p.1, atomTmps a = [] := by decide +kernel

theorem om_scal_mem {n j q : ℕ} (hj : j ≤ n / 4) (hq : q < omC n j) {a : Atom} (ha : a ∈ omScal n j q) :
    a ∈ omAtoms n :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, ha⟩))⟩)

theorem om_perm_mem {n j : ℕ} (hj : j ≤ n / 4) : omPerm n j ∈ omAtoms n :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega),
    List.mem_append_right _ (List.mem_singleton_self _)⟩)

/-- Scalar `k`'s load, from the cursor at offset `k`. -/
theorem om_load_mem {n k : ℕ} (hk : k ≤ n) : Atom.load (.n (omLd k)) (.n 1) k ∈ omAtoms n := by
  have hq : k % 4 < omC n (k / 4) := by unfold omC; split_ifs <;> omega
  have e : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
  refine om_scal_mem (j := k / 4) (q := k % 4) (by omega) hq ?_
  unfold omScal omLd
  split_ifs with h
  · rw [e]; simp
  · rw [show k = n by omega]; simp

theorem omSp_tok {n j : ℕ} (hj : j < n / 4) (S : KeccakState) (xs : List E) (nn : E) :
    omSp n S xs nn (.n (20 + 15 * j)) = (omSt S xs nn j).perm := by
  have hc : 1 ≤ omC n (n / 4) := by unfold omC; split_ifs <;> omega
  simp only [omSp]
  split_ifs <;> first | (exfalso; unfold omO at *; omega) |
    exact congrArg (fun i => (omSt S xs nn i).perm) (by omega)

theorem omSp_last {n : ℕ} (S : KeccakState) (xs : List E) (nn : E) :
    omSp n S xs nn (.n (omO n (n / 4) + 2)) = omState S xs (some nn) := by
  simp only [omSp]
  split_ifs <;> first | (exfalso; unfold omO at *; omega) | (exfalso; tauto) | rfl

/-- **`opening_message__L{n}_L1` is `KNode`** on its decoration from `S`, its loaded scalars the message and nonce,
its returned and non-last cells the permutations'. -/
theorem om_knode {p : ℕ × ℕ} (hp : p ∈ omDeployed) {tk : FnId → V → Bool} {σ : Val} {S : KeccakState}
    {xs : List E} {nn : E} (hK : OmKinds tk p) (hD : OmD p.1 S xs nn σ) :
    KNode coreProgram tk (omName p) σ (omSp p.1 S xs nn) [] := by
  obtain ⟨fn0, hf0, hp0, hb0⟩ := om_shape hp
  have hb1 : fn0.body = (omAtoms p.1).map .atom ++ [.ret (omRets p.1)] := hb0
  have ht0 := temps_straight hf0 hb1 (om_tmps p hp)
  obtain ⟨k0, k1, k2, kL, kT, k3, k4, k5, k8, kJ⟩ := hK
  refine KNode.of_exactAt (om_not_free p hp) (OmD p.1 S xs nn) hD (fun σ' hσ hd => ?_)
    fun σ' rdm rd fn es vs hf hw hes hd hnm => ?_
  · have hσ' : ∀ v, tk (omName p) v = false → σ' v = σ v := fun v hv => hσ v hv (by rw [ht0]; simp)
    obtain ⟨hl, hL, h3, h4, hJ⟩ := hd
    refine ⟨hl, fun k hk => (hσ' _ (kL k hk).1).trans (hL k hk), (hσ' _ k3).trans h3, (hσ' _ k4).trans h4,
      fun j hj => ⟨(hσ' _ (kJ j hj).1).trans (hJ j hj).1, (hσ' _ (kJ j hj).2.1).trans (hJ j hj).2⟩⟩
  rw [hf0] at hf
  cases hf
  have hw0 := hw
  rw [hb0, omBody, walk_atoms_ret] at hw0
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw0
  obtain ⟨hl, hL, h3, h4, hJ⟩ := hd
  have hld : ∀ k ≤ p.1, LoadHolds rdm (σ' (.n 1)) k ((xs ++ [nn]).getD k 0) := fun k hk => by
    rw [← hL k hk]
    exact hes _ (List.mem_map_of_mem (om_load_mem hk))
  have hnm' : ∀ v, tk (omName p) v = true → (∃ a ∈ omAtoms p.1, v ∈ atomUses a) →
      rd.TokenOf (σ' v) (omSp p.1 S xs nn v) := fun v hv ⟨a, ha, hu⟩ =>
    hnm v hv (Or.inr ⟨.atom a, List.mem_map_of_mem ha, hu⟩)
  refine om_keccakExact_of hf0 hb0 hw hes hl (fun k hk => ?_) ?_ ?_ ?_ (fun j hj => ?_) (fun j hj => hJ j hj)
    ?_
  · have h := hld k (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, List.getElem?_eq_getElem hk,
      Option.getD_some] at h
  · have h := hld p.1 le_rfl
    rwa [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some] at h
  · simp only [omRets, List.map_cons, List.take_succ_cons, List.take_zero, List.map_nil, h3, h4]
  · have h := hnm (.n 0) k0 (Or.inl (by rw [hp0]; simp))
    rwa [omSp, ite_eq_left rfl] at h
  · have h := hnm' _ (kJ j hj).2.2 ⟨omPerm p.1 (j + 1), om_perm_mem (by omega), by simp [omPerm, omTok, atomUses]⟩
    rwa [omSp_tok hj] at h
  · have h := hnm' _ kT ⟨omPerm p.1 (p.1 / 4), om_perm_mem le_rfl, by simp [omPerm, atomUses]⟩
    rwa [omSp_last] at h

/-- **`opening_message__L{n}_L1`'s node decorated**: on its states from `S`, its parameter's state `S`, its
returned token's the message's. -/
theorem om_kspec {p : ℕ × ℕ} (hp : p ∈ omDeployed) {tk : FnId → V → Bool} {H : K → KeccakState} {σ : Val}
    {S : KeccakState} {xs : List E} {nn : E} {ins outs : ℕ → KeccakState} (hK : OmKinds tk p)
    (hD : OmD p.1 S xs nn σ) (hin : ins 0 = S) (hout : outs 2 = omState S xs (some nn)) :
    (Memory.Tree.node (omName p) σ [] []).KSpec coreProgram tk H (.node (omSp p.1 S xs nn) [] []) ins outs := by
  obtain ⟨fn0, hf0, hp0, hb0⟩ := om_shape hp
  have hK' := hK
  obtain ⟨k0, k1, k2, kL, kT, k3, k4, k5, k8, kJ⟩ := hK'
  have hne : ∀ v, tk (omName p) v = true → tk (omName p) v = false → False := fun v h1 h2 => by
    rw [h2] at h1; exact Bool.false_ne_true h1
  refine kspec_straight (om_knode hp hK hD) hf0 (by rw [hb0, omBody]; exact walk_atoms_ret σ _ _)
    (fun i q hq ht => ?_) (fun i q hq ht => ?_) (fun x y hxy ht => ?_) fun x q off hx => ?_
  · rw [hp0] at hq
    rcases i with _ | _ | _ | i
    · obtain rfl : V.n 0 = q := by simpa using hq
      rw [omSp, ite_eq_left rfl, hin]
    · obtain rfl : V.n 1 = q := by simpa using hq
      exact (hne _ ht k1).elim
    · obtain rfl : V.n 2 = q := by simpa using hq
      exact (hne _ ht k2).elim
    · simp at hq
  · rcases i with _ | _ | _ | _ | i
    · obtain rfl : V.n (omO p.1 (p.1 / 4) + 3) = q := by simpa [omRets] using hq
      exact (hne _ ht k3).elim
    · obtain rfl : V.n (omO p.1 (p.1 / 4) + 4) = q := by simpa [omRets] using hq
      exact (hne _ ht k4).elim
    · obtain rfl : V.n (omO p.1 (p.1 / 4) + 5) = q := by simpa [omRets] using hq
      simp only [omSp]
      split_ifs <;> first | (exfalso; unfold omO at *; omega) | (exfalso; tauto) | exact hout.symm
    · obtain rfl : V.n (omO p.1 (p.1 / 4) + 8) = q := by simpa [omRets] using hq
      exact (hne _ ht k8).elim
    · simp [omRets] at hq
  · simp only [omAtoms, omTail, omBlock, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hxy
    rcases hxy with ⟨j, hj, ((⟨q, hq, hs⟩ | hpad) | hperm)⟩ | htl
    · unfold omScal at hs
      have hk : (4 * j + q) / 4 = j ∧ (4 * j + q) % 4 = q := by
        have := omC_le p.1 j; omega
      have e : omLd (4 * j + q) + 1 = omV j + 3 * q + 1 := by rw [omLd, hk.1, hk.2]
      have hq' := (kL (4 * j + q) (by have := omC_bound (n := p.1) (j := j) (by omega); omega)).2
      rw [e] at hq'
      split_ifs at hs <;> simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
        Atom.copy.injEq] at hs
      all_goals
        obtain ⟨hx, -⟩ := hs
        rw [hx] at ht
        exact (hne _ ht hq').elim
    · unfold omPad at hpad
      split_ifs at hpad <;> simp at hpad
    · simp [omPerm] at hperm
    · rcases htl with h | h | h | h | h | h <;> simp only [reduceCtorEq, Atom.copy.injEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h
      · exact (hne _ ht k3).elim
      · exact (hne _ ht k4).elim
      · simp only [omSp]
        split_ifs <;> first | (exfalso; unfold omO at *; omega) | (exfalso; tauto) | rfl
      · exact (hne _ ht k8).elim
  · simp only [omAtoms, omTail, omBlock, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with ⟨j, hj, ((⟨q, hq, hs⟩ | hpad) | hperm)⟩ | htl
    · have hk : (4 * j + q) / 4 = j ∧ (4 * j + q) % 4 = q := by
        have := omC_le p.1 j; omega
      have e : omLd (4 * j + q) = omV j + 3 * q := by rw [omLd, hk.1, hk.2]
      have hb := omC_bound (n := p.1) (j := j) (by omega)
      unfold omScal at hs
      have hq' := (kL (4 * j + q) (by omega)).1
      rw [e] at hq'
      split_ifs at hs <;> simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
        Atom.load.injEq] at hs
      all_goals
        rcases hs with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> exact hq'
    · unfold omPad at hpad
      split_ifs at hpad <;> simp at hpad
    · simp [omPerm] at hperm
    · rcases htl with h | h | h | h | h | h <;> simp at h

end
end LeanVM.Guest.B1
