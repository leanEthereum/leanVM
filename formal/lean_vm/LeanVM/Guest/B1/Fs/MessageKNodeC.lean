/-
  LeanVM.Guest.B1.Fs.MessageKNodeC

  `opening_message` complete by a node whose data are the Spec's (`OmD`), so decorated.
-/

module

public import LeanVM.Guest.B1.Fs.MessageKNode
public import LeanVM.Guest.B1.Fs.LeafPlaced
public import LeanVM.Guest.B1.Fs.MessageComplete
import LeanVM.Guest.B1.Whir.CAtoms
import LeanVM.Guest.Memory.GuestWf

/-!
# `opening_message`, complete and decorated

On one memory holding the caller's words, the meaning gives a valuation running the body (`Program.Rel.tree`);
its non-last blocks' cells (`omMid`), which only their permutations name, set to their permutations' words, it
holds on every memory holding the caller's words (`omFix_holds`: each other atom a load of those words or a word
equation), and its data are the Spec's (`OmD`). `om_kidBK`: the callee complete within its bound by that node.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- The non-last blocks' cells: the challenge and second cell of each permutation but the last. -/
def omMid (n : ℕ) : List V := (List.range (n / 4)).flatMap fun j ↦ [.n (18 + 15 * j), .n (19 + 15 * j)]

/-- An atom of the template outside its permutations: a load from the cursor (at most `n` on) or from `out`
(below `n`), a constant, a copy or a product, naming no cell of `omMid`. -/
def omAtomOk (n : ℕ) (a : Atom) : Bool :=
  a.isKeccak || ((match a with
    | .load _ p off => (p == .n 1 && decide (off ≤ n)) || (p == .n 2 && decide (off < n))
    | .const .. | .copy .. | .mul .. => true
    | _ => false) && (atomUses a).all fun v ↦ !(omMid n).contains v)

theorem om_atomsOk : ∀ p ∈ omDeployed, (omAtoms p.1).all (omAtomOk p.1) = true ∧
    (omRets p.1).all (fun v ↦ !(omMid p.1).contains v) = true ∧
    ((List.range (p.1 + 1)).map fun k ↦ V.n (omLd k)).all (fun v ↦ !(omMid p.1).contains v) = true := by
  decide +kernel

/-- **The honest valuation**: `σ` with each non-last block's cells its permutation's words. -/
def omFix (S : KeccakState) (xs : List E) (nn : E) (n : ℕ) (σ : Val) (v : V) : E :=
  if v ∈ omMid n then
    (if (v.idx - 18) % 15 = 0 then challengeOf (omSt S xs nn ((v.idx - 18) / 15)).perm
      else powCell (omSt S xs nn ((v.idx - 18) / 15)).perm)
  else σ v

theorem omFix_out {S : KeccakState} {xs : List E} {nn : E} {n : ℕ} {σ : Val} {v : V} (h : v ∉ omMid n) :
    omFix S xs nn n σ v = σ v := ite_eq_right h

theorem mem_omMid {n j : ℕ} (hj : j < n / 4) : V.n (18 + 15 * j) ∈ omMid n ∧ V.n (19 + 15 * j) ∈ omMid n :=
  ⟨List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp⟩,
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp⟩⟩

theorem not_mem_omMid {n k : ℕ} (hk : k < 18) : V.n k ∉ omMid n := by
  simp only [omMid, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨j, -, h | h⟩ <;> have := congrArg V.idx h <;> simp at this <;> omega

/-- **The honest valuation's atoms hold** on every free memory holding the message and nonce at the cursor and
the message at `out`. -/
theorem omFix_holds {n : ℕ} {S : KeccakState} {xs : List E} {nn cur out : E} {σ : Val} {rd0 rd : Reader}
    (hok : (omAtoms n).all (omAtomOk n) = true) (h1 : σ (.n 1) = cur) (h2 : σ (.n 2) = out)
    (hσ : ∀ a ∈ omAtoms n, a.Holds rd0 σ) (hl : xs.length = n)
    (hr0 : ReadsAt rd0 cur (xs ++ [nn]) ∧ ReadsAt rd0 out xs) (hf : rd.free = true)
    (hr : ReadsAt rd cur (xs ++ [nn]) ∧ ReadsAt rd out xs) :
    ∀ a ∈ omAtoms n, a.Holds rd (omFix S xs nn n σ) := by
  intro a ha
  have hA := List.all_eq_true.mp hok a ha
  have h0 := hσ a ha
  have hk : ∀ v ∈ atomUses a, a.isKeccak = false → omFix S xs nn n σ v = σ v := fun v hv hk' => by
    refine omFix_out fun hm => ?_
    simp only [omAtomOk, hk', Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hA
    have := hA.2 v hv
    simp [hm] at this
  cases a with
  | keccak msgs tok outs imm flags => exact ⟨h0.1, h0.2.1, Or.inl hf⟩
  | load d p off =>
    simp only [omAtomOk, Atom.isKeccak, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hA
    have hd := hk d (by simp [atomUses]) rfl
    have hp := hk p (by simp [atomUses]) rfl
    show LoadHolds rd _ off _
    rw [hd, hp]
    have h0' : LoadHolds rd0 (σ p) off (σ d) := h0
    rcases hA.1 with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
    · rw [h1] at h0' ⊢
      have hw := hr0.1 off (by simp; omega)
      rw [loadHolds_unique h0' hw]
      exact hr.1 off (by simp; omega)
    · rw [h2] at h0' ⊢
      have hw := hr0.2 off (by omega)
      rw [loadHolds_unique h0' hw]
      exact hr.2 off (by omega)
  | const d c =>
    show omFix S xs nn n σ d = c
    rw [hk d (by simp [atomUses]) rfl]; exact h0
  | copy d s =>
    show omFix S xs nn n σ d = omFix S xs nn n σ s
    rw [hk d (by simp [atomUses]) rfl, hk s (by simp [atomUses]) rfl]; exact h0
  | mul d x y =>
    show omFix S xs nn n σ d = omFix S xs nn n σ x * omFix S xs nn n σ y
    rw [hk d (by simp [atomUses]) rfl, hk x (by simp [atomUses]) rfl, hk y (by simp [atomUses]) rfl]; exact h0
  | _ => simp [omAtomOk, Atom.isKeccak] at hA

/-- A leaf's valuation from its relation on one memory. -/
theorem leaf_val_of_rel {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {as : List Atom} {vs : List V}
    (hb : fn.body = as.map .atom ++ [.ret vs]) {rd : Reader} {args rets : List E}
    (h : coreProgram.Rel rd f args rets) :
    ∃ σ, fn.params.map σ = args ∧ vs.map σ = rets ∧ ∀ a ∈ as, a.Holds rd σ := by
  obtain ⟨t, ht, hv, -⟩ := h.tree coreProgram_wf
  cases t with
  | phantom => exact hv.elim
  | node g σ b ks =>
    obtain rfl : g = f := ht
    obtain ⟨fn', hf', hp, es, vs', hw, hr, hes, -⟩ := hv
    rw [hf] at hf'
    cases hf'
    rw [hb, walk_atoms_ret] at hw
    obtain ⟨rfl, rfl⟩ := Out.ret.inj hw
    exact ⟨σ, hp, hr, fun a ha => hes _ (List.mem_map_of_mem ha)⟩

theorem om_leafOkB : ∀ p ∈ omDeployed, Lift.Stmt.leafOkList Lift.anyAtom (omBody p.1) = true := by
  decide +kernel

theorem om_leafOk {p : ℕ × ℕ} (hp : p ∈ omDeployed) {fn : Fn} (hb : fn.body = omBody p.1) :
    Lift.Stmt.leafOkList Lift.anyAtom fn.body = true := by
  rw [hb]
  exact om_leafOkB p hp

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`opening_message__L{n}_L1` complete by a node of Spec data**: the message `xs` and the nonce `nn` at the
cursor `cur`, the message at `out`; returning the message's challenge and second cell, any token `t'` and the
cursor past the nonce; the tree a node of `OmD` from `S`, so decorated (`om_kspec`). -/
theorem om_kidBK {p : ℕ × ℕ} (hp : p ∈ omDeployed) (hp1 : p.2 = 1) (κ : ℕ) {B : ℕ}
    (hT : TotalLe coreProgram fs (omName p) fun _ ↦ B) (S : KeccakState) (xs : List E) (nn t t' cur out : E)
    (hl : xs.length = p.1) {Lin : Main.Layout}
    (hR : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd cur (xs ++ [nn]) ∧ ReadsAt rd out xs) :
    CompleteAtDTB fs cert κ (omName p) Lin [t, cur, out]
      (Returns [challengeOf (omState S xs (some nn)), powCell (omState S xs (some nn)), t',
        cur * gen ^ (p.1 + 1)])
      (fun tr => ∃ σ, tr = .node (omName p) σ [] [] ∧ OmD p.1 S xs nn σ) B := by
  obtain ⟨fn0, hf0, hp0, hb0⟩ := om_shape hp
  have hb1 : fn0.body = (omAtoms p.1).map .atom ++ [.ret (omRets p.1)] := hb0
  obtain ⟨hok, hret, hld⟩ := om_atomsOk p hp
  by_cases hex : ∃ rd0, LowDef κ rd0 ∧ MemL rd0 Lin
  swap
  · intro fp
    exact ⟨0, [], _, [], Nat.zero_le _, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
      fun rd hl' hL => absurd ⟨rd, hl', by simpa using hL⟩ hex⟩
  obtain ⟨rd0, hl0, hL0⟩ := hex
  have hr0 := hR rd0 hl0 hL0
  have hmean : MeaningOpeningMessage p.1 p.2 rd0 [t, cur, out]
      [challengeOf (omState S xs (some nn)), powCell (omState S xs (some nn)), t', cur * gen ^ (p.1 + 1)] := by
    rw [hp1]
    refine ⟨xs, hl, fun k hk => ?_, hr0.2, nn, fun _ => ?_, _, _, t', Whir.MsgR.free hl0.free_eq _ _ _ _ _, rfl⟩
    · have := hr0.1 k (by simp; omega)
      rwa [List.getElem_append_left hk] at this
    · have e : ∀ h, (xs ++ [nn])[p.1]'h = nn := fun _ => by simp [← hl]
      have := hr0.1 p.1 (by simp; omega)
      rwa [e] at this
  obtain ⟨σ0, hpσ, hrσ, hσ⟩ := leaf_val_of_rel hf0 hb1 ((opening_message_holds p hp rd0 _ _).mpr hmean)
  rw [hp0] at hpσ
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpσ
  obtain ⟨h0, h1, h2⟩ := hpσ
  set σ := omFix S xs nn p.1 σ0
  have hfix : ∀ v ∈ omRets p.1, σ v = σ0 v := fun v hv =>
    omFix_out fun hm => by simpa [hm] using List.all_eq_true.mp hret v hv
  refine (completeRelB_of_leafT (Q := OmD p.1 S xs nn) hf0 (om_leafOk hp hb0) κ hT
    (by rw [hp0]; simp only [List.map_cons, List.map_nil, σ, omFix_out (not_mem_omMid (n := p.1) (k := 0) (by omega)),
      omFix_out (not_mem_omMid (n := p.1) (k := 1) (by omega)),
      omFix_out (not_mem_omMid (n := p.1) (k := 2) (by omega)),
      h0, h1, h2])
    (by rw [hb0, omBody]; exact walk_atoms_ret _ _ _) ?_ (fun rd hl' hL e he => ?_) ?_).mono le_rfl
    fun tr ⟨ht, hD⟩ => ⟨σ, ht, hD⟩
  · rw [List.map_congr_left hfix, hrσ]
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact omFix_holds hok h1 h2 hσ hl hr0 hl'.free_eq (hR rd hl' hL) a ha
  · have hr3 : σ0 (.n (omO p.1 (p.1 / 4) + 3)) = challengeOf (omState S xs (some nn)) ∧
        σ0 (.n (omO p.1 (p.1 / 4) + 4)) = powCell (omState S xs (some nn)) := by
      simp only [omRets, List.map_cons, List.map_nil, List.cons.injEq] at hrσ
      exact ⟨hrσ.1, hrσ.2.1⟩
    refine ⟨hl, fun k hk => ?_, ?_, ?_, fun j hj => ?_⟩
    · rw [show σ (.n (omLd k)) = σ0 (.n (omLd k)) from omFix_out fun hm => by
        simpa [hm] using List.all_eq_true.mp hld _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)]
      have h' : LoadHolds rd0 (σ0 (.n 1)) k (σ0 (.n (omLd k))) := hσ _ (om_load_mem hk)
      rw [h1] at h'
      have hk' : k < (xs ++ [nn]).length := by simp; omega
      rw [loadHolds_unique h' (hr0.1 k hk'), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk',
        Option.getD_some]
    · rw [hfix _ (by simp [omRets])]; exact hr3.1
    · rw [hfix _ (by simp [omRets])]; exact hr3.2
    · obtain ⟨m18, m19⟩ := mem_omMid (n := p.1) hj
      constructor
      · simp only [σ, omFix, m18, ↓reduceIte]
        split_ifs <;> first | (exfalso; omega) |
          exact congrArg (fun i => challengeOf (omSt S xs nn i).perm) (by omega)
      · simp only [σ, omFix, m19, ↓reduceIte]
        split_ifs <;> first | (exfalso; omega) | exact congrArg (fun i => powCell (omSt S xs nn i).perm) (by omega)

end
end LeanVM.Guest.B1
