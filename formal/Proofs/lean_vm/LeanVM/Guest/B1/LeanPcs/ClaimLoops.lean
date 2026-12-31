/-
  LeanVM.Guest.B1.LeanPcs.ClaimLoops

  `lean_pcs_claim`'s loop over the pairs of elements, placed.
-/

module

public import LeanVM.Guest.B1.LeanPcs.LoopKid
public import LeanVM.Guest.B1.LeanPcs.ClaimKids
public import LeanVM.Guest.B1.LeanPcs.PairPlaced
public import LeanVM.Guest.B1.LeanPcs.Placed
public import LeanVM.Guest.Budget.BoundedR
public import LeanVM.Guest.Budget.ClaimLoopWords
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Main.RawAt
import LeanVM.Guest.Memory.LowDef
import LeanVM.Core.Value.Bits
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# `lean_pcs_claim`'s loop, placed

At the counter `x = g^j`, `lean_pcs_claim_loop0` calls `lean_pcs_pair`, which pops two elements into
`point[2 j]`, `point[2 j + 1]` and writes the cells `cells[2 + 3 j ..]` and the carry `carry[j + 1]`.
The body is a straight block, so one iteration on the rest of the loop is `loop_stepKid` at the
honest valuation, and the loop is complete from every counter by induction from the last one.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_add)
open LeanVM.Guest.B1.Da (SlOk)

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## Words of a layout's run -/

/-- A list from `k` on is its words `k` and `k + 1`, then the list from `k + 2` on. -/
theorem drop_two {α : Type} (d : α) {l : List α} {k : ℕ} (h : k + 2 ≤ l.length) :
    l.drop k = l.getD k d :: l.getD (k + 1) d :: l.drop (k + 2) := by
  have h1 : k < l.length := by omega
  have h2 : k + 1 < l.length := by omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
  exact (List.drop_eq_getElem_cons h1).trans (congrArg _ (List.drop_eq_getElem_cons h2))

/-- **The `m` words from `j` of a run of a layout are read at the pointer `j` words into it.** -/
theorem readsAt_window {rd : Reader} {L : Layout} (hm : MemL rd L) {e : ℕ} {ws : List E}
    (h : (e, ws) ∈ L) (j m : ℕ) (hjm : j + m ≤ ws.length) :
    ReadsAt rd (ptr (e + j)) ((List.range m).map fun i ↦ ws.getD (j + i) 0) := by
  intro i hi
  have hi' : i < m := by simpa using hi
  simp only [List.getElem_map, List.getElem_range]
  rw [ptr_add, loadHolds_mul_gen_pow, List.getD_eq_getElem _ _ (show j + i < ws.length by omega)]
  exact hm _ h (j + i) (show j + i < ws.length by omega)

/-! ## The loop over the pairs -/

/-- **The pairs' loop's statements before its `ret`**: `m2 = x · x` (the value `6`), the pair's
three pointers (`7`, `9`, `10`), `lean_pcs_pair`, the guard `x · g + N` (`13`) and the next counter
(`15`), and the tail call. -/
def claimLoop0Blk : List Stmt :=
  [.atom (.mul (.n 6) (.n 0) (.n 0)), .atom (.mul (.n 7) (.n 3) (.n 6)),
    .atom (.mul (.n 8) (.n 4) (.n 6)), .atom (.mul (.n 9) (.n 8) (.n 0)),
    .atom (.mul (.n 10) (.n 5) (.n 0)),
    .call fn_idx% «lean_pcs_pair» [.n 2, .n 7, .n 9, .n 10] [],
    .atom (.const (.n 11) (word 2 0)), .atom (.mul (.n 12) (.n 0) (.n 11)),
    .atom (.add (.n 13) (.n 12) (.n 1)), .atom (.const (.n 14) (word 2 0)),
    .atom (.mul (.n 15) (.n 0) (.n 14)),
    .callIf (.n 13) fn_idx% «lean_pcs_claim_loop0» [.n 15, .n 1, .n 2, .n 3, .n 4, .n 5]]

theorem claimLoop0_body : Fn.body fn% «lean_pcs_claim_loop0» = claimLoop0Blk ++ [.ret []] := by
  kernel_rfl

theorem claimLoop0_params :
    Fn.params fn% «lean_pcs_claim_loop0» = [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5] := rfl

theorem claimLoop0_isLoop : coreProgram.loop fn_idx% «lean_pcs_claim_loop0» = true := by
  decide +kernel

/-- The loop has no computed hint. -/
theorem claimLoop0_pinned :
    Stmt.blockNextOk isComputed pinsInverse (claimLoop0Blk ++ [.ret []]) = true := by
  decide +kernel

/-- The words the pairs' loop is called on at pair `j` of `p`. -/
noncomputable abbrev claimLoop0Args (j p sqE pointE cellsE carryE : ℕ) : List E :=
  [gen ^ j, gen ^ p, ptr sqE * gen ^ winTabAt, ptr pointE, ptr cellsE, ptr carryE]

/-- **The pairs' loop's honest values** at pair `j` of `p`. -/
noncomputable def claimLoop0Vals (j p pointE cellsE carryE : ℕ) (tabs : E) : List E :=
  [gen ^ j, gen ^ p, tabs, ptr pointE, ptr cellsE, ptr carryE, gen ^ j * gen ^ j,
    ptr pointE * (gen ^ j * gen ^ j), ptr cellsE * (gen ^ j * gen ^ j),
    ptr cellsE * (gen ^ j * gen ^ j) * gen ^ j, ptr carryE * gen ^ j,
    word 2 0, gen ^ j * word 2 0, gen ^ j * word 2 0 + gen ^ p, word 2 0, gen ^ j * word 2 0]

/-- The pairs' loop's honest valuation. -/
noncomputable def claimLoop0σ (j p pointE cellsE carryE : ℕ) (tabs : E) : Val :=
  B1.Val.ofArgs (claimLoop0Vals j p pointE cellsE carryE tabs)

section Loop0

variable {j p pointE cellsE carryE : ℕ} {tabs : E}

/-- **The words of the `lean_pcs_pair` call**: the table and pair `j`'s three pointers. -/
theorem claimLoop0_kidArgs : [V.n 2, .n 7, .n 9, .n 10].map
    (claimLoop0σ j p pointE cellsE carryE tabs) =
      [tabs, ptr (pointE + 2 * j), ptr (cellsE + 3 * j), ptr (carryE + j)] := by
  show [tabs, ptr pointE * (gen ^ j * gen ^ j), ptr cellsE * (gen ^ j * gen ^ j) * gen ^ j,
    ptr carryE * gen ^ j] = _
  have e2 : gen ^ (2 * j) = gen ^ j * gen ^ j := by ring
  have e3 : ptr cellsE * gen ^ (3 * j) = ptr cellsE * (gen ^ j * gen ^ j) * gen ^ j := by ring
  rw [ptr_add pointE (2 * j), ptr_add cellsE (3 * j), ptr_add carryE j, e2, e3]

/-- The tail call's words are the next pair's. -/
theorem claimLoop0_tailArgs : [V.n 15, .n 1, .n 2, .n 3, .n 4, .n 5].map
    (claimLoop0σ j p pointE cellsE carryE tabs) =
      [gen ^ (j + 1), gen ^ p, tabs, ptr pointE, ptr cellsE, ptr carryE] := by
  show [gen ^ j * word 2 0, gen ^ p, tabs, ptr pointE, ptr cellsE, ptr carryE] = _
  rw [word_gen, ← pow_succ]

/-- **The pairs' loop's block holds at its honest values.** -/
theorem claimLoop0_holds (rd : Reader) :
    ∀ s ∈ claimLoop0Blk, SlOk rd (claimLoop0σ j p pointE cellsE carryE tabs) s := by
  intro st hst
  simp only [claimLoop0Blk, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [SlOk, Atom.Holds, claimLoop0σ, ofArgs_n, claimLoop0Vals, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [word_gen, ← pow_succ]
  exact isInK_add (gen_pow_isInK _) (gen_pow_isInK _)

end Loop0

/-- **One pair of the loop, given the rest of the loop**: on a layout holding the exponent table
and the three runs, pair `j`'s cells and next carry those of its elements and its carry. -/
theorem claimLoop0_step {p j Bt : ℕ} (hp : p ≤ 17) (hj : j < p) {xs ws cs : List E}
    {sqE pointE cellsE carryE : ℕ} {Lin : Layout} (hxl : xs.length = 2 * p) (hwl : ws.length = 3 * p)
    (hcl : cs.length = p + 1)
    (hrel : ws.getD (3 * j) 0 =
        cs.getD j 0 + word 0 1 * word (2 ^ 16 * pNat (xs.getD (2 * j) 0)) 0 ∧
      ws.getD (3 * j + 1) 0 = Sig.cellOf (qNat (xs.getD (2 * j) 0)) (rNat (xs.getD (2 * j) 0)) ∧
      ws.getD (3 * j + 2) 0 =
        Sig.cellOf (sNat (xs.getD (2 * j) 0) + 2 ^ 16 * pNat (xs.getD (2 * j + 1) 0))
          (qNat (xs.getD (2 * j + 1) 0)) ∧
      cs.getD (j + 1) 0 =
        Sig.cellOf (rNat (xs.getD (2 * j + 1) 0)) (sNat (xs.getD (2 * j + 1) 0)))
    (hsq : (sqE, expTabAllWords) ∈ Lin) (hpoint : (pointE, xs) ∈ Lin) (hcells : (cellsE + 2, ws) ∈ Lin)
    (hcarry : (carryE, cs) ∈ Lin)
    (htail : ¬ j + 1 = p → CompleteAtLR Deployed.fs cert 16 fn_idx% «lean_pcs_claim_loop0» Lin
      (claimLoop0Args (j + 1) p sqE pointE cellsE carryE) (Returns [])
      (PopsExact ((xs.drop (2 * j + 2)).map fun x ↦ ("lean_pcs_elem", [x]))) (· ≤ Bt)) :
    CompleteAtLR Deployed.fs cert 16 fn_idx% «lean_pcs_claim_loop0» Lin
      (claimLoop0Args j p sqE pointE cellsE carryE) (Returns [])
      (PopsExact ((xs.drop (2 * j)).map fun x ↦ ("lean_pcs_elem", [x])))
      (· ≤ Deployed.fs fn_idx% «lean_pcs_claim_loop0» +
        (if j + 1 = p then Deployed.fs (tailKey fn_idx% «lean_pcs_claim_loop0») else Bt) +
        (Deployed.fs fn_idx% «lean_pcs_pair» + 2 * Deployed.fs fn_idx% «lean_pcs_element»)) := by
  obtain ⟨e0, e1, e2, e3⟩ := hrel
  -- the pair, on its own words
  let Lsub : Layout := [(sqE, expTabAllWords),
    (pointE + 2 * j, [xs.getD (2 * j) 0, xs.getD (2 * j + 1) 0]),
    (cellsE + 3 * j + 2, [ws.getD (3 * j) 0, ws.getD (3 * j + 1) 0, ws.getD (3 * j + 2) 0]),
    (carryE + j, [cs.getD j 0, cs.getD (j + 1) 0])]
  have hsq' : (sqE, expTabAllWords) ∈ Lsub := List.mem_cons_self
  have hpoint' : (pointE + 2 * j, [xs.getD (2 * j) 0, xs.getD (2 * j + 1) 0]) ∈ Lsub :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hcells' : (cellsE + 3 * j + 2,
      [ws.getD (3 * j) 0, ws.getD (3 * j + 1) 0, ws.getD (3 * j + 2) 0]) ∈ Lsub :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcarry' : (carryE + j, [cs.getD j 0, cs.getD (j + 1) 0]) ∈ Lsub :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [e0, e1, e2] at hcells'
  rw [e3] at hcarry'
  have hkid : CompleteAtDTBR Deployed.fs cert 16 fn_idx% «lean_pcs_pair» Lin
      [ptr sqE * gen ^ winTabAt, ptr (pointE + 2 * j), ptr (cellsE + 3 * j), ptr (carryE + j)]
      (Returns []) (PopsExact [("lean_pcs_elem", [xs.getD (2 * j) 0]),
        ("lean_pcs_elem", [xs.getD (2 * j + 1) 0])])
      (Deployed.fs fn_idx% «lean_pcs_pair» + 2 * Deployed.fs fn_idx% «lean_pcs_element») := by
    refine (lean_pcs_pair_complete (xs.getD (2 * j) 0) (xs.getD (2 * j + 1) 0) (cs.getD j 0) sqE
      (pointE + 2 * j) (cellsE + 3 * j) (carryE + j) Lsub hsq' hpoint' hcells' hcarry').linMono
      (fun rd hM q hq ↦ ?_) fun i hi ↦ ?_
    · simp only [Lsub, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact hM _ hsq
      · exact readsAt_window hM hpoint (2 * j) 2 (by omega)
      · have h := readsAt_window hM hcells (3 * j) 3 (by omega)
        rw [show cellsE + 2 + 3 * j = cellsE + 3 * j + 2 by omega] at h
        exact h
      · exact readsAt_window hM hcarry j 2 (by omega)
    · obtain ⟨q, hq, h1, h2⟩ := hi
      simp only [Lsub, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨_, hsq, h1, h2⟩
      · simp only [List.length_cons, List.length_nil] at h1 h2
        exact regionL_of_mem hpoint (by omega) (by omega)
      · simp only [List.length_cons, List.length_nil] at h1 h2
        exact regionL_of_mem hcells (by omega) (by omega)
      · simp only [List.length_cons, List.length_nil] at h1 h2
        exact regionL_of_mem hcarry (by omega) (by omega)
  -- the entries: pair `j`'s two elements, then the rest's
  have hpops : (xs.drop (2 * j)).map (fun x ↦ (("lean_pcs_elem", [x]) : Pop)) =
      [("lean_pcs_elem", [xs.getD (2 * j) 0]), ("lean_pcs_elem", [xs.getD (2 * j + 1) 0])] ++
        (xs.drop (2 * j + 2)).map fun x ↦ ("lean_pcs_elem", [x]) :=
    congrArg (List.map fun x ↦ (("lean_pcs_elem", [x]) : Pop))
      (drop_two (0 : E) (show 2 * j + 2 ≤ xs.length by omega))
  rw [hpops]
  refine loop_stepKid (find% «lean_pcs_claim_loop0») claimLoop0_isLoop claimLoop0_body
    (by rw [claimLoop0_body]; exact claimLoop0_pinned) rfl rfl rfl rfl rfl
    (fun hl ↦ by rw [List.drop_of_length_le (by omega)]; rfl) htail hkid fun rd _ _ ↦
    ⟨claimLoop0σ j p pointE cellsE carryE (ptr sqE * gen ^ winTabAt), ?_, claimLoop0_holds rd,
      claimLoop0_kidArgs, rfl,
      decide_eq_decide.mp (Main.guard_taken (i := j) (n := p) (by omega) (by omega)),
      claimLoop0_tailArgs, fun q hq ↦ absurd hq List.not_mem_nil⟩
  rw [claimLoop0_params]
  rfl

/-- **The pairs' loop is complete from every pair**, `t` pairs after pair `j` left: by a tree
that pops the elements from pair `j` on and is exact, within `t + 1` iterations' words and the
frame of the call not entered. -/
theorem claimLoop0_chain {p : ℕ} (hp : p ≤ 17) {xs ws cs : List E} {sqE pointE cellsE carryE : ℕ}
    {Lin : Layout} (hxl : xs.length = 2 * p) (hwl : ws.length = 3 * p) (hcl : cs.length = p + 1)
    (hrel : ∀ j < p,
      ws.getD (3 * j) 0 =
        cs.getD j 0 + word 0 1 * word (2 ^ 16 * pNat (xs.getD (2 * j) 0)) 0 ∧
      ws.getD (3 * j + 1) 0 = Sig.cellOf (qNat (xs.getD (2 * j) 0)) (rNat (xs.getD (2 * j) 0)) ∧
      ws.getD (3 * j + 2) 0 =
        Sig.cellOf (sNat (xs.getD (2 * j) 0) + 2 ^ 16 * pNat (xs.getD (2 * j + 1) 0))
          (qNat (xs.getD (2 * j + 1) 0)) ∧
      cs.getD (j + 1) 0 =
        Sig.cellOf (rNat (xs.getD (2 * j + 1) 0)) (sNat (xs.getD (2 * j + 1) 0)))
    (hsq : (sqE, expTabAllWords) ∈ Lin) (hpoint : (pointE, xs) ∈ Lin) (hcells : (cellsE + 2, ws) ∈ Lin)
    (hcarry : (carryE, cs) ∈ Lin) :
    ∀ t j, j + 1 + t = p →
      CompleteAtLR Deployed.fs cert 16 fn_idx% «lean_pcs_claim_loop0» Lin
        (claimLoop0Args j p sqE pointE cellsE carryE) (Returns [])
        (PopsExact ((xs.drop (2 * j)).map fun x ↦ ("lean_pcs_elem", [x])))
        (· ≤ (t + 1) * (Deployed.fs fn_idx% «lean_pcs_claim_loop0» +
            (Deployed.fs fn_idx% «lean_pcs_pair» + 2 * Deployed.fs fn_idx% «lean_pcs_element»)) +
          Deployed.fs (tailKey fn_idx% «lean_pcs_claim_loop0»)) := by
  intro t
  induction t with
  | zero =>
    intro j hj
    refine (claimLoop0_step (Bt := 0) hp (by omega) hxl hwl hcl (hrel j (by omega)) hsq hpoint
      hcells hcarry fun h ↦ absurd (by omega) h).mono (fun x hx ↦ ?_) fun _ _ h ↦ h
    have hx' : x ≤ _ := hx
    rw [ite_eq_left (show j + 1 = p by omega)] at hx'
    show x ≤ _
    rw [Nat.zero_add, Nat.one_mul]
    omega
  | succ t ih =>
    intro j hj
    refine (claimLoop0_step hp (by omega) hxl hwl hcl (hrel j (by omega)) hsq hpoint hcells hcarry
      fun _ ↦ ih (j + 1) (by omega)).mono (fun x hx ↦ ?_) fun _ _ h ↦ h
    have hx' : x ≤ _ := hx
    rw [ite_eq_right (show ¬ j + 1 = p by omega)] at hx'
    show x ≤ _
    rw [Nat.add_one_mul (t + 1)]
    omega

/-- **`lean_pcs_claim`'s loop over the pairs, placed**: from `g^0` to `g^p` it is complete by a tree
of the shape `.loop lean_pcs_claim_loop0 0 p` that pops the elements in order and is exact, within
the shape's words. -/
theorem claimLoop0_placed : ClaimLoop0Placed cert := by
  intro p xs ws cs sqE pointE cellsE carryE Lin hp1 hp17 hxl hwl hcl hrel hsq hpoint hcells hcarry
  obtain ⟨v, hv, hle⟩ := claimLoop0_words_le (p := p) (by omega) (by omega)
  refine ⟨v, hv, ?_⟩
  have hc := (claimLoop0_chain (cert := cert) hp17 hxl hwl hcl hrel hsq hpoint hcells hcarry (p - 1) 0
    (by omega)).mono (Bd' := (· ≤ v)) (fun x hx ↦ by
      have hx' : x ≤ _ := hx
      rw [Nat.sub_add_cancel hp1] at hx'
      exact hx'.trans hle) fun _ _ h ↦ h
  exact CompleteAtDTBR.placedLoop (ps := xs.map fun x ↦ ("lean_pcs_elem", [x])) hc.toDTBR 0 p
    (gen_pow_eq_ofK 0) (gen_pow_eq_ofK p)

end
end LeanVM.Guest.B1.LeanPcs
