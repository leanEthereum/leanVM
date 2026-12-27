/-
  LeanVM.Guest.B1.LeanPcs.CapHintsPlaced

  `lean_pcs_cap_hints`, placed: it allocates the cap's two buffers, pops the honest cap pushes into
  them, checks the cap and returns it with the pointers to its leaves and their flags.
-/

module

public import LeanVM.Guest.B1.LeanPcs.CapPlaced
public import LeanVM.Guest.B1.Tables.FlatAtT
public import LeanVM.Guest.B1.Common.MutePops
public import LeanVM.Guest.Exact.Free
import LeanVM.Guest.B1.Digest.ValidPops
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Pow
import LeanVM.Core.StmtsAppend

/-!
# `lean_pcs_cap_hints`, placed

`lean_pcs_cap_hints(depth)` allocates the cap's buffer, `3 · 2^(depth + 1)` words, and its flags',
`2^(depth + 1)`, stores `0` at the first cell of each and `1` at the root's flag, hints the
`lean_pcs_caps` entry from the cell `3` of the cap and the `lean_pcs_cap_active` entry from the cell `2` of
the flags, checks the cap (`lean_pcs_cap`) and returns the cap and the pointers to its leaves and to
their flags.

* `chHints`, `chRest`, `chBody`, `chCheck_all`, `chFound`: the six deployed specializations are
  one template;
* `capBuf`, `flagsBuf`, `CapOut`, `capOut_mem`: the two buffers' honest final words, what a call
  returns (the cap's pointer, its leaves' and their flags', and the buffers as its output's
  layout) and what a memory holding them holds;
* `chVal`: the body's honest valuation;
* `capShp`: the call's shape, the node of its two buffers above `lean_pcs_cap`'s leaf;
* **`lean_pcs_cap_hints_placed`**: on a walk's openings, at every frame pointer the call is complete
  within its frame, its two buffers and `lean_pcs_cap`'s words, by a tree of that shape that pops the
  two entries and is exact at every node;
* `capHintsArms_eq`: the count's arms are the functions of `capHintsNames`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## The template -/

/-- `g^n` as the guest's literal. -/
def gLit (n : ℕ) : E := word (Pow.gpowM n) 0

/-- **`lean_pcs_cap_hints`' atoms before its call** at a cap of `d` levels: the two buffers, the three
stores, the two hints and the count of the cap's leaves. -/
def chHints (d : ℕ) : List Atom :=
  [.const (.n 0) (gLit (3 * 2 ^ (d + 1))), .hint (.allocDyn (.n 1) (.n 0)),
    .const (.n 2) (gLit (2 ^ (d + 1))), .hint (.allocDyn (.n 3) (.n 2)),
    .const (.n 4) (word 0 0), .load (.n 4) (.n 1) 0,
    .const (.n 5) (word 0 0), .load (.n 5) (.n 3) 0,
    .const (.n 6) (word 1 0), .load (.n 6) (.n 3) 1,
    .hint (.witness "lean_pcs_caps" (.heap (.n 1) 3 (3 * (2 ^ (d + 1) - 1)))),
    .hint (.witness "lean_pcs_cap_active" (.heap (.n 3) 2 (2 ^ (d + 1) - 2))),
    .const (.n 7) (gLit (2 ^ d))]

/-- `lean_pcs_cap_hints`' statements from its call on, without the return: `lean_pcs_cap` on the two buffers
and the count, then the returned words. -/
def chRest (d : ℕ) : List Stmt :=
  [.call fn_idx% «lean_pcs_cap» [.n 1, .n 3, .n 7] [], .atom (.copy (.n 8) (.n 1)),
    .atom (.const (.n 9) (gLit (3 * 2 ^ d))), .atom (.mul (.n 10) (.n 1) (.n 9)),
    .atom (.const (.n 11) (gLit (2 ^ d))), .atom (.mul (.n 12) (.n 3) (.n 11))]

/-- The values `lean_pcs_cap_hints` returns: the cap, the pointer to its leaves, the pointer to their
flags. -/
def chRets : List V := [.n 8, .n 10, .n 12]

/-- `lean_pcs_cap_hints`' statements before its return. -/
def chPre (d : ℕ) : List Stmt := (chHints d).map Stmt.atom ++ chRest d

/-- **`lean_pcs_cap_hints`' body** at a cap of `d` levels. -/
def chBody (d : ℕ) : List Stmt := chPre d ⧺ [.ret chRets]

/-- Whether a deployed specialization has the template's body and no parameter. -/
noncomputable def chCheck (p : FnId × ℕ) : Bool := fnIs coreProgram p.1 [] (chBody p.2)

theorem chCheck_all : capHintsNames.all chCheck = true := by decide +kernel

/-- **A deployed `lean_pcs_cap_hints` is the template.** -/
theorem chFound {p : FnId × ℕ} (hp : p ∈ capHintsNames) :
    ∃ fn : Fn, coreProgram.find? p.1 = some fn ∧ fn.params = [] ∧ fn.body = chBody p.2 :=
  fnIs_sound (List.all_eq_true.mp chCheck_all p hp)

theorem ch_notLoop : capHintsNames.all (fun p ↦ !coreProgram.loop p.1) = true := by decide +kernel

/-- No computed hint of the body lacks its pin. -/
theorem chBody_pin : capHintsNames.all (fun p ↦
    Stmt.blockNextOk isComputed pinsInverse (chBody p.2)) = true := by decide +kernel

/-- `lean_pcs_cap_hints` has no computed hint. -/
theorem ch_exactFree : ∀ p ∈ capHintsNames, ExactFreeG p.1 := by
  intro p hp
  simp only [capHintsNames, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exactFreeG_of (j := idx% «lean_pcs_cap_hints__L2») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «lean_pcs_cap_hints__L3») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «lean_pcs_cap_hints__L4») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «lean_pcs_cap_hints__L5») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «lean_pcs_cap_hints__L6») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «lean_pcs_cap_hints__L7») (by decide +kernel)

/-- The deployed depths are from `LEAN_PCS_CAP_MIN` to `7`. -/
theorem capHints_depth {p : FnId × ℕ} (hp : p ∈ capHintsNames) : leanPcsCapMin ≤ p.2 ∧ p.2 ≤ 7 := by
  simp only [capHintsNames, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## The buffers -/

/-- **The cap's buffer**, its honest final words: three cells no node has, then the `lean_pcs_caps`
entry. -/
def capBuf (height cd : ℕ) (ops : List Opening) : List E := [0, 0, 0] ++ capCellsOf height cd ops

/-- **The flags' buffer**: a cell no node has, the root's flag `1`, then the `lean_pcs_cap_active`
entry. -/
def flagsBuf (height cd : ℕ) (ops : List Opening) : List E := [0, 1] ++ capFlagsOf height cd ops

theorem length_capBuf (height cd : ℕ) (ops : List Opening) :
    (capBuf height cd ops).length = 3 * 2 ^ (cd + 1) := by
  have h1 : 1 ≤ 2 ^ (cd + 1) := Nat.one_le_two_pow
  rw [capBuf, List.length_append, length_capCellsOf]
  show 3 + _ = _
  omega

theorem length_flagsBuf (height cd : ℕ) (ops : List Opening) :
    (flagsBuf height cd ops).length = 2 ^ (cd + 1) := by
  have h1 : 2 ^ 1 ≤ 2 ^ (cd + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [flagsBuf, List.length_append, length_capFlagsOf]
  show 2 + _ = _
  omega

/-- **What `lean_pcs_cap_hints` returns** at a cap of `cd` levels in a tree of `height` levels, on the
opened queries' openings `ops`: the cap's pointer, its leaves' and their flags', and the two
buffers at their honest words as its output's layout. -/
def CapOut (height cd : ℕ) (ops : List Opening) : List E → Layout → Prop := fun rets L ↦
  ∃ capE flagsE : ℕ, rets = [ptr capE, ptr (capE + 3 * 2 ^ cd), ptr (flagsE + 2 ^ cd)] ∧
    L = [(capE, capBuf height cd ops), (flagsE, flagsBuf height cd ops)]

/-- **The two entries `lean_pcs_cap_hints` pops**, the cap's pushes at a cap of `cd` levels. -/
def capPops (height cd : ℕ) (ops : List Opening) : List Pop :=
  [("lean_pcs_caps", capCellsOf height cd ops), ("lean_pcs_cap_active", capFlagsOf height cd ops)]

theorem capPops_eq (height : ℕ) (ops : List Opening) :
    capPops height (Prover.leanPcsCapDepth height) ops = Prover.leanPcsCapPushes height ops := rfl

/-- **What a memory holding `lean_pcs_cap_hints`' buffers holds**: the two entries where `lean_pcs_cap`
reads them, the root's flag, the cap's leaves and their flags where the queries read them, and
the root's cells. -/
theorem capOut_mem {rd : Reader} {height cd : ℕ} {root : Digest320} {ops : List Opening}
    (hw : Walk treeHash root height ops) (hne : ops ≠ []) (hcd1 : 1 ≤ cd) {capE flagsE : ℕ}
    (hm : MemL rd [(capE, capBuf height cd ops), (flagsE, flagsBuf height cd ops)]) :
    ReadsAt rd (ptr capE * gen ^ 3) (capCellsOf height cd ops) ∧ LoadHolds rd (ptr flagsE) 1 1 ∧
      ReadsAt rd (ptr flagsE * gen ^ 2) (capFlagsOf height cd ops) ∧
      ReadsAt rd (ptr (capE + 3 * 2 ^ cd)) (capLeafCells height cd ops) ∧
      ReadsAt rd (ptr (flagsE + 2 ^ cd)) (capLeafFlags height cd ops) ∧
      ReadsAt rd (ptr capE * gen ^ 3) (digestOdd root) := by
  have hcb : ReadsAt rd (ptr capE) (capBuf height cd ops) := hm _ List.mem_cons_self
  have hfb : ReadsAt rd (ptr flagsE) (flagsBuf height cd ops) :=
    hm _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcells : ReadsAt rd (ptr capE * gen ^ 3) (capCellsOf height cd ops) :=
    (readsAt_append.mp hcb).2
  have hflags : ReadsAt rd (ptr flagsE * gen ^ 2) (capFlagsOf height cd ops) :=
    (readsAt_append.mp hfb).2
  have h1 : 1 ≤ 2 ^ cd := Nat.one_le_two_pow
  have h2 : 2 ^ 1 ≤ 2 ^ cd := Nat.pow_le_pow_right (by decide) hcd1
  have hf1 : 1 < (flagsBuf height cd ops).length := by
    rw [length_flagsBuf, pow_succ]
    omega
  refine ⟨hcells, hfb 1 hf1, hflags, ?_, ?_, ?_⟩
  · have h := capCellsOf_leaves hcells
    rwa [ofK_addr_mul_gen_pow, ofK_addr_mul_gen_pow,
      show capE + 3 + 3 * (2 ^ cd - 1) = capE + 3 * 2 ^ cd by omega] at h
  · have h := capFlagsOf_leaves hcd1 hflags
    rwa [ofK_addr_mul_gen_pow, ofK_addr_mul_gen_pow,
      show flagsE + 2 + (2 ^ cd - 2) = flagsE + 2 ^ cd by omega] at h
  · have h := capCellsOf_node hcells (Nat.zero_le cd) (i := 0) (by decide)
    rw [show 3 * (2 ^ 0 - 1 + 0) = 0 from rfl, pow_zero, mul_one, Nat.sub_zero,
      hw.leanPcsCapNode_root hne] at h
    exact h

/-! ## The honest valuation -/

/-- **The honest valuation of `lean_pcs_cap_hints`' body**, its buffers at `capE` and `flagsE`. -/
noncomputable def chVal (d capE flagsE : ℕ) : Val :=
  Val.ofArgs [gLit (3 * 2 ^ (d + 1)), ptr capE, gLit (2 ^ (d + 1)), ptr flagsE, word 0 0,
    word 0 0, word 1 0, gLit (2 ^ d), ptr capE, gLit (3 * 2 ^ d), ptr capE * gLit (3 * 2 ^ d),
    gLit (2 ^ d), ptr flagsE * gLit (2 ^ d)]

/-- A heap hint's words where the memory holds a run at its pointer, from the hint's offset. -/
private theorem heapWords {rd : Reader} {σ : Val} {p : V} {off : ℕ} {pre ws : List E}
    (hp : pre.length = off) (h : ReadsAt rd (σ p) (pre ++ ws)) :
    (Dest.heap p off ws.length).words rd σ = ws := by
  refine List.ext_getElem (by simp [Dest.words]) fun k h1 h2 ↦ ?_
  simp only [Dest.words, List.getElem_map, List.getElem_range]
  have hk := h (off + k) (by rw [List.length_append]; omega)
  rw [hk.2, List.getElem_append_right (by omega)]
  simp only [hp, Nat.add_sub_cancel_left, Option.getD_some]

/-- **The honest valuation pops the two entries**, on a memory that holds the buffers. -/
theorem chVal_pops {rd : Reader} {d capE flagsE height : ℕ} {ops : List Opening}
    (hc : ReadsAt rd (ptr capE) (capBuf height d ops))
    (hfl : ReadsAt rd (ptr flagsE) (flagsBuf height d ops)) :
    (chHints d).flatMap (Atom.pops rd (chVal d capE flagsE)) = capPops height d ops := by
  have e1 : (Dest.heap (.n 1) 3 (3 * (2 ^ (d + 1) - 1))).words rd (chVal d capE flagsE) =
      capCellsOf height d ops := by
    rw [← length_capCellsOf height d ops]
    exact heapWords (pre := [0, 0, 0]) rfl hc
  have e2 : (Dest.heap (.n 3) 2 (2 ^ (d + 1) - 2)).words rd (chVal d capE flagsE) =
      capFlagsOf height d ops := by
    rw [← length_capFlagsOf height d ops]
    exact heapWords (pre := [0, 1]) rfl hfl
  simp only [chHints, List.flatMap_cons, List.flatMap_nil, Atom.pops, Hint.pops, List.nil_append,
    List.append_nil, List.cons_append, e1, e2, capPops]

/-! ## Placed -/

/-- **The shape of a call of `lean_pcs_cap_hints`** at the function `f` of a cap of `cd` levels: its
node, the cap's and its flags' buffers its `HeapBuf`s, six words and two a leaf, above `lean_pcs_cap`'s
leaf at the count of the cap's leaves. -/
def capShp (f : FnId) (cd : ℕ) : Shp :=
  .node f (8 * 2 ^ cd) [.leaf fn_idx% «lean_pcs_cap» [(2, 2 ^ cd)]]

/-- The honest valuation's hints fall through, set up no frame and pop the two entries. -/
theorem chVal_fallPops {rd : Reader} {d capE flagsE height : ℕ} {ops : List Opening}
    (hc : ReadsAt rd (ptr capE) (capBuf height d ops))
    (hfl : ReadsAt rd (ptr flagsE) (flagsBuf height d ops)) :
    FallPops rd (chVal d capE flagsE) ((chHints d).map Stmt.atom) (capPops height d ops) := by
  refine ⟨(chHints d).map Ev.atom, ?_, ?_, ?_⟩
  · have h := Digest.vp_walk_atoms (chVal d capE flagsE) [] (chHints d)
    rwa [List.append_nil] at h
  · exact List.filterMap_eq_nil_iff.mpr fun e he ↦ by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
      rfl
  · rw [evPops, List.flatMap_map]
    exact chVal_pops hc hfl

/-- **`lean_pcs_cap_hints`, placed**, at a deployed depth, on the openings `ops` of a walk to `root` in
a tree of `height` levels: on any layout, at every frame pointer, the call is complete within its
frame, its two buffers and the words `y` of `lean_pcs_cap`'s leaf, returning the buffers at the honest
cap pushes, by a tree of its shape that pops the two entries and is exact at every node. -/
theorem lean_pcs_cap_hints_placed {p : FnId × ℕ} (hp : p ∈ capHintsNames) {height : ℕ}
    (hcd : p.2 ≤ height) {root : Digest320} {ops : List Opening}
    (hw : Walk treeHash root height ops) (hne : ops ≠ []) (Lin : Layout) {y : ℕ}
    (hy : (Shp.leaf fn_idx% «lean_pcs_cap» [(2, 2 ^ p.2)]).eval true wcertOf LeanVM.Guest.Deployed.fs =
      some y) :
    CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16 p.1 Lin []
      (CapOut height p.2 ops) (PlacedT (capShp p.1 p.2) (capPops height p.2 ops))
      (LeanVM.Guest.Deployed.fs p.1 + 8 * 2 ^ p.2 + y) := by
  obtain ⟨fn, hf, hpar, hbody⟩ := chFound hp
  obtain ⟨hd2, hd7⟩ := capHints_depth hp
  have hpin : Stmt.blockNextOk isComputed pinsInverse fn.body = true := by
    rw [hbody]
    exact List.all_eq_true.mp chBody_pin p hp
  have hfree := ch_exactFree p hp
  have hloop : coreProgram.loop p.1 = false := by
    have := List.all_eq_true.mp ch_notLoop p hp
    simpa using this
  obtain ⟨f, d⟩ := p
  have hmin : leanPcsCapMin = 2 := rfl
  have hd1 : 1 ≤ d := by
    have : leanPcsCapMin ≤ d := hd2
    omega
  have hpow : (2 : ℕ) ^ (d + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow' : (2 : ℕ) ^ d ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hd7
  have hsum : [3 * 2 ^ (d + 1), 2 ^ (d + 1)].sum = 8 * 2 ^ d := by
    simp only [List.sum_cons, List.sum_nil, pow_succ]
    omega
  have hg0 : gLit (3 * 2 ^ (d + 1)) = ofK (addressOfIndex (3 * 2 ^ (d + 1))) :=
    (word_gpowM (by omega)).trans (gen_pow_eq_ofK _)
  have hg2 : gLit (2 ^ (d + 1)) = ofK (addressOfIndex (2 ^ (d + 1))) :=
    (word_gpowM (by omega)).trans (gen_pow_eq_ofK _)
  have hg9 : gLit (2 ^ d) = gen ^ 2 ^ d := word_gpowM (by omega)
  have hg3 : gLit (3 * 2 ^ d) = gen ^ (3 * 2 ^ d) := word_gpowM (by omega)
  -- the buffers, and what a memory holding them holds
  set sizes : List ℕ := [3 * 2 ^ (d + 1), 2 ^ (d + 1)] with hsizes
  set own : List (List E) := [capBuf height d ops, flagsBuf height d ops] with hown
  have hmc : ∀ b, (b, capBuf height d ops) ∈ bufL b sizes own := fun _ ↦ List.mem_cons_self
  have hmf : ∀ b, (b + 3 * 2 ^ (d + 1), flagsBuf height d ops) ∈ bufL b sizes own :=
    fun _ ↦ List.mem_cons_of_mem _ List.mem_cons_self
  have hmem : ∀ b rd, MemL rd (bufL b sizes own) →
      MemL rd [(b, capBuf height d ops), (b + 3 * 2 ^ (d + 1), flagsBuf height d ops)] :=
    fun _ _ h ↦ h
  have h := completeAt_flatOutDTBR (fs := LeanVM.Guest.Deployed.fs) (cert := cert) hf
    hloop 16 Lin []
    (fun fp ↦ [ptr (fp + LeanVM.Guest.Deployed.fs f),
      ptr (fp + LeanVM.Guest.Deployed.fs f + 3 * 2 ^ d),
      ptr (fp + LeanVM.Guest.Deployed.fs f + 3 * 2 ^ (d + 1) + 2 ^ d)])
    (CapOut height d ops) (pre := chPre d) (vs := chRets) hbody rfl rfl sizes (fun _ ↦ own)
    (fun _ ↦ .cons (length_capBuf height d ops).le (.cons (length_flagsBuf height d ops).le .nil))
    (fun fp ↦ ⟨_, _, rfl, rfl⟩)
    (fun fp ↦ [⟨fn_idx% «lean_pcs_cap», true, [ptr (fp + LeanVM.Guest.Deployed.fs f),
      ptr (fp + LeanVM.Guest.Deployed.fs f + 3 * 2 ^ (d + 1)), gen ^ 2 ^ d],
      bufL (fp + LeanVM.Guest.Deployed.fs f) sizes own, Returns []⟩])
    (fun rd σ ↦ FallPops rd σ ((chHints d).map Stmt.atom) (capPops height d ops))
    [fun t ↦ ∀ rd, PlacedT (.leaf fn_idx% «lean_pcs_cap» [(2, 2 ^ d)]) [] rd t] [y] y
    (fun fp ↦ ⟨fun _ ↦ lean_pcs_cap_placed_all hcd hw hne _ _ _ (fun rd hm ↦ by
      obtain ⟨a, b, c, -, -, -⟩ := capOut_mem hw hne hd1 (hmem _ rd hm)
      exact ⟨a, b, c⟩) hy, trivial⟩)
    (fun _ ↦ by simp [kidsBoundL]) (fun _ ↦ le_rfl)
    (fun fp k hk _ i hi ↦ by
      obtain rfl := List.mem_singleton.mp hk
      exact Or.inr hi)
    (fun fp rd hB _ k hk ↦ by
      obtain rfl := List.mem_singleton.mp hk
      exact hB) ?_
  · rw [hsum] at h
    refine h.monoV le_rfl fun rd t rets hv hT ↦ ?_
    obtain ⟨σ, ks, rfl, hQ, hcs, -, hkT⟩ := hT
    have hv' := hv
    obtain ⟨fn', hf', -, es, vs, hwk, -, -, hkv⟩ := hv'
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [hcs fn es vs hf hwk] at hkv
    obtain ⟨k0, rfl⟩ : ∃ k0, ks = [k0] := by
      match ks, kidsValid_len hkv with
      | [k0], _ => exact ⟨k0, rfl⟩
    have hk0 : ∀ rd, PlacedT (.leaf fn_idx% «lean_pcs_cap» [(2, 2 ^ d)]) [] rd k0 := hkT.1 rfl
    refine ⟨⟨⟨σ, _, _, rfl, fun fn' es' vs' hf'' hw'' ↦ ?_⟩, ?_⟩,
      every_exact_of_free hfree hv rfl rd⟩
    · rw [hf, Option.some.injEq] at hf''
      subst hf''
      rw [hcs fn es' vs' hf hw'']
      exact ⟨le_rfl, fun _ ↦ (hk0 rd).1.1, trivial⟩
    · rw [Tree.pops_of_prefix hv hf (show fn.body = (chHints d).map Stmt.atom ++
          (chRest d ++ [.ret chRets]) by rw [hbody, chBody, chPre, List.append_assoc])
        (SplicePops.of_fallPops hQ) rfl (List.nil_append _).symm]
      simp only [Tree.popsKids, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [← List.append_nil (capPops height d ops)]
      exact (SameStreams.of_eq rfl).append (hk0 rd).1.2
  · intro fp outs ho rd _ hB _
    set capE := fp + LeanVM.Guest.Deployed.fs f with hcE
    have hc : ReadsAt rd (ptr capE) (capBuf height d ops) := hB _ (hmc capE)
    have hfl : ReadsAt rd (ptr (capE + 3 * 2 ^ (d + 1))) (flagsBuf height d ops) :=
      hB _ (hmf capE)
    obtain ⟨hcells, hroot, hflags, -, -, -⟩ := capOut_mem hw hne hd1 (hmem capE rd hB)
    have hlc := length_capBuf height d ops
    have hlf := length_flagsBuf height d ops
    have h2 : (2 : ℕ) ^ 1 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨o, rfl⟩ : ∃ o, outs = [o] := by
      match outs, ho with
      | [o], _ => exact ⟨o, rfl⟩
    have ho1 : o.1 = [] := (ho.1 rfl).1
    refine ⟨chVal d capE (capE + 3 * 2 ^ (d + 1)), by rw [hpar]; rfl, fun s hs ↦ ?_, ?_, ?_, rfl,
      ?_, ?_, chVal_fallPops hc hfl⟩
    · simp only [chPre, chRest, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with ⟨a, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · rw [hbody]
      simp only [chBody, chPre, chHints, chRest, chRets, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
      refine ⟨rfl, trivial, rfl, trivial, rfl, ?_, rfl, ?_, rfl, ?_, trivial, trivial, rfl, ?_,
        rfl, rfl, rfl, rfl, rfl, ?_⟩
      · show LoadHolds rd (ptr capE) 0 (word 0 0)
        rw [word_zero]
        exact hc 0 (by omega)
      · show LoadHolds rd (ptr (capE + 3 * 2 ^ (d + 1))) 0 (word 0 0)
        rw [word_zero]
        exact hfl 0 (by omega)
      · show LoadHolds rd (ptr (capE + 3 * 2 ^ (d + 1))) 1 (word 1 0)
        rw [word_one]
        exact hfl 1 (by omega)
      · show coreProgram.Rel rd fn_idx% «lean_pcs_cap»
          [ptr capE, ptr (capE + 3 * 2 ^ (d + 1)), gLit (2 ^ d)] []
        rw [hg9]
        exact lean_pcs_cap_of_pushes hcd hw hne hroot hcells hflags
      · show [ptr capE, ptr capE * gLit (3 * 2 ^ d),
          ptr (capE + 3 * 2 ^ (d + 1)) * gLit (2 ^ d)] = _
        rw [hg3, hg9, ofK_addr_mul_gen_pow, ofK_addr_mul_gen_pow]
    · show [logG (gLit (3 * 2 ^ (d + 1))), logG (gLit (2 ^ (d + 1)))] = _
      rw [hg0, hg2, logG_spec (by omega), logG_spec (by omega)]
    · refine ⟨rfl, rfl, fun _ ↦ ⟨?_, ho1.symm⟩, trivial⟩
      show [ptr capE, ptr (capE + 3 * 2 ^ (d + 1)), gLit (2 ^ d)] = _
      rw [hg9]
    · intro q hq
      simp only [chPre, chHints, chRest, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.flatMap_cons, List.flatMap_nil, loadsEv, Stmt.loadS,
        Option.toList_none, Option.toList_some, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨capE + 0, Main.addr_ofK capE 0, Or.inr ⟨_, hmc capE, Nat.le_add_right _ _, by
          show capE + 0 < capE + (capBuf height d ops).length
          omega⟩⟩
      · exact ⟨capE + 3 * 2 ^ (d + 1) + 0, Main.addr_ofK _ 0,
          Or.inr ⟨_, hmf capE, Nat.le_add_right _ _, by
            show capE + 3 * 2 ^ (d + 1) + 0 < capE + 3 * 2 ^ (d + 1) +
              (flagsBuf height d ops).length
            omega⟩⟩
      · exact ⟨capE + 3 * 2 ^ (d + 1) + 1, Main.addr_ofK _ 1,
          Or.inr ⟨_, hmf capE, Nat.le_add_right _ _, by
            show capE + 3 * 2 ^ (d + 1) + 1 < capE + 3 * 2 ^ (d + 1) +
              (flagsBuf height d ops).length
            omega⟩⟩

/-- The count's arms of the cap hints are the functions of `capHintsNames`. -/
theorem capHintsArms_eq : leanPcsCapHintsArms = capHintsNames.map (·.1) := by decide

end
end LeanVM.Guest.B1.LeanPcs
