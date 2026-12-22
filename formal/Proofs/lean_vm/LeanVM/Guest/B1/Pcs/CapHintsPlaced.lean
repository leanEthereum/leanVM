/-
  LeanVM.Guest.B1.Pcs.CapHintsPlaced

  `pcs_cap_hints`, placed: it allocates the cap's two buffers, pops the honest cap pushes into them
  and returns them with the count of the cap's leaves.
-/

module

public import LeanVM.Guest.B1.Pcs.CapPushes
public import LeanVM.Guest.B1.Pcs.Placed
public import LeanVM.Guest.Budget.PcsLeafWords
public import LeanVM.Guest.B1.Tables.FlatAtT
public import LeanVM.Guest.Exact.Free
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Pow
import LeanVM.Guest.StmtsAppend

/-!
# `pcs_cap_hints`, placed

`pcs_cap_hints(depth)` allocates the cap's buffer, `3 · 2^(depth + 1)` words, and its flags',
`2^(depth + 1)`, stores `0` at the first cell of each and `1` at the root's flag, hints the
`pcs_caps` entry from the cell `3` of the cap and the `pcs_cap_active` entry from the cell `2` of
the flags, and returns the two buffers and `g^(2^depth)`.

* `chAtoms`, `chBody`, `chCheck_all`, `chFound`: the six deployed specializations are one
  template;
* `capBuf`, `flagsBuf`, `CapOut`: the two buffers' honest final words, and what a call returns:
  their pointers, the count of the cap's leaves, and the buffers as its output's layout;
* `chVal`: the body's honest valuation;
* **`pcs_cap_hints_placed`**: at every frame pointer the call is complete within its frame and its
  two buffers, by a tree of its leaf that pops the two entries and is exact at every node;
* `capHintsArms_eq`, `capHints_eval`: those words are within the leaf's bound in the tree's
  shape.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanPcs

@[expose] public section

/-! ## The template -/

/-- `g^n` as the guest's literal. -/
def gLit (n : ℕ) : E := word (Pow.gpowM n) 0

theorem gLit_eq {n : ℕ} (hn : n < 2 ^ 20) : gLit n = ofK (addressOfIndex n) := by
  rw [gLit, word_eOfNat]
  show ofK (K.ofBits (Pow.gpowM n)) = _
  rw [Pow.ofBits_gpowM hn]

/-- **`pcs_cap_hints`' atoms** at a cap of `d` levels: the two buffers, the three stores, the two
hints and the returned words. -/
def chAtoms (d : ℕ) : List Atom :=
  [.const (.n 0) (gLit (3 * 2 ^ (d + 1))), .hint (.allocDyn (.n 1) (.n 0)),
    .const (.n 2) (gLit (2 ^ (d + 1))), .hint (.allocDyn (.n 3) (.n 2)),
    .const (.n 4) (word 0 0), .load (.n 4) (.n 1) 0,
    .const (.n 5) (word 0 0), .load (.n 5) (.n 3) 0,
    .const (.n 6) (word 1 0), .load (.n 6) (.n 3) 1,
    .hint (.witness "pcs_caps" (.heap (.n 1) 3 (3 * (2 ^ (d + 1) - 1)))),
    .hint (.witness "pcs_cap_active" (.heap (.n 3) 2 (2 ^ (d + 1) - 2))),
    .copy (.n 7) (.n 1), .copy (.n 8) (.n 3), .const (.n 9) (gLit (2 ^ d))]

/-- The values `pcs_cap_hints` returns: the cap, its flags, the count of its leaves. -/
def chRets : List V := [.n 7, .n 8, .n 9]

/-- **`pcs_cap_hints`' body** at a cap of `d` levels. -/
def chBody (d : ℕ) : List Stmt := (chAtoms d).map Stmt.atom ⧺ [.ret chRets]

/-- Whether a deployed specialization has the template's body and no parameter. -/
noncomputable def chCheck (p : FnId × ℕ) : Bool := fnIs coreProgram p.1 [] (chBody p.2)

theorem chCheck_all : capHintsNames.all chCheck = true := by decide +kernel

/-- **A deployed `pcs_cap_hints` is the template.** -/
theorem chFound {p : FnId × ℕ} (hp : p ∈ capHintsNames) :
    ∃ fn : Fn, coreProgram.find? p.1 = some fn ∧ fn.params = [] ∧ fn.body = chBody p.2 :=
  fnIs_sound (List.all_eq_true.mp chCheck_all p hp)

theorem ch_notLoop : capHintsNames.all (fun p ↦ !coreProgram.loop p.1) = true := by decide +kernel

/-- `pcs_cap_hints` has no computed hint. -/
theorem ch_exactFree : ∀ p ∈ capHintsNames, ExactFreeG p.1 := by
  intro p hp
  simp only [capHintsNames, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exactFreeG_of (j := idx% «pcs_cap_hints__L2») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «pcs_cap_hints__L3») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «pcs_cap_hints__L4») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «pcs_cap_hints__L5») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «pcs_cap_hints__L6») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «pcs_cap_hints__L7») (by decide +kernel)

/-- The deployed depths are from `PCS_CAP_MIN` to `7`. -/
theorem capHints_depth {p : FnId × ℕ} (hp : p ∈ capHintsNames) : pcsCapMin ≤ p.2 ∧ p.2 ≤ 7 := by
  simp only [capHintsNames, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## The buffers -/

/-- **The cap's buffer**, its honest final words: three cells no node has, then the `pcs_caps`
entry. -/
def capBuf (height cd : ℕ) (ops : List Opening) : List E := [0, 0, 0] ++ capCellsOf height cd ops

/-- **The flags' buffer**: a cell no node has, the root's flag `1`, then the `pcs_cap_active`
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

/-- **What `pcs_cap_hints` returns** at a cap of `cd` levels in a tree of `height` levels, on the
opened queries' openings `ops`: the cap's and its flags' pointers and `g^(2^cd)`, and the two
buffers at their honest words as its output's layout. -/
def CapOut (height cd : ℕ) (ops : List Opening) : List E → Layout → Prop := fun rets L ↦
  ∃ capE flagsE : ℕ, rets = [ptr capE, ptr flagsE, gen ^ 2 ^ cd] ∧
    L = [(capE, capBuf height cd ops), (flagsE, flagsBuf height cd ops)]

/-- **The two entries `pcs_cap_hints` pops**, the cap's pushes at a cap of `cd` levels. -/
def capPops (height cd : ℕ) (ops : List Opening) : List Pop :=
  [("pcs_caps", capCellsOf height cd ops), ("pcs_cap_active", capFlagsOf height cd ops)]

theorem capPops_eq (height : ℕ) (ops : List Opening) :
    capPops height (Prover.pcsCapDepth height) ops = Prover.pcsCapPushes height ops := rfl

/-! ## The honest valuation -/

/-- **The honest valuation of `pcs_cap_hints`' body**, its buffers at `capE` and `flagsE`. -/
noncomputable def chVal (d capE flagsE : ℕ) : Val :=
  Val.ofArgs [gLit (3 * 2 ^ (d + 1)), ptr capE, gLit (2 ^ (d + 1)), ptr flagsE, word 0 0,
    word 0 0, word 1 0, ptr capE, ptr flagsE, gLit (2 ^ d)]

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
    (chAtoms d).flatMap (Atom.pops rd (chVal d capE flagsE)) = capPops height d ops := by
  have e1 : (Dest.heap (.n 1) 3 (3 * (2 ^ (d + 1) - 1))).words rd (chVal d capE flagsE) =
      capCellsOf height d ops := by
    rw [← length_capCellsOf height d ops]
    exact heapWords (pre := [0, 0, 0]) rfl hc
  have e2 : (Dest.heap (.n 3) 2 (2 ^ (d + 1) - 2)).words rd (chVal d capE flagsE) =
      capFlagsOf height d ops := by
    rw [← length_capFlagsOf height d ops]
    exact heapWords (pre := [0, 1]) rfl hfl
  simp only [chAtoms, List.flatMap_cons, List.flatMap_nil, Atom.pops, Hint.pops, List.nil_append,
    List.append_nil, List.cons_append, e1, e2, capPops]

/-! ## Placed -/

/-- **`pcs_cap_hints`, placed**, at a deployed depth: on any layout, at every frame pointer, the
call is complete within its frame and its two buffers, which it returns holding the honest cap
pushes of the openings `ops` in a tree of `height` levels, by a tree of its leaf that pops the two
entries and is exact at every node. -/
theorem pcs_cap_hints_placed {p : FnId × ℕ} (hp : p ∈ capHintsNames) (height : ℕ)
    (ops : List Opening) (Lin : Layout) :
    CompleteAtDTBR LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 p.1 Lin []
      (CapOut height p.2 ops) (PlacedT (.leaf p.1 []) (capPops height p.2 ops))
      (LeanVM.Guest.B2C.fs p.1 + 8 * 2 ^ p.2) := by
  obtain ⟨fn, hf, hpar, hbody⟩ := chFound hp
  obtain ⟨-, hd7⟩ := capHints_depth hp
  obtain ⟨f, d⟩ := p
  have hloop : coreProgram.loop f = false := by
    have := List.all_eq_true.mp ch_notLoop _ hp
    simpa using this
  have hpow : (2 : ℕ) ^ (d + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow' : (2 : ℕ) ^ d ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hd7
  have hsum : [3 * 2 ^ (d + 1), 2 ^ (d + 1)].sum = 8 * 2 ^ d := by
    simp only [List.sum_cons, List.sum_nil, pow_succ]
    omega
  have hg0 : gLit (3 * 2 ^ (d + 1)) = ofK (addressOfIndex (3 * 2 ^ (d + 1))) :=
    gLit_eq (by omega)
  have hg2 : gLit (2 ^ (d + 1)) = ofK (addressOfIndex (2 ^ (d + 1))) := gLit_eq (by omega)
  have hg9 : gLit (2 ^ d) = gen ^ 2 ^ d := by rw [gLit_eq (by omega), gen_pow_eq_ofK]
  have h := completeAt_flatOutDTBR (fs := LeanVM.Guest.B2C.fs) (cert := LeanVM.Guest.B2C.cert) hf
    hloop 16 Lin []
    (fun fp ↦ [ptr (fp + LeanVM.Guest.B2C.fs f),
      ptr (fp + LeanVM.Guest.B2C.fs f + 3 * 2 ^ (d + 1)), gen ^ 2 ^ d])
    (CapOut height d ops) (pre := (chAtoms d).map Stmt.atom) (vs := chRets) hbody rfl rfl
    [3 * 2 ^ (d + 1), 2 ^ (d + 1)] (fun _ ↦ [capBuf height d ops, flagsBuf height d ops])
    (fun _ ↦ .cons (length_capBuf height d ops).le (.cons (length_flagsBuf height d ops).le .nil))
    (fun fp ↦ ⟨_, _, rfl, rfl⟩) (fun _ ↦ [])
    (fun rd σ ↦ (chAtoms d).flatMap (Atom.pops rd σ) = capPops height d ops) [] [] 0
    (fun _ ↦ trivial) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ h ↦ absurd h (by simp))
    (fun _ _ _ _ _ h ↦ absurd h (by simp)) ?_
  · rw [hsum, Nat.add_zero] at h
    refine h.monoV le_rfl fun rd t rets hv hT ↦ ?_
    obtain ⟨σ, ks, rfl, hQ, -, -, -⟩ := hT
    have hv' := hv
    obtain ⟨fn', hf', -, es, vs, hw, -, -, -⟩ := hv'
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    have hwa := walk_atoms σ (chAtoms d) chRets
    rw [show (chAtoms d).map Stmt.atom ++ [.ret chRets] = fn.body from hbody.symm, hw,
      Out.ret.injEq] at hwa
    obtain ⟨rfl, -⟩ := hwa
    refine ⟨⟨⟨rfl, fun _ _ _ _ q hq ↦ absurd hq List.not_mem_nil⟩, SameStreams.of_eq ?_⟩,
      every_exact_of_free (ch_exactFree _ hp) hv rfl rd⟩
    have hc : calls ((chAtoms d).map Ev.atom) = [] :=
      List.filterMap_eq_nil_iff.mpr fun e he ↦ by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
        rfl
    have hs := splice_append_of_calls_nil (rd := rd) (σ := σ) []
      (Tree.popsKids coreProgram rd ks) hc
    rw [List.append_nil] at hs
    rw [Tree.pops_node hf hw, hs]
    show evPops rd σ _ ++ [] = _
    rw [List.append_nil, evPops, List.flatMap_map]
    exact hQ
  · intro fp outs ho rd _ hB _
    set capE := fp + LeanVM.Guest.B2C.fs f with hcE
    have hmc : (capE, capBuf height d ops) ∈
        bufL capE [3 * 2 ^ (d + 1), 2 ^ (d + 1)] [capBuf height d ops, flagsBuf height d ops] :=
      List.mem_cons_self
    have hmf : (capE + 3 * 2 ^ (d + 1), flagsBuf height d ops) ∈
        bufL capE [3 * 2 ^ (d + 1), 2 ^ (d + 1)] [capBuf height d ops, flagsBuf height d ops] :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have hc : ReadsAt rd (ptr capE) (capBuf height d ops) := hB _ hmc
    have hfl : ReadsAt rd (ptr (capE + 3 * 2 ^ (d + 1))) (flagsBuf height d ops) := hB _ hmf
    have hlc := length_capBuf height d ops
    have hlf := length_flagsBuf height d ops
    have h2 : (2 : ℕ) ^ 1 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨chVal d capE (capE + 3 * 2 ^ (d + 1)), by rw [hpar]; rfl, fun s hs ↦ ?_, ?_, ?_, rfl,
      ?_, ?_, chVal_pops hc hfl⟩
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
      trivial
    · rw [hbody]
      simp only [chBody, chAtoms, chRets, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
      refine ⟨rfl, trivial, rfl, trivial, rfl, ?_, rfl, ?_, rfl, ?_, trivial, trivial, rfl, rfl,
        rfl, ?_⟩
      · show LoadHolds rd (ptr capE) 0 (word 0 0)
        rw [word_zero]
        exact hc 0 (by omega)
      · show LoadHolds rd (ptr (capE + 3 * 2 ^ (d + 1))) 0 (word 0 0)
        rw [word_zero]
        exact hfl 0 (by omega)
      · show LoadHolds rd (ptr (capE + 3 * 2 ^ (d + 1))) 1 (word 1 0)
        rw [word_one]
        exact hfl 1 (by omega)
      · show [ptr capE, ptr (capE + 3 * 2 ^ (d + 1)), gLit (2 ^ d)] = _
        rw [hg9]
    · show [logG (gLit (3 * 2 ^ (d + 1))), logG (gLit (2 ^ (d + 1)))] = _
      rw [hg0, hg2, logG_spec (by omega), logG_spec (by omega)]
    · match outs, ho with
      | [], _ => trivial
    · intro q hq
      simp only [chAtoms, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        loadsEv, Stmt.loadS, Option.toList_none, Option.toList_some, List.nil_append,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨capE + 0, Main.addr_ofK capE 0, Or.inr ⟨_, hmc, Nat.le_add_right _ _, by
          show capE + 0 < capE + (capBuf height d ops).length
          omega⟩⟩
      · exact ⟨capE + 3 * 2 ^ (d + 1) + 0, Main.addr_ofK _ 0, Or.inr ⟨_, hmf, Nat.le_add_right _ _, by
          show capE + 3 * 2 ^ (d + 1) + 0 < capE + 3 * 2 ^ (d + 1) + (flagsBuf height d ops).length
          omega⟩⟩
      · exact ⟨capE + 3 * 2 ^ (d + 1) + 1, Main.addr_ofK _ 1, Or.inr ⟨_, hmf, Nat.le_add_right _ _, by
          show capE + 3 * 2 ^ (d + 1) + 1 < capE + 3 * 2 ^ (d + 1) + (flagsBuf height d ops).length
          omega⟩⟩

/-- The count's arms of the cap hints are this package's. -/
theorem capHintsArms_eq : pcsCapHintsArms = capHintsNames.map (·.1) := by decide

/-- **The cap hints' words are within their leaf's bound** in the tree's shape, at the arm `j`,
the depth `j + PCS_CAP_MIN`. -/
theorem capHints_eval {j : ℕ} (hj : j < 6) :
    ∃ v, (armShp pcsCapHintsArms j []).eval true wcertOf LeanVM.Guest.B2C.fs = some v ∧
      LeanVM.Guest.B2C.fs (pcsCapHintsArms.getD j 0) + 8 * 2 ^ (j + pcsCapMin) ≤ v :=
  capHints_words_le hj

end
end LeanVM.Guest.B1.Pcs
