/-
  LeanVM.Guest.B1.LeanPcs.PairPlaced

  `lean_pcs_pair` and `lean_pcs_odd_value`, placed: they pop their elements and lay them out in the claim's
  cells.
-/

module

public import LeanVM.Guest.B1.LeanPcs.ObsNode
public import LeanVM.Guest.B1.LeanPcs.BytePlaced
public import LeanVM.Guest.B1.LeanPcs.PairFns
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Vc
import LeanVM.Core.Lemmas
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.Memory.GuestWf

/-!
# The claim's elements, placed

`lean_pcs_pair(tabs, el, cells, carry)` pops two elements of the stream `lean_pcs_elem` into `el`, takes
each to its four pieces (`lean_pcs_element`) and writes three cells of the claim and the next carry.
`lean_pcs_odd_value` does the same for the last element of a claim of an odd number of variables.
Each is complete placed on a layout that holds the exponent table and the caller's words the call
reads and writes, by a tree that pops its elements, in order, and is exact at every node.

* `loadAt`, `loadAt_add`: a word of a layout's run, as a load;
* `elemC`: the call relation that gives `lean_pcs_element`'s returns;
* **`lean_pcs_pair_complete`**, **`lean_pcs_odd_value_complete`**.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (Layout MemL RegionL spliceS)
open LeanVM.Guest.B1.VerifySub (ptr)

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## Words of a layout -/

/-- A word of a run of a layout, as a load. -/
theorem loadAt {rd : Reader} {L : Main.Layout} (hm : MemL rd L) {e : ℕ} {ws : List E}
    (h : (e, ws) ∈ L) {i : ℕ} (hi : i < ws.length) : LoadHolds rd (ptr e) i ws[i] :=
  hm _ h i hi

/-- A word of a run of a layout that starts `j` words after a pointer, as a load. -/
theorem loadAt_add {rd : Reader} {L : Main.Layout} (hm : MemL rd L) {b j : ℕ} {ws : List E}
    (h : (b + j, ws) ∈ L) {i : ℕ} (hi : i < ws.length) : LoadHolds rd (ptr b) (j + i) ws[i] := by
  have h' := loadAt hm h hi
  rw [VerifySub.ptr_add, loadHolds_mul_gen_pow] at h'
  exact h'

/-- The call relation that gives `lean_pcs_element`'s returns: the pieces of its second argument. -/
def elemC : CallRel := fun _ as rs ↦ rs = elementPieces (as.getD 1 0)

/-! ## `lean_pcs_pair` -/

/-- `lean_pcs_pair`'s statements before its `ret`. -/
noncomputable def pairPre : List Stmt := (Fn.body fn% «lean_pcs_pair»).dropLast

theorem pair_split : Fn.body fn% «lean_pcs_pair» = pairPre ⧺ [.ret (retOf (Fn.body fn% «lean_pcs_pair»))] :=
  body_split (by decide +kernel)

theorem pair_params : Fn.params fn% «lean_pcs_pair» = [.n 0, .n 1, .n 2, .n 3] := rfl

theorem pair_flat : pairPre.all Core.Stmt.flat = true ∧ pairPre.all Digest.flatND = true ∧
    pairPre.all (dispIn []) = true ∧ pairPre.all noLoadIte = true := by
  decide +kernel

theorem pair_plain : pairPre.filterMap Main.Stmt.allocSz = [] ∧
    pairPre.filterMap Main.Stmt.addrS = [] := by
  decide +kernel

theorem pair_pin : Stmt.blockPinOk isComputed pinsAll [] (Fn.body fn% «lean_pcs_pair») = true := by
  decide +kernel

/-- `lean_pcs_pair`'s loads: the two elements, the carry, and its four stores. -/
theorem pair_loads : pairPre.filterMap B1.Stmt.loadS =
    [(.n 1, 0), (.n 1, 1), (.n 3, 0), (.n 2, 2), (.n 2, 3), (.n 2, 4), (.n 3, 1)] := by
  decide +kernel

/-- `lean_pcs_pair`'s calls: `lean_pcs_element` on each popped element. -/
theorem pair_calls : (pairPre.filterMap Main.Stmt.callS).map (fun c ↦ (c.1, c.2.1, c.2.2.1)) =
    [(none, fn_idx% «lean_pcs_element», .n 0 :: (fnObs fn% «lean_pcs_pair»).take 1),
      (none, fn_idx% «lean_pcs_element», .n 0 :: (fnObs fn% «lean_pcs_pair»).drop 1)] := by
  decide +kernel

/-- `lean_pcs_pair`'s skeleton: an element popped, its pieces, twice. -/
theorem pair_pops : pairPre.filterMap Digest.popSD =
    [some ("lean_pcs_elem", .stack ((fnObs fn% «lean_pcs_pair»).take 1)), none,
      some ("lean_pcs_elem", .stack ((fnObs fn% «lean_pcs_pair»).drop 1)), none] := by
  decide +kernel

/-- **`lean_pcs_pair`'s observed function on the honest words**: the two elements popped. -/
theorem lean_pcs_pair_sem {rd : Reader} {tabs el cells carry x x' c : E}
    (h : PairOut rd el cells carry x x' c) :
    (obsFn fn% «lean_pcs_pair» (fnObs fn% «lean_pcs_pair»)).Sem elemC rd
      ([tabs, el, cells, carry] ++ [x, x']) [] := by
  obtain ⟨h0, h1, hc, h2, h3, h4, h5⟩ := h
  show (obsFn fn% «lean_pcs_pair» (fnObs fn% «lean_pcs_pair»)).Sem elemC rd [tabs, el, cells, carry, x, x'] []
  vc []
  refine ⟨h0, _, _, _, _, (elementPieces_nat x).symm, h1, _, _, _, _, (elementPieces_nat x').symm,
    c, hc, h2, ?_, ?_, ?_, trivial⟩
  · rw [word_pack]
    exact h3
  · rw [word_add_disjoint _ (sNat_lt x), word_pack]
    exact h4
  · rw [word_pack]
    exact h5

/-- **`lean_pcs_pair`, placed**: on a layout that holds the exponent table, the two elements `x`, `x'`
at `el`, the carry `c` and the next one at `carry`, and the three claim cells from `cells[2]`, the
call is complete, pops `x` then `x'` from `lean_pcs_elem` and is exact, within its frame and two of
`lean_pcs_element`'s. -/
theorem lean_pcs_pair_complete (x x' c : E) (sqE elE cellsE carryE : ℕ) (Lin : Main.Layout)
    (hsq : (sqE, expTabAllWords) ∈ Lin) (hel : (elE, [x, x']) ∈ Lin)
    (hcells : (cellsE + 2, [c + word 0 1 * word (2 ^ 16 * pNat x) 0, Sig.cellOf (qNat x) (rNat x),
      Sig.cellOf (sNat x + 2 ^ 16 * pNat x') (qNat x')]) ∈ Lin)
    (hcarry : (carryE, [c, Sig.cellOf (rNat x') (sNat x')]) ∈ Lin) :
    CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16 fn_idx% «lean_pcs_pair» Lin
      [ptr sqE * gen ^ winTabAt, ptr elE, ptr cellsE, ptr carryE] (Returns [])
      (PopsExact [("lean_pcs_elem", [x]), ("lean_pcs_elem", [x'])])
      (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_pair» + 2 * LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element») := by
  have key := node_complete (fs := LeanVM.Guest.Deployed.fs) (cert := cert)
    (find% «lean_pcs_pair») (by decide +kernel) pair_pin 16 Lin
    [ptr sqE * gen ^ winTabAt, ptr elE, ptr cellsE, ptr carryE] []
    (vs := retOf (Fn.body fn% «lean_pcs_pair»)) pair_flat.1 pair_flat.2.1
    pair_plain.2 [] (fun _ ↦ []) (fun _ ↦ List.Forall₂.nil)
    (fun _ ↦ [⟨fn_idx% «lean_pcs_element», true, [ptr sqE * gen ^ winTabAt, x], Lin,
        Returns (elementPieces x)⟩,
      ⟨fn_idx% «lean_pcs_element», true, [ptr sqE * gen ^ winTabAt, x'], Lin,
        Returns (elementPieces x')⟩])
    [([], fun _ ↦ True), ([], fun _ ↦ True)]
    [LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element», LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element»]
    (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element» + (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element» + 0))
    [("lean_pcs_elem", [x]), ("lean_pcs_elem", [x'])]
    (fun _ ↦ ⟨fun _ ↦ CompleteAtDTBR.ofPopsExactNil (lean_pcs_element_complete x sqE Lin hsq),
      fun _ ↦ CompleteAtDTBR.ofPopsExactNil (lean_pcs_element_complete x' sqE Lin hsq), trivial⟩)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ k hk _ i hi ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> exact Or.inl hi)
    (fun _ rd _ hLin k hk ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> exact hLin)
    (fun fp outs ho rd _ _ hLin ↦ ?_)
  · exact CompleteAtDTBR.mono (CompleteAtDTBR.toPopsExact key) (by rw [List.sum_nil]; omega)
      fun _ _ h ↦ h
  have hout : PairOut rd (ptr elE) (ptr cellsE) (ptr carryE) x x' c :=
    ⟨loadAt hLin hel (i := 0) (by simp), loadAt hLin hel (i := 1) (by simp),
      loadAt hLin hcarry (i := 0) (by simp), loadAt_add hLin hcells (i := 0) (by simp),
      loadAt_add hLin hcells (i := 1) (by simp), loadAt_add hLin hcells (i := 2) (by simp),
      loadAt hLin hcarry (i := 1) (by simp)⟩
  obtain ⟨σ, hp, hobs, hh⟩ := sem_obs
    (args := [ptr sqE * gen ^ winTabAt, ptr elE, ptr cellsE, ptr carryE]) rfl
    (lean_pcs_pair_sem (tabs := ptr sqE * gen ^ winTabAt) hout)
  rw [pair_params] at hp
  have s0 : σ (.n 0) = ptr sqE * gen ^ winTabAt := (List.cons.inj hp).1
  have s1 : σ (.n 1) = ptr elE := (List.cons.inj (List.cons.inj hp).2).1
  have s2 : σ (.n 2) = ptr cellsE := (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).1
  have s3 : σ (.n 3) = ptr carryE :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).2).1
  have hw := walk_of_split (σ := σ) pair_split pair_flat.1 pair_flat.2.2.1
  have hsat := walk_sat (P := coreProgram) _
    (coreProgram_wf _ (List.mem_of_find?_eq_some (find% «lean_pcs_pair»))) hh
  rw [hw] at hsat
  have hcalls : calls (pairPre.flatMap (flEvs σ)) = flatCalls pairPre σ :=
    (B1.flat_parts σ pairPre pair_flat.1).2.2.2.1
  have hcm : CallsMatch σ (flatCalls pairPre σ)
      [⟨fn_idx% «lean_pcs_element», true, [ptr sqE * gen ^ winTabAt, x], Lin,
          Returns (elementPieces x)⟩,
        ⟨fn_idx% «lean_pcs_element», true, [ptr sqE * gen ^ winTabAt, x'], Lin,
          Returns (elementPieces x')⟩] outs := by
    rw [flatCalls_noDisp pair_flat.2.2.1]
    refine callsMatch_of (H := fun _ as ↦ elementPieces (as.getD 1 0)) _ _ _ ho
      (fun c hc ht ↦ rets_of_ok hsat.1 c
        (by rw [hcalls, flatCalls_noDisp pair_flat.2.2.1]; exact hc) ht) ?_
    rw [pair_calls]
    refine .cons ⟨rfl, rfl, fun _ ↦ ⟨?_, fun _ _ h ↦ h.1⟩⟩
      (.cons ⟨rfl, rfl, fun _ ↦ ⟨?_, fun _ _ h ↦ h.1⟩⟩ .nil)
    · show (V.n 0 :: (fnObs fn% «lean_pcs_pair»).take 1).map σ = _
      rw [List.map_cons, List.map_take, hobs, s0]
      rfl
    · show (V.n 0 :: (fnObs fn% «lean_pcs_pair»).drop 1).map σ = _
      rw [List.map_cons, List.map_drop, hobs, s0]
      rfl
  refine ⟨elemC, σ, by rw [pair_params]; exact hp, hw, hh, by rw [pair_plain.1]; rfl,
    by rw [pair_plain.1]; rfl, hcm, ?_,
    kidsPopsOk_of_match hcm (by simp) rfl, ?_⟩
  · rw [B1.flatMap_loadsEv σ _ pair_flat.2.2.2, pair_loads]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨elE + 0, by rw [s1]; exact Main.addr_ofK elE 0,
        Or.inl (regionL_of_mem hel (by omega) (by simp))⟩
    · exact ⟨elE + 1, by rw [s1]; exact Main.addr_ofK elE 1,
        Or.inl (regionL_of_mem hel (by omega) (by simp))⟩
    · exact ⟨carryE + 0, by rw [s3]; exact Main.addr_ofK carryE 0,
        Or.inl (regionL_of_mem hcarry (by omega) (by simp))⟩
    · exact ⟨cellsE + 2, by rw [s2]; exact Main.addr_ofK cellsE 2,
        Or.inl (regionL_of_mem hcells (by omega) (by simp))⟩
    · exact ⟨cellsE + 3, by rw [s2]; exact Main.addr_ofK cellsE 3,
        Or.inl (regionL_of_mem hcells (by omega) (by simp))⟩
    · exact ⟨cellsE + 4, by rw [s2]; exact Main.addr_ofK cellsE 4,
        Or.inl (regionL_of_mem hcells (by omega) (by simp))⟩
    · exact ⟨carryE + 1, by rw [s3]; exact Main.addr_ofK carryE 1,
        Or.inl (regionL_of_mem hcarry (by omega) (by simp))⟩
  · rw [pair_pops]
    simp [spliceS, Dest.words, List.map_take, hobs]

/-! ## `lean_pcs_odd_value` -/

/-- `lean_pcs_odd_value`'s statements before its `ret`. -/
noncomputable def oddPre : List Stmt := (Fn.body fn% «lean_pcs_odd_value»).dropLast

theorem odd_split :
    Fn.body fn% «lean_pcs_odd_value» = oddPre ⧺ [.ret (retOf (Fn.body fn% «lean_pcs_odd_value»))] :=
  body_split (by decide +kernel)

theorem odd_params : Fn.params fn% «lean_pcs_odd_value» = [.n 0, .n 1, .n 2, .n 3] := rfl

theorem odd_flat : oddPre.all Core.Stmt.flat = true ∧ oddPre.all Digest.flatND = true ∧
    oddPre.all (dispIn []) = true ∧ oddPre.all noLoadIte = true := by
  decide +kernel

theorem odd_plain : oddPre.filterMap Main.Stmt.allocSz = [] ∧
    oddPre.filterMap Main.Stmt.addrS = [] := by
  decide +kernel

theorem odd_pin : Stmt.blockPinOk isComputed pinsAll [] (Fn.body fn% «lean_pcs_odd_value») = true := by
  decide +kernel

/-- `lean_pcs_odd_value`'s loads: the element, the carry, and its three stores. -/
theorem odd_loads : oddPre.filterMap B1.Stmt.loadS =
    [(.n 1, 0), (.n 2, 0), (.n 3, 0), (.n 3, 1), (.n 3, 2)] := by
  decide +kernel

/-- `lean_pcs_odd_value`'s call: `lean_pcs_element` on the popped element. -/
theorem odd_calls : (oddPre.filterMap Main.Stmt.callS).map (fun c ↦ (c.1, c.2.1, c.2.2.1)) =
    [(none, fn_idx% «lean_pcs_element», .n 0 :: fnObs fn% «lean_pcs_odd_value»)] := by
  decide +kernel

/-- `lean_pcs_odd_value`'s skeleton: the element popped, then its pieces. -/
theorem odd_pops : oddPre.filterMap Digest.popSD =
    [some ("lean_pcs_elem", .stack (fnObs fn% «lean_pcs_odd_value»)), none] := by
  decide +kernel

/-- **`lean_pcs_odd_value`'s observed function on the honest words**: the element popped. -/
theorem lean_pcs_odd_value_sem {rd : Reader} {tabs el carry dst x c : E}
    (h : OddValueOut rd el carry dst x c) :
    (obsFn fn% «lean_pcs_odd_value» (fnObs fn% «lean_pcs_odd_value»)).Sem elemC rd
      ([tabs, el, carry, dst] ++ [x]) [] := by
  obtain ⟨h0, hc, h1, h2, h3⟩ := h
  show (obsFn fn% «lean_pcs_odd_value» (fnObs fn% «lean_pcs_odd_value»)).Sem elemC rd
    [tabs, el, carry, dst, x] []
  vc []
  refine ⟨h0, _, _, _, _, (elementPieces_nat x).symm, c, hc, h1, ?_, h3, trivial⟩
  rw [word_pack]
  exact h2

/-- **`lean_pcs_odd_value`, placed**: on a layout that holds the exponent table, the element `x` at
`el`, the carry `c` at `carry` and the claim's last three cells at `dst`, the call is complete,
pops `x` from `lean_pcs_elem` and is exact, within its frame and `lean_pcs_element`'s. -/
theorem lean_pcs_odd_value_complete (x c : E) (sqE elE carryE dstE : ℕ) (Lin : Main.Layout)
    (hsq : (sqE, expTabAllWords) ∈ Lin) (hel : (elE, [x]) ∈ Lin) (hcarry : (carryE, [c]) ∈ Lin)
    (hdst : (dstE, [c + word 0 1 * word (2 ^ 16 * pNat x) 0, Sig.cellOf (qNat x) (rNat x),
      word (sNat x) 0]) ∈ Lin) :
    CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16 fn_idx% «lean_pcs_odd_value» Lin
      [ptr sqE * gen ^ winTabAt, ptr elE, ptr carryE, ptr dstE] (Returns [])
      (PopsExact [("lean_pcs_elem", [x])])
      (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_odd_value» +
          LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element») := by
  have key := node_complete (fs := LeanVM.Guest.Deployed.fs) (cert := cert)
    (find% «lean_pcs_odd_value») (by decide +kernel) odd_pin 16 Lin
    [ptr sqE * gen ^ winTabAt, ptr elE, ptr carryE, ptr dstE] []
    (vs := retOf (Fn.body fn% «lean_pcs_odd_value»)) odd_flat.1 odd_flat.2.1
    odd_plain.2 [] (fun _ ↦ []) (fun _ ↦ List.Forall₂.nil)
    (fun _ ↦ [⟨fn_idx% «lean_pcs_element», true, [ptr sqE * gen ^ winTabAt, x], Lin,
        Returns (elementPieces x)⟩])
    [([], fun _ ↦ True)] [LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element»]
    (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element» + 0) [("lean_pcs_elem", [x])]
    (fun _ ↦ ⟨fun _ ↦ CompleteAtDTBR.ofPopsExactNil (lean_pcs_element_complete x sqE Lin hsq), trivial⟩)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ k hk _ i hi ↦ by
      obtain rfl := List.mem_singleton.mp hk
      exact Or.inl hi)
    (fun _ rd _ hLin k hk ↦ by
      obtain rfl := List.mem_singleton.mp hk
      exact hLin)
    (fun fp outs ho rd _ _ hLin ↦ ?_)
  · exact CompleteAtDTBR.mono (CompleteAtDTBR.toPopsExact key) (by rw [List.sum_nil]; omega)
      fun _ _ h ↦ h
  have hout : OddValueOut rd (ptr elE) (ptr carryE) (ptr dstE) x c :=
    ⟨loadAt hLin hel (i := 0) (by simp), loadAt hLin hcarry (i := 0) (by simp),
      loadAt hLin hdst (i := 0) (by simp), loadAt hLin hdst (i := 1) (by simp),
      loadAt hLin hdst (i := 2) (by simp)⟩
  obtain ⟨σ, hp, hobs, hh⟩ := sem_obs
    (args := [ptr sqE * gen ^ winTabAt, ptr elE, ptr carryE, ptr dstE]) rfl
    (lean_pcs_odd_value_sem (tabs := ptr sqE * gen ^ winTabAt) hout)
  rw [odd_params] at hp
  have s0 : σ (.n 0) = ptr sqE * gen ^ winTabAt := (List.cons.inj hp).1
  have s1 : σ (.n 1) = ptr elE := (List.cons.inj (List.cons.inj hp).2).1
  have s2 : σ (.n 2) = ptr carryE := (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).1
  have s3 : σ (.n 3) = ptr dstE :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).2).1
  have hw := walk_of_split (σ := σ) odd_split odd_flat.1 odd_flat.2.2.1
  have hsat := walk_sat (P := coreProgram) _
    (coreProgram_wf _ (List.mem_of_find?_eq_some (find% «lean_pcs_odd_value»))) hh
  rw [hw] at hsat
  have hcalls : calls (oddPre.flatMap (flEvs σ)) = flatCalls oddPre σ :=
    (B1.flat_parts σ oddPre odd_flat.1).2.2.2.1
  have hcm : CallsMatch σ (flatCalls oddPre σ)
      [⟨fn_idx% «lean_pcs_element», true, [ptr sqE * gen ^ winTabAt, x], Lin,
          Returns (elementPieces x)⟩] outs := by
    rw [flatCalls_noDisp odd_flat.2.2.1]
    refine callsMatch_of (H := fun _ as ↦ elementPieces (as.getD 1 0)) _ _ _ ho
      (fun c hc ht ↦ rets_of_ok hsat.1 c
        (by rw [hcalls, flatCalls_noDisp odd_flat.2.2.1]; exact hc) ht) ?_
    rw [odd_calls]
    refine .cons ⟨rfl, rfl, fun _ ↦ ⟨?_, fun _ _ h ↦ h.1⟩⟩ .nil
    show (V.n 0 :: fnObs fn% «lean_pcs_odd_value»).map σ = _
    rw [List.map_cons, hobs, s0]
  refine ⟨elemC, σ, by rw [odd_params]; exact hp, hw, hh, by rw [odd_plain.1]; rfl,
    by rw [odd_plain.1]; rfl, hcm, ?_,
    kidsPopsOk_of_match hcm (by simp) rfl, ?_⟩
  · rw [B1.flatMap_loadsEv σ _ odd_flat.2.2.2, odd_loads]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨elE + 0, by rw [s1]; exact Main.addr_ofK elE 0,
        Or.inl (regionL_of_mem hel (by omega) (by simp))⟩
    · exact ⟨carryE + 0, by rw [s2]; exact Main.addr_ofK carryE 0,
        Or.inl (regionL_of_mem hcarry (by omega) (by simp))⟩
    · exact ⟨dstE + 0, by rw [s3]; exact Main.addr_ofK dstE 0,
        Or.inl (regionL_of_mem hdst (by omega) (by simp))⟩
    · exact ⟨dstE + 1, by rw [s3]; exact Main.addr_ofK dstE 1,
        Or.inl (regionL_of_mem hdst (by omega) (by simp))⟩
    · exact ⟨dstE + 2, by rw [s3]; exact Main.addr_ofK dstE 2,
        Or.inl (regionL_of_mem hdst (by omega) (by simp))⟩
  · rw [odd_pops]
    simp [spliceS, Dest.words, hobs]

end
end LeanVM.Guest.B1.LeanPcs
