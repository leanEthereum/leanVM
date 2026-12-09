/-
  LeanVM.Guest.B1.Gkr.VbgAccs

  `verify_bus_gkr`'s tree owns its token accesses: one chain through its slots and round records.
-/

module

public import LeanVM.Guest.B1.Gkr.GlAccs
public import LeanVM.Guest.B1.Gkr.VbgPlaced
public import LeanVM.Guest.B1.KeccakGkr.ReoutAccs
import LeanVM.Guest.B1.Common.StAccs
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Exact.Every
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_bus_gkr
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.Parameters.Generator
import Mathlib.Data.List.GetD

/-!
# `verify_bus_gkr`'s token accesses

`verify_bus_gkr`'s branch stores the root-most slot's token, its radix-four layers (`gkr_layers__L{o}`, `GlsAccs`)
each read their slot, move through their round records and store the next slot (`GlAccs`), and it reads the last
slot; its loop `verify_bus_gkr_loop0` has no token value. So its tree's accesses are one chain (`cellChain`) through
the cells `gkOffs depth` past its `layers` buffer (`vbg_accs`): the slots of `layers`, the records of its round
records' buffer, distinct and within the two (`gkOffs_ok`). Its tree, and its re-chosen tree, owns them
(`vbg_tokOwn`, `vbg_tokOwn_reout`).

The node's facts are its pinned values (`VbgTokPins`, from the honest pins by `vbgTokPins_of`) and the slots' words
in memory (`vbgLay`), which give each layer its first record.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## The cells -/

/-- Radix-four layer `j`'s cells after its slot, as offsets past `layers`: its round records, then the next
slot. -/
def gkLayOffs (d j : ℕ) : List ℕ :=
  (List.range (j / 4 + 1)).map (fun y => vbgER d 0 + 3 * (gkPos (d % 2) (j + 1 - d % 2) + y)) ++
    [6 * (2 * (j + 1) + 2 - d % 2)]

/-- **`verify_bus_gkr`'s token cells**, as offsets past `layers`: the root-most slot, then each layer's. -/
def gkOffs (d : ℕ) : List ℕ := 6 * (2 - d % 2) :: ((List.range ((d - 1) / 2)).map (gkLayOffs d)).flatten

/-- The cells are distinct, each in `layers` or in the round records' buffer. -/
theorem gkOffs_ok : ∀ d < 33, 1 ≤ d → (gkOffs d).Nodup ∧ ∀ o ∈ gkOffs d, o < 2 ^ 20 ∧
    (o < 6 * (d + 2) ∨ (vbgER d 0 ≤ o ∧ o < vbgER d 0 + 3 * gkRecCount d)) := by
  decide +kernel

theorem vbgER_eq (d b : ℕ) : vbgER d b = b + vbgER d 0 := by
  unfold vbgER vbgES
  omega

/-! ## The node's facts -/

/-- **The pinned values `verify_bus_gkr`'s token accesses read**: the buffers `layers` at `g^b` and the round
records, the dispatch's selector and arguments, the branch's condition, the root-most and the last slot. -/
structure VbgTokPins (depth b : ℕ) (σ : Val) : Prop where
  layers : σ (vpv 1) = ofK (addressOfIndex b)
  rounds : σ (vpv 5) = ofK (addressOfIndex (vbgER depth b))
  oddg : σ (vpv 13) = gen ^ (depth % 2)
  start : σ (vpv 14) = gen ^ (2 - depth % 2)
  nxt : σ (vpv 15) = ofK (addressOfIndex b) * gen ^ (6 * (2 - depth % 2))
  c223 : σ (vpv 16) = gen ^ (depth % 2) + 1
  nfour : σ (vpv 18) = gen ^ ((depth - 1) / 8)
  remg : σ (vpv 20) = gen ^ ((depth - 1) / 2 % 4)
  last : σ (vpv 22) = ofK (addressOfIndex b) * gen ^ (6 * depth)

private theorem vpv_of {σ : Val} {p : VbgPins} (h : vbgPinVs.map σ = p.vals) {i : ℕ} (hi : i < 28) :
    σ (vpv i) = p.vals.getD i 0 := by
  have hl : i < vbgPinVs.length := by rw [vbgPinVs_length]; exact hi
  rw [← h, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, vpv, List.getD_eq_getElem _ _ hl]

/-- **The honest pins give the token pins.** -/
theorem vbgTokPins_of {depth b : ℕ} {σ : Val} {lam : E}
    (h : vbgPinVs.map σ = (vbgPinsAt depth b (vbgER depth b) (vbgEP depth b) (vbgEO depth b) (vbgEB depth b)
      (vbgEM depth b) (vbgEV depth b) (vbgES depth b) lam).vals) : VbgTokPins depth b σ where
  layers := vpv_of h (i := 1) (by norm_num)
  rounds := vpv_of h (i := 5) (by norm_num)
  oddg := vpv_of h (i := 13) (by norm_num)
  start := vpv_of h (i := 14) (by norm_num)
  nxt := vpv_of h (i := 15) (by norm_num)
  c223 := vpv_of h (i := 16) (by norm_num)
  nfour := vpv_of h (i := 18) (by norm_num)
  remg := vpv_of h (i := 20) (by norm_num)
  last := vpv_of h (i := 22) (by norm_num)

/-! ## The body -/

/-- The body before the dispatch, its branch's arm `w` taken and the branch left empty. -/
noncomputable def vbgX (w : List Stmt) : List Stmt := vbgA ++ .ite (vpv 16) [] [] :: (w ++ vbgB)

/-- The body's path as a flat run, its branch's arm `w` taken. -/
noncomputable def vbgL (w : List Stmt) : List Stmt :=
  vbgX w ++ .dispatch (vpv 13) [fn_idx% «gkr_layers__L0», fn_idx% «gkr_layers__L1»] vbgDArgs [vpv 21] :: vbgC

/-- **The path's checks**: no dispatch but the one, which the run before it calls nothing, flat, the static
accesses (the root-most slot stored at `nxt`, the dispatch, the loop, the last slot read at `last`) and the
`HeapBuf`s. -/
noncomputable def vbgAccChk (w : List Stmt) : Bool :=
  (vbgX w).all noDispB && ((vbgX w).filterMap Main.Stmt.callS).isEmpty && vbgC.all noDispB &&
    (vbgL w).all Stmt.flat && (vbgL w).all sFlat &&
    decide ((sItems (guestTk fn_idx% «verify_bus_gkr»)
      ((fn% «verify_bus_gkr»).params.filter (guestTk fn_idx% «verify_bus_gkr»)) (vbgL w)).map skel =
        [.ld true (.n 0) (vpv 15) 0, .kid, .kid, .ld false (.n 0) (vpv 22) 0]) &&
    decide (((vbgL w).filterMap Main.Stmt.allocSz).map Prod.fst =
      [vpv 1, vpv 2, vpv 5, vpv 8, vpv 9, vpv 10, vpv 11, vpv 26])

theorem vbg_acc_chk : vbgAccChk vbgZ = true ∧ vbgAccChk vbgN = true := by decide +kernel

theorem vbgLoop_chk : tokBits vbgLoopName = 0 ∧
    (Stmt.blockCallees (fn% «verify_bus_gkr_loop0»).body).all (fun g => decide (g = vbgLoopName)) = true := by
  decide +kernel

/-- **`verify_bus_gkr_loop0`'s trees access no token.** -/
theorem vbgLoop_accs {rd : Reader} {t : Memory.Tree} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hn : t.name = vbgLoopName) : t.accs coreProgram guestTk = [] := by
  have hf : coreProgram.find? vbgLoopName = some (fn% «verify_bus_gkr_loop0») :=
    coreProgram_find?_at (j := idx% «verify_bus_gkr_loop0») rfl
  refine accs_nil t (every_of_everyIn (S := (· = vbgLoopName)) ?_ t hv hn)
  rintro f rfl fn hf'
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  exact ⟨fun g hg => of_decide_eq_true (List.all_eq_true.mp vbgLoop_chk.2 g hg),
    fun _ _ _ _ _ v => tk_none vbgLoop_chk.1 v⟩

theorem flEvs_straight (σ : Val) : ∀ l : List Stmt, l.all Stmt.straight = true →
    l.flatMap (flEvs σ) = l.flatMap (slEvs σ)
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons, List.flatMap_cons, flEvs_straight σ l h.2]
    congr 1
    cases s <;> first | rfl | simp [Stmt.straight] at h

/-! ## The accesses -/

/-- **`verify_bus_gkr`'s tree's accesses**: one chain through its token cells, and its `HeapBuf`s. -/
theorem vbg_accs {rd : Reader} {depth : ℕ} (hd1 : 1 ≤ depth) (hd : depth ≤ 32) {S : KeccakState} {xs : List E}
    {cur : E} {tl tr : ℕ → E} {b : ℕ} {σ : Val} {bufs : List ℕ} {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_bus_gkr» σ bufs ks).Valid coreProgram rd args rets)
    (hpin : VbgTokPins depth b σ)
    (hM : MemLay rd (vbgLay depth S xs cur tl tr b (vbgER depth b) (vbgEP depth b) (vbgEO depth b) (vbgEB depth b)
      (vbgEM depth b) (vbgEV depth b) (vbgES depth b))) :
    (Memory.Tree.node fn_idx% «verify_bus_gkr» σ bufs ks).accs coreProgram guestTk =
        cellChain (recCell (ofK (addressOfIndex b)) (6 * (2 - depth % 2)))
          ((((List.range ((depth - 1) / 2)).map (gkLayOffs depth)).flatten).map
            (recCell (ofK (addressOfIndex b)))) ∧
      allocDsts ((Memory.Tree.node fn_idx% «verify_bus_gkr» σ bufs ks).events coreProgram) =
        [vpv 1, vpv 2, vpv 5, vpv 8, vpv 9, vpv 10, vpv 11, vpv 26] := by
  have hsh : depth % 2 < 2 := Nat.mod_lt _ (by norm_num)
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
  rw [vbg_findK, Option.some.injEq] at hf
  subst hf
  -- the arm the branch takes
  obtain ⟨w, hcw, hchk⟩ : ∃ w, ((σ (vpv 16) = 0 ∧ w = vbgZ) ∨ (σ (vpv 16) ≠ 0 ∧ w = vbgN)) ∧
      vbgAccChk w = true := by
    rcases (by omega : depth % 2 = 0 ∨ depth % 2 = 1) with h0 | h1
    · refine ⟨vbgZ, Or.inl ⟨?_, rfl⟩, vbg_acc_chk.1⟩
      rw [hpin.c223, h0, pow_zero]
      exact e_add_self 1
    · refine ⟨vbgN, Or.inr ⟨fun h => ?_, rfl⟩, vbg_acc_chk.2⟩
      rw [hpin.c223, h1, pow_one] at h
      have h1' : gen ^ 1 = gen ^ 0 := by rw [pow_zero, pow_one]; exact e_add_eq_zero_iff.mp h
      have := gen_pow_inj (by norm_num) (by norm_num) h1'
      omega
  simp only [vbgAccChk, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hXd, hXc⟩, hCd⟩, hfl⟩, hsf⟩, hsk⟩, hal⟩ := hchk
  have hst := vbg_straight
  have hwst : w.all Stmt.straight = true := by rcases hcw with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [hst.2.1, hst.2.2.1]
  have hlog : logG (σ (vpv 13)) = depth % 2 := by rw [hpin.oddg, gen_pow_eq_ofK, logG_spec (by omega)]
  have hx : σ (vpv 13) = ofK (addressOfIndex (depth % 2)) := by rw [hpin.oddg, gen_pow_eq_ofK]
  have hW := walk_vbgShape σ hst.1 hwst hst.2.2.2.1 hst.2.2.2.2 hcw
    [fn_idx% «gkr_layers__L0», fn_idx% «gkr_layers__L1»] vbgDArgs [vpv 21] vbgRets (i := depth % 2) (by simp; omega)
    (by norm_num) hx
  have hw0 := hw
  rw [show (fn% «verify_bus_gkr»).body = vbgBody from rfl, vbg_shape, hW, Out.ret.injEq] at hw
  obtain ⟨rfl, -⟩ := hw
  -- the events as a flat run
  have hfs : [fn_idx% «gkr_layers__L0», fn_idx% «gkr_layers__L1»][depth % 2]! =
      [fn_idx% «gkr_layers__L0», fn_idx% «gkr_layers__L1»].getD (logG (σ (vpv 13))) 0 := by
    rw [hlog]
    rcases (by omega : depth % 2 = 0 ∨ depth % 2 = 1) with h | h <;> rw [h] <;> rfl
  have hev : vbgA.flatMap (slEvs σ) ++ .inK (vpv 16) :: (w.flatMap (slEvs σ) ++ (vbgB.flatMap (slEvs σ) ++
      .call [fn_idx% «gkr_layers__L0», fn_idx% «gkr_layers__L1»][depth % 2]! vbgDArgs [vpv 21] ::
        vbgC.flatMap (slEvs σ))) = (vbgL w).flatMap (flEvs σ) := by
    rw [vbgL, vbgX, List.flatMap_append, List.flatMap_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_append, flEvs_straight σ _ hst.1, flEvs_straight σ _ hwst, flEvs_straight σ _ hst.2.2.2.1,
      flEvs_straight σ _ hst.2.2.2.2, hfs]
    simp [flEvs, atomsOf]
  rw [hev] at hw0 hkv
  have hev' : (Memory.Tree.node fn_idx% «verify_bus_gkr» σ bufs ks).events coreProgram =
      (vbgL w).flatMap (flEvs σ) := Memory.events_node vbg_findK hw0
  refine ⟨?_, by rw [hev', (flat_parts σ _ hfl).1, hal]⟩
  -- the calls
  have hcalls : (vbgL w).filterMap (Stmt.callSF σ) =
      [(none, [fn_idx% «gkr_layers__L0», fn_idx% «gkr_layers__L1»].getD (logG (σ (vpv 13))) 0, vbgDArgs,
        [vpv 21]),
        (some (vpv 24), fn_idx% «verify_bus_gkr_loop0», [vpv 25, vprm 2, vprm 3, vpv 23], [])] := by
    rw [vbgL, List.filterMap_append, List.filterMap_cons, filterMap_callSF hXd, hXc, filterMap_callSF hCd,
      vbg_calls.2.2.2.2]
    rfl
  rw [(flat_parts σ _ hfl).2.2.2.1, hcalls] at hkv
  obtain _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, ks⟩⟩⟩ := ks
  · exact hkv.elim
  · exact hkv.2.2.elim
  · obtain ⟨hn0, hv0, hn1, hv1, -⟩ := hkv
    -- the loop's callee accesses nothing
    have h1 : k1.accs coreProgram guestTk = [] := by
      by_cases ht : σ (vpv 24) ≠ 0
      · simp only [Main.mkCall, ht, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hv1
        exact vbgLoop_accs hv1 hn1
      · simp only [Main.mkCall, ht, decide_false, Bool.false_eq_true, ↓reduceIte] at hv1
        obtain ⟨⟨g, σ', rfl⟩, -⟩ := hv1
        exact accs_phantom
    -- the dispatch's callee: the layers
    simp only [Main.mkCall, ↓reduceIte] at hn0 hv0
    rw [hlog] at hn0
    have hn0' : k0.name = glcLsN (depth % 2) := by
      rw [hn0]; rcases (by omega : depth % 2 = 0 ∨ depth % 2 = 1) with h | h <;> rw [h] <;> rfl
    simp only [vbgDArgs, List.map_cons, List.map_nil, hpin.layers, hpin.rounds, hpin.nfour, hpin.remg,
      hpin.start] at hv0
    have hER : ofK (addressOfIndex (vbgER depth b)) = (ofK (addressOfIndex b)) * gen ^ vbgER depth 0 := by
      rw [ofK_addr_mul_gen_pow, ← vbgER_eq]
    have hrec : ∀ k, recCell (ofK (addressOfIndex (vbgER depth b))) k =
        recCell (ofK (addressOfIndex b)) (vbgER depth 0 + k) := fun k => by
      rw [hER, recCell, recCell_gen_pow]
    have h0 : k0.accs coreProgram guestTk = ((List.range ((depth - 1) / 2)).map fun j =>
        stepAccs (recCell (ofK (addressOfIndex b)) (6 * (2 * j + 2 - depth % 2)))
          ((gkLayOffs depth j).map (recCell (ofK (addressOfIndex b))))).flatten := by
      rw [show (depth - 1) / 2 = 4 * ((depth - 1) / 8) + (depth - 1) / 2 % 4 by omega]
      refine gls_accs hsh (Nat.mod_lt _ (by norm_num)) (by omega) (fun j hj t rets' htn htv => ?_) hn0' hv0
      have hj' : j < (depth - 1) / 2 := by omega
      -- the slot's first record, from memory
      have hslot := vbgLay_slot hM (k := j + 1 - depth % 2) (by omega) (by omega)
      obtain ⟨u0, u1, u2, hu⟩ := List.length_eq_three.mp (gkSl_inv S xs (depth % 2) (j + 1 - depth % 2)).1
      have hpos : LoadHolds rd ((ofK (addressOfIndex b)) * gen ^ (6 * (2 * j + 2 - depth % 2))) 5
          (gen ^ (3 * gkPos (depth % 2) (j + 1 - depth % 2))) := by
        have := readsAt_get hslot (k := 5) (by simp [vbgSlotW, hu])
        rw [show 6 * (2 * (j + 1 - depth % 2) + depth % 2) = 6 * (2 * j + 2 - depth % 2) by omega] at this
        simpa [vbgSlotW, hu] using this
      have hl : (List.range (j / 4 + 1)).map (fun y => recCell (ofK (addressOfIndex (vbgER depth b)))
          (3 * (gkPos (depth % 2) (j + 1 - depth % 2) + y))) ++
            [recCell (ofK (addressOfIndex b)) (6 * (2 * j + 2 - depth % 2) + 12)] =
          (gkLayOffs depth j).map (recCell (ofK (addressOfIndex b))) := by
        simp only [gkLayOffs, List.map_append, List.map_map, List.map_cons, List.map_nil]
        refine congrArg₂ (· ++ ·) (List.map_congr_left fun y _ => ?_) ?_
        · simp only [Function.comp_apply, hrec]
        · rw [show 6 * (2 * j + 2 - depth % 2) + 12 = 6 * (2 * (j + 1) + 2 - depth % 2) by omega]
      rw [gl_accs hsh (by omega) hpos htn htv, hl]
    -- the chain
    have hc : ∀ j < (depth - 1) / 2, ∃ h : (gkLayOffs depth j).map (recCell (ofK (addressOfIndex b))) ≠ [],
        ((gkLayOffs depth j).map (recCell (ofK (addressOfIndex b)))).getLast h =
          recCell (ofK (addressOfIndex b)) (6 * (2 * (j + 1) + 2 - depth % 2)) :=
      fun j _ => ⟨by simp [gkLayOffs], by simp [gkLayOffs]⟩
    obtain ⟨hfl1, hfl2⟩ :=
      stepAccs_flatten (s := fun j => recCell (ofK (addressOfIndex b)) (6 * (2 * j + 2 - depth % 2)))
      (c := fun j => (gkLayOffs depth j).map (recCell (ofK (addressOfIndex b)))) _ hc
    have hys : ((List.range ((depth - 1) / 2)).map (gkLayOffs depth)).flatten.map (recCell (ofK (addressOfIndex b))) =
        ((List.range ((depth - 1) / 2)).map fun j =>
          (gkLayOffs depth j).map (recCell (ofK (addressOfIndex b)))).flatten := by
      rw [List.map_flatten, List.map_map]
      rfl
    have hfl1' := hfl1
    rw [Nat.mul_zero, Nat.zero_add] at hfl1'
    have hfl2' : (recCell (ofK (addressOfIndex b)) (6 * (2 - depth % 2)) :: ((List.range ((depth - 1) / 2)).map fun j =>
        (gkLayOffs depth j).map (recCell (ofK (addressOfIndex b)))).flatten).getLast (by simp) =
          recCell (ofK (addressOfIndex b)) (6 * depth) := by
      rw [show 6 * depth = 6 * (2 * ((depth - 1) / 2) + 2 - depth % 2) by omega]
      exact hfl2
    rw [accs_node vbg_findK hw0, evAccs_flat _ _ _ hsf, ← realize_skel, hsk, accsKids_cons, accsKids_cons,
      Tree.accsKids, h0, h1]
    simp only [realize, ldAddr, hpin.nxt, hpin.last, recCell_gen_pow, Nat.add_zero, List.nil_append]
    rw [hfl1', hys, cellChain, hfl2']
  · exact hkv.2.2.2.2.elim


/-! ## Ownership -/

/-- **`verify_bus_gkr`'s tree owns its token accesses**: one chain through distinct cells of its `layers` and
round records' `HeapBuf`s. -/
theorem vbg_tokOwn {rd : Reader} {depth : ℕ} (hd1 : 1 ≤ depth) (hd : depth ≤ 32) {S : KeccakState} {xs : List E}
    {cur : E} {tl tr : ℕ → E} {b : ℕ} {σ : Val} {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_bus_gkr» σ (vbgSizes depth) ks).Valid coreProgram rd args rets)
    (hpin : VbgTokPins depth b σ)
    (hM : MemLay rd (vbgLay depth S xs cur tl tr b (vbgER depth b) (vbgEP depth b) (vbgEO depth b) (vbgEB depth b)
      (vbgEM depth b) (vbgEV depth b) (vbgES depth b))) :
    (Memory.Tree.node fn_idx% «verify_bus_gkr» σ (vbgSizes depth) ks).TokOwn coreProgram guestTk := by
  obtain ⟨hacc, hal⟩ := vbg_accs hd1 hd hv hpin hM
  have hok := gkOffs_ok depth (by omega) hd1
  have hcells : recCell (ofK (addressOfIndex b)) (6 * (2 - depth % 2)) ::
      (((List.range ((depth - 1) / 2)).map (gkLayOffs depth)).flatten).map (recCell (ofK (addressOfIndex b))) =
        (gkOffs depth).map (recCell (ofK (addressOfIndex b))) := rfl
  have hinj : ∀ o1 ∈ gkOffs depth, ∀ o2 ∈ gkOffs depth,
      recCell (ofK (addressOfIndex b)) o1 = recCell (ofK (addressOfIndex b)) o2 → o1 = o2 := fun o1 h1 o2 h2 e => by
    unfold recCell at e
    simp only [limb_ofK, Fin.isValue, Fin.val_zero, ↓reduceIte] at e
    have e' := mul_left_cancel₀ (gpow_ne_zero b) e
    have b1 := (hok.2 o1 h1).1
    have b2 := (hok.2 o2 h2).1
    exact gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) e'
  have hnd : (recCell (ofK (addressOfIndex b)) (6 * (2 - depth % 2)) ::
      (((List.range ((depth - 1) / 2)).map (gkLayOffs depth)).flatten).map
        (recCell (ofK (addressOfIndex b)))).Nodup := by
    rw [hcells]
    exact List.Nodup.map_on hinj hok.1
  refine ⟨fun a ha => ?_, by rw [hacc]; exact (cellChain_ok hnd).1, by rw [hacc]; exact (cellChain_ok hnd).2⟩
  rw [hacc] at ha
  have hm := mem_cellChain ha
  rw [hcells] at hm
  obtain ⟨o, ho, he⟩ := List.mem_map.mp hm
  rw [bufAddrs_node]
  left
  rw [ownBufAddrs, hal]
  rcases (hok.2 o ho).2 with hlo | ⟨hlo, hhi⟩
  · refine ⟨(vpv 1, 6 * (depth + 2)), by simp only [vbgSizes, List.zip_cons_cons]; exact List.mem_cons_self, o,
      hlo, ?_⟩
    rw [← he, hpin.layers]
    rfl
  · refine ⟨(vpv 5, 3 * gkRecCount depth), by
      simp only [vbgSizes, List.zip_cons_cons]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), o - vbgER depth 0, by omega, ?_⟩
    rw [← he, hpin.rounds, vbgER_eq, ← ofK_addr_mul_gen_pow, recCell_gen_pow,
      show vbgER depth 0 + (o - vbgER depth 0) = o by omega]

/-- **`verify_bus_gkr`'s re-chosen tree owns its token accesses**, whatever the values re-chosen. -/
theorem vbg_tokOwn_reout {rd : Reader} {depth : ℕ} (hd1 : 1 ≤ depth) (hd : depth ≤ 32) {S : KeccakState}
    {xs : List E} {cur : E} {tl tr : ℕ → E} {b : ℕ} {σ : Val} {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_bus_gkr» σ (vbgSizes depth) ks).Valid coreProgram rd args rets)
    (hpin : VbgTokPins depth b σ)
    (hM : MemLay rd (vbgLay depth S xs cur tl tr b (vbgER depth b) (vbgEP depth b) (vbgEO depth b) (vbgEB depth b)
      (vbgEM depth b) (vbgEV depth b) (vbgES depth b))) (ν : FnId → Val → V → E) :
    ((Memory.Tree.node fn_idx% «verify_bus_gkr» σ (vbgSizes depth) ks).reout gkU ν).TokOwn coreProgram guestTk :=
  tokOwn_reout gkU_outOnly (vbg_tokOwn hd1 hd hv hpin hM)

end
end LeanVM.Guest.B1.Tables
