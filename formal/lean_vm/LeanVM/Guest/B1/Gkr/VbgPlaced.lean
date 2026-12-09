/-
  LeanVM.Guest.B1.Gkr.VbgPlaced

  `verify_bus_gkr` complete, placed, within `vbgBound` words (`CompleteAtDTB`).
-/

module

public import LeanVM.Guest.B1.Gkr.VbgCpl
public import LeanVM.Guest.B1.Gkr.VbgBound
public import LeanVM.Guest.Budget.BoundedWalk
public import LeanVM.Guest.Budget.BoundedQ
public import LeanVM.Guest.Memory.LoopPre
public import LeanVM.Guest.Memory.SizeTotal
import LeanVM.Guest.B1.Fwd.PureIn
import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.Memory.SelArm
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_bus_gkr
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.KernelRfl
import LeanVM.Guest.B1.Tables.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `verify_bus_gkr`, placed and bounded

At `fp`, `verify_bus_gkr` allocates from `b = fp + fs fn_idx% «verify_bus_gkr»` its eight buffers
(`vbgSizes`: `layers`, `gkr_sizes`, the round records, the point rows, `depth_odd`, `four_bounds`,
`four_rem`, `leaves`, at `b`, `vbgES`, `vbgER`, `vbgEP`, `vbgEO`, `vbgEB`, `vbgEM`, `vbgEV`), holding
`vbgOwnW` (the honest slots, records and rows with any token words, zeros between them); its
callees, the radix-four layers' dispatch (`gkr_layers__L{o}`) and the point's copy
(`verify_bus_gkr_loop0`), place nothing (`vbg_pure`) and are complete at the free reader (`VbgCpl`).

* `vbg_memLay`: the buffers' words give `vbgLay`'s, so `vbgW_complete` and the callees' lemmas apply;
* `vbg_shape`, `walk_vbgShape`: the body is a straight run, the root-most layer's branch, a straight run,
  the dispatch, a straight run and the `ret`, its path walked at a selector `g^i`;
* `verify_bus_gkr_completeAtTRG`: complete within `vbgBound`, by a node of honest shape whose
  valuation holds the walk's combiner and the honest pins, its buffers their words (`VbgQ`), its radix-four
  layers' dispatch by a tree satisfying a node predicate `Q` that the caller's `Program.RelQ` of it
  gives; from `completeAt_walkOutDTBR` on the valuation the pinned body gives at the honest pins
  (`vbgW_complete`, `vbgW_val`), the path's buffers, calls and loads the body's (by `decide`); it
  returns the last slot's token, the cursor past the words and the leaves' buffer (`VbgOut`);
* `verify_bus_gkr_completeAtTB`: with no predicate (`vbgHonest`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1 (CompleteAtDTB CompleteAtDTBR KidsDTB kidsBoundL Returns Kid OutsOk CallsMatch WalkAt
  completeAt_walkOutDTBR completeAt_of_rel_pureBatF completeAt_of_relQ_pureBatF retEvs bufL LowDef)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-! ## The buffers -/

/-- `gkr_sizes`' base, past `layers` at `b`. -/
def vbgES (d b : ℕ) : ℕ := b + guest_const% LAYER_SLOTS * (d + 2)
/-- The round records' base. -/
def vbgER (d b : ℕ) : ℕ := vbgES d b + 2 * guest_const% COUNT_BITS
/-- The point rows' base. -/
def vbgEP (d b : ℕ) : ℕ := vbgER d b + guest_const% ROUND_SLOTS * gkRecCount d
/-- `depth_odd`'s base. -/
def vbgEO (d b : ℕ) : ℕ := vbgEP d b + (d / 2 + 2) * guest_const% MU_CAP
/-- `four_bounds`' base. -/
def vbgEB (d b : ℕ) : ℕ := vbgEO d b + guest_const% COUNT_BITS
/-- `four_rem`'s base. -/
def vbgEM (d b : ℕ) : ℕ := vbgEB d b + guest_const% COUNT_BITS
/-- `leaves`' base. -/
def vbgEV (d b : ℕ) : ℕ := vbgEM d b + guest_const% COUNT_BITS

theorem vbg_bases (d b : ℕ) : bases b (vbgSizes d) =
    [b, vbgES d b, vbgER d b, vbgEP d b, vbgEO d b, vbgEB d b, vbgEM d b, vbgEV d b] := rfl

/-- A list cut or padded with zeros to `n` words. -/
def padW (n : ℕ) (l : List E) : List E := (l ++ List.replicate n 0).take n

/-- `layers`' words: slot `ℓ` holds the walk's slot `(ℓ - sh) / 2` at the binary layers the walk
fills (`ℓ ≡ depth`, `2 - sh ≤ ℓ ≤ depth`, `sh = depth % 2`), zeros elsewhere. -/
def vbgLayersW (d : ℕ) (S : KeccakState) (xs : List E) (cur : E) (tl : ℕ → E) : List E :=
  (List.range (d + 2)).flatMap fun ℓ ↦
    if ℓ % 2 = d % 2 ∧ 2 - d % 2 ≤ ℓ ∧ ℓ ≤ d then vbgSlotW S xs (d % 2) cur tl ((ℓ - d % 2) / 2)
    else List.replicate (guest_const% LAYER_SLOTS) 0

/-- The round records' words: one unused, then radix-four layer `j`'s records `y ≤ j / 4`. -/
def vbgRoundsW (d : ℕ) (S : KeccakState) (xs : List E) (cur : E) (tr : ℕ → E) : List E :=
  List.replicate (guest_const% ROUND_SLOTS) 0 ++ (List.range ((d - 1) / 2)).flatMap fun j ↦
    (List.range (j / 4 + 1)).flatMap fun y ↦ vbgRecW S xs (d % 2) cur tr j y

/-- The point rows' words: row `0` unused, row `i + 1` the walk's slot `i + 1 - sh`'s point and
`sh` zeros, padded to `MU_CAP` words. -/
def vbgPtsW (d : ℕ) (S : KeccakState) (xs : List E) : List E :=
  List.replicate (guest_const% MU_CAP) 0 ++ (List.range (d / 2 + d % 2)).flatMap fun i ↦
    padW (guest_const% MU_CAP) ((gkSl S xs (d % 2) (i + 1 - d % 2)).2.1.point ++ List.replicate (d % 2) 0)

/-- **`verify_bus_gkr`'s buffers' honest words**, in allocation order. -/
def vbgOwnW (d : ℕ) (S : KeccakState) (xs : List E) (cur : E) (tl tr : ℕ → E) : List (List E) :=
  [vbgLayersW d S xs cur tl, vbgSizesW, vbgRoundsW d S xs cur tr, vbgPtsW d S xs,
    (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ (k % 2),
    (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ ((k - 1) / 8),
    (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ ((k - 1) / 2 % 4),
    (gkSl S xs (d % 2) (d / 2)).2.1.values]

/-! ## The path -/

/-- `verify_bus_gkr`'s body. -/
noncomputable def vbgBody : List Stmt := (fn% «verify_bus_gkr»).body

/-- The statements before the root-most layer's branch. -/
noncomputable def vbgA : List Stmt := vbgBody.take (pos% «verify_bus_gkr» "x@3")

/-- The root-most layer's branch. -/
noncomputable def vbgIte : Stmt := vbgBody.getD (pos% «verify_bus_gkr» "x@3") (.ret [])

/-- The radix-four root layer (an even depth). -/
noncomputable def vbgZ : List Stmt := match vbgIte with
  | .ite _ z _ => z
  | _ => []

/-- The binary root layer (an odd depth). -/
noncomputable def vbgN : List Stmt := match vbgIte with
  | .ite _ _ n => n
  | _ => []

/-- The statements between the branch and the dispatch. -/
noncomputable def vbgB : List Stmt :=
  (vbgBody.take (pos% «verify_bus_gkr» "done")).drop (pos% «verify_bus_gkr» "x@3" + 1)

/-- The statements after the dispatch, but the `ret`. -/
noncomputable def vbgC : List Stmt := (vbgBody.drop (pos% «verify_bus_gkr» "done" + 1)).dropLast

/-- The dispatch's arguments. -/
noncomputable def vbgDArgs : List V :=
  [vpv 1, vpv 5, vpv 8, vpv 18, vpv 20, vpv 14, vprm 2, vprm 4, vprm 5]

/-- The returned values. -/
def vbgRets : List V :=
  [.n (val% «verify_bus_gkr» "s39#0"), .n (val% «verify_bus_gkr» "s39#0[1]"),
    .n (val% «verify_bus_gkr» "s39#0[2]")]

theorem vbg_shape : vbgBody = vbgA ++ .ite (vpv 16) vbgZ vbgN ::
    (vbgB ++ .dispatch (vpv 13) [fn_idx% «gkr_layers__L0», fn_idx% «gkr_layers__L1»] vbgDArgs [vpv 21] ::
      (vbgC ⧺ [.ret vbgRets])) := by
  kernel_rfl

theorem vbg_straight : vbgA.all Stmt.straight = true ∧ vbgZ.all Stmt.straight = true ∧
    vbgN.all Stmt.straight = true ∧ vbgB.all Stmt.straight = true ∧ vbgC.all Stmt.straight = true := by
  decide +kernel

theorem vbg_allocs : vbgA.filterMap Stmt.allocSz = [(vpv 1, .inr (vpv 0)), (vpv 2, .inl 66),
      (vpv 5, .inr (vpv 4)), (vpv 8, .inr (vpv 7)), (vpv 9, .inl 33), (vpv 10, .inl 33),
      (vpv 11, .inl 33)] ∧
    vbgZ.filterMap Stmt.allocSz = [] ∧ vbgN.filterMap Stmt.allocSz = [] ∧
    vbgB.filterMap Stmt.allocSz = [] ∧ vbgC.filterMap Stmt.allocSz = [(vpv 26, .inl 3)] := by
  decide +kernel

theorem vbg_addrs : vbgA.filterMap Stmt.addrS = [] ∧ vbgZ.filterMap Stmt.addrS = [] ∧
    vbgN.filterMap Stmt.addrS = [] ∧ vbgB.filterMap Stmt.addrS = [] ∧
    vbgC.filterMap Stmt.addrS = [] := by
  decide +kernel

theorem vbg_calls : vbgA.filterMap Stmt.callS = [] ∧ vbgZ.filterMap Stmt.callS = [] ∧
    vbgN.filterMap Stmt.callS = [] ∧ vbgB.filterMap Stmt.callS = [] ∧
    vbgC.filterMap Stmt.callS =
      [(some (vpv 24), fn_idx% «verify_bus_gkr_loop0», [vpv 25, vprm 2, vprm 3, vpv 23], [])] := by
  decide +kernel

/-- A load's pointer and offset are among `ps`' (pointer, first offset, bound). -/
def vbgLoadOk (ps : List (V × ℕ × ℕ)) (q : V × ℕ) : Bool :=
  ps.any fun e => q.1 == e.1 && decide (e.2.1 ≤ q.2) && decide (q.2 < e.2.2)

theorem vbg_loads :
    (vbgA.filterMap Stmt.loadS).all (vbgLoadOk [(vpv 2, 0, 66), (vprm 1, 0, 2), (vpv 3, 0, 1),
      (vpv 6, 33, 34), (vpv 9, 0, 33), (vpv 10, 0, 33), (vpv 11, 0, 33), (vpv 12, 0, 1)]) = true ∧
    (vbgZ.filterMap Stmt.loadS).all (vbgLoadOk [(vprm 1, 2, 14), (vpv 8, 40, 42), (vpv 15, 0, 6)]) = true ∧
    (vbgN.filterMap Stmt.loadS).all (vbgLoadOk [(vprm 1, 2, 8), (vpv 8, 40, 42), (vpv 15, 0, 6)]) = true ∧
    (vbgB.filterMap Stmt.loadS).all (vbgLoadOk [(vpv 17, 0, 1), (vpv 19, 0, 1)]) = true ∧
    (vbgC.filterMap Stmt.loadS).all (vbgLoadOk [(vpv 22, 0, 5), (vpv 26, 0, 3)]) = true := by
  decide +kernel

/-! ## The walk -/

/-- **A body: a straight run, a branch of straight arms, a straight run, a fused dispatch, a
straight run, a return** walks the runs, the arm `w` its condition takes and the callee the selector
picks. -/
theorem walk_vbgShape (σ : Val) {A z n B C w : List Stmt} (hA : A.all Stmt.straight = true)
    (hw : w.all Stmt.straight = true) (hB : B.all Stmt.straight = true)
    (hC : C.all Stmt.straight = true) {c x : V}
    (hcw : (σ c = 0 ∧ w = z) ∨ (σ c ≠ 0 ∧ w = n)) (fs : List FnId) (args rets vs : List V) {i : ℕ}
    (hi : i < fs.length) (hfl : fs.length ≤ 2 ^ 64 - 1) (hx : σ x = ofK (addressOfIndex i)) :
    walk σ (A ++ .ite c z n :: (B ++ .dispatch x fs args rets :: (C ⧺ [.ret vs]))) =
      .ret (A.flatMap (slEvs σ) ++ .inK c :: (w.flatMap (slEvs σ) ++
        (B.flatMap (slEvs σ) ++ .call fs[i]! args rets :: C.flatMap (slEvs σ)))) vs := by
  have hd := walk_dispatch σ B C hB hC x fs args rets vs hi hfl hx
  have hi1 : walk1 σ (.ite c z n) = (walk σ w).pre [.inK c] := by
    rw [walk1]
    rcases hcw with ⟨h0, rfl⟩ | ⟨h0, rfl⟩
    · rw [ite_eq_left h0]
    · rw [ite_eq_right h0]
  rw [walk_append, walk_straight_fall σ A hA, walk, hi1, walk_straight_fall σ w hw, hd]
  simp only [Out.seq, Out.pre, List.cons_append, List.nil_append]

theorem allocDsts_append' (l l' : List Ev) : allocDsts (l ++ l') = allocDsts l ++ allocDsts l' :=
  List.filterMap_append

theorem allocs_append' (σ : Val) (l l' : List Ev) : allocs σ (l ++ l') = allocs σ l ++ allocs σ l' :=
  List.filterMap_append

theorem addrs_append' (l l' : List Ev) : addrs (l ++ l') = addrs l ++ addrs l' := List.filterMap_append

theorem calls_append' (l l' : List Ev) : calls (l ++ l') = calls l ++ calls l' := List.filterMap_append

theorem loadAddrs_append' (σ : Val) (l l' : List Ev) :
    loadAddrs σ (l ++ l') = loadAddrs σ l ++ loadAddrs σ l' := List.filterMap_append

/-! ## The buffers' words -/

private theorem length_flatMap_const {α : Type} {f : α → List E} {w : ℕ} (h : ∀ a, (f a).length = w) :
    ∀ l : List α, (l.flatMap f).length = w * l.length
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, h, length_flatMap_const h l, List.length_cons]
    ring

private theorem padW_length (n : ℕ) (l : List E) : (padW n l).length = n := by
  simp [padW]

theorem readsAt_take' {rd : Reader} {p : E} {l : List E} (n : ℕ) (h : ReadsAt rd p l) :
    ReadsAt rd p (l.take n) := by
  rw [← List.take_append_drop n l] at h
  exact (tbReadsAt_append.mp h).1

private theorem readsAt_padW {rd : Reader} {p : E} {n : ℕ} {l : List E} (hl : l.length ≤ n)
    (h : ReadsAt rd p (padW n l)) : ReadsAt rd p l := by
  have e : (padW n l).take l.length = l := by
    rw [padW, List.take_take, Nat.min_eq_left hl, List.take_append_of_le_length le_rfl,
      List.take_length]
  rw [← e]
  exact readsAt_take' _ h

/-- The element `c` of a flattened range, at its offset. -/
private theorem readsAt_range_flatMap_at {rd : Reader} {f : ℕ → List E} :
    ∀ {n : ℕ} {p : E}, ReadsAt rd p ((List.range n).flatMap f) → ∀ c < n,
      ReadsAt rd (p * gen ^ ((List.range c).flatMap f).length) (f c)
  | 0, _, _, c, hc => absurd hc (by omega)
  | n + 1, p, h, c, hc => by
    rw [List.range_succ, List.flatMap_append, tbReadsAt_append] at h
    rcases Nat.lt_or_ge c n with hcn | hcn
    · exact readsAt_range_flatMap_at h.1 c hcn
    · obtain rfl : c = n := by omega
      simpa using h.2

/-- The records before radix-four layer `j`'s. -/
def gkCnt (j : ℕ) : ℕ := ((List.range j).map fun j' ↦ j' / 4 + 1).sum

private theorem gkCnt_succ (j : ℕ) : gkCnt (j + 1) = gkCnt j + (j / 4 + 1) := by
  simp [gkCnt, List.range_succ]

private theorem gkPos_eq {sh : ℕ} (hsh : sh < 2) : ∀ j, gkPos sh (j + 1 - sh) = 1 + gkCnt j
  | 0 => by
    interval_cases sh <;> rfl
  | j + 1 => by
    rw [show j + 1 + 1 - sh = (j + 1 - sh) + 1 by omega, gkPos, gkPos_eq hsh j, gkCnt_succ,
      show j + 1 - sh + sh - 1 = j by omega]
    ring

private theorem vbgRecs_length {d : ℕ} {S : KeccakState} {xs : List E} {cur : E} {tr : ℕ → E} :
    ∀ c, ((List.range c).flatMap fun j ↦ (List.range (j / 4 + 1)).flatMap fun y ↦
      vbgRecW S xs (d % 2) cur tr j y).length = 3 * gkCnt c
  | 0 => rfl
  | c + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, vbgRecs_length c, gkCnt_succ]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [length_flatMap_const (w := 3) (fun _ => rfl), List.length_range]
    ring

private theorem vbg_recs_fit : ∀ d ≤ 32, 3 + 3 * gkCnt ((d - 1) / 2) ≤ 3 * gkRecCount d := by
  decide +kernel

private theorem vbgSlotW_length (S : KeccakState) (xs : List E) (sh : ℕ) (cur : E) (tl : ℕ → E) (k : ℕ) :
    (vbgSlotW S xs sh cur tl k).length = 6 := by
  simp [vbgSlotW, (gkSl_inv S xs sh k).1]

/-- The buffers' words fit their sizes. -/
theorem vbgOwnW_fit {d : ℕ} (hd : d ≤ 32) (S : KeccakState) (xs : List E) (cur : E) (tl tr : ℕ → E) :
    List.Forall₂ (fun c s => c.length ≤ s) (vbgOwnW d S xs cur tl tr) (vbgSizes d) := by
  have hl : ∀ ℓ, (if ℓ % 2 = d % 2 ∧ 2 - d % 2 ≤ ℓ ∧ ℓ ≤ d then
      vbgSlotW S xs (d % 2) cur tl ((ℓ - d % 2) / 2) else List.replicate 6 0).length = 6 := by
    intro ℓ
    split
    · exact vbgSlotW_length ..
    · simp
  simp only [vbgOwnW, vbgSizes, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨?_, by simp [vbgSizesW], ?_, ?_, by simp, by simp, by simp, by simp [(gkSl_inv S xs _ _).1]⟩
  · rw [vbgLayersW, length_flatMap_const hl, List.length_range]
  · rw [vbgRoundsW, List.length_append, vbgRecs_length, List.length_replicate]
    exact vbg_recs_fit d hd
  · rw [vbgPtsW, List.length_append, length_flatMap_const (fun _ => padW_length 40 _), List.length_range,
      List.length_replicate]
    omega

/-- **The buffers' words give `vbgLay`'s.** -/
theorem vbg_memLay {rd : Reader} {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 32) {S : KeccakState} {xs : List E}
    {r : E × List E × List E} {sF : Fs} (hrun : RunsTo (gkrPhase d) ⟨S, []⟩ xs r sF) {cur : E}
    {tl tr : ℕ → E} {b : ℕ} (h : MemL rd (bufL b (vbgSizes d) (vbgOwnW d S xs cur tl tr))) :
    MemLay rd (vbgLay d S xs cur tl tr b (vbgER d b) (vbgEP d b) (vbgEO d b) (vbgEB d b) (vbgEM d b)
      (vbgEV d b) (vbgES d b)) := by
  obtain ⟨-, -, -, hsteps, -, -, -, -⟩ := gk_walk hrun
  have e : bufL b (vbgSizes d) (vbgOwnW d S xs cur tl tr) =
      [(b, vbgLayersW d S xs cur tl), (vbgES d b, vbgSizesW), (vbgER d b, vbgRoundsW d S xs cur tr),
        (vbgEP d b, vbgPtsW d S xs),
        (vbgEO d b, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ (k % 2)),
        (vbgEB d b, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ ((k - 1) / 8)),
        (vbgEM d b, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ ((k - 1) / 2 % 4)),
        (vbgEV d b, (gkSl S xs (d % 2) (d / 2)).2.1.values)] := rfl
  rw [e] at h
  have M : ∀ {a : ℕ} {ws : List E}, (a, ws) ∈ [(b, vbgLayersW d S xs cur tl), (vbgES d b, vbgSizesW),
      (vbgER d b, vbgRoundsW d S xs cur tr), (vbgEP d b, vbgPtsW d S xs),
      (vbgEO d b, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ (k % 2)),
      (vbgEB d b, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ ((k - 1) / 8)),
      (vbgEM d b, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ ((k - 1) / 2 % 4)),
      (vbgEV d b, (gkSl S xs (d % 2) (d / 2)).2.1.values)] → ReadsAt rd (ofK (addressOfIndex a)) ws :=
    fun hq => h _ hq
  have hpl := gkSl_point_len (gkSl0_point_len S xs (d % 2) (by omega)) (fun i hi => (hsteps i hi).1)
  intro q hq
  unfold vbgLay at hq
  simp only [List.mem_append] at hq
  rcases hq with ((hs | hp) | hr) | ht
  · -- a slot
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    rw [List.mem_range] at hi
    have hl : ∀ ℓ, (if ℓ % 2 = d % 2 ∧ 2 - d % 2 ≤ ℓ ∧ ℓ ≤ d then
        vbgSlotW S xs (d % 2) cur tl ((ℓ - d % 2) / 2) else List.replicate 6 0).length = 6 := by
      intro ℓ
      split
      · exact vbgSlotW_length ..
      · simp
    have := Main.readsAt_flatMap_of (List.range (d + 2)) (fun ℓ _ => hl ℓ) (M (List.mem_cons_self ..))
      (2 * (i + 1 - d % 2) + d % 2) (by simp; omega)
    simp only [List.getElem_range] at this
    rw [ite_eq_left (show _ ∧ _ ∧ _ from ⟨by omega, by omega, by omega⟩),
      show (2 * (i + 1 - d % 2) + d % 2 - d % 2) / 2 = i + 1 - d % 2 by omega,
      ofK_addr_mul_gen_pow] at this
    exact this
  · -- a point row
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range] at hi
    have h0 := M (a := vbgEP d b) (ws := vbgPtsW d S xs) (by simp)
    unfold vbgPtsW at h0
    have h1 := (tbReadsAt_append.mp h0).2
    rw [List.length_replicate] at h1
    have h2 := Main.readsAt_flatMap_of (List.range (d / 2 + d % 2)) (fun _ _ => padW_length 40 _) h1 i
      (by simpa using hi)
    simp only [List.getElem_range] at h2
    have hlen : ((gkSl S xs (d % 2) (i + 1 - d % 2)).2.1.point ++ List.replicate (d % 2) 0).length ≤ 40 := by
      rw [List.length_append, hpl _ (by omega), List.length_replicate]
      omega
    have h3 := readsAt_padW hlen h2
    rw [mul_assoc, ← pow_add, ofK_addr_mul_gen_pow, show vbgEP d b + (40 + 40 * i) = vbgEP d b + 40 * (i + 1)
      by ring] at h3
    exact h3
  · -- a round record
    obtain ⟨l, hl, hq⟩ := List.mem_flatten.mp hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hj hy
    have h0 := M (a := vbgER d b) (ws := vbgRoundsW d S xs cur tr) (by simp)
    unfold vbgRoundsW at h0
    have h1 := (tbReadsAt_append.mp h0).2
    rw [List.length_replicate] at h1
    have h2 := readsAt_range_flatMap_at h1 j hj
    rw [vbgRecs_length] at h2
    have h3 := Main.readsAt_flatMap_of (List.range (j / 4 + 1)) (w := 3) (fun _ _ => rfl) h2 y
      (by simpa using hy)
    simp only [List.getElem_range] at h3
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, ofK_addr_mul_gen_pow] at h3
    show ReadsAt rd (ofK (addressOfIndex (vbgER d b + 3 * (gkPos (d % 2) (j + 1 - d % 2) + y))))
      (vbgRecW S xs (d % 2) cur tr j y)
    rw [gkPos_eq (by omega), show vbgER d b + 3 * (1 + gkCnt j + y) =
      vbgER d b + (3 + (3 * gkCnt j + 3 * y)) by ring]
    exact h3
  · -- the tables, the values, `gkr_sizes`
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact M (by simp)
    · exact M (by simp)
    · exact M (by simp)
    · exact M (by simp)
    · exact M (by simp)

/-! ## The callees -/

/-- `verify_bus_gkr`'s callees and theirs, which place nothing. -/
def vbgPureSet : List FnId := [vbgLoopName, glcLsN 0, glcLsN 1,
  fn_idx% «gkr_layers__L0_loop0», fn_idx% «gkr_layers__L1_loop0»,
  fn_idx% «gkr_last_layers__L0_L0», fn_idx% «gkr_last_layers__L1_L0», fn_idx% «gkr_last_layers__L2_L0»,
  fn_idx% «gkr_last_layers__L3_L0», fn_idx% «gkr_last_layers__L0_L1», fn_idx% «gkr_last_layers__L1_L1»,
  fn_idx% «gkr_last_layers__L2_L1», fn_idx% «gkr_last_layers__L3_L1»,
  fn_idx% «gkr_layer__L0_L0», fn_idx% «gkr_layer__L1_L0», fn_idx% «gkr_layer__L2_L0», fn_idx% «gkr_layer__L3_L0»,
  fn_idx% «gkr_layer__L0_L1», fn_idx% «gkr_layer__L1_L1», fn_idx% «gkr_layer__L2_L1», fn_idx% «gkr_layer__L3_L1»,
  fn_idx% «gkr_layer__L0_L0_loop0», fn_idx% «gkr_layer__L1_L0_loop0», fn_idx% «gkr_layer__L2_L0_loop0»,
  fn_idx% «gkr_layer__L3_L0_loop0», fn_idx% «gkr_layer__L0_L1_loop0», fn_idx% «gkr_layer__L1_L1_loop0»,
  fn_idx% «gkr_layer__L2_L1_loop0», fn_idx% «gkr_layer__L3_L1_loop0»]

theorem vbg_pure : coreProgram.PureIn vbgPureSet := pureIn_of_pureInB (by decide +kernel)

theorem vbg_not_loop : coreProgram.loop fn_idx% «verify_bus_gkr» = false := by
  rw [Program.loop_of_find? vbg_find]; decide +kernel

/-- The callees at the buffers from `b`, reading the words `Lk`: the radix-four layers' dispatch
(`gkr_layers__L{depth % 2}`, returning `0`) and the point's copy to `zeta`. -/
def vbgKids (d b : ℕ) (zeta tabs stream : E) (Lk : Main.Layout) : List Kid :=
  [⟨glcLsN (d % 2), true, [ofK (addressOfIndex b), ofK (addressOfIndex (vbgER d b)),
      ofK (addressOfIndex (vbgEP d b)), gen ^ ((d - 1) / 8), gen ^ ((d - 1) / 2 % 4), gen ^ (2 - d % 2),
      gen ^ d, tabs, stream], Lk, Returns [0]⟩,
    ⟨vbgLoopName, true, [1, gen ^ d, zeta, ofK (addressOfIndex (vbgEP d b)) * gen ^ (40 * ((d - 1) / 2 + 1))],
      Lk, Returns []⟩]

/-- **`verify_bus_gkr`'s honest shape** at `depth`. -/
def vbgHonest (d : ℕ) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «verify_bus_gkr» (fun _ => True)
    (fun σ ↦ calls (retEvs (fn% «verify_bus_gkr») σ)) (fun _ ↦ vbgSizes d) [fun _ => True, fun _ => True]

/-- **`verify_bus_gkr`'s node facts its decoration reads**: its combiner the walk's, its words at the
cursor, its pinned values the honest pins (`vbgPinsAt`, the buffers from `g^b`, the combiner the walk's) and
its buffers' words. -/
def VbgQ (depth : ℕ) (S : KeccakState) (xs : List E) (cur : E) (tl tr : ℕ → E) (rd : Reader) (σ : Val) :
    Prop :=
  σ (.n (val% «verify_bus_gkr» "s15.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s0#0")) = (gkRootS S xs).squeeze.1 ∧
    ReadsAt rd cur xs ∧
    ∃ b, vbgPinVs.map σ = (vbgPinsAt depth b (vbgER depth b) (vbgEP depth b) (vbgEO depth b) (vbgEB depth b)
        (vbgEM depth b) (vbgEV depth b) (vbgES depth b) (gkRootS S xs).squeeze.1).vals ∧
      MemLay rd (vbgLay depth S xs cur tl tr b (vbgER depth b) (vbgEP depth b) (vbgEO depth b) (vbgEB depth b)
        (vbgEM depth b) (vbgEV depth b) (vbgES depth b))

private theorem kidsT_true : ∀ (cs : List Call) (Ts : List (Tree → Prop)) (ks : List Tree),
    (∀ T ∈ Ts, ∀ t, T t) → KidsT cs Ts ks
  | _ :: cs, T :: Ts, k :: ks, h =>
      ⟨fun _ => h T List.mem_cons_self k, kidsT_true cs Ts ks fun T' hT' => h T' (List.mem_cons_of_mem _ hT')⟩
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | _ :: _, _ :: _, [], _ => trivial

/-- A node of honest shape with any predicates is one with none, its callees two. -/
private theorem nodeHonest_true {P : Core.Program} {f : FnId} {Q : Val → Prop} {cs : Val → List Call}
    {bs : Val → List ℕ} {T : Tree → Prop} {t : Tree} (h : NodeHonest P f Q cs bs [T, fun _ => True] t) :
    NodeHonest P f (fun _ => True) cs bs [fun _ => True, fun _ => True] t := by
  obtain ⟨σ, ks, ht, -, hc, hl, -⟩ := h
  refine ⟨σ, ks, ht, trivial, hc, hl, kidsT_true _ _ _ fun T' hT' _ => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT'
  rcases hT' with rfl | rfl <;> trivial

private theorem vpv_val {σ : Val} {p : VbgPins} (h : vbgPinVs.map σ = p.vals) (i : ℕ) (hi : i < 28) :
    σ (vpv i) = p.vals.getD i 0 := by
  have hl : i < vbgPinVs.length := by rw [vbgPinVs_length]; exact hi
  rw [← h, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, vpv, List.getD_eq_getElem _ _ hl]

private theorem vprm_val {σ : Val} {args : List E} (h : (fn% «verify_bus_gkr»).params.map σ = args) (i : ℕ)
    (hi : i < (fn% «verify_bus_gkr»).params.length) : σ (vprm i) = args.getD i 0 := by
  rw [← h, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, vprm, List.getD_eq_getElem _ _ hi]

private theorem regionL_of_mem' {L : Main.Layout} {b : ℕ} {xs : List E} (hq : (b, xs) ∈ L) {k : ℕ}
    (hk : k < xs.length) : RegionL L (b + k) := ⟨(b, xs), hq, by simp, by simp; omega⟩

/-- `g^k` as the word of its number. -/
private theorem word_gpowK {k : ℕ} (hk : k < u128Bound) : word (gpowK k).toBitVec.toNat 0 = gen ^ k := by
  rw [word_eOfNat, eOfNat, show K.ofBits (gpowK k).toBitVec.toNat = gpowK k from K.ofBits_toNat _,
    gpowK_eq hk, gen_pow_eq_ofK]

/-- `gkr_sizes`' word at a depth: `g^(ROUND_SLOTS · gkRecCount d)`. -/
private theorem vbgSizesW_lo {d : ℕ} (hd : d < 33) :
    vbgSizesW.getD d 0 = gen ^ (guest_const% ROUND_SLOTS * gkRecCount d) := by
  have hb : guest_const% ROUND_SLOTS * gkRecCount d < u128Bound := by
    unfold u128Bound gkRecCount; interval_cases d <;> omega
  have h1 : vbgSizesW.getD d 0 = word (vbgSz.getD d 0) 0 := by
    simp [vbgSizesW, List.getD_eq_getElem?_getD, List.getElem?_append_left, hd]
  have h2 : vbgSz.getD d 0 = (gpowK (guest_const% ROUND_SLOTS * gkRecCount d)).toBitVec.toNat := by
    simp [vbgSz, List.getD_eq_getElem?_getD, hd]
  rw [h1, h2, word_gpowK hb]

/-- `gkr_sizes`' word past `COUNT_BITS`: `g^((d / 2 + 2) MU_CAP)`. -/
private theorem vbgSizesW_hi {d : ℕ} (hd : d < 33) :
    vbgSizesW.getD (d + 33) 0 = gen ^ ((d / 2 + 2) * guest_const% MU_CAP) := by
  have hb : (d / 2 + 2) * guest_const% MU_CAP < u128Bound := by unfold u128Bound; omega
  have h1 : vbgSizesW.getD (d + 33) 0 = word (vbgPt.getD d 0) 0 := by
    simp [vbgSizesW, List.getD_eq_getElem?_getD, List.getElem?_append_right, hd]
  have h2 : vbgPt.getD d 0 = (gpowK ((d / 2 + 2) * guest_const% MU_CAP)).toBitVec.toNat := by
    simp [vbgPt, List.getD_eq_getElem?_getD, hd]
  rw [h1, h2, word_gpowK hb]

/-! ## The path's events -/

section Events
variable {σ : Val} {c : V} {f : FnId} {as rs : List V} {l : List Ev}

private theorem allocs_inK : allocs σ (.inK c :: l) = allocs σ l := rfl
private theorem allocs_call : allocs σ (.call f as rs :: l) = allocs σ l := rfl
private theorem allocDsts_inK : allocDsts (.inK c :: l) = allocDsts l := rfl
private theorem allocDsts_call : allocDsts (.call f as rs :: l) = allocDsts l := rfl
private theorem addrs_inK : addrs (.inK c :: l) = addrs l := rfl
private theorem addrs_call : addrs (.call f as rs :: l) = addrs l := rfl
private theorem calls_inK : calls (.inK c :: l) = calls l := rfl
private theorem calls_call : calls (.call f as rs :: l) = ⟨f, as, rs, true⟩ :: calls l := rfl
private theorem loadAddrs_inK : loadAddrs σ (.inK c :: l) = loadAddrs σ l := rfl
private theorem loadAddrs_call : loadAddrs σ (.call f as rs :: l) = loadAddrs σ l := rfl

end Events

/-! ## `verify_bus_gkr`, placed -/

/-- **`verify_bus_gkr` is complete, placed, by a node of honest shape, within `vbgBound`**: at
`1 ≤ depth ≤ 32`, on a memory defined below `2^κ` (`6 ≤ κ`: the range check of `g^depth`) holding
the words `xs` at `g^ec` and the run's point at `g^ez`, an accepting run of `gkrPhase depth` from
`⟨S, []⟩` reading `xs`, given the words of the radix-four layers' trees (`KL`) and of
`verify_bus_gkr_loop0`'s runs (`K8` an iteration, and its one phantom frame); its buffers hold any
token words `tl`, `tr`. Its node's valuation holds the walk's combiner and the honest pins, its
buffers their words (`VbgQ`); its radix-four layers' dispatch is a tree satisfying `Q` at every node, for a `Q` off
the temporaries whose `Program.RelQ` of the dispatch the buffers' words give at the free reader
(`hK`). It returns the last slot's token, the cursor past `xs` and its buffer of the leaves' values
(`VbgOut`). -/
theorem verify_bus_gkr_completeAtTRG {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ depth : ℕ}
    (hd1 : 1 ≤ depth) (hd : depth ≤ 32) (hκ : 6 ≤ κ) {S : KeccakState} {xs : List E}
    {r : E × List E × List E} {sF : Fs} (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF)
    (fs0 tabs stream : E) (ec ez : ℕ) (tl tr : ℕ → E) {KL K8 : ℕ}
    (hL : ∀ o < 2, TotalLeOn coreProgram fs (glcLsN o)
      (fun a ↦ ∃ n ≤ 3, ∃ r < 4, a.getD 3 0 = gen ^ n ∧ a.getD 4 0 = gen ^ r) (fun _ ↦ KL))
    (h8 : TotalLeOn coreProgram fs vbgLoopName LoopPre
      (fun a ↦ logG (a.getD 1 0) * K8 + fs vbgLoopName))
    {Q : FnId → Val → Prop} (hQ : QOffTemps coreProgram Q)
    (hK : ∀ rd : Reader, rd.free = true → ∀ b, ReadsAt rd (ofK (addressOfIndex ec)) xs →
      MemLay rd (vbgLay depth S xs (ofK (addressOfIndex ec)) tl tr b (vbgER depth b) (vbgEP depth b)
        (vbgEO depth b) (vbgEB depth b) (vbgEM depth b) (vbgEV depth b) (vbgES depth b)) →
      coreProgram.RelQ rd Q (glcLsN (depth % 2)) [ofK (addressOfIndex b), ofK (addressOfIndex (vbgER depth b)),
        ofK (addressOfIndex (vbgEP depth b)), gen ^ ((depth - 1) / 8), gen ^ ((depth - 1) / 2 % 4),
        gen ^ (2 - depth % 2), gen ^ depth, tabs, stream] [0]) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_bus_gkr» [(ec, xs), (ez, r.2.1)]
      [fs0, ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez), tabs, stream]
      (VbgOut (tl depth) (ofK (addressOfIndex ec) * gen ^ xs.length) r.2.2)
      (fun rd ↦ NodeHonest coreProgram fn_idx% «verify_bus_gkr»
        (VbgQ depth S xs (ofK (addressOfIndex ec)) tl tr rd) (fun σ ↦ calls (retEvs (fn% «verify_bus_gkr») σ))
        (fun _ ↦ vbgSizes depth) [fun t ↦ t.Every Q, fun _ ↦ True])
      (vbgBound fs KL K8 depth) := by
  obtain ⟨-, hx2, hodd, hsteps, -, -, hr, hplm⟩ := gk_walk hrun
  have hd' : depth < 2 ^ 64 - 1 := by omega
  have hne : (1 : E) + gen ^ depth ≠ 0 := by
    rw [Ne, e_add_eq_zero_iff, eq_comm, gen_pow_eq_one_iff hd']; omega
  have hlow6 : ∀ {k : ℕ}, k ≤ 32 → k < 2 ^ κ := fun hk =>
    lt_of_lt_of_le (by omega : _ < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hκ)
  set cur := ofK (addressOfIndex ec) with hcur
  set Lin : Main.Layout := [(ec, xs), (ez, r.2.1)] with hLin
  set Own : ℕ → Main.Layout := fun fp => bufL (fp + fs fn_idx% «verify_bus_gkr») (vbgSizes depth)
    (vbgOwnW depth S xs cur tl tr) with hOwn
  have hM : ∀ fp rd, MemL rd (Own fp ++ Lin) →
      MemLay rd (vbgLay depth S xs cur tl tr (fp + fs fn_idx% «verify_bus_gkr»)
        (vbgER depth (fp + fs fn_idx% «verify_bus_gkr»)) (vbgEP depth (fp + fs fn_idx% «verify_bus_gkr»))
        (vbgEO depth (fp + fs fn_idx% «verify_bus_gkr»)) (vbgEB depth (fp + fs fn_idx% «verify_bus_gkr»))
        (vbgEM depth (fp + fs fn_idx% «verify_bus_gkr»)) (vbgEV depth (fp + fs fn_idx% «verify_bus_gkr»))
        (vbgES depth (fp + fs fn_idx% «verify_bus_gkr»))) ∧
      ReadsAt rd cur xs ∧ ReadsAt rd (ofK (addressOfIndex ez)) r.2.1 := fun fp rd hm => by
    obtain ⟨h1, h2⟩ := Main.memL_append.mp hm
    exact ⟨vbg_memLay hd1 hd hrun h1, h2 _ List.mem_cons_self,
      h2 _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  refine (completeAt_walkOutDTBR (f := fn_idx% «verify_bus_gkr») vbg_find vbg_not_loop κ Lin
    [fs0, cur, gen ^ depth, ofK (addressOfIndex ez), tabs, stream]
    (fun fp => [tl depth, cur * gen ^ xs.length,
      ofK (addressOfIndex (vbgEV depth (fp + fs fn_idx% «verify_bus_gkr»)))])
    (VbgOut (tl depth) (cur * gen ^ xs.length) r.2.2) (vbgSizes depth)
    (fun _ => vbgOwnW depth S xs cur tl tr) (fun _ => vbgOwnW_fit hd S xs cur tl tr) (fun fp => ?_)
    (fun fp => vbgKids depth (fp + fs fn_idx% «verify_bus_gkr») (ofK (addressOfIndex ez)) tabs stream
      (Own fp ++ Lin))
    (VbgQ depth S xs cur tl tr) [fun t => t.Every Q, fun _ => True] [KL, depth * K8 + fs vbgLoopName]
    (KL + (depth * K8 + fs vbgLoopName)) (fun fp => ?_) (fun fp => ?_) (fun fp => by simp [vbgKids])
    (fun fp k hk _ i hi => ?_) (fun fp rd h1 h2 k hk => ?_) ?_)
  · -- the returned buffer
    refine ⟨vbgEV depth (fp + fs fn_idx% «verify_bus_gkr»), rfl, ?_⟩
    rw [hr]
    simp [bufL, vbg_bases, vbgOwnW]
  · -- the callees
    refine ⟨fun _ => ?_, fun _ => ?_, trivial⟩
    · have hmem : glcLsN (depth % 2) ∈ vbgPureSet := by
        rcases Nat.mod_two_eq_zero_or_one depth with h | h <;> simp [h, vbgPureSet]
      refine completeAt_of_relQ_pureBatF vbg_pure hmem hQ (fun rd hfr hm => ?_) κ (fun rd t hn hv hb => ?_)
      · obtain ⟨hmL, hx, -⟩ := hM fp rd hm
        exact hK rd hfr _ hx hmL
      · exact hL (depth % 2) (by omega) rd t _ _ hn
          ⟨(depth - 1) / 8, by omega, (depth - 1) / 2 % 4, by omega, by simp, by simp⟩ hv hb
    · refine (completeAt_of_rel_pureBatF vbg_pure (by simp [vbgPureSet]) (fun rd _ hm => ?_) κ
        (fun rd t hn hv hb => ?_)).toDTB
      · obtain ⟨hmL, -, hz⟩ := hM fp rd hm
        rw [hr] at hz
        have hrw := vbgLay_row hmL (k := depth / 2) (by omega) le_rfl
        rw [show depth / 2 + depth % 2 = (depth - 1) / 2 + 1 by omega] at hrw
        exact vbgLoop_complete (by omega) hplm (tbReadsAt_append.mp hrw).1 hz
      · have := h8 rd t _ _ hn (loopPre_gen (by omega) hd' _) hv hb
        simpa [logG_gen_pow hd'] using this
  · simp [vbgKids, kidsBoundL]
  · simp only [vbgKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    have hkL : k.Lin = Own fp ++ Lin := by rcases hk with rfl | rfl <;> rfl
    rw [hkL] at hi
    obtain ⟨q, hq, hq1, hq2⟩ := hi
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inr ⟨q, hq, hq1, hq2⟩
    · exact Or.inl ⟨q, hq, hq1, hq2⟩
  · simp only [vbgKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> exact Main.memL_append.mpr ⟨h1, h2⟩
  -- the node
  intro fp outs ho rd hlow hB hLin
  set b := fp + fs fn_idx% «verify_bus_gkr» with hb
  obtain ⟨hmL, hx, hz⟩ := hM fp rd (Main.memL_append.mpr ⟨hB, hLin⟩)
  have hr1 : ∃ w, LoadHolds rd.read (gen ^ depth) 0 w :=
    ⟨_, by rw [gen_pow_eq_ofK]; exact loadHolds_low hlow (hlow6 hd)⟩
  have hr2 : ∃ w, LoadHolds rd.read (gen ^ (32 - depth)) 0 w :=
    ⟨_, by rw [gen_pow_eq_ofK]; exact loadHolds_low hlow (hlow6 (by omega))⟩
  have hW := vbgW_complete (fs0 := fs0) (tabs := tabs) (stream := stream) hlow.free_eq hd1 hd hrun hx hz hmL
    hr1 hr2
  obtain ⟨σ, hp, hpins, hh⟩ := vbgW_val ((vbgW_iff rd _ _ _ _ _ _ _ _).mpr hW)
  have v := vpv_val hpins
  have a : ∀ i (hi : i < 6), σ (vprm i) = [fs0, cur, gen ^ depth, ofK (addressOfIndex ez), tabs, stream].getD i 0 :=
    fun i hi => vprm_val hp i (by rw [vbg_params_length]; exact hi)
  have e0 : σ (vpv 0) = gen ^ (6 * (depth + 2)) := v 0 (by omega)
  have e1 : σ (vpv 1) = ofK (addressOfIndex b) := v 1 (by omega)
  have e2 : σ (vpv 2) = ofK (addressOfIndex (vbgES depth b)) := v 2 (by omega)
  have e3 : σ (vpv 3) = ofK (addressOfIndex (vbgES depth b)) * gen ^ depth := v 3 (by omega)
  have e4 : σ (vpv 4) = vbgSizesW.getD depth 0 := by
    simpa only [VbgPins.vals, vbgPinsAt, List.getD_cons_succ, List.getD_cons_zero] using v 4 (by omega)
  have e5 : σ (vpv 5) = ofK (addressOfIndex (vbgER depth b)) := v 5 (by omega)
  have e6 : σ (vpv 6) = ofK (addressOfIndex (vbgES depth b)) * gen ^ depth := v 6 (by omega)
  have e7 : σ (vpv 7) = vbgSizesW.getD (depth + 33) 0 := by
    simpa only [VbgPins.vals, vbgPinsAt, List.getD_cons_succ, List.getD_cons_zero] using v 7 (by omega)
  have e8 : σ (vpv 8) = ofK (addressOfIndex (vbgEP depth b)) := v 8 (by omega)
  have e9 : σ (vpv 9) = ofK (addressOfIndex (vbgEO depth b)) := v 9 (by omega)
  have e10 : σ (vpv 10) = ofK (addressOfIndex (vbgEB depth b)) := v 10 (by omega)
  have e11 : σ (vpv 11) = ofK (addressOfIndex (vbgEM depth b)) := v 11 (by omega)
  have e12 : σ (vpv 12) = ofK (addressOfIndex (vbgEO depth b)) * gen ^ depth := v 12 (by omega)
  have e13 : σ (vpv 13) = gen ^ (depth % 2) := v 13 (by omega)
  have e14 : σ (vpv 14) = gen ^ (2 - depth % 2) := v 14 (by omega)
  have e15 : σ (vpv 15) = ofK (addressOfIndex b) * gen ^ (6 * (2 - depth % 2)) := v 15 (by omega)
  have e16 : σ (vpv 16) = gen ^ (depth % 2) + 1 := v 16 (by omega)
  have e17 : σ (vpv 17) = ofK (addressOfIndex (vbgEB depth b)) * gen ^ depth := v 17 (by omega)
  have e18 : σ (vpv 18) = gen ^ ((depth - 1) / 8) := v 18 (by omega)
  have e19 : σ (vpv 19) = ofK (addressOfIndex (vbgEM depth b)) * gen ^ depth := v 19 (by omega)
  have e20 : σ (vpv 20) = gen ^ ((depth - 1) / 2 % 4) := v 20 (by omega)
  have e21 : σ (vpv 21) = 0 := v 21 (by omega)
  have e22 : σ (vpv 22) = ofK (addressOfIndex b) * gen ^ (6 * depth) := v 22 (by omega)
  have e23 : σ (vpv 23) = ofK (addressOfIndex (vbgEP depth b)) * gen ^ (40 * ((depth - 1) / 2 + 1)) :=
    v 23 (by omega)
  have e24 : σ (vpv 24) = 1 + gen ^ depth := v 24 (by omega)
  have e25 : σ (vpv 25) = 1 := v 25 (by omega)
  have e26 : σ (vpv 26) = ofK (addressOfIndex (vbgEV depth b)) := v 26 (by omega)
  have e27 : σ (vpv 27) = (gkRootS S xs).squeeze.1 := v 27 (by omega)
  refine ⟨σ, _, hp, hh, fun es vs hw => ?_, e27, hx, b, hpins, hmL⟩
  obtain ⟨hA, hZ, hN, hBs, hC⟩ := vbg_straight
  -- the root-most layer's arm, the cursor's words it reads
  obtain ⟨W, cb, hcw, hWs, hWa, hWd, hWc, hWl, hcb⟩ : ∃ (W : List Stmt) (cb : ℕ),
      ((σ (vpv 16) = 0 ∧ W = vbgZ) ∨ (σ (vpv 16) ≠ 0 ∧ W = vbgN)) ∧ W.all Stmt.straight = true ∧
      W.filterMap Stmt.allocSz = [] ∧ W.filterMap Stmt.addrS = [] ∧ W.filterMap Stmt.callS = [] ∧
      (W.filterMap Stmt.loadS).all (vbgLoadOk [(vprm 1, 2, cb), (vpv 8, 40, 42), (vpv 15, 0, 6)]) = true ∧
      cb ≤ xs.length := by
    rcases Nat.mod_two_eq_zero_or_one depth with hsh | hsh
    · refine ⟨vbgZ, 14, Or.inl ⟨by rw [e16, hsh, pow_zero]; exact e_add_self 1, rfl⟩, hZ, vbg_allocs.2.1,
        vbg_addrs.2.1, vbg_calls.2.1, vbg_loads.2.1, ?_⟩
      rw [hsh] at hsteps
      obtain ⟨hok, hd0⟩ := hsteps 0 (by omega)
      obtain ⟨-, -, h0l, h1l, h2l, -⟩ := hok
      have hl := congrArg List.length hd0
      change (xs.drop 2).length = ((gkD S xs 0 0).ch0 ++ ((gkD S xs 0 0).ch1 ++ (gkD S xs 0 0).ch2) ++ _).length
        at hl
      simp only [List.length_drop, List.length_append] at hl h0l h1l h2l
      omega
    · have hne1 : gen ^ 1 + 1 ≠ 0 := fun h => by
        have := gen_pow_inj (a := 1) (b := 0) (by omega) (by omega)
          ((e_add_eq_zero_iff.mp h).trans (pow_zero gen).symm)
        omega
      refine ⟨vbgN, 8, Or.inr ⟨by rw [e16, hsh]; exact hne1, rfl⟩, hN, vbg_allocs.2.2.1,
        vbg_addrs.2.2.1, vbg_calls.2.2.1, vbg_loads.2.2.1, ?_⟩
      obtain ⟨hok, hd2⟩ := hodd hsh
      obtain ⟨-, -, h0l, h1l, h2l, -⟩ := hok
      have hl := congrArg List.length hd2
      change (xs.drop 2).length = ((gkOdd xs).ch0 ++ ((gkOdd xs).ch1 ++ (gkOdd xs).ch2) ++ _).length at hl
      simp only [List.length_drop, List.length_append] at hl h0l h1l h2l
      omega
  rw [show (fn% «verify_bus_gkr»).body = vbgBody from rfl, vbg_shape,
    walk_vbgShape σ hA hWs hBs hC hcw [fn_idx% «gkr_layers__L0», fn_idx% «gkr_layers__L1»] vbgDArgs [vpv 21]
      vbgRets (i := depth % 2) (by simp; omega) (by simp) (by rw [e13]; exact gen_pow_eq_ofK _)] at hw
  obtain ⟨rfl, -⟩ : _ = es ∧ vbgRets = vs := by injection hw with e1 e2; exact ⟨e1, e2⟩
  obtain ⟨pA, pW, pB, pC⟩ := (⟨straight_parts σ _ hA, straight_parts σ _ hWs, straight_parts σ _ hBs,
    straight_parts σ _ hC⟩ : _ ∧ _ ∧ _ ∧ _)
  have zl : (vbgSizes depth).zip (bases b (vbgSizes depth)) =
      [(6 * (depth + 2), b), (66, vbgES depth b), (3 * gkRecCount depth, vbgER depth b),
        ((depth / 2 + 2) * 40, vbgEP depth b), (33, vbgEO depth b), (33, vbgEB depth b),
        (33, vbgEM depth b), (3, vbgEV depth b)] := rfl
  obtain ⟨o1, o2, rfl⟩ : ∃ o1 o2, outs = [o1, o2] := by
    match outs, ho with
    | [o1, o2], _ => exact ⟨o1, o2, rfl⟩
  obtain ⟨h1, h2, -⟩ := ho
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the buffers' sizes
    rw [allocs_append', allocs_inK, allocs_append', allocs_append', allocs_call, pA.2.1, pW.2.1, pB.2.1,
      pC.2.1, vbg_allocs.1, hWa, vbg_allocs.2.2.2.1, vbg_allocs.2.2.2.2]
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, Sum.elim_inl, Sum.elim_inr,
      id]
    have hgk : gkRecCount depth ≤ 100 := by unfold gkRecCount; interval_cases depth <;> omega
    rw [e0, e4, e7, vbgSizesW_lo (by omega), vbgSizesW_hi (by omega), logG_gen_pow (by omega),
      logG_gen_pow (by omega), logG_gen_pow (by omega)]
    rfl
  · -- their pointers
    rw [allocDsts_append', allocDsts_inK, allocDsts_append', allocDsts_append', allocDsts_call, pA.1, pW.1,
      pB.1, pC.1, vbg_allocs.1, hWa, vbg_allocs.2.2.2.1, vbg_allocs.2.2.2.2]
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append]
    rw [e1, e2, e5, e8, e9, e10, e11, e26, vbg_bases]
    rfl
  · -- no frame runs
    intro q hq
    rw [addrs_append', addrs_inK, addrs_append', addrs_append', addrs_call, pA.2.2.1, pW.2.2.1, pB.2.2.1,
      pC.2.2.1, vbg_addrs.1, hWd, vbg_addrs.2.2.2.1, vbg_addrs.2.2.2.2] at hq
    simp at hq
  · -- the callees
    rw [calls_append', calls_inK, calls_append', calls_append', calls_call, pA.2.2.2, pW.2.2.2, pB.2.2.2,
      pC.2.2.2, vbg_calls.1, hWc, vbg_calls.2.2.2.1, vbg_calls.2.2.2.2]
    simp only [List.map_cons, List.map_nil, List.nil_append, mkCall]
    refine ⟨?_, rfl, fun _ => ⟨?_, ?_⟩, rfl, ?_, fun _ => ⟨?_, ?_⟩, trivial⟩
    · rcases Nat.mod_two_eq_zero_or_one depth with h | h <;> simp [h, glcLsN]
    · simp only [vbgDArgs, List.map_cons, List.map_nil]
      rw [e1, e5, e8, e18, e20, e14, a 2 (by omega), a 4 (by omega), a 5 (by omega)]
      rfl
    · rw [List.map_singleton, e21, (h1 rfl).1]
    · rw [e24]; exact decide_eq_true hne
    · simp only [List.map_cons, List.map_nil]
      rw [e25, e23, a 2 (by omega), a 3 (by omega)]
      rfl
    · rw [List.map_nil, (h2 rfl).1]
  · -- the loads
    have hloc : ∀ (x k o : ℕ), (ofK (addressOfIndex x) * gen ^ k).limb 0 * addressOfIndex o =
        addressOfIndex (x + k + o) := fun x k o => by rw [ofK_addr_mul_gen_pow, Main.addr_ofK]
    have hz : ∀ {sz x j : ℕ}, (sz, x) ∈ (vbgSizes depth).zip (bases b (vbgSizes depth)) → x ≤ j →
        j < x + sz → ownData cert fp b fn_idx% «verify_bus_gkr» (vbgSizes depth)
          (vbgA.flatMap (slEvs σ) ++ .inK (vpv 16) :: (W.flatMap (slEvs σ) ++ (vbgB.flatMap (slEvs σ) ++
            .call [fn_idx% «gkr_layers__L0», fn_idx% «gkr_layers__L1»][depth % 2]! vbgDArgs [vpv 21] ::
              vbgC.flatMap (slEvs σ)))) j :=
      fun hq h1 h2 => Or.inl ⟨_, hq, h1, h2⟩
    intro A' hA'
    rw [loadAddrs_append', loadAddrs_inK, loadAddrs_append', loadAddrs_append', loadAddrs_call,
      loadAddrs_straight σ _ hA, loadAddrs_straight σ _ hWs, loadAddrs_straight σ _ hBs,
      loadAddrs_straight σ _ hC] at hA'
    simp only [List.mem_append] at hA'
    have hcur : ∀ o < xs.length, ∃ i, (σ (vprm 1)).limb 0 * addressOfIndex o = addressOfIndex i ∧
        (RegionL Lin i ∨ ownData cert fp b fn_idx% «verify_bus_gkr» (vbgSizes depth)
          (vbgA.flatMap (slEvs σ) ++ .inK (vpv 16) :: (W.flatMap (slEvs σ) ++ (vbgB.flatMap (slEvs σ) ++
            .call [fn_idx% «gkr_layers__L0», fn_idx% «gkr_layers__L1»][depth % 2]! vbgDArgs [vpv 21] ::
              vbgC.flatMap (slEvs σ)))) i) := fun o ho =>
      ⟨ec + o, by rw [a 1 (by omega)]; exact Main.addr_ofK _ _, Or.inl (regionL_of_mem' List.mem_cons_self ho)⟩
    have hown : ∀ x o, ∃ i, (ofK (addressOfIndex x)).limb 0 * addressOfIndex o = addressOfIndex i ∧ i = x + o :=
      fun x o => ⟨x + o, Main.addr_ofK _ _, rfl⟩
    rcases hA' with h | h | h | h
    · obtain ⟨⟨q, off⟩, hq, rfl⟩ := List.mem_map.mp h
      have hok := List.all_eq_true.mp vbg_loads.1 _ hq
      simp only [vbgLoadOk, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨rfl, h1⟩, h2⟩ | ⟨⟨rfl, h1⟩, h2⟩ | ⟨⟨rfl, h1⟩, h2⟩ | ⟨⟨rfl, h1⟩, h2⟩ |
        ⟨⟨rfl, h1⟩, h2⟩ | ⟨⟨rfl, h1⟩, h2⟩ | ⟨⟨rfl, h1⟩, h2⟩ | ⟨⟨rfl, h1⟩, h2⟩
      · rw [e2]; exact ⟨_, Main.addr_ofK _ _,
          Or.inr (hz (sz := 66) (x := vbgES depth b) (by rw [zl]; simp) (by omega) (by omega))⟩
      · exact hcur off (by omega)
      · rw [e3]; exact ⟨_, hloc _ _ _,
          Or.inr (hz (sz := 66) (x := vbgES depth b) (by rw [zl]; simp) (by omega) (by omega))⟩
      · rw [e6]; exact ⟨_, hloc _ _ _,
          Or.inr (hz (sz := 66) (x := vbgES depth b) (by rw [zl]; simp) (by omega) (by omega))⟩
      · rw [e9]; exact ⟨_, Main.addr_ofK _ _,
          Or.inr (hz (sz := 33) (x := vbgEO depth b) (by rw [zl]; simp) (by omega) (by omega))⟩
      · rw [e10]; exact ⟨_, Main.addr_ofK _ _,
          Or.inr (hz (sz := 33) (x := vbgEB depth b) (by rw [zl]; simp) (by omega) (by omega))⟩
      · rw [e11]; exact ⟨_, Main.addr_ofK _ _,
          Or.inr (hz (sz := 33) (x := vbgEM depth b) (by rw [zl]; simp) (by omega) (by omega))⟩
      · rw [e12]; exact ⟨_, hloc _ _ _,
          Or.inr (hz (sz := 33) (x := vbgEO depth b) (by rw [zl]; simp) (by omega) (by omega))⟩
    · obtain ⟨⟨q, off⟩, hq, rfl⟩ := List.mem_map.mp h
      have hok := List.all_eq_true.mp hWl _ hq
      simp only [vbgLoadOk, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨rfl, h1⟩, h2⟩ | ⟨⟨rfl, h1⟩, h2⟩ | ⟨⟨rfl, h1⟩, h2⟩
      · exact hcur off (by omega)
      · rw [e8]; exact ⟨_, Main.addr_ofK _ _,
          Or.inr (hz (sz := (depth / 2 + 2) * 40) (x := vbgEP depth b) (by rw [zl]; simp) (by omega) (by omega))⟩
      · rw [e15]; exact ⟨_, hloc _ _ _,
          Or.inr (hz (sz := 6 * (depth + 2)) (x := b) (by rw [zl]; simp) (by omega) (by omega))⟩
    · obtain ⟨⟨q, off⟩, hq, rfl⟩ := List.mem_map.mp h
      have hok := List.all_eq_true.mp vbg_loads.2.2.2.1 _ hq
      simp only [vbgLoadOk, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨rfl, h1⟩, h2⟩ | ⟨⟨rfl, h1⟩, h2⟩
      · rw [e17]; exact ⟨_, hloc _ _ _,
          Or.inr (hz (sz := 33) (x := vbgEB depth b) (by rw [zl]; simp) (by omega) (by omega))⟩
      · rw [e19]; exact ⟨_, hloc _ _ _,
          Or.inr (hz (sz := 33) (x := vbgEM depth b) (by rw [zl]; simp) (by omega) (by omega))⟩
    · obtain ⟨⟨q, off⟩, hq, rfl⟩ := List.mem_map.mp h
      have hok := List.all_eq_true.mp vbg_loads.2.2.2.2 _ hq
      simp only [vbgLoadOk, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨rfl, h1⟩, h2⟩ | ⟨⟨rfl, h1⟩, h2⟩
      · rw [e22]; exact ⟨_, hloc _ _ _,
          Or.inr (hz (sz := 6 * (depth + 2)) (x := b) (by rw [zl]; simp) (by omega) (by omega))⟩
      · rw [e26]; exact ⟨_, Main.addr_ofK _ _,
          Or.inr (hz (sz := 3) (x := vbgEV depth b) (by rw [zl]; simp) (by omega) (by omega))⟩

/-- **`verify_bus_gkr` is complete, placed, by a node of honest shape, within `vbgBound`**
(`verify_bus_gkr_completeAtTRG`'s hypotheses, with no predicate). -/
theorem verify_bus_gkr_completeAtTB {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ depth : ℕ}
    (hd1 : 1 ≤ depth) (hd : depth ≤ 32) (hκ : 6 ≤ κ) {S : KeccakState} {xs : List E}
    {r : E × List E × List E} {sF : Fs} (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF)
    (fs0 tabs stream : E) (ec ez : ℕ) (tl tr : ℕ → E) {KL K8 : ℕ}
    (hL : ∀ o < 2, TotalLeOn coreProgram fs (glcLsN o)
      (fun a ↦ ∃ n ≤ 3, ∃ r < 4, a.getD 3 0 = gen ^ n ∧ a.getD 4 0 = gen ^ r) (fun _ ↦ KL))
    (h8 : TotalLeOn coreProgram fs vbgLoopName LoopPre
      (fun a ↦ logG (a.getD 1 0) * K8 + fs vbgLoopName)) :
    CompleteAtDTB fs cert κ fn_idx% «verify_bus_gkr» [(ec, xs), (ez, r.2.1)]
      [fs0, ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez), tabs, stream]
      (VbgOut (tl depth) (ofK (addressOfIndex ec) * gen ^ xs.length) r.2.2) (vbgHonest depth)
      (vbgBound fs KL K8 depth) := by
  have hK : ∀ rd : Reader, rd.free = true → ∀ b, ReadsAt rd (ofK (addressOfIndex ec)) xs →
      MemLay rd (vbgLay depth S xs (ofK (addressOfIndex ec)) tl tr b (vbgER depth b) (vbgEP depth b)
        (vbgEO depth b) (vbgEB depth b) (vbgEM depth b) (vbgEV depth b) (vbgES depth b)) →
      coreProgram.RelQ rd (fun _ _ => True) (glcLsN (depth % 2)) [ofK (addressOfIndex b),
        ofK (addressOfIndex (vbgER depth b)), ofK (addressOfIndex (vbgEP depth b)), gen ^ ((depth - 1) / 8),
        gen ^ ((depth - 1) / 2 % 4), gen ^ (2 - depth % 2), gen ^ depth, tabs, stream] [0] := by
    intro rd hf b hx hm
    refine relQ_true.mpr (gls_complete (o := depth % 2) (n := (depth - 1) / 8) (r := (depth - 1) / 2 % 4)
      (by omega) (by omega) (by omega) fun j hj => ?_)
    exact gl_complete hf (by omega) (vbgLay_glM hrun hx hm (by omega))
  have h := verify_bus_gkr_completeAtTRG (cert := cert) (κ := κ) hd1 hd hκ hrun fs0 tabs stream ec ez tl tr hL h8
    (fun _ _ _ _ h => h) hK
  exact h.toDTB fun _ _ ht => nodeHonest_true ht

end
end LeanVM.Guest.B1.Tables
