/-
  LeanVM.Guest.B1.Gkr.VbgPlaced

  `verify_bus_gkr`'s buffers and path, placed.
-/

module

public import LeanVM.Guest.B1.Gkr.VbgCpl
public import LeanVM.Guest.B1.Gkr.VbgBound
public import LeanVM.Guest.Budget.BoundedWalk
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
# `verify_bus_gkr`, placed

At `fp`, `verify_bus_gkr` allocates from `b = fp + fs fn_idx% «verify_bus_gkr»` its eight buffers
(`vbgSizes`: `layers`, `gkr_sizes`, the round records, the point rows, `depth_odd`, `four_bounds`,
`four_rem`, `leaves`, at `b`, `vbgES`, `vbgER`, `vbgEP`, `vbgEO`, `vbgEB`, `vbgEM`, `vbgEV`), holding
`vbgOwnW` (the honest slots and rows, the pointers `tl` of the layers' state runs, zeros between
them; the round records' words `rw` its layers' demands).

* `vbg_memLay`: the buffers' words give `vbgLay`'s, so `vbgW_complete` and the callees' lemmas apply;
* `vbg_shape`, `walk_vbgShape`: the body is a straight run, the root-most layer's branch (each arm
  with one state run, `vbgAddrZ`, `vbgAddrN`), a straight run, the dispatch, a straight run and the
  `ret`, its path walked at a selector `g^i`;
* `vbg_arm`: the root-most layer's arm at a depth (`vbgArm`), its state run (`vbgAddr`) and the
  load of the run's pointer from the root-most slot.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1 (CompleteAtDTB retEvs bufL LowDef)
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

/-- The point rows' words: row `0` unused, row `i + 1` the walk's slot `i + 1 - sh`'s point and
`sh` zeros, padded to `MU_CAP` words. -/
def vbgPtsW (d : ℕ) (S : KeccakState) (xs : List E) : List E :=
  List.replicate (guest_const% MU_CAP) 0 ++ (List.range (d / 2 + d % 2)).flatMap fun i ↦
    padW (guest_const% MU_CAP) ((gkSl S xs (d % 2) (i + 1 - d % 2)).2.1.point ++ List.replicate (d % 2) 0)

/-- **`verify_bus_gkr`'s buffers' honest words**, in allocation order, the round records' `rw`. -/
def vbgOwnW (d : ℕ) (S : KeccakState) (xs : List E) (cur : E) (tl : ℕ → E) (rw : List E) : List (List E) :=
  [vbgLayersW d S xs cur tl, vbgSizesW, rw, vbgPtsW d S xs,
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
  [.n (val% «verify_bus_gkr» "s38#0"), .n (val% «verify_bus_gkr» "s38#0[1]"),
    .n (val% «verify_bus_gkr» "s38#0[2]")]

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

/-- The radix-four root layer's state run, its pointer and first cell. -/
def vbgAddrZ : V × V :=
  (.n (val% «verify_bus_gkr» "s27.e.s8.i0:fs_store.s1#0"),
    .n (val% «verify_bus_gkr» "s27.e.s5.i0:squeeze.s0.i0:fs_perm.s0#0"))

/-- The binary root layer's state run, its pointer and first cell. -/
def vbgAddrN : V × V :=
  (.n (val% «verify_bus_gkr» "s27.t.s6.i0:fs_store.s1#0"),
    .n (val% «verify_bus_gkr» "s27.t.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s0#0"))

theorem vbg_addrs : vbgA.filterMap Stmt.addrS = [] ∧ vbgZ.filterMap Stmt.addrS = [vbgAddrZ] ∧
    vbgN.filterMap Stmt.addrS = [vbgAddrN] ∧ vbgB.filterMap Stmt.addrS = [] ∧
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
    (vbgA.filterMap Stmt.loadS).all (vbgLoadOk [(vpv 2, 0, 66), (vprm 0, 8, 13), (vprm 1, 0, 2), (vpv 3, 0, 1),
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

/-- The records before radix-four layer `j`'s. -/
def gkCnt (j : ℕ) : ℕ := ((List.range j).map fun j' ↦ j' / 4 + 1).sum

theorem gkCnt_succ (j : ℕ) : gkCnt (j + 1) = gkCnt j + (j / 4 + 1) := by
  simp [gkCnt, List.range_succ]

theorem gkPos_eq {sh : ℕ} (hsh : sh < 2) : ∀ j, gkPos sh (j + 1 - sh) = 1 + gkCnt j
  | 0 => by
    interval_cases sh <;> rfl
  | j + 1 => by
    rw [show j + 1 + 1 - sh = (j + 1 - sh) + 1 by omega, gkPos, gkPos_eq hsh j, gkCnt_succ,
      show j + 1 - sh + sh - 1 = j by omega]
    ring

theorem vbg_recs_fit : ∀ d ≤ 32, 3 + 3 * gkCnt ((d - 1) / 2) ≤ 3 * gkRecCount d := by
  decide +kernel

private theorem vbgSlotW_length (S : KeccakState) (xs : List E) (sh : ℕ) (cur : E) (tl : ℕ → E) (k : ℕ) :
    (vbgSlotW S xs sh cur tl k).length = 6 := by
  simp [vbgSlotW, (gkSl_inv S xs sh k).1]

/-- The buffers' words fit their sizes. -/
theorem vbgOwnW_fit {d : ℕ} (S : KeccakState) (xs : List E) (cur : E) (tl : ℕ → E) {rw : List E}
    (hrw : rw.length ≤ guest_const% ROUND_SLOTS * gkRecCount d) :
    List.Forall₂ (fun c s => c.length ≤ s) (vbgOwnW d S xs cur tl rw) (vbgSizes d) := by
  have hl : ∀ ℓ, (if ℓ % 2 = d % 2 ∧ 2 - d % 2 ≤ ℓ ∧ ℓ ≤ d then
      vbgSlotW S xs (d % 2) cur tl ((ℓ - d % 2) / 2) else List.replicate 6 0).length = 6 := by
    intro ℓ
    split
    · exact vbgSlotW_length ..
    · simp
  simp only [vbgOwnW, vbgSizes, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨?_, by simp [vbgSizesW], ?_, ?_, by simp, by simp, by simp, by simp [(gkSl_inv S xs _ _).1]⟩
  · rw [vbgLayersW, length_flatMap_const hl, List.length_range]
  · exact hrw
  · rw [vbgPtsW, List.length_append, length_flatMap_const (fun _ => padW_length 40 _), List.length_range,
      List.length_replicate]
    omega

theorem vbgLayersW_length (d : ℕ) (S : KeccakState) (xs : List E) (cur : E) (tl : ℕ → E) :
    (vbgLayersW d S xs cur tl).length = 6 * (d + 2) := by
  have hl : ∀ ℓ, (if ℓ % 2 = d % 2 ∧ 2 - d % 2 ≤ ℓ ∧ ℓ ≤ d then
      vbgSlotW S xs (d % 2) cur tl ((ℓ - d % 2) / 2) else List.replicate 6 0).length = 6 := by
    intro ℓ
    split
    · exact vbgSlotW_length ..
    · simp
  rw [vbgLayersW, length_flatMap_const hl, List.length_range]

theorem vbgPtsW_length (d : ℕ) (S : KeccakState) (xs : List E) :
    (vbgPtsW d S xs).length = 40 + 40 * (d / 2 + d % 2) := by
  rw [vbgPtsW, List.length_append, length_flatMap_const (fun _ => padW_length 40 _), List.length_range,
    List.length_replicate]

/-- **The buffers' words give `vbgLay`'s.** -/
theorem vbg_memLay {rd : Reader} {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 32) {S : KeccakState} {xs : List E}
    {r : E × List E × List E} {sF : Fs} (hrun : RunsTo (gkrPhase d) ⟨S, []⟩ xs r sF) {cur : E}
    {tl : ℕ → E} {rw : List E} {b : ℕ} (h : MemL rd (bufL b (vbgSizes d) (vbgOwnW d S xs cur tl rw))) :
    MemLay rd (vbgLay d S xs cur tl b (vbgEP d b) (vbgEO d b) (vbgEB d b) (vbgEM d b)
      (vbgEV d b) (vbgES d b)) := by
  obtain ⟨-, -, -, hsteps, -, -, -, -⟩ := gk_walk hrun
  have e : bufL b (vbgSizes d) (vbgOwnW d S xs cur tl rw) =
      [(b, vbgLayersW d S xs cur tl), (vbgES d b, vbgSizesW), (vbgER d b, rw),
        (vbgEP d b, vbgPtsW d S xs),
        (vbgEO d b, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ (k % 2)),
        (vbgEB d b, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ ((k - 1) / 8)),
        (vbgEM d b, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ ((k - 1) / 2 % 4)),
        (vbgEV d b, (gkSl S xs (d % 2) (d / 2)).2.1.values)] := rfl
  rw [e] at h
  have M : ∀ {a : ℕ} {ws : List E}, (a, ws) ∈ [(b, vbgLayersW d S xs cur tl), (vbgES d b, vbgSizesW),
      (vbgER d b, rw), (vbgEP d b, vbgPtsW d S xs),
      (vbgEO d b, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ (k % 2)),
      (vbgEB d b, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ ((k - 1) / 8)),
      (vbgEM d b, (List.range (guest_const% COUNT_BITS)).map fun k ↦ gen ^ ((k - 1) / 2 % 4)),
      (vbgEV d b, (gkSl S xs (d % 2) (d / 2)).2.1.values)] → ReadsAt rd (ofK (addressOfIndex a)) ws :=
    fun hq => h _ hq
  have hpl := gkSl_point_len (gkSl0_point_len S xs (d % 2) (by omega)) (fun i hi => (hsteps i hi).1)
  intro q hq
  unfold vbgLay at hq
  simp only [List.mem_append] at hq
  rcases hq with (hs | hp) | ht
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
  · -- the tables, the values, `gkr_sizes`
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact M (by simp)
    · exact M (by simp)
    · exact M (by simp)
    · exact M (by simp)
    · exact M (by simp)

/-! ## The node -/

theorem vbg_not_loop : coreProgram.loop fn_idx% «verify_bus_gkr» = false := by
  rw [Program.loop_of_find? vbg_find]; decide +kernel

theorem vpv_val {σ : Val} {p : VbgPins} (h : vbgPinVs.map σ = p.vals) (i : ℕ) (hi : i < 27) :
    σ (vpv i) = p.vals.getD i 0 := by
  have hl : i < vbgPinVs.length := by rw [vbgPinVs_length]; exact hi
  rw [← h, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, vpv, List.getD_eq_getElem _ _ hl]

theorem vprm_val {σ : Val} {args : List E} (h : (fn% «verify_bus_gkr»).params.map σ = args) (i : ℕ)
    (hi : i < (fn% «verify_bus_gkr»).params.length) : σ (vprm i) = args.getD i 0 := by
  rw [← h, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, vprm, List.getD_eq_getElem _ _ hi]

private theorem regionL_of_mem' {L : Main.Layout} {b : ℕ} {xs : List E} (hq : (b, xs) ∈ L) {k : ℕ}
    (hk : k < xs.length) : RegionL L (b + k) := ⟨(b, xs), hq, by simp, by simp; omega⟩

/-- `g^k` as the word of its number. -/
private theorem word_gpowK {k : ℕ} (hk : k < u128Bound) : word (gpowK k).toBitVec.toNat 0 = gen ^ k := by
  rw [word_eOfNat, eOfNat, show K.ofBits (gpowK k).toBitVec.toNat = gpowK k from K.ofBits_toNat _,
    gpowK_eq hk, gen_pow_eq_ofK]

/-- `gkr_sizes`' word at a depth: `g^(ROUND_SLOTS · gkRecCount d)`. -/
theorem vbgSizesW_lo {d : ℕ} (hd : d < 33) :
    vbgSizesW.getD d 0 = gen ^ (guest_const% ROUND_SLOTS * gkRecCount d) := by
  have hb : guest_const% ROUND_SLOTS * gkRecCount d < u128Bound := by
    unfold u128Bound gkRecCount; interval_cases d <;> omega
  have h1 : vbgSizesW.getD d 0 = word (vbgSz.getD d 0) 0 := by
    simp [vbgSizesW, List.getD_eq_getElem?_getD, List.getElem?_append_left, hd]
  have h2 : vbgSz.getD d 0 = (gpowK (guest_const% ROUND_SLOTS * gkRecCount d)).toBitVec.toNat := by
    simp [vbgSz, List.getD_eq_getElem?_getD, hd]
  rw [h1, h2, word_gpowK hb]

/-- `gkr_sizes`' word past `COUNT_BITS`: `g^((d / 2 + 2) MU_CAP)`. -/
theorem vbgSizesW_hi {d : ℕ} (hd : d < 33) :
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

theorem vbg_allocs_inK : allocs σ (.inK c :: l) = allocs σ l := rfl
theorem vbg_allocs_call : allocs σ (.call f as rs :: l) = allocs σ l := rfl
theorem vbg_allocDsts_inK : allocDsts (.inK c :: l) = allocDsts l := rfl
theorem vbg_allocDsts_call : allocDsts (.call f as rs :: l) = allocDsts l := rfl
theorem vbg_addrs_inK : addrs (.inK c :: l) = addrs l := rfl
theorem vbg_addrs_call : addrs (.call f as rs :: l) = addrs l := rfl
theorem vbg_calls_inK : calls (.inK c :: l) = calls l := rfl
theorem vbg_calls_call : calls (.call f as rs :: l) = ⟨f, as, rs, true⟩ :: calls l := rfl
theorem vbg_loadAddrs_inK : loadAddrs σ (.inK c :: l) = loadAddrs σ l := rfl
theorem vbg_loadAddrs_call : loadAddrs σ (.call f as rs :: l) = loadAddrs σ l := rfl

end Events

/-! ## The root-most layer's arm -/

/-- The root-most layer's arm at the depth `d`: `vbgZ` at an even depth, `vbgN` at an odd one. -/
noncomputable def vbgArm (d : ℕ) : List Stmt := if d % 2 = 0 then vbgZ else vbgN

/-- The root-most layer's state run at the depth `d`: its pointer and first cell. -/
def vbgAddr (d : ℕ) : V × V := if d % 2 = 0 then vbgAddrZ else vbgAddrN

/-- A statement loads `a` from the root-most slot's first word. -/
def vbgLdS (a : V) : Stmt → Bool
  | .atom (.load d p off) => decide (d = a ∧ p = vpv 15 ∧ off = 0)
  | _ => false

/-- A statement is a frame run of 13 cells from `v`. -/
def vbgRunS (v : V) : Stmt → Bool
  | .atom (.frameAddr _ (r :: rs)) => decide (r = v ∧ rs.length = 12)
  | _ => false

theorem vbg_armAtoms : vbgZ.any (vbgLdS vbgAddrZ.1) = true ∧ vbgN.any (vbgLdS vbgAddrN.1) = true ∧
    vbgZ.any (vbgRunS vbgAddrZ.2) = true ∧ vbgN.any (vbgRunS vbgAddrN.2) = true := by
  decide +kernel

/-- **The arm**: straight, no buffer or call, its one frame run the state run, whose pointer it
loads from the root-most slot's first word. -/
theorem vbg_arm (d : ℕ) : (vbgArm d).all Stmt.straight = true ∧ (vbgArm d).filterMap Stmt.allocSz = [] ∧
    (vbgArm d).filterMap Stmt.addrS = [vbgAddr d] ∧ (vbgArm d).filterMap Stmt.callS = [] ∧
    (vbgArm d).any (vbgLdS (vbgAddr d).1) = true ∧ (vbgArm d).any (vbgRunS (vbgAddr d).2) = true := by
  unfold vbgArm vbgAddr
  split
  · exact ⟨vbg_straight.2.1, vbg_allocs.2.1, vbg_addrs.2.1, vbg_calls.2.1, vbg_armAtoms.1, vbg_armAtoms.2.2.1⟩
  · exact ⟨vbg_straight.2.2.1, vbg_allocs.2.2.1, vbg_addrs.2.2.1, vbg_calls.2.2.1, vbg_armAtoms.2.1,
      vbg_armAtoms.2.2.2⟩

theorem vbg_ldS_mem {a : V} {ss : List Stmt} (h : ss.any (vbgLdS a) = true) :
    Stmt.atom (.load a (vpv 15) 0) ∈ ss := by
  obtain ⟨s, hs, h⟩ := List.any_eq_true.mp h
  match s, h with
  | .atom (.load d p off), h =>
    simp only [vbgLdS, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hs

theorem vbg_runS_mem {v : V} {ss : List Stmt} (h : ss.any (vbgRunS v) = true) :
    ∃ p rs, Stmt.atom (.frameAddr p (v :: rs)) ∈ ss ∧ rs.length = 12 := by
  obtain ⟨s, hs, h⟩ := List.any_eq_true.mp h
  match s, h with
  | .atom (.frameAddr p (r :: rs)), h =>
    simp only [vbgRunS, decide_eq_true_eq] at h
    obtain ⟨rfl, hl⟩ := h
    exact ⟨p, rs, hs, hl⟩

/-- `gkRecCount`'s range. -/
theorem gkRecCount_le : ∀ d ≤ 32, gkRecCount d ≤ 64 := by
  decide +kernel

end
end LeanVM.Guest.B1.Tables
