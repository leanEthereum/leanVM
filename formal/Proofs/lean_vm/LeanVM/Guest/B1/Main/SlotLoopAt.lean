/-
  LeanVM.Guest.B1.Main.SlotLoopAt

  The loops that mark a leanPCS slot (`main_loop5`, `main_loop9`) on the honest run: complete placed within their
  words, the entries their trees pop, every node exact.
-/

module

public import LeanVM.Guest.B1.Main.LoopLeanPcs
public import LeanVM.Guest.B1.Main.MainGoalsHKidStTB
public import LeanVM.Guest.B1.Main.SpliceS
public import LeanVM.Guest.Budget.BoundedL
public import LeanVM.Guest.Budget.BoundedR
public import LeanVM.Guest.Exact.Kids
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Main.KidsT
import LeanVM.Guest.B1.Main.RawAt
import LeanVM.Guest.B1.Digest.ValidPops
import LeanVM.Guest.B1.Digest.Chain
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.Digest.LoopComplete
import LeanVM.Guest.B1.Common.MutePops
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Core.Value.FieldBits
import Mathlib.Data.List.GetD

/-!
# The loops that mark a leanPCS slot, on the honest run

A loop of the family (`SlotLoop`) in the guest (`SlotLoop.Is`: `main_loop5`'s `lp_is`, `main_loop9`'s `mg_is`):

* its `m` iterations from `j` (`SlotFrom`), each a node of slot `slot j`, the callee's tree satisfying `Ps j`;
* complete placed within `SlotLoop.B` (`slot_completeAtTBR`), from one iteration (`slot_stepAtTBR`) at the honest
  valuation (`slotσ`), its words within the frames and the callees' (`SlotLoop.B_le`);
* its trees pop each iteration's slot, then the callee's entries (`slotFrom_popsS`);
* exact at every node when the callees' trees are (`slotFrom_every`): its one hint is a witness entry.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest (claimCells slotCells markE valid_holds genMulOk genMul_sound isAddAt add_sound
  atomsIn atoms_of_flat holdsList_flat)
open LeanVM.Guest.B1.Da (SlOk slEvs_holds exists_of_length_succ limb0_gen_pow_mul)
open LeanVM.Guest.B1 (CompleteAtDTBR CompleteAtLR completeAtLR_tail KidsDTBR kidsBoundL Returns Kid
  regionsOk_of disj_append within_append LowDef)

@[expose] public section

/-! ## The loop in the guest -/

/-- **A loop of the family is the guest's function `fn`**: found at `L.f`, its body the family's at `L`, its
parameters the first values, its counter's successor and guard checked (`SlotLoop.chk`), and its one hint, a
witness entry, pinned. -/
structure SlotLoop.Is (L : SlotLoop) (fn : Fn) : Prop where
  idx : coreProgram.find? L.f = some fn
  body : fn.body = L.pre ++ [L.tail, .ret []]
  params : fn.params = (List.range L.np).map V.n
  chk : L.chk = true
  pinned : Stmt.blockNextOk isComputed pinsInverse fn.body = true

theorem lp_is : lpLoop.Is fn% «main_loop5» :=
  ⟨lp_idx, lp_body, lp_params, lp_chk, by rw [lp_body]; decide +kernel⟩

theorem mg_is : mgLoop.Is fn% «main_loop9» :=
  ⟨mg_idx, mg_body, mg_params, mg_chk, by rw [mg_body]; decide +kernel⟩

namespace SlotLoop

variable (L : SlotLoop)

theorem pre_straight : (L.pre ++ [L.tail]).all Main.Stmt.straight = true := rfl

/-- The loop's events at `σ`. -/
noncomputable abbrev evs (σ : Val) : List Ev := (L.pre ++ [L.tail]).flatMap (Main.slEvs σ)

/-- **The loop's calls at `σ`**: the callee's, then the tail call, taken when the guard is nonzero. -/
noncomputable def callList (σ : Val) : List Call :=
  [⟨L.callee, L.cargs, [], true⟩, ⟨L.f, L.tailArgs, [], decide (σ (L.loc 10) ≠ 0)⟩]

variable {L} {fn : Fn}

theorem walk_eq (hL : L.Is fn) (σ : Val) : walk σ fn.body = .ret (L.evs σ) [] := by
  have h := Main.walk_straight σ [] (L.pre ++ [L.tail]) L.pre_straight
  rw [hL.body]
  simpa [evs] using h

theorem loop_eq (hL : L.Is fn) : coreProgram.loop L.f = true := by
  rw [Program.loop_of_find? hL.idx, Fn.loop, hL.body, Program.id_of_find? hL.idx]
  simp [SlotLoop.tail]

variable (L)

theorem calls_eq (σ : Val) : calls (L.evs σ) = L.callList σ := by
  obtain ⟨-, -, -, hpc⟩ := Main.straight_parts σ _ L.pre_straight
  rw [evs, hpc, show (L.pre ++ [L.tail]).filterMap Main.Stmt.callS =
    [(none, L.callee, L.cargs, []), (some (L.loc 10), L.f, L.tailArgs, [])] from rfl]
  rfl

end SlotLoop

/-- **A node of the loop of slot `s`**: its hinted offset `g^(SLOT_CELLS s)`, its children satisfying `Pc` (the
callee's) and `Tt` (the tail call's) on its walk's calls (`SlotLoop.calls_eq`). -/
def SlotNode (L : SlotLoop) (s : ℕ) (Pc Tt : Tree → Prop) (t : Tree) : Prop :=
  ∃ σ bufs ks, t = .node L.f σ bufs ks ∧ σ (L.loc 0) = gen ^ (slotCells * s) ∧
    KidsT (L.callList σ) [Pc, Tt] ks

/-- **The `m` iterations from `j`**: each a node of slot `slot j`, the callee's tree satisfying `Ps j` and the tail
call's the next iteration's. -/
def SlotFrom (L : SlotLoop) (slot : ℕ → ℕ) (Ps : ℕ → Tree → Prop) : ℕ → ℕ → Tree → Prop
  | 0, _, _ => False
  | m + 1, j, t => SlotNode L (slot j) (Ps j) (SlotFrom L slot Ps m (j + 1)) t

/-- `main_loop5`'s iterations. -/
abbrev LpFrom := SlotFrom lpLoop

/-- `main_loop9`'s iterations. -/
abbrev MgFrom := SlotFrom mgLoop

/-- **`SlotFrom`, the callee's predicates weakened.** -/
theorem SlotFrom.mono {L : SlotLoop} {slot : ℕ → ℕ} {Ps Qs : ℕ → Tree → Prop}
    (h : ∀ j t, Ps j t → Qs j t) :
    ∀ m j (t : Tree), SlotFrom L slot Ps m j t → SlotFrom L slot Qs m j t
  | 0, _, _, h' => h'.elim
  | m + 1, j, _, ⟨σ, bufs, ks, e, ho, hK⟩ =>
    ⟨σ, bufs, ks, e, ho, kidsT_imp hK (.cons (h j) (.cons (SlotFrom.mono h m (j + 1)) .nil))⟩

/-! ## The honest values -/

/-- **The words a loop is called on at the counter `g^j`**: the count `n` of its iterations, the offset of the
last slot of the leanPCS region of `P` slots, the first mark `MARK · g^k`, its `extra` words `ex`, the leanPCS
table `g^tb` and the window table. -/
def slotArgs (j n P k : ℕ) (ex : List E) (tb : ℕ) (tabs : E) : List E :=
  [gen ^ j, gen ^ n, gen ^ (slotCells * (P - 1)), markE * gen ^ k] ++ ex ++ [gen ^ tb, tabs]

/-- The loop's values after its parameters at iteration `j` of slot `s`, in `SlotLoop.loc`'s order. -/
noncomputable def slotLocals (rd : Reader) (j n P k tb s : ℕ) : List E :=
  [gen ^ (slotCells * s), gen ^ (slotCells * (P - 1 - s)), (rd (addressOfIndex (slotCells * s))).getD 0,
    (rd (addressOfIndex (slotCells * (P - 1 - s)))).getD 0, gen ^ tb * gen ^ (slotCells * s), word 0 0, word 0 0,
    markE * gen ^ k * gen ^ j, word 2 0, gen ^ j * word 2 0, gen ^ j * word 2 0 + gen ^ n, word 2 0,
    gen ^ j * word 2 0]

/-- **A loop's honest valuation** at iteration `j` of slot `s`. -/
noncomputable def slotσ (rd : Reader) (j n P k : ℕ) (ex : List E) (tb : ℕ) (tabs : E) (s : ℕ) : Val :=
  B1.Val.ofArgs (slotArgs j n P k ex tb tabs ++ slotLocals rd j n P k tb s)

section Honest

variable {L : SlotLoop} {fn : Fn} {rd : Reader} {j n P k tb s : ℕ} {ex : List E} {tabs : E}

theorem length_slotArgs : (slotArgs j n P k ex tb tabs).length = ex.length + 6 := by
  simp only [slotArgs, List.length_append, List.length_cons, List.length_nil]
  omega

theorem slotσ_loc (hex : ex.length = L.extra) (i : ℕ) :
    slotσ rd j n P k ex tb tabs s (L.loc i) = (slotLocals rd j n P k tb s).getD i 0 := by
  show List.getD _ (L.extra + 6 + i) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [length_slotArgs]; omega), length_slotArgs, hex, Nat.add_sub_cancel_left]

theorem slotσ_pct (hex : ex.length = L.extra) : slotσ rd j n P k ex tb tabs s L.pct = gen ^ tb := by
  show List.getD (slotArgs j n P k ex tb tabs ++ slotLocals rd j n P k tb s) (L.extra + 4) 0 = _
  have hl : ([gen ^ j, gen ^ n, gen ^ (slotCells * (P - 1)), markE * gen ^ k] ++ ex).length = L.extra + 4 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hex]
    omega
  rw [slotArgs, List.append_assoc, List.getD_append_right _ _ _ _ hl.le, hl, Nat.sub_self]
  rfl

theorem slotσ_x : slotσ rd j n P k ex tb tabs s (.n 0) = gen ^ j := rfl
theorem slotσ_bound : slotσ rd j n P k ex tb tabs s (.n 1) = gen ^ n := rfl
theorem slotσ_last : slotσ rd j n P k ex tb tabs s (.n 2) = gen ^ (slotCells * (P - 1)) := rfl
theorem slotσ_marks : slotσ rd j n P k ex tb tabs s (.n 3) = markE * gen ^ k := rfl

/-- The honest valuation holds the arguments in its parameters. -/
theorem slotσ_params (hex : ex.length = L.extra) :
    (List.range (L.extra + 6)).map (fun i ↦ slotσ rd j n P k ex tb tabs s (.n i)) = slotArgs j n P k ex tb tabs := by
  refine List.ext_getElem (by rw [List.length_map, List.length_range, length_slotArgs, hex]) fun i h1 h2 ↦ ?_
  rw [List.getElem_map, List.getElem_range]
  show List.getD _ i 0 = _
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left h2]

theorem slotσ_args (hL : L.Is fn) (hex : ex.length = L.extra) :
    fn.params.map (slotσ rd j n P k ex tb tabs s) = slotArgs j n P k ex tb tabs := by
  rw [hL.params, List.map_map]
  exact slotσ_params hex

/-- The slot's pointer `pc_table · g^(SLOT_CELLS s)`. -/
theorem slotσ_slot (hex : ex.length = L.extra) :
    slotσ rd j n P k ex tb tabs s (L.loc 4) = gen ^ (tb + slotCells * s) := by
  rw [slotσ_loc hex]
  simp only [slotLocals, List.getD_cons_succ, List.getD_cons_zero, ← pow_add]

/-- The tail call's words are the next iteration's. -/
theorem slotσ_tailArgs (hex : ex.length = L.extra) :
    L.tailArgs.map (slotσ rd j n P k ex tb tabs s) = slotArgs (j + 1) n P k ex tb tabs := by
  have hp := congrArg List.tail
    (slotσ_params (rd := rd) (j := j) (n := n) (P := P) (k := k) (tb := tb) (tabs := tabs) (s := s) hex)
  rw [show L.extra + 6 = L.extra + 5 + 1 from rfl, List.range_succ_eq_map, List.map_cons, List.tail_cons,
    List.map_map] at hp
  rw [SlotLoop.tailArgs, List.map_cons, List.map_map, slotσ_loc hex,
    show slotArgs (j + 1) n P k ex tb tabs = gen ^ (j + 1) :: (slotArgs j n P k ex tb tabs).tail from rfl, ← hp]
  refine congrArg₂ List.cons ?_ rfl
  simp only [slotLocals, List.getD_cons_succ, List.getD_cons_zero]
  rw [word_gen, pow_succ]

/-- The callee's words. -/
theorem slotσ_cargs (hex : ex.length = L.extra) :
    L.cargs.map (slotσ rd j n P k ex tb tabs s) = L.cw (gen ^ (tb + slotCells * s)) (slotArgs j n P k ex tb tabs) := by
  rw [L.cw_eq, slotσ_params hex, show slotσ rd j n P k ex tb tabs s (.n (L.extra + 6 + 4)) = _ from slotσ_slot hex]

/-- **The loop's block holds at its honest values**: the offset at most the region's last on a memory defined
below `2^23`, the slot's fourth and fifth cells zero and its mark as the memory holds them. -/
theorem slotσ_holds (hex : ex.length = L.extra) (hl : LowDef 23 rd) (hP : slotCells * P ≤ 2 ^ 23) (hs : s < P)
    (h3 : LoadHolds rd (gen ^ tb * gen ^ (slotCells * s)) 3 0)
    (h4 : LoadHolds rd (gen ^ tb * gen ^ (slotCells * s)) 4 0)
    (h0 : LoadHolds rd (gen ^ tb * gen ^ (slotCells * s)) claimCells (markE * gen ^ k * gen ^ j)) :
    ∀ e ∈ L.evs (slotσ rd j n P k ex tb tabs s), e.Holds rd (slotσ rd j n P k ex tb tabs s) := by
  refine slEvs_holds fun st hst ↦ ?_
  simp only [SlotLoop.pre, SlotLoop.tail, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [SlOk, Atom.Holds, slotσ_loc hex, slotσ_pct hex, slotσ_x, slotσ_bound, slotσ_last,
    slotσ_marks, slotLocals, List.getD_cons_succ, List.getD_cons_zero]
  · simp only [slotCells] at hP
    exact ⟨low_read hl (by simp only [slotCells]; omega),
      by rw [← pow_add]; congr 1; simp only [slotCells]; omega,
      low_read hl (by simp only [slotCells]; omega)⟩
  · rw [word_zero]; exact h3
  · rw [word_zero]; exact h4
  · exact h0
  · rw [word_gen, ← pow_succ]
    exact Digest.gen_pow_add_isInK _ _

end Honest

/-! ## One iteration, then the loop -/

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **One iteration of a loop within its bound, placed, its tree exposed**: its slot `s` below the region's slots,
the slot's zero cells and mark among the caller's words, the callee within `Bc`, the tail call within `Bt`, their
trees satisfying predicates of the memory. -/
theorem slot_stepAtTBR {L : SlotLoop} {fn : Fn} (hL : L.Is fn) {Bt Bc : ℕ} {Lin : Layout} {j n P k tb s : ℕ}
    {ex : List E} {tabs : E} {Pc Tt : Reader → Tree → Prop} (hex : ex.length = L.extra) (hn : n < 2 ^ 34)
    (hj : j + 1 ≤ n) (hP : slotCells * P ≤ 2 ^ 23) (hs : s < P)
    (hmem : ∀ rd, MemL rd Lin → LoadHolds rd (gen ^ (tb + slotCells * s)) 3 0 ∧
      LoadHolds rd (gen ^ (tb + slotCells * s)) 4 0 ∧
      LoadHolds rd (gen ^ (tb + slotCells * s)) claimCells (markE * gen ^ (k + j)))
    (hreg : ∀ i < slotCells, RegionL Lin (tb + slotCells * s + i))
    (htail : j + 1 < n → CompleteAtLR fs cert 23 L.f Lin (slotArgs (j + 1) n P k ex tb tabs) (Returns []) Tt
      (· ≤ Bt))
    (hPT : CompleteAtDTBR fs cert 23 L.callee Lin (L.cw (gen ^ (tb + slotCells * s)) (slotArgs j n P k ex tb tabs))
      (Returns []) Pc Bc) :
    CompleteAtLR fs cert 23 L.f Lin (slotArgs j n P k ex tb tabs) (Returns [])
      (fun rd => SlotNode L s (Pc rd) (Tt rd))
      (· ≤ fs L.f + (if j + 1 < n then Bt else fs (tailKey L.f)) + Bc) := by
  -- the rest of the loop
  obtain ⟨Bt', hRest⟩ := completeAtLR_tail (fs := fs) (cert := cert) (g := L.f)
    (last := j + 1 = n) fun h => htail (by omega)
  refine ⟨fs L.f + Bt', fun fp cur hcur => ?_⟩
  -- the callee
  let ks : List Kid := [⟨L.callee, true, L.cw (gen ^ (tb + slotCells * s)) (slotArgs j n P k ex tb tabs), Lin,
    Returns []⟩]
  have hokB : KidsDTBR fs cert 23 ks (fun rd => [Pc rd]) [Bc] := ⟨fun _ => hPT, trivial⟩
  obtain ⟨Nk, Lk, outs, hNB, hoo, hW, hD, -, hKids⟩ :=
    B1.kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) 23 ks (fun rd => [Pc rd]) [Bc] hokB cur
  have hNB' : Nk ≤ Bc := by
    refine hNB.trans ?_
    simp [ks, kidsBoundL]
  obtain ⟨o1, t1, rfl, hl1⟩ := exists_of_length_succ hoo.length
  obtain rfl := List.eq_nil_of_length_eq_zero hl1
  obtain ⟨h1, -⟩ := hoo
  obtain ⟨nt, Lt, hlt, hBdt, hWt, hDt, hRt⟩ := hRest (fp + fs L.f) (cur + Nk) (by omega)
  -- the layout
  refine ⟨Nk + nt, Lk ++ Lt, [], [], ?_, ⟨rfl, rfl⟩, ?_,
    by rw [List.nil_append]; exact disj_append hD hDt hW hWt le_rfl, fun rd hlow hm => ?_⟩
  · show _ ≤ _
    by_cases hlast : j + 1 = n
    · obtain ⟨rfl, rfl⟩ := hlt hlast
      simp only [show ¬ j + 1 < n by omega, ↓reduceIte]
      omega
    · have := hBdt hlast
      simp only [show j + 1 < n by omega, ↓reduceIte]
      omega
  · rw [List.nil_append, within_append]
    exact ⟨hW.mono le_rfl (by omega), hWt.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hm
  obtain ⟨hm1, hLin⟩ := Main.memL_append.mp hm
  obtain ⟨hLk, hmt⟩ := Main.memL_append.mp hm1
  have ht := hRt rd hlow (Main.memL_append.mpr ⟨hmt, hLin⟩)
  obtain ⟨hz3, hz4, hmk⟩ := hmem rd hLin
  -- the block
  set σ := slotσ rd j n P k ex tb tabs s with hσ
  have hev : ∀ e ∈ L.evs σ, e.Holds rd σ := slotσ_holds hex hlow hP hs
    (by rw [← pow_add]; exact hz3) (by rw [← pow_add]; exact hz4)
    (by rw [← pow_add, mul_assoc, ← pow_add]; exact hmk)
  -- the path
  obtain ⟨hpd, hpa, hpad, -⟩ := Main.straight_parts σ _ L.pre_straight
  have hal : allocs σ ((L.pre ++ [L.tail]).flatMap (Main.slEvs σ)) = [] := by
    rw [hpa, show (L.pre ++ [L.tail]).filterMap Main.Stmt.allocSz = [] from rfl]; rfl
  have hg : decide (σ (L.loc 10) ≠ 0) = decide (j + 1 ≠ n) := by
    rw [hσ, slotσ_loc hex]
    exact guard_taken hn hj
  have hcalls : calls ((L.pre ++ [L.tail]).flatMap (Main.slEvs σ)) =
      [⟨L.callee, L.cargs, [], true⟩] ++ [⟨L.f, L.tailArgs, [], decide (j + 1 ≠ n)⟩] := by
    rw [← hg]; exact L.calls_eq σ
  have h := relAtInWT_of_walk_loop (P := coreProgram) (Tt := Tt rd) (Ts := [Pc rd])
    (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    (R := RegionL Lin) (D := RegionL []) (Rt := RegionL Lin) (Dt := RegionL []) (fp := fp)
    (c := cur) (Bt := Bt') (m := nt) (N := Nk) (args := slotArgs j n P k ex tb tabs)
    (Dk := fun i => (fun _ => False) i ∨ B1.outRegion ks [o1] i)
    coreProgram_wf hL.idx (SlotLoop.loop_eq hL) (slotσ_args hL hex) (SlotLoop.walk_eq hL σ) rfl hev hcalls
    (by
      rw [hal, List.sum_nil, Nat.add_zero]
      by_cases hlast : j + 1 = n
      · simpa [hlast] using ht
      · simp only [ne_eq, hlast, not_false_eq_true, decide_true, ↓reduceIte] at ht ⊢
        rw [hσ, slotσ_tailArgs hex]
        exact ht)
    (by rw [hal, hpd, show (L.pre ++ [L.tail]).filterMap Main.Stmt.allocSz = [] from rfl]; rfl)
    (fun q hq => by
      rw [hpad, show (L.pre ++ [L.tail]).filterMap Main.Stmt.addrS = [] from rfl] at hq
      simp at hq)
    rfl ?_ (fun i hi => Or.inl hi) ?_ (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq)
  · rw [hal, List.sum_nil, Nat.zero_add] at h
    obtain ⟨t, ht, ks', rfl, hk'⟩ := h
    refine ⟨_, ht, σ, _, ks', rfl, ?_, ?_⟩
    · rw [hσ, slotσ_loc hex]; rfl
    · rw [← L.calls_eq σ]
      exact hk'
  · rw [hal]
    refine hKids rd σ _ _ _ ?_ hlow hLk ?_ (regionsOk_of fun kd hkd _ i hi => ?_)
    · refine ⟨rfl, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
      · rw [hσ]; exact slotσ_cargs hex
      · rw [(h1 rfl).1]; rfl
    · intro q hq
      simp only [B1.Kid.lins, ks, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      exact hLin q hq
    · simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hkd
      subst hkd
      exact Or.inl (Or.inl hi)
  · intro A hA
    rw [B1.loadAddrs_straight σ _ L.pre_straight,
      show (L.pre ++ [L.tail]).filterMap B1.Stmt.loadS =
        [(L.loc 4, 3), (L.loc 4, 4), (L.loc 4, claimCells)] from rfl] at hA
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hA
    rw [hal]
    have p0 : σ (L.loc 4) = gen ^ (tb + slotCells * s) := slotσ_slot hex
    rcases hA with rfl | rfl | rfl
    · exact ⟨tb + slotCells * s + 3, by rw [p0, limb0_gen_pow_mul], Or.inr (Or.inl (hreg 3 (by decide)))⟩
    · exact ⟨tb + slotCells * s + 4, by rw [p0, limb0_gen_pow_mul], Or.inr (Or.inl (hreg 4 (by decide)))⟩
    · exact ⟨tb + slotCells * s + claimCells, by rw [p0, limb0_gen_pow_mul],
        Or.inr (Or.inl (hreg claimCells (by decide)))⟩

/-- **A loop is complete within its words, placed, its trees exposed**: each iteration's slot marked, its callee
within its bound. -/
theorem slot_completeAtTBR {L : SlotLoop} {fn : Fn} (hL : L.Is fn) {Bc : ℕ → ℕ} {Lin : Layout} {n P k tb : ℕ}
    {ex : List E} {tabs : E} {slot : ℕ → ℕ} {Ps : Reader → ℕ → Tree → Prop} (hex : ex.length = L.extra)
    (hn : n < 2 ^ 34) (hP : slotCells * P ≤ 2 ^ 23) (hs : ∀ j < n, slot j < P)
    (hmem : ∀ j < n, ∀ rd, MemL rd Lin → LoadHolds rd (gen ^ (tb + slotCells * slot j)) 3 0 ∧
      LoadHolds rd (gen ^ (tb + slotCells * slot j)) 4 0 ∧
      LoadHolds rd (gen ^ (tb + slotCells * slot j)) claimCells (markE * gen ^ (k + j)))
    (hreg : ∀ j < n, ∀ i < slotCells, RegionL Lin (tb + slotCells * slot j + i))
    (hPT : ∀ j < n, CompleteAtDTBR fs cert 23 L.callee Lin
      (L.cw (gen ^ (tb + slotCells * slot j)) (slotArgs j n P k ex tb tabs)) (Returns []) (fun rd => Ps rd j)
      (Bc j)) :
    ∀ j < n, CompleteAtDTBR fs cert 23 L.f Lin (slotArgs j n P k ex tb tabs)
      (Returns []) (fun rd => SlotFrom L slot (Ps rd) (n - j) j) (loopChainB fs L.f Bc (n - j - 1) j) :=
  loopChain_complete fs cert (argsOf := fun j => slotArgs j n P k ex tb tabs)
    (T := fun t j rd => SlotFrom L slot (Ps rd) t j)
    fun _ j _ hj htail => (slot_stepAtTBR fs cert hL hex hn (by omega) hP (hs j (by omega)) (hmem j (by omega))
      (hreg j (by omega)) htail (hPT j (by omega))).mono (fun _ h => h) fun _ _ ht => ht

/-- **A loop's words bound**: `loopChainB` over its `n` iterations, iteration `j` within its frame and the callee's
bound `Bc j`. -/
def SlotLoop.B (L : SlotLoop) (Bc : ℕ → ℕ) (n : ℕ) : ℕ := loopChainB fs L.f Bc (n - 1) 0

/-- **A loop's words**: its last call's phantom, each iteration's frame and the callee's bound `Bc j`. -/
theorem SlotLoop.B_le (L : SlotLoop) (Bc : ℕ → ℕ) {n : ℕ} (hn : n ≠ 0) :
    L.B fs Bc n ≤ fs (tailKey L.f) + n * fs L.f + ∑ j ∈ Finset.range n, Bc j := by
  have h := loopChain_le fs L.f Bc (n - 1) 0
  rw [show n - 1 + 1 = n by omega] at h
  simp only [Nat.zero_add] at h
  unfold SlotLoop.B
  omega

/-! ## The entries -/

variable {fs cert}

/-- **A valid tree of `SlotFrom` pops each iteration's slot, then its callee's entries, in order**, the callee's
trees popping `pc` stream by stream. -/
theorem slotFrom_popsS {L : SlotLoop} {fn : Fn} (hL : L.Is fn) {rd : Reader} {slot : ℕ → ℕ}
    {Ps : ℕ → Tree → Prop} {pc : ℕ → List Pop} {n : ℕ}
    (hpc : ∀ j < n, ∀ t, Ps j t → SameStreams (t.pops coreProgram rd) (pc j))
    {rest : List E} (h34 : n < 2 ^ 34) (hn : rest.getD 0 0 = gen ^ n) :
    ∀ m j (t : Tree) (rets : List E), j + m = n → t.Valid coreProgram rd (gen ^ j :: rest) rets →
      SlotFrom L slot Ps m j t → SameStreams (t.pops coreProgram rd)
        ((List.range' j m).flatMap fun i => (L.hint, [gen ^ (slotCells * slot i)]) :: pc i) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; exact h.elim
  | succ m ih =>
  intro j t rets hjm hv hT
  obtain ⟨σ, bufs, ks, rfl, hoff, hK⟩ := hT
  obtain ⟨fn0, hf0, hp0, hb⟩ := valid_holds hv
  rw [hL.idx] at hf0
  obtain rfl := Option.some.inj hf0
  obtain ⟨fn', hf', -, es', vs, hw, -, -, hkv⟩ := hv
  rw [hL.idx] at hf'
  obtain rfl := Option.some.inj hf'
  rw [SlotLoop.walk_eq hL σ] at hw
  cases hw
  rw [L.calls_eq σ] at hkv
  -- the valuation
  have hpar : ((List.range L.np).map V.n).map σ = gen ^ j :: rest := by rw [← hL.params]; exact hp0
  have pr : ∀ i (hi : i < L.np), σ (.n i) = (gen ^ j :: rest).getD i 0 := by
    intro i hi
    rw [← hpar, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  have h0 : σ (.n 0) = gen ^ j := pr 0 (by show 0 < L.extra + 6; omega)
  have h1 : σ (.n 1) = gen ^ n := (pr 1 (by show 1 < L.extra + 6; omega)).trans hn
  rw [hL.body, holdsList_append] at hb
  have hchk := hL.chk
  simp only [SlotLoop.chk, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hflat, hg4⟩, hg1⟩, ha2⟩ := hchk
  obtain ⟨hall, -⟩ := holdsList_flat _ hflat _ _ hb
  have hat := atoms_of_flat hall
  have hnext : σ (L.loc 12) = gen ^ (j + 1) := by rw [genMul_sound hg4 hat, h0, pow_succ]
  have hguard : σ (L.loc 10) = gen ^ (j + 1) + gen ^ n := by
    rw [add_sound ha2 hat, genMul_sound hg1 hat, h0, h1, pow_succ]
  -- the callees
  obtain ⟨kc, kt, rfl⟩ : ∃ kc kt, ks = [kc, kt] := by
    have := kidsValid_len hkv
    simp only [SlotLoop.callList, List.length_cons, List.length_nil] at this
    match ks, this with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  obtain ⟨-, -, -, hvt, -⟩ := hkv
  obtain ⟨hTc, hTt, -⟩ := hK
  have pc' := hpc j (by omega) kc (hTc rfl)
  have pt : SameStreams (kt.pops coreProgram rd)
      ((List.range' (j + 1) m).flatMap fun i => (L.hint, [gen ^ (slotCells * slot i)]) :: pc i) := by
    by_cases h0' : σ (L.loc 10) = 0
    · have hjm' : j + 1 = n := by
        rw [hguard] at h0'
        exact Digest.gen_pow_inj' (by omega) h34 (e_add_eq_zero_iff.mp h0')
      rw [show m = 0 by omega, List.range'_zero, List.flatMap_nil]
      have : (decide (σ (L.loc 10) ≠ 0)) = false := by simpa using h0'
      simp only [this, Bool.false_eq_true, ↓reduceIte] at hvt
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hvt
      exact SameStreams.refl _
    · have ht : (decide (σ (L.loc 10) ≠ 0)) = true := by simpa using h0'
      simp only [ht, ↓reduceIte] at hvt
      have hrest : (List.range (L.extra + 5)).map (fun i ↦ σ (.n (i + 1))) = rest := by
        rw [show L.np = L.extra + 5 + 1 from rfl, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map,
          List.map_map, List.cons.injEq] at hpar
        rw [← hpar.2]
        rfl
      rw [SlotLoop.tailArgs, show L.np - 1 = L.extra + 5 from rfl, List.map_cons, List.map_map, hnext,
        show (σ ∘ fun i ↦ V.n (i + 1)) = fun i ↦ σ (.n (i + 1)) from rfl, hrest] at hvt
      exact ih (j + 1) kt [] (by omega) hvt (hTt ht)
  rw [Tree.pops_node hL.idx (SlotLoop.walk_eq hL σ), SlotLoop.evs, splice_straight _ L.pre_straight,
    show (L.pre ++ [L.tail]).filterMap Stmt.popS = [some (L.hint, .stack [L.loc 0]), none, none] from rfl]
  simp only [spliceS, Tree.popsKids, List.headD_cons, List.tail_cons, Dest.words, List.map_cons, List.map_nil,
    List.append_nil, hoff]
  rw [List.range'_succ, List.flatMap_cons, List.cons_append]
  exact (SameStreams.refl [_]).append (pc'.append pt)

/-- **A valid tree of `SlotFrom` is exact** when its callee's trees are. -/
theorem slotFrom_every {L : SlotLoop} {fn : Fn} (hL : L.Is fn) {rd : Reader} {slot : ℕ → ℕ}
    {Ps : ℕ → Tree → Prop} (hPc : ∀ j t, Ps j t → t.Every (ExactAt coreProgram rd)) :
    ∀ m j (t : Tree) (args rets : List E), t.Valid coreProgram rd args rets →
      SlotFrom L slot Ps m j t → t.Every (ExactAt coreProgram rd) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; exact h.elim
  | succ m ih =>
    intro j t args rets hv hT
    obtain ⟨σ, bufs, ks, rfl, -, hK⟩ := hT
    have hv' := hv
    obtain ⟨fn', hf', -, es', vs, hw, -, -, hkv⟩ := hv'
    rw [hL.idx] at hf'
    obtain rfl := Option.some.inj hf'
    rw [SlotLoop.walk_eq hL σ] at hw
    cases hw
    rw [L.calls_eq σ] at hkv
    refine Tree.every_node.mpr ⟨exactAt_of_body hL.idx hL.pinned hv rd, everyKids_of_kidsT hkv
      (by simp [SlotLoop.callList]) hK fun cl T hm _ t hn htv hT => ?_⟩
    simp only [SlotLoop.callList, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hPc j t hT
    · exact ih (j + 1) t _ _ htv hT

end
end LeanVM.Guest.B1.Main
