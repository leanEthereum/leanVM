/-
  LeanVM.Guest.B1.Da.CellLAt

  A blob's cell loop `da_verify_blob_loop0` placed by trees whose cell checks hold the honest symbols, so that it pops
  them: iteration by iteration, within its static bound.

  `da_verify` checks Benedikt Wagner's LeanDA witnesses (`Da.MatrixWitness.Opens`), as ported here.
-/

module

public import LeanVM.Guest.B1.Da.DvHonest
public import LeanVM.Guest.B1.Da.LoopsComplete
public import LeanVM.Guest.B1.Da.WeightsAt
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.da_verify_blob_loop0
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Da.CellPops
import LeanVM.Guest.B1.Da.AtTB
import LeanVM.Guest.Data.ValNames.da_verify_cell
public import LeanVM.Guest.B1.Da.VecCChk
public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.B1.Common.MutePops
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Budget.Kids
public import LeanVM.Core.Memory.SizeTotal
import LeanVM.Guest.B1.Main.NodeHonestAt
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.B1.Da.BlobChk
import LeanVM.Guest.B1.Da.Help
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Core.Value.FieldBits
import Mathlib.Data.List.GetD
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# A blob's cell loop, popping its cells' symbols

Blob `i`'s region at `g^bb` (`regionCells syms z i`); the weights at `g^bw` (`wtsCells q`), column `h`'s expansion at
`g^(q h)` (`colRun z h`), its weights at `g^(q h + 128)`.

* `cellLNH`, `cellLFrom`: the loop's iterations of honest shape, cell `k`'s tree of `Tc k`;
* `cellL_stepLF`, `cellL_completeAtTB`: the loop from its first iteration within its static bound, its cells holding
  `syms i k`;
* `cellL_pops`: such a loop pops its cells' symbols in order.
-/

/-!
# The cell check, placed

* `PlacedF`, `PlacedLF`: placed at every frame pointer (a loop from an iteration on), no words of its own;
  `PlacedF.toDTB`: within the bound every valid tree of it meets; `placedLF_tail`: the rest of a loop.
* `cellNH syms`: a cell check's node holding `syms`; `cell_placedF`, `cellNH_pops`.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- `da_verify_cell`'s block. -/
noncomputable def cellPre : List Stmt := (Fn.body fn% «da_verify_cell»).dropLast

/-- **Its shape**: the block then `ret`, flat, no dispatch nor `ite`, no `frameAddr`, `HeapBuf` nor call, loading the
weights `0 … 127` through `.n 0`. -/
noncomputable def cellPOk : Bool :=
  stmtsEqb (Fn.body fn% «da_verify_cell») (cellPre ⧺ [.ret [.n (val% «da_verify_cell» "s6#0"), .n (val% «da_verify_cell» "s6#0[1]"), .n (val% «da_verify_cell» "s6#0[2]"), .n (val% «da_verify_cell» "s")]]) &&
  cellPre.all Core.Stmt.flat && cellPre.all noDispatch && cellPre.all notIteB &&
  decide (cellPre.filterMap Main.Stmt.addrS = []) && decide (cellPre.filterMap Main.Stmt.allocSz = []) &&
  decide (cellPre.filterMap Main.Stmt.callS = []) &&
  decide (cellPre.filterMap Stmt.loadS = (List.range 128).map fun i => (V.n (val% «da_verify_cell» "lvals"), i))

theorem cellp_ok : cellPOk = true := by decide +kernel

end
end LeanVM.Guest.B1.Da

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd
open LeanVM.Guest.Budget (NodeHonest)
open LeanVM.Guest.B1 (CompleteAtDTB Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append iterK)

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-! ## Placed without words of its own -/

/-- **`f` placed at every frame pointer, no words of its own**, by a tree of `T`. -/
def PlacedF (k : ℕ) (f : FnId) (Lin : Layout) (args rets : List E) (T : Tree → Prop) : Prop :=
  ∀ fp, ∃ n, ∀ rd, LowDef k rd → MemL rd Lin →
    RelAtInT coreProgram fs cert rd (RegionL Lin) (RegionL []) fp n f args rets T

/-- **A loop helper placed from an iteration on, no words of its own**: its frames, `B` words, at any `fp`, the rest of
its subtree at any `c` past them. -/
def PlacedLF (k : ℕ) (f : FnId) (Lin : Layout) (args : List E) (T : Tree → Prop) : Prop :=
  ∃ B, ∀ fp c, fp + B ≤ c → ∃ n, ∀ rd, LowDef k rd → MemL rd Lin →
    RelAtInCT coreProgram fs cert rd (RegionL Lin) (RegionL []) fp c B n f args [] T

variable {fs cert}

theorem PlacedLF.toF {k : ℕ} {f : FnId} {Lin : Layout} {args : List E} {T : Tree → Prop}
    (h : PlacedLF fs cert k f Lin args T) : PlacedF fs cert k f Lin args [] T := fun fp =>
  let ⟨B, hB⟩ := h
  let ⟨n, hn⟩ := hB fp (fp + B) le_rfl
  ⟨B + n, fun rd hl hm => (hn rd hl hm).relAtInT⟩

/-- **Within the bound every valid tree meets.** -/
theorem PlacedF.toDTB {k : ℕ} {f : FnId} {Lin : Layout} {args rets : List E} {T : Tree → Prop} {B : ℕ}
    (h : PlacedF fs cert k f Lin args rets T)
    (hB : ∀ (rd : Reader) (t : Tree) (rets' : List E), t.name = f → t.Valid coreProgram rd args rets' →
      t.BufsOk coreProgram → t.total fs ≤ B) :
    CompleteAtDTB fs cert k f Lin args (Returns rets) T B := by
  intro fp
  classical
  obtain ⟨n, hn⟩ := h fp
  by_cases hex : ∃ rd, LowDef k rd ∧ MemL rd Lin
  · obtain ⟨rd1, hl1, hL1⟩ := hex
    obtain ⟨t, ⟨hnm, hv, hb, -, ht, -⟩, -⟩ := hn rd1 hl1 hL1
    exact ⟨n, [], rets, [], ht ▸ hB rd1 t rets hnm hv hb, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
      fun rd hl hL => hn rd hl (by simpa using hL)⟩
  · exact ⟨0, [], rets, [], Nat.zero_le _, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
      fun rd hl hL => absurd ⟨rd, hl, by simpa using hL⟩ hex⟩

/-- **The rest of a loop**: the next iteration's `PlacedLF`, or after the last a phantom of one frame. -/
theorem placedLF_tail {k : ℕ} {f g : FnId} {Lin : Layout} {args : List E} {T : Tree → Prop} {last : Prop}
    [Decidable last] (h : ¬ last → PlacedLF fs cert k f Lin args T) :
    ∃ Bt, ∀ fp c, fp + Bt ≤ c → ∃ nt, (last → Bt = fs (tailKey g) ∧ nt = 0) ∧ ∀ rd, LowDef k rd → MemL rd Lin →
      if decide (¬ last) = true then
        RelAtInCT coreProgram fs cert rd (RegionL Lin) (RegionL []) fp c Bt nt f args [] T
      else Bt = fs (tailKey g) ∧ nt = 0 := by
  by_cases hl : last
  · exact ⟨fs (tailKey g), fun _ _ _ => ⟨0, fun _ => ⟨rfl, rfl⟩, fun _ _ _ => by simp [hl]⟩⟩
  · obtain ⟨B, hB⟩ := h hl
    refine ⟨B, fun fp c hc => ?_⟩
    obtain ⟨nt, hR⟩ := hB fp c hc
    refine ⟨nt, fun h' => absurd h' hl, fun rd hlw hm => ?_⟩
    simp only [hl, not_false_eq_true, decide_true, ↓reduceIte]
    exact hR rd hlw hm

/-! ## The cell check -/

/-- The symbols a cell check's valuation holds. -/
def cellQ (syms : List E) (σ : Val) : Prop := ∀ j < 128, σ (.n (j + 1)) = syms.getD j 0

/-- **A cell check's node holding `syms`.** -/
def cellNH (syms : List E) (t : Tree) : Prop := ∃ σ ks, t = .node fn_idx% «da_verify_cell» σ [] ks ∧ cellQ syms σ

/-- **A cell check holding `syms` pops them.** -/
theorem cellNH_pops {syms : List E} (hsl : syms.length = 128) {t : Tree} (ht : cellNH syms t) {rd : Reader}
    {args rets : List E} (hv : t.Valid coreProgram rd args rets) :
    t.pops coreProgram rd = [("da_symbols", syms)] := by
  obtain ⟨σ, ks, rfl, hq⟩ := ht
  rw [cell_pops hv, cellPop]
  refine congrArg (fun l => [(("da_symbols" : String), l)]) (List.ext_getElem (by simp [hsl]) fun j h1 h2 => ?_)
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  rw [hq j h1, List.getD_eq_getElem _ _ (by omega)]

/-- **The cell check placed on its completing valuation**: its weights `ws` at `g^b`, which `Lin` holds. -/
theorem cell_placedF {Lin : Layout} {b : ℕ} (syms : List E) (ws : List E) (hsl : syms.length = 128)
    (hst : ∀ c ∈ syms, c.limb 2 = 0) (hwl : ws.length = 128)
    (hreads : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ b) ws)
    (hreg : ∀ e < 128, RegionL Lin (b + e)) :
    PlacedF fs cert 16 fn_idx% «da_verify_cell» Lin [gen ^ b] (cellRets syms ws) (cellNH syms) := by
  have hok := cellp_ok
  unfold cellPOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hbe, hflat⟩, hnd⟩, hni⟩, haddr⟩, halloc⟩, hcall⟩, hloads⟩ := hok
  have hb := stmtsEqb_sound hbe
  intro fp
  refine ⟨fs fn_idx% «da_verify_cell», fun rd _ hm => ?_⟩
  obtain ⟨σ, e0, hsym, hh⟩ := da_verify_cell_complete_vals rd (gen ^ b) syms ws hsl hst hwl (hreads rd hm)
  have hdo : ∀ s ∈ cellPre, B1.DispOk σ s := fun s hs => by
    have := List.all_eq_true.mp hnd s hs
    cases s with
    | dispatch => simp [noDispatch] at this
    | _ => trivial
  have hf := find_da_verify_cell
  have hpar := da_verify_cell_params
  have hmem : fn% «da_verify_cell» ∈ coreProgram := List.mem_of_find?_eq_some hf
  have hh1 := hh fun _ _ _ => True
  generalize fn% «da_verify_cell» = F at hf hpar hmem hh1 hb
  have hw := B1.walk_flat σ [.n (val% «da_verify_cell» "s6#0"), .n (val% «da_verify_cell» "s6#0[1]"), .n (val% «da_verify_cell» "s6#0[2]"), .n (val% «da_verify_cell» "s")] cellPre hflat hdo
  rw [← hb] at hw
  have hsat := walk_sat (P := coreProgram) _ (coreProgram_wf _ hmem) hh1
  rw [hw] at hsat
  obtain ⟨i1, i2, i3, i4, i5⟩ := B1.flat_parts σ cellPre hflat
  have hal : allocs σ (cellPre.flatMap (B1.flEvs σ)) = [] := by rw [i2, halloc]; rfl
  have hcs : calls (cellPre.flatMap (B1.flEvs σ)) = [] := by
    rw [i4, show cellPre.filterMap (Stmt.callSF σ) = [] by
      rw [← hcall]
      refine List.filterMap_congr fun s hs => ?_
      have := List.all_eq_true.mp hnd s hs
      cases s with
      | dispatch => simp [noDispatch] at this
      | _ => rfl]
    rfl
  have hrel := relAtInWT_of_walk (P := coreProgram) (fs := fs)
    (cert := cert) (σ := σ) (rd := rd) (R := RegionL Lin) (D := RegionL []) (Dk := fun _ => False) (N := 0)
    (fp := fp) (args := [gen ^ b]) (rets := cellRets syms ws) coreProgram_wf hf (Or.inr hcs)
    (by rw [hpar]; simp [e0]) hw hsat.2 (fun e he => (hsat.1 e he).1)
    (by rw [hal, i1, halloc]; rfl) (by rw [i3, haddr]; simp) [] (by rw [hcs, hal]; exact ⟨rfl, fun _ h => h⟩)
    (fun A hA => ?_) (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq)
  · obtain ⟨t, ⟨hn', hv', hb', hp', htt, hl', hd'⟩, ks, he, -⟩ := hrel
    rw [hal] at he
    exact ⟨t, ⟨hn', hv', hb', hp', by rw [htt, hal, List.sum_nil, Nat.add_zero, Nat.add_zero], hl', hd'⟩,
      σ, ks, he, hsym⟩
  · rw [i5] at hA
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA
    have hq' := B1.filterMap_of_loadsEv hni hq
    rw [hloads] at hq'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq'
    have he' := List.mem_range.mp he
    exact ⟨b + e, by rw [e0, limb0_gen_pow_mul], Or.inr (Or.inl (hreg e he'))⟩

end
end LeanVM.Guest.B1.Da

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd
open LeanVM.Guest.Budget (NodeHonest)
open LeanVM.Guest.B1 (CompleteAtDTB Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append iterK)

@[expose] public section

/-- The weights' pointers: column `h`'s weights at `g^(q h + 128)`. -/
def wtsCells (q : ℕ → ℕ) : List E := (List.range 128).map fun h => gen ^ (q h + 128)

theorem length_wtsCells (q : ℕ → ℕ) : (wtsCells q).length = 128 := by simp [wtsCells]

theorem gen_pow_add_ne {a b : ℕ} (ha : a < 2 ^ 34) (hb : b < 2 ^ 34) :
    decide (gen ^ a + gen ^ b ≠ 0) = decide (a ≠ b) :=
  decide_eq_decide.mpr ⟨fun h he => h (by rw [he]; exact e_add_eq_zero_iff.mpr rfl),
    fun h he => h (gen_pow_inj' ha hb (e_add_eq_zero_iff.mp he))⟩

/-- `da_verify_blob_loop0`'s statements before its `ret`. -/
def cellLP : List Stmt := cellLPre ⧺ [.callIf (.n (val% «da_verify_blob_loop0» "s7#3")) fn_idx% «da_verify_blob_loop0» [.n (val% «da_verify_blob_loop0» "s7#5"), .n (val% «da_verify_blob_loop0» "weights"), .n (val% «da_verify_blob_loop0» "base")]]

theorem cellL_body_split : Fn.body (fn% «da_verify_blob_loop0») = cellLP ⧺ [.ret []] := by
  rw [dv_loops_body.2.2, cellLBody, cellLP, List.append_assoc]
  rfl

theorem cellLP_straight : cellLP.all Main.Stmt.straight = true := rfl

theorem cellL_loop : coreProgram.loop fn_idx% «da_verify_blob_loop0» = true := by
  rw [Program.loop_of_find? c_idx]; decide +kernel

/-- An iteration's calls: the cell check, then the tail call, taken unless `k + 1 = 128`. -/
def cellLCalls (k : ℕ) : List Call :=
  [⟨fn_idx% «da_verify_cell», [.n (val% «da_verify_blob_loop0» "d0~4")], [.n (val% «da_verify_blob_loop0» "d0"), .n (val% «da_verify_blob_loop0» "d1"), .n (val% «da_verify_blob_loop0» "d2"), .n (val% «da_verify_blob_loop0» "s")], true⟩] ++
    [⟨fn_idx% «da_verify_blob_loop0», [.n (val% «da_verify_blob_loop0» "s7#5"), .n (val% «da_verify_blob_loop0» "weights"), .n (val% «da_verify_blob_loop0» "base")], [], decide (k + 1 ≠ 128)⟩]

/-- **An iteration's honest shape**: at the counter `g^k`, its cell check by a tree of `Tc`, its tail call by a tree
of `Tt`. -/
def cellLNH (k : ℕ) (Tc Tt : Tree → Prop) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «da_verify_blob_loop0» (fun σ => σ (.n (val% «da_verify_blob_loop0» "xb")) = gen ^ k) (fun _ => cellLCalls k)
    (fun _ => []) [Tc, Tt]

/-- **`t` iterations from `k`**, the cell check of iteration `j` by a tree of `Tc j`. -/
def cellLFrom (Tc : ℕ → Tree → Prop) : ℕ → ℕ → Tree → Prop
  | 0, _ => fun _ => False
  | t + 1, k => cellLNH k (Tc k) (cellLFrom Tc t (k + 1))

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **One iteration of the cell loop, placed, its cell check holding the cell's symbols**: blob `i`'s cell `k`. -/
theorem cellL_stepLF {i k bb bw : ℕ} {q : ℕ → ℕ} {syms : ℕ → ℕ → List E} {z : E} {Lin : Layout} (hk : k < 128)
    (hsl : (syms i k).length = 128) (hst : ∀ c ∈ syms i k, c.limb 2 = 0) (hBm : (bb, regionCells syms z i) ∈ Lin)
    (hWm : (bw, wtsCells q) ∈ Lin) (hCm : (q k, colRun z k) ∈ Lin) {Tt : Tree → Prop}
    (htail : k + 1 < 128 → PlacedLF fs cert 16 fn_idx% «da_verify_blob_loop0» Lin [gen ^ (k + 1), gen ^ bw, gen ^ bb] Tt) :
    PlacedLF fs cert 16 fn_idx% «da_verify_blob_loop0» Lin [gen ^ k, gen ^ bw, gen ^ bb]
      (cellLNH k (cellNH (syms i k)) Tt) := by
  obtain ⟨Bt', hRest⟩ := placedLF_tail (fs := fs) (cert := cert) (g := fn_idx% «da_verify_blob_loop0»)
    (last := k + 1 = 128) fun h' => htail (by omega)
  have hcell := cell_placedF (fs := fs) (cert := cert) (Lin := Lin) (b := q k + 128) (syms i k) (colWs z k) hsl hst
    (by simp [colWs]) (fun rd hm => colRun_reads hm z k hCm)
    (fun e he => by
      have := regionL_of_mem hCm (k := 128 + e) (by rw [length_colRun]; omega)
      rwa [← Nat.add_assoc] at this)
  refine ⟨fs fn_idx% «da_verify_blob_loop0» + Bt', fun fp cur hcur => ?_⟩
  obtain ⟨nc, hRc⟩ := hcell cur
  obtain ⟨nt, hlt, hRt⟩ := hRest (fp + fs fn_idx% «da_verify_blob_loop0») (cur + nc) (by omega)
  refine ⟨nc + nt, fun rd hlow hm => ?_⟩
  have hc := hRc rd hlow hm
  have ht := hRt rd hlow hm
  have hB := reads_of_memL hm hBm
  have hW := reads_of_memL hm hWm
  have hreg : ∀ {j : ℕ} {v : E}, j < guest_const% DA_REGION → (regionCells syms z i).getD j 0 = v → LoadHolds rd (gen ^ bb) j v :=
    fun hj hv => loadHolds_of_reads hB (by rw [length_regionCells]; exact hj) hv
  have h0 : LoadHolds rd (gen ^ bw * gen ^ k) 0 (gen ^ (q k + 128)) := by
    rw [loadHolds_mul_gen_pow]
    exact loadHolds_of_reads hW (by rw [length_wtsCells]; omega) (by
      simp [wtsCells, List.getD_eq_getElem?_getD, hk])
  have h2 : LoadHolds rd (gen ^ bb * gen ^ k) (guest_const% DA_SUM) (runSum syms z i k) := by
    rw [loadHolds_mul_gen_pow]
    exact hreg (by omega) (by rw [show k + guest_const% DA_SUM = guest_const% DA_SUM + k by omega, regionCells_sum (by omega)])
  have h3 : LoadHolds rd (gen ^ bb * gen ^ k) (guest_const% DA_SUM + 1) (runSum syms z i k + cellDot syms z i k) := by
    rw [loadHolds_mul_gen_pow]
    exact hreg (by omega) (by rw [show k + (guest_const% DA_SUM + 1) = guest_const% DA_SUM + (k + 1) by omega, regionCells_sum (by omega), runSum_succ])
  have h4 : ∀ j < 3, LoadHolds rd (gen ^ bb * (gen ^ k * gen ^ k * gen ^ k)) j
      ((digestCells1 (cellD syms i k)).getD j 0) := fun j hj => by
    rw [← pow_add, ← pow_add, loadHolds_mul_gen_pow]
    exact hreg (by omega) (by rw [show k + k + k + j = 3 * k + j by ring, regionCells_leaf hk hj])
  rw [cellRets_eq] at hc
  -- the path
  set σ := Val.ofArgs [gen ^ k, gen ^ bw, gen ^ bb, gen ^ bw * gen ^ k, gen ^ (q k + 128),
    (digestCells1 (cellD syms i k)).getD 0 0, (digestCells1 (cellD syms i k)).getD 1 0,
    (digestCells1 (cellD syms i k)).getD 2 0, cellDot syms z i k,
    gen ^ bb * gen ^ k, runSum syms z i k, runSum syms z i k + cellDot syms z i k, gen ^ k * gen ^ k,
    gen ^ k * gen ^ k * gen ^ k, gen ^ bb * (gen ^ k * gen ^ k * gen ^ k), word 2 0, gen ^ k * word 2 0,
    word 325 0, gen ^ k * word 2 0 + word 325 0, word 2 0, gen ^ k * word 2 0] with hσ
  have hw' := Main.walk_straight σ [] cellLP cellLP_straight
  rw [← cellL_body_split] at hw'
  obtain ⟨hpd, hpa, hpad, hpc⟩ := Main.straight_parts σ _ cellLP_straight
  have h16 : σ (.n (val% «da_verify_blob_loop0» "s7#3")) = gen ^ (k + 1) + gen ^ 128 := by
    show gen ^ k * word 2 0 + word 325 0 = _
    rw [word_gen, gen_pow_mul_gen, word_g128]
  have htk : decide (σ (.n (val% «da_verify_blob_loop0» "s7#3")) ≠ 0) = decide (k + 1 ≠ 128) := by
    rw [h16]; exact gen_pow_add_ne (by omega) (by norm_num)
  have hcalls : calls (cellLP.flatMap (Main.slEvs σ)) = cellLCalls k := by
    rw [hpc, show cellLP.filterMap Main.Stmt.callS =
      [(none, fn_idx% «da_verify_cell», [.n (val% «da_verify_blob_loop0» "d0~4")], [.n (val% «da_verify_blob_loop0» "d0"), .n (val% «da_verify_blob_loop0» "d1"), .n (val% «da_verify_blob_loop0» "d2"), .n (val% «da_verify_blob_loop0» "s")]),
        (some (.n (val% «da_verify_blob_loop0» "s7#3")), fn_idx% «da_verify_blob_loop0», [.n (val% «da_verify_blob_loop0» "s7#5"), .n (val% «da_verify_blob_loop0» "weights"), .n (val% «da_verify_blob_loop0» "base")], [])] from rfl]
    simp only [List.map_cons, List.map_nil, Main.mkCall, htk, cellLCalls, List.cons_append, List.nil_append]
  have hal : allocs σ (cellLP.flatMap (Main.slEvs σ)) = [] := by
    rw [hpa, show cellLP.filterMap Main.Stmt.allocSz = [] from rfl]; rfl
  have hev : ∀ e ∈ cellLP.flatMap (Main.slEvs σ), e.Holds rd σ := by
    refine slEvs_holds fun s hs => ?_
    simp only [cellLP, cellLPre, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    all_goals simp only [SlOk, Atom.Holds, hσ, ofArgs_n, List.getD_cons_succ, List.getD_cons_zero]
    exacts [h0, h2, h3, h4 0 (by omega), h4 1 (by omega), h4 2 (by omega),
      by rw [word_gen, gen_pow_mul_gen, word_g128]; exact gen_pow_add_isInK _ _]
  have hargs : [V.n (val% «da_verify_blob_loop0» "s7#5"), .n (val% «da_verify_blob_loop0» "weights"), .n (val% «da_verify_blob_loop0» "base")].map σ = [gen ^ (k + 1), gen ^ bw, gen ^ bb] := by
    show [gen ^ k * word 2 0, gen ^ bw, gen ^ bb] = _
    rw [word_gen, gen_pow_mul_gen]
  have hpar : (fn% «da_verify_blob_loop0»).params = [.n (val% «da_verify_blob_loop0» "xb"), .n (val% «da_verify_blob_loop0» "weights"), .n (val% «da_verify_blob_loop0» "base")] :=
    dv_loops_shape.2.2
  have hreg' : ∀ {j : ℕ}, j < guest_const% DA_REGION → RegionL Lin (bb + j) := fun hj =>
    regionL_of_mem hBm (by rw [length_regionCells]; exact hj)
  have hrel := relAtInWT_of_walk_loop (P := coreProgram) (Ts := [cellNH (syms i k)]) (Tt := Tt) (fs := fs)
    (cert := cert) (σ := σ) (rd := rd) (R := RegionL Lin) (D := RegionL []) (Dk := fun _ => False)
    (Rt := RegionL Lin) (Dt := RegionL []) (fp := fp) (c := cur) (Bt := Bt') (m := nt) (N := nc)
    (args := [gen ^ k, gen ^ bw, gen ^ bb]) coreProgram_wf c_idx cellL_loop
    (by rw [hpar]; rfl) hw' rfl hev (by rw [hcalls]; rfl)
    (by
      rw [hal, List.sum_nil, Nat.add_zero]
      by_cases hlast : k + 1 = 128
      · simpa [hlast] using ht
      · simp only [ne_eq, hlast, not_false_eq_true, decide_true, ↓reduceIte, List.map_nil, Nat.add_zero] at ht ⊢
        rw [hargs]; exact ht)
    (by rw [hal, hpd, show cellLP.filterMap Main.Stmt.allocSz = [] from rfl]; rfl)
    (fun q hq => by
      rw [hpad, show cellLP.filterMap Main.Stmt.addrS = [] from rfl] at hq
      simp at hq)
    rfl
    (by
      rw [hal]
      refine ⟨nc, 0, RegionL Lin, fun _ => False, rfl, fun j hj => Or.inl (Or.inl hj), ?_,
        ⟨rfl, fun j hj => hj.elim⟩⟩
      simp only [ite_true, List.sum_nil, Nat.add_zero]
      exact relAtInT_dmono hc fun _ h => h.elim)
    (fun j hj => Or.inl hj)
    (fun A hA => by
      rw [B1.loadAddrs_straight σ _ cellLP_straight,
        show cellLP.filterMap B1.Stmt.loadS = [(.n (val% «da_verify_blob_loop0» "d0~3"), 0), (.n (val% «da_verify_blob_loop0» "chain"), guest_const% DA_SUM), (.n (val% «da_verify_blob_loop0» "chain"), guest_const% DA_SUM + 1), (.n (val% «da_verify_blob_loop0» "leaf"), 0), (.n (val% «da_verify_blob_loop0» "leaf"), 1), (.n (val% «da_verify_blob_loop0» "leaf"), 2)]
          from rfl] at hA
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨bw + k, ?_, Or.inr (Or.inl (regionL_of_mem hWm (by rw [length_wtsCells]; omega)))⟩
        show (gen ^ bw * gen ^ k).limb 0 * addressOfIndex 0 = _
        rw [← pow_add, limb0_gen_pow_mul, Nat.add_zero]
      · refine ⟨bb + (k + guest_const% DA_SUM), ?_, Or.inr (Or.inl (hreg' (by omega)))⟩
        show (gen ^ bb * gen ^ k).limb 0 * addressOfIndex (guest_const% DA_SUM) = _
        rw [← pow_add, limb0_gen_pow_mul]; ring_nf
      · refine ⟨bb + (k + (guest_const% DA_SUM + 1)), ?_, Or.inr (Or.inl (hreg' (by omega)))⟩
        show (gen ^ bb * gen ^ k).limb 0 * addressOfIndex (guest_const% DA_SUM + 1) = _
        rw [← pow_add, limb0_gen_pow_mul]; ring_nf
      · refine ⟨bb + 3 * k, ?_, Or.inr (Or.inl (hreg' (by omega)))⟩
        show (gen ^ bb * (gen ^ k * gen ^ k * gen ^ k)).limb 0 * addressOfIndex 0 = _
        rw [← pow_add, ← pow_add, ← pow_add, limb0_gen_pow_mul]; ring_nf
      · refine ⟨bb + (3 * k + 1), ?_, Or.inr (Or.inl (hreg' (by omega)))⟩
        show (gen ^ bb * (gen ^ k * gen ^ k * gen ^ k)).limb 0 * addressOfIndex 1 = _
        rw [← pow_add, ← pow_add, ← pow_add, limb0_gen_pow_mul]; ring_nf
      · refine ⟨bb + (3 * k + 2), ?_, Or.inr (Or.inl (hreg' (by omega)))⟩
        show (gen ^ bb * (gen ^ k * gen ^ k * gen ^ k)).limb 0 * addressOfIndex 2 = _
        rw [← pow_add, ← pow_add, ← pow_add, limb0_gen_pow_mul]; ring_nf)
    (fun j hj => by obtain ⟨q, hq, -⟩ := hj; simp at hq)
  have h' := relAtInCT_nodeHonest (Q := fun σ => σ (.n (val% «da_verify_blob_loop0» "xb")) = gen ^ k)
    (cs := fun _ => cellLCalls k) (bs := fun _ => []) (Ts := [cellNH (syms i k), Tt]) hrel c_idx hw' rfl
    (by rw [hcalls]) hal (by simp [cellLCalls])
  rw [hal] at h'
  simp only [List.sum_nil, Nat.zero_add] at h'
  exact h'

/-- **The cell loop, placed from its first iteration within its static bound**, its cell checks holding blob `i`'s
cells' symbols. -/
theorem cellL_completeAtTB {B : ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «da_verify_blob_loop0» (fun a => a.getD 0 0 = 1) (fun _ => B))
    {i bb bw : ℕ} {q : ℕ → ℕ} {syms : ℕ → ℕ → List E} {z : E} {Lin : Layout}
    (hsl : ∀ k, (syms i k).length = 128) (hst : ∀ k, ∀ c ∈ syms i k, c.limb 2 = 0)
    (hBm : (bb, regionCells syms z i) ∈ Lin) (hWm : (bw, wtsCells q) ∈ Lin)
    (hCm : ∀ k < 128, (q k, colRun z k) ∈ Lin) :
    CompleteAtDTB fs cert 16 fn_idx% «da_verify_blob_loop0» Lin [1, gen ^ bw, gen ^ bb]
      (Returns []) (cellLFrom (fun k => cellNH (syms i k)) 128 0) B := by
  have key : ∀ t k, k + t + 1 = 128 → PlacedLF fs cert 16 fn_idx% «da_verify_blob_loop0» Lin
      [gen ^ k, gen ^ bw, gen ^ bb] (cellLFrom (fun k => cellNH (syms i k)) (t + 1) k) := by
    intro t
    induction t with
    | zero =>
      exact fun k hk => cellL_stepLF (by omega) (hsl k) (hst k) hBm hWm (hCm k (by omega))
        fun h' => absurd h' (by omega)
    | succ t ih =>
      exact fun k hk => cellL_stepLF (by omega) (hsl k) (hst k) hBm hWm (hCm k (by omega))
        fun _ => ih (k + 1) (by omega)
  have h0 := (key 127 0 rfl).toF
  rw [pow_zero] at h0
  exact h0.toDTB fun rd t rets hn hv hb => hT rd t _ rets hn rfl hv hb

theorem cellL_body_mute : Stmt.muteList (fun _ => true)
    (fn% «da_verify_blob_loop0»).body = true := by decide +kernel

/-- **An iteration of the cell loop pops its callees' entries**: its cell's, then the next iteration's. -/
theorem cellL_iter_pops {rd : Reader} {σ : Val} {bufs : List ℕ} {kids : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «da_verify_blob_loop0» σ bufs kids).Valid coreProgram rd args rets) :
    (Memory.Tree.node fn_idx% «da_verify_blob_loop0» σ bufs kids).pops coreProgram rd =
      (Memory.Tree.popsKids coreProgram rd kids).flatten := by
  rw [Tree.pops_of_prefix hv c_idx (List.nil_append _).symm (splicePops_nil rd σ) cellL_body_mute rfl,
    List.nil_append]

/-- **A cell loop whose cell checks hold `syms i k` pops them**, from iteration `k` to the last. -/
theorem cellL_pops {rd : Reader} {i : ℕ} {syms : ℕ → ℕ → List E} (hsl : ∀ k, (syms i k).length = 128) :
    ∀ n k (t : Memory.Tree) (args rets : List E), k + n = 128 → cellLFrom (fun j => cellNH (syms i j)) n k t →
      t.Valid coreProgram rd args rets →
      t.pops coreProgram rd = (List.range' k n).flatMap fun j => [("da_symbols", syms i j)]
  | 0, _, _, _, _, _, ht, _ => ht.elim
  | n + 1, k, t, args, rets, hkn, ht, hv => by
      obtain ⟨σ, ks, rfl, -, hc, -, hT⟩ := ht
      have hp := cellL_iter_pops hv
      obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := id hv
      rw [c_idx] at hf
      cases hf
      rw [hc _ es vs c_idx hw] at hkv
      obtain ⟨kc, kt, rfl⟩ : ∃ kc kt, ks = [kc, kt] := by
        match ks, kidsValid_len hkv with
        | [kc, kt], _ => exact ⟨kc, kt, rfl⟩
      obtain ⟨-, vc, -, vt, -⟩ := hkv
      obtain ⟨tc, tt, -⟩ := hT
      rw [hp]
      simp only [Memory.Tree.popsKids, List.flatten_cons, List.flatten_nil, List.append_nil]
      replace vc : kc.Valid coreProgram rd _ _ := vc
      rw [cellNH_pops (hsl k) (tc rfl) vc, List.range'_succ, List.flatMap_cons]
      by_cases hlast : k + 1 = 128
      · have hn : n = 0 := by omega
        subst hn
        rw [ite_eq_right (by simp [hlast])] at vt
        obtain ⟨⟨f, σ', rfl⟩, -⟩ := vt
        simp [Memory.Tree.pops]
      · rw [ite_eq_left (by simp [hlast])] at vt
        rw [cellL_pops hsl n (k + 1) kt _ _ (by omega) (tt (by simp [hlast])) vt]

end
end LeanVM.Guest.B1.Da
