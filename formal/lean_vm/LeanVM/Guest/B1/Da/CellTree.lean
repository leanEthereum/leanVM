/-
  LeanVM.Guest.B1.Da.CellTree

  A blob's cell checks return their symbols' digests, on the blob's region in memory.
-/

module

public import LeanVM.Guest.B1.Da.DaKNode
public import LeanVM.Guest.B1.Da.CellLAt
public import LeanVM.Guest.B1.Common.KSpecLocal
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«da_verify_blob_loop0»
import LeanVM.Guest.Data.ValNames.«da_verify_cell»
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.Da.BlobChk

/-!
# The cell loop, node by node

Iteration `k` of a blob's cell loop (`cellLFrom`) stores its cell check's two returned words at the region's leaf `k`
(`leaf[1]`, `leaf[g]`, `leaf = base·x²`), whose memory holds the digest of cell `k`'s symbols; the cell check holds
those symbols (`cellNH`). `cellL_every`: every node of a valid tree of the loop on the region's memory is an iteration
or a cell check returning its symbols' digest (`DcD`).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd
open LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- A node of a cell loop's tree: an iteration, or a cell check returning its symbols' digest. -/
def CellD (f : FnId) (σ : Val) : Prop :=
  f = fn_idx% «da_verify_blob_loop0» ∨ (f = fn_idx% «da_verify_cell» ∧ DcD σ)

theorem dcVars_eq : dcVars = (List.range 128).map fun j => V.n (j + 1) := by decide

/-- A cell check holding `syms` hashes them. -/
theorem dcSyms_of_cellQ {syms : List E} (hl : syms.length = 128) {σ : Val} (h : cellQ syms σ) : dcSyms σ = syms := by
  rw [dcSyms_eq, dcVars_eq, List.map_map]
  refine List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  rw [h j h1]
  simp [List.getD_eq_getElem?_getD, h2]

theorem cellL_atoms {σ : Val} : ∀ a ∈
    [Atom.mul (.n (val% «da_verify_blob_loop0» "leaf~0")) (.n (val% «da_verify_blob_loop0» "xb")) (.n (val% «da_verify_blob_loop0» "xb")),
      .mul (.n (val% «da_verify_blob_loop0» "leaf")) (.n (val% «da_verify_blob_loop0» "base")) (.n (val% «da_verify_blob_loop0» "leaf~0")),
      .load (.n (val% «da_verify_blob_loop0» "d0")) (.n (val% «da_verify_blob_loop0» "leaf")) 0,
      .load (.n (val% «da_verify_blob_loop0» "d1")) (.n (val% «da_verify_blob_loop0» "leaf")) 1],
      Ev.atom a ∈ cellLP.flatMap (Main.slEvs σ) := by
  simp [cellLP, cellLPre, Main.slEvs]

variable {rd : Reader}

/-- **A cell loop's tree on its region's memory**: every node an iteration or a cell check returning its symbols'
digest. -/
theorem cellL_every {syms : ℕ → ℕ → List E} {z : E} {i bb : ℕ} (hsl : ∀ k, (syms i k).length = 128)
    (hB : ReadsAt rd (gen ^ bb) (regionCells syms z i)) :
    ∀ n k (t : Tree) {args rets : List E}, k + n = 128 → cellLFrom (fun k => cellNH (syms i k)) n k t →
      t.Valid coreProgram rd args rets → args.getD 2 0 = gen ^ bb → t.Every CellD
  | 0, _, _, _, _, _, h, _, _ => h.elim
  | n + 1, k, _, args, rets, hkn, ht, hv, hbase => by
    obtain ⟨σ, ks, rfl, hQ, hc, -, hkT⟩ := ht
    obtain ⟨fn, hf, hpm, es, vs, hw, -, hes, hkv⟩ := hv
    rw [find_c] at hf
    cases hf
    have hpar : (coreProgram.getD idx% «da_verify_blob_loop0» default).params =
        [.n (val% «da_verify_blob_loop0» "xb"), .n (val% «da_verify_blob_loop0» "weights"),
          .n (val% «da_verify_blob_loop0» "base")] := dv_loops_shape.2.2
    rw [hpar] at hpm
    subst hpm
    simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at hbase
    have hw' := Main.walk_straight σ [] cellLP cellLP_straight
    rw [← cellL_body_split, hw, Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [hc _ _ _ find_c hw] at hkv
    have hA := fun a ha => hes _ (cellL_atoms (σ := σ) a ha)
    have a1 := hA _ List.mem_cons_self
    have a2 := hA _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have a3 := hA _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have a4 := hA _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    simp only [Ev.Holds, Atom.Holds] at a1 a2 a3 a4
    have hk : k < 128 := by omega
    have hleaf : σ (.n (val% «da_verify_blob_loop0» "leaf")) = gen ^ bb * gen ^ (2 * k) := by
      rw [a2, a1, hbase, hQ, ← pow_add, two_mul]
    obtain ⟨hl1, hl2⟩ := regionCells_leaf (syms := syms) (z := z) (i := i) hk
    have hreg : ∀ {j : ℕ} {v : E}, j < 641 → (regionCells syms z i).getD j 0 = v →
        LoadHolds rd (gen ^ bb) j v :=
      fun hj hv => loadHolds_of_reads hB (by rw [length_regionCells]; exact hj) hv
    have h4 : LoadHolds rd (gen ^ bb * gen ^ (2 * k)) 0 (digestHalves (cellD syms i k)).1 := by
      rw [loadHolds_mul_gen_pow]; exact hreg (by omega) (by rw [Nat.add_zero, hl1])
    have h5 : LoadHolds rd (gen ^ bb * gen ^ (2 * k)) 1 (digestHalves (cellD syms i k)).2 := by
      rw [loadHolds_mul_gen_pow]; exact hreg (by omega) hl2
    rw [hleaf] at a3 a4
    have e0 := loadHolds_unique a3 h4
    have e1 := loadHolds_unique a4 h5
    rw [Tree.every_node]
    refine ⟨Or.inl rfl, ?_⟩
    match ks, hkv, hkT with
    | [kc, kt], ⟨_, hcv, _, htv, _⟩, ⟨hcT, htT, _⟩ =>
    simp only [↓reduceIte] at hcv
    rw [Tree.EveryKids, Tree.EveryKids, Tree.EveryKids]
    refine ⟨?_, ?_, trivial⟩
    · -- the cell check
      obtain ⟨σc, kks, rfl, hq⟩ := hcT rfl
      obtain ⟨fnc, hfc, -, esc, vsc, hwc, hvs, -, hkc⟩ := hcv
      rw [find_da_verify_cell] at hfc
      cases hfc
      rw [walk_straight dc_straight, Out.ret.injEq] at hwc
      obtain ⟨rfl, rfl⟩ := hwc
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at hvs
      obtain ⟨r0, r1, -⟩ := hvs
      have hkk : kks = [] := by
        have hcl : calls (dcAtoms.map Ev.atom) = [] := by simp [calls, Ev.call?]
        rw [hcl] at hkc
        cases kks with
        | nil => rfl
        | cons _ _ => exact hkc.elim
      subst hkk
      rw [Tree.every_node, Tree.EveryKids]
      refine ⟨Or.inr ⟨rfl, ?_⟩, trivial⟩
      rw [DcD, r0, r1, e0, e1, dcSyms_of_cellQ (hsl k) hq]
      rfl
    · -- the rest of the loop
      by_cases hl : k + 1 = 128
      · simp only [hl, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at htv
        obtain ⟨⟨_, _, rfl⟩, -⟩ := htv
        exact Tree.every_phantom
      · simp only [hl, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at htv htT
        exact cellL_every hsl hB n (k + 1) kt (by omega) (htT trivial) htv (by simpa using hbase)

end
end LeanVM.Guest.B1.Da
