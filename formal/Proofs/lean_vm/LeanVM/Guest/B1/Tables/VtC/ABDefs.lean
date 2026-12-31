/-
  LeanVM.Guest.B1.Tables.VtC.ABDefs

  `verify_tables`' body on a memory holding its words: the memory (`VtMem`), the callees' honest
  arguments (`VtTailArgs`), and what such a memory holds.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.AIdent
public import LeanVM.Guest.B1.Tables.VtC.APSec
import LeanVM.Guest.LitRef
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»

/-!
# A memory holding `verify_tables`' words

`VtMem`: a memory defined below `2^14` holding the caller's buffers (`fs0`'s run holding `S₀`), the frame
runs, the own buffers, the rounds loop's words and its frames' runs (framed at `fps[125]`).
`VtHonest.outsL`: those returned runs. `VtTailArgs`: the two last calls' honest arguments.

What it holds: `VtMem.linP` (what the prefix reads: the own buffers but the records do not depend on
the records' pointers, `VtHonest.ownW_getD_ne`), `VtMem.lin`, `VtMem.ownR` (own buffer `j`),
`VtMem.runZc`, `VtMem.runRet` (the frame runs), `VtMem.loopR` (the rounds loop's frames' runs).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr loopOut)

@[expose] public section

/-- The runs the rounds loop returns, framed from `fps[125]`. -/
noncomputable def VtHonest.outsL (H : VtHonest) (fs : FnId → ℕ) (cert : FnId → V → ℕ)
    (fps : List ℕ) : Main.Layout :=
  loopOut fs cert fn_idx% «verify_tables_loop0» 52 (fun k ↦ (zcRec H.Sz H.target H.xsR k).1) H.n 0
    (fps.getD lit% vtNPre 0)

/-- **A memory holding `verify_tables`' words** at frame pointer `fp`, its callees at `fps`. -/
structure VtMem (H : VtHonest) (B : VtBases) (cert : FnId → V → ℕ) (fs : FnId → ℕ) (S₀ : KeccakState)
    (fp : ℕ) (fps : List ℕ) (rd : Reader) : Prop where
  low : LowDef 14 rd
  lin : MemL rd (H.linLAt B S₀)
  fr : MemL rd (vtLret cert H.S' fp ++ vtLfr cert H.Sz fp)
  own : MemL rd (bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps))
  outs : MemL rd (H.outsL fs cert fps)

/-- The honest arguments of the two last calls: the rounds loop (and its condition),
`eq_prefix_chain_rev`. -/
def VtTailArgs (H : VtHonest) (B : VtBases) (cert : FnId → V → ℕ) (fs : FnId → ℕ) (fp : ℕ) (fps : List ℕ)
    (σ : Val) : Prop :=
  σ (.n (val% «verify_tables» "s52#1")) = 1 + gen ^ H.n ∧
  [σ (.n (val% «verify_tables» "s52#2")), σ (.n (val% «verify_tables» "g_zc_n")),
  σ (.n (val% «verify_tables» "zc_rounds")), σ (.n (val% «verify_tables» "zc_rk")),
  σ (.n (val% «verify_tables» "zc_cprod"))] =
    ((H.kidsIn0 B fs).loopK fs cert fp).args (fps.take lit% vtNPre) ∧
  [σ (.n (val% «verify_tables» "zc_peq")), σ (.n (val% «verify_tables» "chi")), σ (.n (val% «verify_tables» "zc_rk")),
  σ (.n (val% «verify_tables» "zeta1")),
  σ (.n (val% «verify_tables» "g_zc_n"))] = ((H.kidsIn0 B fs).epcK fp).args (fps.take lit% vtNPre)

namespace VtHonest

variable (H : VtHonest) (B : VtBases)

/-- The own buffers' words, the records' apart. -/
theorem ownW_split : ∃ (X : List (List E)) (c k p : List E), ∀ tr : ℕ → E, H.ownW B tr =
    X ++ [(zcRoundsW tr H.Sz H.target (vtCurZ B) H.xsR H.n).take 105 ++
      List.replicate (105 - 3 * (H.n + 1)) 0, c, k, p] :=
  ⟨_, _, _, _, fun _ ↦ rfl⟩

/-- **The own buffers but the records do not depend on the records' pointers.** -/
theorem ownW_getD_ne (tr tr' : ℕ → E) {j : ℕ} (hj : j ≠ lit% vtOwnZ) :
    (H.ownW B tr).getD j [] = (H.ownW B tr').getD j [] := by
  obtain ⟨X, c, k, p, e⟩ := H.ownW_split B
  have hX : X.length = lit% vtOwnZ := by
    have := H.ownW_length B tr
    rw [e tr, List.length_append] at this
    simp at this
    omega
  rw [e tr, e tr']
  rcases Nat.lt_or_ge j lit% vtOwnZ with h | h
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, j - X.length = m + 1 := ⟨j - X.length - 1, by omega⟩
    rw [hm, List.getD_cons_succ, List.getD_cons_succ]

end VtHonest

section
variable {H : VtHonest} {B : VtBases} {cert : FnId → V → ℕ} {fs : FnId → ℕ} {S₀ : KeccakState} {fp : ℕ}
  {fps : List ℕ} {rd : Reader}

/-- Own buffer `j` of `ownF`, by the bump allocator's base. -/
theorem vt_ownF_mem {j : ℕ} (hj : j < lit% vtNOwn) :
    (H.ownJ fs fp j, (H.ownF B cert fs fp fps).getD j []) ∈
      bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps) := by
  have hb : (H.ownAt fs fp).length = lit% vtNOwn := H.ownAt_length fs fp
  have ho : (H.ownF B cert fs fp fps).length = lit% vtNOwn := H.ownW_length B _
  rw [bufL, List.mem_iff_getElem]
  refine ⟨j, by simp [length_bases, H.sizes_length, ho]; omega, ?_⟩
  rw [List.getElem_zip]
  congr 1
  · rw [VtHonest.ownJ, List.getD_eq_getElem _ _ (by omega)]; rfl
  · rw [List.getD_eq_getElem _ _ (by omega)]

theorem VtMem.ownR (M : VtMem H B cert fs S₀ fp fps rd) {j : ℕ} (hj : j < lit% vtNOwn) :
    ReadsAt rd (ptr (H.ownJ fs fp j)) ((H.ownF B cert fs fp fps).getD j []) :=
  M.own _ (vt_ownF_mem hj)

/-- **What the prefix reads.** -/
theorem VtMem.linP (M : VtMem H B cert fs S₀ fp fps rd) : MemL rd (H.linP B fs S₀ fp) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact M.lin q hq
  · obtain ⟨i, hi, e⟩ := List.mem_eraseIdx_iff_getElem?.mp hq
    rw [bufL, List.getElem?_zip_eq_some] at e
    obtain ⟨e1, e2⟩ := e
    have hil : i < lit% vtNOwn := by
      have := (List.getElem?_eq_some_iff.mp e2).1
      rwa [H.ownW_length] at this
    have e2' : q.2 = (H.ownF B cert fs fp fps).getD i [] := by
      rw [VtHonest.ownF, H.ownW_getD_ne B _ (fun _ ↦ 0) hi, List.getD_eq_getElem?_getD, e2]; rfl
    have e1' : q.1 = H.ownJ fs fp i := by
      rw [VtHonest.ownJ, VtHonest.ownAt, List.getD_eq_getElem?_getD, e1]; rfl
    rw [e1', e2']
    exact M.ownR hil

theorem VtMem.linR (M : VtMem H B cert fs S₀ fp fps rd) {q : ℕ × List E} (hq : q ∈ H.linLAt B S₀) :
    ReadsAt rd (ptr q.1) q.2 :=
  M.lin q hq

theorem VtMem.runZc (M : VtMem H B cert fs S₀ fp fps rd) :
    ReadsAt rd (ptr (vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp)) (cellsList H.Sz) :=
  M.fr (vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp, cellsList H.Sz) (by simp [vtLfr])

theorem VtMem.runRet (M : VtMem H B cert fs S₀ fp fps rd) :
    ReadsAt rd (ptr (vtRunAt cert vtLastOut fp)) (cellsList H.S') :=
  M.fr (vtRunAt cert vtLastOut fp, cellsList H.S') (by simp [vtLret])

/-- **The rounds loop's frames' runs.** -/
theorem VtMem.loopR (M : VtMem H B cert fs S₀ fp fps rd) {j : ℕ} (hj : j < H.n) :
    ReadsAt rd (ptr (fps.getD lit% vtNPre 0 + j * fs fn_idx% «verify_tables_loop0» +
      cert fn_idx% «verify_tables_loop0» (.n 52))) (cellsList (zcRec H.Sz H.target H.xsR (j + 1)).1) := by
  have := M.outs (fps.getD lit% vtNPre 0 + j * fs fn_idx% «verify_tables_loop0» +
      cert fn_idx% «verify_tables_loop0» (.n 52), cellsList (zcRec H.Sz H.target H.xsR (0 + j + 1)).1)
    (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)
  simpa using this

end

end
end LeanVM.Guest.B1.Tables
