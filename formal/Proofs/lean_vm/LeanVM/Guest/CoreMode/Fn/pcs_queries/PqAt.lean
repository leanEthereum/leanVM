/-
  LeanVM.Guest.CoreMode.Fn.pcs_queries.PqAt

  What the semantic contracts' obligations of `pcs_queries`' loop and of `pcs_path` read at an
  honest instance, from the level there (`PqQ`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_queries.PqQDefs
import LeanVM.Guest.B1.Pcs.QueriesPre
import LeanVM.Guest.B1.Pcs.PathMerge
import LeanVM.Guest.B1.Pcs.PathFrames
import LeanVM.Guest.B1.Whir.LqFrame
import LeanVM.Guest.B1.Opening.QueriesSound
import LeanVM.Guest.B1.Opening.WalkTie
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.EndExecW
import LeanVM.Guest.Value.Bits

/-!
# The leanPCS paths at their honest instances

* `pq_main_count`, `pq_loop_count`: the level's count `1 ≤ n < 512` at `pcs_queries` and at a loop
  iteration, with `n_g` (the loop's `bound`) `g^n` and `n_last = g^(n - 1)`.
* `pq_loop_at`: at a loop iteration's honest instance, at `xi = g^i`, a query marked `g^k`, `i ≤ k`,
  is the iteration's own or `i + 1 ≤ k`: its slot's record is marked `xi` (`oqSlot_sound`), and no
  two queries hold one mark.
* `pq_tied`: at a loop iteration's honest instance, a tie other than the first's has a path before:
  `xi = g^j` with `0 < j` (`pqIter_tie`).
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.Pcs
open LeanVM.Guest.EndExec
open LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)

public section

/-- **The level's count at `pcs_queries`**: `n_g = g^n`, `n_last = g^(n - 1)`, `1 ≤ n < 512`. -/
theorem pq_main_count {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) (hQ : PqQ r I) {base w : ℕ}
    (hb : base ≤ 1) (hw1 : 1 ≤ w) (hw4 : w ≤ 4) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hIt : I.t = .node (pqName base w) σ bufs kids) :
    ∃ n, 1 ≤ n ∧ n < 512 ∧ σ pqmN = gen ^ n ∧ σ pqmNLast = gen ^ (n - 1) := by
  obtain ⟨n, cd, hn1, hN, ⟨hn, -⟩, -⟩ := (hQ _ σ bufs kids hIt w hw1 hw4).1 base hb rfl
  -- the instance's body: `n_last = n_g / g`
  obtain ⟨⟨fm, hfm, -, hbm⟩, -⟩ := pcsQueries_shape hb hw1 hw4
  obtain ⟨args, rets, hv⟩ := hr.instValid hI hIt
  obtain ⟨-, hbd⟩ := Res.holds_of_valid Res.fs_pos hv hfm
  rw [hbm, pqMainT, holdsList_append] at hbd
  simp only [pqMainA, pqMainRest, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
      List.map_nil] at hbd
  obtain ⟨-, -, -, -, -, -, -, -, c7, m8, -⟩ := hbd
  refine ⟨n, hn1, hn, hN, ?_⟩
  rw [m8, c7, hN, show gen ^ n = gen ^ (n - 1) *
      gen by rw [← pow_succ, Nat.sub_add_cancel hn1], mul_assoc,
    mul_comm gen, oqGInv_mul_gen, mul_one]

/-- **The last query's word at `pcs_queries`** is the count's product with the constant `g⁻¹` of its
body. -/
theorem pq_main_last {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) {base w : ℕ} (hb : base ≤ 1)
    (hw1 : 1 ≤ w) (hw4 : w ≤ 4) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hIt : I.t = .node (pqName base w) σ bufs kids) : σ pqmNLast = σ pqmN * σ (.n (pqmT + 7)) := by
  obtain ⟨⟨fm, hfm, -, hbm⟩, -⟩ := pcsQueries_shape hb hw1 hw4
  obtain ⟨args, rets, hv⟩ := hr.instValid hI hIt
  obtain ⟨-, hbd⟩ := Res.holds_of_valid Res.fs_pos hv hfm
  rw [hbm, pqMainT, holdsList_append] at hbd
  simp only [pqMainA, pqMainRest, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
      List.map_nil] at hbd
  obtain ⟨-, -, -, -, -, -, -, -, -, m8, -⟩ := hbd
  exact m8

/-- **The level's count at a loop iteration**: `bound = g^n`, `n_last = g^(n - 1)`, `1 ≤ n < 512`.
-/
theorem pq_loop_count {r : Ref} {I : Inst} (hQ : PqQ r I) {base w : ℕ} (hb : base ≤ 1) (hw1 : 1 ≤ w)
    (hw4 : w ≤ 4) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hIt : I.t = .node (pqLoopName base w) σ bufs kids) :
    ∃ n, 1 ≤ n ∧ n < 512 ∧ σ pqBound = gen ^ n ∧ σ pqNLast = gen ^ (n - 1) := by
  obtain ⟨n, cd, j, ws, folds, hN, hnl, ⟨hn, -⟩, -, -, hjn, -⟩ :=
      (hQ _ σ bufs kids hIt w hw1 hw4).2.1 base hb rfl
  exact ⟨n, by omega, hn, hN, hnl⟩

/-- **A loop iteration's own query**: `bound = g^n`, `n_last = g^(n - 1)`, and at `xi = g^i` a query
marked `g^k`, `i ≤ k`, is the iteration's own or `i + 1 ≤ k`. -/
theorem pq_loop_at {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) (hQ : PqQ r I) {base w : ℕ}
    (hb : base ≤ 1) (hw1 : 1 ≤ w) (hw4 : w ≤ 4) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hIt : I.t = .node (pqLoopName base w) σ bufs kids) :
    ∃ n, n < 2 ^ 32 ∧ 1 ≤ n ∧ σ pqBound = gen ^ n ∧ σ pqNLast = gen ^ (n - 1) ∧
      ∀ i, σ pqXi = gen ^ i → ∀ j < n, ∀ k, i ≤ k →
        LoadHolds r.img.read (σ pqQueries) (qMark + j) (gen ^ k) →
        i + 1 ≤ k ∨ σ pqQuery = σ pqQueries * gen ^ j := by
  have hκ : r.κ ≤ 32 := le_trans (logMemorySize_le_28 (e := r.exec) hr.size) (by norm_num)
  obtain ⟨n, cd, j0, ws, folds, hN, hnl, ⟨hn, -⟩, hinj, -, hj0, -⟩ :=
    (hQ _ σ bufs kids hIt w hw1 hw4).2.1 base hb rfl
  -- the instance's body: a flat block, its statements holding
  obtain ⟨-, fl, hfl, -, hbl⟩ := pcsQueries_shape hb hw1 hw4
  obtain ⟨args, rets, hv⟩ := hr.instValid hI hIt
  obtain ⟨-, hbd⟩ := Res.holds_of_valid Res.fs_pos hv hfl
  rw [hbl, pqLoopT, holdsList_append, holdsList_flatC (pqLoopA_flatC _ _)] at hbd
  have hA := hbd.1
  obtain ⟨s, hs, hq, hmk⟩ :=
      oqSlot_sound (L := r.img) hκ rfl (by omega) (by omega) (queries := pqQueries)
    (nLast := pqNLast) (mark := pqXi) (k := pqSlot) (fun a ha ↦ hA.atom (pqLoopA_mem_slot ha)) hnl
  refine ⟨n, by omega, by omega, hN, hnl, fun i hx j hj k hik hmk' ↦ ?_⟩
  by_cases hk : i + 1 ≤ k
  · exact .inl hk
  -- `k = i`: the own path's mark
  obtain rfl : k = i := by omega
  rw [hx] at hmk
  obtain rfl := hinj j hj s hs _ hmk' hmk
  exact .inr hq

/-- **A loop iteration's tie**: under a hinted tie `g^c`, `0 < c` below the order, the iteration is
not the first: `xi = g^j` with `0 < j`. -/
theorem pq_tied {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) (hQ : PqQ r I) {base w : ℕ}
    (hb : base ≤ 1) (hw1 : 1 ≤ w) (hw4 : w ≤ 4) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hIt : I.t = .node (pqLoopName base w) σ bufs kids) :
    ∀ c, 0 < c → c < 2 ^ 64 - 1 → σ pqTie = ofK (addressOfIndex c) →
      ∃ j, 0 < j ∧ j < 2 ^ 32 ∧ σ pqXi = gen ^ j := by
  have hκ : r.κ ≤ 32 := le_trans (logMemorySize_le_28 (e := r.exec) hr.size) (by norm_num)
  obtain ⟨n, cd, j, ws, folds, -, hnl, ⟨hn, hcd2, hcd8, hrecs, hT⟩, -, hx, hjn, hfirst,
      hlen, hws, hin⟩ :=
    (hQ _ σ bufs kids hIt w hw1 hw4).2.1 base hb rfl
  -- the instance's body, in the program's relation, and a frame map naming its frame
  obtain ⟨-, fl, hfl, -, hbl⟩ := pcsQueries_shape hb hw1 hw4
  obtain ⟨args, rets, hv⟩ := hr.instValid hI hIt
  obtain ⟨hpI, hbK⟩ := Res.holds_of_valid Res.fs_pos hv hfl
  have hbI : Stmt.HoldsList (coreProgram.Rel r.img.read) r.img.read σ fl.body False (· = rets) :=
    holdsList_mono (fun _ _ _ h ↦ Res.KidRel.rel h) fl.body id (fun _ h ↦ h) hbK
  obtain ⟨V, hU, -⟩ := Whir.frameMap_at hfl hpI hbI
  rw [hbl, pqLoopT, holdsList_append, holdsList_flatC (pqLoopA_flatC _ _)] at hbI
  -- the arm the dispatch enters
  obtain ⟨c', hc', hxc, hpos⟩ :=
      pqIter_tie (L := r.img) (i := 1 - base) pcsPath_bodySound_frames leafSound hκ
    rfl hU (fun _ _ _ h ↦ h) hw1 hw4 hcd2 hcd8 (by omega) (by omega)
        (by rw [levelBase_one_sub hb]; exact hbI.1) hnl
    hrecs hT hx hjn hfirst hlen hws hin
  intro c h0 hc hσ
  rw [hxc, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK] at hσ
  obtain rfl := gen_pow_inj (by omega) hc hσ
  exact ⟨j, hpos h0, by omega, hx⟩

end

end LeanVM.Guest.CoreMode.Own.pcs_queries
