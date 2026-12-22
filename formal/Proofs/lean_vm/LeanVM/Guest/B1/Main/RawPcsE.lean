/-
  LeanVM.Guest.B1.Main.RawPcsE

  `main`'s raw leanPCS statements' loop (`main_loop5`), every node exact when its `verify_lean_pcs_statement` trees are; the loop complete from `verify_lean_pcs_statement`'s completeness, its tree popping its entries and exact.
-/

module

public import LeanVM.Guest.B1.Main.RawPcsPops
public import LeanVM.Guest.Exact.Kids

/-!
# The raw leanPCS statements' loop, every node exact

`main_loop5`'s body has no computed hint (`lp_pinned`): its one hint is a witness entry. So a valid tree of `LpFrom` whose `verify_lean_pcs_statement` trees are exact is exact (`lpFrom_every`).

`rawP_completeE`: on the raw statements' data, from `verify_lean_pcs_statement`'s completeness (`Pcs.PcsCompleteW`), the loop from the counter `1` is complete within `lpB` by a tree of `LpFrom` that pops each statement's slot and hints and is exact at every node.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Guest.B1.Digest (pcsCells)
open LeanVM.Guest.B1 (CompleteAtDTBR Returns)

@[expose] public section

/-- `main_loop5`'s own computed hints are pinned by the next atom: it has none. -/
theorem lp_pinned : Stmt.blockNextOk isComputed pinsInverse (fn% «main_loop5»).body = true := by
  rw [lp_body]; decide +kernel

/-- **A valid tree of `LpFrom` is exact** when its `verify_lean_pcs_statement` trees are. -/
theorem lpFrom_every {rd : Reader} {slot : ℕ → ℕ} {Pps : ℕ → Tree → Prop}
    (hPp : ∀ j t, Pps j t → t.Every (ExactAt coreProgram rd)) :
    ∀ m j (t : Tree) (args rets : List E), t.Valid coreProgram rd args rets →
      LpFrom slot Pps m j t → t.Every (ExactAt coreProgram rd) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; exact h.elim
  | succ m ih =>
    intro j t args rets hv hL
    obtain ⟨σ, bufs, ks, rfl, -, hK⟩ := hL
    have hv' := hv
    obtain ⟨fn', hf', -, es', vs, hw, -, -, hkv⟩ := hv'
    rw [lp_idx] at hf'
    obtain rfl := Option.some.inj hf'
    have hw' : walk σ (fn% «main_loop5»).body = .ret (lpEvs σ) [] := lp_walk σ
    rw [hw'] at hw
    cases hw
    rw [lp_calls σ] at hkv
    refine Tree.every_node.mpr ⟨exactAt_of_body lp_idx lp_pinned hv rd, everyKids_of_kidsT hkv
      (by simp [lpCallList, lpTs]) hK fun cl T hm _ t hn htv hT => ?_⟩
    simp only [lpCallList, lpTs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hPp j t hT
    · exact ih (j + 1) t _ _ htv hT

/-- **`LpFrom`, the callees' predicates weakened.** -/
theorem LpFrom.mono {slot : ℕ → ℕ} {Pps Qps : ℕ → Tree → Prop} (h : ∀ j t, Pps j t → Qps j t) :
    ∀ m j (t : Tree), LpFrom slot Pps m j t → LpFrom slot Qps m j t
  | 0, _, _, h' => h'.elim
  | m + 1, j, _, ⟨σ, bufs, ks, e, ho, hK⟩ => by
    refine ⟨σ, bufs, ks, e, ho, ?_⟩
    match ks, hK with
    | [], _ => trivial
    | [_], hK => exact ⟨fun ht => h j _ (hK.1 ht), trivial⟩
    | _ :: _ :: _, hK =>
      exact ⟨fun ht => h j _ (hK.1 ht), fun ht => LpFrom.mono h m (j + 1) _ (hK.2.1 ht), hK.2.2⟩

/-- **`main`'s raw leanPCS statements' loop from `verify_lean_pcs_statement`'s completeness**: from the counter `1` on the raw statements' data, complete within `lpB`, by a tree of `LpFrom` popping each statement's slot and hints, stream by stream, every node exact. -/
theorem rawP_completeE {fs : FnId → ℕ} {cert : FnId → V → ℕ}
    {hints : LeanPcs.Statement → List (Bytes × Proof) → List Pop} {T : List (Bytes × Proof) → Tree → Prop}
    {B : List (Bytes × Proof) → ℕ} (hpcsC : Pcs.PcsCompleteW fs cert hints T B)
    {nrp P nrx nrs cv tb op sq : ℕ} {Lin : Layout} (D : RawPData nrp P nrx nrs cv tb op sq Lin)
    (hnrp : nrp < 2 ^ 34) (hP : P ≤ 2 ^ 23) (h0 : nrp ≠ 0) :
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop5» Lin
      [1, gen ^ nrp, gen ^ P, gen ^ cv, gen ^ nrx, gen ^ nrs, gen ^ tb, gen ^ sq * gen ^ winTabAt, gen ^ op]
      (Returns [])
      (fun rd t => (LpFrom D.slot (fun j => T (D.wj j)) nrp 0 t ∧
        SameStreams (t.pops coreProgram rd) ((List.range' 0 nrp).flatMap fun j =>
          ("pcs_raw_index", [gen ^ D.slot j]) :: hints (D.st j) (D.wj j))) ∧
        t.Every (ExactAt coreProgram rd))
      (lpB fs (fun j => B (D.wj j)) nrp) :=
  (rawP_completeAtTBR fs cert D hnrp hP (rawPcsGoalsTBR_of_complete hpcsC D) h0).monoV le_rfl
    fun rd t rets hv hT => ⟨⟨LpFrom.mono (fun _ _ h => h.1.1) _ _ t hT,
      lpFrom_popsS (fun _ _ _ h => h.1.2) hnrp rfl nrp 0 t rets (by omega) (by rw [pow_zero]; exact hv) hT⟩,
      lpFrom_every (fun _ _ h => h.2) _ _ t _ _ hv hT⟩

end
end LeanVM.Guest.B1.Main
