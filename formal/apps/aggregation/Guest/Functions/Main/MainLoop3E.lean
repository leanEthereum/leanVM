/-
  Guest.Functions.Main.MainLoop3E

  `main_loop3` (leanSPHINCS) on an honest run within its static bound, by trees popping its iterations' entries and
  exact at every node (`mainGoalL4RE`, `mainGoalsRE_l4`).
-/

module

public import Guest.Functions.Main.MainPopsSR
public import Guest.Functions.Main.MainHonestE
public import Guest.Data.NameStrings
import Clean.Circuit.Explicit

/-!
# `main_loop3`, every node exact

`completeAtDTBR_of_relAtInT_on`: `completeAtDTBR_of_relAtInP_on` for any tree predicate. `main_loop3`'s and
`sp_layer`'s bodies have no computed hint (`main_loop3_pinned`, `sp_layer_pinned`), so each of their nodes is exact
(`main_loop3_exactAt`, `sp_layer_exactAt`). `mainGoalL4RE`: `mainGoalL4R` with every node exact;
`mainGoalsRE_l4`: `MainGoalsRE.l4`.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
  Common.Parameters
open LeanVM.Guest.Functions (LowDef CompleteAtDTBR Returns disj_nil)

@[expose] public section

/-- **A callee placed by trees of `T rd` in a size fixed before the memory, its valid trees within `B`**, is complete
within `B` by those trees. -/
theorem _root_.LeanVM.Guest.Functions.completeAtDTBR_of_relAtInT {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ}
    {f : FnId} {Lin : Layout} {args rets : List E} {B : ℕ} {T : Reader → Tree → Prop}
    (h : ∀ fp, ∃ n, ∀ rd, LowDef k rd → MemL rd Lin →
      RelAtInT coreProgram fs cert rd (RegionL Lin) (RegionL []) fp n f args rets (T rd))
    (hB : ∀ (rd : Reader) (t : Tree) (rets' : List E), t.name = f → t.Valid coreProgram rd args rets' →
      t.BufsOk coreProgram → t.total fs ≤ B) :
    CompleteAtDTBR fs cert k f Lin args (Returns rets) T B := by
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

/-- `completeAtDTBR_of_relAtInT` on a precondition's bound (`TotalLeOn`). -/
theorem _root_.LeanVM.Guest.Functions.completeAtDTBR_of_relAtInT_on {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ}
    {f : FnId} {Lin : Layout} {args rets : List E} {B : ℕ} {T : Reader → Tree → Prop} {Pre : List E → Prop}
    {Bf : List E → ℕ}
    (h : ∀ fp, ∃ n, ∀ rd, LowDef k rd → MemL rd Lin →
      RelAtInT coreProgram fs cert rd (RegionL Lin) (RegionL []) fp n f args rets (T rd))
    (hT : TotalLeOn coreProgram fs f Pre Bf) (hpre : Pre args) (hB : Bf args ≤ B) :
    CompleteAtDTBR fs cert k f Lin args (Returns rets) T B :=
  Functions.completeAtDTBR_of_relAtInT h fun rd t rets' hn hv hb => (hT rd t args rets' hn hpre hv hb).trans hB

/-- `main_loop3`'s body has no computed hint. -/
theorem main_loop3_pinned : Stmt.blockNextOk isComputed pinsInverse (fn% «main_loop3»).body = true := by
  decide +kernel

theorem sp_layer_pinned : Stmt.blockNextOk isComputed pinsInverse (fn% «sp_layer»).body = true := by
  decide +kernel

theorem main_loop3_exactAt {rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «main_loop3»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    ExactAt coreProgram rd fn_idx% «main_loop3» σ :=
  exactAt_of_walk find_loop3' hw (exact_of_pinned main_loop3_pinned hw hes rd)

theorem sp_layer_exactAt {rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «sp_layer»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    ExactAt coreProgram rd fn_idx% «sp_layer» σ :=
  exactAt_of_walk find_sp_layer' hw (exact_of_pinned sp_layer_pinned hw hes rd)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- **`main_loop3` on an honest run, by trees popping its iterations' entries, every node exact.** -/
theorem mainGoalL4RE (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop3» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»))
    (h0 : (hm fs fp iv s w).nrs ≠ 0) :
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop3» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).tabsW] (Returns [])
      (fun rd t => t.pops coreProgram rd =
        (List.range' 0 (hRawS s w).length).flatMap (l3Pops (rawSD fs fp hn ((hRawS s w)[0]'(Nat.pos_of_ne_zero h0))))
        ∧ t.Every (ExactAt coreProgram rd))
      ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3») := by
  have hpos : 0 < (hRawS s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawS s w).length ≤ rY s w := sRaw_le hl.signatureClaimsHeld
  have hY : s.claims.sphincs.length ≤ rY s w := Nat.le_add_right _ _
  have hr : (hRawS s w).length < 2 ^ 34 := by omega
  have e : ([gen ^ 0, gen ^ (hRawS s w).length, gen ^ rY s w, gen ^ (hPos iv s w fs fp 2 + rX s w),
      gen ^ (hRawX s w).length, gen ^ hPos iv s w fs fp 1, gen ^ hTab fs fp iv s w] : List E) =
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).tabsW] := by
    rw [pow_zero, pow_add (a := gen) (hPos iv s w fs fp 2), hm_tabsW]
    rfl
  rw [← e]
  refine Functions.completeAtDTBR_of_relAtInT_on (T := fun rd t => t.pops coreProgram rd =
      (List.range' 0 (hRawS s w).length).flatMap (l3Pops (rawSD fs fp hn (hRawS s w)[0])) ∧
        t.Every (ExactAt coreProgram rd)) (fun fp' => ⟨_, fun rd hlow hL =>
    (rawS_loopPQ fs cert (rawSD fs fp hn (hRawS s w)[0]) (by omega) hr hlow hL
      (fun _ _ _ hw hes => main_loop3_exactAt hw hes)
      (fun _ _ _ hw hes => sp_layer_exactAt hw hes) 0 hpos fp'
      (fp' + (((hRawS s w).length - 0) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»)))).relAtInPE⟩) hT
    (loopPre_pow hpos (by omega) _) ?_
  simp [logG_gen_pow (show (hRawS s w).length < 2 ^ 64 - 1 by omega)]
  rfl

/-- **`MainGoalsRE.l4`**, `q` popping the raw leanSPHINCS signatures' entries. -/
theorem mainGoalsRE_l4 (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SB SK : FnId → ℕ}
    {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStaticsMain fs SB SK)
    (hq : ∀ rd, q.p3 rd = sRawPops s w) : (hm fs fp iv s w).nrs ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop3» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).tabsW] (Returns [])
      (mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.P3
      ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3») := fun h0 =>
  (mainGoalL4RE hn hl hS.l4 h0).mono le_rfl fun rd t h => ⟨h.1.trans (by
    rw [hq, sRawPops_eq ((hRawS s w)[0]'(Nat.pos_of_ne_zero h0))]
    rfl), h.2⟩

end
end LeanVM.Guest.Functions.Main
