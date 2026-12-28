/-
  LeanVM.Guest.B1.Main.MainRawE

  `main_loop4` (leanSPHINCS) on an honest run within its static bound, by trees popping its iterations' entries and
  exact at every node (`mainGoalRawSRE`, `mainGoalsRE_rawS`); `main_loop5` (leanPCS) likewise within its words, from
  `verify_lean_pcs_statement`'s completeness (`mainGoalsRE_rawP`).
-/

module

public import LeanVM.Guest.B1.Main.MainPopsSR
public import LeanVM.Guest.B1.Main.MainHonestE
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.RawLeanPcsPops
public import LeanVM.Guest.B1.Main.RawLeanPcsE
import LeanVM.Guest.B1.Common.Find
import Clean.Circuit.Explicit

/-!
# `main_loop4`, every node exact

`completeAtDTBR_of_relAtInT_on`: `completeAtDTBR_of_relAtInP_on` for any tree predicate. `main_loop4`'s and
`sp_layer`'s bodies have no computed hint (`rawS_pinned`, `sp_layer_pinned`), so each of their nodes is exact
(`rawS_exactAt`, `sp_layer_exactAt`). `mainGoalRawSRE`: `mainGoalRawSR` with every node exact;
`mainGoalsRE_rawS`: `MainGoalsRE.rawS`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (LowDef CompleteAtDTBR Returns disj_nil)
open LeanVM.Protocol.Compile (Bytes Proof)

@[expose] public section

/-- **A callee placed by trees of `T rd` in a size fixed before the memory, its valid trees within `B`**, is complete
within `B` by those trees. -/
theorem _root_.LeanVM.Guest.B1.completeAtDTBR_of_relAtInT {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ}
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
theorem _root_.LeanVM.Guest.B1.completeAtDTBR_of_relAtInT_on {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ}
    {f : FnId} {Lin : Layout} {args rets : List E} {B : ℕ} {T : Reader → Tree → Prop} {Pre : List E → Prop}
    {Bf : List E → ℕ}
    (h : ∀ fp, ∃ n, ∀ rd, LowDef k rd → MemL rd Lin →
      RelAtInT coreProgram fs cert rd (RegionL Lin) (RegionL []) fp n f args rets (T rd))
    (hT : TotalLeOn coreProgram fs f Pre Bf) (hpre : Pre args) (hB : Bf args ≤ B) :
    CompleteAtDTBR fs cert k f Lin args (Returns rets) T B :=
  B1.completeAtDTBR_of_relAtInT h fun rd t rets' hn hv hb => (hT rd t args rets' hn hpre hv hb).trans hB

/-- `main_loop4`'s body has no computed hint. -/
theorem rawS_pinned : Stmt.blockNextOk isComputed pinsInverse (fn% «main_loop4»).body = true := by
  decide +kernel

theorem sp_layer_pinned : Stmt.blockNextOk isComputed pinsInverse (fn% «sp_layer»).body = true := by
  decide +kernel

theorem rawS_exactAt {rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «main_loop4»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    ExactAt coreProgram rd fn_idx% «main_loop4» σ :=
  exactAt_of_walk (find% «main_loop4») hw (exact_of_pinned rawS_pinned hw hes rd)

theorem sp_layer_exactAt {rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «sp_layer»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    ExactAt coreProgram rd fn_idx% «sp_layer» σ :=
  exactAt_of_walk (find% «sp_layer») hw (exact_of_pinned sp_layer_pinned hw hes rd)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- **`main_loop4` on an honest run, by trees popping its iterations' entries, every node exact.** -/
theorem mainGoalRawSRE (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop4» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop4» + fs fn_idx% «main_loop4»))
    (h0 : (hm fs fp iv s w).nrs ≠ 0) :
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop4» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, lastG ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        B1.Digest.markE * gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).tabsW] (Returns [])
      (fun rd t => t.pops coreProgram rd =
        (List.range' 0 (hRawS s w).length).flatMap (rawSPops (rawSD fs fp hn ((hRawS s w)[0]'(Nat.pos_of_ne_zero h0))))
        ∧ t.Every (ExactAt coreProgram rd))
      ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop4» + fs fn_idx% «main_loop4») := by
  have hpos : 0 < (hRawS s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawS s w).length ≤ rY s w := sRaw_le hl.signatureClaimsHeld
  have hY : s.claims.sphincs.length ≤ rY s w := Nat.le_add_right _ _
  have hr : (hRawS s w).length < 2 ^ 34 := by omega
  have e : ([gen ^ 0, gen ^ (hRawS s w).length, gen ^ (B1.Digest.slotCells * (rY s w - 1)),
      B1.Digest.markE * gen ^ (hRawX s w).length, gen ^ hPos iv s w fs fp 1, gen ^ hTab fs fp iv s w] : List E) =
      [1, gen ^ (hm fs fp iv s w).nrs, lastG ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        B1.Digest.markE * gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).tabsW] := by
    rw [pow_zero, ← lastG_eq (by omega), hm_tabsW]
    rfl
  rw [← e]
  refine B1.completeAtDTBR_of_relAtInT_on (T := fun rd t => t.pops coreProgram rd =
      (List.range' 0 (hRawS s w).length).flatMap (rawSPops (rawSD fs fp hn (hRawS s w)[0])) ∧
        t.Every (ExactAt coreProgram rd)) (fun fp' => ⟨_, fun rd hlow hL =>
    (rawS_loopPQ fs cert (rawSD fs fp hn (hRawS s w)[0]) (by simp only [B1.Digest.slotCells]; omega) hr hlow hL
      (fun _ _ _ hw hes => rawS_exactAt hw hes)
      (fun _ _ _ hw hes => sp_layer_exactAt hw hes) 0 hpos fp'
      (fp' + (((hRawS s w).length - 0) * fs fn_idx% «main_loop4» + fs (tailKey fn_idx% «main_loop4»)))).relAtInPE⟩) hT
    (loopPre_pow hpos (by omega) _) ?_
  simp [logG_gen_pow (show (hRawS s w).length < 2 ^ 64 - 1 by omega)]
  rfl

/-- **`MainGoalsRE.rawS`**, `q` popping the raw leanSPHINCS signatures' entries. -/
theorem mainGoalsRE_rawS (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SB SK : FnId → ℕ}
    {Bw Bv : ℕ → ℕ} {Pws Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStaticsMain fs SB SK)
    (hq : ∀ rd, q.p3 rd = sRawPops s w) : (hm fs fp iv s w).nrs ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop4» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, lastG ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        B1.Digest.markE * gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).tabsW] (Returns [])
      (mainPredsHP fs SB SK Bw Bv Pws Pvs iv s w q).withExact.P3
      ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop4» + fs fn_idx% «main_loop4») := fun h0 =>
  (mainGoalRawSRE hn hl hS.rawS h0).mono le_rfl fun rd t h => ⟨h.1.trans (by
    rw [hq, sRawPops_eq ((hRawS s w)[0]'(Nat.pos_of_ne_zero h0))]
    rfl), h.2⟩

/-! ## `main_loop5`, every node exact -/

/-- **`LpFrom`, the callees' predicates weakened.** -/
theorem LpFrom.mono {slot : ℕ → ℕ} {Pps Qps : ℕ → Tree → Prop} (h : ∀ j t, Pps j t → Qps j t) :
    ∀ m j (t : Tree), LpFrom slot Pps m j t → LpFrom slot Qps m j t
  | 0, _, _, h' => h'.elim
  | m + 1, j, _, ⟨σ, bufs, ks, e, ho, hK⟩ =>
    ⟨σ, bufs, ks, e, ho, kidsT_imp hK (.cons (h j) (.cons (LpFrom.mono h m (j + 1)) .nil))⟩

/-- **Raw leanPCS statement `i`'s slot is `coveragePlan`'s direct slot.** -/
theorem rawPD_slot {i : ℕ} (hi : i < (hRawP s w).length) :
    (slotsOf (pPlan s w)).getD i 0 = (pPlan s w).directSlots.getD i 0 := by
  obtain ⟨hk', hs, e, -⟩ := plan_raw s.claims.leanPcs ((hRawP s w).map (·.1))
    (w.children.map (·.statement.claims.leanPcs)) (k := i) (by simpa using hi)
  exact (List.getD_eq_getElem _ _ hs).trans (e.trans (List.getD_eq_getElem _ _ hk').symm)

/-- **`MainGoalsRE.rawP`**: `main_loop5` on an honest run within its words, from `verify_lean_pcs_statement`'s
completeness `hLeanPcsC`: each statement's tree of `T` on its claims within `B` of them, the loop's tree popping `q.pr`,
the honest pushes' raw leanPCS segment, every node exact. -/
theorem mainGoalsRE_rawP {T : List OpenedLeanPcsClaim → Tree → Prop} {B : List OpenedLeanPcsClaim → ℕ}
    (hLeanPcsC : LeanPcs.LeanPcsCompleteW fs cert Hints.leanPcsStatementHints T B)
    (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SB SK : FnId → ℕ} {Bv : ℕ → ℕ}
    {Pvs : ℕ → Tree → Prop} {q : MainPops} (hq : ∀ rd, q.pr rd = pRawPops s w)
    (h0 : (hm fs fp iv s w).nrp ≠ 0) :
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop5» (hLmain fs fp iv s w) ((hm fs fp iv s w).lpArgs 1) (Returns [])
      (mainPredsHP fs SB SK (fun j => B (hWj s w j)) Bv (fun j => T (hWj s w j)) Pvs iv s w q).withExact.Pr
      (mainBsH fs SB SK (fun j => B (hWj s w j)) Bv s w).Br := by
  have hpos : 0 < (hRawP s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawP s w).length ≤ rP s w := pRaw_le hl.leanPcsStatementsHeld
  have hwj : ∀ j < (hRawP s w).length, (rawPD fs fp hn (hRawP s w)[0]).wj j = hWj s w j := fun j hj => by
    rw [hWj_of_lt hj]
    exact congrArg Prod.snd (List.getD_eq_getElem _ _ hj)
  have hG : RawLeanPcsGoalsTBR fs cert (rawPD fs fp hn (hRawP s w)[0])
      (fun rd j t => (T (hWj s w j) t ∧ SameStreams (t.pops coreProgram rd) (Hints.leanPcsStatementHints (hWj s w j))) ∧
        t.Every (ExactAt coreProgram rd)) (fun j => B (hWj s w j)) := by
    intro j hj
    have h := rawLeanPcsGoalsTBR_of_complete hLeanPcsC (rawPD fs fp hn (hRawP s w)[0]) j hj
    beta_reduce at h ⊢
    rw [hwj j hj] at h
    exact h
  have h := rawP_completeAtTBR fs cert (rawPD fs fp hn (hRawP s w)[0]) (by omega)
    (by simp only [B1.Digest.slotCells]; omega) hG h0
  have hP1 : 1 ≤ rP s w := by omega
  have e : (hm fs fp iv s w).lpArgs 1 = [1, gen ^ (hRawP s w).length, gen ^ (B1.Digest.slotCells * (rP s w - 1)),
      B1.Digest.markE * gen ^ ((hRawX s w).length + (hRawS s w).length),
      gen ^ hPos iv s w fs fp 2, gen ^ etB (mK0 (hData iv s w) fs fp) * gen ^ winTabAt] := by
    rw [← lastG_eq hP1, MainIn.lpArgs, hm_tabsW, hTab, pow_add (a := gen) (etB (mK0 (hData iv s w) fs fp))]
    rfl
  rw [e]
  have hlen := plan_raw_length s.claims.leanPcs (w.rawLeanPcs.map (·.1)) (w.children.map (·.statement.claims.leanPcs))
  rw [List.length_map] at hlen
  refine h.monoValid fun rd _ _ t rets _ hv htot hT => ⟨⟨⟨?_, htot⟩, ?_⟩, ?_⟩
  · exact LpFrom.mono (fun _ _ h => h.1.1) _ _ t hT
  · rw [hq]
    exact lpFrom_pops_honest (hRawP s w) (pPlan s w).directSlots hlen.ge (fun i hi => rawPD_slot hi)
      (fun i hi t ht => by rw [← hWj_of_lt hi]; exact ht.1.2) (by omega) rfl hv hT
  · exact lpFrom_every (fun _ _ h => h.2) _ _ t _ _ hv hT

end
end LeanVM.Guest.B1.Main
