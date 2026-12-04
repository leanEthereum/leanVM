/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmkAll

  **`TmK` from its stops at the rows' last exit**: with `HJ` (the rows' buffer and the frame at the rows' entry) and
  `RW` after every row, `TmK`'s `Ok` and `Err` conjuncts hold (`tmk_ok` with `tr_move`, `tmk_err`), the stops
  `TmS` left to the caller, and the terminal's top within `τ + D` from the rows' and the tables' costs (`hbudT`).

  ## Main results

  * `TmS`, `tcost_le`, `tmk_rw`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TrMove

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.Model LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript (Apart)
open Rv64mc.ProofF.Layout.TableConstraints (constraintsP)
open Rv64mc.ProofF.Layout.FormEval (FormFail)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

/-- **`TmK`'s stops**: its first four conjuncts, each where the transcript is checked (`ck`). -/
def TmS (env : EnvH) (p : Lprog (Op Reg) Reg) (L : Link) (Q : State rvIsa → Prop) (top : Word) (regs : Reg → Word)
    (m M' : MachineState) (tables : List Model.TableRust) (rows : List (List E × List E))
    (busForms : List (List Form)) (ws cps fps : List E) (wp rp : Word) (lv' : List Hole) (τ' : Nat)
    (ck : Bool) (bss : Nat → List (List Hole)) : Prop :=
  let c := tfj L regs m M' tables rows busForms ws cps fps wp rp lv' τ' top bss
  (ck = true → ∀ k (hk : k < c.X.length) r M fr st r' m', r' .x10 = 2 →
    (¬ Room env.alloc (ttau c k) (constraintsP c.X[k].1.1.1 r M) ∨
      (c.X[k].1.1.1.opcode = 4 ∧ c.X[k].1.1.2.2.length ≤ 13)) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
  ∧ (ck = true → ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 ∧ 0 < c.X[k].1.2.length ∧
    ¬ Room env.alloc (ttau c k + (if c.X[k].1.1.1.opcode = 4 then alignSize 32 else 0))
      (alignSize (16 * c.X[k].1.2.length)) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
  ∧ (ck = true → ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 →
    (∃ j, ∃ hj : j < c.X[k].1.2.length, FormFail c.X[k].1.2[j] c.X[k].1.1.2.2) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
  ∧ (ck = true → ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 →
    Model.dotRust c.fps (vals c k hk) = none →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)

/-- A table's terminal cost as `tableSumcheckP` charges it. -/
def tcostT (x : Model.TableRust × List Form) : Nat :=
  (if x.1.opcode = 4 then alignSize 32 else 0) + allocP (GenF.Layouts.E.byteSize * x.2.length)

/-- **The terminal's cost is at most `tableSumcheckP`'s terminal sum.** -/
theorem tcost_le : ∀ (tables : List Model.TableRust) (rows : List (List E × List E)) (busForms : List (List Form))
    (ws : List E), ((((tables.zip rows).zip busForms).zip ws).map tcost).sum ≤
      ((tables.zip busForms).map tcostT).sum
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | _ :: _, _ :: _, [], _ => by simp
  | _ :: _, _ :: _, _ :: _, [] => by simp
  | t :: ts, r :: rs, f :: fs, w :: ws => by
    have ih := tcost_le ts rs fs ws
    have e : tcost (((t, r), f), w) = tcostT (t, f) := rfl
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, e]
    omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **`TmK` after the last row** from its stops: `HJ` at the rows' entry `M0` (the weights' block `wb` over `lv3`),
`RW` after all the rows at `Mr`, the transcript's proof address kept to `M0`, the frame's words at `Mr`, and the
budget `hbudT` (the rows' top `τR`, then each row's and each table's cost, within `τ + D`). -/
theorem tmk_rw (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0) {regs : Reg → Word}
    {m : MachineState} (hx2 : regs .x2 = top) {live bs : List Hole} {τ D : Nat} {tables : List Model.TableRust}
    {heights : List Nat} {busForms : List (List Form)} {cps fps eqp : List E} {target : E} {t : Model.TState}
    (hpre : TranscSlotPre env live bs top (trAddr regs m) (regs .x10) GenF.Layouts.ResultTableEvaluations.byteSize t
      m)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ D
      (TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m r' m') m')
      (HeapW env live [] TableSumcheckOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {ch : List E} {cv : E} {t₁ : TState}
    (hrun : (TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, cv), t₁))
    (hop : ∀ tb ∈ tables, tb.opcode < 6) (hc : (tables.map Model.TableRust.nConstraints).sum ≤ cps.length)
    {ws : List E} (hws : ws = Model.tableWeightsRust tables.length heights eqp ch.reverse)
    (hwl : ws.length = tables.length) {cl : Word × Word} (hcl : cl = Model.limbs cv)
    (hT58 : tables.length < 2 ^ 58) (hn60 : maxHeight heights ≤ 0x0555555555555555) {pp wp rp : Word}
    {lv3 : List Hole} (hl3 : ∀ b ∈ live, b ∈ lv3)
    (hlv3 : ∀ b ∈ lv3, b ∈ live ∨ 0 < maxHeight heights ∧ b = ⟨pp.toNat, alignSize (16 * maxHeight heights)⟩)
    (hpp : 0 < maxHeight heights → (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ : Hole) ∈ lv3 ∧
      (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ : Hole) ∉ live)
    (hlnd : live.Nodup) {τw τR : Nat} {M5 M0 : MachineState} {TW A : Word}
    (hJ : HJ env (TrOut regs m) live (⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3) τw top ret regs m M5
      tables.length heights.length rp M0)
    (hpq : proofAddr M0 (trAddr regs m) = proofAddr m (trAddr regs m))
    {r' : Reg → Word} {Mr : MachineState} {lv' : List Hole} {t' : TState} {rows : List (List E × List E)}
    {ebs : List (List Hole)}
    (hRW : RW env (TrOut regs m) live top ret regs m (rf0 regs m tables heights rp pp TW A ch.reverse t₁ bs
      (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3) τR M0)
      (tables.zip heights).length r' Mr lv' t' rows ebs)
    (f128 : Mr.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 tables.length)
    (f120 : Mr.getMem (top + 18446744073709551496#64) = rp)
    (f512 : Mr.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 tables.length)
    (f520 : Mr.getMem (top + 18446744073709551096#64) = wp)
    (f552 : Mr.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 (maxHeight heights))
    (f544 : Mr.getMem (top + 18446744073709551072#64) = pp)
    (hbudT : τR + ((tables.zip heights).map rcost).sum + ((tables.zip busForms).map tcostT).sum ≤ τ + D)
    (hT0 : 0 < tables.length) {bss : Nat → List (List Hole)}
    (hS : TmS env p L Q top regs m Mr tables rows busForms ws cps fps wp rp lv'
      (rtau (rf0 regs m tables heights rp pp TW A ch.reverse t₁ bs
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3) τR M0)
        (tables.zip heights).length) t'.checked bss) :
    TmK env p i L Q ret top rest live regs m Mr tables rows busForms ws cps fps wp rp lv'
      (rtau (rf0 regs m tables heights rp pp TW A ch.reverse t₁ bs
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3) τR M0)
        (tables.zip heights).length) t' cl bss := by
  obtain ⟨-, hJb, hJt, -, -, -, -, hM0, -⟩ := hJ
  obtain ⟨-, -, -, -, -, -, -, hMr, hl0, -, f112, hperm, hnl, hR, hrl, hTx, hpa, hrk⟩ := hRW
  replace hR : RowsOk Mr rp rows ebs := hR
  replace hTx : TranscriptAtH env Mr (trAddr regs m) t' bs := hTx
  have hW := hMr.2.2.2.2.1
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hlay := env.layout
  have hr : ((tables.zip heights).mapM (rowStep ch.reverse)).run t₁ = some (rows, t') := by
    rw [← rowsK_full]; exact hrk
  have hnd0 := hM0.nodup
  have hrb3 := (List.nodup_cons.1 hnd0).1
  have hwb3 := (List.nodup_cons.1 (List.nodup_cons.1 hnd0).2).1
  have hrbn : (⟨rp.toNat, alignSize (48 * tables.length)⟩ : Hole) ∉ live := fun h =>
    hrb3 (List.mem_cons_of_mem _ (hl3 _ h))
  have hwbn : (⟨wp.toNat, alignSize (16 * tables.length)⟩ : Hole) ∉ live := fun h => hwb3 (hl3 _ h)
  have hlv : ∀ b ∈ live, b ∈ lv' := fun b hb =>
    hl0 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hl3 b hb)))
  have hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 :=
    fun b hb => hMr.blk (hlv b hb)
  have hS' := tslot_mk hW hroom hpre
  have h48 := le_alignSize (48 * tables.length)
  have hwl' : ((tables.zip rows).zip busForms).length ≤ ws.length := by simp only [List.length_zip, hwl]; omega
  have hpa' : proofAddr Mr (trAddr regs m) = proofAddr m (trAddr regs m) := hpa.trans hpq
  have hkr : ∀ y, ¬ MayWriteH env.stackLimit env.alloc live [] top (TrOut regs m) y → Mr.getMem y = m.getMem y :=
    fun y hy => hMr.2.1 y (by rw [hx2]; exact hy)
  have hD : dAll Mr (rp + 32#64) rows.length = ebs.flatten := by
    rw [dAll_rows hR _ le_rfl, List.take_of_length_le (by rw [hR.1])]
  have hnl' : ∀ b ∈ ebs.flatten, b ∉ live := fun b hb hbl =>
    hnl b hb (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hl3 b hbl)))
  have hbud : ttau (tfj L regs m Mr tables rows busForms ws cps fps wp rp lv' (rtau (rf0 regs m tables heights rp pp
      TW A ch.reverse t₁ bs (⟨rp.toNat, alignSize (48 * tables.length)⟩ ::
        ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3) τR M0) (tables.zip heights).length) top bss)
      (tfj L regs m Mr tables rows busForms ws cps fps wp rp lv' (rtau (rf0 regs m tables heights rp pp
        TW A ch.reverse t₁ bs (⟨rp.toNat, alignSize (48 * tables.length)⟩ ::
          ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3) τR M0) (tables.zip heights).length) top bss).X.length ≤
        τ + D := by
    have h1 := tcost_le tables rows busForms ws
    simp only [ttau, rtau, rf0, tfj, tf0, List.take_length]
    omega
  refine ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, ?_, ?_⟩
  · exact tmk_ok hp hL hroom h16 hx2 hk hrun hr hop hc hws hwl' hcl hT0 hT58 (by omega) hn60 hMr.nodup hperm hnl
      hl3 hlv3 (fun h => (hpp h).2) (fun h => (hpp h).1) hlnd hrbn hwbn hR (by rw [hrl, List.length_zip]; omega)
      f128 f120 (by rw [f112, hrl]) f512 f520 f552 f544 hS'.q0 hS'.q8 hS'.q16
      (fun M'' h1 h2 => tr_move hae hpre hW hblk hS'.sw hTx hpa' hkr (by rw [hx2] at h1; exact h1) h2) hbud
  · refine tmk_err hp hL hroom h16 hx2 hk hrun hr hop hc hws hwl' hcl hT0 hT58 hn60 hMr.nodup ?_ ?_ hl3 hlv3
      (fun h => (hpp h).2) hrbn hwbn f128 f512 f520 f552 f544 hlnd
    · rw [hD]; exact hperm
    · rw [hD]; exact hnl'

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tmk_rw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tmk_rw

end Rv64mc.ProofF.Bus.TableSumcheck
