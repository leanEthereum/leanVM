/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmkErr

  **`TmK`'s `Err(TableSumcheckTerminal)` exit discharged**: from the sumcheck's and the rows' runs, the weights
  `tableWeightsRust`'s, the claim `cv`'s limbs and the blocks in use at the rows' exit, the terminal's `Err` return
  meets `TableSumcheckPost` (`te_post`, the blocks left the caller's by `ns_mem`, the panic ruled out by `tok_terms`).

  ## Main results

  * `tmk_err`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TePost
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TOkFail
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TermJoin

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **`TmK`'s `Err` exit** (its last conjunct) for the rows `rows` of the sumcheck's challenges `ch` and the
transcript `t'` after them, the weights `ws` the Model's, the claim `cl` the limbs of the sumcheck's `cv`, and the
blocks `lv'` at the rows' exit the rows' blocks, the rows' buffer, the weights' block and `lv3` (`ns_mem`'s). -/
theorem tmk_err (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {regs : Reg → Word} {m : MachineState} (hx2 : regs .x2 = top) {live : List Hole}
    {τ Dd : Nat} {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {cps fps eqp : List E} {target : E} {t : Model.TState} {bs : List Hole}
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ Dd
      (TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m r' m') m')
      (HeapW env live [] TableSumcheckOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {ch : List E} {cv : E} {t₁ t' : TState} {rows : List (List E × List E)}
    (hrun : (TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, cv), t₁))
    (hr : ((tables.zip heights).mapM (rowStep ch.reverse)).run t₁ = some (rows, t'))
    (hop : ∀ tb ∈ tables, tb.opcode < 6) (hc : (tables.map TableRust.nConstraints).sum ≤ cps.length)
    {ws : List E} (hws : ws = tableWeightsRust tables.length heights eqp ch.reverse)
    (hwl : ((tables.zip rows).zip busForms).length ≤ ws.length) {cl : Word × Word} (hcl : cl = Model.limbs cv)
    {M' : MachineState} {wp rp pp : Word} {n : Nat} {lv' lv3 : List Hole} {τ' : Nat}
    {bss : Nat → List (List Hole)} (hT0 : 0 < tables.length) (hT58 : tables.length < 2 ^ 58)
    (hn60 : n ≤ 0x0555555555555555) (hnd' : lv'.Nodup)
    (hperm : lv'.Perm (dAll M' (rp + 32#64) rows.length ++ (⟨rp.toNat, alignSize (48 * tables.length)⟩ ::
      ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)))
    (hDl : ∀ b ∈ dAll M' (rp + 32#64) rows.length, b ∉ live) (hl3 : ∀ b ∈ live, b ∈ lv3)
    (hlv3 : ∀ b ∈ lv3, b ∈ live ∨ 0 < n ∧ b = ⟨pp.toNat, alignSize (16 * n)⟩)
    (hpp : 0 < n → (⟨pp.toNat, alignSize (16 * n)⟩ : Hole) ∉ live)
    (hrbn : (⟨rp.toNat, alignSize (48 * tables.length)⟩ : Hole) ∉ live)
    (hwbn : (⟨wp.toNat, alignSize (16 * tables.length)⟩ : Hole) ∉ live)
    (f128 : M'.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 tables.length)
    (f512 : M'.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 tables.length)
    (f520 : M'.getMem (top + 18446744073709551096#64) = wp)
    (f552 : M'.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 n)
    (f544 : M'.getMem (top + 18446744073709551072#64) = pp) (hlnd : live.Nodup) :
    let c := tfj L regs m M' tables rows busForms ws cps fps wp rp lv' τ' top bss
    t'.checked = true → (∀ k, TOk c k) → Model.limbs (tacc c c.X.length).1 ≠ cl → ∀ r' M'',
      r' .x2 = top + 18446744073709551040#64 →
      Mx env (TableSumcheckOut regs m) live (tailLv top M' rp (BitVec.ofNat 64 (16 * tables.length))
        ((dAll M' (rp + 32#64) rows.length).foldl List.erase lv'))
        (ttau c c.X.length) top ret regs m M'' →
      M''.getMem (regs .x10) = 18446744073709551615#64 → M''.getMem (regs .x10 + 8#64) = 14#64 →
      At p i Q ret top rest 3042 r' M'' := by
  intro c hck hO hne r' M'' h2 hM s0 s8
  have hX : c.X = ((tables.zip rows).zip busForms).zip ws := rfl
  have hmem := ns_mem (M := M') (top := top) (rp := rp) (wp := wp) (pp := pp) (x18 := 0#64) (pB := ⟨0, 0⟩)
    (pb := []) (lv := lv') (D := dAll M' (rp + 32#64) rows.length) (live := live) hT0 hT58 hn60 hnd'
    (List.Perm.refl _) (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
    (fun h => absurd rfl h) hperm hDl hl3 hlv3 hpp hrbn hwbn f128 f512 f520 f552 f544
  have e0 : (blkL 0#64 ⟨0, 0⟩).foldl List.erase lv' = lv' := by simp [blkL]
  simp only [e0] at hmem
  refine te_post hp hL hroom h16 hx2 hk hrun hr hck hop hc (tok_terms hX hwl hO) ?_ h2 hM hlnd hmem s0 s8
  rw [← hws, ← hcl]
  have et : tacc c c.X.length = (((tables.zip rows).zip busForms).zip ws).foldl (termStep cps fps) (0, 0) := by
    simp only [tacc, List.take_length, hX]; rfl
  rw [← et]
  exact hne

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tmk_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tmk_err

end Rv64mc.ProofF.Bus.TableSumcheck
