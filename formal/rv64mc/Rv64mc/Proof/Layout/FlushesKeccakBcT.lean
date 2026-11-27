import Rv64mc.Proof.Layout.FlushesKeccakMidT
import Rv64mc.Proof.Layout.KeccakCellLanesT

namespace Rv64mc.Proof.Layout.FlushesKeccakBcT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesSetT (BCPre BCPost)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakPushT
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

set_option rv_sym.heap true in
theorem pBC {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB : Nat} (hnB : 1248 + needB ≤ need)
    (hbc : HoldsT env p L.bytecode.idx needB (BCPre env) (BCPost env) PairT.OutT AbortStop)
    (hcl : KeccakCellLanesT.CellLanesSafeT env p L.keccakCellLanes.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} :
    PCont env p i Q ret top rest regs m B N 12 12#64 359 (fun R => R .x22 = 13#64) := by
  intro R M r2 r9 r8 r22 hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.2.1 hP.1.1.1
  replace hP : True → PMem env top ret regs m B N 12 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [439] with [hL, hnB] using [hbc, hcl]
  all_goals trace_state
  all_goals sorry

end Rv64mc.Proof.Layout.FlushesKeccakBcT
