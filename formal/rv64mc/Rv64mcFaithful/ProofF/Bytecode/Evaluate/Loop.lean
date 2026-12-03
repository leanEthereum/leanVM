/-
  Rv64mcFaithful.ProofF.Bytecode.Evaluate.Loop

  **`Bytecode::evaluate`'s loops composed** (labels 94 to 670): from the outer head (label 160, `HO`) to the exit
  (label 691, `HX`), by induction on the blocks left; per block the outer head (`Outer.outer_step`), the member loop
  (`Member.mem_loop`) and the weight (`Weight.weight_step`).

  ## Main results

  * `outer_loop`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Member
import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Outer
import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Weight

namespace Rv64mc.ProofF.Bytecode.Evaluate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (ClmulC)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.Evaluate (Link tmpl)

/-- **The outer loop**, from the head of block `k` to the exit, by induction on the blocks left. -/
theorem outer_loop {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {M1 : MachineState} {bc : Model.BytecodeRust} {pt : List E} {c : Cs}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needB needC : Nat}
    (hB : AbortsH env p L.panicBoundsCheck.idx needB) (hC : ClmulC env p L.clmul.idx needC)
    (hW : WindowsH env top M1) (hroomB : env.stackLimit.toNat + 0x1d0 + needB ≤ top.toNat)
    (hroomC : env.stackLimit.toNat + 0x1d0 + needC ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hstop : StopE p Q bc pt) (hD : Dt env top M1 bc pt c)
    (hX : ∀ r M, HX env top M1 bc pt c r M → At p i Q ret top rest 1382 r M) :
    ∀ (d k : Nat) (r : Reg → Word) (M : MachineState), nZ bc pt - k = d → HO env top M1 bc pt c k r M →
      At p i Q ret top rest 320 r M
  | 0, _, _, _, hd, hH => absurd hH.2.2.2.2.1 (by omega)
  | d + 1, k, r, M, hd, hH =>
    have hw : ∀ (hk : k < nZ bc pt) r' M', HW env top M1 bc pt c k hk r' M' → At p i Q ret top rest 192 r' M' :=
      fun hk r' M' hH' => weight_step hp hL hC hW hroomC h16 hD hk hH'
        (fun r'' M'' hO => outer_loop hp hL hB hC hW hroomB hroomC h16 hstop hD hX d (k + 1) r'' M'' (by omega) hO)
        hX
    outer_step hp hW (by omega) h16 hD hH
      (fun hk r' M' hH' => mem_loop hp hL hB hW hroomB h16 hstop hD hk (hw hk) _ 0 r' M' rfl hH') hw

end Rv64mc.ProofF.Bytecode.Evaluate
