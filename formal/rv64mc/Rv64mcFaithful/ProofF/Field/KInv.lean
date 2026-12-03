/-
  Rv64mcFaithful.ProofF.Field.KInv

  **`<verifier::field::K>::inv` meets `KInvC`** over any program holding its template, from `clmul`'s `ClmulC`; and
  at the faithful image (`total_image`), from `clmul`'s class mask in `env.data` alone.

  The image computes `Model.kInv` by its Itoh-Tsujii chain (`Defs.lean`'s `t2` to `t63`): it builds `spread`'s masks
  in `s2` to `s7` at the prologue, inlines every square (`KInvBlocks`), calls `clmul` for every product and reduces
  it inline. The map, by instruction (the template's program counter is twice it):

  | instructions | part | what |
  | --- | --- | --- |
  | 0 to 148 | `total` | prologue, masks; `t2 = a^2 a`, `t3 = t2^2 a` (two calls) |
  | 149 to 291 | `Squares.part1` | `t6 = t3^(2^3) t3` (one call) |
  | 292 to 420 | `Squares.part2` | three squares of `t6` |
  | 421 to 564 | `Squares.part3` | three more, `t12 = t6^(2^6) t6` (one call) |
  | 565 to 626 | `Loops.loop1` | twelve squares, `t24` (one call) |
  | 627 to 686 | `Loops.loop2` | twenty-four squares, `t48` (one call) |
  | 687 to 790 | `Loops.loop3` | twelve squares, `t60` (one call), its first square |
  | 791 to 947 | `Tail.tail` | two squares, `t63` (one call), its square, the epilogue |

  Each part is one executor run from a cut (`Cut`) to the next, stopped after every square and every reduced product
  to name the register by its Model value (`total_upd`).

  ## Main results

  * `fromT3`: the run from instruction 149, the parts composed
  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Field.KInv.Squares
import Rv64mcFaithful.ProofF.Field.KInv.Loops
import Rv64mcFaithful.ProofF.Field.KInv.Tail
import Rv64mcFaithful.ProofF.Field.Clmul

namespace Rv64mc.ProofF.Field.KInv

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field Rv64mc.ProofF.Shared Rv64mc.ProofF.Field.KInvBlocks
open Rv64mc.ProofF.Shared.Contracts (ClmulC KInvC)
open Rv64mc.GenF.Verifier.Field.K.Inv (Link tmpl)

/-- **The run from `t3`** (instruction 149) to the return: the parts composed. -/
theorem fromT3 {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    (hC : HoldsTH env p L.clmul.idx needC (fun _ _ => True)
      (fun regs m r' m' => Clmul.Post regs m r' m' ∧ ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a))
    (hn : 80 + needC ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hpre_2 : regs .x2 = top) (hpre_3 : env.stackLimit.toNat + need ≤ top.toNat)
    (hpre_5 : top.toNat % 16 = 0) (hpre_6 : WindowsH env top m)
    (hk : ∀ r' m', HoldsTH.post env KInv.Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) ret top
      regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) :
    ∀ v10 v11 v12 R M, Cut env m top ret regs (t3 (regs .x10)) 0xffff#64 v10 v11 v12 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 298, ret, top⟩ :: rest, R, M⟩ :=
  part1 hp hL hC hn hpre_2 hpre_3 hpre_5 hpre_6 <| part2 hp <| part3 hp hL hC hn hpre_2 hpre_3 hpre_5 hpre_6
    fun v12 R M h => loop1 hp hL hC hn hpre_2 hpre_3 hpre_5 hpre_6
      (fun R M h => loop2 hp hL hC hn hpre_2 hpre_3 hpre_5 hpre_6
        (fun v12 R M h => loop3 hp hL hC hn hpre_2 hpre_3 hpre_5 hpre_6
          (tail hp hL hC hn hpre_2 hpre_3 hpre_5 hpre_6 hk) 12 R M ⟨0, v12, rfl, by decide, h⟩)
        24 R M ⟨0, rfl, by decide, h⟩)
      12 R M ⟨0, v12, rfl, by decide, h⟩

set_option rv_sym.heap true in
/-- **`K::inv` meets `KInvC`**, with its 80 bytes of frame above `clmul`'s need: the entry's two products, then
`fromT3`. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hC : ClmulC env p L.clmul.idx needC) (hn : 80 + needC ≤ need) :
    KInvC env p i need := by
  have hC' := keepAbove hC
  rv_autoTH hp stop [156] with [hL] using [hC']
  refine total_upd .x10 (v := Model.kSq (regs .x10) 1) ?_ ?_
  · rv_mem
    rw [kSq_one, kSquare_lo]
    rfl
  rv_symTH hp stop [184] with [hL] using [hC']
  refine total_upd .x10 (v := t2 (regs .x10)) ?_ ?_
  · rv_mem
    rw [t2, baseMul_code]
  have f0 : FrameW _ _ _ := hret1_14
  have k0 := hret1_18
  have c0 := hret1_19
  rv_symTH hp stop [270] with [hL] using [hC']
  refine total_upd .x10 (v := Model.kSq (t2 (regs .x10)) 1) ?_ ?_
  · rv_mem
    rw [kSq_one, kSquare_lo]
    rfl
  rv_symTH hp stop [298] with [hL] using [hC']
  have f1 : FrameW _ _ _ := hret1_14
  refine fromT3 hp hL hC' hn hpre_2 hpre_3 hpre_5 hpre_6 hk _ _ _ _ _
    ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hret1_15, ?_,
      fun a ha => ?_⟩
  · rv_mem
    rw [t3, baseMul_code]
  · rv_frameTH
    · exact stackW_sub 80 rfl (by omega)
    · exact stackW_sub 80 rfl (by omega)
  · rw [hret1_19, c0]
    simp only [MachineState.code_setMem]
  · rw [hret1_18 a ha, k0 a ha]

open MachineChecked.RiscV.Lift in
/-- **`K::inv` of the faithful image meets `KInvC`**, for every `need` at least its own (`GenF.Needs`' 240), given
`clmul`'s class mask `0x8888…` at `0xa0000348` in `env.data`. -/
theorem total_image (env : EnvH) (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat}
    (hn : 240 ≤ need) :
    KInvC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.K.Inv need :=
  total GenF.Verifier.Field.K.Inv.tmpl_eq GenF.Verifier.Field.K.Inv.wf (Clmul.total_image env hd le_rfl) hn

end Rv64mc.ProofF.Field.KInv

/-- info: 'Rv64mc.ProofF.Field.KInv.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Field.KInv.total_image

/-- info: 'Rv64mc.ProofF.Field.KInv.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Field.KInv.total
