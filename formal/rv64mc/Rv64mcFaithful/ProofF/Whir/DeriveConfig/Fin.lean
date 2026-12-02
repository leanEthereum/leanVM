/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfig.Fin

  `derive_config`'s epilogue (labels 26 to 40): the saved registers restored, the frame popped, the return, which
  gives the contract's postcondition from `FinS`.

  ## Main results

  * `fin`
-/

import Rv64mcFaithful.ProofF.Whir.DeriveConfig.Defs

namespace Rv64mc.ProofF.Whir.DeriveConfig

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Whir.DeriveConfig (Link tmpl)

set_option rv_sym.heap true in
/-- **The epilogue** (label 26): the return, with the contract's postcondition. -/
theorem fin {env : EnvH} {p : Lprog (Op Reg) Reg} {i needG : Nat} {L : Link} {live : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i needG L live τ Q ret top rest regs m) :
    ∀ R M, FinS env live τ top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 52, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hF
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  obtain ⟨h2, ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hfr, hst, hcd⟩, hpost⟩ := hF
  have hR := h2
  have hX : True → _ := fun _ => hpost
  clear hpost
  rv_introT hR
  rv_symTH hp with [hL]
  exact E.hk _ _ ⟨⟨⟨rfl, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hfr, hst, hX trivial⟩, hcd⟩

end Rv64mc.ProofF.Whir.DeriveConfig
