/-
  Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Entry

  `linear_transpose`'s first part, labels 0 to 31: the prologue (six saved registers, a frame of `30816` bytes), the
  length check (`assert_eq!(w.len(), BITS)`, whose failure is `assert_failed`'s abort, `LtFail`), `g` zeroed by
  `memset`, and the fill's first lane's registers, to the outer head (label 32, index 64).

  ## Main results

  * `entry`
-/

import Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Fill

namespace Rv64mc.ProofF.Keccak.LinearTranspose

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.Keccak.LinearTransposeE (Link tmpl)
open Rv64mc.ProofF.Keccak.Callees (ESliceH MemsetGH)
open Rv64mc.Proof.Runtime.SavedT (Saved)

/-- A store at another offset from the same base. -/
theorem getMem_setMem_off {M : MachineState} {t c d v : Word} (h : c ≠ d) :
    (M.setMem (t + d) v).getMem (t + c) = M.getMem (t + c) :=
  MachineState.getMem_setMem_ne fun he => h ((BitVec.add_right_inj t).1 he)

/-- A frame on the stack keeps the static data. -/
theorem static_of_stk {env : EnvH} {top : Word} {m M : MachineState} (hf : FrameW (StkW env top) m M)
    (hs : env.Static m) : env.Static M :=
  env.static_frame m M (fun a _ h2 => hf a fun h => by have := env.layout; unfold StkW at h; omega) hs

/-- A slot `top - k` of the frame is on the stack below `top`. -/
theorem stk_slot {env : EnvH} {top : Word} (c : Word) (k : Nat) (hc : c.toNat + k = 2 ^ 64)
    (hk : env.stackLimit.toNat + k ≤ top.toNat) : StkW env top (top + c) := by
  unfold StkW; rw [toNat_off hc (by omega)]; omega

set_option rv_sym.heap true in
/-- **The prologue, the length check and `g`'s `memset`**, to the fill's outer head at lane `0`, or the abort of
`assert_eq!` where `w` has not `1600` elements. -/
theorem entry (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needA : Nat} (hnM : 30816 + needM ≤ need) (hnA : 30816 + needA ≤ need)
    (hms : MemsetGH env p L.memset.idx needM) (haf : AbortsH env p L.assertFailedUsizeUsize.idx needA)
    (ws : List E) {live own : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hpre : HoldsTH.pre env need (fun regs m => LtPre env ws live own τ regs m ∧ HeapPre env.alloc live own τ m)
      ret top regs m)
    (hstop : ws.length ≠ 1600 → ∀ fr st r' m', r' .x10 = 2 → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ws.length = 1600 → ∀ R M, RegsO L top regs R 0 → KS env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨⟨-, hsl, -⟩, -⟩, hal⟩, hW⟩ := hpre
  subst hra hsp
  have hlimit := hW.stackLimit_ge
  have htl := hW.top_le
  have hlim : env.stackLimit.toNat + 30816 ≤ (regs .x2).toNat := by omega
  have hlen : regs .x12 = 1600#64 → ws.length = 1600 := fun h => by
    have e := hsl.1.1
    rw [h, List.length_map] at e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    have : ws.length < 2 ^ 64 := by
      have := hsl.1.2.1; simp only [List.length_map, Layouts.E.byteSize] at this; omega
    omega
  rv_symTH hp stop [64] with [hL, hlim] using [hms, haf]
  · exact hstop fun h => hc (by rw [hsl.1.1, List.length_map, h])
  · -- the memory after the prologue's stores and `memset`
    have e30816 : (regs .x2 + 18446744073709520800#64).toNat = (regs .x2).toNat - 30816 :=
      toNat_off rfl (by omega)
    have e30792 : (regs .x2 + 18446744073709520824#64).toNat = (regs .x2).toNat - 30792 :=
      toNat_off rfl (by omega)
    have hK1 : KS env (regs .x1) (regs .x2) regs m
        ((((((((m.setMem (regs .x2 + 18446744073709551608#64) (regs .x1)).setMem
          (regs .x2 + 18446744073709551600#64) (regs .x8)).setMem
          (regs .x2 + 18446744073709551592#64) (regs .x9)).setMem
          (regs .x2 + 18446744073709551584#64) (regs .x18)).setMem
          (regs .x2 + 18446744073709551576#64) (regs .x19)).setMem
          (regs .x2 + 18446744073709551568#64) (regs .x20)).setMem
          (regs .x2 + 18446744073709520816#64) (regs .x12))) := by
      have hf : FrameW (StkW env (regs .x2)) m
          ((((((((m.setMem (regs .x2 + 18446744073709551608#64) (regs .x1)).setMem
            (regs .x2 + 18446744073709551600#64) (regs .x8)).setMem
            (regs .x2 + 18446744073709551592#64) (regs .x9)).setMem
            (regs .x2 + 18446744073709551584#64) (regs .x18)).setMem
            (regs .x2 + 18446744073709551576#64) (regs .x19)).setMem
            (regs .x2 + 18446744073709551568#64) (regs .x20)).setMem
            (regs .x2 + 18446744073709520816#64) (regs .x12))) := by
        rv_frameW
        all_goals first
          | exact stk_slot _ 8 rfl (by omega) | exact stk_slot _ 16 rfl (by omega)
          | exact stk_slot _ 24 rfl (by omega) | exact stk_slot _ 32 rfl (by omega)
          | exact stk_slot _ 40 rfl (by omega) | exact stk_slot _ 48 rfl (by omega)
          | exact stk_slot _ 30800 rfl (by omega)
      refine ⟨?_, hf, static_of_stk hf hst, rfl⟩
      simp (disch := decide) only [Saved, getMem_setMem_off, MachineState.getMem_setMem_eq,
        and_true]
    refine hk (hlen hc) _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      by rw [Tactic.rf_get_x11, BitVec.add_assoc, BitVec.add_assoc]; rfl, rfl, rfl, rfl⟩
      (hK1.call (by omega) hret2_14 (fun a ha => ?_) hret2_15 (by rw [hret2_18]))
    rcases ha with ha | ha
    · rw [e30816] at ha; omega
    · simp only [e30792, show (25600#64 : Word).toNat = 25600 from rfl] at ha; omega

end Rv64mc.ProofF.Keccak.LinearTranspose
