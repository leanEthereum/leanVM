/-
  Rv64mc.Proof.Bus.GkrL.Fin

  `GkrW.Fin`'s `Ok` path with `LivePt` carried: the `Ok`'s eight stores give `LivePt` from the point's slice `Live`
  before them (`okrL`, as `GkrW.okr_okF`), and the epilogue keeps it (`finL`, as `GkrW.fin_okF`).

  ## Main results

  * `finL`, `okrL`
-/

import Rv64mc.Proof.Bus.GkrW.Fin
import Rv64mc.Proof.Bus.GkrL.Model

namespace Rv64mc.Proof.Bus.GkrL

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Bus.GkrW
open Rv64mc.Proof.Bus.GkrT (Ctx Out PostT Ok8 ok8)
open Rv64mc.Proof.Bus.BusBalW.Head (LivePt)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option rv_sym.heap true in
/-- **The epilogue and the return**, `Post` and `LivePt` carried. -/
theorem finL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState}
    (hk : ∀ r' m', HoldsT.post env (fun r m r' m' => PostF env t r m r' m' ∧ LivePt env t r m r' m') Out ret top
      regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, FInvF env ret top regs m t R M → LivePt env t regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hL
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨⟨hR, ⟨hM, hT, hO, hP⟩, hRes⟩, hx⟩ := hI
  have hk' : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' →
      Spec.Bus.VerifyGkr.Post env t regs m R m' → LivePt env t regs m R m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩ :=
    fun r' m' ⟨hQ, hc⟩ hx' hl' => hk r' m' ⟨⟨hQ.1, hQ.2.1, hQ.2.2.1, ⟨hQ.2.2.2, hx'⟩, hl'⟩, hc⟩
  clear hk
  have hL' := PLift.up hL
  clear hL
  obtain ⟨hF, hcd, hst, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
  rv_introT hR
  rv_symT hp with [hlim]
  refine hk' _ _ ⟨⟨?_, hF, hst, hT, h2 ▸ hO, hP, hRes⟩, hcd⟩ hx hL'.down
  simp only [AbiRegs, Tactic.rf]
  exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩

set_option hygiene false in
/-- A word of the `Ok`'s eight stores read back. -/
local macro "rd8" : tactic => `(tactic| (
  simp only [Ok8, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  repeat first
    | rw [MachineState.getMem_setMem_eq]
    | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]))

/-- **The `Ok`'s eight stores give `LivePt`** from the point's slice `(v1, v2)` live before them. -/
theorem ok8_live {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {t : Model.TState}
    (hC : Ctx env top regs m)
    {v0 v1 v2 v3 v4 v5 v6 v7 : Word} {pt vs : List E} {tj : Model.TState}
    (hG : G t regs = some ((Model.ofLimbsW (v3, v4), pt, vs), tj)) (hwp : VecW env m M v0 v1 v2 pt)
    (hlv : env.Live M v1 (16 * v2.toNat)) (r' : Reg → Word) :
    LivePt env t regs m r' (Ok8 M (regs .x10) v0 v1 v2 v3 v4 v5 v6 v7) := by
  have hl := hC.wS.lt
  have hget := ok8_get (M := M) (a := regs .x10) (by omega) v0 v1 v2 v3 v4 v5 v6 v7
  have hn : env.next (Ok8 M (regs .x10) v0 v1 v2 v3 v4 v5 v6 v7) = env.next M :=
    hget _ fun h => hC.wS.ne_next h.1 h.2 rfl
  obtain ⟨hl2, he⟩ := hwp.1
  have hlt := he.1
  simp only [List.length_map, Layouts.E.byteSize] at hlt
  have hlx : v2.toNat = pt.length := by
    rw [hl2, BitVec.toNat_ofNat]; simp only [List.length_map]; omega
  have hp8 : vecPtr (Ok8 M (regs .x10) v0 v1 v2 v3 v4 v5 v6 v7) (regs .x10) = v1 := by
    unfold vecPtr; simp only [Layouts.Vec.ptr]; rd8
  unfold LivePt
  rw [show (Model.verifyGkrRust (regs .x11).toNat).run t = some ((Model.ofLimbsW (v3, v4), pt, vs), tj) from hG]
  show env.Live _ _ (Layouts.E.byteSize * pt.length)
  unfold Env.Live at hlv ⊢
  rw [hp8, hn, ← hlx]
  exact hlv

set_option rv_sym.heap true in
/-- **`Ok((count, point, values))` into the result, to the epilogue**: `Post`'s `some` case and `LivePt`, from
    the point's slice `Live`. -/
theorem okrL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hS : Spec.Bus.VerifyGkr.Pre env t regs m)
    (h2' : regs .x2 = top)
    (hfin : ∀ R M, FInvF env ret top regs m t R M → LivePt env t regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OInvF env ret top regs m t R M → env.Live M (R .x25) (16 * (R .x20).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 814, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB, hP, hV⟩, pt, vs, tj, hG, hT, hwp, hwv⟩ hlv
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  have hc0 := hB.1.2.1
  have hX := PLift.up (ok8_post (v3 := R .x27) (v4 := R .x26) (v5 := R .x21) (v6 := R .x24) (v7 := R .x23) hS h2'
    hC hlim hB hP hV hG hT hwp hwv)
  have hZ := PLift.up (ok8_live (v3 := R .x27) (v4 := R .x26) (v5 := R .x21) (v6 := R .x24) (v7 := R .x23) hC hG
    hwp hlv)
  have hY := PLift.up (ok8 (v3 := R .x27) (v4 := R .x26) hB hC hlim hP hV)
  clear hB h2 h8 hP hV hG hT hwp hwv hlv
  have hwS := hC.wS
  have haS := hC.aS
  rv_introT hR
  rv_symT hp stop [78] with [hlim]
  refine hfin _ _ ⟨⟨?_, hY.down⟩, hX.down _⟩ (hZ.down _)
  rfl

end Rv64mc.Proof.Bus.GkrL

/-- info: 'Rv64mc.Proof.Bus.GkrL.finL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrL.finL

/-- info: 'Rv64mc.Proof.Bus.GkrL.okrL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrL.okrL
