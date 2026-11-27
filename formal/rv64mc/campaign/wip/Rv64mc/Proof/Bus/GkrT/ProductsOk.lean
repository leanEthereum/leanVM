/-
  Rv64mc.Proof.Bus.GkrT.ProductsOk (unfinished, outside the library)

  `verify_gkr_grand_products`' products part from the children collected (instruction 202, `DInv k`): the executor
  run of `pr_ok` builds (`stop [850, 856, 574, 508, 546]`, about 5 s) and leaves ten goals, closed here by `sorry`.
  What each needs is in `campaign/wip/README.md`. The continuations at 508 (the products' loop, `QInv`) and 546
  (`poly_eval` and the comparison) are not stated yet: `hG` stands for both until they are.
-/

import Rv64mc.Proof.Bus.GkrT.Products

namespace Rv64mc.Proof.Bus.GkrT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option rv_sym.heap true in
/-- **The checks and the products' setup**: from the children collected (instruction 202) to an error's stores
    (425, 428), the replay's skip (287), the products' loop (254) or no children (273). -/
theorem pr_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR : Nat} (hnA : 416 + needA ≤ need) (hnH : 416 + needH ≤ need)
    (hnR : 416 + needR ≤ need) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (k : Nat)
    (hG : ∀ R M, GInv env ret top regs m layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, DInv env ret top regs m layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h9, hl0, h18, h19, h23, hk3, ⟨hB, h30, h68, hV⟩, hBl, hCh⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hrs' := rs_sealed (ret := ret) hrs hC.tO hlim hW.top_le h16 k
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 k := ⟨h2, h8, h9, h18, h19, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hwT := hB.2.1.2.1
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hV (And.intro hBl hCh)))))
  clear hB h2 h8 h9 h18 h19 h23 h30 h68 hV hBl hCh
  rv_introT hR
  rv_symT hp stop [850, 856, 574, 508, 546] with [hL, hlim] using [hac, hhe, hrs']
  all_goals sorry

end Rv64mc.Proof.Bus.GkrT
