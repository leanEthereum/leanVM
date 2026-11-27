/-
  Rv64mc.Proof.Layout.FlushesKeccakT

  `flushes_keccak` (function 187) is total (`total`): it returns a `Flushes` of `Form`s at `sret` (`PostT`). The
  parts are chained from the return backwards: `fin` (label 338, pc 677: `self` copied to `sret`, the epilogue),
  `pT` (the outer test, label 214, pc 429), `inner` (the inner loop by `Total.loop` at pc 517 over the cells left,
  its body `pB1`, `pB2`, `pB3`, `pMI`, `pM`), `outer` (the outer loop by `Total.loop` at pc 439 over the passes left,
  its prefix `pO` to the inner head), `pBC`, the pushes and `pRes`; `total` runs the prologue, `state_step` and
  `alloc` (its null branch to `handle_error`) and continues with `pRes`.

  ## Main definitions

  * `cpo`

  ## Main results

  * `fin_ok`, `fin`, `pT`, `pO`, `inner`, `outer`, `ss_pre`, `ss_ok`, `al_ok`, `total`
-/

import Rv64mc.Proof.Layout.FlushesKeccakStepT

namespace Rv64mc.Proof.Layout.FlushesKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesSetT (PreT OutT)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakBcT
open Rv64mc.Proof.Layout.FlushesKeccakBodyT
open Rv64mc.Proof.Layout.FlushesKeccakStepT
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

/-- The copy of `self`'s 48 bytes to `d` (instructions 345 to 350, in their order). -/
def cpo (M : MachineState) (d top : Word) : MachineState :=
  (((((M.setMem (d + 32#64) (M.getMem (top + 18446744073709550448#64))).setMem (d + 40#64)
    (M.getMem (top + 18446744073709550456#64))).setMem d (M.getMem (top + 18446744073709550416#64))).setMem
    (d + 8#64) (M.getMem (top + 18446744073709550424#64))).setMem (d + 16#64)
    (M.getMem (top + 18446744073709550432#64))).setMem (d + 24#64) (M.getMem (top + 18446744073709550440#64))

/-- **The return's memory**: `self` copied to `sret` gives the postcondition, the frame and the static data. -/
theorem fin_ok {m M : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hF : FK env top ret regs m M) :
    (∀ r', PostT env regs m r' (cpo M (regs .x10) top)) ∧ env.Frame top (OutT regs m) m (cpo M (regs .x10) top) ∧
      env.Static (cpo M (regs .x10) top) := by
  obtain ⟨⟨ha1, ha2⟩, hal⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨hM, N, hK⟩ := hF
  set d := regs .x10 with hd
  have a8 : (d + 8#64).toNat = d.toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (d + 16#64).toNat = d.toNat + 16 := toNat_add_ofNat (by omega)
  have a24 : (d + 24#64).toNat = d.toNat + 24 := toNat_add_ofNat (by omega)
  have a32 : (d + 32#64).toNat = d.toNat + 32 := toNat_add_ofNat (by omega)
  have a40 : (d + 40#64).toNat = d.toNat + 40 := toNat_add_ofNat (by omega)
  have gM : ∀ x : Word, (x.toNat < d.toNat ∨ d.toNat + 48 ≤ x.toNat) → (cpo M d top).getMem x = M.getMem x :=
    fun x hx => by unfold cpo; repeat rw [get_ne (by omega)]
  have hn : env.next (cpo M d top) = env.next M := gM _ (.inl (by omega))
  have e : ∀ c k : Word, top + c + k = top + (c + k) := fun c k => BitVec.add_assoc ..
  have hM1 := hM.1
  have hKN := hK.2.2.1
  refine ⟨fun _ => hK.move_out (M' := cpo M d top) (d := d) (by rw [hn]) (.inr ⟨by omega, by omega⟩) hal
    (by unfold cpo; repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)]))
    (by rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl)
    (by rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl)
    (by rw [e]; unfold cpo; rw [MachineState.getMem_setMem_eq]; rfl)
    (by rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl)
    (by rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl)
    (fun x l1 => gM x (.inl (by have := hM1.2.1; omega))), ?_, ?_⟩
  · have F0 : env.Frame top (OutT regs m) m M := Tactic.frame_weaken hM1
    unfold cpo
    repeat refine Tactic.frame_out ?_ (by unfold OutT InRange; rw [← hd]; omega) (fun e => by
      have := congrArg BitVec.toNat e; omega)
    exact F0
  · unfold cpo
    repeat (first | exact hM.2.2.1 | refine Env.static_setMem_stack ?_ (by omega))

set_option rv_sym.heap true in
/-- **The return** (label 338, pc 677): `self` copied to `sret`, the saved words restored. -/
theorem fin {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709550368#64 → FK env top ret regs m M →
      M.getMem (top + 18446744073709550384#64) = regs .x10 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 677, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 hF hs
  have hWM : Windows env top M := hW.after hF.1.2.1 hF.1.1.1
  replace hF : True → FK env top ret regs m M := fun _ => hF
  rv_introT r2
  rv_symT hp
  all_goals rw [hs]
  all_goals obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, -⟩ := (hF trivial).1.2.2.2
  · rw [Tactic.rf_get_x1]; exact t1
  · obtain ⟨hPo, hFr, hSt⟩ := fin_ok hW hlim hpre h2 (hF trivial)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hFr, hSt, hPo _⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact t4
    · rw [Tactic.rf_get_x19]; exact t5
    · rw [Tactic.rf_get_x20]; exact t6
    · rw [Tactic.rf_get_x21]; exact t7
    · rw [Tactic.rf_get_x22]; exact t8
    · rw [Tactic.rf_get_x23]; exact t9
    · rw [Tactic.rf_get_x24]; exact t10
    · rw [Tactic.rf_get_x25]; exact t11
    · rw [Tactic.rf_get_x26]; exact t12
    · rw [Tactic.rf_get_x27]; exact t13
  · simp only [MachineState.code_setMem]; exact (hF trivial).1.2.1

set_option rv_sym.heap true in
/-- **The outer test** (labels 214 to 218, pc 429): after the first pass (`J = 0`) the second (pc 439), after the
    second (`J = 1`) the return (pc 677). -/
theorem pT {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {D J : Word} (hJ : J = 0#64 ∨ J = 1#64)
    (hfin : ∀ R M, R .x2 = top + 18446744073709550368#64 → FK env top ret regs m M →
      M.getMem (top + 18446744073709550384#64) = regs .x10 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 677, ret, top⟩ :: rest, R, M⟩)
    (h439 : J = 0#64 → ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = 1#64 → R .x13 = 1#64 →
      R .x22 = 13#64 →
      R .x27 = top + 18446744073709551416#64 → OMem env top ret regs m D M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x22 = 13#64 → R .x27 = top + 18446744073709551416#64 →
      IMem env top ret regs m D J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 429, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r22 r27 hI
  have hWM : Windows env top M := hW.after hI.1.1.1.2.1 hI.1.1.1.1.1
  obtain ⟨hO, hj⟩ := hI
  replace hO : True → OMem env top ret regs m D M := fun _ => hO
  have hR := And.intro r2 (And.intro r22 r27)
  rv_introT hR
  have htl := hW.top_le
  have a1216 := top_sub (top := top) (c := 18446744073709550400#64) (k := 1216) rfl (by omega)
  rcases hJ with rfl | rfl
  all_goals
    rv_symT hp stop [439, 677]
    all_goals first
      | omega
      | exact absurd (by rw [hj] at hc; exact hc) (by decide)
      | exact h439 rfl _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x10]) (by rw [Tactic.rf_get_x13])
          (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x27]) (hO trivial)
      | exact hfin _ _ (by rw [Tactic.rf_get_x2]) (hO trivial).1 (hO trivial).2.1

set_option rv_sym.heap true in
/-- **The outer prefix** (labels 219 to 237, pc 439): the pass's flag stored at `top - 1216`, its five words read,
    the first of them stored at `top - 1208`, to the inner head at cell `0` (pc 517). -/
theorem pO {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {D J : Word} (hJ : J = 0#64 ∨ J = 1#64)
    (hin : ∀ R M, IRegs top D 0 R → R .x22 = 13#64 → IMem env top ret regs m D J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 517, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = J → R .x13 = J → R .x22 = 13#64 →
      R .x27 = top + 18446744073709551416#64 → OMem env top ret regs m D M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r10 r13 r22 r27 hO
  have hWM : Windows env top M := hW.after hO.1.1.2.1 hO.1.1.1.1
  have htl := hW.top_le
  replace hO : True → OMem env top ret regs m D M := fun _ => hO
  rcases hJ with rfl | rfl
  all_goals
    have hR := And.intro r2 (And.intro r10 (And.intro r13 (And.intro r22 r27)))
    rv_introT hR
    rv_symT hp stop [517]
    obtain ⟨hF, hs, hd⟩ := hO trivial
    have q := fun c k (hc : (c : Word).toNat + k = 2 ^ 64) (hk : k ≤ 1248) => top_sub (top := top) hc (by omega)
    have a1216 := q 18446744073709550400#64 1216 rfl (by omega)
    have a1208 := q 18446744073709550408#64 1208 rfl (by omega)
    have a1224 := q 18446744073709550392#64 1224 rfl (by omega)
    have a1232 := q 18446744073709550384#64 1232 rfl (by omega)
    refine hin _ _ ⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9],
      by rw [Tactic.rf_get_x23, hd]; simp, by rw [Tactic.rf_get_x27],
      by rw [Tactic.rf_get_x8, q _ 720 rfl (by omega)]; omega,
      by rw [Tactic.rf_get_x25, q _ 1136 rfl (by omega)]; omega⟩ (by rw [Tactic.rf_get_x22])
      ⟨⟨FK.store hW hlim h16 (FK.store hW hlim h16 hF (by omega) (by omega) (.inl (by omega))) (by omega)
        (by omega) (.inl (by omega)), ?_, ?_⟩, ?_⟩
    · rw [get_ne (by omega), get_ne (by omega)]; exact hs
    · rw [get_ne (by omega), get_ne (by omega)]; exact hd
    · rw [get_ne (by omega), MachineState.getMem_setMem_eq]

/-- **The inner loop** of a pass with flag `J`, by `Total.loop` at pc 517 over the cells left after the current one,
    to the outer test. -/
theorem inner {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : DataRef.InData env [(L.d_c32_b0e6f25f, Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    {need needL needP needI needM : Nat} (hnL : 1248 + needL ≤ need) (hnP : 1248 + needP ≤ need)
    (hnI : 1248 + needI ≤ need) (hnM : 1248 + needM ≤ need)
    (hll : HoldsT env p L.layoutLimb.idx needL (LayoutLimbT.PreT env) (LPost env) SumArr3T.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmi : HoldsT env p L.memoryIf.idx needI (MemoryIfT.PreS env) (FPost env) PairT.OutT AbortStop)
    (hm : HoldsT env p L.memory.idx needM (MemoryT.PreS env) (FPost env) PairT.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) {J : Word}
    (h429 : ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x22 = 13#64 →
      R .x27 = top + 18446744073709551416#64 →
      IMem env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 429, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, n < 13 ∧ IRegs top (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) (12 - n) R ∧ R .x22 = 13#64 ∧
      IMem env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 517, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun n R M hI ih => ?_
  obtain ⟨hn, hR, r22, hI⟩ := hI
  have hk13 : 12 - n < 13 := by omega
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have NC : NCont env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) J (12 - n) :=
    ⟨fun hk1 R' M' hR' r22' hI' => ih (n - 1) R' M' (by omega)
      ⟨by omega, by rwa [show 12 - (n - 1) = 12 - n + 1 by omega], r22', hI'⟩, h429⟩
  exact pB1 hp hL hnL hll hstop hneed hW h16 hk13 (pB2 hp hL hnL hll hstop hneed hW h16 hk13
    (pB3 hp hD hlim hW h16 hk13 (pMI hp hL hnP hnI hprod hmi hstop hneed hW h16 hk13 NC)
      (pM hp hL hnP hnM hprod hm hstop hneed hW h16 hk13 NC))) R M hR r22 hI

/-- **The outer loop**, by `Total.loop` at pc 439 over the passes left after the current one, to the return. -/
theorem outer {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : DataRef.InData env [(L.d_c32_b0e6f25f, Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    {need needL needP needI needM : Nat} (hnL : 1248 + needL ≤ need) (hnP : 1248 + needP ≤ need)
    (hnI : 1248 + needI ≤ need) (hnM : 1248 + needM ≤ need)
    (hll : HoldsT env p L.layoutLimb.idx needL (LayoutLimbT.PreT env) (LPost env) SumArr3T.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmi : HoldsT env p L.memoryIf.idx needI (MemoryIfT.PreS env) (FPost env) PairT.OutT AbortStop)
    (hm : HoldsT env p L.memory.idx needM (MemoryT.PreS env) (FPost env) PairT.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ n R M, n ≤ 1 ∧ R .x2 = top + 18446744073709550368#64 ∧ R .x10 = BitVec.ofNat 64 (1 - n) ∧
      R .x13 = BitVec.ofNat 64 (1 - n) ∧ R .x22 = 13#64 ∧ R .x27 = top + 18446744073709551416#64 ∧
      OMem env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun n R M hI ih => ?_
  obtain ⟨hn, r2, r10, r13, r22, r27, hO⟩ := hI
  have hJ : BitVec.ofNat 64 (1 - n) = 0#64 ∨ BitVec.ofNat 64 (1 - n) = 1#64 := by
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact .inr rfl
    · exact .inl rfl
  have h439 : BitVec.ofNat 64 (1 - n) = 0#64 → ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = 1#64 →
      R .x13 = 1#64 → R .x22 = 13#64 → R .x27 = top + 18446744073709551416#64 →
      OMem env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩ := fun h0 R' M' a b c d e f => by
    have hn1 : n = 1 := by
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · exact absurd h0 (by decide)
      · rfl
    subst hn1
    exact ih 0 R' M' (by omega) ⟨by omega, a, b, c, d, e, f⟩
  exact pO hp hW hlim h16 hJ (fun R M hR r22 hI => inner hp hL hD hnL hnP hnI hnM hll hprod hmi hm hstop hneed hW h16
    (pT hp hW hlim h16 hJ (fin hp hk hW h16 hlim hpre h2) h439) 12 R M ⟨by omega, hR, r22, hI⟩)
    R M r2 r10 r13 r22 r27 hO

/-- **After `state_step`**: the saved words, `sret`, and `KInv` with the bound at `NEXT`. -/
theorem ss_ok {m M M1 : MachineState} {top ret : Word} {regs R' r1 : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs (vs ret regs) m M) (hs : M.getMem (top + 18446744073709550384#64) = regs .x10)
    (hK : KInv env m (top + 18446744073709550416#64) N M) (r10 : R' .x10 = top + 18446744073709550416#64)
    (hf : env.Frame (top + 18446744073709550368#64) (PairT.OutT R' M) M M1) (hst : env.Static M1)
    (hpost : FPost env R' M r1 M1) (hc : M1.code = M.code) :
    MemOk env top Tactic.F cs (vs ret regs) m M1 ∧ M1.getMem (top + 18446744073709550384#64) = regs .x10 ∧
      KInv env m (top + 18446744073709550416#64) (env.next M1).toNat M1 := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, t1232, t1200, t1248⟩ := FlushesKeccakPushT.pnat (top := top) (by omega)
  have hx := hM.1.2.1
  have hmM := hM.1.1
  have n1 := hf.1
  have x1 := hf.2.1
  have ho : ∀ x : Word, PairT.OutT R' M x → (top.toNat - 1200 ≤ x.toNat ∧ x.toNat < top.toNat - 1152) ∨
      ((env.next m).toNat ≤ x.toNat ∧ x.toNat < (env.next M).toNat) := fun x hx' => by
    unfold PairT.OutT at hx'
    rw [r10] at hx'
    rcases hx' with hx' | hx'
    · unfold InRange at hx'; omega
    · exact .inr (hK.slot hx')
  have kp : ∀ x : Word, top.toNat - 1248 ≤ x.toNat →
      (x.toNat < top.toNat - 1200 ∨ top.toNat - 1152 ≤ x.toNat) → M1.getMem x = M.getMem x := fun x l1 l2 =>
    fkeep hf (.inr (by omega)) (.inr (by omega)) (fun h => by rw [h] at l1; omega) fun h => by
      rcases ho x h with h' | h' <;> omega
  unfold FPost StateDerivedT.PostT at hpost
  rw [r10] at hpost
  obtain ⟨hF1, -, -, k1, k2⟩ := hpost
  refine ⟨hM.call (K := 104) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst (fun x hx' => ?_)
    (fun x l1 l2 => kp x (by omega) (.inr (by omega))), ?_, hK.step hmM hF1 k1 k2⟩
  · rcases ho x hx' with h | h
    · exact Tactic.mw_stack ⟨by omega, by omega⟩
    · exact Tactic.mw_fresh ⟨h.1, by omega⟩
  · rw [kp _ (by omega) (.inl (by omega))]; exact hs

/-- **`state_step`'s precondition** on the empty `Flushes`. -/
theorem ss_pre {m M : MachineState} {top : Word} {R : Reg → Word} {N : Nat} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hK : KInv env m (top + 18446744073709550416#64) N M) (r2 : R .x2 = top + 18446744073709550368#64)
    (r10 : R .x10 = top + 18446744073709550416#64) : StateStepT.PreS env R M := by
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, -, t1200, t1248⟩ := FlushesKeccakPushT.pnat (top := top) (by omega)
  rw [StateStepT.preS_eq]
  unfold StateStepT.PreT
  rw [r2, r10]
  exact ⟨hK.flushesT ⟨by omega, by omega⟩, by omega, hK.1⟩

/-- **After `alloc`** of the block `B`: `AMem`, the bound at `NEXT` before the call. -/
theorem al_ok {m M M2 : MachineState} {top ret B : Word} {regs : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hM : MemOk env top Tactic.F cs (vs ret regs) m M) (hs : M.getMem (top + 18446744073709550384#64) = regs .x10)
    (hK : KInv env m (top + 18446744073709550416#64) (env.next M).toNat M)
    (hf : env.Frame (top + 18446744073709550368#64) (fun _ => False) M M2) (hst : env.Static M2)
    (hc : M2.code = M.code) (h1 : (env.next M).toNat ≤ B.toNat) (h2 : B.toNat % 8 = 0)
    (h3 : B.toNat + (288#64 : Word).toNat = (env.next M2).toNat) :
    FlushesKeccakMidT.AMem env top ret regs m B (env.next M).toNat M2 := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, t1232, t1200, t1248⟩ := FlushesKeccakPushT.pnat (top := top) (by omega)
  have hx := hM.1.2.1
  have hx2 := hf.2.1
  have hmM := hM.1.1
  have kp : ∀ x : Word, (top.toNat - 1248 ≤ x.toNat ∨ x.toNat < (env.next M).toNat) →
      M2.getMem x = M.getMem x :=
    fun x l => fkeep hf (by rcases l with h | h <;> omega) (by rcases l with h | h <;> omega)
      (fun h => by rw [h] at l; omega) id
  have e288 : (288#64 : Word).toNat = 288 := rfl
  exact ⟨hM.call (K := 104) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst (fun _ h => h.elim)
    (fun x l1 l2 => kp x (.inl (by omega))), by rw [kp _ (.inl (by omega))]; exact hs,
    hK.keep (.inr ⟨by omega, by omega⟩) (by omega) hf.1 (fun x l1 l2 => kp x (.inl (by omega)))
      (fun x l1 => kp x (.inr l1)), h1, by omega, h2, by omega⟩

set_option rv_sym.heap true in
/-- **`flushes_keccak` is total**, with 1248 bytes of stack beyond its callees', given its static table's words. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : DataRef.InData env [(L.d_c32_b0e6f25f, Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    {need needS needA needH needR needC needB needL needP needI needM : Nat} (hnS : 1248 + needS ≤ need)
    (hnA : 1248 + needA ≤ need) (hnH : 1248 + needH ≤ need) (hnR : 1248 + needR ≤ need)
    (hnC : 1248 + needC ≤ need) (hnB : 1248 + needB ≤ need) (hnL : 1248 + needL ≤ need)
    (hnP : 1248 + needP ≤ need) (hnI : 1248 + needI ≤ need) (hnM : 1248 + needM ≤ need)
    (hss : StateStepT.SpecT env p L.stateStep.idx needS) (halloc : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 24 p L.reserve.idx needR)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hbc : BytecodeT.SpecT env p L.bytecode.idx needB)
    (hcl : KeccakCellLanesT.CellLanesSafeT env p L.keccakCellLanes.idx 0)
    (hll : LayoutLimbT.SpecT env p L.layoutLimb.idx needL) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmi : MemoryIfT.SpecT env p L.memoryIf.idx needI) (hm : MemoryT.SpecT env p L.memory.idx needM) :
    SpecT env p i need := by
  have hss' : HoldsT env p L.stateStep.idx needS (StateStepT.PreS env) (FPost env) PairT.OutT AbortStop := by
    unfold FPost; rw [StateStepT.preS_eq]; exact hss
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  have hres' : HoldsT env p L.reserve.idx needR (FlushesKeccakMidT.RPre env) (FlushesKeccakMidT.RPost env)
      GrowOut AbortStop := by unfold FlushesKeccakMidT.RPre FlushesKeccakMidT.RPost; exact hres
  have hbc' : HoldsT env p L.bytecode.idx needB (FlushesSetT.BCPre env) (FlushesSetT.BCPost env) PairT.OutT
      AbortStop := by unfold FlushesSetT.BCPre FlushesSetT.BCPost; exact hbc
  have hll' : HoldsT env p L.layoutLimb.idx needL (LayoutLimbT.PreT env) (LPost env) SumArr3T.OutT AbortStop := by
    unfold LPost; exact hll
  have hmi' : HoldsT env p L.memoryIf.idx needI (MemoryIfT.PreS env) (FPost env) PairT.OutT AbortStop := by
    unfold FPost; rw [MemoryIfT.preS_eq]; exact hmi
  have hm' : HoldsT env p L.memory.idx needM (MemoryT.PreS env) (FPost env) PairT.OutT AbortStop := by
    unfold FPost; rw [MemoryT.preS_eq]; exact hm
  rv_autoT hp stop [59] with [hL, hnS, hnA, hnH] using [hss', hal', hhe]
  all_goals
    have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
    have hP : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8⟩
    obtain ⟨M0, S0, N0, K0⟩ := ent_ok (ret := ret) (regs := regs) hpre_10 hlim hpre_9 hpre_4 hpre_5
    have htl := hpre_10.top_le
  · exact ss_pre hpre_10 hlim hpre_9 K0 rfl rfl
  obtain ⟨M1, S1, K1⟩ := ss_ok hpre_10 hlim M0 S0 K0 rfl hret1_14 hret1_15 hret1_16 hret1_17
  have A2 := al_ok hpre_10 hlim hpre_9 M1 S1 K1 hret2_14 hret2_15 hret2_19 hret2_16 hret2_17 hret2_18
  have hO : OCont env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) :=
    fun R M r2 r10 r13 r22 r27 hO => outer hp hL hD hnL hnP hnI hnM hll' hprod hmi' hm' hk hstop hpre_3 hpre_10
      hpre_9 hP hpre_2 1 R M ⟨le_refl _, r2, r10, r13, r22, r27, hO⟩
  open FlushesKeccakPushT in
  exact FlushesKeccakMidT.pRes hp hL hnR hres' hstop hpre_3 hpre_10 hpre_9
    (push0 hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <| push1 hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <|
      push2 hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <| push3 hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <|
      push4 hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <| push5 hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <|
      push6 hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <| push7 hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <|
      push8 hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <| push9 hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <|
      push10 hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <| push11 hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <|
      pBC hp hL hnB hbc' hcl hstop hpre_3 hpre_10 hpre_9 hO)
    _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x10]) A2

end Rv64mc.Proof.Layout.FlushesKeccakT

/-- info: 'Rv64mc.Proof.Layout.FlushesKeccakT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesKeccakT.total
