/-
  Rv64mc.Proof.Layout.FlushesKeccakF

  `flushes_keccak` (function 187) returns `Model.flushesKeccakRust` (`totalF`): `FlushesKeccakT`'s run with values.
  The outer prefix loads pass `j`'s words from the frame into the registers (`pOF`), the inner loop by `Total.loop`
  carries `self` holding `flC j k` (`innerF`), the outer test moves from pass `0` to pass `1` with
  `flC 0 13 = flS 1` (`pTF`), the outer loop by `Total.loop` (`outerF`); the return copies `self`, holding
  `flC 1 13 = flushesKeccakRust` (`fl_eq`), to `sret` (`finF`). The entry's `state_step` is taken by its functional
  contract at `{}` (`SSPre`, `SSPost`).

  ## Main definitions

  * `PostF`, `SpecF`, `specW`, `SSPre`, `SSPost`

  ## Main results

  * `ofF`, `fin_val`, `finF`, `pTF`, `pOF`, `innerF`, `outerF`, `totalF`
-/

import Rv64mc.Proof.Layout.FlushesKeccakStepF
import Rv64mc.Proof.Layout.StateStepF

namespace Rv64mc.Proof.Layout.FlushesKeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call flushesIn_move flushesIn_default)
open Rv64mc.Proof.Layout.FlushesSetT (PreT OutT)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakBcT
open Rv64mc.Proof.Layout.FlushesKeccakBodyT
open Rv64mc.Proof.Layout.FlushesKeccakStepT
open Rv64mc.Proof.Layout.FlushesKeccakT
open Rv64mc.Proof.Layout.FlushesKeccakVals
open Rv64mc.Proof.Layout.FlushesKeccakBcF
open Rv64mc.Proof.Layout.FlushesKeccakBodyF
open Rv64mc.Proof.Layout.FlushesKeccakStepF
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The functional postcondition**: `PostT`, `sret` holding `Model.flushesKeccakRust`. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ FlushesIn env m' (regs .x10) Model.flushesKeccakRust

/-- **The functional total contract of `flushes_keccak`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostF env) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PreT env) (PostF env) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  h.holds_abort_code

set_option rv_sym.heap true in
/-- **The outer prefix** (labels 219 to 237, pc 439), with values: pass `j`'s words loaded. -/
theorem pOF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {D : Word} {j : Nat} (hj : j ≤ 1)
    (hin : ∀ R M, IRegsF top D j 0 R → R .x22 = 13#64 → IMemF env top ret regs m D j 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 517, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = BitVec.ofNat 64 j → R .x13 = BitVec.ofNat 64 j →
      R .x22 = 13#64 → R .x27 = top + 18446744073709551416#64 → OMemF env top ret regs m D j M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r10 r13 r22 r27 hO
  have hWM : Windows env top M := hW.after hO.1.1.1.2.1 hO.1.1.1.1.1
  have htl := hW.top_le
  replace hO : True → OMemF env top ret regs m D j M := fun _ => hO
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  all_goals
    have hR := And.intro r2 (And.intro r10 (And.intro r13 (And.intro r22 r27)))
    rv_introT hR
    rv_symT hp stop [517]
  all_goals
    obtain ⟨⟨hF, hs, hd⟩, hS, hD⟩ := hO trivial
    have hlay := env.layout
    have hx := hF.1.1.2.1
    have q := fun c k (hc : (c : Word).toNat + k = 2 ^ 64) (hk : k ≤ 1248) => top_sub (top := top) hc (by omega)
    have a1216 := q 18446744073709550400#64 1216 rfl (by omega)
    have a1208 := q 18446744073709550408#64 1208 rfl (by omega)
    have a1224 := q 18446744073709550392#64 1224 rfl (by omega)
    have a1232 := q 18446744073709550384#64 1232 rfl (by omega)
    have hD' := hD
    obtain ⟨-, -, p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := hD'
    refine hin _ _ ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9],
      by rw [Tactic.rf_get_x23, hd]; simp, by rw [Tactic.rf_get_x27],
      by rw [Tactic.rf_get_x8, q _ 720 rfl (by omega)]; omega,
      by rw [Tactic.rf_get_x25, q _ 1136 rfl (by omega)]; omega⟩, ?_, ?_, ?_, ?_, ?_⟩ (by rw [Tactic.rf_get_x22])
      ⟨⟨⟨FK.store hW hlim h16 (FK.store hW hlim h16 hF (by omega) (by omega) (.inl (by omega))) (by omega)
        (by omega) (.inl (by omega)), ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  all_goals try first
    | (rw [get_ne (by omega), get_ne (by omega)]; first | rw [hs] | rw [hd])
    | (rw [get_ne (by omega), MachineState.getMem_setMem_eq])
    | (rw [MachineState.getMem_setMem_eq]; first | rw [p0] | rw [p5])
    | ((rw [Tactic.rf_get_x24]; first | rw [p1] | rw [p6]); rfl)
    | ((rw [Tactic.rf_get_x18]; first | rw [p2] | rw [p7]); rfl)
    | ((rw [Tactic.rf_get_x19, Tactic.rf_get_x20]; first | rw [p3, p4] | rw [p8]); rfl)
    | (rw [Tactic.rf_get_x19]; first | (rw [p3]; exact .inr rfl) | (rw [p8]; exact .inl rfl))
    | ((rw [Tactic.rf_get_x26]; first | rw [p0] | rw [p5]); rfl)
    | exact FD.congr (by omega) htl (fun x l1 l2 => by rw [get_ne (by omega), get_ne (by omega)]) hD
  all_goals
    exact (hS.store (a := top + 18446744073709550400#64) (by omega) (by omega) (by omega)
      (.inl (by omega))).store (a := top + 18446744073709550408#64) (by omega) (by omega)
      (by
        rw [show env.next (M.setMem (top + 18446744073709550400#64) _) = env.next M from get_ne (by omega)]
        omega) (.inl (by omega))

/-- **The return's value**: `self`, holding `flC 1 13`, copied to `sret`. -/
theorem fin_val {m M : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hF : FK env top ret regs m M) (hS : SelfIn env top M (flC 1 13)) :
    FlushesIn env (cpo M (regs .x10) top) (regs .x10) Model.flushesKeccakRust := by
  obtain ⟨⟨ha1, ha2⟩, hal⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨hM, N, hK⟩ := hF
  set d := regs .x10 with hd
  have hx := hM.1.2.1
  have a8 : (d + 8#64).toNat = d.toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (d + 16#64).toNat = d.toNat + 16 := toNat_add_ofNat (by omega)
  have a24 : (d + 24#64).toNat = d.toNat + 24 := toNat_add_ofNat (by omega)
  have a32 : (d + 32#64).toNat = d.toNat + 32 := toNat_add_ofNat (by omega)
  have a40 : (d + 40#64).toNat = d.toNat + 40 := toNat_add_ofNat (by omega)
  have gM : ∀ x : Word, (x.toNat < d.toNat ∨ d.toNat + 48 ≤ x.toNat) → (cpo M d top).getMem x = M.getMem x :=
    fun x hx => by unfold cpo; repeat rw [get_ne (by omega)]
  have hn : env.next (cpo M d top) = env.next M := gM _ (.inl (by omega))
  have e : ∀ c k : Word, top + c + k = top + (c + k) := fun c k => BitVec.add_assoc ..
  rw [← fl_eq]
  refine flushesIn_move hK.1.1 hK.1.2.1 hS.get (by rw [hn]) (fun x l1 => gM x (.inl (by omega))) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)]))
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; rw [MachineState.getMem_setMem_eq]; rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl

set_option rv_sym.heap true in
/-- **The return** (label 338, pc 677), with values. -/
theorem finF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709550368#64 → FK env top ret regs m M →
      M.getMem (top + 18446744073709550384#64) = regs .x10 → SelfIn env top M (flC 1 13) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 677, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 hF hs hS
  have hWM : Windows env top M := hW.after hF.1.2.1 hF.1.1.1
  have hv := fin_val hW hlim hpre h2 hF hS
  replace hF : True → FK env top ret regs m M := fun _ => hF
  replace hS : True → SelfIn env top M (flC 1 13) := fun _ => hS
  rv_introT r2
  rv_symT hp
  all_goals rw [hs]
  all_goals obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, -⟩ := (hF trivial).1.2.2.2
  · rw [Tactic.rf_get_x1]; exact t1
  · obtain ⟨hPo, hFr, hSt⟩ := fin_ok hW hlim hpre h2 (hF trivial)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hFr, hSt, hPo _, hv⟩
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
/-- **The outer test** (labels 214 to 218, pc 429), with values. -/
theorem pTF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {D : Word} {j : Nat} (hj : j ≤ 1)
    (hfin : ∀ R M, R .x2 = top + 18446744073709550368#64 → FK env top ret regs m M →
      M.getMem (top + 18446744073709550384#64) = regs .x10 → SelfIn env top M (flC 1 13) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 677, ret, top⟩ :: rest, R, M⟩)
    (h439 : j = 0 → ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = 1#64 → R .x13 = 1#64 →
      R .x22 = 13#64 → R .x27 = top + 18446744073709551416#64 → OMemF env top ret regs m D 1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x22 = 13#64 → R .x27 = top + 18446744073709551416#64 →
      IMemF env top ret regs m D j 13 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 429, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r22 r27 hI
  have hWM : Windows env top M := hW.after hI.1.1.1.1.2.1 hI.1.1.1.1.1.1
  have hjw := hI.1.2
  replace hI : True → IMemF env top ret regs m D j 13 M := fun _ => hI
  have hR := And.intro r2 (And.intro r22 r27)
  rv_introT hR
  have htl := hW.top_le
  have a1216 := top_sub (top := top) (c := 18446744073709550400#64) (k := 1216) rfl (by omega)
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  all_goals
    rv_symT hp stop [439, 677]
    all_goals first
      | omega
      | exact absurd (by rw [hjw] at hc; exact hc) (by decide)
      | exact h439 rfl _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x10]) (by rw [Tactic.rf_get_x13])
          (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x27])
          ⟨(hI trivial).1.1, (hI trivial).2.2.1, (hI trivial).2.2.2⟩
      | exact hfin _ _ (by rw [Tactic.rf_get_x2]) (hI trivial).1.1.1 (hI trivial).1.1.2.1 (hI trivial).2.2.1

/-- **The inner loop** of pass `j`, with values, by `Total.loop` at pc 517 over the cells left. -/
theorem innerF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : DataRef.InData env [(L.d_c32_b0e6f25f, Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    {need needL needP needI needM : Nat} (hnL : 1248 + needL ≤ need) (hnP : 1248 + needP ≤ need)
    (hnI : 1248 + needI ≤ need) (hnM : 1248 + needM ≤ need)
    (hll : HoldsT env p L.layoutLimb.idx needL (LLPre env) (LLPost env) SumArr3T.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP) (hmi : MemoryIfF.SpecF env p L.memoryIf.idx needI)
    (hm : MemoryF.SpecF env p L.memory.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {j : Nat} (hj : j ≤ 1)
    (h429 : ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x22 = 13#64 →
      R .x27 = top + 18446744073709551416#64 →
      IMemF env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j 13 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 429, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, n < 13 ∧ IRegsF top (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j (12 - n) R ∧ R .x22 = 13#64 ∧
      IMemF env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j (12 - n) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 517, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun n R M hI ih => ?_
  obtain ⟨hn, hR, r22, hI⟩ := hI
  have hk13 : 12 - n < 13 := by omega
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have NC : NContF env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j (12 - n) :=
    ⟨fun hk1 R' M' hR' r22' hI' => by
      have e : 12 - (n - 1) = 12 - n + 1 := by omega
      exact ih (n - 1) R' M' (by omega) ⟨by omega, by rwa [e], r22', by rwa [e]⟩, h429⟩
  exact pB1F hp hL hnL hll hstop hneed hW h16 hk13 (pB2F hp hL hnL hll hstop hneed hW h16 hk13
    (pB3F hp hD hlim hW h16 hj hk13 (pMIF hp hL hnP hnI hprod hmi hstop hneed hW h16 hk13 NC)
      (pMF hp hL hnP hnM hprod hm hstop hneed hW h16 hk13 NC))) R M hR r22 hI

/-- **The outer loop**, with values, by `Total.loop` at pc 439 over the passes left. -/
theorem outerF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : DataRef.InData env [(L.d_c32_b0e6f25f, Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    {need needL needP needI needM : Nat} (hnL : 1248 + needL ≤ need) (hnP : 1248 + needP ≤ need)
    (hnI : 1248 + needI ≤ need) (hnM : 1248 + needM ≤ need)
    (hll : HoldsT env p L.layoutLimb.idx needL (LLPre env) (LLPost env) SumArr3T.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP) (hmi : MemoryIfF.SpecF env p L.memoryIf.idx needI)
    (hm : MemoryF.SpecF env p L.memory.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ n R M, n ≤ 1 ∧ R .x2 = top + 18446744073709550368#64 ∧ R .x10 = BitVec.ofNat 64 (1 - n) ∧
      R .x13 = BitVec.ofNat 64 (1 - n) ∧ R .x22 = 13#64 ∧ R .x27 = top + 18446744073709551416#64 ∧
      OMemF env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) (1 - n) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun n R M hI ih => ?_
  obtain ⟨hn, r2, r10, r13, r22, r27, hO⟩ := hI
  have h439 : 1 - n = 0 → ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = 1#64 →
      R .x13 = 1#64 → R .x22 = 13#64 → R .x27 = top + 18446744073709551416#64 →
      OMemF env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) 1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩ := fun h0 R' M' a b c d e f => by
    have hn1 : n = 1 := by omega
    subst hn1
    exact ih 0 R' M' (by omega) ⟨by omega, a, b, c, d, e, f⟩
  exact pOF hp hW hlim h16 (by omega) (fun R M hR r22 hI => innerF hp hL hD hnL hnP hnI hnM hll hprod hmi hm
    hstop hneed hW h16 (by omega) (pTF hp hW hlim h16 (by omega) (finF hp hk hW h16 hlim hpre h2) h439) 12 R M
    ⟨by omega, hR, r22, hI⟩) R M r2 r10 r13 r22 r27 hO

/-- `state_step`'s functional precondition at `{}`, sealed so that the executor leaves it as one goal. -/
@[irreducible] def SSPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := StateStepF.PreF env {} regs m

/-- `state_step`'s functional postcondition at `{}`, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def SSPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  StateStepF.PostF env {} regs m r' m'

/-- **`state_step`'s functional precondition** on the entry's empty `Flushes`. -/
theorem ss_preF {m : MachineState} {top ret : Word} {regs R : Reg → Word} {N : Nat} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (K0 : KInv env m (top + 18446744073709550416#64) N (ent m top ret regs))
    (r2 : R .x2 = top + 18446744073709550368#64) (r10 : R .x10 = top + 18446744073709550416#64) :
    SSPre env R (ent m top ret regs) := by
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, q15, q16, q17, q18, q19, q20⟩ := ent_nat (top := top) (by omega)
  have h := ss_pre hW hlim h16 K0 r2 r10
  rw [StateStepT.preS_eq] at h
  unfold SSPre StateStepF.PreF
  refine ⟨h, ?_⟩
  rw [r10]
  refine flushesIn_default ?_ ?_
  · rw [show top + 18446744073709550416#64 + 16#64 = top + 18446744073709550432#64 from by rw [BitVec.add_assoc]; rfl]
    unfold ent dfl; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
  · rw [show top + 18446744073709550416#64 + 40#64 = top + 18446744073709550456#64 from by rw [BitVec.add_assoc]; rfl]
    unfold ent dfl; rw [MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **`flushes_keccak` returns `Model.flushesKeccakRust`**, total, with 1248 bytes of stack beyond its callees',
    given its static table's words. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    (hD : DataRef.InData env [(L.d_c32_b0e6f25f, Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    {need needS needA needH needR needC needB needL needP needI needM : Nat} (hnS : 1248 + needS ≤ need)
    (hnA : 1248 + needA ≤ need) (hnH : 1248 + needH ≤ need) (hnR : 1248 + needR ≤ need)
    (hnC : 1248 + needC ≤ need) (hnB : 1248 + needB ≤ need) (hnL : 1248 + needL ≤ need)
    (hnP : 1248 + needP ≤ need) (hnI : 1248 + needI ≤ need) (hnM : 1248 + needM ≤ need)
    (hss : StateStepF.SpecF env p L.stateStep.idx needS)
    (halloc : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 24 p L.reserve.idx needR)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hbc : BytecodeF.SpecF env p L.bytecode.idx needB)
    (hcl : KeccakCellLanesW.CellLanesF env p L.keccakCellLanes.idx 0)
    (hll : LayoutLimbF.SpecF env p L.layoutLimb.idx needL) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmi : MemoryIfF.SpecF env p L.memoryIf.idx needI) (hm : MemoryF.SpecF env p L.memory.idx needM) :
    SpecF env p i need := by
  have hss' : HoldsT env p L.stateStep.idx needS (SSPre env) (SSPost env) PairT.OutT AbortStop := by
    unfold SSPre SSPost; exact hss {}
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  have hres' : HoldsT env p L.reserve.idx needR (FlushesKeccakMidT.RPre env) (FlushesKeccakMidT.RPost env)
      GrowOut AbortStop := by unfold FlushesKeccakMidT.RPre FlushesKeccakMidT.RPost; exact hres
  have hbc' := FlushesBuildF.bc_specF hbc fl0 ops
  have hcl' := cl_specF hcl
  have hll' := ll_specF hll
  rv_autoT hp stop [59] with [hL, hnS, hnA, hnH] using [hss', hal', hhe]
  all_goals
    have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
    have hP : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8⟩
    obtain ⟨M0, S0, N0, K0⟩ := ent_ok (ret := ret) (regs := regs) hpre_10 hlim hpre_9 hpre_4 hpre_5
    have htl := hpre_10.top_le
  · exact ss_preF hpre_10 hlim hpre_9 K0 rfl rfl
  have hv := hret1_16
  unfold SSPost StateStepF.PostF at hv
  obtain ⟨hp1, hp2⟩ := hv
  obtain ⟨M1, S1, K1⟩ := ss_ok hpre_10 hlim M0 S0 K0 rfl hret1_14 hret1_15 (by unfold FPost; exact hp1) hret1_17
  have fl1 : FlIn env (env.next m1).toNat m1 (top + 18446744073709550416#64) fl0 :=
    FlIn.of hp2 K1.1.1 K1.1.2.1
  have A2 := al_ok hpre_10 hlim hpre_9 M1 S1 K1 hret2_14 hret2_15 hret2_19 hret2_16 hret2_17 hret2_18
  have fl2 : FlIn env (env.next m1).toNat m2 (top + 18446744073709550416#64) fl0 := by
    have hlay := env.layout
    have e := top_sub (top := top) (c := 18446744073709550416#64) (k := 1200) rfl (by omega)
    have e2 := top_sub (top := top) (c := 18446744073709550368#64) (k := 1248) rfl (by omega)
    exact fl1.keep (fun x hx => keep_call hret2_14 (by omega) (.inr hx) id)
      fun b l1 l2 => keep_call hret2_14 (by omega) (.inl (by omega)) id
  have hO : OContF env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) :=
    fun R M r2 r10 r13 r22 r27 hO => outerF hp hL hD hnL hnP hnI hnM hll' hprod hmi hm hk hstop hpre_3 hpre_10
      hpre_9 hP hpre_2 1 R M ⟨le_refl _, r2, r10, r13, r22, r27, hO⟩
  open FlushesKeccakPushF in
  exact pResF hp hL hnR hres' hstop hpre_3 hpre_10 hpre_9
    (push0F hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <| push1F hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <|
      push2F hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <| push3F hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <|
      push4F hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <| push5F hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <|
      push6F hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <| push7F hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <|
      push8F hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <| push9F hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <|
      push10F hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <| push11F hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 <|
      pBCF hp hL hnB hbc' hcl' hstop hpre_3 hpre_10 hpre_9 hO)
    _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x10]) A2 fl2

end Rv64mc.Proof.Layout.FlushesKeccakF

/-- info: 'Rv64mc.Proof.Layout.FlushesKeccakF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesKeccakF.totalF
