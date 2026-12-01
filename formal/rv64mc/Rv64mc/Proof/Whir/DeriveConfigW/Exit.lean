/-
  Rv64mc.Proof.Whir.DeriveConfigW.Exit

  `derive_config`'s end with contents: from the ladder's end, both vectors holding the whole ladder (`XInvW`), the
  count check passes (the queries' count is the ladder's, `of_queries`), and the `Ok` written into the slot is
  `Model.deriveConfigRust`'s answer (`post_of`: `DeriveConfig.Post`), beside `DeriveConfigT.PostT`. The stores of the
  `Ok` keep both buffers (`KS`: they are fresh since the entry, the slot is not).

  ## Main definitions

  * `PostW`, `RetInvW`, `KS`

  ## Main results

  * `post_of`, `ret_okW`, `exitW`
-/

import Rv64mc.Proof.Whir.DeriveConfigW.Loop

namespace Rv64mc.Proof.Whir.DeriveConfigW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Whir.DeriveConfigT
open Rv64mc.Gen.Verifier.Whir.DeriveConfig (Link tmpl)

/-- The postcondition with values: `DeriveConfigT.PostT` and `DeriveConfig.Post`. -/
def PostW (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ DeriveConfig.Post env regs m r' m'

/-- At the epilogue with values: `RetInv` with `PostW`. -/
def RetInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551424#64 ∧ R .x27 = regs .x27 ∧
    env.Frame top (SretOut Layouts.ResultWhirConfig.byteSize regs m) m M ∧ M.code = m.code ∧ env.Static M ∧
    Saved ret top regs M ∧ PostW env regs m R M

set_option rv_sym.heap true in
/-- **The epilogue**: the saved registers restored, the return. -/
theorem ret_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostW env) (SretOut Layouts.ResultWhirConfig.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 192 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) :
    ∀ R M, RetInvW env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 268, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  rv_introT hinv
  rv_symT hp with [(by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
  simp only [Layouts.ResultWhirConfig.tagOffset, Layouts.ResultWhirConfig.Ok.f0, BitVec.add_zero] at hinv_19 ⊢
  exact hinv_19

/-- **`derive_config`'s answer from the `WhirConfig` written**: `OkCfg`, both vectors holding the whole ladder. -/
theorem post_of {env : Env} {regs r' : Reg → Word} {m M' : MachineState} {fp rp : Word} {n : Nat}
    (h : OkCfg env regs m M') (hn : n = ((regs .x11).toNat - 12) / 4 + 2)
    (hr : vecPtr M' (regs .x10) = rp) (hf : vecPtr M' (regs .x10 + 24#64) = fp)
    (hwr : WordsAt M' rp (rv (regs .x11).toNat (regs .x12).toNat n)) (hwf : WordsAt M' fp (fv (regs .x11).toNat n)) :
    DeriveConfig.Post env regs m r' M' := by
  obtain ⟨hvr, hvf, hfr, hff, hlr, hlf, hQ⟩ := h
  obtain ⟨qs, hqs, hql, hdw⟩ := hQ
  obtain ⟨hdc, hlen, -⟩ := of_queries hqs
  have ef : fv (regs .x11).toNat n = (foldsOf (regs .x11).toNat).map (BitVec.ofNat 64) := by
    rw [fv, hn, ← length_foldsOf, List.take_length]
  have er : rv (regs .x11).toNat (regs .x12).toNat n = (ratesOf (regs .x11).toNat (regs .x12).toNat).map
      (BitVec.ofNat 64) := by
    rw [rv, hn, ← length_ratesOf (regs .x11).toNat (regs .x12).toNat, List.take_length]
  rw [ef] at hwf
  rw [er] at hwr
  have hql' : (BitVec.ofNat 64 qs.length).toNat = n := by
    rw [BitVec.toNat_ofNat, hlen, length_foldsOf, ← hn]
    exact Nat.mod_eq_of_lt (by omega)
  -- a `Vec<usize>` of `ws` from `VecT`, its length the queries' count, its buffer allocated since the entry
  have fresh : ∀ (a ptr : Word) (ws : List Word), VecT env M' a 8 → vecPtr M' a = ptr → WordsAt M' ptr ws →
      (env.next m).toNat ≤ ptr.toNat → vecLen M' a = BitVec.ofNat 64 qs.length → ws.length = n →
      FreshVecW env m M' a ws := by
    intro a ptr ws hv hp hw hnx hl hwl
    obtain ⟨-, ⟨-, -, hb, hc⟩, hlc⟩ := hv
    have hl' := congrArg BitVec.toNat hl
    rw [hql'] at hl'
    refine ⟨ptr, (vecCap M' a).toNat, ⟨hp, by simp, by rw [hl, hwl, ← hql', BitVec.ofNat_toNat, BitVec.setWidth_eq],
      by omega, by simp only [vecCap, Layouts.Vec.cap]; simp only [rvCapAt, Layouts.RawVecInner.cap] at hc; omega,
      hw⟩, ?_⟩
    simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr] at hb
    simp only [vecCap, vecPtr, Layouts.Vec.cap, Layouts.Vec.ptr] at hp ⊢
    rcases hb with hb | ⟨-, hb, -⟩
    · exact .inl hb
    · right; rw [← hp]; unfold Env.Live at hb; exact ⟨by rw [hp]; exact hnx, by simp only [Layouts.K.byteSize]; omega⟩
  simp only [DeriveConfig.Post, hdc, DeriveConfig.ConfigResultAt, DeriveConfig.ConfigAt, Layouts.ResultWhirConfig.Ok.f0,
    Layouts.WhirConfig.log_inv_rates, Layouts.WhirConfig.folds, Layouts.WhirConfig.queries, Layouts.SliceE.len,
    Layouts.SliceE.ptr, BitVec.add_zero, Nat.reduceAdd]
  refine ⟨fresh _ _ _ hvr hr hwr (hr ▸ hfr) (hlr.trans hql) (by simp [length_ratesOf, hn]),
    fresh _ _ _ hvf hf hwf (hf ▸ hff) (hlf.trans hql) (by simp [length_foldsOf, hn]), ?_, ?_⟩
  · rw [show BitVec.ofNat 64 56 = 56#64 from rfl]; exact hql
  · rw [show BitVec.ofNat 64 48 = 48#64 from rfl]; exact hdw

/-- Two buffers' words, at fixed pointers. -/
def KS (fp rp : Word) (fs rs : List Word) (M : MachineState) : Prop := WordsAt M fp fs ∧ WordsAt M rp rs

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `KS` across a store into the frame, both buffers below the heap's end. -/
theorem KS.tmp {env : Env} {top fp rp a v : Word} {fs rs : List Word} {M : MachineState} (h : KS fp rp fs rs M)
    (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (ha : top.toNat - 192 ≤ a.toNat)
    (hbf : fp.toNat + 8 * fs.length ≤ env.heapEnd.toNat) (hbr : rp.toNat + 8 * rs.length ≤ env.heapEnd.toNat) :
    KS fp rp fs rs (M.setMem a v) := by
  have hlay := env.layout
  exact ⟨h.1.keep (Keeps.setMem fun hc => by unfold InRange at hc; omega),
    h.2.keep (Keeps.setMem fun hc => by unfold InRange at hc; omega)⟩

/-- `KS` across a store into the result's slot, both buffers allocated since the entry, the slot not. -/
theorem KS.sret {env : Env} {top fp rp a v x : Word} {fs rs : List Word} {m M : MachineState}
    (h : KS fp rp fs rs M) (ho : env.Owned m top x 64) (hin : InRange x 64 a)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hfm : (env.next m).toNat ≤ fp.toNat)
    (hrm : (env.next m).toNat ≤ rp.toNat)
    (hbf : fp.toNat + 8 * fs.length ≤ env.heapEnd.toNat) (hbr : rp.toNat + 8 * rs.length ≤ env.heapEnd.toNat) :
    KS fp rp fs rs (M.setMem a v) := by
  have hlay := env.layout
  unfold InRange at hin
  exact ⟨h.1.keep (Keeps.setMem fun hc => by unfold InRange at hc; rcases ho.1 with h1 | h1 <;> omega),
    h.2.keep (Keeps.setMem fun hc => by unfold InRange at hc; rcases ho.1 with h1 | h1 <;> omega)⟩

/-- `RetInvW` from `RS`, `KS`, the registers and the code; `OkCfg` may use `RS`. -/
theorem retInv_ofW {env : Env} {ret top fp rp : Word} {fs rs : List Word} {regs R : Reg → Word}
    {m M0 M : MachineState} (hR : RS env ret top regs m M0 M) (hK : KS fp rp fs rs M)
    (h2 : R .x2 = top + 18446744073709551424#64) (h27 : R .x27 = regs .x27) (hc : M.code = m.code)
    (hP : RS env ret top regs m M0 M → OkCfg env regs m M)
    (hQ : OkCfg env regs m M → KS fp rp fs rs M → DeriveConfig.Post env regs m R M) :
    RetInvW env ret top regs m R M :=
  ⟨h2, h27, hR.1, hc, hR.2.1, hR.2.2.1, fun _ => hP hR, hQ (hP hR) hK⟩

set_option rv_sym.heap true in
/-- From the ladder's end with contents: the queries' count is the ladder's, so `Ok`, `Model.deriveConfigRust`'s
    answer, into the slot, on to the epilogue. -/
theorem exitW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 192 ≤ need) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 64) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 64)
    (hret : ∀ R M, RetInvW env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 268, ret, top⟩ :: rest, R, M⟩)
    {qp ql : Word} {n : Nat} :
    ∀ R M, XInvW env ret top regs m qp ql n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 212, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinvW
  obtain ⟨hinv, hnN, hC⟩ := hinvW
  obtain ⟨-, -, -, -, -, -, ⟨hF, hcode, hS, hSv⟩, ⟨hHf, hHr⟩, hQ⟩ := id hinv
  have hRS : RS env ret top regs m M M := ⟨frame_sret hF, hS, hSv, rfl⟩
  have hlay := env.layout
  have hlt := hwS.lt
  -- the contents and the count, hidden from the executor's `omega` calls
  obtain ⟨qs, hqs, hql, -⟩ := id hQ
  have hqn : ql = BitVec.ofNat 64 n := by rw [hql, (of_queries hqs).2.1, length_foldsOf, hnN]
  have hadm := adm hQ
  have hnM := hF.2.1
  have hbf : (M.getMem (top + 18446744073709551432#64)).toNat + 8 * (fv (regs .x11).toNat n).length ≤
      env.heapEnd.toNat := by
    have := hHf.live (by omega); have := hHf.2.2.2.1; rw [length_fv (by omega)]; omega
  have hbr : (M.getMem (top + 18446744073709551456#64)).toNat + 8 * (rv (regs .x11).toNat (regs .x12).toNat n).length ≤
      env.heapEnd.toNat := by
    have := hHr.live (by omega); have := hHr.2.2.2.1; rw [length_rv (by omega)]; omega
  have hX : True → _ := fun _ => And.intro (And.intro hC.1 hC.2.1) (And.intro hbf (And.intro hbr
    (And.intro hHf.2.2.2.2 (And.intro hHr.2.2.2.2 hqn))))
  clear hC hbf hbr hqn hql hqs
  rv_introT hinv
  clear hinv_22 hinv_23 hinv_24 hinv_25 hinv_26 hinv_27 hinv_28 hinv_29 hinv_30 hinv_31 hinv_32
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hin : ∀ k : Nat, k < 64 → InRange (regs .x10) 64 (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
    ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
  have hin0 : InRange (regs .x10) 64 (regs .x10) := ⟨Nat.le_refl _, by omega⟩
  rv_symT hp stop [268] with [hlim]
  -- `Err(QueryCountLadder)`: unreachable, the counts agree
  · exfalso
    exact hc (hX trivial).2.2.2.2.2
  -- `Ok`
  · obtain ⟨hK, hbf, hbr, hfm, hrm, -⟩ := hX trivial
    refine hret _ _ (retInv_ofW (M0 := M) (fp := M.getMem (top + 18446744073709551432#64))
      (rp := M.getMem (top + 18446744073709551456#64)) (fs := fv (regs .x11).toNat n)
      (rs := rv (regs .x11).toNat (regs .x12).toNat n) ?_ ?_ (by rv_closeT) (by rv_closeT)
      (by simp only [MachineState.code_setMem]; exact hcode) ?_ ?_)
    · repeat (first
        | refine RS.tmp ?_ hlim (by tn) (by tn)
        | refine RS.sret ?_ hlim hnx hwS hoS hin0
        | refine RS.sret ?_ hlim hnx hwS hoS ⟨by tn, by tn⟩)
      exact hRS
    · repeat (first
        | refine KS.tmp ?_ hlim (by tn) hbf hbr
        | refine KS.sret ?_ hoS hin0 (by omega) hfm hrm hbf hbr
        | refine KS.sret ?_ hoS ⟨by tn, by tn⟩ (by omega) hfm hrm hbf hbr)
      exact hK
    · intro hR
      have hnn := hR.2.2.2
      obtain ⟨hbf, hcf, hlf, hnf, hpf⟩ := hHf
      obtain ⟨hbr, hcr, hlr, hnr, hpr⟩ := hHr
      have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
      have hn64 : (BitVec.ofNat 64 n).toNat = n := by
        rw [BitVec.toNat_ofNat]; have := (M.getMem (top + 18446744073709551448#64)).isLt; omega
      simp only [OkCfg, vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len, BitVec.add_assoc]
      refine ⟨vecT_of (hwS.sub (Nat.le_refl _) (by omega)) haS ?_ ?_ ?_ (hbr.mono (by rw [hnn])) hcr
        (by rw [hn64]; exact hnr), vecT_of (hwS.sub (by omega) (by omega)) (by omega) ?_ ?_ ?_
        (hbf.mono (by rw [hnn])) hcf (by rw [hn64]; exact hnf), ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp (disch := decide) only [rd_off, rd_base_off, MachineState.getMem_setMem_eq, BitVec.add_assoc,
        show (24#64 : Word) + 8#64 = 32#64 from rfl, show (24#64 : Word) + 16#64 = 40#64 from rfl]
      exacts [hlr, hlf, hpr, hpf, hlr.trans hc.symm, hlf.trans hc.symm, hQ]
    · intro hOk hK'
      refine post_of hOk hnN ?_ ?_ hK'.2 hK'.1
      all_goals simp (disch := decide) only [vecPtr, Layouts.Vec.ptr, rd_off,
        MachineState.getMem_setMem_eq, BitVec.add_assoc, show (24#64 : Word) + 8#64 = 32#64 from rfl]

end Rv64mc.Proof.Whir.DeriveConfigW
