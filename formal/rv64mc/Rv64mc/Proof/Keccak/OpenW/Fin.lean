/-
  Rv64mc.Proof.Keccak.OpenW.Fin

  The end of `open`'s functional proof (`Proof/Keccak/OpenW`): the return (`ret_okW`, instruction 183) gives
  `Open.Post` of the memory it returns with; the row's copy into the result (`p326W`, `memcpy` through its total and
  first contracts combined, the copied bytes read back as `E`s by `elist_copy`); the slot's challenges and the final
  claim into the result (`p338W`), where the mirror's run is the slot's `sumcheck` and the row (`run_some`).

  ## Main definitions

  * `S338W`

  ## Main results

  * `ret_okW`, `elist_copy`, `tr_out`, `capart_of`, `cp_sealedW`, `p326W`, `post_ok`, `p338W`
-/

import Rv64mc.Proof.Keccak.OpenW.Defs
import Rv64mc.Proof.Transcript.Bytes

namespace Rv64mc.Proof.Keccak.OpenW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Keccak.OpenT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep)
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

/-- A register of the executor's register file read off. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

set_option rv_sym.heap true in
/-- **The return with values**: `ret_ok`'s epilogue, `Open.Post` of the memory it returns with. -/
theorem ret_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {c : KeccakClaim} {v : E}
    (hk : ∀ r' m', HoldsT.post env (PostF env t c v) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1296 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, RetW env ret top regs m t c v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 366, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, ⟨hM, hT, hO, hP⟩, hc⟩, hV⟩
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  · exact hT.1.2.2.2
  · simp only [Spec.Keccak.Open.Post, Layouts.ResultLayerOut.tagOffset, BitVec.add_zero] at hV
    exact hV

/-- **Bytes copied, `E`s read**: `16 |es|` bytes from an aligned `src` holding `es` to an aligned `dst`. -/
theorem elist_copy {M X : MachineState} {dst src : Word} {es : List (Word × Word)} (h : EListAt M src es)
    (hd : dst.toNat % 8 = 0) (hs : src.toNat % 8 = 0) (hdl : dst.toNat + 16 * es.length < 2 ^ 64)
    (hb : ∀ k < 16 * es.length, X.getByte (dst + BitVec.ofNat 64 k) = M.getByte (src + BitVec.ofNat 64 k)) :
    EListAt X dst es := by
  have hsl := h.1
  simp only [Layouts.E.byteSize] at hsl
  refine ⟨by simpa only [Layouts.E.byteSize] using hdl, fun k hk => ?_⟩
  have hw : ∀ c, (c = 0 ∨ c = 8) → X.getMem (dst + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 c) =
      M.getMem (src + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 c) := fun c hc => by
    have hc8 : c ≤ 8 := by omega
    refine Proof.Transcript.getMem_of_bytes ?_ ?_ fun j hj => ?_
    · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
    · simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact hb _ (by omega)
  have he := h.2 k hk
  simp only [Layouts.E.byteSize] at he ⊢
  exact ⟨(hw 0 (.inl rfl)).trans he.1, (hw 8 (.inr rfl)).trans he.2⟩

/-- **The transcript kept by writes into the result**: the result apart from the transcript and its proof (`Ctx`),
    the proof's address kept (`BaseM`), its buffers below `NEXT`, a memory keeping every word outside `out'`, and
    `out'` within the result. -/
theorem tr_out {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {tk : Model.TState}
    {out' : Word → Prop} (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hT : top.toNat ≤ (regs .x11).toNat)
    (hTk : TranscriptAt env M (regs .x11) tk) (hh : HeapKept env M X)
    (hk : ∀ b : Word, top.toNat ≤ b.toNat → ¬ out' b → X.getMem b = M.getMem b)
    (hout : ∀ b, out' b → InRange (regs .x10) 1064 b) : TranscriptAt env X (regs .x11) tk := by
  have hlay := env.layout
  have hO := hB.2.2.1
  have hq := VerifyLayerW.proofSafe_of_owned hO
  have h1 := hO.1.2
  have hS := hC.apST
  have hSP := hC.apSP
  rw [← hB.2.2.2] at hSP
  unfold Apart at hS hSP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at h1 hS hSP
  refine hTk.keep h1 (fun b hb => hk b ?_ fun ho => ?_) (fun b hb => ?_) hh
  · unfold InRange at hb; simp only [Layouts.Transcript.byteSize] at hb; omega
  · have := hout b ho; unfold InRange at hb this; simp only [Layouts.Transcript.byteSize] at hb; omega
  · unfold ProofSafe proofAddr at hq
    unfold InRange at hb
    have e328 : regs .x11 + BitVec.ofNat 64 Layouts.Transcript.proof = regs .x11 + 328#64 := rfl
    rw [e328] at hb hq
    simp only [Layouts.Proof.byteSize] at hb
    rcases hq with hl | hl
    · unfold Env.Live at hl; simp only [Layouts.Proof.byteSize] at hl; exact hh.2 b (by omega)
    · refine hk b (by omega) fun ho => ?_
      have := hout b ho; unfold InRange at this; omega

/-- At the result's stores (instruction 169): `p338`'s state, `VS`, the row at the result's `+ 24`. -/
def S338W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (row slot : List E) (v' : E)
    (t' : Model.TState) (R : Reg → Word) (M : MachineState) : Prop :=
  ((R .x2 = top + 18446744073709550320#64 ∧ R .x8 = regs .x10) ∧ BaseM env ret top regs m M ∧
    VecT env M (top + 18446744073709550352#64) 16) ∧ VS env top regs slot v' t' M ∧
    EListAt M (regs .x10 + 24#64) (row.map Model.limbs) ∧ row.length = 64

/-- `memcpy`'s total and first contracts, the total precondition sealed (`CPre`). -/
theorem cp_sealedW {env : Env} {p : Lprog (Op Reg) Reg} {j need : Nat} (h : Runtime.MemcpyT.MemcpySpecT env p j need)
    (hP : MemcpySpec env p j need) :
    HoldsT env p j need (fun regs m => CPre env regs m ∧ (CopyPre false regs m ∧ CopyApart env regs m))
      (fun regs m r' m' => CopyPostT env regs m r' m' ∧ CopyPost env regs m r' m') CopyOut :=
  (cp_sealed h).of_holds_out hP

/-- **`memcpy`'s preconditions at the row's copy**: `1024` bytes from the row (`sp + 0xa8`) to `result + 0x18`, the
    result a caller's object, the row in the frame. -/
theorem capart_of {env : Env} {top : Word} {regs r : Reg → Word} {m M : MachineState} (hC : Ctx env top regs m)
    (hW : Windows env top M) (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hS : top.toNat ≤ (regs .x10).toNat)
    (h2 : r .x2 = top + 18446744073709550320#64) (h10 : r .x10 = regs .x10 + 24#64)
    (h11 : r .x11 = top + 18446744073709550488#64) (h12 : r .x12 = 1024#64) :
    CPre env r M ∧ (CopyPre false r M ∧ CopyApart env r M) := by
  have hc := cpre_of hC hW hlim hnx h2 h10 h11 h12
  refine ⟨hc, by unfold CPre CopyPreT at hc; exact hc.1, .inr ⟨⟨.inr ?_, ?_⟩, .inr ?_⟩⟩
  all_goals
    have hlS := hC.wS.lt
    have e2 := fr (top := top) (c := 18446744073709550320#64) (k := 1296) (by decide) (by omega)
    have e11 := fr (top := top) (c := 18446744073709550488#64) (k := 1128) (by decide) (by omega)
    have e10 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
    simp only [h2, h10, h11, h12, show (1024#64 : Word).toNat = 1024 from rfl, e2, e10, e11]
    omega

set_option rv_sym.heap true in
/-- **The row's copy into the result with values** (`memcpy` to `result + 0x18`, instructions 163 to 168): the
    result's `+ 24` holds the row. -/
theorem p326W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 1296 + needC ≤ need)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC) (hmcP : MemcpySpec env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {S Z W slot : List E} {v' : E} {t' : Model.TState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : top.toNat ≤ (regs .x10).toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, S338W env ret top regs m (Model.openRow S Z W (regs .x15).toNat (regs .x16).toNat) slot v' t'
      R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 338, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, F326V env ret top regs m S Z W slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, hB, hSW, h1⟩, hVS, hRow⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  rv_introT h2
  have hX := PLift.up (And.intro hB (And.intro h1 (And.intro hVS hRow)))
  clear hB h1 hVS hRow
  have hmc' := cp_sealedW hmc hmcP
  have hcp := fun (r : Reg → Word) => capart_of (r := r) hC (hW.after hc0 hn0) hlim (le_trans hn0 hnM) hS
  rv_symT hp stop [338] with [hL, hlim] using [hmc']
  · exact (hcp _ (by rg) (by rg; exact congrArg (· + 24#64) hSW) (by rg) (by rg)).1
  obtain ⟨hB, h1, hVS, hRow⟩ := hX.down
  have hwS := hC.wS
  have hlS := hwS.lt
  have hoS := hC.oS.1
  have hlay := env.layout
  have e10 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  have hco : ∀ a, CopyOut (updReg (Tactic.rf (R .x0) L.s7.hi (top + 18446744073709550320#64) (R .x3) (R .x4) (R .x5)
      (R .x6) (R .x7) (M.getMem (top + 18446744073709550376#64)) (R .x9)
      (M.getMem (top + 18446744073709550376#64) + 24#64) (top + 18446744073709550488#64) (1024#64) (R .x13)
      (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25)
      (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 676#64)) M a →
      (regs .x10).toNat + 24 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24 + 1024 := fun a h => by
    have := Runtime.VecHdrT.copyOut_in (P := regs .x10 + 24#64) (n := 1024)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [hSW])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)
      (by rw [e10]; have := hC.aS; omega) h
    rw [e10] at this
    exact this
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_22 hret1_15 (fun a ha => .inr (.inl (by
    have := hco a ha; unfold InRange; omega))) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inr (by
      have := hco a ha; unfold InRange; omega))
  have rd' : ∀ a : Word, top.toNat - 1296 ≤ a.toNat →
      (a.toNat < top.toNat ∨ 18446744073709551616 ≤ a.toNat) → m1.getMem a = M.getMem a := fun a h1 h2 =>
    rd a h1 fun h => by
      have := hco a h
      have := a.isLt
      rcases hoS with h3 | h3 <;> omega
  have hnx := hret1_14.2.1
  have hh : HeapKept env M m1 := HeapKept.of_frame hret1_14 hnM fun b hb => by have := hco b hb; omega
  have hhi : ∀ b : Word, top.toNat ≤ b.toNat → ¬ InRange (regs .x10) 1064 b → m1.getMem b = M.getMem b :=
    fun b hb ho => hret1_14.2.2 b fun hw => by
      rcases hw with hw | hw | hw | hw
      · rw [fr (k := 1296) (by decide) (by omega)] at hw; omega
      · omega
      · rw [hw] at hb; omega
      · have := hco b hw; unfold InRange at ho; omega
  obtain ⟨hTr, hMu, hv1, hv2, hF⟩ := hVS
  have k1 := fun (c : Word) (k : Nat) (hck : c.toNat + k = 18446744073709551616) (hk : k ≤ 1296) =>
    rd' (top + c) (by rw [fr hck (by omega)]; omega) (.inl (by rw [fr hck (by omega)]; omega))
  apply hok
  refine ⟨⟨⟨rfl, ?_⟩, hB1, keepV (k := 1264) h1 (by decide) (by decide) (by omega) hret1_14.1
    (fun a h1 h2 => rd' a h1 h2) (by omega)⟩, ⟨tr_out hB hC hT hTr hh hhi fun b hb => hb, ?_,
      (k1 _ 1272 (by decide) (by decide)).trans hv1, (k1 _ 1280 (by decide) (by decide)).trans hv2,
      (k1 _ 1200 (by decide) (by decide)).trans hF⟩, ?_, hRow.2⟩
  · show M.getMem _ = _
    exact hSW
  · refine muW_hi hMu (by rw [fr (k := 1264) (by decide) (by omega)]; omega) hh.1 hh.2 fun b h1 h2 => ?_
    rw [fr (k := 1264) (by decide) (by omega)] at h1 h2
    exact rd' b ((Nat.sub_le_sub_left (by decide) _).trans h1) (.inl (by omega))
  · refine elist_copy hRow.1 (by rw [e10]; have := hC.aS; omega)
      (by rw [fr (k := 1128) (by decide) (by omega)]; omega)
      (by simp only [List.length_map, hRow.2]; omega) fun k hk => ?_
    simp only [List.length_map, hRow.2] at hk
    have h17 := hret1_17 k (by rw [show (1024#64 : Word).toNat = 1024 from rfl]; omega)
    rw [hSW] at h17
    exact h17

/-- **The result's `Ok`** after its five stores: the slot's challenges (the header at `top - 1264` copied to the
    result's first three words), the row kept at `+ 24`, the final claim at `+ 1048`, the transcript kept. -/
theorem post_ok {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {slot row : List E}
    {v' : E} {t' : Model.TState} (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (hVS : VS env top regs slot v' t' M)
    (hRow : EListAt M (regs .x10 + 24#64) (row.map Model.limbs)) (hl : row.length = 64) :
    LiveVecAt env Layouts.E.byteSize EListAt
      (((((M.setMem (regs .x10) (M.getMem (top + 18446744073709550352#64))).setMem
        (regs .x10 + 8#64) (M.getMem (top + 18446744073709550360#64))).setMem (regs .x10 + 16#64)
        (M.getMem (top + 18446744073709550368#64))).setMem (regs .x10 + 1048#64)
        (M.getMem (top + 18446744073709550344#64))).setMem (regs .x10 + 1056#64)
        (M.getMem (top + 18446744073709550336#64))) (regs .x10) (slot.map Model.limbs) ∧
      EListAt (((((M.setMem (regs .x10) (M.getMem (top + 18446744073709550352#64))).setMem
        (regs .x10 + 8#64) (M.getMem (top + 18446744073709550360#64))).setMem (regs .x10 + 16#64)
        (M.getMem (top + 18446744073709550368#64))).setMem (regs .x10 + 1048#64)
        (M.getMem (top + 18446744073709550344#64))).setMem (regs .x10 + 1056#64)
        (M.getMem (top + 18446744073709550336#64))) (regs .x10 + 24#64) (row.map Model.limbs) ∧
      EAt (((((M.setMem (regs .x10) (M.getMem (top + 18446744073709550352#64))).setMem
        (regs .x10 + 8#64) (M.getMem (top + 18446744073709550360#64))).setMem (regs .x10 + 16#64)
        (M.getMem (top + 18446744073709550368#64))).setMem (regs .x10 + 1048#64)
        (M.getMem (top + 18446744073709550344#64))).setMem (regs .x10 + 1056#64)
        (M.getMem (top + 18446744073709550336#64))) (regs .x10 + 1048#64) (Model.limbs v') ∧
      TranscriptAt env (((((M.setMem (regs .x10) (M.getMem (top + 18446744073709550352#64))).setMem
        (regs .x10 + 8#64) (M.getMem (top + 18446744073709550360#64))).setMem (regs .x10 + 16#64)
        (M.getMem (top + 18446744073709550368#64))).setMem (regs .x10 + 1048#64)
        (M.getMem (top + 18446744073709550344#64))).setMem (regs .x10 + 1056#64)
        (M.getMem (top + 18446744073709550336#64))) (regs .x11) t' := by
  have hlay := env.layout
  have hwS := hC.wS
  have hlS := hwS.lt
  have hnM := hB.1.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hB.1.1.1 hnM
  obtain ⟨hTr, ⟨ptr, cap, hv, hlv⟩, hv1, hv2, -⟩ := hVS
  generalize hX : ((((M.setMem (regs .x10) (M.getMem (top + 18446744073709550352#64))).setMem
    (regs .x10 + 8#64) (M.getMem (top + 18446744073709550360#64))).setMem (regs .x10 + 16#64)
    (M.getMem (top + 18446744073709550368#64))).setMem (regs .x10 + 1048#64)
    (M.getMem (top + 18446744073709550344#64))).setMem (regs .x10 + 1056#64)
    (M.getMem (top + 18446744073709550336#64)) = X
  have t8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have t16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have t1048 : (regs .x10 + 1048#64).toNat = (regs .x10).toNat + 1048 := toNat_add_ofNat (by omega)
  have t1056 : (regs .x10 + 1056#64).toNat = (regs .x10).toNat + 1056 := toNat_add_ofNat (by omega)
  have hk : ∀ b : Word, ((regs .x10).toNat + 1064 ≤ b.toNat ∨ b.toNat < (regs .x10).toNat ∨
      ((regs .x10).toNat + 24 ≤ b.toNat ∧ b.toNat < (regs .x10).toNat + 1048)) → X.getMem b = M.getMem b := by
    intro b hb
    have n0 : b ≠ regs .x10 := Tactic.ne_of_toNat (by omega)
    have n8 : b ≠ regs .x10 + 8#64 := Tactic.ne_of_toNat (by rw [t8]; omega)
    have n16 : b ≠ regs .x10 + 16#64 := Tactic.ne_of_toNat (by rw [t16]; omega)
    have n1048 : b ≠ regs .x10 + 1048#64 := Tactic.ne_of_toNat (by rw [t1048]; omega)
    have n1056 : b ≠ regs .x10 + 1056#64 := Tactic.ne_of_toNat (by rw [t1056]; omega)
    rw [← hX, MachineState.getMem_setMem_ne n1056, MachineState.getMem_setMem_ne n1048,
      MachineState.getMem_setMem_ne n16, MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_ne n0]
  have hn : env.next X = env.next M := by
    rw [← hX]
    have hne : ∀ k, k + 8 ≤ 1064 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk =>
      hwS.ne_next (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    rw [Tactic.next_setMem (hne 1056 (by decide)), Tactic.next_setMem (hne 1048 (by decide)),
      Tactic.next_setMem (hne 16 (by decide)), Tactic.next_setMem (hne 8 (by decide)),
      Tactic.next_setMem (by simpa using hne 0 (by decide))]
  have hh : HeapKept env M X := ⟨by rw [hn], fun b hb => hk b (.inr (.inl (by omega)))⟩
  have g0 : X.getMem (regs .x10) = M.getMem (top + 18446744073709550352#64) := by
    rw [← hX, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t1056]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t1048]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t16]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t8]; omega))]
    exact MachineState.getMem_setMem_eq
  have g8 : X.getMem (regs .x10 + 8#64) = M.getMem (top + 18446744073709550360#64) := by
    rw [← hX, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t8, t1056]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t8, t1048]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t8, t16]; omega))]
    exact MachineState.getMem_setMem_eq
  have g16 : X.getMem (regs .x10 + 16#64) = M.getMem (top + 18446744073709550368#64) := by
    rw [← hX, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t16, t1056]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t16, t1048]; omega))]
    exact MachineState.getMem_setMem_eq
  have g1048 : X.getMem (regs .x10 + 1048#64) = M.getMem (top + 18446744073709550344#64) := by
    rw [← hX, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t1048, t1056]; omega))]
    exact MachineState.getMem_setMem_eq
  have g1056 : X.getMem (regs .x10 + 1056#64) = M.getMem (top + 18446744073709550336#64) := by
    rw [← hX]; exact MachineState.getMem_setMem_eq
  have t24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  refine ⟨⟨ptr, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, hv.elems.keep (hh.keeps hlv)⟩, by
      unfold Env.Live at hlv ⊢; rw [hn]; exact hlv⟩,
    hRow.keep fun b hb => hk b (.inr (.inr (by
      unfold InRange at hb; simp only [List.length_map, hl, Layouts.E.byteSize] at hb; rw [t24] at hb; omega))),
    ⟨?_, ?_⟩, tr_out hB hC hT hTr hh (fun b hb ho => hk b (by unfold InRange at ho; omega)) fun b hb => hb⟩
  · rw [Runtime.VecHdrT.vecPtr_eq, g8, ← hv.ptr_eq, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
  · rw [Runtime.VecHdrT.vecCap_eq, g0, ← hv.cap_eq, Runtime.VecHdrT.vecCap_eq]
  · rw [Runtime.VecHdrT.vecLen_eq, g16, ← hv.len_eq, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
  · show X.getMem (regs .x10 + 1048#64 + 0#64) = _
    rw [BitVec.add_zero, g1048, hv1]
  · show X.getMem (regs .x10 + 1048#64 + 8#64) = _
    rw [BitVec.add_assoc, show (1048#64 : Word) + 8#64 = 1056#64 from rfl, g1056, hv2]

set_option rv_sym.heap true in
/-- **The slot's challenges and the final claim into the result with values** (instructions 169 to 179), to the
    return: the run is the slot's `sumcheck` and the row (`run_some`), and the result holds its `Ok`. -/
theorem p338W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim} {v : E} {slot : List E} {v' : E} {t' : Model.TState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : top.toNat ≤ (regs .x10).toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hrun : (Model.TM.sumcheck v 3 (List.replicate (sbOf regs) none)).run t = some ((slot, v'), t'))
    (hret : ∀ R M, RetW env ret top regs m t c v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 366, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S338W env ret top regs m (Model.openRow (segsOf regs c) (Model.eqKernelRust slot) c.weights
      (regs .x15).toNat (regs .x16).toNat) slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 338, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, h1⟩, hVS, hRow, hl⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro h1 (And.intro hVS (And.intro hRow hl))))
  clear hB h1 hVS hRow hl
  rv_symT hp stop [366] with [hlim]
  obtain ⟨hB, h1, hVS, hRow, hl⟩ := hX.down
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hB.1.1.1 hB.1.1.2.1
  have t8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have t16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hv := Transcript.SumcheckT.hdrV_at 18446744073709550352#64 h1
  simp only [BitVec.reduceAdd] at hv
  have hV3 := Transcript.NextScalarsT.vecT_stores (hwS.sub (Nat.le_refl _) (by omega)) haS hv.1 hv.2.1 hv.2.2
  apply hret
  refine ⟨⟨rfl, ?_, fun _ => ?_⟩, ?_⟩
  · exact (base_out (base_out (base_out (base_out (base_out hB hC hlim (Nat.le_refl _) (by omega)).1 hC hlim
      (by omega) (by omega)).1 hC hlim (by omega) (by omega)).1 hC hlim (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega)).1 hC hlim (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)])).1
  · have t1 : (regs .x10 + 1048#64).toNat = (regs .x10).toNat + 1048 := toNat_add_ofNat (by omega)
    have t2 : (regs .x10 + 1056#64).toNat = (regs .x10).toNat + 1056 := toNat_add_ofNat (by omega)
    refine vec_keep3 hV3 ?_ ?_ ?_ ?_
    · have n1 : regs .x10 + 1048#64 ≠ env.nextAddr := hwS.ne_next (by omega) (by omega)
      have n2 : regs .x10 + 1056#64 ≠ env.nextAddr := hwS.ne_next (by omega) (by omega)
      rw [Tactic.next_setMem n2, Tactic.next_setMem n1]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  · simp only [Spec.Keccak.Open.Post]
    rw [run_some hrun]
    exact post_ok hB hC hlim hS hT hVS hRow hl

end Rv64mc.Proof.Keccak.OpenW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.ret_okW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.ret_okW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.elist_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.elist_copy

/-- info: 'Rv64mc.Proof.Keccak.OpenW.tr_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.tr_out

/-- info: 'Rv64mc.Proof.Keccak.OpenW.cp_sealedW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.cp_sealedW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.capart_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.capart_of

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p326W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p326W

/-- info: 'Rv64mc.Proof.Keccak.OpenW.post_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.post_ok

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p338W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p338W

