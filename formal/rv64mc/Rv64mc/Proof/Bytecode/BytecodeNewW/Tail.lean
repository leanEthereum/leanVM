/-
  Rv64mc.Proof.Bytecode.BytecodeNewW.Tail

  `Bytecode::new`'s functional tail (`tailW`, from instruction 238, label 119), `BytecodeNewT.tail` with the result's
  value: the IV copied from the frame into the result by `memcpy`, the header `(K, Bk, K)` and the length stored. From
  the digest at `sp` and the `K` blocks made (`BlockW`), the result is `Model.newRust ws` (`result_ok`).

  ## Main results

  * `valid_ne`, `result_ok`, `tailW`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewW.Base

namespace Rv64mc.Proof.Bytecode.BytecodeNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Transcript (ArrayAt LiveVecAt)
open Rv64mc.Spec.Walk (BlockAt MemberAt HalvesAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.BytecodeNewT (Common Mem slots)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- Valid words are some. -/
theorem valid_ne {ws : List Word} (hv : Model.validEncodingRust ws = true) : ws.length ≠ 0 := by
  intro h0
  simp [Model.validEncodingRust, h0] at hv

/-- **The result is `Model.newRust ws`**: at `a` the header `(K, Bk, K)`, the length and the IV, the `K` blocks from
    `Bk` those `M` held, kept by `X` from `Bk` up to `M`'s `NEXT`. -/
theorem result_ok {env : Env} {ws : List Word} {M X : MachineState} {a K Bk : Word}
    (hv : Model.validEncodingRust ws = true)
    (h0 : X.getMem a = K) (h8 : X.getMem (a + 8#64) = Bk) (h16 : X.getMem (a + 16#64) = K)
    (h24 : X.getMem (a + 24#64) = BitVec.ofNat 64 ws.length)
    (hiv : BytesAt X (a + 32#64) (Model.fiatShamirIvRust ws))
    (hK : K.toNat = (ws.length + 16383) / 16384) (hK63 : K.toNat * 24 < 2 ^ 63)
    (hbl : ∀ j, j < K.toNat → BlockW env (Bk.toNat + 24 * K.toNat) M (Bk + BitVec.ofNat 64 (24 * j))
      (Model.blockMembersRust (chunk ws j)))
    (hB8 : Bk.toNat % 8 = 0) (hBn : Bk.toNat + 24 * K.toNat ≤ (env.next M).toNat)
    (hk : ∀ b : Word, Bk.toNat ≤ b.toNat → b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    Spec.Bytecode.New.ResultBytecodeAt env X a (Model.newRust ws) := by
  have hnew : Model.newRust ws = some ⟨ws.length, Model.fiatShamirIvRust ws,
      (Model.chunksW 16384 ws).map Model.blockMembersRust⟩ := by
    simp only [Model.newRust, hv, ↓reduceIte]; rfl
  have hcl := chunksW_length ws
  have hnx := (env.next M).isLt
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  rw [hnew]
  refine ⟨?_, ?_⟩
  · show X.getMem (a + BitVec.ofNat 64 0) ≠ BitVec.ofNat 64 18446744073709551615
    rw [e0, h0]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  show Spec.Walk.BytecodeAt env X (a + BitVec.ofNat 64 0) _
  rw [e0]
  refine ⟨h24, ⟨by simp [Model.fiatShamirIvRust, Model.keccakHashRust, List.length_flatMap,
    Model.length_toLeBytes], hiv⟩, ?_⟩
  show LiveVecAt env 24 (ArrayAt 24 (BlockAt env)) X (a + BitVec.ofNat 64 0) _
  rw [e0]
  have hlen : ((Model.chunksW 16384 ws).map Model.blockMembersRust).length = K.toNat := by
    rw [List.length_map, hcl, hK]
  refine ⟨Bk, K.toNat, ⟨h8, by rw [Runtime.ReserveT.vecCap_eq, h0]; simp, ?_, by rw [hlen], by omega, ?_⟩,
    by unfold Env.Live; rw [hlen]; omega⟩
  · show X.getMem (a + 16#64) = _
    rw [h16, hlen]
    simp
  · intro j hj
    rw [hlen] at hj
    have ej : (Bk + BitVec.ofNat 64 (24 * j)).toNat = Bk.toNat + 24 * j := toNat_add_ofNat (by omega)
    have hq : ∀ c, c < 24 → X.getMem (Bk + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 c) =
        M.getMem (Bk + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 c) := fun c hc =>
      hk _ (by rw [toNat_add_ofNat (by omega), ej]; omega) (by rw [toNat_add_ofNat (by omega), ej]; omega)
    have hmv := block_move (hbl j hj) (by omega) (hq 0 (by decide)) (hq 8 (by decide)) (hq 16 (by decide))
      (fun b h1 h2 => hk b (by omega) h2) hn
    rw [List.getElem_map, chunksW_getElem]
    exact hmv.1

set_option rv_sym.heap true in
/-- **The tail**, from instruction 238 (label 119): `BytecodeNewT.tail`, the result `Model.newRust ws`. -/
theorem tailW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hn : 128 ≤ need) (hnM : 128 + needM ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM) {ws : List Word}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env ws) (Spec.Whir.SretOut 64) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 64) (hwin : InWin env (regs .x10) 64) (hal : (regs .x10).toNat % 8 = 0)
    (hv : Model.validEncodingRust ws = true) (h12 : regs .x12 = BitVec.ofNat 64 ws.length) {K Bk : Word} :
    ∀ R M, Common env m top ret regs R M → R .x21 = K → R .x19 = Bk → R .x18 = K → K.toNat * 24 < 2 ^ 63 →
      (env.next m).toNat ≤ Bk.toNat → Bk.toNat + 24 * K.toNat ≤ (env.next M).toNat → Bk.toNat % 8 = 0 →
      BlocksT env M Bk K.toNat → BlocksReprT.After M Bk K.toNat K.toNat →
      BytesAt M (top + 18446744073709551488#64) (Model.fiatShamirIvRust ws) →
      K.toNat = (ws.length + 16383) / 16384 →
      (∀ j, j < K.toNat → BlockW env (Bk.toNat + 24 * K.toNat) M (Bk + BitVec.ofNat 64 (24 * j))
        (Model.blockMembersRust (chunk ws j))) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h21 h19 h18 hK63 hB0 hBn hB8 hbl hfr hdg hKe hbw
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnM := hMem.1.2.1
  have hnm := hMem.1.1
  have hge := hW.next_ge
  have h64 := hown.2
  have e32 : (regs .x10 + 32#64).toNat = (regs .x10).toNat + 32 := toNat_add_ofNat (by omega)
  have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have hsep : (regs .x10).toNat + 64 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat := hown.1
  have hI := And.intro hcom (And.intro h21 (And.intro h19 h18))
  rv_introT hI
  rv_symT hp stop [276] with [hL] using [hcp]
  · -- `memcpy`'s ranges
    have c32 : (32#64 : Word).toNat = 32 := rfl
    rw [e32, c32]
    unfold InWin at hwin
    refine .inr ⟨?_, ?_, ?_, ?_⟩
    · omega
    · unfold OffStack; rw [t128, e32]; omega
    · have := hW.top_le; have := hW.nextAddr_ge; rw [inWindow_iff, t128]; omega
    · unfold OffStack; rw [t128]; omega
  · -- the header's stores and the return
    have hcout : ∀ b, CopyOut (updReg (Tactic.rf (R .x0) L.s8.hi (top + 18446744073709551488#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (regs .x10) (regs .x12) (regs .x10 + 32#64) (top + 18446744073709551488#64) (32#64)
        (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) K Bk (R .x20) K (R .x22) (R .x23) (regs .x24) (regs .x25)
        (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 496#64)) M b →
        (regs .x10).toNat + 32 ≤ b.toNat ∧ b.toNat < (regs .x10).toNat + 64 := fun b hb => by
      have := Runtime.VecHdrT.copyOut_in (P := regs .x10 + 32#64) (n := 32) (by exact rfl) (by exact rfl)
        (by rw [e32]; omega) hb
      rw [e32] at this; exact ⟨this.1, by have := this.2; omega⟩
    have hM1 := hMem.call (K := 72) slots (by omega) (by omega) hret1_14 hret1_19 hret1_15
      (fun a ha => .inr (.inr (.inr (by have := hcout a ha; exact ⟨by omega, by omega⟩))))
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by omega)) fun ho => by have := hcout a ho; omega)
    have hF1 := hM1.1
    have hcb := hret1_17
    clear hret1_17
    rv_symT hp with [hL]
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
    have hne : ∀ a : Word, (regs .x10).toNat ≤ a.toNat → a.toNat < (regs .x10).toNat + 64 →
        a ≠ env.nextAddr := fun a h1 h2 he => by
      rw [he] at h1 h2; have := hW.nextAddr_ge; unfold InWin at hwin; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rv_closeT
    · refine Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF1 ?_
        (hne (regs .x10) (by omega) (by omega))) ?_ (hne (regs .x10 + 8#64) (by omega) (by omega))) ?_
        (hne (regs .x10 + 16#64) (by omega) (by omega))) ?_ (hne (regs .x10 + 24#64) (by omega) (by omega)) <;>
        exact ⟨by omega, by omega⟩
    · have hst : ∀ (X : MachineState) (a v : Word), env.Static X → (regs .x10).toNat ≤ a.toNat →
          a.toNat < (regs .x10).toNat + 64 → env.Static (X.setMem a v) := fun X a v hX h1 h2 =>
        Tactic.static_store hX (by unfold InWin at hwin; have := hW.nextAddr_ge; omega)
      exact hst _ _ _ (hst _ _ _ (hst _ _ _ (hst _ _ _ hret1_15 (by omega) (by omega)) (by omega) (by omega))
        (by omega) (by omega)) (by omega) (by omega)
    · have nx : ∀ (X : MachineState) (a v : Word), (regs .x10).toNat ≤ a.toNat → a.toNat < (regs .x10).toNat + 64 →
          env.next (X.setMem a v) = env.next X := fun X a v h1 h2 => Tactic.next_setMem (hne a h1 h2)
      have hn1 := hret1_14.1
      have hnx : (env.next M).toNat ≤ (env.next ((((m1.setMem (regs .x10) K).setMem (regs .x10 + 8#64) Bk).setMem
          (regs .x10 + 16#64) K).setMem (regs .x10 + 24#64) (regs .x12))).toNat := by
        rw [nx _ _ _ (by omega) (by omega), nx _ _ _ (by omega) (by omega), nx _ _ _ (by omega) (by omega),
          nx _ _ _ (by omega) (by omega)]; exact hn1
      have hkM : ∀ b : Word, (env.next m).toNat ≤ b.toNat → b.toNat < (env.next M).toNat →
          MachineState.getMem ((((m1.setMem (regs .x10) K).setMem (regs .x10 + 8#64) Bk).setMem
            (regs .x10 + 16#64) K).setMem (regs .x10 + 24#64) (regs .x12)) b = M.getMem b := fun b h1 h2 => by
        have := hW.nextAddr_ge
        have hb : b.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 64 ≤ b.toNat := by omega
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
          (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
        exact keep1_2 b (.inl h2) fun ho => by have := hcout b ho; omega
      have r0 : MachineState.getMem ((((m1.setMem (regs .x10) K).setMem (regs .x10 + 8#64) Bk).setMem
          (regs .x10 + 16#64) K).setMem (regs .x10 + 24#64) (regs .x12)) (regs .x10) = K := by
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
          (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
          MachineState.getMem_setMem_eq]
      have r8 : MachineState.getMem ((((m1.setMem (regs .x10) K).setMem (regs .x10 + 8#64) Bk).setMem
          (regs .x10 + 16#64) K).setMem (regs .x10 + 24#64) (regs .x12)) (regs .x10 + 8#64) = Bk := by
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
          (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      have r16 : MachineState.getMem ((((m1.setMem (regs .x10) K).setMem (regs .x10 + 8#64) Bk).setMem
          (regs .x10 + 16#64) K).setMem (regs .x10 + 24#64) (regs .x12)) (regs .x10 + 16#64) = K := by
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      have r24 : MachineState.getMem ((((m1.setMem (regs .x10) K).setMem (regs .x10 + 8#64) Bk).setMem
          (regs .x10 + 16#64) K).setMem (regs .x10 + 24#64) (regs .x12)) (regs .x10 + 24#64) =
          BitVec.ofNat 64 ws.length := by
        rw [MachineState.getMem_setMem_eq, h12]
      have hBuf : BufT env ((((m1.setMem (regs .x10) K).setMem (regs .x10 + 8#64) Bk).setMem
          (regs .x10 + 16#64) K).setMem (regs .x10 + 24#64) (regs .x12)) K Bk 24 :=
        .inr ⟨by omega, by unfold Env.Live; omega, hB8⟩
      -- the IV, copied
      have hiv : BytesAt ((((m1.setMem (regs .x10) K).setMem (regs .x10 + 8#64) Bk).setMem
          (regs .x10 + 16#64) K).setMem (regs .x10 + 24#64) (regs .x12)) (regs .x10 + 32#64)
          (Model.fiatShamirIvRust ws) := by
        have hl : (Model.fiatShamirIvRust ws).length = 32 := by
          simp [Model.fiatShamirIvRust, Model.keccakHashRust, List.length_flatMap, Model.length_toLeBytes]
        refine ⟨by rw [e32, hl]; omega, fun k hk' => ?_⟩
        rw [hl] at hk'
        have ek : (regs .x10 + 32#64 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + 32 + k := by
          rw [toNat_add_ofNat (by omega), e32]
        have hal' := toNat_alignToDword (regs .x10 + 32#64 + BitVec.ofNat 64 k)
        rw [ek] at hal'
        rw [getByte_setMem_ne (ne_of_toNat (by rw [e24]; omega)), getByte_setMem_ne (ne_of_toNat (by rw [e16]; omega)),
          getByte_setMem_ne (ne_of_toNat (by rw [e8]; omega)), getByte_setMem_ne (ne_of_toNat (by omega))]
        rw [hcb k (by exact hk')]
        exact hdg.2 k (by rw [hl]; exact hk')
      unfold PostF
      refine ⟨?_, ?_⟩
      · unfold BytecodeNewT.PostT
        right
        have ec : ∀ (X : MachineState), X.getMem (rvCapAt (regs .x10)) = X.getMem (regs .x10) :=
          fun X => congrArg X.getMem (BitVec.add_zero _)
        refine ⟨⟨Runtime.MemsetT.InWin.sub hwin (by omega) (by simp only [Layouts.Vec.byteSize]; omega),
          ⟨Runtime.MemsetT.InWin.sub hwin (by omega) (by simp only [Layouts.RawVecInner.byteSize]; omega), hal,
            by rw [ec, r0, show rvPtrAt (regs .x10) = regs .x10 + 8#64 from rfl, r8]; exact hBuf,
            by rw [ec, r0]; exact hK63⟩,
          by rw [Runtime.ReserveT.vecCap_eq, r0]; exact le_of_eq (congrArg BitVec.toNat r16)⟩, ?_, ?_⟩
        · change BlocksT env _ (MachineState.getMem _ (regs .x10 + 8#64))
            (MachineState.getMem _ (regs .x10 + 16#64)).toNat
          rw [r8, r16]
          exact hbl.keep_after hfr le_rfl (by omega) (fun b hb => hkM b (by omega) (by omega)) hnx
        · rw [Runtime.ReserveT.vecCap_eq, r0]
          change K.toNat = 0 ∨ env.Fresh m _ (MachineState.getMem _ (regs .x10 + 8#64)) _
          rw [r8]
          exact .inr ⟨hB0, by omega⟩
      · exact result_ok hv r0 r8 r16 r24 hiv hKe hK63 hbw hB8 hBn (fun b h1 h2 => hkM b (by omega) h2) hnx

end Rv64mc.Proof.Bytecode.BytecodeNewW
