/-
  Rv64mcFaithful.ProofF.Hash.KeccakHash.Exit

  `keccak_hash`'s last permutation and return: `keccak_f` of the padded state (`perm_ok`, labels 583 to 585, to
  `Fin`), the first four lanes stored byte by byte little-endian into the digest's slot, which is
  `Model.keccakHashRust` of the data (`digest_ok`, labels 586 to 649, to `Done`, by the legacy
  `KeccakHashP.keccakHashRust_eq`), the saved registers restored and the return with the contract's postcondition
  (`ret_ok`, labels 650 to 664).

  ## Main results

  * `perm_ok`, `digest_ok`, `ret_ok`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakHash.Defs

namespace Rv64mc.ProofF.Hash.KeccakHash

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakHash (Link tmpl)
open Rv64mc.Proof.Hash.KeccakHashP (St)
open Rv64mc.ProofF.Shared (KeccakFC)
open Rv64mc.Proof.Runtime.SavedT (Saved)

set_option rv_sym.heap true in
/-- **The last permutation** (labels 583 to 585), from `PadIn` to `Fin`. -/
theorem perm_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needF : Nat} (hkf : KeccakFC env p L.keccakF.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env top regs m) (hneed : env.stackLimit.toNat + (FRAME + needF) ≤ top.toNat)
    (hk : ∀ R M, Fin env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1172, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hP : PadIn env ret top regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1166, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hK, h2, h8, hl⟩ := hP
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hst := hK.2.2.1
  have hcode := hK.2.2.2
  have htop := hW.top_le
  have hFR : env.stackLimit.toNat + 0x1f0 ≤ top.toNat := hroom
  unfold Fin at hk
  set ws := padSt (bytesFrom m (regs .x11) (regs .x12).toNat) (regs .x12).toNat with hws
  clear_value ws
  have hl25 : ws.length = 25 := by
    rw [hws, padSt, Proof.Hash.XorBlockLanes.length_xorBlockRust, Proof.Hash.KeccakHashP.length_St]
  have hwa : WordsAt M (top + 18446744073709551176#64) ws :=
    ⟨by rw [hl25, BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
    fun k hk' => by rw [laneA_eq, hl k (by omega), List.getD_eq_getElem]⟩
  have hkfw := hkf ws
  have hR := And.intro h2 h8
  rv_introT hR
  rv_symTH hp stop [1172] with [hL] using [hkfw]
  have e1 : (top + 18446744073709551120#64).toNat = top.toNat - 0x1f0 := toNat_add_neg' rfl (by omega)
  have e2 : (top + 18446744073709551176#64).toNat = top.toNat - 0x1b8 := toNat_add_neg' rfl (by omega)
  have hkw : FrameW (BodyW env top) M m1 := fun a ha => hret1_14 a fun hw => ha (by
    unfold StackW Shared.stateW at hw
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e1, e2] at hw
    unfold BodyW; omega)
  exact hk _ _ ⟨Kept.body hroom hK hkw hret1_15 hret1_17, rfl, rfl,
    lanes_of_words hret1_16 (Proof.Hash.KeccakHashP.length_keccakFRust hl25)⟩


set_option maxHeartbeats 450000 in -- 32 byte reads through the 32 byte stores of the digest
set_option maxRecDepth 4000 in -- simp through the chain of 32 byte stores
set_option rv_sym.heap true in
/-- **The digest stored** (labels 586 to 649), from `Fin` to `Done`. -/
theorem digest_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env top regs m)
    (hk : ∀ R M, Done env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1300, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hF : Fin env ret top regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1172, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨hS, hFr, hst, hcode⟩, h2, h8, hl⟩ := hF
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hoal := C.oal
  have holo := C.olo
  have hohi := C.ohi
  have hFR : env.stackLimit.toNat + 0x1f0 ≤ top.toNat := hroom
  have hlen := length_bytesFrom m (regs .x11) (regs .x12).toNat
  unfold Done at hk
  set bs := bytesFrom m (regs .x11) (regs .x12).toNat with hbs
  clear_value bs
  have hR := And.intro h2 h8
  rv_introT hR
  rv_symTH hp stop [1300]
  refine hk _ _ ⟨⟨?sv, ?fr, ?st, ?code⟩, rfl, ?dig⟩
  case sv =>
    refine Rv64mc.ProofF.RingSwitch.saved_frame hS (W := outW regs) ?_ fun c hc h => ?_
    · rv_frameTH
    · have := Rv64mc.ProofF.RingSwitch.slot_toNat (top := top) (by omega) hc; unfold outW at h; omega
  case fr =>
    refine hFr.trans (W' := outW regs) ?_ fun a h => .inr h
    rv_frameTH
  case st => rv_staticTH
  case code => simp only [MachineState.code_setByte]; exact hcode
  case dig =>
    have w0 := hl 0 (by decide)
    have w1 := hl 1 (by decide)
    have w2 := hl 2 (by decide)
    have w3 := hl 3 (by decide)
    simp only [laneA, Nat.reduceMul, Nat.reduceAdd] at w0 w1 w2 w3
    rw [Proof.Hash.KeccakHashP.keccakHashRust_eq, hlen]
    change DigestAt _ _ ((List.range 4).flatMap fun i =>
      Model.toLeBytes ((Model.keccakFRust (padSt bs (regs .x12).toNat)).getD i 0))
    refine ⟨by simp [Model.toLeBytes], by simp [Model.toLeBytes]; omega, fun k hk => ?_⟩
    have hk' : k < 32 := by simpa [Model.toLeBytes] using hk
    rw [digest_getElem _ hk']
    interval_cases k
    all_goals
      simp (disch := decide) only [BitVec.add_zero, getByte_setByte_off, getByte_setByte_base,
        getByte_setByte_base', getByte_setByte_eq]
      simp only [w0, w1, w2, w3, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, BitVec.truncate_eq_setWidth,
        BitVec.ushiftRight_zero]


set_option rv_sym.heap true in
/-- **The epilogue** (labels 650 to 664): the return with `KeccakH`'s postcondition. -/
theorem ret_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env top regs m) (h2top : regs .x2 = top)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m _ m' => DigestAt m' (regs .x10)
      (Model.keccakHashRust ((List.range (regs .x12).toNat).map fun k => m.getByte (regs .x11 + BitVec.ofNat 64 k))))
      (fun regs _ a => StackW env (regs .x2)
        (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 32) a)
      ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {R : Reg → Word} {M : MachineState} (hD : Done env ret top regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1300, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨hS, hFr, hst, hcode⟩, h2, hd⟩ := hD
  simp only [Saved] at hS
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, -⟩ := hS
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hFR : env.stackLimit.toNat + 0x1f0 ≤ top.toNat := hroom
  have hR : R .x2 = top + 0xfffffffffffffe10#64 := h2
  rv_introT hR
  rv_symTH hp stop []
  · unfold AbiRegs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (rv_mem; first | with_reducible rfl | with_reducible assumption)
  · intro a ha; rw [h2top]; exact ha
  · exact hd

end Rv64mc.ProofF.Hash.KeccakHash
