/-
  Rv64mc.Proof.WalkB.S0

  `walk`'s part `S0` with no abort (template labels 14 to 22): `Transcript::new` into the frame's slot `tr top`, then
  `I23B`. As `WalkT.s0`, it starts from the prologue's cut with the memory at or above `top` as at the entry
  (`I14aB`, `WalkT.I14a`'s counterpart; `S0aB`): `I14B` alone gives the memory only as `Mem`, which lets the result's
  80 bytes differ from the entry's, and `Ctx` does not set them apart from the proof, so from `I14B` alone the
  proof's words (`ProofT`, which `Transcript::new` asks) may have changed.

  `Transcript::new` is called by its contract with `NEXT` kept (`Table/BoolB3b.transcriptNewW`'s statement) and by a
  contract of its ground state (`TnGround`): the transcript's sponge has no ground challenge waiting. The partial
  functional contract (`Spec.Transcript.New.spec`, whose sponge is the Model's `TState.new`, ground `none`) asks the
  proof as a Model proof (`ProofAt`: its stream live below `NEXT`, its openings Model Merkle paths), which `walk`'s
  precondition does not give, and the total one (`TranscriptNewT.PostT`) gives the tag `0` or `1` only. So
  `TnGround` is proved over the templates (`tnGround`): `SpongeNewT.total`'s proof with the tag `0` its tail stores
  (`NewGround.spongeG`), and `TranscriptNewT.kept`'s over it with the tag kept (`NewGround.tnKept`), since its tail
  writes the transcript from offset `328` on.

  The bytecode's facts (`BcB`) are kept by every memory that agrees with the state's below `NEXT` and at or above
  `top` (`bcB_keep`), and the proof's stream stays `Placed` (`streamPlaced_of`).

  ## Main definitions

  * `NewGround.SpongePostG`, `NewGround.SpongeG`, `NewGround.PostKG`
  * `I14aB`, `S0aB`, `TnGround`, `NewPostB`

  ## Main results

  * `NewGround.spongeTail`, `NewGround.spongeG`, `NewGround.tnTail`, `NewGround.tnKept`
  * `bcB_keep`, `streamPlaced_of`, `tnGround`, `newSealedB`, `s0aB`
-/

import Rv64mc.Proof.WalkB.Defs
import Rv64mc.Proof.WalkB.KeepsNext
import Rv64mc.Proof.WalkT.S0
import Rv64mc.Proof.Layout.BuildLayoutF.TailOkLay
import Rv64mc.Core.HoldsTComb
import Rv64mc.Proof.Transcript.TranscriptNewT

/-! ## `Transcript::new`'s ground state

The contract `WalkB.S0` takes of `Transcript::new`'s ground tag (`WalkB.TnGround`), proved over the templates:
`SpongeNewT.total` with the tag `0` in the postcondition (`spongeG`; its tail stores it), and `TranscriptNewT.kept`
over it with the tag kept (`tnKept`; its tail writes the transcript from offset `328` on). -/

namespace Rv64mc.Proof.Transcript.NewGround

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SpongeNewT (getMem_zero_of_bytes off320)

/-- `Sponge::new`'s template. -/
abbrev SLink := Gen.Verifier.Transcript.Sponge.New.Link
/-- `Sponge::new`'s template. -/
abbrev stmpl := Gen.Verifier.Transcript.Sponge.New.tmpl
/-- `Transcript::new`'s template. -/
abbrev TLink := Gen.Verifier.Transcript.Transcript.New.Link
/-- `Transcript::new`'s template. -/
abbrev ttmpl := Gen.Verifier.Transcript.Transcript.New.tmpl

/-- `Sponge::new`'s postcondition with its ground tag: `SpongeT`, the tag `None`'s (`0`). -/
def SpongePostG (env : Env) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  SpongeT env m' (regs .x10) ∧ m'.getMem (regs .x10) = 0#64

/-- **`Sponge::new` with its ground tag**: `SpongeNewT.specT` with `SpongePostG`. -/
def SpongeG (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SpongeNewT.PreT env) (SpongePostG env) (Spec.Whir.SretOut Layouts.Sponge.byteSize)

/-- `Transcript::new`'s run's postcondition with the tag: `TranscriptNewT.PostK`, the tag `0`. -/
def PostKG (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TranscriptNewT.PostK env regs m r' m' ∧ m'.getMem (regs .x10) = 0#64

set_option rv_sym.heap true in
/-- `SpongeNewT.tail_ok` with the tag: the state copied into the slot, the tag and the queue zeroed, the return. -/
theorem spongeTail (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : SLink) (hp : p[i]? = some (stmpl L))
    (hL : L.WF p) {need needS needC : Nat} (hnS : 224 + needS ≤ need) (hnC : 224 + needC ≤ need)
    (hset : Runtime.MemsetBytesT.MemsetSpecT env p L.memset.idx needS)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (SpongePostG env) (Spec.Whir.SretOut Layouts.Sponge.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (ha8 : (regs .x10).toNat % 8 = 0) (hw : InWin env (regs .x10) 328) (ho : env.Owned m top (regs .x10) 328) :
    ∀ R M, SpongeNewT.TailInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 42, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hlt := hw.lt
  have hne : regs .x10 ≠ env.nextAddr := hw.ne_next (Nat.le_refl _) (by omega)
  rv_introT hinv
  rv_symT hp with [hL, (by omega : env.stackLimit.toNat + 224 ≤ top.toNat), hW.top_le,
    (by decide : (200#64).toNat = 200), (by decide : (104#64).toNat = 104)] using [hcp, hset]
  · have h24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
    have hsp : (top + 18446744073709551392#64).toNat = top.toNat - 224 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have := hW.top_le
    have := hW.nextAddr_ge
    have := env.layout
    have := ho.1
    unfold InWin at hw
    simp only [OffStack, inWindow_iff, h24, hsp, show (200#64).toNat = 200 from rfl]
    refine Or.inr ⟨by omega, by omega, by omega, by omega⟩
  · have hal : (regs .x10 + 320#64).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; omega
    rw [getMem_zero_of_bytes hal fun k hk => by
      rw [off320 _ k, hret2_17 (96 + k) (by simp only [BitVec.toNat_ofNat]; omega)]; rfl]
    decide
  all_goals
    try left
    have h224 : (regs .x10 + 224#64).toNat = (regs .x10).toNat + 224 := toNat_add_ofNat (by omega)
    rw [keep2_2 _ (by
        rcases ho.1 with h | h
        · left
          rw [Tactic.next_setMem hne]
          have := hret1_14.1
          have := hinv_14.1
          omega
        · right
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega) (by
        simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          toNat_alignToDword, h224, BitVec.toNat_ofNat]
        omega), MachineState.getMem_setMem_eq]

/-- A stack slot of the frame is outside a callee's `Out`: the callee's range unfolded to numbers. -/
local macro "not_out" : tactic => `(tactic| (
  simp only [Spec.Hash.KeccakF.Out, Spec.Hash.KeccakF.stateBytes, Spec.Hash.DigestWords.Out, CopyOut, DwordsOf,
    InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, toNat_alignToDword, BitVec.toNat_ofNat,
    Layouts.Digest.byteSize, *]
  omega))

set_option rv_sym.heap true in
/-- **`Sponge::new` with its tag `0`**: `SpongeNewT.total`'s proof with `SpongePostG`. -/
theorem spongeG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : SLink) (hp : p[i]? = some (stmpl L)) (hL : L.WF p)
    {need needW needS needK needC : Nat} (hnW : 224 + needW ≤ need) (hnS : 224 + needS ≤ need)
    (hnK : 224 + needK ≤ need) (hnC : 224 + needC ≤ need)
    (hw : Hash.DigestWordsT.specT env p L.words.idx needW)
    (hset : Runtime.MemsetBytesT.MemsetSpecT env p L.memset.idx needS)
    (hkf : Hash.KeccakFT.KeccakFSafeT env p L.keccakF.idx needK)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC) : SpongeG env p i need := by
  rv_autoT hp stop [42] with [hL, (by omega : env.stackLimit.toNat + 224 ≤ top.toNat), hpre_15.top_le,
    (by decide : (200#64).toNat = 200), (by decide : (136#64).toNat = 136), (by decide : (104#64).toNat = 104),
    (by decide : (32#64).toNat = 32)] using [SpongeNewT.wordsSafe hw, hset, hkf, hcp]
  refine spongeTail env p i L hp hL hnS hnC hset hcp hk hpre_3 hpre_4 hpre_5 hpre_14 hpre_15 hpre_6 hpre_7
    (hpre_2 ▸ ⟨hpre_8, hpre_9⟩) _ _ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rv_closeT
  all_goals
    clear hpre_7 hpre_8 hpre_11 hpre_13
    have hsp : (top + 18446744073709551392#64).toNat = top.toNat - 224 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [keep4_1 _ (BitVec.le_def.2 (by omega)) (by not_out), keep3_1 _ (BitVec.le_def.2 (by omega)) (by not_out),
      keep2_1 _ (BitVec.le_def.2 (by omega)) (by not_out), keep1_1 _ (BitVec.le_def.2 (by omega)) (by not_out)]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- `TranscriptNewT.tail_ok` with the tag kept from `Sponge::new`'s return to `Transcript::new`'s. -/
theorem tnTail (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : TLink) (hp : p[i]? = some (ttmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKG env) (Spec.Whir.SretOut Layouts.Transcript.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn32 : 32 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (ha8 : (regs .x10).toNat % 8 = 0) (hw : InWin env (regs .x10) 360)
    (ho : env.Owned m top (regs .x10) 360) (hq : (regs .x11).toNat + 48 < 2 ^ 64)
    (hap : Apart (regs .x11) 48 (regs .x10) 360) :
    ∀ R M, TranscriptNewT.TailInv env ret top regs m R M ∧ M.getMem (regs .x10) = 0#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 20, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, htag⟩
  have hlt := hw.lt
  have hown := ho.1
  have := hW.top_le
  have hne : ∀ k, k < 360 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hw.ne_next_add hk
  have hin : ∀ k, k < 360 → Spec.Whir.SretOut 360 regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
    ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
  unfold InWin at hw
  unfold Apart at hap
  rv_introT hinv
  rv_symT hp with [(by omega : env.stackLimit.toNat + 32 ≤ top.toNat)]
  rw [show (regs .x10 + 352#64) = regs .x10 + BitVec.ofNat 64 352 from rfl]
  refine frame_byte_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hinv_14 (hin 328 (by omega))
    (hne 328 (by omega))) (hin 336 (by omega)) (hne 336 (by omega))) (hin 344 (by omega)) (hne 344 (by omega)))
    ?_ ?_ <;> rw [alignToDword_of_aligned ha8 (by decide) (by omega)]
  · exact hin 352 (by omega)
  · exact hne 352 (by omega)

set_option rv_sym.heap true in
/-- **`Transcript::new` returns `PostKG`**: `TranscriptNewT.kept`'s proof over `SpongeG`. -/
theorem tnKept (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : TLink) (hp : p[i]? = some (ttmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 32 + needS ≤ need) (hsn : SpongeG env p L.new.idx needS) :
    HoldsT env p i need (TranscriptNewT.PreT env) (PostKG env) (Spec.Whir.SretOut Layouts.Transcript.byteSize) := by
  rv_autoT hp stop [20] with [hL, (by omega : env.stackLimit.toNat + 32 ≤ top.toNat)] using [hsn]
  refine tnTail env p i L hp hk hpre_3 (by omega) hpre_20 hpre_21 hpre_6 hpre_7 (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
    hpre_14 hpre_15 _ _ ⟨?_, ?tag⟩
  case tag => exact hret1_20
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rv_closeT
  all_goals
    have hsp : (top + 18446744073709551584#64).toNat = top.toNat - 32 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hown := hpre_2 ▸ hpre_8
    have hownq := hpre_2 ▸ hpre_13
    have := env.layout
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hown hownq hpre_14 hpre_15 hpre_9
  iterate 3
    · rw [keep1_1 _ (BitVec.le_def.2 (by omega)) (by
        simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, h8, h16, h24,
          Layouts.Sponge.byteSize]
        omega)]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
  all_goals
    have e8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
    rw [keep1_2 _ (by
        rcases hownq with h | h
        · left
          simp (disch := (simp only [h8, h16, h24]; omega)) only [e8, e16, Env.next_setMem_stack]
          omega
        · right; simp only [e8, e16, hsp]; omega) (by
        simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e8, e16,
          Layouts.Sponge.byteSize]
        omega)]
    rw [MachineState.getMem_setMem_ne (fun h => by
        have := congrArg BitVec.toNat h; simp only [e8, e16, h24] at this; omega),
      MachineState.getMem_setMem_ne (fun h => by
        have := congrArg BitVec.toNat h; simp only [e8, e16, h16] at this; omega),
      MachineState.getMem_setMem_ne (fun h => by
        have := congrArg BitVec.toNat h; simp only [e8, e16, h8] at this; omega)]

end Rv64mc.Proof.Transcript.NewGround

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.TranscriptReprT (ProofT TranscriptAtT OwnedT)
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.Layout.FormReprT (vecT_buf)
open Rv64mc.Proof.WalkT (Inv Goes Ctx I14 I23 X201 Agree BcT BaseM Mem sp tr NewPre agree_entry owned_of_live slots)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## What every part keeps -/

/-- **The bytecode's facts kept** by a memory agreeing below `NEXT` and at or above `top`: the header is owned, its
    blocks' headers and positions lie in buffers below `NEXT`. -/
theorem bcB_keep {top : Word} {regs : Reg → Word} {M X : MachineState} (hB : BcB env top regs M)
    (hbc : BcT env M top (regs .x11)) (hA : Agree env top M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 8 = 0) : BcB env top regs X := by
  obtain ⟨⟨bc, hb⟩, hpos⟩ := hB
  obtain ⟨-, ha8, ho, hv, hbl⟩ := hbc
  have hh := hA.owned ho
  have h64 : (regs .x11).toNat + 64 < 2 ^ 64 := ho.2
  have ep : vecPtr X (regs .x11) = vecPtr M (regs .x11) := hA.word (o := 8) ho (by decide)
  have el : vecLen X (regs .x11) = vecLen M (regs .x11) := hA.word (o := 16) ho (by decide)
  have e24 : X.getMem (regs .x11 + 24#64) = M.getMem (regs .x11 + 24#64) := hA.word (o := 24) ho (by decide)
  refine ⟨⟨bc, Layout.BuildLayoutF.bytecodeAt_keep hb ha8 h64 hA.next fun x hx => ?_⟩, ?_⟩
  · rcases hx with h | h
    · exact hA.below x h
    · exact hh x h.1 (by simp only [Layouts.Bytecode.byteSize]; omega)
  rw [ep, el, e24]
  obtain ⟨hbuf, -, -⟩ := vecT_buf hv
  rcases hbuf with h0 | ⟨-, hL, -⟩
  · intro j _ hj
    omega
  refine Field.ESumBlocksB.PosW.keep hal hpos
    (fun j hj hjn => Bytecode.BlocksReprT.blocksW_of hbl hnx j hj hjn)
    (owned_of_live (by unfold Env.Live at hL; rw [Nat.mul_comm] at hL; exact hL))
    (fun b hb => hb.elim (hA.below b) (hA.above b)) hA.next (Nat.le_refl _)

/-- **The proof's stream `Placed`** at a memory agreeing with `M`, whose transcript reads the proof `q` owned at
    `top`, from its stream empty or `Placed` in `M`. -/
theorem streamPlaced_of {top q : Word} {M X : MachineState}
    (h : (M.getMem (q + 0x10#64)).toNat = 0 ∨
      Placed env M (M.getMem (q + 8#64)) (16 * (M.getMem (q + 0x10#64)).toNat))
    (hq : X.getMem (tr top + 328#64) = q) (ho : env.Owned M top q Layouts.Proof.byteSize)
    (hA : Agree env top M X) : StreamPlaced env X (tr top) := by
  unfold StreamPlaced
  rw [hq]
  have e8 : X.getMem (q + 8#64) = M.getMem (q + 8#64) := hA.word (o := 8) ho (by decide)
  have e16 : X.getMem (q + 0x10#64) = M.getMem (q + 0x10#64) := hA.word (o := 16) ho (by decide)
  rw [e8, e16]
  have := hA.next
  unfold Placed at h ⊢
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl (by omega))
  · exact .inr (.inr h)

/-! ## `Transcript::new` (43) -/

/-- `I14B`, and the memory at or above `top` as at the entry (`WalkT.I14a`'s counterpart). -/
def I14aB : Inv := fun env ret top regs m R M =>
  I14B env ret top regs m R M ∧ ∀ b : Word, top.toNat ≤ b.toNat → M.getMem b = m.getMem b

/-- `S0B` from `I14aB`: through `Transcript::new`. -/
def S0aB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop := PartB env p i need 28 I14aB [(46, I23B)]

/-- **`Transcript::new` leaves no ground challenge waiting**: the contract of its ground state `walk` takes. -/
def TnGround (env : Env) (p : Lprog (Op Reg) Reg) (j need : Nat) : Prop :=
  HoldsT env p j need (Transcript.TranscriptNewT.PreT env) (fun regs _ _ m' => Ground m' (regs .x10) false)
    (Spec.Whir.SretOut Layouts.Transcript.byteSize) (Stop := AbortStop)

/-- **`TnGround` over `Transcript::new`'s template**, from `Sponge::new`'s contract with its tag. -/
theorem tnGround (p : Lprog (Op Reg) Reg) (i : Nat) (L : Transcript.NewGround.TLink)
    (hp : p[i]? = some (Transcript.NewGround.ttmpl L)) (hL : L.WF p) {need needS : Nat} (hnS : 32 + needS ≤ need)
    (hsg : Transcript.NewGround.SpongeG env p L.new.idx needS) : TnGround env p i need :=
  Isa.TContract.mono ((Transcript.NewGround.tnKept env p i L hp hL hnS hsg).mono_stop
      (Stop' := AbortStop) fun _ _ _ _ _ h => h.elim) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst, hK⟩, hc⟩ => ⟨⟨ha, hf, hst, hK.2⟩, hc⟩) fun _ _ _ _ _ _ _ h => h

/-- `Transcript::new`'s postcondition at `walk`'s call with no abort, sealed: `WalkT.NewPost`'s, no ground challenge
    waiting, `NEXT` kept. -/
@[irreducible] def NewPostB (env : Env) (top : Word) (regs : Reg → Word) (M1 : MachineState) (_r : Reg → Word)
    (_M : MachineState) (_r' : Reg → Word) (M' : MachineState) : Prop :=
  TranscriptAtT env M' (tr top) ∧ OwnedT env M' (sp top) (tr top) ∧ M'.getMem (tr top + 328#64) = regs .x13 ∧
    Ground M' (tr top) false ∧ (env.next M').toNat ≤ (env.next M1).toNat

/-- **`Transcript::new`'s contract at `walk`'s call with no abort**, from the entry's objects in the memory `M1` it
    sees, the proof's stream empty or `Placed`. -/
theorem newSealedB {p : Lprog (Op Reg) Reg} {j needN : Nat}
    (hnew : HoldsT env p j needN (TnPreB env) (fun regs m r' m' => Transcript.TranscriptNewT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + 0) (Spec.Whir.SretOut Layouts.Transcript.byteSize))
    (hg : TnGround env p j needN) {top : Word} {regs : Reg → Word} {M1 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hbc : BcT env M1 top (regs .x11)) (hpT : ProofT env M1 (regs .x13))
    (hpO : env.Owned M1 top (regs .x13) Layouts.Proof.byteSize)
    (wI : inWindow (regs .x12) Layouts.Digest.byteSize = true)
    (oI : OffStack env top (regs .x12) Layouts.Digest.byteSize)
    (hsp : (M1.getMem (regs .x13 + 0x10#64)).toNat = 0 ∨
      Placed env M1 (M1.getMem (regs .x13 + 8#64)) (16 * (M1.getMem (regs .x13 + 0x10#64)).toNat)) :
    HoldsT env p j needN (NewPre top regs M1) (NewPostB env top regs M1)
      (Spec.Whir.SretOut Layouts.Transcript.byteSize) := by
  have hc := HoldsT.and_post hnew (hg.pre_mono fun _ _ h => h.1)
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  refine Isa.TContract.mono hc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold NewPre at hcp
    obtain ⟨e2, e10, e11, e12, e13, rfl⟩ := hcp
    refine ⟨?_, by rw [e11]; exact hsp⟩
    obtain ⟨hw, -, ho, -, -⟩ := hbc
    simp only [Layouts.Bytecode.byteSize, Layouts.Proof.byteSize, Layouts.Digest.byteSize] at hw ho hpO wI oI ⊢
    have hnx := h4'
    unfold Transcript.TranscriptNewT.PreT
    rw [e10, e11, e12, e13, e2]
    simp only [Layouts.Proof.byteSize, Layouts.Digest.byteSize, Layouts.Transcript.byteSize]
    have e32 : (regs .x11 + 32#64).toNat = (regs .x11).toNat + 32 := toNat_add_ofNat (by have := ho.2; omega)
    refine ⟨by rw [etr]; omega, .inr ⟨by omega, by omega⟩, ⟨.inr (by omega), by omega⟩, hpT,
      ⟨by rcases hpO.1 with h | h <;> [exact .inl h; exact .inr (by omega)], hpO.2⟩, ?_, ?_, ?_, wI, ?_⟩
    · unfold Apart; rcases hpO.1 with h | h <;> omega
    · exact (hw.sub (x := regs .x11 + 32#64) (w := 32) (by omega) (by omega)).inWindow hW'
    · unfold OffStack; rcases ho.1 with h | h <;> omega
    · unfold OffStack at oI ⊢; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold NewPre at hcp
    obtain ⟨e2, e10, e11, -, -, eM⟩ := hcp
    obtain ⟨⟨⟨h1, h2, h3⟩, hn⟩, hG⟩ := hP
    unfold NewPostB
    rw [e10, e2] at h2
    rw [e10, e11] at h3
    rw [e10] at h1 hG
    rw [eM] at hn
    exact ⟨h1, h2, h3, hG, by omega⟩

/-- **`S0B`** from `I14aB` (the prologue done): `Transcript::new` with no abort, then `I23B`. -/
theorem s0aB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 1264 + needN ≤ need)
    (hnew : HoldsT env p L.new.idx needN (TnPreB env)
      (fun regs m r' m' => Transcript.TranscriptNewT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) (Spec.Whir.SretOut Layouts.Transcript.byteSize))
    (hg : TnGround env p L.new.idx needN) : S0aB env p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC _ houts R M hI
  have g23 : Goes env p i Q ret top rest regs m 46 I23B := houts (46, I23B) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, h10, h11, h12, h13, hM⟩, hnM, hbB, hsp⟩, hab⟩ := hI
  have hA := agree_entry hM hC (by omega) hab
  have hbc := hC.bc.keep hA
  have hpT := WalkT.ProofT.keep hC.pT hC.pO hA
  have hpO := hA.owned_keep hC.pO
  have hpM := WalkT.OpeningsT.keep hC.pM hC.pO hA
  have hnew' := newSealedB hnew hg (regs := regs) (M1 := M) hlim hW.top_le hal hbc hpT hpO hC.wI
    ((show OffStack env top (regs .x12) 32 from hC.oI)) hsp
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
      R .x12 = regs .x12 ∧ R .x13 = regs .x13 := ⟨hR, h10, h11, h12, h13⟩
  clear hR h10 h11 h12 h13 houts hab
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hM.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [46] with [hL, hlim] using [hnew']
  · unfold NewPre; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hpost := hret1_16
    unfold NewPostB at hpost
    obtain ⟨hT, hO, h328, hG, hN⟩ := hpost
    have etr : (top + 18446744073709550504#64).toNat = top.toNat - 1112 := by tn
    have hout : ∀ (r : Reg → Word) a, r .x10 = top + 18446744073709550504#64 →
        Spec.Whir.SretOut Layouts.Transcript.byteSize r M a →
        top.toNat ≤ a.toNat + 1112 ∧ a.toNat + 752 ≤ top.toNat := fun r a e ha => by
      simp only [Spec.Whir.SretOut, InRange, e, Layouts.Transcript.byteSize] at ha
      omega
    obtain ⟨hM1, -⟩ := hM.call_at slots (by omega) hlim esp hret1_14 (fun a ha => by have := hout _ a rfl ha; omega)
      (Tactic.frame_above_out hret1_14 (by omega)) hret1_17 hret1_15
    have hA1 : Agree env top M m1 := Agree.of_frame hret1_14 (by omega) (by omega) hnx fun a ha => by
      have := hout _ a rfl ha; omega
    refine g23 _ _ ⟨⟨⟨rfl, rfl, ⟨hM1, hT, hO, h328⟩, WalkT.OpeningsT.keep hpM hpO hA1⟩, rfl, rfl, hbc.keep hA1⟩,
      ⟨hG, streamPlaced_of hsp h328 hpO hA1, ?_⟩, bcB_keep hbB hbc hA1 hnx (by omega)⟩
    rw [← hnM]
    omega

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s0aB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s0aB

/-- info: 'Rv64mc.Proof.Transcript.NewGround.spongeG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.NewGround.spongeG

/-- info: 'Rv64mc.Proof.WalkB.tnGround' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.tnGround
