/-
  Rv64mc.Proof.Hash.KeccakHashSlotT

  `keccak_hash` returns with its return address still in its frame's top doubleword (`HashSlotT`): it saves
  `ra` at `sp - 8` in its prologue, below its entry's stack pointer, and nothing it calls writes there. A total
  contract with that postcondition, proved as `KeccakHashT.total` is (the same parts, each with the continuation
  restated): `KeccakHashT`'s invariant `MemInv` already keeps the saved slots, so only the return (`ret_of`) differs.
  It exists to refute a partial contract that keeps every byte outside the digest (`Table/DigestScratch.lean`).

  ## Main definitions

  * `SlotPost`, `HashSlotT`

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Hash.KeccakHashT

namespace Rv64mc.Proof.Hash.KeccakHashSlotT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.MemsetT (MemsetSafeT InWin)
open Rv64mc.Proof.Hash.XorBlockT (XorBlockSafeT)
open Rv64mc.Proof.Hash.KeccakFT (KeccakFSafeT)
open Rv64mc.Gen.Verifier.Hash.KeccakHash (Link tmpl)
open Rv64mc.Proof.Hash.KeccakHashT (HashPreT saves saves_get MemInv lo_toNat full full_toNat sub_full add_full Fx
  state_out state_out' buf_out buf_toNat Rest Tail2 Tail Fin LInv)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- The entry's return address in the doubleword below the entry's stack pointer. -/
def SlotPost (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x2 + 0xfffffffffffffff8#64) = regs .x1

/-- **A total contract of `keccak_hash` that states its saved return address**: it returns, writing at most the
    digest's slot besides its stack, with the return address at `sp - 8`. -/
def HashSlotT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (HashPreT env) SlotPost fun regs _ => DigestOut (regs .x10)

/-- The continuation every part is proved against: the contract's, at the return. -/
abbrev Cont (env : Env) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', HoldsT.post env (fun _ _ _ m' => m'.getMem (top + 0xfffffffffffffff8#64) = ret)
    (fun regs _ => DigestOut (regs .x10)) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The fixed facts every part takes. -/
structure Ctx (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needC : Nat) (Q : State rvIsa → Prop)
    (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hcpy : MemcpySpecT env p L.memcpy.idx needC
  hset : MemsetSafeT env p L.memset.idx needC
  hxb : XorBlockSafeT env p L.xorBlock.idx needC
  hkf : KeccakFSafeT env p L.keccakF.idx needC
  F : Fx env needC top regs m
  hk : Cont env p Q ret top rest regs m

variable {needC : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
  {m : MachineState}

/-- The return, from `MemInv` and the calling convention's registers: the saved return address is still there. -/
theorem ret_of (hk : Cont env p Q ret top rest regs m) {r' : Reg → Word} {M : MachineState}
    (hM : MemInv env ret top regs m M) (ha : AbiRegs top regs r') (h30 : 0x30 ≤ top.toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', M⟩ := by
  have e : (top + 0xfffffffffffffff8#64).toNat = top.toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hs := hM.2.2.2 (top + 0xfffffffffffffff8#64)
    (BitVec.le_def.2 (by rw [lo_toNat h30, e]; omega)) (BitVec.le_refl _)
  exact hk _ _ ⟨⟨ha, hM.1, hM.2.1, hs.trans saves_get.1⟩, hM.2.2.1⟩

set_option hygiene false in
/-- The fixed facts and a part's memory facts as hypotheses. -/
local macro "fx_facts " C:term:max hM:term:max : tactic => `(tactic| (
  have hp := ($C).hp; have hL := ($C).hL; have hcpy := ($C).hcpy; have hset := ($C).hset; have hxb := ($C).hxb
  have hkf := ($C).hkf; have hk := ($C).hk; have F := ($C).F
  have hW := F.win; have hroom := F.room; have h16 := F.al; have hsw := F.sw; have hsoff := F.soff
  have hdat := F.dat; unfold OffStack at hsoff hdat; unfold InWin at hsw; rw [inWindow_iff] at hdat
  have hsb : Layouts.Digest.byteSize = 32 := rfl
  have hS := ($hM).2.1; have hcode := ($hM).2.2.1; have hsv := ($hM).2.2.2
  have hfull := full_toNat (regs .x12)
  have hsub := sub_full (regs .x12)
  have hadd := add_full (regs .x11) (regs .x12) (by omega)
  have hly := env.layout; have hl := hW.top_le; have hna := hW.nextAddr_ge; have hhe := hW.heapEnd_le))

/-- `MemInv` through byte stores into the digest's slot. -/
local macro "out_close " F:term:max hM:term:max : tactic => `(tactic| (
  repeat (first
    | with_reducible refine MemInv.out0 ?_ ($F).sw ($F).soff (by omega)
    | with_reducible refine MemInv.outK ?_ ($F).sw ($F).soff (by omega) (by decide))
  exact $hM))

/-- After the last block's permutation: the digest's slot in `s0`. -/
def Fin (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word) (M : MachineState) :
    Prop :=
  r .x2 = top + 0xfffffffffffffe80#64 ∧ r .x8 = regs .x10 ∧ Rest regs r ∧ MemInv env ret top regs m M

set_option rv_sym.heap true in
/-- The saved registers restored, the return. -/
theorem fin2_ok (C : Ctx env p i L needC Q ret top rest regs m) {r : Reg → Word} {M : MachineState}
    (hT : Fin env ret top regs m r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 256, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h8, hr, hM⟩ := hT
  fx_facts C hM
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := saves_get (m := m) (top := top) (ret := ret) (regs := regs)
  have hR := And.intro h2 (And.intro h8 hr)
  rv_introT hR
  rv_symT hp
  open Tactic in
    exact ret_of hk hM ⟨rf_get_x2 .., (rf_get_x8 ..).trans s2, (rf_get_x9 ..).trans s3, (rf_get_x18 ..).trans s4,
      (rf_get_x19 ..).trans s5, (rf_get_x20 ..).trans s6, rf_get_x21 .., rf_get_x22 .., rf_get_x23 .., rf_get_x24 ..,
      rf_get_x25 .., rf_get_x26 .., rf_get_x27 ..⟩ (by omega)

set_option rv_sym.heap true in
/-- The digest's last bytes written into its slot. -/
theorem finB_ok (C : Ctx env p i L needC Q ret top rest regs m) {r : Reg → Word} {M : MachineState}
    (hT : Fin env ret top regs m r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h8, hr, hM⟩ := hT
  fx_facts C hM
  have hR := And.intro h2 (And.intro h8 hr)
  rv_introT hR
  rv_symT hp stop [256]
  refine fin2_ok C ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?mem⟩
  case mem => out_close F hM
  all_goals rfl

set_option rv_sym.heap true in
/-- The digest's first bytes written into its slot. -/
theorem fin_ok (C : Ctx env p i L needC Q ret top rest regs m) {r : Reg → Word} {M : MachineState}
    (hT : Fin env ret top regs m r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 128, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h8, hr, hM⟩ := hT
  fx_facts C hM
  have hR := And.intro h2 (And.intro h8 hr)
  rv_introT hR
  rv_symT hp stop [192]
  refine finB_ok C ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?mem⟩
  case mem => out_close F hM
  all_goals rv_closeT

set_option rv_sym.heap true in
/-- The last block absorbed and permuted. -/
theorem tail3_ok (C : Ctx env p i L needC Q ret top rest regs m) {r : Reg → Word} {M : MachineState}
    (hT : Fin env ret top regs m r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h8, hr, hM⟩ := hT
  fx_facts C hM
  have hR := And.intro h2 (And.intro h8 hr)
  rv_introT hR
  rv_symT hp stop [128] with [hL] using [hcpy, hset, hxb, hkf]
  refine fin_ok C ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?mem⟩
  case mem =>
    have e : (top + 0xfffffffffffffe80#64).toNat + 0x30 ≤ top.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact MemInv.call (by omega) (MemInv.call (by omega) hM hret1_14 e (fun a ha => state_out hroom rfl ha)
      hret1_15 hret1_16) hret2_14 e (fun a ha => state_out hroom rfl ha) hret2_15 hret2_16
  all_goals rfl

set_option rv_sym.heap true in
/-- The last block's padding. -/
theorem tail2_ok (C : Ctx env p i L needC Q ret top rest regs m) {r : Reg → Word} {M : MachineState}
    (hT : Tail2 env ret top regs m r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h8, h19, h9, hr, hM⟩ := hT
  fx_facts C hM
  have e1 : (top + 0xffffffffffffff48#64).toNat = top.toNat - 0xb8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have eb := buf_toNat (n := regs .x12 - full (regs .x12)) (by omega) hl (by rw [hsub]; omega)
  rw [hsub] at eb
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h9 hr)))
  rv_introT hR
  rv_symT hp stop [114]
  refine tail3_ok C ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?mem⟩
  case mem =>
    have e2 : (top + 0xffffffffffffffcf#64).toNat = top.toNat - 0x31 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine (hM.byte (by omega) ?_ ?_).byte (by omega) ?_ ?_ <;> (try rw [eb]) <;> (try rw [e2]) <;> omega
  all_goals rfl

set_option rv_sym.heap true in
/-- The last partial block, the digest written, the return. -/
theorem tail_ok (C : Ctx env p i L needC Q ret top rest regs m) {r : Reg → Word} {M : MachineState}
    (hT : Tail env ret top regs m r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h8, h18, h9, hr, hM⟩ := hT
  fx_facts C hM
  have hR := And.intro h2 (And.intro h8 (And.intro h18 (And.intro h9 hr)))
  rv_introT hR
  rv_symT hp stop [100] with [hL] using [hcpy, hset, hxb, hkf]
  · have e1 : (top + 0xffffffffffffff48#64).toNat = top.toNat - 0xb8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e2 : (top + 0xfffffffffffffe80#64).toNat = top.toNat - 0x180 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    unfold OffStack
    rw [hsub, hadd, e1, e2, inWindow_iff]
    omega
  · refine tail2_ok C ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?mem⟩
    case mem =>
      refine MemInv.call (by omega) (MemInv.call (by omega) hM hret1_14 (by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (fun a ha => buf_out h16 hroom rfl (Nat.le_of_eq rfl) ha)
        hret1_15 hret1_17) hret2_14 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fun a ha => buf_out h16 hroom rfl
          (by show (regs .x12 - full (regs .x12)).toNat ≤ 136; rw [hsub]; omega) ha) hret2_15 hret2_19
    all_goals rv_closeT


set_option rv_sym.heap true in
/-- **The block loop**, by `Total.loop` with the blocks left as the measure. -/
theorem loop_ok (C : Ctx env p i L needC Q ret top rest regs m) :
    ∀ k r M, LInv env ret top regs m k r M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv env ret top regs m) fun k r M ⟨hT, h20, hk0, hkq, h11⟩ ih => ?_
  obtain ⟨h2, h8, h18, h9, hr, hM⟩ := hT
  fx_facts C hM
  have hR := And.intro h2 (And.intro h8 (And.intro h18 (And.intro h9 hr)))
  rv_introT hR
  rv_symT hp stop [78] with [hL] using [hcpy, hset, hxb, hkf]
  all_goals
    have hM' : MemInv env ret top regs m m2 := by
      have e : (top + 0xfffffffffffffe80#64).toNat + 0x30 ≤ top.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact MemInv.call (by omega) (MemInv.call (by omega) hM hret1_14 e (fun a ha => state_out hroom rfl ha)
        hret1_15 hret1_16) hret2_14 e (fun a ha => state_out hroom rfl ha) hret2_15 hret2_16
    have e20 : (r .x20 + 18446744073709551480#64).toNat = (r .x20).toNat - 136 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · have hk1 : k ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [e20]; simp; omega))
    have hdw := hdat.resolve_left (by omega)
    have e11 : (r .x11 + 136#64).toNat = (r .x11).toNat + 136 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ih (k - 1) _ _ (by omega)
      ⟨⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hM'⟩, ?h20, by omega, by omega, ?h11⟩
    case h20 => rw [Tactic.rf_get_x20, e20]; omega
    case h11 => rw [Tactic.rf_get_x11, e11]; omega
    all_goals rv_closeT
  · refine tail_ok C ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hM'⟩
    all_goals rv_closeT

set_option rv_sym.heap true in
/-- **`keccak_hash` returns with its return address at `sp - 8`**, with its `0x180`-byte frame and the stack its
    callees need. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needC : Nat}
    (hcpy : MemcpySpecT env p L.memcpy.idx needC) (hset : MemsetSafeT env p L.memset.idx needC)
    (hxb : XorBlockSafeT env p L.xorBlock.idx needC) (hkf : KeccakFSafeT env p L.keccakF.idx needC) :
    HashSlotT env p i (0x180 + needC) := by
  rv_autoT hp stop [58, 78] with [hL] using [hcpy, hset, hxb, hkf]
  all_goals
    have F : Fx env needC top regs m := ⟨hpre_10, hpre_3, hpre_9, hpre_6, by rw [← hpre_2]; exact hpre_7,
      by rw [← hpre_2]; exact hpre_8⟩
    have hk' : Cont env p Q ret top rest regs m := fun r' m' ⟨⟨ha, hf, hs, hq⟩, hc⟩ =>
      hk r' m' ⟨⟨ha, hf, hs, by unfold SlotPost; rw [hpre_1, hpre_2]; exact hq⟩, hc⟩
    have C : Ctx env p i L needC Q ret top rest regs m := ⟨hp, hL, hcpy, hset, hxb, hkf, F, hk'⟩
    have hM : MemInv env ret top regs m m1 := MemInv.call (by omega)
      (MemInv.prologue (ret := ret) hpre_4 hpre_5 (by omega)) hret1_14
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (fun a ha => state_out' hpre_9 hpre_3 rfl rfl ha)
      hret1_15 hret1_17
    have hfull := full_toNat (regs .x12)
  · have hq := BitVec.lt_def.1 hc
    rw [show (136#64 : Word).toNat = 136 from rfl] at hq
    refine tail_ok C ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hM⟩
    all_goals rfl
  · have hq := BitVec.le_def.1 hc
    rw [show (136#64 : Word).toNat = 136 from rfl] at hq
    refine loop_ok C ((regs .x12).toNat / 136) _ _
      ⟨⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hM⟩, ?h20, by omega, le_rfl, ?h11⟩
    case h20 => rw [Tactic.rf_get_x20]; exact hfull
    case h11 => rw [Tactic.rf_get_x11]; omega
    all_goals rfl

end Rv64mc.Proof.Hash.KeccakHashSlotT

/-- info: 'Rv64mc.Proof.Hash.KeccakHashSlotT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Hash.KeccakHashSlotT.total
