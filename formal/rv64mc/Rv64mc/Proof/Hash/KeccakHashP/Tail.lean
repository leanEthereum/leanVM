/-
  Rv64mc.Proof.Hash.KeccakHashP.Tail

  `keccak_hash`'s last partial block (instructions 78 to 100) in the partial proof: the frame's buffer at `sp + 0xc8`
  zeroed by `memset`, the data's last bytes (`bs.drop (136 * q)`, fewer than 136) copied into it by `memcpy`, each by
  its contract keeping `NEXT`, to `Tail2K`.

  ## Main definitions

  * `TailK`

  ## Main results

  * `tail_ok`
-/

import Rv64mc.Proof.Hash.KeccakHashP.Tail2

namespace Rv64mc.Proof.Hash.KeccakHashP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash
open Rv64mc.Proof.Hash.KeccakHashT (saves Rest full full_toNat sub_full add_full buf_out)
open Rv64mc.Gen.Verifier.Hash.KeccakHash (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {G : State rvIsa → Prop}
  {bud : Nat} {Q : State rvIsa → Prop} {bs : List (BitVec 8)} {ret top : Word} {rest : List Frame}
  {regs : Reg → Word} {m : MachineState}

/-- After the full blocks (instruction 78): the last bytes' pointer in `s2` and their count in `s1`, the state
    after the full blocks at the stack pointer. -/
def TailK (env : Env) (bs : List (BitVec 8)) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 0xfffffffffffffe80#64 ∧ r .x8 = regs .x10 ∧ r .x18 = regs .x11 + full (regs .x12) ∧
    r .x9 = regs .x12 - full (regs .x12) ∧ Rest regs r ∧ MemInvK env ret top regs m M ∧
    WordsAt M (top + 0xfffffffffffffe80#64) (St bs (bs.length / 136))

set_option rv_sym.heap true in
/-- The last partial block copied into the zeroed buffer. -/
theorem tail_ok (C : CtxK env p i L needC G bud Q bs ret top rest regs m) {r : Reg → Word} {M : MachineState}
    (hT : TailK env bs ret top regs m r M) :
    rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 78, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h8, h18, h9, hr, hM, hw⟩ := hT
  have hp := C.hp; have hL := C.hL; have hcpy := C.hcpy; have hset := C.hset; have F := C.F
  have hroom := F.room; have h16 := F.al; have hly := env.layout
  have hS := hM.2.1
  have hdat := F.dat; have hdown := F.down.imp_right (·.1); have hnx := F.nx
  have hbl := hdat.1
  have hlenN : (regs .x12).toNat = bs.length := by rw [F.len, BitVec.toNat_ofNat]; omega
  have hsub := sub_full (regs .x12)
  have hadd := add_full (regs .x11) (regs .x12) (by omega)
  rw [hlenN] at hsub hadd
  have hbn : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsp : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hR := And.intro h2 (And.intro h8 (And.intro h18 (And.intro h9 hr)))
  rv_intro hR
  rv_sym hp stop [100] with [hL] using [hcpy, hset]
  have htl : (bs.drop (136 * (bs.length / 136))).length = bs.length - 136 * (bs.length / 136) := by simp
  have h9' : regs .x12 - full (regs .x12) = BitVec.ofNat 64 (bs.drop (136 * (bs.length / 136))).length := by
    apply BitVec.eq_of_toNat_eq; rw [hsub, htl, BitVec.toNat_ofNat]; omega
  have hdM := data_bytes hM.2.2.2 hdat F.down hnx
  have e : (top + 18446744073709551232#64).toNat + 0x30 ≤ top.toNat := by omega
  refine tail2_ok C (keccakHashRust_eq bs) ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?mem, length_St bs _,
    ?words, by omega, ?bytes⟩
  case mem =>
    exact MemInvK.call (by omega) (by omega) (MemInvK.call (by omega) (by omega) hM hret1_14 e
      (fun a ha => buf_out h16 hroom rfl (Nat.le_of_eq rfl) ha) hret1_15 hret1_19) hret2_14 e
      (fun a ha => buf_out h16 hroom rfl (by show (regs .x12 - full (regs .x12)).toNat ≤ 136; rw [hsub]; omega) ha)
      hret2_15 hret2_19
  case words =>
    refine hw.keep fun b hb => ?_
    unfold InRange at hb
    rw [hsp, length_St] at hb
    have hlim : env.stackLimit.toNat ≤ (top + 18446744073709551232#64).toNat := by omega
    rw [hret2_14.getMem_above hlim (by omega) (by
        simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          toNat_alignToDword]
        rw [hbn]; omega),
      hret1_14.getMem_above hlim (by omega) (by
        simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          toNat_alignToDword]
        rw [hbn]; omega)]
  case bytes =>
    refine ⟨by simp only [List.length_append, List.length_drop, List.length_replicate]; omega, fun k hk => ?_⟩
    simp only [List.length_append, List.length_drop, List.length_replicate] at hk
    have hk8 : (top + 18446744073709551432#64 + BitVec.ofNat 64 k).toNat = top.toNat - 184 + k := by
      rw [toNat_add_lt (by omega), hbn]
    by_cases hkt : k < bs.length - 136 * (bs.length / 136)
    · rw [List.getElem_append_left (by simp; omega), List.getElem_drop, hret2_17 k (by rw [hsub]; omega),
        hret1_18 _ (by unfold InRange; rw [hbn]; rw [toNat_add_lt (by rw [hadd]; omega), hadd]; simp; omega)]
      have e : regs .x11 + full (regs .x12) + BitVec.ofNat 64 k =
          regs .x11 + BitVec.ofNat 64 (136 * (bs.length / 136) + k) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_lt (by rw [hadd]; omega), hadd, toNat_add_lt (by omega)]; omega
      rw [e]
      exact hdM.2 _ _
    · rw [List.getElem_append_right (by simp; omega), List.getElem_drop, List.getElem_replicate,
        hret2_18 _ (by unfold InRange; rw [hbn, hsub, hk8]; omega) (by unfold OffStack; rw [hsp, hk8]; omega),
        hret1_17 k (by simp; omega)]
      rfl
  all_goals rv_close
