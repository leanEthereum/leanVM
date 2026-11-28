/-
  Rv64mc.Proof.Hash.KeccakHashP.Loop

  `keccak_hash`'s block loop (instructions 58 to 78) in the partial proof, by `CopyP.SafeN.loop` with the full blocks
  left as the measure: block `j` of the data (`(bs.drop (136 * j)).take 136`, read through `MemInvK`'s `keep`)
  XORed into the state by `xor_block`, the state permuted by `keccak_f`, each by its `NEXT`-keeping contract, so the
  state after `j + 1` blocks is `St bs (j + 1)` (`St_succ`); after the last, `TailK`.

  ## Main definitions

  * `LoopK`

  ## Main results

  * `loop_ok`
-/

import Rv64mc.Proof.Hash.KeccakHashP.Tail
import Rv64mc.Proof.Runtime.CopyP

namespace Rv64mc.Proof.Hash.KeccakHashP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash
open Rv64mc.Proof.Hash.KeccakHashT (saves Rest full full_toNat sub_full add_full state_out)
open Rv64mc.Gen.Verifier.Hash.KeccakHash (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {G : State rvIsa → Prop}
  {bud : Nat} {Q : State rvIsa → Prop} {bs : List (BitVec 8)} {ret top : Word} {rest : List Frame}
  {regs : Reg → Word} {m : MachineState}

/-- The block loop's head, `k` full blocks left: `TailK`'s registers, the next block at `a1`, its bytes left in
    `s4`, the state after the blocks done. -/
def LoopK (env : Env) (bs : List (BitVec 8)) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 0xfffffffffffffe80#64 ∧ r .x8 = regs .x10 ∧ r .x18 = regs .x11 + full (regs .x12) ∧
    r .x9 = regs .x12 - full (regs .x12) ∧ Rest regs r ∧ MemInvK env ret top regs m M ∧
    WordsAt M (top + 0xfffffffffffffe80#64) (St bs (bs.length / 136 - k)) ∧ (r .x20).toNat = 136 * k ∧ 0 < k ∧
    k ≤ bs.length / 136 ∧ (r .x11).toNat = (regs .x11).toNat + 136 * (bs.length / 136 - k)

set_option rv_sym.heap true in
/-- One block, from the loop's head with `k` blocks left. -/
theorem body_ok (C : CtxK env p i L needC G bud Q bs ret top rest regs m) {k : Nat}
    (ih : ∀ r M, LoopK env bs ret top regs m (k - 1) r M → 1 < k →
      rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 58, ret, top⟩ :: rest, r, M⟩)
    {r : Reg → Word} {M : MachineState} (hT : LoopK env bs ret top regs m k r M) :
    rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 58, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h8, h18, h9, hr, hM, hw, h20, hk0, hkq, h11⟩ := hT
  generalize hj : bs.length / 136 - k = j at hw h11
  generalize hbk : (bs.drop (136 * j)).take 136 = blk
  generalize hx : Model.xorBlockRust (St bs j) blk = x
  have hp := C.hp; have hL := C.hL; have hxb := C.hxb (St bs j) blk; have hkf := C.hkf x
  have F := C.F
  have hroom := F.room; have h16 := F.al; have hly := env.layout
  have hS := hM.2.1
  have hdat := F.dat; have hnx := F.nx
  have hbl := hdat.1
  have hlenN : (regs .x12).toNat = bs.length := by rw [F.len, BitVec.toNat_ofNat]; omega
  have hsp : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hdM := data_bytes hM.2.2.2 hdat F.down hnx
  have hq : 136 * (bs.length / 136) ≤ bs.length := by omega
  have hjq : 136 * j + 136 ≤ bs.length := by omega
  have hdown := (F.down.resolve_left (by omega)).1
  have hblk : blk.length = 136 := by rw [← hbk, List.length_take, List.length_drop]; omega
  have h11' : (regs .x11 + BitVec.ofNat 64 (136 * j)).toNat = (regs .x11).toNat + 136 * j :=
    toNat_add_lt (by omega)
  have e11 : r .x11 = regs .x11 + BitVec.ofNat 64 (136 * j) := by
    apply BitVec.eq_of_toNat_eq; rw [h11, h11']
  have hbb : BytesAt M (r .x11) blk := by
    refine ⟨by rw [h11, hblk]; omega, fun t ht => ?_⟩
    have ht' : t < 136 := hblk ▸ ht
    have e : r .x11 + BitVec.ofNat 64 t = regs .x11 + BitVec.ofNat 64 (136 * j + t) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_lt (by omega), h11, toNat_add_lt (by omega)]; omega
    rw [e, hdM.2 (136 * j + t) (by omega)]
    simp only [← hbk, List.getElem_take, List.getElem_drop]
  have hxl : x.length = 25 := by rw [← hx, XorBlockLanes.length_xorBlockRust, length_St]
  have hR := And.intro h2 (And.intro h8 (And.intro h18 (And.intro h9 hr)))
  rv_intro hR
  have hSl := length_St bs j
  rv_sym hp stop [58, 78] with [hL] using [hxb, hkf]
  · intro b hb k' hk' he
    have h1 := congrArg BitVec.toNat he
    have := toNat_alignToDword b
    rw [toNat_add_lt (by omega), hsp] at h1
    unfold InRange at hb
    rw [h11] at hb
    simp only [rate] at hb
    rcases hdown with hd | hd <;> omega
  · rw [← hx]; exact hret1_16
  all_goals
    have e : (top + 18446744073709551232#64).toNat + 0x30 ≤ top.toNat := by omega
    have hM' : MemInvK env ret top regs m m2 :=
      MemInvK.call (by omega) (by omega) (MemInvK.call (by omega) (by omega) hM hret1_14 e
        (fun a ha => state_out hroom rfl ha) hret1_15 hret1_17) hret2_14 e (fun a ha => state_out hroom rfl ha)
        hret2_15 hret2_17
    have hS1 : St bs (j + 1) = Model.keccakFRust x := by rw [St_succ, step, hbk, hx]
    have e20 : (r .x20 + 18446744073709551480#64).toNat = (r .x20).toNat - 136 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · have hk1 : k ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [e20]; simp; omega))
    have e11' : (r .x11 + 136#64).toNat = (r .x11).toNat + 136 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ih _ _ ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hM', ?wds, ?h20, by omega, by omega, ?h11⟩ (by omega)
    case wds => rw [show bs.length / 136 - (k - 1) = j + 1 by omega, hS1]; exact hret2_16
    case h20 => rw [Tactic.rf_get_x20, e20]; omega
    case h11 => rw [Tactic.rf_get_x11, e11']; omega
    all_goals rv_close
  · have hk1 : k = 1 := by have := congrArg BitVec.toNat hc; rw [e20] at this; simp at this; omega
    refine tail_ok C ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hM', ?wds⟩
    case wds => rw [show bs.length / 136 = j + 1 by omega, hS1]; exact hret2_16
    all_goals rv_close

/-- **The block loop**, by `CopyP.SafeN.loop` with the full blocks left as the measure. -/
theorem loop_ok (C : CtxK env p i L needC G bud Q bs ret top rest regs m) :
    ∀ k r M, LoopK env bs ret top regs m k r M →
      rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 58, ret, top⟩ :: rest, r, M⟩ :=
  Proof.Runtime.CopyP.SafeN.loop (I := rvIsa) (LoopK env bs ret top regs m) fun k _ _ hT ih =>
    body_ok C (fun r' M' h _ => ih (k - 1) r' M' (by have := hT.2.2.2.2.2.2.2.2.1; omega) h) hT

end Rv64mc.Proof.Hash.KeccakHashP
