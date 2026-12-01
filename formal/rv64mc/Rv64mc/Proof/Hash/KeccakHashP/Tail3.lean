/-
  Rv64mc.Proof.Hash.KeccakHashP.Tail3

  `keccak_hash`'s last block absorbed (instructions 114 to 128) in the partial proof: `xor_block` of the padded block
  in the frame's buffer at `sp + 0xc8` into the state at `sp`, then `keccak_f`, each by its `NEXT`-keeping
  contract, to `FinK`.

  ## Main definitions

  * `Tail3K`

  ## Main results

  * `tail3_ok`
-/

import Rv64mc.Proof.Hash.KeccakHashP.Fin

namespace Rv64mc.Proof.Hash.KeccakHashP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash
open Rv64mc.Proof.Hash.KeccakHashT (saves Rest state_out)
open Rv64mc.Gen.Verifier.Hash.KeccakHash (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {G : State rvIsa → Prop}
  {bud : Nat} {Q : State rvIsa → Prop} {bs : List (BitVec 8)} {ret top : Word} {rest : List Frame}
  {regs : Reg → Word} {m : MachineState}

/-- Before the last block's absorption (instruction 114): the state `s` at the stack pointer, the padded block `bl`
    in the buffer at `sp + 0xc8`. -/
def Tail3K (env : Env) (s : List Word) (bl : List (BitVec 8)) (ret top : Word) (regs : Reg → Word)
    (m : MachineState) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 0xfffffffffffffe80#64 ∧ r .x8 = regs .x10 ∧ Rest regs r ∧ MemInvK env ret top regs m M ∧
    s.length = 25 ∧ WordsAt M (top + 0xfffffffffffffe80#64) s ∧ bl.length = 136 ∧
    BytesAt M (top + 0xffffffffffffff48#64) bl

set_option rv_sym.heap true in
/-- The last block absorbed and permuted. -/
theorem tail3_ok (C : CtxK env p i L needC G bud Q bs ret top rest regs m) {s : List Word} {bl : List (BitVec 8)}
    (hws : Model.keccakHashRust bs =
      (List.range 4).flatMap fun i => Model.toLeBytes ((Model.keccakFRust (Model.xorBlockRust s bl)).getD i 0))
    {r : Reg → Word} {M : MachineState} (hT : Tail3K env s bl ret top regs m r M) :
    rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 114, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h8, hr, hM, hl, hw, hbl, hb⟩ := hT
  generalize hx : Model.xorBlockRust s bl = x at hws
  have hp := C.hp; have hL := C.hL; have hxb := C.hxb s bl; have hkf := C.hkf x
  have F := C.F
  have hroom := F.room; have h16 := F.al; have hly := env.layout
  have hR := And.intro h2 (And.intro h8 hr)
  rv_intro hR
  have hS := hM.2.1
  have hxl : x.length = 25 := by rw [← hx, XorBlockLanes.length_xorBlockRust, hl]
  replace hws : True → _ := fun _ => hws
  have hsp : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hbn : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have halign : ∀ b : Word, InRange (top + 18446744073709551432#64) rate b →
      ∀ k < 25, alignToDword b ≠ top + 18446744073709551232#64 + BitVec.ofNat 64 (8 * k) := by
    intro b hb k hk he
    have e1 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e2 : (top + 18446744073709551232#64 + BitVec.ofNat 64 (8 * k)).toNat = top.toNat - 384 + 8 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have h1 := congrArg BitVec.toNat he
    have := toNat_alignToDword b
    unfold InRange at hb
    rw [e1] at hb
    rw [e2] at h1
    simp only [rate] at hb
    omega
  rv_sym hp stop [128] with [hL] using [hxb, hkf]
  · rw [← hx]; exact hret1_16
  · have e : (top + 18446744073709551232#64).toNat + 0x30 ≤ top.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine fin_ok C (hws trivial) ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?mem, length_keccakFRust hxl, hret2_16⟩
    case mem =>
      exact MemInvK.call (by omega) (by omega) (MemInvK.call (by omega) (by omega) hM hret1_14 e
        (fun a ha => state_out hroom rfl ha) hret1_15 hret1_17) hret2_14 e (fun a ha => state_out hroom rfl ha)
        hret2_15 hret2_17
    all_goals rv_close
