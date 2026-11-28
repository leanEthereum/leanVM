/-
  Rv64mc.Table.DigestScratch

  `keccak_hash`'s partial contract (`Spec.Hash.KeccakHash.spec`) is false at the image: its `DigestPost` keeps every
  byte outside the digest (`ByteFrame`), the function's own stack included, but `keccak_hash` saves `ra` at `sp - 8`
  and leaves it there (`keccakHash_byteFrame_false`), as `Table/CopyScratch.lean` found for `memcpy`'s scratch.

  The witness is not a concrete run (`Core/LocalRun.lean` runs no calls, and `keccak_hash` calls `keccak_f`): the
  partial contract and the total one stating the saved slot (`KeccakHashSlotT.total`) give, by `HoldsT.of_holds`, a
  total contract under both preconditions whose two postconditions disagree on the slot's lowest byte, from an entry
  whose slot holds all ones. A total judgement whose postcondition is `False` holds nowhere (`total_false`), and the
  entry (`CopyScratch.entryM`, the image's static data and no code) meets both preconditions and `Windows`.

  ## Main results

  * `total_false`, `keccakHashSlot`, `keccakHash_byteFrame_false`
-/

import Rv64mc.Proof.Hash.KeccakHashSlotT
import Rv64mc.Table.CopyScratch
import Rv64mc.Table.HashT
import Rv64mc.Final.EndT
import Rv64mc.Final.EnvFacts

namespace Rv64mc.Table.DigestScratch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Spec.Runtime
open Rv64mc.Table.CopyScratch (entryM entryRegs onesAtSlot slot entry_pre entryM_next)

/-- **A total judgement with no accepting state holds nowhere**: every run it covers ends. -/
theorem total_false {σ : Type} {R : σ → Lprog.Ascent.Outcome σ → Prop} {acc G : σ → Prop} {s : σ}
    (h : Lprog.Ascent.Total R acc G (fun _ => False) s) : False := by
  induction h with
  | done _ _ hq => exact hq
  | next _ _ _ hex _ ih => obtain ⟨t, ht⟩ := hex; exact ih t ht

/-- **`keccak_hash` at the image keeps its saved return address** (function 122). -/
theorem keccakHashSlot (hd : HashT.KeccakTables env) :
    Proof.Hash.KeccakHashSlotT.HashSlotT env (liftProg fns) Idx.Verifier.Hash.KeccakHash
      Needs.Verifier.Hash.KeccakHash :=
  HoldsT.mono_need (Proof.Hash.KeccakHashSlotT.total (needC := 672) Verifier.Hash.KeccakHash.tmpl_eq
    Verifier.Hash.KeccakHash.wf (HoldsT.mono_need (CopyUseT.memcpy env) (by decide))
    (HoldsT.mono_need (RuntimeT.memset env) (by decide)) (HoldsT.mono_need (HashT.xorBlockT env) (by decide))
    (HashT.keccakFT env hd)) (by decide)

/-- The witness's digest slot, in the heap below `NEXT`. -/
noncomputable def digestAt : Word := 0x10000000#64

/-- The entry: the digest at `digestAt`, no data, the slot below the stack top all ones. -/
noncomputable def regs0 : Reg → Word := entryRegs digestAt 0x10000100#64 0#64

theorem windows0 : Windows env stackTop (entryM onesAtSlot) := by
  obtain ⟨h1, h2, h3, h4⟩ := env_windows
  exact ⟨by decide, h1, h2, by rw [entryM_next]; decide, h3, h4, fun _ h => absurd rfl h⟩

set_option maxRecDepth 100000 in
/-- **`keccak_hash`'s partial contract is false at the image**: hashing no bytes from `stackTop`, it returns with
    its saved return address below its entry's stack pointer, a byte `DigestPost`'s frame keeps. -/
theorem keccakHash_byteFrame_false :
    ¬ Spec.Hash.KeccakHash.spec env (liftProg fns) Idx.Verifier.Hash.KeccakHash Needs.Verifier.Hash.KeccakHash := by
  intro hs
  have hc := HoldsT.of_holds (keccakHashSlot EnvFacts.hk) (hs [])
  have hn : stackLimit.toNat + Needs.Verifier.Hash.KeccakHash ≤ stackTop.toNat := by decide
  have hnx := entryM_next onesAtSlot
  refine total_false (hc (fun _ => False) 0x1000#64 stackTop [] regs0 (entryM onesAtSlot)
    ⟨entry_pre hn _ ⟨?_, ?_⟩, windows0⟩ (fun _ _ _ _ h _ => h) fun r' m' ⟨⟨_, _, _, hq1, hq2⟩, _⟩ => ?_)
  · refine ⟨.inl ⟨by decide, by decide⟩, .inl (by decide), .inl rfl⟩
  · refine ⟨⟨.inl ?_, by decide⟩, ⟨rfl, by decide, nofun⟩, .inl ?_, by decide⟩ <;> rw [hnx] <;> decide
  · exfalso
    have hb := hq2.2 slot (by simp only [InRange, regs0, entryRegs, digestAt, slot]; decide)
    have e : regs0 .x2 + 0xfffffffffffffff8#64 = slot := by decide
    unfold Proof.Hash.KeccakHashSlotT.SlotPost at hq1
    rw [e, show regs0 .x1 = 0x1000#64 from rfl] at hq1
    simp only [MachineState.getByte, show alignToDword slot = slot by decide, hq1] at hb
    revert hb
    decide

end Rv64mc.Table.DigestScratch

/-- info: 'Rv64mc.Table.DigestScratch.keccakHash_byteFrame_false' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.DigestScratch.keccakHash_byteFrame_false
