/-
  Rv64mc.Proof.MainW.SPaBase

  What the parts of `main`'s functional path loop (`SPaW`, `SLfW`, `SLeW`, `SSbW`, `SPsW`) share. A step that keeps
  the frame words `sp + 0x08` to `sp + 0x48` and the public input's `32` bytes at `sp + 0x98` (`FwK`), not lowering
  `NEXT`, keeps what the path loop's cuts carry besides the decoder and the current path's buffers (`PC`, `PC.fwk`):
  the bytecode and the public input, the stream, the phases built and the frame words they read. `LeCore` is what the
  leaf's copy loop keeps (`ILeW` without the leaf's words); `LeCore.ile` and `LeCore.ilf` give `ILeW` and `ILfW` from
  it. `sib0` is the decoder's step to the paths' loop with no sibling left, reading no word.

  ## Main definitions

  * `FwK`, `PC`, `LeCore`

  ## Main results

  * `digestAt_fwk`, `PC.fwk`, `LeCore.ile`, `LeCore.ilf`, `sib0`
-/

import Rv64mc.Proof.MainW.Cuts
import Rv64mc.Proof.MainB.SPaBase
import Rv64mc.Proof.MainT.SPaKeep

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Proof.MainB (DecodeAt)
open Rv64mc.Proof.MainT (Mem Fr PA MBuf RdR fw)

variable {env : Env}

/-- **The frame words `sp + 0x08` to `sp + 0x48` and the public input's bytes `[sp + 0x98, sp + 0xb8)` kept.** -/
def FwK (top : Word) (M X : MachineState) : Prop :=
  ∀ b : Word, (top.toNat - 408 ≤ b.toNat ∧ b.toNat < top.toNat - 344) ∨
    (top.toNat - 264 ≤ b.toNat ∧ b.toNat < top.toNat - 232) → X.getMem b = M.getMem b

/-- The public input's bytes kept. -/
theorem digestAt_fwk {top : Word} {M X : MachineState} {d : List (BitVec 8)}
    (h : DigestAt M (top + 18446744073709551352#64) d) (hk : FwK top M X) (ht : 416 ≤ top.toNat)
    (hal : top.toNat % 8 = 0) : DigestAt X (top + 18446744073709551352#64) d := by
  have ea := fw (top := top) (c := 18446744073709551352) (by omega) (by omega) ht
  have hl := h.1
  simp only [Layouts.Digest.byteSize] at hl
  refine ⟨h.1, h.2.keep fun j hj => getByte_congr (hk _ (.inr ?_))⟩
  rw [toNat_alignToDword, toNat_add_ofNat (by rw [ea]; omega), ea]
  omega

/-- **What the path loop's cuts carry besides the decoder and the current path**: the bytecode and the public input,
    the phases' count tied to `q`, the stream, the phases built, the outer buffer and the paths' buffer. -/
def PC (env : Env) (top : Word) (R : Reg → Word) (M0 Mh M : MachineState) (q : Loop) (k : Nat) : Prop :=
  HdW env top M0 M q.head.bytecode q.head.publicInput ∧
    q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ q.acc.length = k ∧
    StF env top Mh M q.head.stream ∧
    PhW env Mh (M.getMem (top + 18446744073709551248#64)) (loP top M) q.acc ∧ OutW env top M ∧ QW env top R M

/-- **`PC` kept** by a step keeping the frame words and the public input, `NEXT` not lower, `s0` and `s4` kept. -/
theorem PC.fwk {top : Word} {R R' : Reg → Word} {M0 Mh M X : MachineState} {q : Loop} {k : Nat}
    (h : PC env top R M0 Mh M q k) (hk : FwK top M X) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (ht : 416 ≤ top.toNat) (hal : top.toNat % 8 = 0) (h8 : R' .x8 = R .x8) (h20 : R' .x20 = R .x20) :
    PC env top R' M0 Mh X q k := by
  obtain ⟨⟨hbc, hpi⟩, hph, hacc, ⟨hst, hst2⟩, hPh, ⟨ho1, ho2, ho3⟩, ⟨hq1, hq2, hq3⟩⟩ := h
  have g208 := hk (top + 18446744073709551208#64) (.inl (by rw [fw (by omega) (by omega) ht]; omega))
  have g216 := hk (top + 18446744073709551216#64) (.inl (by rw [fw (by omega) (by omega) ht]; omega))
  have g224 := hk (top + 18446744073709551224#64) (.inl (by rw [fw (by omega) (by omega) ht]; omega))
  have g232 := hk (top + 18446744073709551232#64) (.inl (by rw [fw (by omega) (by omega) ht]; omega))
  have g240 := hk (top + 18446744073709551240#64) (.inl (by rw [fw (by omega) (by omega) ht]; omega))
  have g248 := hk (top + 18446744073709551248#64) (.inl (by rw [fw (by omega) (by omega) ht]; omega))
  have g256 := hk (top + 18446744073709551256#64) (.inl (by rw [fw (by omega) (by omega) ht]; omega))
  refine ⟨⟨hbc, digestAt_fwk hpi hk ht hal⟩, by rw [g240]; exact hph, hacc, ?_, ?_, ?_, ?_⟩
  · unfold StF; rw [g216, g224, g232, g248]; exact ⟨hst, hst2⟩
  · simp only [loP] at hPh ⊢; rw [g248, g240]; exact hPh
  · unfold OutW; rw [g240, g208, g248]; exact ⟨ho1, ho2, by unfold Env.Live at ho3 ⊢; omega⟩
  · unfold QW; rw [g256, h8, h20]; exact ⟨hq1, hq2, by unfold Env.Live at hq3 ⊢; omega⟩

/-- **The leaf's copy loop's facts** with `pos` the decoder's position at the leaf: `MainT.ILe`'s with the snapshots
    named, `PC`, the decoder at the leaf at the reader `(s8, s9)`, the index in `s2`, the paths built, the leaf's
    buffer's capacity `s7`, allocated, aligned unless empty. -/
def LeCore (words : List Word) (k j : Nat) (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (M0 Mh Mp : MachineState) (q : Loop) (idx pos : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k j R M ∧ MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧
    RdR R) ∧ PC env top R M0 Mh M q k ∧ DecodeAt words (.leaf q idx (R .x22).toNat) pos (R .x24) (R .x25) ∧
    R .x18 = BitVec.ofNat 64 idx ∧ q.paths + 1 + j = (R .x20).toNat ∧ q.pacc.length = j ∧
    PaW env Mp (R .x8) (loQ R) q.pacc ∧ (R .x22).toNat ≤ (R .x23).toNat ∧ (R .x23).toNat < 2 ^ 63 ∧
    env.Live M (R .x21) (8 * (R .x22).toNat) ∧ ((R .x22).toNat = 0 ∨ (R .x21).toNat % 8 = 0)

section LeCore

variable {words : List Word} {k j : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
  {M0 Mh Mp : MachineState} {q : Loop} {idx pos : Nat} {R : Reg → Word} {M : MachineState}

/-- **`ILeW` from `LeCore`** and the leaf's words copied. -/
theorem LeCore.ile (h : LeCore words k j env ret top regs m M0 Mh Mp q idx pos R M)
    (hw : WordsAt M (R .x21) ((words.drop pos).take (R .x22).toNat)) : ILeW words k j env ret top regs m R M := by
  obtain ⟨⟨hF, hP, hB, hRd⟩, ⟨hHd, hph, hacc, hSt, hPh, hO, hQ⟩, hD, h18, hpa, hpl, hPa, h1, h2, h3, h4⟩ := h
  have hlen : ((words.drop pos).take (R .x22).toNat).length = (R .x22).toNat := by
    have := hD.len_toNat
    have := hRd.2.2.2.1
    simp only [List.length_take, List.length_drop]
    omega
  exact ⟨M0, Mh, Mp, ⟨hF, hP, hB, hRd⟩, q, idx, pos, hHd, hD, h18, hph, hpa, hacc, hpl, hSt, hPh, hO, hPa, hQ,
    hw, hlen, h1, h2, h3, h4⟩

/-- **`ILfW` from `LeCore`**, the leaf not empty, `w` of its words copied. -/
theorem LeCore.ilf (h : LeCore words k j env ret top regs m M0 Mh Mp q idx pos R M) (h22 : R .x22 ≠ 0#64)
    (h11 : (R .x11).toNat = (R .x21).toNat + 8 * (R .x22).toNat) {w : Nat} (hw : w < (R .x22).toNat)
    (h12 : (R .x12).toNat = (R .x24).toNat + 8 * w) (h13 : (R .x13).toNat = (R .x21).toNat + 8 * w)
    (hws : WordsAt M (R .x21) ((words.drop pos).take w)) : ILfW words k j env ret top regs m R M := by
  obtain ⟨⟨hF, hP, hB, hRd⟩, ⟨hHd, hph, hacc, hSt, hPh, hO, hQ⟩, hD, h18, hpa, hpl, hPa, h1, h2, h3, h4⟩ := h
  have hn : (R .x22).toNat ≠ 0 := fun e => h22 (BitVec.eq_of_toNat_eq (by simpa using e))
  exact ⟨M0, Mh, Mp, ⟨hF, hP, hB, hRd, h22, h11, w, hw, h12, h13⟩, q, idx, pos, w, hHd, hD, h18, hph, hpa, hacc,
    hpl, hSt, hPh, hO, hPa, hQ, h12, hw.le, hws, h1, h2, h3, h4.resolve_left hn⟩

end LeCore

/-- **No sibling left**: the decoder's step to the paths' loop, reading no word. -/
theorem sib0 {words : List Word} {q : Loop} {idx : Nat} {leaf : List K} {sacc : List Digest} {ptr len : Word}
    (h : DW words (.sib q idx leaf 0 sacc) ptr len) : DW words (.path (q.push idx leaf sacc)) ptr len := by
  obtain ⟨pos, hD⟩ := h
  exact ⟨pos, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.next rfl⟩

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.PC.fwk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.PC.fwk

/-- info: 'Rv64mc.Proof.MainW.LeCore.ile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.LeCore.ile

/-- info: 'Rv64mc.Proof.MainW.LeCore.ilf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.LeCore.ilf

/-- info: 'Rv64mc.Proof.MainW.sib0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.sib0
