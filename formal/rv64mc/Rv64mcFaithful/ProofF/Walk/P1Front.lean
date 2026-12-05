/-
  Rv64mcFaithful.ProofF.Walk.P1Front

  **P1's first segment** (labels 0 to 109): the prologue (`sp` lowered by `0x620`, `ra`, `s0` to `s11` saved), the
  arguments moved (`s0 = checked`, `s1` the proof, `s2` the bytecode, `s7` the slot), the public input's four words
  assembled from its bytes (the inlined `Digest::words`, `pi_word`) and the IV's four words loaded from the
  bytecode's header, to `S110`.

  ## Main definitions

  * `S18`, `S110`

  ## Main results

  * `digest_sw`, `seg0a`, `seg0b`, `seg0`
-/

import Rv64mcFaithful.ProofF.Walk.PCommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Layout.Tables (getMem_sl_ne)

/-- **Label 18**: the saves done, `s0` `checked`, `s1` the proof, `s2` the bytecode, `s7` the slot, `a2` the public
input, whose bytes and the IV's are the entry's. -/
def S18 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = V.sp ∧ r .x8 = V.R0 .x14 ∧ r .x9 = V.R0 .x13 ∧ r .x18 = V.R0 .x11 ∧ r .x23 = V.R0 .x10 ∧
    r .x12 = V.R0 .x12 ∧ DigestAt M (V.R0 .x12) V.pi ∧ DigestAt M (V.R0 .x11 + 32#64) V.bc.fiatShamirIv ∧
    Cut.Saved V.R0 M ∧ SW V V.m0 M ∧ M.code = V.m0.code

/-- **Label 110**: the saves done, `s0` `checked`, `s1` the proof, `s2` the bytecode, `s7` the slot, the public
input's words in `s3`, `s4`, `s6`, `s8`, the IV's in `a4`, `a5`, `a6`, `a3`. -/
def S110 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = V.sp ∧ r .x8 = V.R0 .x14 ∧ r .x9 = V.R0 .x13 ∧ r .x18 = V.R0 .x11 ∧ r .x23 = V.R0 .x10 ∧
    r .x19 = Cut.pw V.pi 0 ∧ r .x20 = Cut.pw V.pi 1 ∧ r .x22 = Cut.pw V.pi 2 ∧ r .x24 = Cut.pw V.pi 3 ∧
    r .x14 = iw V.bc 0 ∧ r .x15 = iw V.bc 1 ∧ r .x16 = iw V.bc 2 ∧ r .x13 = iw V.bc 3 ∧
    Cut.Saved V.R0 M ∧ SW V V.m0 M ∧ M.code = V.m0.code

variable {V : Ent} {L : Link} {need : Nat}

/-- **A digest in the caller's stack** (at or above the entry's top) is kept by writes below the top. -/
theorem digest_sw {M : MachineState} {a : Word} {d : List (BitVec 8)} (h : DigestAt V.m0 a d)
    (ha : a.toNat % 8 = 0) (htop : V.top.toNat ≤ a.toNat) (hsw : SW V V.m0 M) : DigestAt M a d := by
  obtain ⟨hlen, hb⟩ := h
  refine ⟨hlen, hb.keep fun j hj => getByte_congr (hsw _ fun hw => ?_)⟩
  have h1 := hb.1
  rw [hlen] at hj h1
  simp only [Layouts.Digest.byteSize] at hj h1
  have e : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := toNat_add_ofNat (by omega)
  rw [toNat_alignToDword, e] at hw
  omega

set_option rv_sym.heap true in
/-- **Labels 0 to 17**: the prologue (`sp` lowered, the saves) and the arguments moved, to `S18`. -/
theorem seg0a (hO : Ok V L need) (k : ∀ r M, S18 V r M → At V 36 r M) : At V 0 V.R0 V.m0 := by
  have hp := hO.fx.ctx.hp
  have h2 : V.R0 .x2 = V.sp + 0x620#64 := by
    rw [hO.fx.r0sp, hO.fx.hsp]; simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  have hfr := hO.fx.ctx.fr
  have hWs : WindowsH V.env V.top V.m0 := hO.fx.ctx.win
  have hpre := hO.fx.pre
  have h12 := hpre.2.2.2.2.1
  rw [hO.fx.r0sp] at h12
  unfold OnCallerStack at h12
  have h11 := hpre.2.2.2.1
  rw [hO.fx.r0sp] at h11
  unfold OnCallerStack at h11
  have hbc := hpre.2.2.2.2.2.2.2.2.2.1
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [36]
  refine k _ _ ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
    Tactic.rf_get_x23 .., Tactic.rf_get_x12 .., digest_sw hpre.2.2.2.2.2.2.2.2.2.2.2.1 h12.2.2 h12.1 ?_,
    digest_sw hbc.iv ?_ ?_ ?_, ?_, ?_, by simp only [MachineState.code_setMem]⟩
  all_goals first
    | (rw [toNat_add_ofNat (by simp only [GenF.Layouts.Bytecode.byteSize] at h11; omega)]; omega)
    | (simp only [Cut.Saved, hO.sl_eq]
       refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
         simp (config := { decide := true }) (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq])
    | (repeat refine SW.setMem hO ?_ (by decide) _
       exact fun _ _ => rfl)

set_option rv_sym.heap true in
/-- **Labels 18 to 109**: the public input's words from its bytes, the IV's from the bytecode's header, to
`S110`. -/
theorem seg0b (hO : Ok V L need) (k : ∀ r M, S110 V r M → At V 220 r M) (r : Reg → Word) (M : MachineState)
    (hS : S18 V r M) : At V 36 r M := by
  obtain ⟨h2, h8, h9, h18, h23, h12r, hpiD, hivD, hsv, hsw, hcd⟩ := hS
  have hp := hO.fx.ctx.hp
  have hfr := hO.fx.ctx.fr
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hcd
  have hpre := hO.fx.pre
  have h12 := hpre.2.2.2.2.1
  rw [hO.fx.r0sp] at h12
  unfold OnCallerStack at h12
  have h11 := hpre.2.2.2.1
  rw [hO.fx.r0sp] at h11
  unfold OnCallerStack at h11
  have hiva : (V.R0 .x11 + 32#64).toNat % 8 = 0 := by
    rw [toNat_add_ofNat (by simp only [GenF.Layouts.Bytecode.byteSize] at h11; omega)]; omega
  unfold At Layout.Frame.At
  have hR := And.intro h2 (And.intro h12r h18)
  rv_introT hR
  rv_symTH hp stop [220]
  have hn : (V.R0 .x12).toNat + 32 < 2 ^ 64 := by simp only [GenF.Layouts.Digest.byteSize] at h12; omega
  have w0 := pi_word hpiD h12.2.2 hn (j := 0) (by decide)
  have w1 := pi_word hpiD h12.2.2 hn (j := 1) (by decide)
  have w2 := pi_word hpiD h12.2.2 hn (j := 2) (by decide)
  have w3 := pi_word hpiD h12.2.2 hn (j := 3) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero] at w0 w1 w2 w3
  have i0 := digest_word hivD hiva (j := 0) (by decide)
  have i1 := digest_word hivD hiva (j := 1) (by decide)
  have i2 := digest_word hivD hiva (j := 2) (by decide)
  have i3 := digest_word hivD hiva (j := 3) (by decide)
  simp only [Nat.reduceMul, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at i0 i1 i2 i3
  exact k _ _ ⟨Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans h8, (Tactic.rf_get_x9 ..).trans h9,
    Tactic.rf_get_x18 .., (Tactic.rf_get_x23 ..).trans h23, (Tactic.rf_get_x19 ..).trans w0,
    (Tactic.rf_get_x20 ..).trans w1, (Tactic.rf_get_x22 ..).trans w2, (Tactic.rf_get_x24 ..).trans w3,
    (Tactic.rf_get_x14 ..).trans i0, (Tactic.rf_get_x15 ..).trans i1, (Tactic.rf_get_x16 ..).trans i2,
    (Tactic.rf_get_x13 ..).trans i3, hsv, hsw, hcd⟩

/-- **Labels 0 to 109**: the prologue and the digests' words, to `S110`. -/
theorem seg0 (hO : Ok V L need) (k : ∀ r M, S110 V r M → At V 220 r M) : At V 0 V.R0 V.m0 :=
  seg0a hO (seg0b hO k)

/-- info: 'Rv64mc.ProofF.Walk.digest_sw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms digest_sw

/-- info: 'Rv64mc.ProofF.Walk.seg0a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg0a

/-- info: 'Rv64mc.ProofF.Walk.seg0b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg0b

/-- info: 'Rv64mc.ProofF.Walk.seg0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg0

end Rv64mc.ProofF.Walk
