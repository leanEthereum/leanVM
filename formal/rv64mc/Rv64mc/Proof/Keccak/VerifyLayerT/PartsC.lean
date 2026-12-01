/-
  Rv64mc.Proof.Keccak.VerifyLayerT.PartsC

  Parts of `verify_layer`'s total proof (`VerifyLayerT`) from the second `sumcheck` (instruction 215, `G3`) to the
  second grind (instruction 348, `G6`), each over at most one call: the second `sumcheck` (`p430`, its contract sealed
  in `sc_sealed`), `t = next_scalars(3)` (`p460`, `p472`), `eq_z` and `eq_lane` (`p490`, `p504`), the checked
  branch's zip and `E::sum` over the chunks (`p514`, `p524`, `p616`; the zip's precondition `zip_ok` over the
  stored iterator, sealed in `zip_sealed`), `t`'s bounds checks and products (`p620` to `p666`), the errors
  (`e570`, `e578`, `e856`, `e858`), composed in `partsC`.

  ## Main definitions

  * `RetK`, `CallS`, `CallZ`, `ZipM`, `ZipOk`, `MemZ`, `G4`, `G4b`, `G5`, `G5b`, `G5c`, `G5d`, `G5z`, `G7`, `G7a`,
    `G7b`

  ## Main results

  * `slot_apart`, `sc_sealed`, `vec_keep_call`, `ns_frame_out`, `ns_vec_out`, `sret_vec_out`, `sret_frame`,
    `local_slices`, `ceil64`, `zip_ok`, `n_ok`, `memZ`, `zip_sealed`, `slice_dw`
  * the parts `p430` to `p666`, `e570`, `e578`, `e856`, `e858`, and `partsC`
-/

import Rv64mc.Proof.Keccak.VerifyLayerT.Head

namespace Rv64mc.Proof.Keccak.VerifyLayerT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

/-- A register of a call's register file. -/
local macro "rv_reg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word read as before a call writing nothing of the caller's (`rd`). -/
local macro "kp" : tactic =>
  `(tactic| (try simp only [BitVec.add_assoc, BitVec.reduceAdd]
             exact rd _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

/-- The second `sumcheck`'s call, sealed: the stack pointer, the result at `sp + 0xa0`, the transcript, the
    `eq_factors` slice, the memory. -/
@[irreducible] def CallS (top T E n : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550896#64 ∧ r .x10 = top + 18446744073709551056#64 ∧ r .x11 = T ∧ r .x15 = E ∧
    r .x16 = n ∧ M' = M1

/-- A frame slot `sp + 0xa0` (`n` bytes) is apart from an owned transcript and its proof. -/
theorem slot_apart {env : Env} {M1 : MachineState} {top T : Word} {n : Nat} (hOt : OwnedT env M1 top T)
    (hnx1 : (env.next M1).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hn : n ≤ 400) :
    Apart (top + 18446744073709551056#64) n T Layouts.Transcript.byteSize ∧
      Apart (top + 18446744073709551056#64) n (M1.getMem (T + 328#64)) Layouts.Proof.byteSize := by
  have hlay := env.layout
  have hsp : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  obtain ⟨⟨ho1, ho2⟩, ⟨ho3, ho4⟩⟩ := hOt
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at ho1 ho2 ho3 ho4
  unfold Apart
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize, hsp]
  constructor
  · rcases ho1 with h | h <;> omega
  · rcases ho3 with h | h <;> omega

/-- **`sumcheck`'s contract at the second call**, sealed. -/
theorem sc_sealed {env : Env} {p : Lprog (Op Reg) Reg} {j needS : Nat} {top T E n : Word} {M1 : MachineState}
    (hsc : Transcript.SumcheckT.specT env p j needS) (hT1 : TranscriptAtT env M1 T) (hOt : OwnedT env M1 top T)
    (hnx1 : (env.next M1).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hE : n = 0#64 ∨ inWindow E (24 * n.toNat) = true ∧ E.toNat % 8 = 0) :
    HoldsT env p j needS (CallS top T E n M1) (Transcript.SumcheckT.PostT env) Transcript.SumcheckT.Out
      (Stop := AbortStop) := by
  have hlay := env.layout
  have hsp : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have hsp' : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  refine Isa.TContract.mono hsc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
  unfold CallS at hcp
  obtain ⟨e2, e10, e11, e15, e16, eM⟩ := hcp
  subst eM
  obtain ⟨a1, a2⟩ := slot_apart (n := 40) hOt hnx1 hlim (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e11]; exact hT1
  · rw [e11, e2]; exact hOt.mono (by rw [hsp']; omega)
  · rw [e10]; exact Or.inr ⟨by omega, by omega⟩
  · rw [e10, hsp]; omega
  · rw [e10, e2]; exact ⟨Or.inr (by rw [hsp, hsp']; omega), by omega⟩
  · rw [e10, e11]; exact a1
  · rw [e10, e11]; exact a2
  · rw [e15, e16]; exact hE

/-- **A frame vector kept across a call** writing at most `out'`, none of the vector's `24` bytes at `top - o`. -/
theorem vec_keep_call {env : Env} {M X : MachineState} {top c : Word} {out' : Word → Prop} (o : Nat)
    (h : VecT env M (top + c) 16) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hco : c.toNat + o = 18446744073709551616) (ho : o ≤ 720) (ho' : 128 ≤ o) (htop : 720 ≤ top.toNat)
    (rd : ∀ a : Word, top.toNat - 720 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a)
    (hno : ∀ a : Word, top.toNat - o ≤ a.toNat → a.toNat < top.toNat - o + 24 → ¬ out' a) :
    VecT env X (top + c) 16 := by
  have := c.isLt
  have := top.isLt
  have e : (top + c).toNat = top.toNat - o := by rw [BitVec.toNat_add]; omega
  exact Layout.FormReprT.vecT_keep h hn fun b h1 h2 => rd b (by omega) (hno b (by omega) (by omega))

/-- A frame word apart from a slot at `sp + 0xa0` (`k` bytes) is not in `NextScalar.Out k`: the transcript is owned
    at `top`. -/
theorem ns_frame_out {env : Env} {top a T : Word} {r : Reg → Word} {M M1 : MachineState} {k : Nat}
    (h10 : r .x10 = top + 18446744073709551056#64) (h11 : r .x11 = T) (hOt : OwnedT env M1 top T)
    (hnx1 : (env.next M1).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (h1 : top.toNat - 720 ≤ a.toNat) (h2 : a.toNat + 104 < top.toNat)
    (h3 : a.toNat < top.toNat - 560 ∨ top.toNat - 560 + k ≤ a.toNat) : ¬ NextScalar.Out k r M a := by
  have hlay := env.layout
  have hsp : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  obtain ⟨⟨ho1, ho2⟩, -⟩ := hOt
  simp only [Layouts.Transcript.byteSize] at ho1 ho2
  simp only [NextScalar.Out, InRange, h10, h11, hsp, Layouts.Sponge.byteSize, not_or]
  refine ⟨by omega, by omega, fun he => ?_⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at this
  simp only [Layouts.Transcript.stream_offset] at this
  rcases ho1 with h | h <;> omega

/-- `vec_keep_call`'s side condition for a call writing `NextScalar.Out k` with its slot at `sp + 0xa0`. -/
theorem ns_vec_out {env : Env} {top T : Word} {r : Reg → Word} {M M1 : MachineState} {k o : Nat}
    (h10 : r .x10 = top + 18446744073709551056#64) (h11 : r .x11 = T) (hOt : OwnedT env M1 top T)
    (hnx1 : (env.next M1).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (ho : o ≤ 720) (hd : 584 ≤ o ∨ 128 ≤ o ∧ o + k ≤ 560) :
    ∀ a : Word, top.toNat - o ≤ a.toNat → a.toNat < top.toNat - o + 24 → ¬ NextScalar.Out k r M a :=
  fun a h1 h2 => ns_frame_out h10 h11 hOt hnx1 hlim (by omega) (by omega) (by omega)

/-- `InRange (r .x10) n`, the slot at `top - s`, misses a frame range `[top - o, top - o + 24)` apart from it. -/
theorem sret_vec_out {top : Word} {r : Reg → Word} {M : MachineState} {c : Word} {s o n : Nat}
    (h10 : r .x10 = top + c) (hc : c.toNat + s = 18446744073709551616) (hs : s ≤ 720) (htop : 720 ≤ top.toNat)
    (ho : o ≤ 720) (hd : o + n ≤ s ∨ s + 24 ≤ o) :
    ∀ a : Word, top.toNat - o ≤ a.toNat → a.toNat < top.toNat - o + 24 → ¬ Spec.Whir.SretOut n r M a := by
  intro a h1 h2 h
  have := c.isLt
  have := top.isLt
  have e : (top + c).toNat = top.toNat - s := by rw [BitVec.toNat_add]; omega
  unfold Spec.Whir.SretOut InRange at h
  rw [h10, e] at h
  omega

/-- `InRange (r .x10) 24`, the slot at `top - s`, is in the frame below the slots. -/
theorem sret_frame {top a c : Word} {r : Reg → Word} {M : MachineState} {s : Nat} (h10 : r .x10 = top + c)
    (hc : c.toNat + s = 18446744073709551616) (hs : s ≤ 720) (hs' : 128 ≤ s) (htop : 720 ≤ top.toNat)
    (h : Spec.Whir.SretOut Layouts.Vec.byteSize r M a) :
    top.toNat - 720 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := by
  have := c.isLt
  have := top.isLt
  have e : (top + c).toNat = top.toNat - s := by rw [BitVec.toNat_add]; omega
  unfold Spec.Whir.SretOut InRange at h
  rw [h10, e] at h
  simp only [Layouts.Vec.byteSize] at h
  omega

/-- A slice of `11` elements' prefix of `6` and suffix of `5` (`local[..6]`, `local[6..]`). -/
theorem local_slices {env : Env} {M : MachineState} {q : Word} (hb : BufT env M 11#64 q 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    Multilinear.EqKernelT.SliceT env q 6 ∧ Multilinear.EqKernelT.SliceT env (q + 96#64) 5 := by
  rcases buf_win hb hnx with h | ⟨-, hw, ha⟩
  · exact absurd h (by decide)
  · have hlt := hw.lt
    simp only [show (11#64 : Word).toNat = 11 from rfl] at hw hlt
    refine ⟨.inr ⟨hw.sub (Nat.le_refl _) (by omega), ha⟩, .inr ⟨hw.sub ?_ ?_, ?_⟩⟩ <;>
      rw [toNat_add_ofNat (by omega)] <;> omega

/-- `ceil(w / 64)` as the code computes it (`(w >> 6) + (w & 63 != 0)`), as a number. -/
theorem ceil64 (w : Word) :
    (w >>> 6 + BinOp.ult.eval 0#64 (w &&& 63#64)).toNat ≤ (w.toNat + 63) / 64 := by
  have e6 : (w >>> 6).toNat = w.toNat / 64 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have e63 : (w &&& 63#64).toNat = w.toNat % 64 := by
    rw [BitVec.toNat_and, show (63#64 : Word).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hw := w.isLt
  by_cases h : w.toNat % 64 = 0
  · have hu : BinOp.ult.eval 0#64 (w &&& 63#64) = 0#64 := by
      simp only [BinOp.eval, BitVec.ult, e63, h]; simp
    rw [hu, BitVec.add_zero, e6]; omega
  · have hu : BinOp.ult.eval 0#64 (w &&& 63#64) = 1#64 := by
      simp only [BinOp.eval, BitVec.ult, e63]; simp; omega
    rw [hu, BitVec.toNat_add, e6]; simp only [BitVec.toNat_ofNat]; omega

/-- The zip's iterator for `E::sum` over the chunks, as the code stores it at `sp + 0xa0`. -/
abbrev ZipM (M : MachineState) (top wp wl elp ee n : Word) : MachineState :=
  (((((((M.setMem (top + 18446744073709551056#64) wp).setMem (top + 18446744073709551064#64) wl).setMem
    (top + 18446744073709551072#64) 64#64).setMem (top + 18446744073709551080#64) elp).setMem
    (top + 18446744073709551088#64) ee).setMem (top + 18446744073709551096#64) 0#64).setMem
    (top + 18446744073709551104#64) n).setMem (top + 18446744073709551112#64) (top + 18446744073709551008#64)

/-- **The zip's iterator meets `E::sum`'s precondition** (`ESumLaneT.SumPreT`): the weights a slice, `eq_lane`'s
    first `n` elements a slice, `n` chunks of `64` within the weights, `eq_z` a vector. -/
theorem zip_ok {env : Env} {M : MachineState} {top wp wl elp ee n : Word}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hw : wl.toNat = 0 ∨ env.Live M wp (16 * wl.toNat) ∧ InWin env wp (16 * wl.toNat) ∧ wp.toNat % 8 = 0)
    (he : n.toNat = 0 ∨ InWin env elp (16 * n.toNat) ∧ elp.toNat % 8 = 0)
    (hn : n.toNat = 0 ∨ 64 * (n.toNat - 1) < wl.toNat) (hez : EzV env top M)
    (hzl : (M.getMem (top + 18446744073709551024#64)).toNat ≠ 0) :
    ∀ r : Reg → Word, r .x2 = top + 18446744073709550896#64 → r .x10 = top + 18446744073709551056#64 →
      Field.ESumLaneT.SumPreT env r (ZipM M top wp wl elp ee n) := by
  intro r h2 h10
  have hlay := env.layout
  have hsp : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hq : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have hz : (top + 18446744073709551008#64).toNat = top.toNat - 608 := by tn
  have hnx : env.next (ZipM M top wp wl elp ee n) = env.next M := by
    simp (disch := first | exact hlim | decide) only [ZipM, next_setMem_frame]
  have hv := vec_slice hez hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
  have hez' : VecT env (ZipM M top wp wl elp ee n) (top + 18446744073709551008#64) 16 :=
    vec_keep3 hez (by rw [hnx]) (by simp (disch := decide) only [ZipM, Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [ZipM, BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [ZipM, BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
  unfold Field.ESumLaneT.SumPreT Field.ESumLaneT.ZipW Field.ESumLaneT.VecW Env.Owned
  rw [h2, h10, hnx]
  simp (disch := decide) only [ZipM, BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
    MachineState.getMem_setMem_eq]
  rw [hq, hsp, hz]
  have h64 : (64#64 : Word).toNat = 64 := rfl
  rw [h64]
  rcases hv with h0 | ⟨hzL, hzW, hzA⟩
  · exact absurd h0 hzl
  have hzlt := hzW.lt
  refine ⟨by omega, Or.inr ⟨by omega, by omega⟩, ⟨Or.inr (by omega), by omega⟩, trivial, ?_, by omega,
    Or.inr ⟨by omega, by omega⟩, ⟨Or.inr (by omega), by omega⟩, ⟨.inl hzL, by omega⟩, .inr ⟨hzW, hzA⟩⟩
  rcases he with he0 | ⟨heW, heA⟩
  · exact .inl he0
  rcases hn with hn0 | hn
  · exact .inl hn0
  rcases hw with hw0 | ⟨hwL, hwW, hwA⟩
  · omega
  have hwlt := hwW.lt
  exact .inr ⟨hn, hwW, hwA, ⟨.inl hwL, by omega⟩, heW, heA⟩

/-- The return's continuation (instruction 433). -/
abbrev RetK (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
    (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10)) →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- `Err` of the second `sumcheck` into the result (instruction 285), to the return. -/
theorem e570 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetK env p i Q ret top rest regs m) :
    ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x8 = 18446744073709551615#64) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 570, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  refine hret _ _ ⟨rfl, base_out3 hB hC hlim, fun h => absurd ?_ h⟩
  rw [tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)]

set_option rv_sym.heap true in
/-- `Err` of `next_scalars(3)` into the result (instruction 289), to the return. -/
theorem e578 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetK env p i Q ret top rest regs m) :
    ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 578, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  refine hret _ _ ⟨rfl, base_out3 hB hC hlim, fun h => absurd ?_ h⟩
  rw [tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)]

/-- The state at `next_scalars(3)` (instruction 230): `G3`'s, the second `sumcheck`'s point `local` (pointer
    `s6`, length `s5 = 11`) a slice. -/
def G4 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 ∧ R .x27 = regs .x15 ∧
    HdrV env M (R .x26) (R .x18) (R .x9) ∧ BufT env M (R .x21) (R .x22) 16 ∧ R .x21 = 11#64 ∧
    R .x8 = 18446744073709551615#64 ∧ BaseM env ret top regs m M ∧ MuV env top M

/-- The state at `next_scalars(3)`'s arguments (instruction 236): `G4`'s with the claim in `s1` and the point's
    length at `sp`. -/
def G4b (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 ∧ R .x9 = regs .x15 ∧
    HdrV env M (R .x26) (R .x18) (M.getMem (top + 18446744073709550896#64)) ∧ BufT env M (R .x21) (R .x22) 16 ∧
    R .x21 = 11#64 ∧ R .x8 = 18446744073709551615#64 ∧ BaseM env ret top regs m M ∧ MuV env top M

/-- The state at `eq_kernel(local[..6])` (instruction 245): `G4b`'s, and `t` (pointer `s11`, length `s8`) a
    slice. -/
def G5 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 ∧ R .x9 = regs .x15 ∧
    HdrV env M (R .x26) (R .x18) (M.getMem (top + 18446744073709550896#64)) ∧ BufT env M (R .x21) (R .x22) 16 ∧
    R .x21 = 11#64 ∧ BufT env M (R .x24) (R .x27) 16 ∧ BaseM env ret top regs m M ∧ MuV env top M

set_option rv_sym.heap true in
/-- The second `sumcheck` (instructions 215 to 224), over the static `&[None; 11]`, then the branch on its tag:
    `Err` (instruction 285) or `local`'s header in `s6`, `s5` (230). -/
theorem p430 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 720 + needS ≤ need)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hret : RetK env p i Q ret top rest regs m)
    (hok : ∀ R M, G4 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 460, ret, top⟩ :: rest, R, M⟩)
    (hst : inWindow (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo) (24 * 11) = true ∧
      (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo).toNat % 8 = 0) :
    ∀ R M, G3 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 430, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h23, h25, h27, hv, hB, hmu⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hsc' := sc_sealed (M1 := M) (n := 11#64) hsc hB.2.1 hB.2.2.1 hB.1.1.2.1 hlim hW.top_le hal
    (.inr ⟨by simpa using hst.1, hst.2⟩)
  have hR := And.intro h2 (And.intro h23 (And.intro h25 h27))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv hmu))
  clear hB hv hmu hst
  rv_symT hp stop [570, 460] with [hL, hlim] using [hsc']
  · unfold CallS; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    obtain ⟨hB, hv, hmu⟩ := hX.down
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_31 hret1_15 (fun a ha => by
      simp only [Transcript.SumcheckT.Out, NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ↓reduceIte, InRange] at ha
      have e : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  · exact e570 env p i L hp hlim hW hC hret _ _ ⟨⟨rfl, rfl, rfl⟩, hB1⟩
  · have hn1 := hret1_14.1
    obtain ⟨hV, hlen⟩ := hret1_30 hc
    have hv' := Transcript.SumcheckT.hdrV_at 18446744073709551056#64 hV
    simp only [BitVec.reduceAdd] at hv'
    simp only [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at hlen
    refine hok _ _ ⟨rfl, rfl, rfl, rfl, ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩,
      Runtime.DropSliceT.BufT.of_le hv'.1 hv'.2.2, hlen, rfl, hB1, ?_⟩
    have hO : OwnedT env M top (regs .x11) := hB.2.2.1
    refine vec_keep_call 656 hmu hn1 (by decide) (by decide) (by decide) (by omega) rd
      (ns_vec_out (T := regs .x11) ?_ ?_ hO hnM hlim (by decide) (.inl (by decide))) <;>
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]

set_option rv_sym.heap true in
/-- The point's length and the claim's value into the frame (instructions 230 to 235). -/
theorem p460 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G4b env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 472, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G4 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 460, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h23, h25, h27, hv, hl, h21, h8, hB, hmu⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  rw [h21] at hl
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 (And.intro h21 h8))))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hl hmu)))
  clear hB hv hl hmu
  rv_symT hp stop [472] with [hlim]
  obtain ⟨hB, hv, hl, hmu⟩ := hX.down
  refine hok _ _ ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩
  rotate_left 2
  · exact base_slot' (base_slot' (base_slot' hB hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn))
      hC.tO hlim hnx (by tn) (by tn)
  rotate_left
  · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    exact ⟨hv.1.mono (by simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _),
      hv.2.1, hv.2.2⟩
  · refine hl.mono ?_
    simp (disch := first | exact hlim | decide) only [next_setMem_frame]
    exact le_refl _
  · exact vec_keep3 hmu (by simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _)
      (by simp (disch := decide) only [Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])

set_option rv_sym.heap true in
/-- `t = next_scalars(3)` into the frame (`sp + 0xa0`, instruction 240), then the branch on its tag: `Err`
    (instruction 289) or `t`'s header in `s11`, `s8` (245). -/
theorem p472 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 720 + needN ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hret : RetK env p i Q ret top rest regs m)
    (hok : ∀ R M, G5 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 490, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G4b env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 472, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h23, h25, h9, hv, hl, h21, h8, hB, hmu⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  rw [h21] at hl
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h9 (And.intro h21 h8))))
  rv_introT hR
  have hX := PLift.up (And.intro hv (And.intro hl hmu))
  clear hv hl hmu
  rv_symT hp stop [578, 490] with [hL, hlim] using [hns]
  · exact hB.2.1.1.2.2.2
  all_goals
    obtain ⟨hv, hl, hmu⟩ := hX.down
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_31 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultVecE.byteSize] at ha
      have e : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  · exact e578 env p i L hp hlim hW hC hret _ _ ⟨⟨rfl, rfl⟩, hB1⟩
  · have hn1 := hret1_14.1
    have hv' := Transcript.SumcheckT.hdrV_at 18446744073709551056#64 (hret1_30 hc)
    simp only [BitVec.reduceAdd] at hv'
    have hO : OwnedT env M top (regs .x11) := hB.2.2.1
    have hsp : MachineState.getMem m1 (top + 18446744073709550896#64) =
        M.getMem (top + 18446744073709550896#64) := by
      refine rd _ (by tn) (ns_frame_out (T := regs .x11) ?_ ?_ hO hnM hlim (by tn) (by tn) (.inl (by tn))) <;>
        simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    refine hok _ _ ⟨rfl, rfl, rfl, rfl, ?_, hl.mono hn1, rfl, Runtime.DropSliceT.BufT.of_le hv'.1 hv'.2.2, hB1,
      ?_⟩
    · rw [hsp]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
    · refine vec_keep_call 656 hmu hn1 (by decide) (by decide) (by decide) (by omega) rd
        (ns_vec_out (T := regs .x11) ?_ ?_ hO hnM hlim (by decide) (.inl (by decide))) <;>
        simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]

/-- The state after `eq_z` (instruction 252): `G5`'s and `EzV`. -/
def G5b (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G5 env ret top regs m R M ∧ EzV env top M ∧ (M.getMem (top + 18446744073709551024#64)).toNat = 64

/-- The state after `eq_lane` (instruction 257): `G5b`'s and `ElV`. -/
def G5c (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G5 env ret top regs m R M ∧ (EzV env top M ∧ (M.getMem (top + 18446744073709551024#64)).toNat = 64) ∧
    ElV env top M

set_option rv_sym.heap true in
/-- `eq_z = eq_kernel(local[..6])` into `sp + 0x70` (instructions 245 to 251). -/
theorem p490 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK : Nat} (hnK : 720 + needK ≤ need)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G5b env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 504, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 490, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h23, h25, h9, hv, hl, h21, ht, hB, hmu⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  rw [h21] at hl
  have hsl := (local_slices hl hnM).1
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h9 h21)))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hl (And.intro ht hmu))))
  clear hB hv hl ht hmu
  rv_symT hp stop [504] with [hL, hlim] using [hek]
  obtain ⟨hB, hv, hl, ht, hmu⟩ := hX.down
  have hO : OwnedT env M top (regs .x11) := hB.2.2.1
  have hn1 := hret1_14.1
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_24 hret1_15
    (fun a ha => .inl (sret_frame (c := 18446744073709551008#64) (s := 608) (by rv_reg) (by decide) (by decide)
      (by decide) (by omega) ha)) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (sret_frame
      (c := 18446744073709551008#64) (s := 608) (by rv_reg) (by decide) (by decide) (by decide) (by omega) ha))
  have hsp : MachineState.getMem m1 (top + 18446744073709550896#64) =
      M.getMem (top + 18446744073709550896#64) :=
    rd _ (by tn) (sret_vec_out (top := top) (c := 18446744073709551008#64) (s := 608) (o := 720) (by rv_reg)
      (by decide) (by decide) (by omega) (le_refl _) (.inr (by decide)) _ (by tn) (by tn))
  refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, ?_, hl.mono hn1, rfl, ht.mono hn1, hB1, ?_⟩, ?_, ?_⟩
  · rw [hsp]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep_call 656 hmu hn1 (by decide) (by decide) (by decide) (by omega) rd
      (sret_vec_out (c := 18446744073709551008#64) (s := 608) (by rv_reg) (by decide) (by decide) (by omega)
        (by decide) (.inr (by decide)))
  · exact ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  · have h22 := hret1_22
    simp only [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at h22
    rw [h22]; decide


set_option rv_sym.heap true in
/-- `eq_lane = eq_kernel(local[6..])` into `sp + 0x88` (instructions 252 to 256). -/
theorem p504 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK : Nat} (hnK : 720 + needK ≤ need)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G5c env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5b env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 504, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h9, hv, hl, h21, ht, hB, hmu⟩, hez, hzl⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  rw [h21] at hl
  have hsl := (local_slices hl hnM).2
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h9 h21)))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hl (And.intro ht (And.intro hmu (And.intro hez hzl))))))
  clear hB hv hl ht hmu hez hzl
  rv_symT hp stop [514] with [hL, hlim] using [hek]
  obtain ⟨hB, hv, hl, ht, hmu, hez, hzl⟩ := hX.down
  have hO : OwnedT env M top (regs .x11) := hB.2.2.1
  have hn1 := hret1_14.1
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_24 hret1_15
    (fun a ha => .inl (sret_frame (c := 18446744073709551032#64) (s := 584) (by rv_reg) (by decide) (by decide)
      (by decide) (by omega) ha)) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (sret_frame
      (c := 18446744073709551032#64) (s := 584) (by rv_reg) (by decide) (by decide) (by decide) (by omega) ha))
  have hsp : MachineState.getMem m1 (top + 18446744073709550896#64) =
      M.getMem (top + 18446744073709550896#64) :=
    rd _ (by tn) (sret_vec_out (top := top) (c := 18446744073709551032#64) (s := 584) (o := 720) (by rv_reg)
      (by decide) (by decide) (by omega) (le_refl _) (.inr (by decide)) _ (by tn) (by tn))
  refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, ?_, hl.mono hn1, rfl, ht.mono hn1, hB1, ?_⟩, ?_, ?_⟩
  · rw [hsp]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep_call 656 hmu hn1 (by decide) (by decide) (by decide) (by omega) rd
      (sret_vec_out (c := 18446744073709551032#64) (s := 584) (by rv_reg) (by decide) (by decide) (by omega)
        (by decide) (.inr (by decide)))
  · refine ⟨vec_keep_call 608 hez hn1 (by decide) (by decide) (by decide) (by omega) rd
      (sret_vec_out (c := 18446744073709551032#64) (s := 584) (by rv_reg) (by decide) (by decide) (by omega)
        (by decide) (.inr (by decide))), ?_⟩
    rw [rd _ (by tn) (sret_vec_out (top := top) (c := 18446744073709551032#64) (s := 584) (o := 608) (by rv_reg)
      (by decide) (by decide) (by omega) (by decide) (.inr (by decide)) _ (by tn) (by tn))]
    exact hzl
  · exact ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩


/-- The state at the weights' pointer's load (instruction 262): `G5c`'s, `eq_lane`'s length and pointer in `a5`,
    `a1`, the weights' length in `a2`. -/
def G5d (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G5c env ret top regs m R M ∧ R .x15 = M.getMem (top + 18446744073709551048#64) ∧
    R .x11 = M.getMem (top + 18446744073709551040#64) ∧ R .x12 = M.getMem (regs .x15 + 64#64)

set_option rv_sym.heap true in
/-- `transcript.checked()` (instruction 257): to the grind (348), or `eq_lane`'s header and the weights' length
    loaded (262). -/
theorem p514 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hun : ∀ R M, G6 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, G5d env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 524, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5c env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h9, hv, hl, h21, ht, hB, hmu⟩, ⟨hez, hzl⟩, hel⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwT := hB.2.1.2.1
  have hlT := hwT.lt
  have hd40 := claim_dw hC hW (c := 64#64) (by decide) (by decide)
  have hR := And.intro h2 (And.intro h23 (And.intro h25 h9))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hl (And.intro ht (And.intro hmu (And.intro hez hel))))))
  clear hB hv hl ht hmu hez hel
  rv_symT hp stop [696, 524] with [hlim]
  all_goals obtain ⟨hB, hv, hl, ht, hmu, hez, hel⟩ := hX.down
  · exact hun _ _ ⟨rfl, rfl, rfl, ht, hv, hB, hmu, hez, hel⟩
  · exact hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, hv, hl, h21, ht, hB, hmu⟩, ⟨hez, hzl⟩, hel⟩, rfl, rfl, rfl⟩

/-- The zip's length `n` as the code chooses it: `0` without weights, else `min(ceil(len / 64), eq_lane.len)`. -/
theorem n_ok {wl el n : Word} (h : (wl = 0#64 ∧ n = 0#64) ∨
    (n = wl >>> 6 + BinOp.ult.eval 0#64 (wl &&& 63#64) ∧ n < el) ∨
    (¬ (wl >>> 6 + BinOp.ult.eval 0#64 (wl &&& 63#64)) < el ∧ n = el)) :
    n.toNat ≤ el.toNat ∧ (n.toNat = 0 ∨ 64 * (n.toNat - 1) < wl.toNat) := by
  have hc := ceil64 wl
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h2; exact ⟨by simp, .inl rfl⟩
  · rw [BitVec.lt_def] at h2
    rw [← h1] at hc
    exact ⟨by omega, by omega⟩
  · rw [BitVec.lt_def] at h1
    subst h2
    exact ⟨le_refl _, by omega⟩

/-- `E::sum`'s precondition over the zip at `sp + 0xa0` in the memory `M`. -/
def ZipOk (env : Env) (top : Word) (M : MachineState) : Prop :=
  ∀ r : Reg → Word, r .x2 = top + 18446744073709550896#64 → r .x10 = top + 18446744073709551056#64 →
    Field.ESumLaneT.SumPreT env r M

/-- What the call of `E::sum` over the chunks keeps of memory: `t` (`t0`, `t1`), the point (`p0`, `p1`, its
    length at `sp`), `BaseM`, `MuV`, `EzV`, `ElV`, and `ZipOk`. -/
def MemZ (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t0 t1 p0 p1 : Word)
    (M : MachineState) : Prop :=
  BufT env M t0 t1 16 ∧ HdrV env M p0 p1 (M.getMem (top + 18446744073709550896#64)) ∧
    BaseM env ret top regs m M ∧ MuV env top M ∧ EzV env top M ∧ ElV env top M ∧ ZipOk env top M

/-- The state at `E::sum` over the chunks (instruction 308): the stack pointer, the zip at `sp + 0xa0`, the result
    in `s0`, the transcript in `s1`, `MemZ`. -/
def G5z (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x10 = top + 18446744073709551056#64 ∧ R .x8 = regs .x10 ∧
    R .x9 = regs .x11 ∧ MemZ env ret top regs m (R .x24) (R .x27) (R .x26) (R .x18) M

/-- **`MemZ` after the zip's stores**, from the state at instruction 262. -/
theorem memZ {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {t0 t1 p0 p1 wl elp el n : Word}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (hB : BaseM env ret top regs m M)
    (ht : BufT env M t0 t1 16) (hv : HdrV env M p0 p1 (M.getMem (top + 18446744073709550896#64)))
    (hmu : MuV env top M) (hez : EzV env top M) (hzl : (M.getMem (top + 18446744073709551024#64)).toNat = 64)
    (hel : ElV env top M) (h15 : el = M.getMem (top + 18446744073709551048#64))
    (h11 : elp = M.getMem (top + 18446744073709551040#64)) (h12 : wl = M.getMem (regs .x15 + 64#64))
    (hn : n.toNat ≤ el.toNat ∧ (n.toNat = 0 ∨ 64 * (n.toNat - 1) < wl.toNat)) :
    MemZ env ret top regs m t0 t1 p0 p1 (ZipM M top (M.getMem (regs .x15 + 56#64)) wl elp (elp + el <<< 4) n) := by
  have hnM := hB.1.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hB.1.1.1 hnM
  have hN : env.next (ZipM M top (M.getMem (regs .x15 + 56#64)) wl elp (elp + el <<< 4) n) = env.next M := by
    simp (disch := first | exact hlim | decide) only [ZipM, next_setMem_frame]
  have hN' : (env.next M).toNat ≤
      (env.next (ZipM M top (M.getMem (regs .x15 + 56#64)) wl elp (elp + el <<< 4) n)).toNat := by rw [hN]
  have hCl := claim_keep hB hC (by omega)
  have hws := vec_slice hCl.2.2.2.2 hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hws
  rw [← h12] at hws
  have hes := vec_slice hel hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hes
  rw [← h15, ← h11] at hes
  have he : n.toNat = 0 ∨ InWin env elp (16 * n.toNat) ∧ elp.toNat % 8 = 0 := by
    rcases Nat.eq_zero_or_pos n.toNat with h0 | hpos
    · exact .inl h0
    rcases hes with h0 | ⟨-, hw, ha⟩
    · omega
    · exact .inr ⟨hw.sub (Nat.le_refl _) (by omega), ha⟩
  refine ⟨ht.mono hN', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (ZipM M top (M.getMem (regs .x15 + 56#64)) wl elp (elp + el <<< 4) n).getMem
        (top + 18446744073709550896#64) = M.getMem (top + 18446744073709550896#64) := by
      simp (disch := decide) only [ZipM, Transcript.getMem_setMem_off]
    rw [e]; exact ⟨hv.1.mono hN', hv.2.1, hv.2.2⟩
  · exact base_slot' (base_slot' (base_slot' (base_slot' (base_slot' (base_slot' (base_slot' (base_slot' hB hC.tO
      hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx
      (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn)
      (by tn)) hC.tO hlim hnx (by tn) (by tn)
  · exact vec_keep3 hmu hN' (by simp (disch := decide) only [ZipM, Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [ZipM, BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [ZipM, BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
  · exact vec_keep3 hez hN' (by simp (disch := decide) only [ZipM, Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [ZipM, BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [ZipM, BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
  · exact vec_keep3 hel hN' (by simp (disch := decide) only [ZipM, Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [ZipM, BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [ZipM, BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
  · exact zip_ok hlim htop hal hnM (by rcases hws with h | ⟨h1, h2, h3⟩; exacts [.inl h, .inr ⟨h1, h2, h3⟩]) he
      hn.2 hez (by omega)


set_option rv_sym.heap true in
/-- The zip's arguments into `sp + 0xa0` (instructions 262 to 307). -/
theorem p524 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G5z env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 616, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5d env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 524, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨⟨h2, h23, h25, h9, hv, hl, -, ht, hB, hmu⟩, ⟨hez, hzl⟩, hel⟩, h15, h11, h12⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hd38 := claim_dw hC hW (c := 56#64) (by decide) (by decide)
  have hR := And.intro h2 (And.intro h23 (And.intro h25 h9))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro ht (And.intro hmu (And.intro hez (And.intro hzl
    hel))))))
  clear hB hv hl ht hmu hez hel hzl
  rv_symT hp stop [616] with [hlim]
  all_goals obtain ⟨hB, hv, ht, hmu, hez, hzl, hel⟩ := hX.down
  · exact hok _ _ ⟨rfl, rfl, rfl, rfl, memZ hC hlim hW.top_le hal hB ht hv hmu hez hzl hel h15 h11 h12
      (n_ok (.inl ⟨hc, rfl⟩))⟩
  · exact hok _ _ ⟨rfl, rfl, rfl, rfl, memZ hC hlim hW.top_le hal hB ht hv hmu hez hzl hel h15 h11 h12
      (n_ok (.inr (.inl ⟨rfl, hc⟩)))⟩
  · exact hok _ _ ⟨rfl, rfl, rfl, rfl, memZ hC hlim hW.top_le hal hB ht hv hmu hez hzl hel h15 h11 h12
      (n_ok (.inr (.inr ⟨BitVec.not_lt.2 hc, rfl⟩)))⟩

/-- `E::sum` over the chunks' call, sealed: the stack pointer, the zip, the memory. -/
@[irreducible] def CallZ (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550896#64 ∧ r .x10 = top + 18446744073709551056#64 ∧ M' = M1

/-- **`E::sum` over the chunks' contract at its call**, sealed, from `ZipOk`. -/
theorem zip_sealed {env : Env} {p : Lprog (Op Reg) Reg} {j needZ : Nat} {top : Word} {M1 : MachineState}
    (hsl : Field.ESumLaneT.SumSafeT env p j needZ) (hz : ZipOk env top M1) :
    HoldsT env p j needZ (CallZ top M1) (fun _ _ _ _ => True) (Stop := AbortStop) := by
  refine Isa.TContract.mono hsl (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
  unfold CallZ at hcp
  obtain ⟨e2, e10, eM⟩ := hcp
  subst eM
  exact hz r e2 e10

/-- The state after `E::sum` over the chunks and between `t`'s products (instructions 310, 319, 333): the stack
    pointer, the result in `s0`, the transcript in `s1`, `t` a slice, the point, `BaseM`, `MuV`, `EzV`, `ElV`. -/
def G7 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
    BufT env M (R .x24) (R .x27) 16 ∧ HdrV env M (R .x26) (R .x18) (M.getMem (top + 18446744073709550896#64)) ∧
    BaseM env ret top regs m M ∧ MuV env top M ∧ EzV env top M ∧ ElV env top M

set_option rv_sym.heap true in
/-- `E::sum` over the chunks (instructions 308, 309). -/
theorem p616 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needZ : Nat} (hnZ : 720 + needZ ≤ need)
    (hsl : Field.ESumLaneT.SumSafeT env p L.sumMapZipChunksEIterEVerifyLayerClosure3.idx needZ)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G7 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 620, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5z env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 616, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h10, h8, h9, ht, hv, hB, hmu, hez, hel, hz⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hsl' := zip_sealed hsl hz
  have hR := And.intro h2 (And.intro h10 (And.intro h8 h9))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro ht (And.intro hmu (And.intro hez hel)))))
  clear hB hv ht hmu hez hel hz hsl
  rv_symT hp stop [620] with [hL, hlim] using [hsl']
  · unfold CallZ; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hB, hv, ht, hmu, hez, hel⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_16 hret1_15 keep1_1 keep1_2
  have hn1 := hret1_14.1
  refine hok _ _ ⟨rfl, rfl, rfl, ht.mono hn1, ?_, hB1, ?_, ?_, ?_⟩
  · rw [rd _ (by tn)]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep3 hmu hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hez hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hel hn1 (by kp) (by kp) (by kp)

/-- A doubleword `c` bytes into a slice of `l` elements, `c + 8 ≤ 16 l`, is in a window and aligned. -/
theorem slice_dw {env : Env} {M m' : MachineState} {top q l c : Word} (hb : BufT env M l q 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hW : Windows env top m') (ho : c.toNat + 8 ≤ 16 * l.toNat)
    (ho8 : c.toNat % 8 = 0) : inWindow (q + c) 8 = true ∧ (q + c).toNat % 8 = 0 := by
  rcases buf_win hb hnx with h0 | ⟨-, hw, ha⟩
  · omega
  · have hlt := hw.lt
    exact hw.dword hW ha (by rw [BitVec.toNat_add]; omega) ho ho8

/-- `t`'s length nonzero (instruction 311). -/
def G7a (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G7 env ret top regs m R M ∧ R .x24 ≠ 0#64

/-- `t`'s length at least `3` (instruction 325). -/
def G7b (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G7 env ret top regs m R M ∧ 3 ≤ (R .x24).toNat

set_option rv_sym.heap true in
/-- `t[0]`'s bounds check (instruction 310). -/
theorem p620 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hok : ∀ R M, G7a env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 622, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 620, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hG
  obtain ⟨h2, -, -, -, -, hB, -⟩ := id hG
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  rv_introT h2
  have hX := PLift.up hG
  clear hG hB
  rv_symT hp stop [622] with [hL, hlim] using [hpb]
  obtain ⟨-, h8, h9, ht, hv, hB, hmu, hez, hel⟩ := hX.down
  exact hok _ _ ⟨⟨rfl, h8, h9, ht, hv, hB, hmu, hez, hel⟩, hc⟩

set_option rv_sym.heap true in
/-- `t[1]`'s and `t[2]`'s bounds checks (instructions 319 to 324). -/
theorem p638 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hok : ∀ R M, G7b env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7a env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 638, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, h0⟩
  obtain ⟨h2, -, -, -, -, hB, -⟩ := id hG
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  rv_introT h2
  have hX := PLift.up hG
  clear hG hB
  rv_symT hp stop [650] with [hL, hlim] using [hpb]
  rw [BitVec.lt_def] at hc
  have h3 : 3 ≤ (R .x24).toNat := by simp only [show (2#64 : Word).toNat = 2 from rfl] at hc; omega
  obtain ⟨-, h8, h9, ht, hv, hB, hmu, hez, hel⟩ := hX.down
  exact hok _ _ ⟨⟨rfl, h8, h9, ht, hv, hB, hmu, hez, hel⟩, h3⟩

set_option rv_sym.heap true in
/-- `t[0]` times `kappa` (instructions 311 to 318). -/
theorem p622 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM' : 720 + needM ≤ need) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G7a env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 638, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7a env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 622, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, h0⟩
  obtain ⟨h2, h8, h9, ht, hv, hB, hmu, hez, hel⟩ := hG
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hl1 : 1 ≤ (R .x24).toNat := by
    rcases Nat.eq_zero_or_pos (R .x24).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
    · exact h
  have d0 := slice_dw (c := 0#64) ht hnM hW (by simp; omega) (by decide)
  have d8 := slice_dw (c := 8#64) ht hnM hW (by simp; omega) (by decide)
  rw [BitVec.add_zero] at d0
  obtain ⟨d0w, d0a⟩ := d0
  obtain ⟨d8w, d8a⟩ := d8
  have hR := And.intro h2 (And.intro h8 h9)
  rv_introT hR
  have hX := PLift.up (And.intro ht (And.intro hv (And.intro hB (And.intro hmu (And.intro hez hel)))))
  clear ht hv hB hmu hez hel
  rv_symT hp stop [638] with [hL, hlim] using [hmul]
  · exact d0w
  · exact d8w
  obtain ⟨ht, hv, hB, hmu, hez, hel⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  have hn1 := hret1_14.1
  refine hok _ _ ⟨⟨rfl, rfl, rfl, ht.mono hn1, ?_, hB1, ?_, ?_, ?_⟩, h0⟩
  · rw [rd _ (by tn)]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep3 hmu hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hez hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hel hn1 (by kp) (by kp) (by kp)

set_option rv_sym.heap true in
/-- `(kappa + t[1]) * t[2]` (instructions 325 to 332). -/
theorem p650 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM' : 720 + needM ≤ need) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G7 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 666, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7b env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, h0⟩
  obtain ⟨h2, h8, h9, ht, hv, hB, hmu, hez, hel⟩ := hG
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  obtain ⟨d1w, d1a⟩ := slice_dw (c := 16#64) ht hnM hW (by simp; omega) (by decide)
  obtain ⟨d2w, d2a⟩ := slice_dw (c := 24#64) ht hnM hW (by simp; omega) (by decide)
  obtain ⟨d3w, d3a⟩ := slice_dw (c := 32#64) ht hnM hW (by simp; omega) (by decide)
  obtain ⟨d4w, d4a⟩ := slice_dw (c := 40#64) ht hnM hW (by simp; omega) (by decide)
  have hR := And.intro h2 (And.intro h8 h9)
  rv_introT hR
  have hX := PLift.up (And.intro ht (And.intro hv (And.intro hB (And.intro hmu (And.intro hez hel)))))
  clear ht hv hB hmu hez hel
  rv_symT hp stop [666] with [hL, hlim] using [hmul]
  all_goals try first | exact d1w | exact d2w | exact d3w | exact d4w
  obtain ⟨ht, hv, hB, hmu, hez, hel⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  have hn1 := hret1_14.1
  refine hok _ _ ⟨rfl, rfl, rfl, ht.mono hn1, ?_, hB1, ?_, ?_, ?_⟩
  · rw [rd _ (by tn)]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep3 hmu hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hez hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hel hn1 (by kp) (by kp) (by kp)

set_option rv_sym.heap true in
/-- The layer check's `Err` (instructions 428, 429): its code at `S + 8`, the tag, to the return. -/
theorem e856 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetK env p i Q ret top rest regs m) :
    ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x8 = regs .x10 ∧ R .x13 = 8#64) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  obtain ⟨b1, -⟩ := base_out (x := regs .x10 + 8#64) (v := R .x11) hB hC hlim
    (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  obtain ⟨b2, -⟩ := base_out (x := regs .x10) (v := 18446744073709551615#64) b1 hC hlim (le_refl _) (by omega)
  exact hret _ _ ⟨rfl, b2, fun h => absurd MachineState.getMem_setMem_eq h⟩

set_option rv_sym.heap true in
/-- The layer check's second `Err` (instruction 429), to the return. -/
theorem e858 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetK env p i Q ret top rest regs m) :
    ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x13 = 8#64) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 858, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  obtain ⟨b1, -⟩ := base_out (x := regs .x10 + 8#64) (v := R .x11) hB hC hlim
    (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  obtain ⟨b2, -⟩ := base_out (x := regs .x10) (v := 18446744073709551615#64) b1 hC hlim (le_refl _) (by omega)
  exact hret _ _ ⟨rfl, b2, fun h => absurd MachineState.getMem_setMem_eq h⟩

set_option rv_sym.heap true in
/-- The last product and the layer check (instructions 333 to 347): `Err` (428, 429) or the grind (348). -/
theorem p666 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM' : 720 + needM ≤ need) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hret : RetK env p i Q ret top rest regs m)
    (hok : ∀ R M, G6 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 666, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h9, ht, hv, hB, hmu, hez, hel⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hR := And.intro h2 (And.intro h8 h9)
  rv_introT hR
  have hX := PLift.up (And.intro ht (And.intro hv (And.intro hB (And.intro hmu (And.intro hez hel)))))
  clear ht hv hB hmu hez hel
  rv_symT hp stop [856, 858, 696] with [hL, hlim] using [hmul]
  all_goals obtain ⟨ht, hv, hB, hmu, hez, hel⟩ := hX.down
  all_goals obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  · exact e856 env p i L hp hlim hW hC hret _ _ ⟨⟨rfl, rfl, rfl⟩, hB1⟩
  · exact e858 env p i L hp hlim hW hC hret _ _ ⟨⟨rfl, rfl, rfl⟩, hB1⟩
  · have hn1 := hret1_14.1
    refine hok _ _ ⟨rfl, rfl, rfl, ht.mono hn1, ?_, hB1, ?_, ?_, ?_⟩
    · rw [rd _ (by tn)]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
    · exact vec_keep3 hmu hn1 (by kp) (by kp) (by kp)
    · exact vec_keep3 hez hn1 (by kp) (by kp) (by kp)
    · exact vec_keep3 hel hn1 (by kp) (by kp) (by kp)

/-- **From the second `sumcheck` to the second grind** (instructions 215 to 348), the parts composed. -/
theorem partsC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needN needK needZ needM needP : Nat} (hnS : 720 + needS ≤ need)
    (hnN : 720 + needN ≤ need) (hnK : 720 + needK ≤ need) (hnZ : 720 + needZ ≤ need) (hnM : 720 + needM ≤ need)
    (hnP : 720 + needP ≤ need)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needS)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needK)
    (hsl : Field.ESumLaneT.SumSafeT env p L.sumMapZipChunksEIterEVerifyLayerClosure3.idx needZ)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hst : inWindow (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo) (24 * 11) = true ∧
      (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo).toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hret : RetK env p i Q ret top rest regs m)
    (hG6 : ∀ R M, G6 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G3 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 430, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have h666 := p666 env p i L hp hL hnM hmul hstk hal hW hC hret hG6
  have h650 := p650 env p i L hp hL hnM hmul hstk hal hW hC h666
  have h638 := p638 env p i L hp hL hnP hpb hstop hstk hal hW h650
  have h622 := p622 env p i L hp hL hnM hmul hstk hal hW hC h638
  have h620 := p620 env p i L hp hL hnP hpb hstop hstk hal hW h622
  have h616 := p616 env p i L hp hL hnZ hsl hstop hstk hal hW hC h620
  have h524 := p524 env p i L hp hlim hal hW hC h616
  have h514 := p514 env p i L hp hlim hal hW hC hG6 h524
  have h504 := p504 env p i L hp hL hnK hek hstop hstk hal hW hC h514
  have h490 := p490 env p i L hp hL hnK hek hstop hstk hal hW hC h504
  have h472 := p472 env p i L hp hL hnN hns hstop hstk hal hW hC hret h490
  have h460 := p460 env p i L hp hlim hal hW hC h472
  exact p430 env p i L hp hL hnS hsc hstop hstk hal hW hC hret h460 hst

end Rv64mc.Proof.Keccak.VerifyLayerT
