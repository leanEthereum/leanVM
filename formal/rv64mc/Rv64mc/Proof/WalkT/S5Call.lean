/-
  Rv64mc.Proof.WalkT.S5Call

  `St5` across the calls of `walk`'s part `S5` that leave the transcript alone: a callee from `walk`'s stack pointer
  writing only words of the frame above the transcript (`St5.callK`), and a grow of the column claims' header at
  `sp + 0x3c8` (`St5.grow`: the claims copied into the new buffer, fresh above the first state's `NEXT`). `push`
  extends `ClaimsV` by a claim stored at its length.

  ## Main results

  * `St5.callK`, `St5.grow`, `push`
-/

import Rv64mc.Proof.WalkT.S5Defs
import Rv64mc.Proof.Layout.ExtendTrustedT
import Rv64mc.Proof.Layout.CloneFormsT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`St5` across a call** from `walk`'s stack pointer writing at most `out'`, words of the frame above the
    transcript and below the saved slots, apart from `W5`. -/
theorem St5.callK {Ms : MachineState} {c0 q0 c q l : Word} {out' : Word → Prop}
    (h : St5 env ret top regs m Ms c0 q0 M c q l) (hC : Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hf : env.Frame (sp top) out' M X) (hc : X.code = M.code)
    (hs : env.Static X) (hout : ∀ a, out' a → top.toNat - 752 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)
    (hw : ∀ b, W5 top b → ¬ out' b) :
    St5 env ret top regs m Ms c0 q0 X c q l ∧
      (∀ a : Word, top.toNat - 1264 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a) ∧
      ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a := by
  have hlay := env.layout
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := h.base.1.1.2.1
  have hk : ∀ a : Word, sp top ≤ a → ¬ out' a → X.getMem a = M.getMem a := fun a h1 h2 =>
    hf.getMem_above (by rw [hsp]; omega) (BitVec.le_def.1 h1) h2
  have kt : ∀ k, k ≤ 328 → X.getMem (tr top + BitVec.ofNat 64 k) = M.getMem (tr top + BitVec.ofNat 64 k) :=
    fun k hk' => by
      have e : (tr top + BitVec.ofNat 64 k).toNat = top.toNat - 1112 + k := by rw [toNat_add_ofNat (by omega)]; omega
      exact hk _ (Tactic.le_of_toNat (by rw [hsp]; omega)) fun ho => by have := hout _ ho; omega
  have hP1 := hC.pO.1
  have hP2 := hC.pO.2
  simp only [Layouts.Proof.byteSize] at hP1 hP2
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := h.base.1.1.1
  have kp : ∀ k, k < 48 → X.getMem (regs .x13 + BitVec.ofNat 64 k) = M.getMem (regs .x13 + BitVec.ofNat 64 k) :=
    fun k hk' => by
      have e : (regs .x13 + BitVec.ofNat 64 k).toNat = (regs .x13).toNat + k := toNat_add_ofNat (by omega)
      rcases hP1 with h1 | h1
      · exact hf.getMem_below_next hnM (by omega) fun ho => by have := hout _ ho; omega
      · exact hk _ (Tactic.le_of_toNat (by omega)) fun ho => by have := hout _ ho; omega
  have h328 := h.base.2.2.2
  have hT : TranscriptAtT env X (tr top) := by
    refine h.base.2.1.of_get (by simpa using kt 0 (by omega)) (kt 320 (by omega)) (kt 328 (by omega)) ?_ ?_
    · rw [h328]; exact kp 8 (by omega)
    · rw [h328]; exact kp 16 (by omega)
  have hP : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64) := kt 328 (by omega)
  have hout' : ∀ a, out' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a ha =>
    ⟨(Nat.sub_le_sub_left (by decide) _).trans (hout a ha).1, (hout a ha).2⟩
  exact h.call hC hH hlim hf hc hs hout' hk hT hP hw

/-- **`St5` across a grow** of the column claims' header at `sp + 0x3c8` (writing at most its two words): the claims,
    copied into the new buffer of capacity `c'` (at least the length) at `q'`, fresh. -/
theorem St5.grow {Ms : MachineState} {c0 q0 c q l c' q' : Word} {out' : Word → Prop}
    (h : St5 env ret top regs m Ms c0 q0 M c q l) (hC : Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hf : env.Frame (sp top) out' M X) (hc : X.code = M.code)
    (hs : env.Static X) (hout : ∀ a, out' a → a.toNat = top.toNat - 296 ∨ a.toNat = top.toNat - 288)
    (hl : l.toNat ≤ c'.toNat) (hfr : env.Fresh M X q' (c'.toNat * 48))
    (hby : ∀ k, k < c.toNat * 48 → X.getByte (q' + BitVec.ofNat 64 k) = M.getByte (q + BitVec.ofNat 64 k))
    (hb : BufT env X c' q' 48) (h63 : c'.toNat * 48 < 2 ^ 63) :
    St5 env ret top regs m Ms c0 q0 X c' q' l ∧
      ∀ a : Word, top.toNat - 1264 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := by
  have hlay := env.layout
  obtain ⟨hS, rd, -⟩ := h.callK hC hH hlim hf hc hs (fun a ha => by rcases hout a ha with e | e <;> omega)
    fun b hb ho => by unfold W5 at hb; rcases hout b ho with e | e <;> omega
  have hnX := (env.next X).isLt
  have hnxX : (env.next X).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  have hq1 : (env.next Ms).toNat ≤ q'.toNat := by have := h.rel.1; have := hfr.1; omega
  have hq2 : (env.next m).toNat ≤ q'.toNat := by have := h.base.1.1.1; have := hfr.1; omega
  refine ⟨⟨hS.base, hS.rel, ⟨hb, hl, by omega, fun j hj => ?_⟩, .inr (.inr hq1), .inr hq2⟩, rd⟩
  obtain ⟨cb, cl, cc, ce⟩ := h.cl
  rcases cb with c00 | ⟨q1, q2, q3⟩
  · omega
  rcases hb with c00 | ⟨r1, r2, r3⟩
  · omega
  unfold Env.Live at q2 r2
  have hnM := (env.next M).isLt
  have w : ∀ o, o + 8 ≤ 48 → o % 8 = 0 →
      X.getMem (q' + BitVec.ofNat 64 (48 * j + o)) = M.getMem (q + BitVec.ofNat 64 (48 * j + o)) := fun o ho ho8 =>
    Layout.ExtendTrustedT.word_of_grown (C := c.toNat) (fun k hk => hby k (by omega)) q3 r3 (by omega)
      (by omega) (by omega) (by omega)
  have ea : ∀ (x : Word) (o : Nat),
      x + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o = x + BitVec.ofNat 64 (48 * j + o) := fun x o => by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have e0 : (q' + BitVec.ofNat 64 (48 * j)).toNat = q'.toNat + 48 * j := toNat_add_ofNat (by omega)
  refine Layout.CloneFormsT.vecT_copy (ce j hj) (.inl ⟨by omega, by omega⟩) (by omega) hf.1 ?_ ?_ ?_
  · simpa using w 0 (by omega) rfl
  · rw [ea, ea]; exact w 8 (by omega) rfl
  · rw [ea, ea]; exact w 16 (by omega) rfl

/-- **A claim pushed**: the claims `ClaimsV` with length `l` below the capacity, and a `Vec<E>` at element `l`, are
    `ClaimsV` with length `l + 1`. -/
theorem push {c q l : Word} (h : ClaimsV env M c q l) (hl : l.toNat < c.toNat)
    (hv : VecT env M (q + BitVec.ofNat 64 (48 * l.toNat)) 16) : ClaimsV env M c q (l + 1#64) := by
  obtain ⟨cb, cl, cc, ce⟩ := h
  have e : (l + 1#64).toNat = l.toNat + 1 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨cb, by omega, cc, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j l.toNat with h1 | h1
  · exact ce j h1
  · obtain rfl : j = l.toNat := by omega
    exact hv

end Rv64mc.Proof.WalkT
