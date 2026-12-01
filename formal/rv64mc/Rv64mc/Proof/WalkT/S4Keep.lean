/-
  Rv64mc.Proof.WalkT.S4Keep

  What keeps the objects the cuts from `I252` to `I661` name, across the calls and stores of the parts `S4` to `S7`:
  `BaseM` and the proof's openings across a call whose `out` lies in `walk`'s frame below the saved slots
  (`base_call_b`) and across a store into the frame apart from the transcript (`base_st_b`); the `Layout`
  (`layS_keep_b`), the words `W3` names (`w3_keep_b`), the column claims (`claimsV_keep_b`) by a memory agreeing below
  `NEXT` and on the frame words they read, `NEXT` no lower.

  ## Main results

  * `openings_keep_b` (`VerifyWhirT.openings_keep`'s copy), `busForms_keep_b`, `claimsV_keep_b`, `w3_keep_b`,
    `layS_keep_b`, `base_call_b`, `base_st_b`
-/

import Rv64mc.Proof.WalkT.Keep

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt vecT_keep)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT VecFormT.keep_below)
open Rv64mc.Proof.Bus.TableSumcheckT (BusFormsT)
open Rv64mc.Proof.Bus.GkrT (VecOk)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT PathsT)

variable {env : Env} {M X : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The bus forms kept** by a memory agreeing below `NEXT`, `NEXT` no lower. -/
theorem busForms_keep_b {q : Word} {n : Nat} (h : BusFormsT env M q n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : BusFormsT env X q n := by
  obtain ⟨h0, hi⟩ := h
  refine ⟨h0.imp id fun ⟨a, b, c⟩ => ⟨a, b, by omega⟩, fun i hi' => ?_⟩
  rcases h0 with h0 | ⟨hw, -, hq⟩
  · omega
  have e : (q + BitVec.ofNat 64 (24 * i)).toNat = q.toNat + 24 * i := toNat_add_ofNat (by
    have := (env.next M).isLt; omega)
  exact VecFormT.keep_below (hi i hi') (by rw [e]; omega) hn hk

/-- **The proof's openings kept** by a memory agreeing below `NEXT` and on the proof's two words. -/
theorem openings_keep_b {m : MachineState} {q : Word} (h : OpeningsT env m q)
    (hk : ∀ a : Word, a.toNat < (env.next m).toNat → M.getMem a = m.getMem a)
    (h32 : M.getMem (q + 32#64) = m.getMem (q + 32#64)) (h40 : M.getMem (q + 40#64) = m.getMem (q + 40#64))
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : OpeningsT env M q := by
  unfold OpeningsT at h ⊢
  rw [h32, h40]
  refine h.imp id fun ⟨ha, hl, hw, hP⟩ => ⟨ha, by unfold Env.Live at hl ⊢; omega, hw, fun k hk' => ?_⟩
  have hp := hP k hk'
  unfold Env.Live at hl
  set o := m.getMem (q + 32#64) + BitVec.ofNat 64 (24 * k)
  have eo : o.toNat = (m.getMem (q + 32#64)).toNat + 24 * k := toNat_add_ofNat (by have := hw.lt; omega)
  have k8 : M.getMem (o + 8#64) = m.getMem (o + 8#64) := hk _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have k16 : M.getMem (o + 16#64) = m.getMem (o + 16#64) := hk _ (by rw [toNat_add_ofNat (by omega)]; omega)
  unfold PathsT at hp ⊢
  rw [k8, k16]
  refine hp.imp id fun ⟨pa, pl, pw, pP⟩ => ⟨pa, by unfold Env.Live at pl ⊢; omega, pw, fun j hj => ?_⟩
  have hq := pP j hj
  unfold Env.Live at pl
  set a := m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j)
  have ea : a.toNat = (m.getMem (o + 8#64)).toNat + 56 * j := toNat_add_ofNat (by have := pw.lt; omega)
  exact Rv64mc.Proof.Transcript.MerkleT.PathT.keep hq (fun c hc => hk _ (by rw [toNat_add_ofNat (by omega)]; omega)) hn

/-- An element's header of a buffer lies below `NEXT`. -/
private theorem elem_below {c q l : Word} {s j : Nat} (hb : BufT env M c q s) (hl : l.toNat ≤ c.toNat)
    (hj : j < l.toNat) (hs : 24 ≤ s) :
    (q + BitVec.ofNat 64 (s * j)).toNat = q.toNat + s * j ∧ q.toNat + s * j + 24 ≤ (env.next M).toNat := by
  rcases hb with h0 | ⟨-, hL, -⟩
  · omega
  · unfold Env.Live at hL
    have : s * j + s ≤ c.toNat * s := by
      rw [Nat.mul_comm c.toNat s, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have := (env.next M).isLt
    exact ⟨toNat_add_ofNat (by omega), by omega⟩

/-- **The column claims kept** by a memory agreeing below `NEXT`, `NEXT` no lower. -/
theorem claimsV_keep_b {c q l : Word} (h : ClaimsV env M c q l) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : ClaimsV env X c q l := by
  obtain ⟨hb, hl, hc, hj⟩ := h
  refine ⟨hb.mono hn, hl, hc, fun j hj' => vecT_keep (hj j hj') hn fun b h1 h2 => hk b ?_⟩
  obtain ⟨e1, e2⟩ := elem_below (s := 48) hb hl hj' (by omega)
  rw [e1] at h1 h2; omega

/-- **`W3` kept** by a memory agreeing below `NEXT` and on the frame words from `sp + 0x50` to `sp + 0x88`. -/
theorem w3_keep_b {top : Word} (h : W3 env top M) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hw : ∀ b : Word, top.toNat - 1184 ≤ b.toNat → b.toNat < top.toNat - 1128 → X.getMem b = M.getMem b) :
    W3 env top X := by
  have hl := env.layout
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have k50 := hw (top + 18446744073709550432#64) (by tn) (by tn)
  have k58 := hw (top + 18446744073709550440#64) (by tn) (by tn)
  have k60 := hw (top + 18446744073709550448#64) (by tn) (by tn)
  have k68 := hw (top + 18446744073709550456#64) (by tn) (by tn)
  have k78 := hw (top + 18446744073709550472#64) (by tn) (by tn)
  have k80 := hw (top + 18446744073709550480#64) (by tn) (by tn)
  unfold W3
  rw [k50, k58, k60, k68, k78, k80]
  exact ⟨h1, h2, h3.mono hn, busForms_keep_b h4 hn hk, h5.mono hn⟩

/-- **`LayS` kept** by a memory agreeing below `NEXT` and on the `Layout`'s 192 bytes at `sp + 0x200`. -/
theorem layS_keep_b {top : Word} {regs : Reg → Word} (h : LayS env top regs M)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hw : ∀ b : Word, top.toNat - 752 ≤ b.toNat → b.toNat < top.toNat - 560 → X.getMem b = M.getMem b) :
    LayS env top regs X := by
  have hl := env.layout
  obtain ⟨⟨lm, hL⟩, h1, h2⟩ := h
  have ea : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have k := hw (top + 18446744073709551032#64) (by tn) (by tn)
  refine ⟨⟨lm, hL.keep hn hk (fun b h1 h2 => hw b (by omega) (by omega)) (by omega)⟩, ?_, ?_⟩ <;> rw [k] <;>
    assumption

/-- The proof's two words `OpeningsT` reads, and every word below `NEXT`, kept by a frame from `walk`'s stack
    pointer writing at most words of its frame below the saved slots. -/
private theorem proof_keep {ret top : Word} {regs : Reg → Word} {m : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hO : OpeningsT env M (regs .x13)) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hf : env.Frame (sp top) out' M X)
    (hout : ∀ a, out' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)
    (hk : ∀ a : Word, sp top ≤ a → ¬ out' a → X.getMem a = M.getMem a) :
    OpeningsT env X (regs .x13) ∧ ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a := by
  have hl := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have hb : ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a := fun a ha =>
    hf.getMem_below_next hnM ha fun h => by have := hout a h; omega
  obtain ⟨hP1, hP2⟩ := hC.pO
  simp only [Layouts.Proof.byteSize] at hP1 hP2
  have w : ∀ k, k < 48 → X.getMem (regs .x13 + BitVec.ofNat 64 k) = M.getMem (regs .x13 + BitVec.ofNat 64 k) :=
    fun k hk' => by
      have e : (regs .x13 + BitVec.ofNat 64 k).toNat = (regs .x13).toNat + k := toNat_add_ofNat (by omega)
      rcases hP1 with h | h
      · exact hb _ (by omega)
      · exact hk _ (Tactic.le_of_toNat (by omega)) fun ho => by have := hout _ ho; omega
  exact ⟨openings_keep_b hO hb (w 32 (by omega)) (w 40 (by omega)) hf.1, hb⟩

/-- **`BaseM` and the proof's openings across a call** from `walk`'s stack pointer writing at most words of its frame
    below the saved slots, after which the transcript is `TranscriptAtT` with its proof's address kept; every other
    word of the frame, and every word below `NEXT`, read as before. -/
theorem base_call_b {ret top : Word} {regs : Reg → Word} {m : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hO : OpeningsT env M (regs .x13)) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hf : env.Frame (sp top) out' M X) (hc : X.code = M.code)
    (hs : env.Static X) (hout : ∀ a, out' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)
    (hk : ∀ a : Word, sp top ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hT : TranscriptAtT env X (tr top)) (hP : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64)) :
    BaseM env ret top regs m X ∧ OpeningsT env X (regs .x13) ∧
      (∀ a : Word, top.toNat - 1264 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a) ∧
      ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a := by
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  obtain ⟨hO', hb⟩ := proof_keep hB hO hC hlim hf hout hk
  obtain ⟨hM, -, hOw, h328⟩ := hB
  obtain ⟨hM', rd⟩ := hM.call_at slots (by omega) hlim hsp hf (fun a ha => by have := hout a ha; omega) hk hc hs
  exact ⟨⟨hM', hT, hOw.of_next hf.1 hP, hP.trans h328⟩, hO', rd, hb⟩

/-- **`BaseM` and the proof's openings across a store** into `walk`'s frame below the saved slots, apart from the
    transcript's words `TranscriptAtT` reads. -/
theorem base_st_b {ret top : Word} {regs : Reg → Word} {m : MachineState} {a v : Word}
    (hB : BaseM env ret top regs m M) (hO : OpeningsT env M (regs .x13)) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hlo : top.toNat - 1264 ≤ a.toNat)
    (hhi : a.toNat + 112 ≤ top.toNat)
    (htr : a.toNat + 8 ≤ top.toNat - 1112 ∨ top.toNat - 752 ≤ a.toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ OpeningsT env (M.setMem a v) (regs .x13) ∧
      env.next (M.setMem a v) = env.next M := by
  have hl := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  obtain ⟨hM, hT, hOw, h328⟩ := hB
  obtain ⟨hM', hn⟩ := hM.slot (a := a) (v := v) slots (F := 1264) hlim hlo (by omega)
  have ne : ∀ b : Word, (b.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ b.toNat) →
      (M.setMem a v).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have tw : ∀ k, k ≤ 352 →
      (M.setMem a v).getMem (tr top + BitVec.ofNat 64 k) = M.getMem (tr top + BitVec.ofNat 64 k) :=
    fun k hk' => ne _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have k328 : (M.setMem a v).getMem (tr top + 328#64) = M.getMem (tr top + 328#64) := tw 328 (by omega)
  have hP1 := hC.pO.1
  have hP2 := hC.pO.2
  simp only [Layouts.Proof.byteSize] at hP1 hP2
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hM.1.1
  have pw : ∀ k, k < 48 → (M.setMem a v).getMem (regs .x13 + BitVec.ofNat 64 k) =
      M.getMem (regs .x13 + BitVec.ofNat 64 k) := fun k hk' => by
    have e : (regs .x13 + BitVec.ofNat 64 k).toNat = (regs .x13).toNat + k := toNat_add_ofNat (by omega)
    exact ne _ (by rcases hP1 with h | h <;> omega)
  have hb : ∀ b : Word, b.toNat < (env.next M).toNat → (M.setMem a v).getMem b = M.getMem b := fun b hb =>
    ne b (by omega)
  have t0 : (M.setMem a v).getMem (tr top) = M.getMem (tr top) := by simpa using tw 0 (by omega)
  refine ⟨⟨hM', hT.of_get t0 (tw 320 (by omega)) k328 ?_ ?_, hOw.of_next (by rw [hn]) k328, k328.trans h328⟩,
    openings_keep_b hO hb (pw 32 (by omega)) (pw 40 (by omega)) (by rw [hn]), hn⟩
  · rw [h328]; exact pw 8 (by omega)
  · rw [h328]; exact pw 16 (by omega)

end Rv64mc.Proof.WalkT
