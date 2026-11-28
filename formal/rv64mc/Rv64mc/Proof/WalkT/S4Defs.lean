/-
  Rv64mc.Proof.WalkT.S4Defs

  What the part `S4` (labels 252 to 285, `dot` and `table_sumcheck` (54)) needs besides its run: the frame objects
  it carries (`B4`) and their keep lemma (`B4.keep`), `dot`'s contract on either kind of slices (`dot_sealed`, from
  `DotSafe2T` and `VerifyKeccakT.neT`) and its precondition at the call (`dot_pre`), and `table_sumcheck`'s contract
  at its call (`ts_sealed`), from `TsPre` (the call's arguments in terms of the memory before `dot`, the frame of
  `dot` and the four stack arguments' stores) to `TsPost` (`I285`'s memory facts).

  ## Main definitions

  * `B4`, `DotPre`, `TsPre`, `TsPost`

  ## Main results

  * `B4.keep`, `dot_sealed`, `dot_pre`, `ts_mid`, `ts_sealed`
-/

import Rv64mc.Proof.WalkT.S4Keep
import Rv64mc.Proof.Multilinear.DotSafe2T
import Rv64mc.Proof.Keccak.VerifyKeccakT.DotNe

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt vecT_keep vecT_buf)
open Rv64mc.Proof.Bus.TableSumcheckT (RowsT)
open Rv64mc.Proof.Bus.GkrT (VecOk)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The frame objects `S4` carries**, at `I252`: `BaseM`, the openings, the `Layout`, `W3`, the column claims
    (capacity `c23`), the bus point (pointer `c18`, length `sp + 0x88`) `VecOk`, the powers' vector at `sp + 0x3b0`,
    its length `n + 3`. -/
def B4 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c18 c23 n : Word) (M : MachineState) :
    Prop :=
  BaseM env ret top regs m M ∧ OpeningsT env M (regs .x13) ∧ LayS env top regs M ∧ W3 env top M ∧
    ClaimsV env M c23 (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550464#64)) ∧
    (∃ c, VecOk env M c c18 (M.getMem (top + 18446744073709550488#64))) ∧
    VecT env M (top + 18446744073709551296#64) 16 ∧ M.getMem (top + 18446744073709551312#64) = n + 3#64

/-- **`B4` kept** by a memory with `BaseM` and the openings, agreeing below `NEXT`, `NEXT` no lower, and on the
    frame words from `sp + 0x50` to `sp + 0x98`, the `Layout`'s and the powers' header. -/
theorem B4.keep {c18 c23 n : Word} (h : B4 env ret top regs m c18 c23 n M)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hB : BaseM env ret top regs m X)
    (hO : OpeningsT env X (regs .x13)) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hw : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1112) ∨
      (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) ∨
      (top.toNat - 320 ≤ b.toNat ∧ b.toNat < top.toNat - 296) → X.getMem b = M.getMem b) :
    B4 env ret top regs m c18 c23 n X := by
  have hl := env.layout
  obtain ⟨-, -, hL, h3, hC, ⟨c, hv⟩, hp, hlen⟩ := h
  have k90 := hw (top + 18446744073709550496#64) (.inl ⟨by tn, by tn⟩)
  have k70 := hw (top + 18446744073709550464#64) (.inl ⟨by tn, by tn⟩)
  have k88 := hw (top + 18446744073709550488#64) (.inl ⟨by tn, by tn⟩)
  have kc0 := hw (top + 18446744073709551312#64) (.inr (.inr ⟨by tn, by tn⟩))
  have ep : (top + 18446744073709551296#64).toNat = top.toNat - 320 := by tn
  unfold B4
  rw [k90, k70, k88, kc0]
  exact ⟨hB, hO, layS_keep_b hL hlim hn hk fun b h1 h2 => hw b (.inr (.inl ⟨h1, h2⟩)),
    w3_keep_b h3 hlim hn hk fun b h1 h2 => hw b (.inl ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _)⟩),
    claimsV_keep_b hC hn hk, ⟨c, hv.mono hn⟩,
    vecT_keep hp hn fun b h1 h2 => hw b (.inr (.inr ⟨by omega, by omega⟩)), hlen⟩

/-! ## `dot` -/

/-- `dot`'s arguments, sealed: `DotSafe2T.PreS2`, or slices of different lengths. -/
@[irreducible] def DotPre (env : Env) (r : Reg → Word) (M' : MachineState) : Prop :=
  Multilinear.DotSafe2T.PreS2 env r M' ∨ r .x13 ≠ r .x11

/-- **`dot`'s contract on either kind of slices**, from `DotPre`. -/
theorem dot_sealed {p : Lprog (Op Reg) Reg} {j needD : Nat} (hdt : Multilinear.DotOwnT.specT env p j needD)
    (hne : Keccak.VerifyKeccakT.NeSpecT env p j needD) :
    HoldsT env p j needD (DotPre env) (fun _ _ _ _ => True) (Stop := AbortStop) := by
  have h2 := Multilinear.DotSafe2T.dotSafe2 hdt
  intro Q ret' top' rest r M' ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk
  unfold DotPre at hP
  rcases hP with hP | hP
  · exact h2 Q ret' top' rest r M' ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk
  · exact hne Q ret' top' rest r M' ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨_, _, _, h⟩, _⟩ => h.elim

/-- The powers' pointer and length, as words of the frame. -/
private theorem pw_words (M : MachineState) :
    vecPtr M (top + 18446744073709551296#64) = M.getMem (top + 18446744073709551304#64) ∧
      vecLen M (top + 18446744073709551296#64) = M.getMem (top + 18446744073709551312#64) := by
  simp only [vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len, BitVec.add_assoc]
  exact ⟨rfl, rfl⟩

/-- **The powers' buffer** when the check `n ≤ len` passed and `len = n + 3`: live, `len = n + 3` as numbers, the
    split at `n` without wrapping. -/
private theorem pw_buf {n : Word} (hp : VecT env M (top + 18446744073709551296#64) 16)
    (hlen : M.getMem (top + 18446744073709551312#64) = n + 3#64)
    (hc : n ≤ M.getMem (top + 18446744073709551312#64)) :
    0x10000000 ≤ (M.getMem (top + 18446744073709551304#64)).toNat ∧
      (M.getMem (top + 18446744073709551304#64)).toNat + 16 * (n.toNat + 3) ≤ (env.next M).toNat ∧
      (M.getMem (top + 18446744073709551304#64)).toNat % 8 = 0 ∧
      (M.getMem (top + 18446744073709551304#64) + n <<< 4).toNat =
        (M.getMem (top + 18446744073709551304#64)).toNat + 16 * n.toNat ∧
      (M.getMem (top + 18446744073709551312#64) - n).toNat = 3 := by
  have hb := (vecT_buf hp).1
  rw [(pw_words M).1, (pw_words M).2] at hb
  have hc' := BitVec.le_def.1 hc
  have e : (M.getMem (top + 18446744073709551312#64)).toNat = n.toNat + 3 := by
    rw [hlen, BitVec.toNat_add] at hc' ⊢
    simp only [BitVec.toNat_ofNat] at hc' ⊢
    omega
  have hnl := (env.next M).isLt
  rcases hb with hb | ⟨h1, h2, h3⟩
  · omega
  unfold Env.Live at h2
  rw [e] at h2
  have hs : (n <<< 4).toNat = n.toNat * 16 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨h1, by omega, h3, ?_, by rw [BitVec.toNat_sub_of_le hc, e]; omega⟩
  rw [BitVec.toNat_add, hs, Nat.mod_eq_of_lt (by omega)]; omega

/-- **`dot`'s precondition at its call** (label 263): the powers from `n` on and the totals, of the same length or
    not. -/
theorem dot_pre {n c t l : Word} {r : Reg → Word} (hp : VecT env M (top + 18446744073709551296#64) 16)
    (hlen : M.getMem (top + 18446744073709551312#64) = n + 3#64)
    (hc : n ≤ M.getMem (top + 18446744073709551312#64)) (ht : VecOk env M c t l)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (e10 : r .x10 = M.getMem (top + 18446744073709551304#64) + n <<< 4)
    (e11 : r .x11 = M.getMem (top + 18446744073709551312#64) - n) (e12 : r .x12 = t) (e13 : r .x13 = l) :
    DotPre env r M := by
  unfold DotPre
  by_cases hl : l = M.getMem (top + 18446744073709551312#64) - n
  swap
  · exact .inr (by rw [e13, e11]; exact hl)
  left
  obtain ⟨h1, h2, h3, ea, e3⟩ := pw_buf hp hlen hc
  have hl3 : l.toNat = 3 := by rw [hl, e3]
  have hnl := (env.next M).isLt
  obtain ⟨tb, tl, -⟩ := ht
  rcases tb with tb | ⟨t1, t2, t3⟩
  · omega
  unfold Env.Live at t2
  have hlay := env.layout
  unfold Multilinear.DotSafe2T.PreS2
  rw [e10, e11, e3, e12, e13, hl3, ea]
  exact ⟨⟨.inl (by omega), by omega⟩, ⟨.inl (by omega), by omega⟩, .inr ⟨.inl ⟨by omega, by omega⟩, by omega⟩,
    .inr ⟨.inl ⟨t1, by omega⟩, t3⟩⟩

/-! ## `table_sumcheck` -/

/-- `table_sumcheck`'s arguments at its call (label 284), sealed, in terms of the memory `M` before `dot`: the
    registers, the two stack arguments it reads (the equality point's length at `sp`, the transcript at `sp + 0x18`),
    the frame from `M` (`dot`, the four stores below `sp + 0x20`), and `B4` at `M`. -/
@[irreducible] def TsPre (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) (c18 c23 n : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551056#64 ∧ r .x11 = M.getMem (top + 18446744073709550872#64) ∧
    r .x12 = M.getMem (top + 18446744073709550880#64) ∧ r .x13 = M.getMem (top + 18446744073709550992#64) ∧
    r .x14 = M.getMem (top + 18446744073709551000#64) ∧ r .x15 = M.getMem (top + 18446744073709550472#64) ∧
    r .x16 = M.getMem (top + 18446744073709550480#64) ∧ r .x17 = M.getMem (top + 18446744073709551304#64) ∧
    r .x28 = n ∧ r .x29 = M.getMem (top + 18446744073709551304#64) + n <<< 4 ∧
    r .x30 = M.getMem (top + 18446744073709551312#64) - n ∧ r .x31 = c18 ∧
    n ≤ M.getMem (top + 18446744073709551312#64) ∧
    M'.getMem (sp top) = M.getMem (top + 18446744073709550488#64) ∧
    M'.getMem (top + 18446744073709550376#64) = tr top ∧ env.Frame (sp top) (InRange (sp top) 32) M M' ∧
    (∀ a, sp top ≤ a → ¬ InRange (sp top) 32 a → M'.getMem a = M.getMem a) ∧ M'.code = M.code ∧ env.Static M' ∧
    B4 env ret top regs m c18 c23 n M

/-- After `table_sumcheck`, sealed: `I285`'s memory facts. -/
@[irreducible] def TsPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c23 : Word)
    (_r : Reg → Word) (_M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ OpeningsT env m' (regs .x13) ∧ LayS env top regs m' ∧ W3 env top m' ∧
    ClaimsV env m' c23 (m'.getMem (top + 18446744073709550496#64)) (m'.getMem (top + 18446744073709550464#64)) ∧
    (m'.getMem (top + 18446744073709551056#64) ≠ 18446744073709551615#64 →
      ∃ M0, BufT env M0 c23 (m'.getMem (top + 18446744073709550496#64)) 48 ∧
        RowsT env M0 m' (top + 18446744073709551056#64))

/-- **`B4` across a call** from `sp top` writing at most `out'`, words of the frame below the saved slots apart from
    the words `B4` reads, after which the transcript is `TranscriptAtT` with its proof's address kept. -/
theorem B4.call {c18 c23 n : Word} {out' : Word → Prop} (h : B4 env ret top regs m c18 c23 n M)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hf : env.Frame (sp top) out' M X)
    (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)
    (hk : ∀ a : Word, sp top ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hT : TranscriptAtT env X (tr top)) (hP : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64))
    (hw : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1112) ∨
      (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) ∨
      (top.toNat - 320 ≤ b.toNat ∧ b.toNat < top.toNat - 296) → ¬ out' b) :
    B4 env ret top regs m c18 c23 n X ∧
      (∀ a : Word, top.toNat - 1264 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a) ∧
      ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a := by
  obtain ⟨hB, hO, -⟩ := id h
  obtain ⟨hB', hO', rd, hb⟩ := base_call_b hB hO hC hlim hf hc hs hout hk hT hP
  exact ⟨h.keep hlim hB' hO' hf.1 hb fun b hb' => rd b (by omega) (hw b hb'), rd, hb⟩

/-- **`B4` at the call of `table_sumcheck`**, from `TsPre`: `dot`'s frame and the four stores kept it. -/
theorem ts_mid {c18 c23 n : Word} {r : Reg → Word} {M' : MachineState} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (h : TsPre env ret top regs m M c18 c23 n r M') :
    B4 env ret top regs m c18 c23 n M' ∧
      ∀ a : Word, top.toNat - 1232 ≤ a.toNat → M'.getMem a = M.getMem a := by
  unfold TsPre at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hf, hk, hc, hs, hB4⟩ := h
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB4.1.1.1.2.1
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB4.1.1.1.1
  have hout : ∀ a, InRange (sp top) 32 a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat :=
    fun a ha => by unfold InRange at ha; omega
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have htl := top.isLt
  have kt : ∀ k, k ≤ 328 → M'.getMem (tr top + BitVec.ofNat 64 k) = M.getMem (tr top + BitVec.ofNat 64 k) :=
    fun k hk' => by
      have e : (tr top + BitVec.ofNat 64 k).toNat = top.toNat - 1112 + k := by rw [toNat_add_ofNat (by omega)]; omega
      exact hk _ (Tactic.le_of_toNat (by omega)) fun ho => by unfold InRange at ho; omega
  have h328 := hB4.1.2.2.2
  have hP1 := hC.pO.1
  have hP2 := hC.pO.2
  simp only [Layouts.Proof.byteSize] at hP1 hP2
  have kp : ∀ k, k < 48 → M'.getMem (regs .x13 + BitVec.ofNat 64 k) = M.getMem (regs .x13 + BitVec.ofNat 64 k) :=
    fun k hk' => by
      have e : (regs .x13 + BitVec.ofNat 64 k).toNat = (regs .x13).toNat + k := toNat_add_ofNat (by omega)
      rcases hP1 with h1 | h1
      · exact hf.getMem_below_next hnM (by omega) fun ho => by unfold InRange at ho; omega
      · exact hk _ (Tactic.le_of_toNat (by omega)) fun ho => by unfold InRange at ho; omega
  have hT : TranscriptAtT env M' (tr top) := by
    refine hB4.1.2.1.of_get (by simpa using kt 0 (by omega)) (kt 320 (by omega)) (kt 328 (by omega)) ?_ ?_
    · rw [h328]; exact kp 8 (by omega)
    · rw [h328]; exact kp 16 (by omega)
  obtain ⟨b, rd, -⟩ := hB4.call hC hlim hf hc hs hout hk hT (kt 328 (by omega))
    fun b hb ho => by unfold InRange at ho; omega
  exact ⟨b, fun a ha => rd a ((Nat.sub_le_sub_left (by decide) _).trans ha) fun ho => by unfold InRange at ho; omega⟩

/-- The `Layout`'s tables' and log heights' pointers and lengths, as words of the frame. -/
private theorem lay_words (M : MachineState) :
    vecPtr M (top + 18446744073709550864#64) = M.getMem (top + 18446744073709550872#64) ∧
      vecLen M (top + 18446744073709550864#64) = M.getMem (top + 18446744073709550880#64) ∧
      vecPtr M (top + 18446744073709550864#64 + 120#64) = M.getMem (top + 18446744073709550992#64) ∧
      vecLen M (top + 18446744073709550864#64 + 120#64) = M.getMem (top + 18446744073709551000#64) := by
  simp only [vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A vector's first `len` elements in a window and aligned, or none. -/
private theorem buf_win {c q : Word} {s : Nat} (h : BufT env M c q s) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    c = 0#64 ∨ InWin env q (s * c.toNat) ∧ q.toNat % 8 = 0 := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact .inl (BitVec.eq_of_toNat_eq (by simpa using h))
  · unfold Env.Live at h2
    exact .inr ⟨.inl ⟨h1, by rw [Nat.mul_comm]; omega⟩, h3⟩

/-- A word between `t - lo` and `t - lo + n` lies in the frame below the saved slots. -/
private theorem win {t a lo n : Nat} (h1 : t - lo ≤ a) (h2 : a < t - lo + n) (hl : lo ≤ 1264) (hn : n + 104 ≤ lo)
    (ht : 1264 ≤ t) : t - 1264 ≤ a ∧ a + 104 < t := by omega

/-- **`dot`'s frame and the four stack arguments' stores** (labels 270, 271, 281, 282), as `TsPre` states them. -/
theorem st4 {m2 : MachineState} {v0 v1 v2 v3 : Word} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hf : env.Frame (sp top) (fun _ => False) M m2) (hk : ∀ a : Word, sp top ≤ a → m2.getMem a = M.getMem a)
    (hc : m2.code = M.code) (hs : env.Static m2) :
    ((((m2.setMem (top + 18446744073709550352#64) v0).setMem (top + 18446744073709550360#64) v1).setMem
        (top + 18446744073709550368#64) v2).setMem (top + 18446744073709550376#64) v3).getMem (sp top) = v0 ∧
      ((((m2.setMem (top + 18446744073709550352#64) v0).setMem (top + 18446744073709550360#64) v1).setMem
        (top + 18446744073709550368#64) v2).setMem (top + 18446744073709550376#64) v3).getMem
          (top + 18446744073709550376#64) = v3 ∧
      env.Frame (sp top) (InRange (sp top) 32) M ((((m2.setMem (top + 18446744073709550352#64) v0).setMem
        (top + 18446744073709550360#64) v1).setMem (top + 18446744073709550368#64) v2).setMem
          (top + 18446744073709550376#64) v3) ∧
      (∀ a, sp top ≤ a → ¬ InRange (sp top) 32 a → ((((m2.setMem (top + 18446744073709550352#64) v0).setMem
        (top + 18446744073709550360#64) v1).setMem (top + 18446744073709550368#64) v2).setMem
          (top + 18446744073709550376#64) v3).getMem a = M.getMem a) ∧
      ((((m2.setMem (top + 18446744073709550352#64) v0).setMem (top + 18446744073709550360#64) v1).setMem
        (top + 18446744073709550368#64) v2).setMem (top + 18446744073709550376#64) v3).code = M.code ∧
      env.Static ((((m2.setMem (top + 18446744073709550352#64) v0).setMem (top + 18446744073709550360#64) v1).setMem
        (top + 18446744073709550368#64) v2).setMem (top + 18446744073709550376#64) v3) := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have e8 : (top + 18446744073709550360#64).toNat = top.toNat - 1256 := by tn
  have e16 : (top + 18446744073709550368#64).toNat = top.toNat - 1248 := by tn
  have e24 : (top + 18446744073709550376#64).toNat = top.toNat - 1240 := by tn
  have hsp' : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := hsp
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ => Tactic.ne_of_toNat
  have ir : ∀ a : Word, a.toNat = top.toNat - 1264 ∨ a.toNat = top.toNat - 1256 ∨ a.toNat = top.toNat - 1248 ∨
      a.toNat = top.toNat - 1240 → InRange (sp top) 32 a := fun a h => by unfold InRange; rw [hsp]; omega
  have nx : ∀ a : Word, a.toNat + 1264 ≥ top.toNat → a ≠ env.nextAddr := fun a h => ne _ _ (by omega)
  have st : ∀ a : Word, a.toNat + 1264 ≥ top.toNat → a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat :=
    fun a h => .inr (by omega)
  have hw := Tactic.frame_weaken (out := InRange (sp top) 32) hf
  refine ⟨?_, MachineState.getMem_setMem_eq, ?_, fun a h1 h2 => ?_, by simp only [MachineState.code_setMem]; exact hc,
    ?_⟩
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [hsp, e24]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [hsp, e16]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [hsp, e8]; omega))]
    exact MachineState.getMem_setMem_eq
  · have n0 := nx (top + 18446744073709550352#64) (by rw [hsp']; omega)
    have n8 := nx (top + 18446744073709550360#64) (by rw [e8]; omega)
    have n16 := nx (top + 18446744073709550368#64) (by rw [e16]; omega)
    have n24 := nx (top + 18446744073709550376#64) (by rw [e24]; omega)
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hw (ir _ (.inl hsp')) n0)
      (ir _ (.inr (.inl e8))) n8) (ir _ (.inr (.inr (.inl e16)))) n16) (ir _ (.inr (.inr (.inr e24)))) n24
  · have hn : ∀ b : Word, (b.toNat = top.toNat - 1264 ∨ b.toNat = top.toNat - 1256 ∨ b.toNat = top.toNat - 1248 ∨
        b.toNat = top.toNat - 1240) → a ≠ b := fun b hb h => h2 (by rw [h]; exact ir b hb)
    rw [MachineState.getMem_setMem_ne (hn _ (.inr (.inr (.inr e24)))),
      MachineState.getMem_setMem_ne (hn _ (.inr (.inr (.inl e16)))),
      MachineState.getMem_setMem_ne (hn _ (.inr (.inl e8))), MachineState.getMem_setMem_ne (hn _ (.inl hsp'))]
    exact hk a h1
  · exact Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store hs
      (st (top + 18446744073709550352#64) (by rw [hsp']; omega))) (st (top + 18446744073709550360#64)
      (by rw [e8]; omega))) (st (top + 18446744073709550368#64) (by rw [e16]; omega)))
      (st (top + 18446744073709550376#64) (by rw [e24]; omega))

/-- **`table_sumcheck`'s contract at its call** (label 284), from `TsPre` to `TsPost`. -/
theorem ts_sealed {p : Lprog (Op Reg) Reg} {j needT : Nat} {c18 c23 n : Word}
    (hts : Bus.TableSumcheckT.specT env p j needT) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needT (TsPre env ret top regs m M c18 c23 n) (TsPost env ret top regs m c23)
      Bus.TableSumcheckT.Out (Stop := AbortStop) := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr' : (tr top).toNat = top.toNat - 1112 := by tn
  have et : sp top + 24#64 = top + 18446744073709550376#64 := by simp only [sp, BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hts (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · obtain ⟨hB4', kw⟩ := ts_mid hC hlim hcp
    unfold TsPre at hcp
    obtain ⟨e2, e10, e11, e12, e13, e14, e15, e16, e17, e28, e29, e30, e31, hc, e0, e24, hf0, -, -, -, hB4⟩ := hcp
    obtain ⟨hB, -, ⟨⟨lm, hLW⟩, -⟩, -, -, ⟨c, hv⟩, hp, hlen⟩ := hB4
    obtain ⟨hB', -, -, h3', -⟩ := hB4'
    have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
    have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
    have hn' := hf0.1
    have etr : Bus.TableSumcheckT.tr M' (sp top) = tr top := by unfold Bus.TableSumcheckT.tr; rw [et, e24]
    obtain ⟨p1, p2, p3, ea, e3⟩ := pw_buf hp hlen hc
    obtain ⟨⟨hTv, -, -, -⟩, hLog⟩ := And.intro hLW.1 hLW.2.2.2.2.2.1
    have lw := lay_words (top := top) M
    have bT := buf_win (vecT_buf hTv).1 hnM
    have bL := buf_win (vecT_buf hLog.1).1 hnM
    rw [lw.1, lw.2.1] at bT
    rw [lw.2.2.1, lw.2.2.2] at bL
    have hP1 := hC.pO.1
    simp only [Layouts.Proof.byteSize] at hP1
    have hnl := (env.next M').isLt
    unfold Bus.TableSumcheckT.PreT
    rw [e2]
    refine ⟨by rw [e10]; exact .inr ⟨by omega, by omega⟩, by rw [e10, es]; omega, by rw [e10, es, hsp]; omega,
      by rw [etr]; exact hB'.2.1, by rw [etr]; exact hB'.2.2.1, by rw [etr, etr', hsp]; omega,
      by rw [etr, e10]; unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Transcript.byteSize]
         rw [es, etr']; omega,
      by rw [etr, hB'.2.2.2, e10]; unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Proof.byteSize]
         rw [es]; rcases hP1 with h | h <;> omega,
      by rw [e11, e12]; exact bT, by rw [e13, e14]; exact bL, ?_, ?_, ?_, ?_⟩
    · rw [e15, e16, ← kw _ (by tn), ← kw _ (by tn)]; exact h3'.2.2.2.1
    · rw [e17, e28]; exact ⟨⟨.inl (by omega), by omega⟩, .inr ⟨.inl ⟨p1, by omega⟩, p3⟩⟩
    · rw [e29, e30, e3]; unfold Bus.TableSumcheckT.ESl; rw [ea]
      exact ⟨⟨.inl (by omega), by omega⟩, .inr ⟨.inl ⟨by omega, by omega⟩, by omega⟩⟩
    · rw [e0, e31]
      obtain ⟨vb, vl, -⟩ := hv
      rcases buf_win vb hnM with h | ⟨h1, h2⟩
      · left; rw [h] at vl; exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat] at vl ⊢; omega)
      · right; refine ⟨?_, h2⟩
        rcases h1 with h1 | h1
        · exact .inl ⟨h1.1, by have := Nat.mul_le_mul_left 16 vl; omega⟩
        · exact .inr ⟨h1.1, by have := Nat.mul_le_mul_left 16 vl; omega⟩
  · have he2 := hpre.1.1.2
    have hcp := hpre.1.2.2.2.2.1
    obtain ⟨hB4', -⟩ := ts_mid hC hlim hcp
    unfold TsPre at hcp
    obtain ⟨e2, e10, -, -, -, -, -, -, -, -, -, -, -, -, -, e24, -⟩ := hcp
    have e2' : top' = sp top := he2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have etr : Bus.TableSumcheckT.tr M' (r .x2) = tr top := by
      unfold Bus.TableSumcheckT.tr; rw [e2, et, e24]
    unfold Bus.TableSumcheckT.PostT at hP
    rw [etr, e10] at hP
    obtain ⟨hT, -, hP328, hrows⟩ := hP
    have hO : ∀ a, Bus.TableSumcheckT.Out r M' a ↔ InRange (top + 18446744073709551056#64) 24 a ∨
        InRange (tr top) Layouts.Sponge.byteSize a ∨ a = tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset :=
      fun a => by unfold Bus.TableSumcheckT.Out; rw [etr, e10]
    have e336 : (tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = top.toNat - 776 := by
      simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega
    have ho : ∀ a, Bus.TableSumcheckT.Out r M' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat :=
      fun a h => by
        rcases (hO a).1 h with h | h | h
        · unfold InRange at h; rw [es] at h; exact win h.1 h.2 (by decide) (by decide) (by omega)
        · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr'] at h
          exact win h.1 h.2 (by decide) (by decide) (by omega)
        · rw [h, e336]; omega
    have hw : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1112) ∨
        (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) ∨
        (top.toNat - 320 ≤ b.toNat ∧ b.toNat < top.toNat - 296) → ¬ Bus.TableSumcheckT.Out r M' b :=
      fun b hb h => by
        rcases (hO b).1 h with h | h | h
        · unfold InRange at h; rw [es] at h; omega
        · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr'] at h; omega
        · rw [h, e336] at hb; omega
    obtain ⟨b, rd, -⟩ := hB4'.call hC hlim hf hc hst ho
      (fun a h1 h2 => hf.getMem_above (by omega) (BitVec.le_def.1 h1) h2) hT hP328 hw
    obtain ⟨bB, bO, bL, b3, bC, -⟩ := b
    have k90 := rd (top + 18446744073709550496#64) (by tn) fun h => hw _ (.inl ⟨by tn, by tn⟩) h
    unfold TsPost
    refine ⟨bB, bO, bL, b3, bC, fun hne => ⟨M', ?_, hrows hne⟩⟩
    rw [k90]; exact hB4'.2.2.2.2.1.1

end Rv64mc.Proof.WalkT
