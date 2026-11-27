/-
  Rv64mc.Proof.WalkT.S7Calls

  The calls of `S7a`, each through a sealed contract whose post gives the inner cut's memory facts: `grow_one` (62)
  on the column claims (`go_sealed`), whose moved buffer keeps every claim's point (`claimsV_grown`, from `Grown`'s
  bytes). `base_call_k` carries `BaseM` across a call that does not write the transcript.

  ## Main definitions

  * `GoPre`, `GoPost`

  ## Main results

  * `base_call_k`, `claimsV_grown`, `go_sealed`
-/

import Rv64mc.Proof.WalkT.S7Defs
import Rv64mc.Proof.Runtime.GrowOneT
import Rv64mc.Proof.Whir.RingSwitchT
import Rv64mc.Proof.Transcript.Bytes

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Bus.GkrT (VecOk)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`BaseM` and the proof's openings across a call** from `walk`'s stack pointer writing at most words of its frame
    below the saved slots apart from the transcript; every other word of the frame, and every word below `NEXT`, read
    as before. -/
theorem base_call_k {out' : Word → Prop} (hB : BaseM env ret top regs m M) (hO : OpeningsT env M (regs .x13))
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hf : env.Frame (sp top) out' M X)
    (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)
    (hnt : ∀ a, out' a → a.toNat + 8 ≤ top.toNat - 1112 ∨ top.toNat - 752 ≤ a.toNat) :
    BaseM env ret top regs m X ∧ OpeningsT env X (regs .x13) ∧
      (∀ a : Word, top.toNat - 1264 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a) ∧
      ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hk : ∀ a : Word, sp top ≤ a → ¬ out' a → X.getMem a = M.getMem a := fun a h1 h2 =>
    hf.getMem_above (by omega) (BitVec.le_def.1 h1) h2
  have hb : ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a := fun a ha =>
    hf.getMem_below_next hnM ha fun h => by have := hout a h; omega
  have tw : ∀ o, o + 8 ≤ 360 → X.getMem (tr top + BitVec.ofNat 64 o) = M.getMem (tr top + BitVec.ofNat 64 o) :=
    fun o ho => by
      have e : (tr top + BitVec.ofNat 64 o).toNat = top.toNat - 1112 + o := by rw [toNat_add_ofNat (by omega), etr]
      exact hk _ (Tactic.le_of_toNat (by omega)) fun h => by have := hnt _ h; omega
  have hP1 := hC.pO.1
  simp only [Layouts.Proof.byteSize] at hP1
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
  have pw : ∀ k, k < 48 → X.getMem (regs .x13 + BitVec.ofNat 64 k) = M.getMem (regs .x13 + BitVec.ofNat 64 k) :=
    fun k hk' => by
      have hP2 := hC.pO.2
      simp only [Layouts.Proof.byteSize] at hP2
      have e : (regs .x13 + BitVec.ofNat 64 k).toNat = (regs .x13).toNat + k := toNat_add_ofNat (by omega)
      rcases hP1 with h | h
      · exact hb _ (by omega)
      · exact hk _ (Tactic.le_of_toNat (by omega)) fun ho => by have := hout _ ho; omega
  have k328 : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64) := tw 328 (by omega)
  have h328 := hB.2.2.2
  have hT : TranscriptAtT env X (tr top) :=
    hB.2.1.of_get (by simpa using tw 0 (by omega)) (tw 320 (by omega)) k328 (by rw [h328]; exact pw 8 (by omega))
      (by rw [h328]; exact pw 16 (by omega))
  exact base_call_b hB hO hC hlim hf hc hs hout hk hT k328

/-- **The column claims across a grow** of their buffer (the header at `h`): every claim's words in the new block are
    the old block's (`Grown`'s bytes), so `ClaimsV` holds of the new capacity and pointer. -/
theorem claimsV_grown {h hp l : Word} {need : Nat} (hp8 : h + 8#64 = hp)
    (hc : ClaimsV env M (M.getMem h) (M.getMem hp) l)
    (hG : Grown env M X h need 48) (hR : RawVecT env X h 48) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) (hneed : (M.getMem h).toNat + 1 ≤ need) :
    ClaimsV env X (X.getMem h) (X.getMem hp) l ∧ need ≤ (X.getMem h).toNat := by
  subst hp8
  have hlay := env.layout
  obtain ⟨hb, hl, -, he⟩ := hc
  obtain ⟨-, -, hb', hc'⟩ := id hR
  simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at hb' hc'
  obtain ⟨hcap, -, hby⟩ := hG
  simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at hcap hby
  refine ⟨⟨hb', by omega, by omega, fun j hj => ?_⟩, hcap⟩
  rcases hb with hb | ⟨-, hb, ha⟩
  · omega
  rcases hb' with hb' | ⟨h0', hb', ha'⟩
  · omega
  unfold Env.Live at hb hb'
  have hw' := (BufT.inWin (.inr ⟨h0', hb', ha'⟩) hnx).resolve_left (by
    intro h0; rcases Nat.mul_eq_zero.1 h0 with h0 | h0 <;> omega)
  unfold InWin at hw'
  have e : (X.getMem (h + 8#64) + BitVec.ofNat 64 (48 * j)).toNat = (X.getMem (h + 8#64)).toNat + 48 * j :=
    toNat_add_ofNat (by omega)
  have eo : (M.getMem (h + 8#64) + BitVec.ofNat 64 (48 * j)).toNat = (M.getMem (h + 8#64)).toNat + 48 * j :=
    toNat_add_ofNat (by omega)
  have kw : ∀ c : Nat, c ≤ 16 → c % 8 = 0 →
      X.getMem (X.getMem (h + 8#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 c) =
        M.getMem (M.getMem (h + 8#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 c) := fun c hc hc8 => by
    have e1 : (X.getMem (h + 8#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 c).toNat =
        (X.getMem (h + 8#64)).toNat + 48 * j + c := by rw [toNat_add_ofNat (by omega), e]
    have e2 : (M.getMem (h + 8#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 c).toNat =
        (M.getMem (h + 8#64)).toNat + 48 * j + c := by rw [toNat_add_ofNat (by omega), eo]
    refine Transcript.getMem_of_bytes (by rw [e1]; omega) (by rw [e2]; omega) fun b hb8 => ?_
    have := hby (48 * j + c + b) (by omega)
    rwa [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← BitVec.add_assoc,
      ← BitVec.add_assoc] at this
  have k0 := kw 0 (by omega) (by omega)
  have k8 := kw 8 (by omega) (by omega)
  have k16 := kw 16 (by omega) (by omega)
  simp only [BitVec.add_zero] at k0
  exact Whir.RingSwitchT.vecT_copy (he j hj) (by unfold InWin; rw [e]; omega) (by rw [e]; omega) k0 k8 k16 hn

/-- `grow_one`'s arguments at its call (label 566), sealed: the stack pointer, the header `sp + 0x3c8`, the frame
    objects with the claims' count in `s6` equal to the capacity. -/
@[irreducible] def GoPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551320#64 ∧ BaseM env ret top regs m M' ∧
    OpeningsT env M' (regs .x13) ∧ R7 env top regs M' (r .x22) ∧ r .x22 = M'.getMem (top + 18446744073709551320#64)

/-- After `grow_one`, sealed: the frame objects, the count below the new capacity, `NEXT` no lower, the new buffer
    allocated during the call, every word below `NEXT` and every frame word but the header's capacity and pointer
    kept. -/
@[irreducible] def GoPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ OpeningsT env m' (regs .x13) ∧ R7 env top regs m' (r .x22) ∧
    (r .x22).toNat < (m'.getMem (top + 18446744073709551320#64)).toNat ∧
    (env.next M').toNat ≤ (env.next m').toNat ∧
    (env.next M').toNat ≤ (m'.getMem (top + 18446744073709551328#64)).toNat ∧
    (∀ a : Word, a.toNat < (env.next M').toNat → m'.getMem a = M'.getMem a) ∧
    ∀ a : Word, top.toNat - 1264 ≤ a.toNat → a ≠ top + 18446744073709551320#64 →
      a ≠ top + 18446744073709551328#64 → m'.getMem a = M'.getMem a

/-- **`grow_one`'s contract at its call** (label 566), from `GoPre` to `GoPost`. -/
theorem go_sealed {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 48 p j needG)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needG (GoPre env ret top regs m) (GoPost env ret top regs m) GrowOut (Stop := AbortStop) := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have eh : (top + 18446744073709551320#64).toNat = top.toNat - 296 := by tn
  have eh8 : (top + 18446744073709551328#64).toNat = top.toNat - 288 := by tn
  have e8 : top + 18446744073709551320#64 + 8#64 = top + 18446744073709551328#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hgo (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GoPre at hcp
    obtain ⟨e2, e10, hB, -, ⟨-, -, hb, hle, hc48, -⟩, e22⟩ := hcp
    have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
    unfold Runtime.GrowAmortizedT.GrowPreT GrowPre RawVecT
    rw [e10]
    simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, e8, Layouts.RawVecInner.byteSize]
    exact ⟨⟨⟨.inr (by rw [e2, eh, hsp]; omega), by omega⟩, by omega, by omega, by omega, hb.live, hc48⟩,
      .inr ⟨by omega, by omega⟩, by omega, hb, hc48⟩
  · have he2 := hpre.1.1.2
    have hcp := hpre.1.2.2.2.2.1
    unfold GoPre at hcp
    obtain ⟨e2, e10, hB, hO, ⟨hL, h3, hCl⟩, e22⟩ := hcp
    have e2' : top' = sp top := he2.symm.trans e2
    subst e2'
    obtain ⟨hG, hR⟩ := hP
    unfold GrowOnePost at hG
    rw [e10] at hG hR
    simp only [Runtime.GrowOne.rvCapAt_eq] at hG
    have hout : ∀ a, GrowOut r M' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a h => by
      unfold GrowOut at h; simp only [e10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, e8] at h
      rcases h with h | h <;> rw [h] <;> omega
    have hnt : ∀ a, GrowOut r M' a → a.toNat + 8 ≤ top.toNat - 1112 ∨ top.toNat - 752 ≤ a.toNat := fun a h => by
      have := hout a h; unfold GrowOut at h
      simp only [e10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, e8] at h
      rcases h with h | h <;> rw [h] <;> omega
    obtain ⟨hB', hO', rd, hb⟩ := base_call_k hB hO hC hlim hf hc hst hout hnt
    have nG : ∀ a : Word, a ≠ top + 18446744073709551320#64 → a ≠ top + 18446744073709551328#64 →
        ¬ GrowOut r M' a := fun a h1 h2 h => by
      unfold GrowOut at h; simp only [e10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, e8] at h
      rcases h with h | h
      · exact h1 h
      · exact h2 h
    have hnx' : (env.next m').toNat ≤ env.heapEnd.toNat := hf.2.1
    obtain ⟨hCl', hcap⟩ := claimsV_grown e8 hCl hG hR hf.1 hnx' (Nat.le_refl _)
    have kw : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1128) ∨
        (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) → m'.getMem b = M'.getMem b := fun b hb' =>
      rd b (by omega) (nG b (Tactic.ne_of_toNat (by rw [eh]; omega)) (Tactic.ne_of_toNat (by rw [eh8]; omega)))
    have hL' := layS_keep_b hL hlim hf.1 hb fun b h1 h2 => kw b (.inr ⟨h1, h2⟩)
    have h3' := w3_keep_b h3 hlim hf.1 hb fun b h1 h2 => kw b (.inl ⟨h1, h2⟩)
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold GoPost
    have hfr := hG.2.1.1
    simp only [Runtime.GrowOne.rvPtrAt_eq, e8] at hfr
    exact ⟨hB', hO', ⟨hL', h3', hCl'⟩, by rw [e22]; omega, hf.1, hfr, hb, fun a h1 h2 h3 => rd a h1 (nG a h2 h3)⟩

end Rv64mc.Proof.WalkT
