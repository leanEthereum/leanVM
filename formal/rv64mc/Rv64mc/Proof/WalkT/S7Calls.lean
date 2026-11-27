/-
  Rv64mc.Proof.WalkT.S7Calls

  The calls of `S7a`, each through a sealed contract whose post gives the inner cut's memory facts: `grow_one` (62)
  on the column claims (`go_sealed`), whose moved buffer keeps every claim's point (`claimsV_grown`, from `Grown`'s
  bytes); `ring_switch` (61) (`rs_sealed`), its weight's two vectors from `RingSwitchT.OkW`; `committed` (57)
  (`cm_sealed`, from `cmSafe`). `base_call_k` carries `BaseM` across a call that does not write the transcript.

  ## Main definitions

  * `GoPre`, `GoPost`, `RsPre`, `RsPost`, `CmPreS`, `CmPostS`

  ## Main results

  * `base_call_k`, `claimsV_grown`, `go_sealed`, `rs_sealed`, `cm_sealed`
-/

import Rv64mc.Proof.WalkT.S7Committed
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

/-- `ring_switch`'s arguments at its call (label 589), sealed: the stack pointer, the slot `sp + 0x2c0`, the point's
    header `sp + 0x440` (its words `VecOk`), the transcript, `s` of some capacity, the frame objects. -/
@[irreducible] def RsPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551056#64 ∧ r .x11 = top + 18446744073709551440#64 ∧
    r .x14 = tr top ∧ (∃ c, VecOk env M' c (r .x12) (r .x13)) ∧
    VecOk env M' (M'.getMem (top + 18446744073709551440#64)) (M'.getMem (top + 18446744073709551448#64))
      (M'.getMem (top + 18446744073709551456#64)) ∧
    BaseM env ret top regs m M' ∧ OpeningsT env M' (regs .x13) ∧ R7 env top regs M' (r .x22)

/-- After `ring_switch`, sealed: the frame objects; unless the word at `sp + 0x2d0` is the niche, the weight's two
    vectors' words (at `sp + 0x2d0` and `sp + 0x2e8`) `VecOk`. -/
@[irreducible] def RsPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (_M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ OpeningsT env m' (regs .x13) ∧ R7 env top regs m' (r .x22) ∧
    (m'.getMem (top + 18446744073709551072#64) ≠ 18446744073709551615#64 →
      VecOk env m' (m'.getMem (top + 18446744073709551072#64)) (m'.getMem (top + 18446744073709551080#64))
        (m'.getMem (top + 18446744073709551088#64)) ∧
      VecOk env m' (m'.getMem (top + 18446744073709551096#64)) (m'.getMem (top + 18446744073709551104#64))
        (m'.getMem (top + 18446744073709551112#64)))

/-- **`ring_switch`'s contract at its call** (label 589), from `RsPre` to `RsPost`. -/
theorem rs_sealed {p : Lprog (Op Reg) Reg} {j needR : Nat} (hrs : Whir.RingSwitchT.specT env p j needR)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needR (RsPre env ret top regs m) (RsPost env ret top regs m) Whir.RingSwitchT.Out
      (Stop := AbortStop) := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have ep : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  have etr' : (tr top).toNat = top.toNat - 1112 := by tn
  have hP1 := hC.pO.1
  simp only [Layouts.Proof.byteSize] at hP1
  refine Isa.TContract.mono hrs (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold RsPre at hcp
    obtain ⟨e2, e10, e11, e14, ⟨c, hs⟩, hpt, hB, -, -⟩ := hcp
    have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
    have hnm : (env.next m).toNat ≤ (env.next M').toNat := hB.1.1.1
    unfold Whir.RingSwitchT.PreT
    rw [e2, e10, e11, e14]
    refine ⟨hB.2.1, hB.2.2.1, .inr ⟨by omega, by omega⟩, by rw [es]; omega, ⟨.inr (by rw [es, hsp]; omega),
      by omega⟩, by unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Transcript.byteSize]; rw [es, etr']; omega,
      by rw [hB.2.2.2]; unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Proof.byteSize]; rw [es]
         rcases hP1 with h | h <;> omega,
      Bus.GkrT.vecT_of (.inr ⟨by omega, by omega⟩) (by rw [ep]; omega) rfl
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) hpt,
      ⟨.inr (by rw [ep, hsp]; omega), by omega⟩,
      by unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Transcript.byteSize]; rw [ep, etr']; omega,
      by unfold Rv64mc.Spec.Transcript.Apart; rw [ep, es]; omega, ?_⟩
    obtain ⟨hb, hle, hc16⟩ := hs
    rcases Nat.eq_zero_or_pos (r .x13).toNat with h0 | h0
    · exact .inl h0
    · rcases hb with hb | ⟨hb1, hb2, hb3⟩
      · omega
      · unfold Env.Live at hb2
        exact .inr ⟨.inl ⟨hb1, by omega⟩, hb3⟩
  · have he2 := hpre.1.1.2
    have hcp := hpre.1.2.2.2.2.1
    unfold RsPre at hcp
    obtain ⟨e2, e10, -, e14, -, -, hB, hO, hR7⟩ := hcp
    have e2' : top' = sp top := he2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold Whir.RingSwitchT.PostT at hP
    rw [e14] at hP
    obtain ⟨hT, -, hP328, hok⟩ := hP
    have e336 : (tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = top.toNat - 776 := by
      simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega
    have hO' : ∀ a, Whir.RingSwitchT.Out r M' a → (top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 496) ∨
        (top.toNat - 1112 ≤ a.toNat ∧ a.toNat < top.toNat - 784) ∨ a.toNat = top.toNat - 776 := fun a h => by
      unfold Whir.RingSwitchT.Out InRange at h; rw [e10, e14] at h
      simp only [Layouts.Sponge.byteSize] at h
      rcases h with h | h | h
      · rw [es] at h; omega
      · rw [etr'] at h; omega
      · rw [h, e336]; omega
    obtain ⟨hB', hO'', rd, hb⟩ := base_call_b hB hO hC hlim hf hc hst
      (fun a h => by have := hO' a h; omega)
      (fun a h1 h2 => hf.getMem_above (by omega) (BitVec.le_def.1 h1) h2) hT hP328
    have hnx' : (env.next m').toNat ≤ env.heapEnd.toNat := hf.2.1
    have hR7' := hR7.keep hlim hf.1 hb fun b hb' => rd b (by omega) fun h => by have := hO' b h; omega
    unfold RsPost
    refine ⟨hB', hO'', hR7', fun hn => ?_⟩
    unfold Whir.RingSwitchT.OkW at hok
    rw [e10] at hok
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hok
    obtain ⟨v1, v2⟩ := hok hn
    have o1 := Bus.GkrT.vecOk_of v1
    have o2 := Bus.GkrT.vecOk_of v2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at o1 o2
    exact ⟨o1, o2⟩

/-- `committed`'s arguments at its call (label 609), sealed: the stack pointer, the slot `sp + 0x2c0`, the placements
    none or in a window and aligned, the frame objects, the ring weight's two vectors' words. -/
@[irreducible] def CmPreS (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551056#64 ∧
    ((r .x12).toNat = 0 ∨ (InWin env (r .x11) (24 * (r .x12).toNat) ∧ (r .x11).toNat % 8 = 0)) ∧
    BaseM env ret top regs m M' ∧ OpeningsT env M' (regs .x13) ∧ R7 env top regs M' (r .x22) ∧
    VecOk env M' (r .x24) (M'.getMem (top + 18446744073709551408#64)) (M'.getMem (top + 18446744073709551416#64)) ∧
    VecOk env M' (r .x25) (M'.getMem (top + 18446744073709551392#64)) (M'.getMem (top + 18446744073709551400#64))

/-- After `committed`, sealed: the frame objects and the ring weight's two vectors' words. -/
@[irreducible] def CmPostS (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (_M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ OpeningsT env m' (regs .x13) ∧ R7 env top regs m' (r .x22) ∧
    VecOk env m' (r .x24) (m'.getMem (top + 18446744073709551408#64)) (m'.getMem (top + 18446744073709551416#64)) ∧
    VecOk env m' (r .x25) (m'.getMem (top + 18446744073709551392#64)) (m'.getMem (top + 18446744073709551400#64))

/-- **`committed`'s contract at its call** (label 609), from `CmPreS` to `CmPostS`, by `cmSafe`. -/
theorem cm_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat}
    (hcm : HoldsT env p j needC (CmPre env) (fun _ _ _ _ => True) Rv64mc.Spec.Layout.Committed.Out)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needC (CmPreS env ret top regs m) (CmPostS env ret top regs m) Rv64mc.Spec.Layout.Committed.Out
      (Stop := AbortStop) := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  refine Isa.TContract.mono hcm (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, _⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h.elim)
  · unfold CmPreS at hcp
    obtain ⟨-, e10, hs, -⟩ := hcp
    unfold CmPre
    rw [e10]
    exact ⟨hs, .inr ⟨by omega, by omega⟩, by rw [es]; omega⟩
  · have he2 := hpre.1.1.2
    have hcp := hpre.1.2.2.2.2.1
    unfold CmPreS at hcp
    obtain ⟨e2, e10, -, hB, hO, hR7, v1, v2⟩ := hcp
    have e2' : top' = sp top := he2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hO' : ∀ a, Rv64mc.Spec.Layout.Committed.Out r M' a →
        top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 536 := fun a h => by
      unfold Rv64mc.Spec.Layout.Committed.Out InRange at h; rw [e10, es] at h
      simp only [Layouts.ResultPlacement.byteSize] at h; omega
    have hout : ∀ a, Rv64mc.Spec.Layout.Committed.Out r M' a →
        top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a h => by
      have := hO' a h; exact ⟨(Nat.sub_le_sub_left (by decide) _).trans this.1, by omega⟩
    have hnt : ∀ a, Rv64mc.Spec.Layout.Committed.Out r M' a →
        a.toNat + 8 ≤ top.toNat - 1112 ∨ top.toNat - 752 ≤ a.toNat := fun a h =>
      .inr ((Nat.sub_le_sub_left (by decide) _).trans (hO' a h).1)
    obtain ⟨hB', hO'', rd, hb⟩ := base_call_k hB hO hC hlim hf hc hst hout hnt
    have hR7' := hR7.keep hlim hf.1 hb fun b hb' => rd b (by omega) fun h => by have := hO' b h; omega
    have k : ∀ c : Word, top.toNat - 224 ≤ (top + c).toNat → (top + c).toNat < top.toNat - 192 →
        m'.getMem (top + c) = M'.getMem (top + c) := fun c h1 h2 =>
      rd _ (by omega) fun h => by have := hO' _ h; omega
    unfold CmPostS
    rw [k _ (by tn) (by tn), k _ (by tn) (by tn), k _ (by tn) (by tn), k _ (by tn) (by tn)]
    exact ⟨hB', hO'', hR7', v1.mono hf.1, v2.mono hf.1⟩

end Rv64mc.Proof.WalkT
