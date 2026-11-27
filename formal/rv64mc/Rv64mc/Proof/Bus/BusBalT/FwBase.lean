/-
  Rv64mc.Proof.Bus.BusBalT.FwBase

  What the framework and forms part of `verify_bus_balance` (instructions 364 to 477, `FwT`) shares: its four
  callees' contracts sealed at their calls (`gpow` through `gp_sealed`, `closure#2` through `fc_sealed`,
  `from_elem::<Form>` through `fe_sealed`, `from_elem::<Vec<Form>>` through `fv_sealed`, the latter at its second
  contract `FromElemVecFormFreshT`), and the forms' facts from `from_elem::<Vec<Form>>`'s result to `LInv`'s
  (`FormsOk`, `fsep_of`): every element empty of terms, each element's buffer at or above a bound `W`, so each piece
  of the forms is (`FSep`).

  ## Main definitions

  * `GpPre`, `FcPre`, `FcPost`, `FePre`, `FePost`, `FvPre`, `FvPost`, `FormsOk`

  ## Main results

  * `gp_sealed`, `fc_sealed`, `fe_sealed`, `fv_sealed`, `bufw`, `vecT_e`, `FormsOk.keep`, `fsep_of`, `FR.setT`,
    `hkeep_trans`
-/

import Rv64mc.Proof.Bus.BusBalT.Cuts
import Rv64mc.Proof.Bus.BusBalT.Bs2b
import Rv64mc.Proof.Bus.FrameworkT
import Rv64mc.Proof.Layout.FromElemFormT
import Rv64mc.Proof.Layout.FromElemVecFormFreshT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT ElemsT EmptyFormsT)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-! ## Frame and heap keeps -/

/-- `FR` over `[top - a, top - b)` across a store into the frame at `top + c` outside it, by `decide` on the
    offsets. -/
theorem FR.setT {a b : Nat} {X : MachineState} {c v : Word} (h1 : FR (top.toNat - a) (top.toNat - b) M X)
    (ht : 1152 ≤ top.toNat) (hc : 18446744073709550464 ≤ c.toNat)
    (hd : c.toNat + 8 + a ≤ 2 ^ 64 ∨ 2 ^ 64 ≤ c.toNat + b) :
    FR (top.toNat - a) (top.toNat - b) M (X.setMem (top + c) v) := by
  refine FR.set h1 ?_
  have := c.isLt
  have := top.isLt
  rw [BitVec.toNat_add]
  omega

/-- `HKeep` composed: what was allocated before `X` is kept to `Z`. -/
theorem hkeep_trans {X Y Z : MachineState} (h1 : HKeep env m X Y) (h2 : HKeep env m Y Z)
    (hn : (env.next X).toNat ≤ (env.next Y).toNat) : HKeep env m X Z :=
  fun a ha hb => (h2 a ha (by omega)).trans (h1 a ha hb)

/-- **A vector of `16`-byte elements' buffer**: empty, or allocated, in a window and aligned, for its length. -/
theorem bufw {a : Word} (h : VecT env M a 16) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    (M.getMem (a + 16#64)).toNat = 0 ∨
      (env.Live M (M.getMem (a + 8#64)) (16 * (M.getMem (a + 16#64)).toNat) ∧
        InWin env (M.getMem (a + 8#64)) (16 * (M.getMem (a + 16#64)).toNat) ∧
        (M.getMem (a + 8#64)).toNat % 8 = 0) := by
  have hb := (Layout.FormReprT.vecT_buf h).1
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hb
  rcases hb with h0 | ⟨h1, h2, h3⟩
  · exact .inl h0
  · unfold Env.Live at h2
    exact .inr ⟨by unfold Env.Live; omega, .inl ⟨h1, by omega⟩, h3⟩

/-- **An empty vector** (capacity and length `0`) of `s`-byte elements, its header in a window and aligned. -/
theorem vecT_e {v : Word} {s : Nat} (hw : InWin env v 24) (h8 : v.toNat % 8 = 0) (hc : M.getMem v = 0#64)
    (hl : M.getMem (v + 16#64) = 0#64) : VecT env M v s := by
  have hc0 : rvCapAt v = v := by simp [rvCapAt]
  refine ⟨hw, Runtime.VecReprT.RawVecT.of_empty (Runtime.MemsetT.InWin.sub hw (Nat.le_refl _)
    (by omega)) h8 (by rw [hc0]; exact hc), ?_⟩
  rw [Runtime.VecHdrT.vecLen_eq, hl]; exact Nat.zero_le _

/-! ## The calls, sealed -/

/-- `gpow`'s arguments, sealed: the stack pointer, `BaseM`. -/
@[irreducible] def GpPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ BaseM env ret top regs m M'

/-- **`gpow`'s contract at its call**, from `GpPre` to `DtPost` (it writes nothing of the caller's). -/
theorem gp_sealed {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgp : Layout.GpowT.specT env p j needG)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    HoldsT env p j needG (GpPre env ret top regs m) (DtPost env ret top regs m) (Stop := AbortStop) := by
  refine Isa.TContract.mono hgp (fun ret' top' r M' ⟨⟨he, h2', h3', h4', _, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', trivial, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, _⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h.elim)
  have he := hpre.1.1
  have hcp := hpre.1.2.2.2.2.1
  unfold GpPre at hcp
  obtain ⟨e2, hB⟩ := hcp
  have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
  subst e2'
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  exact ⟨⟨ha, hf, hst, dtPost_of hO hB hlim hf hc hst fun a h => hf.getMem_above (by omega) (BitVec.le_def.1 h)
    id⟩, hc⟩

/-- `closure#2`'s arguments, sealed: the stack pointer, the result's slot (`a0`) 24 bytes of the frame, the captures
    (`a1`) at `sp + 0x258` holding `sp + 0x1c8` (the weights), `sp + 0x210`, `sp + 0x1e0` (`memory`), `sp + 0x220`,
    `sp + 0x230`; the weights and `memory` vectors of `E`s; `BaseM`. -/
@[irreducible] def FcPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ FSlot top (r .x10) 24 ∧ r .x11 = top + 18446744073709551064#64 ∧
    M'.getMem (top + 18446744073709551064#64) = top + 18446744073709550920#64 ∧
    M'.getMem (top + 18446744073709551072#64) = top + 18446744073709550992#64 ∧
    M'.getMem (top + 18446744073709551080#64) = top + 18446744073709550944#64 ∧
    M'.getMem (top + 18446744073709551088#64) = top + 18446744073709551008#64 ∧
    M'.getMem (top + 18446744073709551096#64) = top + 18446744073709551024#64 ∧
    VecT env M' (top + 18446744073709550920#64) 16 ∧ VecT env M' (top + 18446744073709550944#64) 16 ∧
    BaseM env ret top regs m M'

/-- After `closure#2`, sealed: `BaseM`, the frame but the slot and the function's heap kept, the slot a vector of
    `E`s. -/
@[irreducible] def FcPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 24) M' m' ∧ HKeep env m M' m' ∧
    VecT env m' (r .x10) 16

/-- **`closure#2`'s contract at its call**, from `FcPre` to `FcPost`. -/
theorem fc_sealed {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfc : FrameworkT.specT env p j needF)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0) :
    HoldsT env p j needF (FcPre env ret top regs m) (FcPost env ret top regs m) FrameworkT.Out
      (Stop := AbortStop) := by
  refine Isa.TContract.mono hfc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FcPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, e11, c0, c1, c2, c3, c4, hW, hMe, hB⟩ := hcp
    have hnx := hB.1.1.2.1
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have fw : ∀ c : Word, 18446744073709550464 ≤ c.toNat → c.toNat ≤ 18446744073709551504 → c.toNat % 8 = 0 →
        (top + 18446744073709550464#64).toNat ≤ (top + c).toNat ∧ InWin env (top + c) 40 ∧
          (top + c).toNat % 8 = 0 := fun c h1 h2 h3 => by
      have hs := slot_nat hlim h1 (by omega)
      exact ⟨by omega, (frs hO hB hlim htop (a := top + c) (n := 40) hs.1 (by omega)).1, slot_al h16 h3⟩
    have w16 : ∀ c : Word, 18446744073709550464 ≤ c.toNat → c.toNat ≤ 18446744073709551504 → c.toNat % 8 = 0 →
        (top + 18446744073709550464#64).toNat ≤ (top + c).toNat ∧ InWin env (top + c) 16 ∧
          (top + c).toNat % 8 = 0 := fun c h1 h2 h3 => by
      obtain ⟨a, b, c⟩ := fw c h1 h2 h3
      exact ⟨a, b.sub (Nat.le_refl _) (by omega), c⟩
    have w24 : ∀ c : Word, 18446744073709550464 ≤ c.toNat → c.toNat ≤ 18446744073709551504 → c.toNat % 8 = 0 →
        (top + 18446744073709550464#64).toNat ≤ (top + c).toNat ∧ InWin env (top + c) 24 ∧
          (top + c).toNat % 8 = 0 := fun c h1 h2 h3 => by
      obtain ⟨a, b, c⟩ := fw c h1 h2 h3
      exact ⟨a, b.sub (Nat.le_refl _) (by omega), c⟩
    obtain ⟨hwS, -, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    unfold FrameworkT.PreT
    rw [e2, e11]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [c0, c1, c2, c3, c4]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    obtain ⟨a0, b0, d0⟩ := w24 18446744073709550920#64 (by decide) (by decide) (by decide)
    obtain ⟨a1, b1, d1⟩ := w16 18446744073709550992#64 (by decide) (by decide) (by decide)
    obtain ⟨a2, b2, d2⟩ := w24 18446744073709550944#64 (by decide) (by decide) (by decide)
    obtain ⟨a3, b3, d3⟩ := w16 18446744073709551008#64 (by decide) (by decide) (by decide)
    obtain ⟨a4, b4, d4⟩ := w16 18446744073709551024#64 (by decide) (by decide) (by decide)
    obtain ⟨a5, b5, d5⟩ := fw 18446744073709551064#64 (by decide) (by decide) (by decide)
    have q0 := bufw hW hnx
    have q2 := bufw hMe hnx
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at q0 q2
    exact ⟨by omega, hwS, al, a5, b5, d5, a0, b0, d0, q0, a1, b1, d1, a2, b2, d2, q2, a3, b3, d3, a4, b4, d4⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold FcPre at hcp
    obtain ⟨e2, hS, -, -, -, -, -, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold FcPost
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => by
        unfold FrameworkT.Out at h; simpa only [Layouts.Vec.byteSize] using h
    exact ⟨b, k1, k2, hP.1⟩

/-- `from_elem::<Form>`'s arguments, sealed: the stack pointer, the result's slot (`a0`) and the element (`a1`) 24
    bytes of the frame each, the element empty (capacity and length `0`), `BaseM`. -/
@[irreducible] def FePre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ FSlot top (r .x10) 24 ∧ FSlot top (r .x11) 24 ∧
    M'.getMem (r .x11) = 0#64 ∧ M'.getMem (r .x11 + 16#64) = 0#64 ∧ BaseM env ret top regs m M'

/-- After `from_elem::<Form>`, sealed: `BaseM`, the frame but the slot and the function's heap kept, its
    postcondition. -/
@[irreducible] def FePost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 24) M' m' ∧ HKeep env m M' m' ∧
    Layout.FromElemFormT.PostT env r M' r' m'

/-- **`from_elem::<Form>`'s contract at its call**, from `FePre` to `FePost`. -/
theorem fe_sealed {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfe : Layout.FromElemFormT.SpecT env p j needF)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needF (FePre env ret top regs m) (FePost env ret top regs m) SretVecOut (Stop := AbortStop) := by
  refine Isa.TContract.mono hfe (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FePre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, ⟨s1, s2, sal⟩, h0, h16, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    obtain ⟨hwA, hoA, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 24) s1 (by omega)
    unfold Layout.FromElemFormT.PreT SretPre
    rw [e2]
    exact ⟨hoS, hwS, al, hoA, vecT_e hwA sal h0 h16, by rw [Runtime.VecHdrT.vecLen_eq, h16]⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold FePre at hcp
    obtain ⟨e2, hS, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold FePost
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => by
        unfold SretVecOut at h; simpa only [Layouts.Vec.byteSize] using h
    exact ⟨b, k1, k2, hP⟩

/-- `from_elem::<Vec<Form>>`'s arguments, sealed: the stack pointer, the result's slot (`a0`) and the element (`a1`)
    24 bytes of the frame each, the element a `Vec<Form>`, `24 n` below `2^63`, `BaseM`. -/
@[irreducible] def FvPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ FSlot top (r .x10) 24 ∧ FSlot top (r .x11) 24 ∧
    VecFormT env M' (r .x11) ∧ (r .x12).toNat * 24 < 2 ^ 63 ∧ BaseM env ret top regs m M'

/-- After `from_elem::<Vec<Form>>`, sealed: `BaseM`, the frame but the slot and the function's heap kept, its second
    postcondition. -/
@[irreducible] def FvPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 24) M' m' ∧ HKeep env m M' m' ∧
    Layout.FromElemVecFormFreshT.PostT env r M' r' m'

/-- **`from_elem::<Vec<Form>>`'s second contract at its call**, from `FvPre` to `FvPost`. -/
theorem fv_sealed {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfv : Layout.FromElemVecFormFreshT.SpecT env p j needF)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needF (FvPre env ret top regs m) (FvPost env ret top regs m) SretVecOut (Stop := AbortStop) := by
  refine Isa.TContract.mono hfv (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FvPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, ⟨s1, s2, sal⟩, hV, h24, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    obtain ⟨-, hoA, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 24) s1 (by omega)
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    unfold Layout.FromElemVecFormT.PreT SretPre
    rw [e2]
    exact ⟨hoS, by omega, hwS, al, hoA, hV, h24⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold FvPre at hcp
    obtain ⟨e2, hS, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold FvPost
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => by
        unfold SretVecOut at h; simpa only [Layouts.Vec.byteSize] using h
    exact ⟨b, k1, k2, hP⟩

/-! ## The forms -/

/-- **The forms at `P`** (`n` `Vec<Form>`s), as `from_elem::<Vec<Form>>` leaves them: `ElemsT` with every element's
    `Form`s empty; the buffer, unless empty, and each element's buffer, unless empty, at or above `W`. -/
def FormsOk (env : Env) (W : Word) (M : MachineState) (P : Word) (n : Nat) : Prop :=
  ElemsT env True M P n ∧ (n = 0 ∨ W.toNat ≤ P.toNat) ∧
    ∀ i, i < n → (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat = 0 ∨
      W.toNat ≤ (vecPtr M (P + BitVec.ofNat 64 (24 * i))).toNat

/-- **`FormsOk` is kept** by a memory agreeing below `NEXT`, where the buffer lies, `NEXT` no lower. -/
theorem FormsOk.keep {W P : Word} {n : Nat} {M' : MachineState} (h : FormsOk env W M P n)
    (hP : n = 0 ∨ P.toNat + 24 * n ≤ (env.next M).toNat) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b) : FormsOk env W M' P n := by
  obtain ⟨hE, hb, hL⟩ := h
  rcases hP with h0 | hP
  · subst h0
    exact ⟨⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ i hi => absurd hi (Nat.not_lt_zero _)⟩, hb, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  refine ⟨hE.keep_below hP hn hk, hb, fun i hi => ?_⟩
  have hnx := (env.next M).isLt
  have e : (P + BitVec.ofNat 64 (24 * i)).toNat = P.toNat + 24 * i := toNat_add_ofNat (by omega)
  obtain ⟨ep, el⟩ := Layout.FromElemVecFormT.hdr_keep (M := M) (M' := M') (a := P + BitVec.ofNat 64 (24 * i))
    (by rw [e]; omega) fun b _ c2 => hk b (by rw [e] at c2; omega)
  rw [ep, el]
  exact hL i hi

/-- **`FormsOk` gives `LInv`'s forms facts** for a buffer `P` of `n` `Vec<Form>`s: their pieces `FSep` at or above
    `W`, and `BusFormsT`. -/
theorem fsep_of' {W P : Word} {n : Nat}
    (hP : n = 0 ∨ (0x10000000 ≤ P.toNat ∧ P.toNat + 24 * n ≤ (env.next M).toNat ∧ P.toNat % 8 = 0))
    (h : FormsOk env W M P n) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    FSep env W M P n ∧ BusFormsT env M P n := by
  obtain ⟨⟨hE1, hE2, hE3⟩, hb, hL⟩ := h
  have hnxl := (env.next M).isLt
  -- each element's `Form`s have no terms: capacity `0`, so length `0`
  have hF0 : ∀ i s, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      (vecCap M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s))).toNat = 0 ∧
        (vecLen M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s))).toNat = 0 := by
    intro i s hi hs
    have hc := hE3 trivial i hi s hs
    have hl := (Layout.FormReprT.vecT_buf ((hE1 i hi).1.2 s hs).1).2.1
    rw [hc] at hl
    exact ⟨by rw [hc]; rfl, Nat.eq_zero_of_le_zero hl⟩
  have hFF : ∀ i s b, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      ¬ FormFoot M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)) b := by
    intro i s b hi hs hf
    obtain ⟨c0, l0⟩ := hF0 i s hi hs
    rcases hf with h | ⟨t, ht, -⟩
    · unfold InRange at h; omega
    · omega
  refine ⟨⟨fun b hb' => ?_, fun i hi => (hE1 i hi).2, hE2, fun i s b hi hs hf => absurd hf (hFF i s b hi hs),
    fun i s i' s' b hi _ hs _ _ hf => absurd hf (hFF i s b hi hs)⟩, ?_, fun i hi => (hE1 i hi).1⟩
  · rcases hb' with h | ⟨i, hi, h⟩ | ⟨i, s, hi, hs, h⟩
    · unfold InRange at h
      rcases hP with h0 | ⟨-, h2, -⟩
      · omega
      rcases hb with h0 | h0
      · omega
      · omega
    · unfold InRange at h
      have hVi := (hE1 i hi).1.1
      have hBi := (Layout.FormReprT.vecT_buf hVi).1
      rcases hL i hi with h0 | h0
      · omega
      rcases hBi with h1 | ⟨-, h2, -⟩
      · omega
      · unfold Env.Live at h2; omega
    · exact absurd h (hFF i s b hi hs)
  · rcases hP with h0 | ⟨h1, h2, h3⟩
    · exact .inl h0
    · exact .inr ⟨.inl ⟨h1, by omega⟩, h3, h2⟩

/-- **`FormsOk` gives `LInv`'s forms facts** for the vector at `S`. -/
theorem fsep_of {W S : Word} (hV : VecT env M S 24)
    (h : FormsOk env W M (vecPtr M S) (vecLen M S).toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    FSep env W M (vecPtr M S) (vecLen M S).toNat ∧ BusFormsT env M (vecPtr M S) (vecLen M S).toNat := by
  refine fsep_of' ?_ h hnx
  rcases (Layout.FormReprT.vecT_buf hV).1 with h0 | ⟨h1, h2, h3⟩
  · exact .inl h0
  · unfold Env.Live at h2; exact .inr ⟨h1, by omega, h3⟩

end Rv64mc.Proof.Bus.BusBalT
