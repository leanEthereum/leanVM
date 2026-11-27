/-
  Rv64mc.Proof.WalkT.S9

  `walk`'s part `S9` (`s9`, template labels 665 to 690): from `I665`, the out-of-domain claim pushed onto the stack
  claims, to `I691`. When the vector is full, `RawVec::grow_one` (65) first, through `sealedG` (its `Out` shrunk to the
  stack claims' header, its post giving the moved elements' weights from `Grown`'s bytes); then the claim's six words
  stored at `ptr + 80 len` (tag `Eq`, the point's header from `sp + 0x50`, the value from `sp + 0x48`, `sp + 0x40`).
  `tail671` steps the stores from the join at label 671, and `fin691c` and `fin691` give `I691`: the buffer was
  allocated after `I665`'s `M0` (by `grow_one`, or the vector had room), so the stores keep `I665`'s frame from `M0`
  and `G.keep` gives `K`, `LayS` and `W3`; the pushed claim is
  an `Eq` weight whose point is the out-of-domain point (`W3`'s `VecOk`).

  ## Main definitions

  * `GPre`, `GPost`

  ## Main results

  * `sealedG`, `fin691`, `gne`, `fin691c`, `elt`, `st_ok`, `st_ok0`, `tail671`, `s9`
-/

import Rv64mc.Proof.WalkT.S8
import Rv64mc.Proof.Runtime.GrowOneT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt vecT_buf)
open Rv64mc.Proof.Whir.EvaluateBasisT (WeightT)
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (add_add add0 words_of_bytes wt_move wt_new)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- `grow_one`'s arguments at the one call, sealed: the stack pointer, the stack claims at `sp + 0x458`, the memory
    `M1`. -/
@[irreducible] def GPre (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551464#64 ∧ M' = M1

/-- What `S9` needs of `grow_one`'s return from `M1`: the stack claims `VecT`, the length kept, the capacity grown,
    the buffer allocated since `M1`, the first `len` elements' weights (moved from `M1`'s buffer). -/
@[irreducible] def GPost (env : Env) (top : Word) (M1 : MachineState) (_regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (M' : MachineState) : Prop :=
  VecT env M' (top + 18446744073709551464#64) 80 ∧
    vecLen M' (top + 18446744073709551464#64) = vecLen M1 (top + 18446744073709551464#64) ∧
    (vecCap M1 (top + 18446744073709551464#64)).toNat + 1 ≤ (vecCap M' (top + 18446744073709551464#64)).toNat ∧
    (env.next M1).toNat ≤ (vecPtr M' (top + 18446744073709551464#64)).toNat ∧
    ∀ j, j < (vecLen M1 (top + 18446744073709551464#64)).toNat →
      WeightT env M' (sp top) (vecPtr M' (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j))

/-- **`grow_one`'s contract at the one call**, from a memory `M1` where the stack claims are `VecT` with weights
    (`Scl`): `GPre` to `GPost`, writing only the stack claims' header. -/
theorem sealedG {p : Lprog (Op Reg) Reg} {j needG : Nat} {top : Word} {M1 : MachineState}
    (hg : GrowOneSpecT env Layouts.StackClaim.byteAlign Layouts.StackClaim.byteSize p j needG)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hV : VecT env M1 (top + 18446744073709551464#64) 80)
    (hS : Scl env M1 (sp top) (vecCap M1 (top + 18446744073709551464#64)) (vecPtr M1 (top + 18446744073709551464#64))
      (vecLen M1 (top + 18446744073709551464#64))) :
    HoldsT env p j needG (GPre top M1) (GPost env top M1) (fun _ _ b => Hdr top b) (Stop := AbortStop) := by
  have hlay := env.layout
  have e458 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := fw (by omega) rfl
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  refine Isa.TContract.mono hg (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold GPre at hcp
    obtain ⟨e2, e10, eM⟩ := hcp
    subst M'
    have hraw := hV.2.1
    obtain ⟨-, -, hb, hc⟩ := hV.2.1
    unfold Runtime.GrowAmortizedT.GrowPreT GrowPre
    rw [e10, e2]
    refine ⟨⟨⟨.inr (by rw [esp, e458]; omega), by simp only [Layouts.RawVecInner.byteSize]; omega⟩,
      by decide, by decide, by decide, ?_, hc⟩, hraw⟩
    rcases hb with h | ⟨-, h, -⟩
    · exact .inl h
    · exact .inr h
  · obtain ⟨⟨⟨-, he2⟩, -, -, hnx1, hcp, -⟩, hW1⟩ := hp
    unfold GPre at hcp
    obtain ⟨e2, e10, eM⟩ := hcp
    subst M'
    have et : top' = sp top := he2.symm.trans e2
    subst et
    obtain ⟨⟨hab, hfr, hst, ⟨hgc, hgf, hgb⟩, hraw⟩, hc⟩ := hq
    rw [e10] at hgc hgf hgb hraw
    rw [Runtime.GrowOne.rvCapAt_eq] at hgc hgf hgb
    rw [Runtime.GrowOne.rvPtrAt_eq] at hgf hgb
    simp only [Layouts.StackClaim.byteSize] at hgf hgb hraw
    rw [← Runtime.VecHdrT.vecPtr_eq M'', ← Runtime.VecHdrT.vecPtr_eq M1] at hgb
    rw [← Runtime.VecHdrT.vecPtr_eq M''] at hgf
    rw [← Runtime.VecHdrT.vecCap_eq M1 (top + 18446744073709551464#64),
      ← Runtime.VecHdrT.vecCap_eq M'' (top + 18446744073709551464#64)] at hgc
    rw [← Runtime.VecHdrT.vecCap_eq M'' (top + 18446744073709551464#64)] at hgf
    rw [← Runtime.VecHdrT.vecCap_eq M1 (top + 18446744073709551464#64)] at hgb
    obtain ⟨hf1', hf2'⟩ := hgf
    have hS2 := hS
    obtain ⟨hb1, hlc, hc1, hw1⟩ := hS2
    have e460 : (top + 18446744073709551464#64 + 8#64).toNat = top.toNat - 144 := by
      rw [BitVec.toNat_add, e458, BitVec.toNat_ofNat]; omega
    have e468 : (top + 18446744073709551464#64 + 16#64).toNat = top.toNat - 136 := by
      rw [BitVec.toNat_add, e458, BitVec.toNat_ofNat]; omega
    have hgo : ∀ b, GrowOut r M1 b → Hdr top b := fun b h => by
      unfold GrowOut at h
      rw [e10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at h
      unfold Hdr InRange
      rcases h with h | h <;> subst h
      · rw [e458]; omega
      · rw [e460, e458]; omega
    have hlen : M''.getMem (top + 18446744073709551464#64 + 16#64) =
        M1.getMem (top + 18446744073709551464#64 + 16#64) :=
      hfr.getMem_above (by omega) (by rw [esp, e468]; omega) fun h => by
        unfold GrowOut at h
        rw [e10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at h
        rcases h with h | h <;> have := congrArg BitVec.toNat h
        · rw [e468, e458] at this; omega
        · rw [e468, e460] at this; omega
    have hnx := hW1.next_ge
    have hnM : (env.next M1).toNat ≤ (env.next M'').toNat := hfr.1
    have hnE : (env.next M'').toNat ≤ env.heapEnd.toNat := hfr.2.1
    have hpa : (vecPtr M'' (top + 18446744073709551464#64)).toNat % 8 = 0 := by
      obtain ⟨-, -, hb', -⟩ := hraw
      rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecPtr_eq M'',
        ← Runtime.VecHdrT.vecCap_eq M'' (top + 18446744073709551464#64)] at hb'
      rcases hb' with h | ⟨-, -, h⟩
      · omega
      · exact h
    refine ⟨⟨hab, ⟨hfr.1, hfr.2.1, fun a ha => hfr.2.2 a fun hw => ha ?_⟩, hst, ?_⟩, hc⟩
    · rcases hw with hw | hw | hw | hw
      · exact .inl hw
      · exact .inr (.inl hw)
      · exact .inr (.inr (.inl hw))
      · exact .inr (.inr (.inr (hgo a hw)))
    unfold GPost
    refine ⟨⟨hV.1, hraw, ?_⟩, hlen, hgc, hf1', fun j hj => ?_⟩
    · show (M''.getMem (top + 18446744073709551464#64 + 16#64)).toNat ≤ _
      rw [hlen]; exact Nat.le_trans hlc (by omega)
    · have hcj : j < (vecCap M1 (top + 18446744073709551464#64)).toNat := by omega
      obtain ⟨hp1, hp2, hp3⟩ := hb1.resolve_left (by omega)
      unfold Env.Live at hp2
      have hjc : 80 * j + 80 ≤ (vecCap M1 (top + 18446744073709551464#64)).toNat * 80 := by omega
      have ew : (vecPtr M'' (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j)).toNat =
          (vecPtr M'' (top + 18446744073709551464#64)).toNat + 80 * j := toNat_add_ofNat (by omega)
      refine wt_move (hw1 j hj) (.inl ⟨by rw [ew]; omega, by rw [ew]; omega⟩) (by rw [ew]; omega)
        ⟨.inl (by rw [ew]; omega), by rw [ew]; omega⟩ (fun c hc hc8 => ?_) hnM
      rw [add_add, add_add]
      exact words_of_bytes hpa hp3 (by omega) (by omega) hgb (by omega) (by omega)

/-- **`I691` after the claim's stores**: from `M0` where `G` holds and a memory `X` changed since only in the stack
    claims' header and what was allocated (the buffer, allocated after `M0`, with room for one more after `n` weights),
    a memory `X'` that differs from `X` only in the claim's `80` bytes at `ptr + 80 n`, holding an `Eq` tag and the
    out-of-domain point's header. -/
theorem fin691 {ret top n : Word} {regs R' : Reg → Word} {m M0 X X' : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m) (hG0 : G env ret top regs m M0)
    (hf : env.Frame (sp top) (Hdr top) M0 X) (hc : X.code = M0.code)
    (hV : VecT env X (top + 18446744073709551464#64) 80)
    (hE : ∀ j, j < n.toNat →
      WeightT env X (sp top) (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j)))
    (hn : n.toNat + 1 ≤ (vecCap X (top + 18446744073709551464#64)).toNat)
    (hfr : (env.next M0).toNat ≤ (vecPtr X (top + 18446744073709551464#64)).toNat)
    (hk : ∀ b : Word, (b.toNat < (vecPtr X (top + 18446744073709551464#64)).toNat + 80 * n.toNat ∨
      (vecPtr X (top + 18446744073709551464#64)).toNat + 80 * n.toNat + 80 ≤ b.toNat) → X'.getMem b = X.getMem b)
    (h0 : X'.getMem (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * n.toNat)) =
      0x8000000000000000#64)
    (h8 : X'.getMem (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * n.toNat) + 8#64) =
      X.getMem (top + 18446744073709550432#64))
    (h16 : X'.getMem (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * n.toNat) + 16#64) =
      X.getMem (top + 18446744073709550440#64))
    (h24 : X'.getMem (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * n.toNat) + 24#64) =
      X.getMem (top + 18446744073709550448#64))
    (hnx : env.next X' = env.next X) (hc' : X'.code = X.code) (hst' : env.Static X')
    (hR2 : R' .x2 = sp top) (hR8 : R' .x8 = regs .x10) (hR21 : R' .x21 = vecPtr X (top + 18446744073709551464#64))
    (hR22 : R' .x22 = n + 1#64) (hR23 : R' .x23 = 18446744073709551615#64) :
    I691 env ret top regs m R' X' := by
  have hlay := env.layout
  have e458 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := fw (by omega) rfl
  have e50 : (top + 18446744073709550432#64).toNat = top.toNat - 1184 := fw (by omega) rfl
  have e58 : (top + 18446744073709550440#64).toNat = top.toNat - 1176 := fw (by omega) rfl
  have e60 : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := fw (by omega) rfl
  have hV' := hV
  obtain ⟨-, ⟨-, -, hb, hc63⟩, -⟩ := hV'
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecPtr_eq X,
    ← Runtime.VecHdrT.vecCap_eq X (top + 18446744073709551464#64)] at hb
  rw [Runtime.GrowOne.rvCapAt_eq, ← Runtime.VecHdrT.vecCap_eq X (top + 18446744073709551464#64)] at hc63
  obtain ⟨hp1, hp2, hp3⟩ := hb.resolve_left (by omega)
  unfold Env.Live at hp2
  have hnE : (env.next X).toNat ≤ env.heapEnd.toNat := hf.2.1
  have hf' : env.Frame (sp top) (Hdr top) M0 X' := by
    refine ⟨by rw [hnx]; exact hf.1, by rw [hnx]; exact hf.2.1, fun a ha => ?_⟩
    have ha' : ¬ env.MayWrite (sp top) (Hdr top) M0 X a := by unfold Env.MayWrite at ha ⊢; rw [hnx] at ha; exact ha
    rw [hk a ?_]
    · exact hf.2.2 a ha'
    · rcases Nat.lt_or_ge a.toNat (env.next M0).toNat with h | h
      · exact .inl (by omega)
      · rcases Nat.lt_or_ge a.toNat (env.next X).toNat with h' | h'
        · exact absurd (.inr (.inl ⟨h, h'⟩)) ha'
        · exact .inr (by omega)
  obtain ⟨hB, hP, hL, hW⟩ := G.keep hlim hC hG0 hf' (hc'.trans hc) hst'
  have kS : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → X'.getMem b = X.getMem b := fun b h =>
    hk b (.inr (by omega))
  have hcap : vecCap X' (top + 18446744073709551464#64) = vecCap X (top + 18446744073709551464#64) := by
    rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq]; exact kS _ (by rw [e458]; omega)
  have hn1 : (n + 1#64).toNat = n.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  refine ⟨⟨hR2, hR8, hB, hP⟩, hL, hW, ?_, hR23⟩
  rw [hR21, hR22, hcap]
  refine ⟨hb.mono (by rw [hnx]), by rw [hn1]; exact hn, hc63, fun j hj => ?_⟩
  rw [hn1] at hj
  have ew : (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j)).toNat =
      (vecPtr X (top + 18446744073709551464#64)).toNat + 80 * j := toNat_add_ofNat (by omega)
  have hwin : InWin env (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j)) 64 :=
    .inl ⟨by rw [ew]; omega, by rw [ew]; omega⟩
  have hal : (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j)).toNat % 8 = 0 := by
    rw [ew]; omega
  have hown : env.Owned X' (sp top) (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j)) 64 :=
    ⟨.inl (by rw [ew, hnx]; omega), by rw [ew]; omega⟩
  rcases Nat.lt_or_ge j n.toNat with hjn | hjn
  · refine wt_move (hE j hjn) hwin hal hown (fun c hc hc8 => hk _ (.inl ?_)) (by rw [hnx])
    rw [add_add, toNat_add_ofNat (by omega)]; omega
  · have hj' : j = n.toNat := by omega
    subst hj'
    have hd8 : (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * n.toNat) + 8#64).toNat =
        (vecPtr X (top + 18446744073709551464#64)).toNat + 80 * n.toNat + 8 := by
      rw [toNat_add_ofNat (by omega), ew]
    refine wt_new hwin hal hown h0 ?_ (by rw [hnx]; exact hnE)
    have hvok := hW.2.2.1
    rw [kS _ (by rw [e50]; omega), kS _ (by rw [e58]; omega), kS _ (by rw [e60]; omega)] at hvok
    refine Bus.GkrT.vecT_of (.inl ⟨by rw [hd8]; omega, by rw [hd8]; omega⟩) (by rw [hd8]; omega) h8 ?_ ?_ hvok
    · rw [BitVec.add_assoc]; exact h16
    · rw [BitVec.add_assoc]; exact h24

/-- A store, read at another address. -/
theorem gne {Y : MachineState} {a b v : Word} (h : b.toNat ≠ a.toNat) : (Y.setMem a v).getMem b = Y.getMem b :=
  MachineState.getMem_setMem_ne (Tactic.ne_of_toNat h)

/-- **`fin691` at the template's six stores** at `d`: the tag, the point's header read from `sp + 0x50`, `0x58`,
    `0x60` through the earlier stores, and the value's two words. -/
theorem fin691c {ret top n d v0 v1 v2 v3 v4 v5 : Word} {regs R' : Reg → Word} {m M0 X : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m) (hG0 : G env ret top regs m M0)
    (hf : env.Frame (sp top) (Hdr top) M0 X) (hc : X.code = M0.code) (hst : env.Static X)
    (hV : VecT env X (top + 18446744073709551464#64) 80)
    (hE : ∀ j, j < n.toNat →
      WeightT env X (sp top) (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j)))
    (hn : n.toNat + 1 ≤ (vecCap X (top + 18446744073709551464#64)).toNat)
    (hfr : (env.next M0).toNat ≤ (vecPtr X (top + 18446744073709551464#64)).toNat)
    (hd : d = vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * n.toNat))
    (hv0 : v0 = 0x8000000000000000#64) (hv1 : v1 = (X.setMem d v0).getMem (top + 18446744073709550432#64))
    (hv2 : v2 = ((X.setMem d v0).setMem (d + 8#64) v1).getMem (top + 18446744073709550440#64))
    (hv3 : v3 = (((X.setMem d v0).setMem (d + 8#64) v1).setMem (d + 16#64) v2).getMem
      (top + 18446744073709550448#64))
    (hR2 : R' .x2 = sp top) (hR8 : R' .x8 = regs .x10) (hR21 : R' .x21 = vecPtr X (top + 18446744073709551464#64))
    (hR22 : R' .x22 = n + 1#64) (hR23 : R' .x23 = 18446744073709551615#64) :
    I691 env ret top regs m R' ((((((X.setMem d v0).setMem (d + 8#64) v1).setMem (d + 16#64) v2).setMem
      (d + 24#64) v3).setMem (d + 64#64) v4).setMem (d + 72#64) v5) := by
  have hlay := env.layout
  have e50 : (top + 18446744073709550432#64).toNat = top.toNat - 1184 := fw (by omega) rfl
  have e58 : (top + 18446744073709550440#64).toNat = top.toNat - 1176 := fw (by omega) rfl
  have e60 : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := fw (by omega) rfl
  have hV' := hV
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hV'
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecPtr_eq X,
    ← Runtime.VecHdrT.vecCap_eq X (top + 18446744073709551464#64)] at hb
  obtain ⟨-, hp2, -⟩ := hb.resolve_left (by omega)
  unfold Env.Live at hp2
  have hnE : (env.next X).toNat ≤ env.heapEnd.toNat := hf.2.1
  have ed : d.toNat = (vecPtr X (top + 18446744073709551464#64)).toNat + 80 * n.toNat := by
    rw [hd]; exact toNat_add_ofNat (by omega)
  have dk : ∀ k : Nat, k < 80 → (d + BitVec.ofNat 64 k).toNat = d.toNat + k := fun k hk => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have d8 := dk 8 (by omega)
  have d16 := dk 16 (by omega)
  have d24 := dk 24 (by omega)
  have d64 := dk 64 (by omega)
  have d72 := dk 72 (by omega)
  have g1 : v1 = X.getMem (top + 18446744073709550432#64) := by rw [hv1, gne (by omega)]
  have g2 : v2 = X.getMem (top + 18446744073709550440#64) := by
    rw [hv2, gne (by rw [d8]; omega), gne (by omega)]
  have g3 : v3 = X.getMem (top + 18446744073709550448#64) := by
    rw [hv3, gne (by rw [d16]; omega), gne (by rw [d8]; omega), gne (by omega)]
  have hk : ∀ b : Word, (b.toNat < d.toNat ∨ d.toNat + 80 ≤ b.toNat) →
      ((((((X.setMem d v0).setMem (d + 8#64) v1).setMem (d + 16#64) v2).setMem (d + 24#64) v3).setMem
        (d + 64#64) v4).setMem (d + 72#64) v5).getMem b = X.getMem b := fun b h => by
    rw [gne (by rw [d72]; omega), gne (by rw [d64]; omega), gne (by rw [d24]; omega), gne (by rw [d16]; omega),
      gne (by rw [d8]; omega), gne (by omega)]
  subst hd
  refine fin691 hlim hC hG0 hf hc hV hE hn hfr (fun b h => hk b (by rw [ed]; exact h)) ?_ ?_ ?_ ?_ ?_
    (by simp only [MachineState.code_setMem]) (env.static_frame _ _ (fun a h1 _ => hk a (.inr (by omega))) hst)
    hR2 hR8 hR21 hR22 hR23
  · rw [gne (by rw [d72]; omega), gne (by rw [d64]; omega), gne (by rw [d24]; omega), gne (by rw [d16]; omega),
      gne (by rw [d8]; omega), MachineState.getMem_setMem_eq, hv0]
  · rw [gne (by rw [d72, d8]; omega), gne (by rw [d64, d8]; omega), gne (by rw [d24, d8]; omega),
      gne (by rw [d16, d8]; omega), MachineState.getMem_setMem_eq, g1]
  · rw [gne (by rw [d72, d16]; omega), gne (by rw [d64, d16]; omega), gne (by rw [d24, d16]; omega),
      MachineState.getMem_setMem_eq, g2]
  · rw [gne (by rw [d72, d24]; omega), gne (by rw [d64, d24]; omega), MachineState.getMem_setMem_eq, g3]
  · exact hk env.nextAddr (.inr (by rw [ed]; omega))

/-- The claim's offset `80 len`, as the template computes it (`len << 6 + len << 4`). -/
theorem elt {P L : Word} (h : P.toNat + 80 * L.toNat < 2 ^ 64) :
    (P + (L <<< 6 + L <<< 4)).toNat = P.toNat + 80 * L.toNat := by
  have hL : (L <<< 6 + L <<< 4).toNat = 80 * L.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_add, hL]; omega

/-- A store of the claim's word at `k`: in the heap window, aligned. -/
theorem st_ok {P L : Word} (h1 : 0x10000000 ≤ P.toNat) (h2 : P.toNat + 80 * L.toNat + 80 ≤ 0x78000000)
    (h3 : P.toNat % 8 = 0) {k : Nat} (hk : k + 8 ≤ 80) (hk8 : k % 8 = 0) :
    inWindow (P + (L <<< 6 + L <<< 4) + BitVec.ofNat 64 k) 8 = true ∧
      (P + (L <<< 6 + L <<< 4) + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have e := elt (P := P) (L := L) (by omega)
  have e' : (P + (L <<< 6 + L <<< 4) + BitVec.ofNat 64 k).toNat = P.toNat + 80 * L.toNat + k := by
    rw [toNat_add_ofNat (by omega), e]
  rw [e', inWindow_iff]; omega

/-- The store of the claim's tag: in the heap window, aligned. -/
theorem st_ok0 {P L : Word} (h1 : 0x10000000 ≤ P.toNat) (h2 : P.toNat + 80 * L.toNat + 80 ≤ 0x78000000)
    (h3 : P.toNat % 8 = 0) :
    inWindow (P + (L <<< 6 + L <<< 4)) 8 = true ∧ (P + (L <<< 6 + L <<< 4)).toNat % 8 = 0 := by
  have e := elt (P := P) (L := L) (by omega)
  rw [e, inWindow_iff]; omega

/-- **From label 671 to `I691`**: the claim's stores into a buffer with room, allocated after `M0`. -/
theorem tail671 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs R1 : Reg → Word} {m M0 X : MachineState}
    (g691 : Goes env p i Q ret top rest regs m 1382 I691)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hWX : Windows env top X)
    (hC : Ctx env top regs m)
    (hG0 : G env ret top regs m M0) (hf : env.Frame (sp top) (Hdr top) M0 X) (hc : X.code = M0.code)
    (hst : env.Static X) (hV : VecT env X (top + 18446744073709551464#64) 80)
    (hE : ∀ j, j < (R1 .x22).toNat →
      WeightT env X (sp top) (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j)))
    (hn : (R1 .x22).toNat + 1 ≤ (vecCap X (top + 18446744073709551464#64)).toNat)
    (hfr : (env.next M0).toNat ≤ (vecPtr X (top + 18446744073709551464#64)).toNat)
    (hR2 : R1 .x2 = top + 18446744073709550352#64) (hR8 : R1 .x8 = regs .x10) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1342, ret, top⟩ :: rest, R1, X⟩ := by
  have hlay := env.layout
  have e472 : top + 18446744073709551464#64 + 8#64 = top + 18446744073709551472#64 := by
    rw [BitVec.add_assoc]; rfl
  have hV' := hV
  obtain ⟨-, ⟨-, -, hb, hc63⟩, -⟩ := hV'
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq,
    ← Runtime.VecHdrT.vecCap_eq X (top + 18446744073709551464#64)] at hb
  rw [Runtime.GrowOne.rvCapAt_eq, ← Runtime.VecHdrT.vecCap_eq X (top + 18446744073709551464#64)] at hc63
  obtain ⟨hp1, hp2, hp3⟩ := hb.resolve_left (by omega)
  unfold Env.Live at hp2
  rw [e472] at hp1 hp2 hp3
  have hnE : (env.next X).toNat ≤ env.heapEnd.toNat := hf.2.1
  have hhe := hWX.heapEnd_le
  have hP2 : (X.getMem (top + 18446744073709551472#64)).toNat + 80 * (R1 .x22).toNat + 80 ≤ 0x78000000 := by
    omega
  have hP2' : (X.getMem (top + 18446744073709551472#64)).toNat + 80 * (R1 .x22).toNat + 80 ≤
      (env.next X).toNat := by omega
  clear hp2 hb hc63
  replace hG0 := fun (_ : True) => hG0
  replace hC := fun (_ : True) => hC
  replace hV := fun (_ : True) => hV
  replace hE := fun (_ : True) => hE
  replace hf := fun (_ : True) => hf
  replace hfr := fun (_ : True) => hfr
  rv_introT hR2
  rv_symT hp stop [1382] with [hlim]
  rotate_right
  · have hd := elt (P := X.getMem (top + 18446744073709551472#64)) (L := R1 .x22) (by omega)
    refine g691 _ _ (fin691c hlim (hC trivial) (hG0 trivial) (hf trivial) hc hst (hV trivial) (hE trivial) hn
      (hfr trivial) ?_ rfl rfl rfl rfl rfl hR8 ?_ rfl rfl)
    · apply BitVec.eq_of_toNat_eq
      rw [hd, Runtime.VecHdrT.vecPtr_eq, e472, toNat_add_ofNat (by omega)]
    · rw [Runtime.VecHdrT.vecPtr_eq, e472]; rfl
  · exact (st_ok0 hp1 hP2 hp3).1
  · exact (st_ok0 hp1 hP2 hp3).2
  · exact (st_ok (k := 8) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 8) hp1 hP2 hp3 (by decide) (by decide)).2
  · exact (st_ok (k := 16) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 16) hp1 hP2 hp3 (by decide) (by decide)).2
  · exact (st_ok (k := 24) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 24) hp1 hP2 hp3 (by decide) (by decide)).2
  · exact (st_ok (k := 64) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 64) hp1 hP2 hp3 (by decide) (by decide)).2
  · exact (st_ok (k := 72) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 72) hp1 hP2 hp3 (by decide) (by decide)).2

/-- **`S9`**: the out-of-domain claim pushed onto the stack claims (after `grow_one` when full), to `I691`. -/
theorem s9 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hg : GrowOneSpecT env Layouts.StackClaim.byteAlign Layouts.StackClaim.byteSize p
      L.rawVecTStackWeightEE_GrowOne.idx needG) : S9 env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g691 : Goes env p i Q ret top rest regs m 1382 I691 := houts (1382, I691) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  obtain ⟨⟨hR, h8, hB, -⟩, -, -, hV, hS, M0, hG0, hf0, hfr0⟩ := hI
  have hs := sealedG hg hlim hV hS
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  replace hG0 := fun (_ : True) => hG0
  replace hC := fun (_ : True) => hC
  replace hV := fun (_ : True) => hV
  replace hS := fun (_ : True) => hS
  replace hf0 := fun (_ : True) => hf0
  replace hfr0 := fun (_ : True) => hfr0
  replace hB := fun (_ : True) => hB
  clear hR houts
  rv_introT hR'
  rv_symT hp stop [1342] with [hL, hlim] using [hs]
  all_goals
    have hB := hB trivial
    have hG0 := hG0 trivial
    have hS := hS trivial
    have hf0 := hf0 trivial
    have hcM : M.code = M0.code := hB.1.2.1.trans hG0.1.1.2.1.symm
    have hlenE : vecLen M (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551480#64) := by
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
    have hcapE : vecCap M (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551464#64) :=
      Runtime.VecHdrT.vecCap_eq _ _
    have hlc := hS.2.1
    rw [hlenE, hcapE] at hlc
  · refine tail671 p i L hp g691 hlim hal (hW.after hB.1.2.1 hB.1.1.1) (hC trivial) hG0 hf0 hcM hst (hV trivial)
      (fun j hj => hS.2.2.2 j (by rw [hlenE]; exact hj)) ?_ ((hfr0 trivial) ?_) rfl h8
    · have hne : (M.getMem (top + 18446744073709551480#64)).toNat ≠
          (M.getMem (top + 18446744073709551464#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
      show (M.getMem (top + 18446744073709551480#64)).toNat + 1 ≤ _
      rw [hcapE]; omega
    · have hne : (M.getMem (top + 18446744073709551480#64)).toNat ≠
          (M.getMem (top + 18446744073709551464#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
      rw [hlenE, hcapE]; omega
  · unfold GPre; exact ⟨rfl, rfl, rfl⟩
  · unfold GPost at hret1_16
    obtain ⟨hV1, -, hcap1, hfr1, hw1⟩ := hret1_16
    have hf1 : env.Frame (sp top) (Hdr top) M0 m1 :=
      Env.Frame.trans hf0 hret1_14 (Nat.le_refl _) fun a h => .inr (.inr (.inr h))
    refine tail671 p i L hp g691 hlim hal (hW.after (hret1_17.trans hB.1.2.1) (by
        have := hB.1.1.1; have := hret1_14.1; omega)) (hC trivial) hG0 hf1 (hret1_17.trans hcM) hret1_15 hV1
      (fun j hj => hw1 j (by rw [hlenE]; exact hj)) ?_ (by have := hf0.1; have := hret1_14.1; omega) rfl h8
    show (M.getMem (top + 18446744073709551480#64)).toNat + 1 ≤ _
    rw [hcapE] at hcap1
    rw [hc]; exact hcap1

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.s9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s9
