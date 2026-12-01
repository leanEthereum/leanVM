/-
  Rv64mc.Proof.Bus.BusBalW.Head.C2Defs

  The joins of `verify_bus_balance`'s head with values from the third claim (instruction 182) to the bytecode's share
  (instruction 266), beside `BusBalT`'s (`PAInv`, `PSInv`, `PCInv`, `C2Inv`): the head's values `XV` (the run, the
  transcript, `VF`, `B3`, the claims so far `CV`, the buffers apart from the claims' buffer `VAp`, the point's buffer
  allocated) and the claim the closure built at `sp + 0x2c8` (`SC`). The calls' functional contracts sealed: the
  claim closure over `ColumnClaimW.FnT` (`cc_sealedF`), `index_mle` over `IndexMleOwnT.specT` at the point's prefix
  of the length passed (`imF`). `XV` and `SC` are kept by a call writing neither the frame's words they read nor the
  heap below `NEXT` (`XV.keepT`, `SC.keepT`).

  ## Main definitions

  * `cP`, `cE`, `XV`, `SC`, `cl2`, `cl3`, `cs2`, `PAF`, `PSF`, `PCF`, `PDF`, `CcPreF`, `CcPostF`

  ## Main results

  * `claimsOf_eq`, `VAp.of_le`, `XV.keepT`, `SC.keepT`, `CV.grownT`, `SC.grown`, `XV.grown`, `cc_sealedF`, `imF`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.C1
import Rv64mc.Proof.Bus.BusBalT.Cl2e
import Rv64mc.Proof.Bus.ColumnClaimW

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BaseM Ctx FR BLA PAInv PSInv PCInv C2Inv CcPre CcPost FSlot frs slot_post)
open Rv64mc.Proof.Transcript.TranscriptReprT (OwnedT)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- The claims' buffer's pointer, as a number. -/
abbrev cP (top : Word) (M : MachineState) : Nat := (vecPtr M (top + 18446744073709550968#64)).toNat

/-- The claims' buffer's end, as a number. -/
abbrev cE (top : Word) (M : MachineState) : Nat := cP top M + 48 * (vecCap M (top + 18446744073709550968#64)).toNat

/-- **The head's values with the claims `cs`**: the run from `tc`, the transcript, `VF`, `B3`, the claims `CV`, the
    buffers apart from the claims' buffer, the point's buffer allocated. -/
def XV (env : Env) (a : Arg) (regs : Reg → Word) (top : Word) (M : MachineState) (v : V1) (tc : Model.TState)
    (cs : List ColumnClaim) : Prop :=
  a.G = (fromShare a.l a.bc v).run tc ∧ TrF env a regs M tc ∧ VF env top M v ∧ B3 env a top M ∧ CV env top M cs ∧
    VAp a top M v (cP top M) (cE top M) ∧ env.Live M (M.getMem (top + 18446744073709550704#64)) (16 * v.point.length)

/-- **The claim `c` the closure built at `sp + 0x2c8`**, its point apart from the claims' buffer. -/
def SC (env : Env) (top : Word) (M : MachineState) (c : ColumnClaim) : Prop :=
  Spec.Bus.ColumnClaimAt env M (top + 18446744073709551176#64) c ∧
    ClAp M (top + 18446744073709551176#64) c (cP top M) (cE top M)

/-- The third claim. -/
def cl2 (a : Arg) (v : V1) : ColumnClaim := ⟨2, v.point.take a.l.logMemory, v.memoryFinal⟩

/-- The fourth claim. -/
def cl3 (a : Arg) (v : V1) : ColumnClaim := ⟨3, v.point.take a.l.logBytecode, v.bytecodeFinal⟩

/-- The first two claims. -/
abbrev cs2 (a : Arg) (v : V1) : List ColumnClaim := TryMapW.claimsOf (v.point.take a.l.logMemory) v.memory

theorem claimsOf_eq (a : Arg) (v : V1) : claimsOf a.l v = cs2 a v ++ [cl2 a v] ++ [cl3 a v] := rfl

/-- **Before the third claim's stores with values** (instruction 197). -/
def PAF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PAInv env ret top regs m R M ∧ ∃ v tc, XV env a regs top M v tc (cs2 a v) ∧ SC env top M (cl2 a v)

/-- **At the fourth claim with values** (instruction 218). -/
def PSF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PSInv env ret top regs m R M ∧ ∃ v tc, XV env a regs top M v tc (cs2 a v ++ [cl2 a v])

/-- **Before the fourth claim's stores with values** (instruction 234). -/
def PCF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PCInv env ret top regs m R M ∧ ∃ v tc, XV env a regs top M v tc (cs2 a v ++ [cl2 a v]) ∧ SC env top M (cl3 a v)

/-- **Before the two `index_mle`s with values** (instruction 253). -/
def PDF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  C2Inv env ret top regs m R M ∧ ∃ v tc, XV env a regs top M v tc (claimsOf a.l v)

variable {env : Env} {top : Word} {M X : MachineState} {lo hi : Nat}

/-- **`VAp` of memory older than `lo`**: the head's and the bus layouts' buffers none or below `NEXT ≤ lo`. -/
theorem VAp.of_le {a : Arg} {v : V1} (hV : VF env top M v) (hB : B3 env a top M) (hlo : (env.next M).toNat ≤ lo) :
    VAp a top M v lo hi :=
  ⟨Ap.of_liveE hV.1.2 hlo, Ap.of_liveE hV.2.2.2.1.2 hlo, Ap.of_liveE hV.2.2.2.2.1.2 hlo,
    Ap.of_liveE hV.2.2.2.2.2.1.2 hlo, fun j hj => ⟨Ap.of_liveE (hB j hj).2.2.2.2.1 hlo,
      Ap.of_liveE (hB j hj).2.2.2.2.2 hlo⟩⟩

/-- **`XV` kept by a call** writing neither `[sp + 0xa0, sp + 0x210)` nor the heap below `NEXT` nor above `top`. -/
theorem XV.keepT {ret : Word} {regs : Reg → Word} {m : MachineState} {a : Arg} {v : V1} {tc : Model.TState}
    {cs : List ColumnClaim} (h : XV env a regs top M v tc cs) (hA : PreA env a regs m) (hx2 : regs .x2 = top)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hB : BaseM env ret top regs m M)
    (hk : FR (top.toNat - 1152 + 160) (top.toNat - 1152 + 528) M X) (ht : TrK env top M X) :
    XV env a regs top X v tc cs := by
  obtain ⟨hG, hT, hV, hB3, hcv, hap, hpl⟩ := h
  have hh : HB env M X := ⟨ht.1, fun b hb => ht.2 b (.inl hb)⟩
  have := top.isLt
  have k : ∀ lo' hi' : Nat, top.toNat - 1152 + 160 ≤ lo' → hi' ≤ top.toNat - 1152 + 528 → FR lo' hi' M X :=
    fun lo' hi' h1 h2 x h3 h4 => hk x (by omega) (by omega)
  have w : ∀ c : Nat, c < 24 → X.getMem (top + 18446744073709550968#64 + BitVec.ofNat 64 c) =
      M.getMem (top + 18446744073709550968#64 + BitVec.ofNat 64 c) := fun c hc =>
    hk _ (by rw [toNat_add_ofNat (by tn)]; tn) (by rw [toNat_add_ofNat (by tn)]; tn)
  have eP : vecPtr X (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64) := w 8 (by omega)
  have eC : vecCap X (top + 18446744073709550968#64) = vecCap M (top + 18446744073709550968#64) := by
    rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq]; exact hk _ (by tn) (by tn)
  have eL : vecLen X (top + 18446744073709550968#64) = vecLen M (top + 18446744073709550968#64) := w 16 (by omega)
  refine ⟨hG, ⟨tr_step hA hx2 hC (by omega) hB hT.1 ht, hT.2⟩,
    hV.keep (by omega) (k _ _ (by omega) (by omega)) (k _ _ (by omega) (by omega)) hh,
    b3_keep hB3 (by omega) (fun x h1 h2 => hk x (by omega) (by omega)) hh.1 hh.2,
    hcv.keepO (lo := cE top M) (hi := cE top M) eP eC eL (by have := hcv.2.1; simp only [cE, cP]; omega)
      (Nat.le_refl _) hh.ho, ?_, ?_⟩
  · unfold cE cP
    rw [eP, eC]
    exact hap.keep (by omega) (k _ _ (by omega) (by omega)) (k _ _ (by omega) (by omega))
      (k _ _ (by omega) (by omega))
  · rw [hk _ (by tn) (by tn)]; unfold Env.Live at hpl ⊢; have := ht.1; omega

/-- **`SC` kept by a call** writing neither the slot, the claims' header nor the heap below `NEXT`. -/
theorem SC.keepT {c : ColumnClaim} (h : SC env top M c) (hlim : 1152 ≤ top.toNat)
    (hk1 : FR (top.toNat - 1152 + 504) (top.toNat - 1152 + 528) M X)
    (hk2 : FR (top.toNat - 1152 + 712) (top.toNat - 1152 + 760) M X) (hh : HB env M X) : SC env top X c := by
  obtain ⟨hc, ha⟩ := h
  have := top.isLt
  have w : ∀ c : Nat, c < 24 → X.getMem (top + 18446744073709550968#64 + BitVec.ofNat 64 c) =
      M.getMem (top + 18446744073709550968#64 + BitVec.ofNat 64 c) := fun c hc =>
    hk1 _ (by rw [toNat_add_ofNat (by tn)]; tn) (by rw [toNat_add_ofNat (by tn)]; tn)
  have eP : vecPtr X (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64) := w 8 (by omega)
  have eC : vecCap X (top + 18446744073709550968#64) = vecCap M (top + 18446744073709550968#64) := by
    rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq]; exact hk1 _ (by tn) (by tn)
  have es : (top + 18446744073709551176#64).toNat = top.toNat - 1152 + 712 := by tn
  have hw : ∀ o, o + 8 ≤ 48 → o % 8 = 0 → X.getMem (top + 18446744073709551176#64 + BitVec.ofNat 64 o) =
      M.getMem (top + 18446744073709551176#64 + BitVec.ofNat 64 o) := fun o ho _ =>
    hk2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have eS : vecPtr X (top + 18446744073709551176#64) = vecPtr M (top + 18446744073709551176#64) := hw 8 (by omega)
    (by omega)
  refine ⟨claim_move hc hw (fun b hb => hh.2 b (by have := cc_pt hc; unfold InRange at hb; omega)) hh.1, ?_⟩
  unfold ClAp cE cP
  rw [eP, eC, eS]
  exact ha

/-- **The claims moved by `grow_one` on a full buffer** (`GoPost`'s facts): `CV` at the new buffer, which lies above
    the old memory's `NEXT`. -/
theorem CV.grownT {cs : List ColumnClaim} (h : CV env top M cs)
    (hG : Grown env M X (top + 18446744073709550968#64)
      ((M.getMem (rvCapAt (top + 18446744073709550968#64))).toNat + 1) 48)
    (hR : Runtime.VecReprT.RawVecT env X (top + 18446744073709550968#64) 48)
    (hlen : vecLen X (top + 18446744073709550968#64) = vecLen M (top + 18446744073709550968#64))
    (hfull : vecLen M (top + 18446744073709550968#64) = vecCap M (top + 18446744073709550968#64))
    (hal : (vecPtr M (top + 18446744073709550968#64)).toNat % 8 = 0) (hh : HB env M X) :
    CV env top X cs ∧ (env.next M).toNat ≤ cP top X := by
  obtain ⟨hcap, ⟨hf1, hf2⟩, hby⟩ := hG
  obtain ⟨-, -, hb, hc63⟩ := hR
  have eC : ∀ Z : MachineState, Z.getMem (rvCapAt (top + 18446744073709550968#64)) =
      vecCap Z (top + 18446744073709550968#64) := fun Z => by
    rw [Runtime.GrowAmortized.rvCapAt_eq, Runtime.VecHdrT.vecCap_eq]
  have eP : ∀ Z : MachineState, Z.getMem (rvPtrAt (top + 18446744073709550968#64)) =
      vecPtr Z (top + 18446744073709550968#64) := fun Z => by
    rw [Runtime.GrowAmortized.rvPtrAt_eq, Runtime.VecHdrT.vecPtr_eq]
  simp only [eC, eP] at hcap hf1 hf2 hby hb hc63
  have hl := h.1
  have hf := congrArg BitVec.toNat hfull
  rcases hb with h0 | ⟨-, hlv, hal'⟩
  · omega
  unfold Env.Live at hlv
  refine ⟨h.grow (fun k hk => hby k (by rw [← hfull]; omega)) hal hal' hf1 (by omega) (by omega) (by omega)
    hlen ⟨hh.1, hh.2⟩, hf1⟩

/-- **The closure's claim moved past `grow_one`**: the slot and the heap below `NEXT` kept, the new buffer above
    `NEXT`. -/
theorem SC.grown {c : ColumnClaim} (h : SC env top M c) (hlim : 1152 ≤ top.toNat)
    (hk : FR (top.toNat - 1152 + 712) (top.toNat - 1152 + 760) M X) (hh : HB env M X)
    (hP : (env.next M).toNat ≤ cP top X) : SC env top X c := by
  obtain ⟨hc, -⟩ := h
  have := top.isLt
  have hw : ∀ o, o + 8 ≤ 48 → o % 8 = 0 → X.getMem (top + 18446744073709551176#64 + BitVec.ofNat 64 o) =
      M.getMem (top + 18446744073709551176#64 + BitVec.ofNat 64 o) := fun o ho _ => by
    have es : (top + 18446744073709551176#64).toNat = top.toNat - 1152 + 712 := by tn
    exact hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have eS : vecPtr X (top + 18446744073709551176#64) = vecPtr M (top + 18446744073709551176#64) := hw 8 (by omega)
    (by omega)
  refine ⟨claim_move hc hw (fun b hb => hh.2 b (by have := cc_pt hc; unfold InRange at hb; omega)) hh.1, ?_⟩
  unfold ClAp Ap
  rw [eS]
  have := cc_pt hc
  omega

/-- **`XV` past `grow_one`**: the claims `CV` at the new buffer, above the old `NEXT`, the frame but the claims'
    header kept, the transcript by `TrK`. -/
theorem XV.grown {ret : Word} {regs : Reg → Word} {m : MachineState} {a : Arg} {v : V1} {tc : Model.TState}
    {cs : List ColumnClaim} (h : XV env a regs top M v tc cs) (hA : PreA env a regs m) (hx2 : regs .x2 = top)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hB : BaseM env ret top regs m M)
    (hcv : CV env top X cs) (hP : (env.next M).toNat ≤ cP top X)
    (hk : FR (top.toNat - 1152 + 160) (top.toNat - 1152 + 504) M X) (ht : TrK env top M X) :
    XV env a regs top X v tc cs := by
  obtain ⟨hG, hT, hV, hB3, -, -, hpl⟩ := h
  have hh : HB env M X := ⟨ht.1, fun b hb => ht.2 b (.inl hb)⟩
  have := top.isLt
  have k : ∀ lo' hi' : Nat, top.toNat - 1152 + 160 ≤ lo' → hi' ≤ top.toNat - 1152 + 504 → FR lo' hi' M X :=
    fun lo' hi' h1 h2 x h3 h4 => hk x (by omega) (by omega)
  refine ⟨hG, ⟨tr_step hA hx2 hC (by omega) hB hT.1 ht, hT.2⟩,
    hV.keep (by omega) (k _ _ (by omega) (by omega)) (k _ _ (by omega) (by omega)) hh,
    b3_keep hB3 (by omega) (fun x h1 h2 => hk x (by omega) (by omega)) hh.1 hh.2, hcv, ?_, ?_⟩
  · exact (VAp.of_le hV hB3 hP).keep (by omega) (k _ _ (by omega) (by omega)) (k _ _ (by omega) (by omega))
      (k _ _ (by omega) (by omega))
  · rw [hk _ (by tn) (by tn)]; unfold Env.Live at hpl ⊢; have := ht.1; omega

/-! ### The calls -/

variable {ret : Word} {regs : Reg → Word} {m : MachineState}

/-- The claim closure's arguments at the point `pt`, sealed: `CcPre` and the point's elements. -/
@[irreducible] def CcPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (pt : List E)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  CcPre env ret top regs m r M' ∧ SliceArgs EListAt M' (r .x12) (r .x13) (pt.map Model.limbs)

/-- After the claim closure, sealed: `CcPost`, the claim it built, its point's buffer fresh. -/
@[irreducible] def CcPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (pt : List E)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CcPost env ret top regs m r M' r' m' ∧ Spec.Bus.ColumnClaimAt env m' (r .x10) (ColumnClaimW.claimOf pt r) ∧
    ((r .x13).toNat = 0 ∨ env.Fresh M' m' (vecPtr m' (r .x10)) ((r .x13).toNat * 16))

/-- **The claim closure's functional contract at its calls**, from `CcPreF` to `CcPostF`. -/
theorem cc_sealedF {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcc : ColumnClaimW.FnT env p j needC)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (pt : List E) :
    HoldsT env p j needC (CcPreF env ret top regs m pt) (CcPostF env ret top regs m pt)
      (fun regs _ => InRange (regs .x10) Layouts.ColumnClaim.byteSize) (Stop := AbortStop) := by
  refine Isa.TContract.mono (hcc pt) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP, hCl⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CcPreF at hcp
    obtain ⟨hcp, hs⟩ := hcp
    unfold CcPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, hb, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 48) l1 (by omega)
    unfold ColumnClaimW.PreF ColumnClaimT.ClaimPreT
    rw [e2]
    exact ⟨⟨hoS, hwS, al, hb⟩, hs⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CcPreF at hcp
    obtain ⟨hcp, -⟩ := hcp
    unfold CcPre at hcp
    obtain ⟨e2, hS, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold CcPostF CcPost
    unfold ColumnClaimT.ClaimPostT at hP
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 48) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => h
    exact ⟨⟨b, k1, k2, hP.1⟩, hCl, hP.2.2.1⟩

/-- **`index_mle`'s contract at the prefix of `pt` of the length passed** (`a1`). -/
theorem imF {p : Lprog (Op Reg) Reg} {j need : Nat} (h : Multilinear.IndexMleOwnT.specT env p j need)
    (pt : List E) :
    HoldsT env p j need (fun r M' => Multilinear.IndexMleOwnT.PreT env (pt.take (r .x11).toNat) r M')
      (fun r _ r' _ => r' .x10 = (Model.limbs (Model.indexMleRust (pt.take (r .x11).toNat))).1 ∧
        r' .x11 = (Model.limbs (Model.indexMleRust (pt.take (r .x11).toNat))).2) :=
  fun Q ret top rest regs m hpre hstop hk => h (pt.take (regs .x11).toNat) Q ret top rest regs m hpre hstop hk

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.cc_sealedF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.cc_sealedF
