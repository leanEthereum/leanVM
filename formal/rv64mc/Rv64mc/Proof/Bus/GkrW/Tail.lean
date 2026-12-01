/-
  Rv64mc.Proof.Bus.GkrW.Tail

  The layer's tail of `verify_gkr_grand_products` with values (`GkrT.tl_ok`, instructions 378 to 81 or 407): the
  new point `concat(samples, challenges)` into `sp + 0xb8` through `concat`'s functional contract (`ccF_sealed`),
  `layer` less the step, then the loop's head with values (`HInvF`, and the point's buffer live) or, after the last
  layer, the `Ok`'s stores (`OInvF`).

  ## Main definitions

  * `TInvF`, `CcPreF`, `CcPostF`

  ## Main results

  * `ccF_sealed`, `step_toNat`, `frame_any`, `slice_low`, `slice_of_fresh`, `tl_okF`
-/

import Rv64mc.Proof.Bus.GkrW.Fin
import Rv64mc.Proof.Bus.GkrT.Tail
import Rv64mc.Proof.Runtime.ConcatVecEW

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM TInv CcPre CcPost VecOk FKeep frs vecT_of vecOk_of fkeep_of base_frame bs_slot
  next_slot)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

/-- **The layer's tail with values** (instruction 378, after the values are collected): `GkrT.TInv` (the registers,
    `BaseM`, the allocation bound at `sp + 0x30`, the step `2 - layer % 2` at `sp + 0x68`, the challenges' words
    (capacity at `sp + 0x60`, pointer at `sp + 0x58`, length `x25`), the samples' header at `sp + 0xe0`, the new
    values' words `(x21, x24, x23)`, each `VecOk`); the grind count `0` at `sp + 0x38` (which the head reloads into
    `x11`); and values: the new values `vs` (`VecW` at `(x21, x24, x23)`, allocated by the call unless of no
    capacity), the samples `y` (nonempty) in the header at `sp + 0xe0` (pointer `sp + 0xe8`, length `sp + 0xf0`), the
    challenges `x` at the pointer `sp + 0x58` with length `x25`, the transcript at `tj` (`TrW`), and `G` the rest of
    the layer loop from the next layer `layer - step` with the values `vs` and the point `y ++ x`, the count root in
    `(x27, x26)` (`cntR`). -/
def TInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (layer : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  TInv env ret top regs m layer R M ∧ M.getMem (top + 18446744073709551256#64) = 0#64 ∧ ∃ vs y x tj,
    G t regs = finR (cntR R) ((Model.gkrLoopRust (layer.toNat - stepOf layer.toNat) vs (y ++ x)).run tj) ∧
      TrW env t regs M tj ∧ VecW env m M (R .x21) (R .x24) (R .x23) vs ∧ y ≠ [] ∧
      SliceArgs EListAt M (M.getMem (top + 18446744073709551432#64)) (M.getMem (top + 18446744073709551440#64))
        (y.map Model.limbs) ∧
      SliceArgs EListAt M (M.getMem (top + 18446744073709551288#64)) (R .x25) (x.map Model.limbs)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {t : Model.TState}

/-- `concat`'s arguments with values, sealed: `CcPre`, the headers at `sp + 0x88` and `sp + 0xa0` holding `xs` and
    `ys`. -/
@[irreducible] def CcPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (xs ys : List E)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  CcPre env ret top regs m r M' ∧ ConcatVec.Holds M' (top + 18446744073709551336#64) xs ∧
    ConcatVec.Holds M' (top + 18446744073709551360#64) ys

/-- After `concat` with values, sealed: `CcPost`, a fresh `Vec` of `xs ++ ys` at `sp + 0xb8`. -/
@[irreducible] def CcPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (xs ys : List E)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CcPost env ret top regs m r M' r' m' ∧
    Spec.Multilinear.FreshVecE env M' m' (top + 18446744073709551384#64) (xs ++ ys)

/-- **`concat`'s functional contract at its call**, from `CcPreF` to `CcPostF`. -/
theorem ccF_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcc : Runtime.ConcatVecEW.FnT env p j needC)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (xs ys : List E) :
    HoldsT env p j needC (CcPreF env ret top regs m xs ys) (CcPostF env ret top regs m xs ys) SretVecOut
      (Stop := AbortStop) := by
  have hsr : (top + 18446744073709551384#64).toNat = top.toNat - 232 := by tn
  have hsa : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have hsb : (top + 18446744073709551360#64).toNat = top.toNat - 256 := by tn
  have h24 : Layouts.Vec.byteSize = 24 := rfl
  have eb : top + 18446744073709551336#64 + 24#64 = top + 18446744073709551360#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono (hcc xs ys) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CcPreF at hcp
    obtain ⟨hcp, hx, hy⟩ := hcp
    unfold CcPre at hcp
    obtain ⟨e2, e10, e11, hv1, hv2, hB⟩ := hcp
    obtain ⟨hwR, hoR, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551384#64) (n := 24) (by omega)
      (by omega)
    obtain ⟨hwA, hoA, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551336#64) (n := 48) (by omega)
      (by omega)
    obtain ⟨hwB, -, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551360#64) (n := 24) (by omega)
      (by omega)
    obtain ⟨hwA', -, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551336#64) (n := 24) (by omega)
      (by omega)
    refine ⟨?_, ?_⟩
    · unfold Runtime.ConcatVecET.PreT SretPre
      rw [e2, e10, e11, h24, eb]
      refine ⟨hoR, hwR, by rw [hsr]; omega, hoA, by rw [hsa]; omega, vecT_of hwA' (by rw [hsa]; omega) rfl
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) hv1,
        vecT_of hwB (by rw [hsb]; omega) rfl (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) hv2⟩
    · unfold ConcatVec.Pre
      rw [e11, eb]
      exact ⟨hx, hy⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CcPreF CcPre at hcp
    obtain ⟨⟨e2, e10, e11, -, -, hB⟩, -⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold CcPostF CcPost
    obtain ⟨hP, hQ⟩ := hP
    rw [Runtime.ConcatVecET.PostT, e10] at hP
    unfold ConcatVec.Post at hQ
    rw [e10] at hQ
    have ho : ∀ a, SretVecOut r M' a → top.toNat - 232 ≤ a.toNat ∧ a.toNat < top.toNat - 208 := fun a h => by
      unfold SretVecOut InRange at h; rw [e10, hsr, h24] at h; omega
    have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    refine ⟨⟨(base_frame hB hlim hf hc hst (fun a h => ⟨by have := ho a h; omega, by have := ho a h; omega⟩)
      fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho).1,
      fkeep_of hO hB hlim hf fun a h => .inl (ho a h), ?_⟩, hQ⟩
    have := vecOk_of hP.1
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using this

/-- The step `2 - layer % 2` as the code computes it, and the next layer. -/
theorem step_toNat {layer : Word} (h : layer ≠ 0#64) :
    (layer - (2#64 - (layer &&& 1#64))).toNat = layer.toNat - stepOf layer.toNat := by
  have h0 : layer.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by rw [h']; rfl))
  have ha : (layer &&& 1#64).toNat = layer.toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_one_is_mod]
  have hs : (2#64 - (layer &&& 1#64)).toNat = 2 - layer.toNat % 2 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha]; simp only [BitVec.toNat_ofNat]; omega), ha]; rfl
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs]; omega), hs]
  unfold stepOf
  split <;> omega

/-- A store into the frame keeps every word below the frame or at or above `top`. -/
theorem frame_any {X : MachineState} {c v a : Word} (hc1 : 18446744073709551200 ≤ c.toNat) (ht : 416 ≤ top.toNat)
    (ha : a.toNat + 8 ≤ top.toNat - 416 ∨ top.toNat ≤ a.toNat) : (X.setMem (top + c) v).getMem a = X.getMem a := by
  have := c.isLt
  refine GkrT.rd_set ?_
  rw [BitVec.toNat_add]
  omega

/-- **A slice of a vector's words `VecOk` kept** by a memory keeping every word below `NEXT`. -/
theorem slice_low {M' : MachineState} {c q l : Word} {xs : List E} (hv : VecOk env M c q l)
    (hs : SliceArgs EListAt M q l (xs.map Model.limbs))
    (hk : ∀ a : Word, a.toNat < (env.next M).toNat → M'.getMem a = M.getMem a) :
    SliceArgs EListAt M' q l (xs.map Model.limbs) := by
  obtain ⟨hb, hle, -⟩ := hv
  have hlt := hs.2.1
  simp only [List.length_map, Layouts.E.byteSize] at hlt
  have hl : l.toNat = xs.length := by rw [hs.1, List.length_map, BitVec.toNat_ofNat]; omega
  refine ⟨hs.1, hs.2.keep fun b hb' => hk b ?_⟩
  unfold InRange at hb'
  simp only [List.length_map, Layouts.E.byteSize] at hb'
  rcases hb with h0 | ⟨-, hlv, -⟩
  · omega
  · unfold Env.Live at hlv; have := Nat.mul_le_mul_right 16 hle; omega

/-- **The fresh `Vec` `concat` returns**, read from its slot `a`: its words a slice of `xs`, `VecW` from the entry's
    memory, its buffer live unless `xs` is empty. -/
theorem slice_of_fresh {M' m' : MachineState} {a : Word} {xs : List E}
    (hF : Spec.Multilinear.FreshVecE env M' m' a xs) (hnm : (env.next m).toNat ≤ (env.next M').toNat) :
    SliceArgs EListAt m' (m'.getMem (a + 8#64)) (m'.getMem (a + 16#64)) (xs.map Model.limbs) ∧
      (xs ≠ [] → env.Live m' (m'.getMem (a + 8#64)) (16 * (m'.getMem (a + 16#64)).toNat)) ∧
      VecW env m m' (m'.getMem a) (m'.getMem (a + 8#64)) (m'.getMem (a + 16#64)) xs := by
  obtain ⟨ptr, cap, hva, hfr⟩ := hF
  have ep : m'.getMem (a + 8#64) = ptr := hva.ptr_eq
  have el : m'.getMem (a + 16#64) = BitVec.ofNat 64 (xs.map Model.limbs).length := hva.len_eq
  have ec : m'.getMem a = BitVec.ofNat 64 cap := by
    have h := hva.cap_eq
    unfold vecCap at h
    rwa [show a + BitVec.ofNat 64 Layouts.Vec.cap = a from BitVec.add_zero a] at h
  have hlt := hva.elems.1
  have hle := hva.len_le
  have hcl := hva.cap_lt
  simp only [List.length_map, Layouts.E.byteSize] at hlt hle el
  have hlx : (m'.getMem (a + 16#64)).toNat = xs.length := by rw [el, BitVec.toNat_ofNat]; omega
  have hcx : (m'.getMem a).toNat = cap := by rw [ec, BitVec.toNat_ofNat]; omega
  refine ⟨⟨by rw [el, List.length_map], by rw [ep]; exact hva.elems⟩, fun hne => ?_, ⟨⟨by rw [el, List.length_map],
    by rw [ep]; exact hva.elems⟩, ?_⟩⟩
  · have h0 : 0 < xs.length := List.length_pos_iff.2 hne
    rcases hfr with h | h
    · omega
    · unfold Env.Fresh at h; unfold Env.Live; rw [ep, hlx]; simp only [Layouts.E.byteSize] at h
      have := Nat.mul_le_mul_left 16 hle; omega
  · rcases hfr with h | h
    · left; rw [ec, h]
    · right; unfold Env.Fresh at h ⊢; rw [ep, hcx]; simp only [Layouts.E.byteSize] at h ⊢; omega

set_option rv_sym.heap true in
/-- **The layer's tail with values** (instruction 378): the new point `concat(samples, challenges)`, `layer` less the
    step, then the loop's head (81) with values and the point's buffer live, or after the last layer `Ok` (407). -/
theorem tl_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 416 + needC ≤ need)
    (hcc : Runtime.ConcatVecEW.FnT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : Spec.Bus.VerifyGkr.Pre env t regs m) (h2 : regs .x2 = top)
    (hfin : ∀ R M, FInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word)
    (hH : ∀ R M, HInvF env ret top regs m t (layer - (2#64 - (layer &&& 1#64))) R M →
      env.Live M (R .x25) (16 * (R .x20).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TInvF env ret top regs m t layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 756, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2r, h8, h9, hl0, h18, h19, hB, h30, h68, hVc, hVy, hVv⟩, h38, vs, y, x, tj, hG, hT, hwv, hy0, hsy,
    hsx⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hcc' := ccF_sealed (ret := ret) hcc hC.tO hlim hW.top_le h16 y x
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 := ⟨h2r, h8, h9, h18, h19⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hVc (And.intro hVy hVv)))))
  have hY := PLift.up (And.intro h38 (And.intro hG (And.intro hT (And.intro hwv (And.intro hsy hsx)))))
  clear hB h2r h8 h9 h18 h19 h30 h68 hVc hVy hVv h38 hG hT hwv hsy hsx
  rv_introT hR
  rv_symT hp stop [162, 814] with [hL, hlim] using [hcc']
  · obtain ⟨hB, -, -, hVc, hVy, -⟩ := hX.down
    obtain ⟨-, -, -, -, hsy, hsx⟩ := hY.down
    have hlay := env.layout
    have hk6 : ∀ a : Word, a.toNat < (env.next M).toNat → ((((((M.setMem (top + 18446744073709551336#64)
        (M.getMem (top + 18446744073709551424#64))).setMem (top + 18446744073709551344#64)
        (M.getMem (top + 18446744073709551432#64))).setMem (top + 18446744073709551352#64)
        (M.getMem (top + 18446744073709551440#64))).setMem (top + 18446744073709551360#64)
        (M.getMem (top + 18446744073709551296#64))).setMem (top + 18446744073709551368#64)
        (M.getMem (top + 18446744073709551288#64))).setMem (top + 18446744073709551376#64) (R .x25)).getMem a =
        M.getMem a := fun a ha => by
      repeat rw [frame_any (by decide) (by omega) (.inl (by omega))]
    unfold CcPreF CcPre
    refine ⟨⟨rfl, rfl, rfl, ?_, ?_, by bmf; exact hB⟩, ?_, ?_⟩
    · rdf; exact hVy.mono (by nxf; exact le_refl _)
    · rdf; exact hVc.mono (by nxf; exact le_refl _)
    · have h := slice_low hVy hsy hk6
      have hlt := h.2.1
      simp only [List.length_map, Layouts.E.byteSize] at hlt
      unfold ConcatVec.Holds
      simp only [vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len]
      rdf
      exact ⟨h.2, by rw [h.1, List.length_map, BitVec.toNat_ofNat]; omega⟩
    · have h := slice_low hVc hsx hk6
      have hlt := h.2.1
      simp only [List.length_map, Layouts.E.byteSize] at hlt
      unfold ConcatVec.Holds
      simp only [vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len]
      rdf
      exact ⟨h.2, by rw [h.1, List.length_map, BitVec.toNat_ofNat]; omega⟩
  all_goals
    unfold CcPostF CcPost at hret1_16
    obtain ⟨⟨b1, f1, hP⟩, hF⟩ := hret1_16
    obtain ⟨-, h30, h68, -, -, hVv⟩ := hX.down
    obtain ⟨h38, hG, hT, hwv, -, -⟩ := hY.down
    have hn1 := hret1_14.1
    simp (disch := decide) only [next_slot hlim] at hn1 keep1_2
    have hlay := env.layout
    have hsr : (top + 18446744073709551384#64).toNat = top.toNat - 232 := by tn
    have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    have k1 : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat ≤ a.toNat) → m1.getMem a = M.getMem a := by
      intro a ha
      rw [keep1_2 a (ha.imp id fun h => by rw [hsp]; omega) (by
        show ¬ InRange (top + 18446744073709551384#64) 24 a
        unfold InRange; rw [hsr]; omega)]
      repeat rw [frame_any (by decide) (by omega) (ha.imp (fun h => by omega) id)]
    have hT1 := hS.2.1
    rw [h2] at hT1
    unfold InFrame at hT1
    simp only [Layouts.Transcript.byteSize] at hT1
    have hTr : TrW env t regs m1 tj := ⟨tr_reG hS h2 (by omega) b1 hT.1 hT.2 fun b hb => k1 b (.inr (by
      unfold InRange at hb; simp only [Layouts.Transcript.byteSize] at hb; omega)), hT.2⟩
    have hvs := slice_low hVv hwv.1 fun a ha => k1 a (.inl ha)
    obtain ⟨hpt, hlv, hwp⟩ := slice_of_fresh (m := m) hF (by nxf; exact hn0)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt hlv hwp
    rw [h68] at hc
  · refine hH _ _ ⟨⟨rfl, rfl, by show layer - M.getMem _ = _; rw [h68], rfl, rfl, rfl, hc, b1, ?_,
      ⟨_, hVv.mono hn1⟩, ⟨_, hP⟩⟩, h38, ?_, vs, y ++ x, tj, by rw [step_toNat hl0]; exact hG, hTr, hvs, hpt⟩
      (hlv (by simp [hy0]))
    · rw [f1.lo (by tn) (by tn) (by omega)]; rdf; exact h30
    · rw [f1.lo (by tn) (by tn) (by omega)]; rdf; exact h38
  · have hz : layer.toNat - stepOf layer.toNat = 0 := by rw [← step_toNat hl0, hc]; rfl
    refine okr_okF env p i L hp hstk (by omega) hW hC hS h2 hfin _ _ ⟨⟨rfl, rfl, b1, hP, hVv.mono hn1⟩, y ++ x, vs,
      tj, by rw [hG, hz, gkrLoop_zero]; rfl, hTr, hwp, hvs, ?_⟩
    rcases hwv.2 with h | h
    · exact .inl h
    · exact .inr ⟨h.1, le_trans h.2 hn1⟩

end Rv64mc.Proof.Bus.GkrW

/-- info: 'Rv64mc.Proof.Bus.GkrW.tl_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.tl_okF
