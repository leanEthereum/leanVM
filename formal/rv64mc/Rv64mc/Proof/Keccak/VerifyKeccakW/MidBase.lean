/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.MidBase

  What `verify_keccak`'s functional proof from label 114 to label 264 (`midW`) shares: the values after the lanes'
  kernel (`VL`, `I114W`'s), a memory agreeing with the one they hold in (`Agree`: below its `NEXT`, on the three
  vector headers from `sp + 0x50` to `sp + 0x98`, from `top` on), across which they are kept (`vl_keep`); the
  weights stored so far (`WtsAt`, a weight's limbs `limbs_weight`, all of them `wts_full`); and the callees'
  contracts with values at their calls, sealed: `dot` (`dtM`), `next_scalar` (`nsM`), `eq_kernel` (`ekM`),
  `verify_layer` (`vlM`).

  ## Main definitions

  * `VL`, `Agree`, `WtsAt`, `DtS`, `DtQ`, `VlS`, `VlQ`

  ## Main results

  * `elist_rd`, `Agree.trans`, `Agree.store`, `vl_keep`, `limbs_weight`, `wts_full`, `dtM`, `nsM`, `ekM`, `vlM`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.Defs
import Rv64mc.Proof.Transcript.SumcheckRoundPolyW.Calls

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep tr_keep proofSafe_of_owned)
open Rv64mc.Proof.Keccak.VerifyKeccakW (Rest shOf afterLanes segBits weightsOf)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW (N1S N1Q)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

/-- A list of `E`s' element `k`: its two words. -/
theorem elist_rd {p : Word} {es : List (Word × Word)} (h : EListAt M p es) {k : Nat} (hk : k < es.length) :
    M.getMem (p + BitVec.ofNat 64 (16 * k)) = es[k].1 ∧ M.getMem (p + BitVec.ofNat 64 (16 * k) + 8#64) = es[k].2 := by
  have h' := h.2 k hk
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, BitVec.add_zero] at h'
  exact h'

/-- **The values after the lanes' kernel** (`I114W`'s): what is left `afterLanes`, from the transcript `tk`, the
    segment's and the lanes' challenges, the segment (`sp + 0x50`), the point `instance[4..] ++ segment`
    (`sp + 0x68`), the lanes' kernel (`sp + 0x80`). -/
def VL (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (inst output : List E)
    (segment lanePt : List E) (tk : Model.TState) : Prop :=
  Rest env M regs t inst output (afterLanes (shOf regs) inst output segment (Model.eqKernelRust lanePt)) tk ∧
    segment.length = segBits (shOf regs) ∧ lanePt.length = 5 ∧
    MuW env M (top + 18446744073709549152#64) segment ∧
    MuW env M (top + 18446744073709549176#64) (inst.drop 4 ++ segment) ∧
    MuW env M (top + 18446744073709549200#64) (Model.eqKernelRust lanePt)

/-- **`X` agrees with `M0`** below `M0`'s `NEXT`, on the headers from `sp + 0x50` to `sp + 0x98`, and from `top` on;
    `NEXT` not lower. -/
def Agree (env : Env) (top : Word) (M0 X : MachineState) : Prop :=
  (env.next M0).toNat ≤ (env.next X).toNat ∧
    ∀ b : Word, b.toNat < (env.next M0).toNat ∨ (top.toNat - 2464 ≤ b.toNat ∧ b.toNat < top.toNat - 2392) ∨
      top.toNat ≤ b.toNat → X.getMem b = M0.getMem b

theorem Agree.refl : Agree env top M M := ⟨le_refl _, fun _ _ => rfl⟩

/-- **`Agree` across a step** that keeps `M0`'s region. -/
theorem Agree.trans {M0 : MachineState} (h : Agree env top M0 M) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M0).toNat ∨ (top.toNat - 2464 ≤ b.toNat ∧ b.toNat < top.toNat - 2392) ∨
      top.toNat ≤ b.toNat → X.getMem b = M.getMem b) : Agree env top M0 X :=
  ⟨le_trans h.1 hn, fun b hb => (hk b hb).trans (h.2 b hb)⟩

/-- **`Agree` across a store** outside `M0`'s region. -/
theorem Agree.store {M0 : MachineState} {a v : Word} (h : Agree env top M0 M)
    (ha : (env.next M0).toNat ≤ a.toNat)
    (ha2 : a.toNat < top.toNat - 2464 ∨ (top.toNat - 2392 ≤ a.toNat ∧ a.toNat < top.toNat))
    (hn : (env.next M).toNat ≤ (env.next (M.setMem a v)).toNat) : Agree env top M0 (M.setMem a v) :=
  h.trans hn fun b hb => rd_set (by omega)

/-- **`Agree` across a call** from the frame's stack pointer keeping the memory below `NEXT` and the frame but
    `out'`, `out'` apart from `M0`'s region. -/
theorem Agree.call {M0 : MachineState} {out' : Word → Prop} (h : Agree env top M0 M)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (rd : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 2544 ≤ a.toNat) → ¬ out' a →
      X.getMem a = M.getMem a)
    (hout : ∀ a, out' a → ¬ (a.toNat < (env.next M0).toNat ∨
      (top.toNat - 2464 ≤ a.toNat ∧ a.toNat < top.toNat - 2392) ∨ top.toNat ≤ a.toNat)) :
    Agree env top M0 X :=
  h.trans hn fun b hb => rd b (by have := h.1; omega) fun ho => hout b ho hb

/-- **`Agree` across a call** from a stack pointer at or below the frame's, what it may write apart from `M0`'s
    region. -/
theorem Agree.frame {M0 : MachineState} {sp : Word} {out' : Word → Prop} (h : Agree env top M0 M)
    (hf : env.Frame sp out' M X) (hsp : sp.toNat ≤ top.toNat - 2544)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hout : ∀ a, out' a → ¬ (a.toNat < (env.next M0).toNat ∨
      (top.toNat - 2464 ≤ a.toNat ∧ a.toNat < top.toNat - 2392) ∨ top.toNat ≤ a.toNat)) :
    Agree env top M0 X := by
  have hl := env.layout
  have h1 := h.1
  have h2 := hf.2.1
  refine h.trans hf.1 fun b hb => hf.2.2 b fun hw => ?_
  rcases hw with hw | hw | hw | hw
  · omega
  · omega
  · rw [hw] at hb; omega
  · exact hout b hw hb

/-- **A list of `E`s allocated and kept by a call** writing nothing below `NEXT`. -/
theorem wl_frame {sp q : Word} {out' : Word → Prop} {es : List (Word × Word)} {n : Nat} (hE : EListAt M q es)
    (hl : env.Live M q n) (hn : 16 * es.length ≤ n) (hf : env.Frame sp out' M X)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hout : ∀ a, out' a → (env.next M).toNat ≤ a.toNat) :
    EListAt X q es ∧ env.Live X q n := by
  have hk := HeapKept.of_frame hf hnx hout
  refine ⟨hE.keep fun b hb => hk.2 b ?_, hk.live hl⟩
  unfold Env.Live at hl; unfold InRange at hb; simp only [Layouts.E.byteSize] at hb; omega

/-- **The values kept** in a memory agreeing with theirs. -/
theorem vl_keep {M0 : MachineState} {t tk : Model.TState} {inst output segment lanePt : List E}
    (h : VL env top regs M0 t inst output segment lanePt tk) (hB : BaseM env ret top regs m M0)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hA : Agree env top M0 X) : VL env top regs X t inst output segment lanePt tk := by
  obtain ⟨⟨hr, ht⟩, hs, hl, h1, h2, h3⟩ := h
  obtain ⟨hn, hk⟩ := hA
  have mk : ∀ c : Word, 18446744073709549152 ≤ c.toNat → c.toNat + 24 ≤ 18446744073709549224 → ∀ xs : List E,
      MuW env M0 (top + c) xs → MuW env X (top + c) xs := fun c c1 c2 xs hm => by
    have := c.isLt
    have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
    exact muW_keep hm (by omega) hn fun b hb => hk b (by omega)
  refine ⟨⟨hr, tr_keep ht hB.2.2.1.1.2 hT (proofSafe_of_owned hB.2.2.1) hn fun b hb => hk b (by omega)⟩, hs, hl,
    mk _ (by decide) (by decide) _ h1, mk _ (by decide) (by decide) _ h2, mk _ (by decide) (by decide) _ h3⟩

/-- **A weight's limbs**: both limbs of the lanes' element `j / 64` by `1 << (j % 64)`. -/
theorem limbs_weight (lanes : List E) {j : Nat} (hj : j < 1600) :
    Model.limbs ((weightsOf lanes).getD j 0) =
      (Model.baseMul (Model.limbs (lanes.getD (j / 64) 0)).1 (1#64 <<< (j % 64)),
        Model.baseMul (Model.limbs (lanes.getD (j / 64) 0)).2 (1#64 <<< (j % 64))) := by
  simp only [weightsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]
  rw [Model.mulKE, Model.limbs_ofLimbsW]
  rfl

/-- The weights `0` to `j - 1` stored at `q`. -/
def WtsAt (M : MachineState) (q : Word) (lanes : List E) (j : Nat) : Prop :=
  ∀ k < j, EAt M (q + BitVec.ofNat 64 (16 * k)) (Model.limbs ((weightsOf lanes).getD k 0))

theorem weightsOf_length (lanes : List E) : (weightsOf lanes).length = 1600 := by simp [weightsOf]

/-- **All the weights stored.** -/
theorem wts_full {q : Word} {lanes : List E} (h : WtsAt M q lanes 1600) (hq : q.toNat + 25600 < 2 ^ 64) :
    EListAt M q ((weightsOf lanes).map Model.limbs) := by
  refine ⟨by simp only [List.length_map, weightsOf_length, Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  simp only [List.length_map, weightsOf_length] at hk
  have e := h k hk
  simp only [List.getElem_map, Layouts.E.byteSize]
  rwa [← List.getD_eq_getElem _ 0]

/-- `dot`'s slices, sealed: `xs` at `a0`, `a1` and `ys` at `a2`, `a3`. -/
@[irreducible] def DtS (xs ys : List E) (r : Reg → Word) (M' : MachineState) : Prop :=
  SliceArgs EListAt M' (r .x10) (r .x11) (xs.map Model.limbs) ∧
    SliceArgs EListAt M' (r .x12) (r .x13) (ys.map Model.limbs)

/-- `dot`'s value, sealed. -/
@[irreducible] def DtQ (xs ys : List E) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  Spec.Multilinear.Dot.Post xs ys r M' r' m'

theorem dtQ {xs ys : List E} {r r' : Reg → Word} {M' m' : MachineState} :
    DtQ xs ys r M' r' m' ↔ Spec.Multilinear.Dot.Post xs ys r M' r' m' := by unfold DtQ; rfl

/-- **`dot`'s contract with its value at a call**, from `DtPre` and the slices to `TrPost` and the value. -/
theorem dtM {p : Lprog (Op Reg) Reg} {j needD : Nat} (hdt : Multilinear.DotOwnT.specT env p j needD)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (xs ys : List E) :
    HoldsT env p j needD (fun r M' => DtPre env ret top regs m r M' ∧ DtS xs ys r M')
      (fun r M' r' m' => TrPost env ret top regs m r M' r' m' ∧ DtQ xs ys r M' r' m') (Stop := AbortStop) := by
  intro Q ret' top' rest r M' ⟨⟨he, hs, hst, hn, ⟨hP, hS⟩, hal⟩, hW⟩ hstop hk
  have hP' := hP
  unfold DtPre at hP'
  obtain ⟨e2, ho1, ho2, hw1, hw2, hB⟩ := hP'
  unfold DtS at hS
  obtain ⟨⟨l1, x1⟩, ⟨l2, x2⟩⟩ := hS
  have b1 := x1.1
  have b2 := x2.1
  simp only [List.length_map, Layouts.E.byteSize] at b1 b2
  have n1 : (r .x11).toNat = xs.length := by rw [l1, List.length_map, BitVec.toNat_ofNat]; omega
  have n2 : (r .x13).toNat = ys.length := by rw [l2, List.length_map, BitVec.toNat_ofNat]; omega
  refine hdt xs ys Q ret' top' rest r M' ⟨⟨he, hs, hst, hn, ?_, hal⟩, hW⟩ hstop
    fun r' m' ⟨⟨ha', hf, hs', hq⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', ?_, by rw [dtQ]; exact hq⟩, hc⟩
  · have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    rw [n1] at ho1 hw1
    rw [n2] at ho2 hw2
    exact ⟨⟨l1, x1⟩, ⟨l2, x2⟩, by rw [e2]; exact ho1, by rw [e2]; exact ho2, hw1, hw2⟩
  · have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    unfold TrPost
    have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨b, k⟩ := base_none hB hlim hf hc hs' (fun a h => hf.getMem_above (by omega) h id)
    exact ⟨b, fun a h1 h2 _ => k a (.inr h1)⟩

/-- **`next_scalar`'s contract with its value at a call** into the slot `top + s`, from `TrPre` and
    `NextScalar.Pre` to `NsPost` and `NextScalar.Post`. -/
theorem nsM {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : Transcript.NextScalarT.specT env p j needS)
    (hnsP : NextScalar.spec env p j needS) (hO : OwnedT env m top (regs .x11))
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat) (hs2 : s.toNat + 24 ≤ 18446744073709551512)
    (hs8 : s.toNat % 8 = 0) (t : Model.TState) :
    HoldsT env p j needS (fun r M' => TrPre env ret top regs m s r M' ∧ N1S env t r M')
      (fun r M' r' m' => NsPost env ret top regs m s r M' r' m' ∧ N1Q env t r M' r' m')
      (NextScalar.Out Layouts.ResultE.byteSize) (Stop := AbortStop) := by
  unfold N1S N1Q
  exact (ns_sealed hns hO hlim htop hal hs1 hs2 hs8).of_holds (hnsP t)

/-- **`eq_kernel`'s contract with its value at a call** into `top + s`, from `EkPre` and `EkS` to `VPost` and
    `EkQ`. -/
theorem ekM {p : Lprog (Op Reg) Reg} {j needK : Nat} (hek : Multilinear.EqKernelW.FnT env p j needK)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) (pt : List E) :
    HoldsT env p j needK (fun r M' => EkPre env ret top regs m s r M' ∧ VerifyLayerW.EkS env pt r M')
      (fun r M' r' m' => VPost env ret top regs m s r M' r' m' ∧ VerifyLayerW.EkQ env pt r M' r' m')
      (Spec.Whir.SretOut Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  refine Isa.TContract.mono (hek pt) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', ⟨hcp, hS⟩, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ⟨?_, by rw [VerifyLayerW.ekS] at hS; exact hS⟩, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP, hQ⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold EkPre at hcp
    obtain ⟨e2, e10, hsl', hB⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    unfold Multilinear.EqKernelT.PreT
    rw [e2, e10]
    exact ⟨hw, by rw [hsl]; omega, ho, hsl'⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1.1
    unfold EkPre at hcp
    obtain ⟨e2, e10, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_, by rw [VerifyLayerW.ekQ]; exact hQ⟩, hc⟩
    unfold VPost
    unfold Multilinear.EqKernelT.PostT at hP
    rw [e10] at hP
    obtain ⟨b, f⟩ := sret_post hO hB hlim hs1 hs2 hf hc hst e10 fun a h => h
    exact ⟨b, f, hP.1⟩

/-- `verify_layer`'s first contract's precondition, the step below `2^63`, the claim `Sized`, sealed. -/
@[irreducible] def VlS (env : Env) (t : Model.TState) (c : KeccakClaim) (r : Reg → Word) (M' : MachineState) :
    Prop :=
  Spec.Keccak.VerifyLayer.Pre env t c r M' ∧ (r .x14).toNat < 2 ^ 63 ∧ c.point ≠ [] ∧ c.weights.length = 1600

/-- `verify_layer`'s first contract's postcondition, sealed. -/
@[irreducible] def VlQ (env : Env) (t : Model.TState) (c : KeccakClaim) (r : Reg → Word) (M' : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  Spec.Keccak.VerifyLayer.Post env t c r M' r' m'

theorem vlS {t : Model.TState} {c : KeccakClaim} {r : Reg → Word} {M' : MachineState} :
    VlS env t c r M' ↔ Spec.Keccak.VerifyLayer.Pre env t c r M' ∧ (r .x14).toNat < 2 ^ 63 ∧ c.point ≠ [] ∧
      c.weights.length = 1600 := by unfold VlS; rfl

theorem vlQ {t : Model.TState} {c : KeccakClaim} {r r' : Reg → Word} {M' m' : MachineState} :
    VlQ env t c r M' r' m' ↔ Spec.Keccak.VerifyLayer.Post env t c r M' r' m' := by unfold VlQ; rfl

/-- **`verify_layer`'s contract with values at a call**, the result `top + s` and the claim `top + c` apart, from
    `VlPre` and `VlS` to `VlPost` and `VlQ`. -/
theorem vlM {p : Lprog (Op Reg) Reg} {j needV : Nat} (hvl : VerifyLayerW.FnTP env p j needV)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s c : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 88 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) (hc1 : 18446744073709549072 ≤ c.toNat)
    (hc2 : c.toNat + 88 ≤ 18446744073709551512) (hcs : c.toNat + 88 ≤ s.toNat ∨ s.toNat + 88 ≤ c.toNat)
    (t : Model.TState) (cl : KeccakClaim) :
    HoldsT env p j needV (fun r M' => VlPre env ret top regs m s c r M' ∧ VlS env t cl r M')
      (fun r M' r' m' => VlPost env ret top regs m s r M' r' m' ∧ VlQ env t cl r M' r' m') VerifyLayerT.Out
      (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  have hcl := slot_eq hlim hc1
  refine Isa.TContract.mono (hvl t cl) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', ⟨hcp, hS⟩, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · rw [vlS] at hS
    obtain ⟨hV, h14, hne, hwl⟩ := hS
    refine ⟨⟨⟨?_, hV⟩, h14⟩, hne, hwl⟩
    unfold VlPre at hcp
    obtain ⟨e2, e10, e11, e15, hcl', hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + s) (n := 88) (by omega) (by omega)
    obtain ⟨-, hoc, hapc, -⟩ := frs hO hB hlim htop (a := top + c) (n := 88) (by omega) (by omega)
    unfold VerifyLayerT.PreT
    rw [e2, e10, e11, e15]
    refine ⟨hB.2.1, hB.2.2.1.mono (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega), hw, by rw [hsl]; omega,
      ho, hap1, hap2, hcl', hoc, hapc, ?_⟩
    unfold Apart; rw [hsl, hcl]; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1.1
    unfold VlPre at hcp
    obtain ⟨e2, e10, e11, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    obtain ⟨hP1, hP2⟩ := hP
    refine ⟨⟨ha, hf, hst, ?_, by rw [vlQ]; exact hP2⟩, hc⟩
    unfold VlPost
    unfold VerifyLayerT.PostT at hP1
    rw [e10, e11] at hP1
    obtain ⟨b, f⟩ := tr_post hO hB hlim hs1 hs2 hf hc hst e10 e11 hP1.1.1
    exact ⟨b, f, hP1.2.2.2⟩

/-- The values from label 114 on, held in `M0` and agreed with: `VL` in `M0`, `BaseM` there. -/
def VA (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (inst output : List E)
    (M : MachineState) (M0 : MachineState) (segment lanePt : List E) (tk : Model.TState) : Prop :=
  VL env top regs M0 t inst output segment lanePt tk ∧ BaseM env ret top regs m M0 ∧ Agree env top M0 M

/-- **The weights' loop head with values** (label 140): `LInv`, the values `VA`, the block above `M0`'s `NEXT`,
    the weights `0` to `j - 1` stored. -/
def LInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (q : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env ret top regs m q j R M ∧ ∃ (M0 : MachineState) (segment lanePt : List E) (tk : Model.TState),
    VA env ret top regs m t inst output M M0 segment lanePt tk ∧ (env.next M0).toNat ≤ q.toNat ∧
    WtsAt M q (Model.eqKernelRust lanePt) j

/-- **After the weights' loop with values** (label 162): `W162`, `0x640` weights (length in `s5`, capacity at
    `sp + 0x560`), the values `VA`, the weights at `sp + 0x18`'s pointer, allocated. -/
def W162W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  W162 env ret top regs m R M ∧ R .x21 = 1600#64 ∧ M.getMem (top + 18446744073709550448#64) = 1600#64 ∧
    ∃ (M0 : MachineState) (segment lanePt : List E) (tk : Model.TState),
      VA env ret top regs m t inst output M M0 segment lanePt tk ∧
      EListAt M (M.getMem (top + 18446744073709549096#64)) ((weightsOf (Model.eqKernelRust lanePt)).map Model.limbs) ∧
      env.Live M (M.getMem (top + 18446744073709549096#64)) 25600

/-- **After the dispatch with values** (label 191): `D191`, `segments - 1` in `a0`, the weights' capacity and length
    `0x640`, the values `VA`, the weights, the segment's kernel at `sp + 0x560`. -/
def D191W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  D191 env ret top regs m R M ∧ R .x10 = BitVec.ofNat 64 ((shOf regs).segments - 1) ∧ R .x26 = 1600#64 ∧
    R .x21 = 1600#64 ∧ ∃ (M0 : MachineState) (segment lanePt : List E) (tk : Model.TState),
      VA env ret top regs m t inst output M M0 segment lanePt tk ∧
      EListAt M (M.getMem (top + 18446744073709549096#64)) ((weightsOf (Model.eqKernelRust lanePt)).map Model.limbs) ∧
      env.Live M (M.getMem (top + 18446744073709549096#64)) 25600 ∧
      MuW env M (top + 18446744073709550448#64) (Model.eqKernelRust segment)

/-- The values from `last` on: the point at `sp + 0x68`, the weights (capacity `s10` and length `s5` `0x640`, at
    `sp + 0x18`'s pointer, allocated), the segment's length. -/
def PW (env : Env) (top : Word) (regs : Reg → Word) (R : Reg → Word) (M : MachineState) (inst segment lanes : List E) :
    Prop :=
  MuW env M (top + 18446744073709549176#64) (inst.drop 4 ++ segment) ∧ R .x26 = 1600#64 ∧ R .x21 = 1600#64 ∧
    EListAt M (M.getMem (top + 18446744073709549096#64)) ((weightsOf lanes).map Model.limbs) ∧
    env.Live M (M.getMem (top + 18446744073709549096#64)) 25600 ∧ segment.length = segBits (shOf regs)

/-- **After `last` with values** (label 214): `I214`, `12` in `a0`, `PW`, `last` in `s6`, `s7`, and what is left
    `afterLast`. -/
def I214W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  I214 env ret top regs m R M ∧ R .x10 = 12#64 ∧ ∃ (segment lanePt : List E) (last : E) (tk : Model.TState),
    Rest env M regs t inst output
      (VerifyKeccakW.afterLast (shOf regs) inst (inst.drop 4 ++ segment) (weightsOf (Model.eqKernelRust lanePt))
        last) tk ∧
    PW env top regs R M inst segment (Model.eqKernelRust lanePt) ∧ R .x22 = (Model.limbs last).1 ∧
    R .x23 = (Model.limbs last).2

/-- **After `committed` with values** (label 231): `I214`, `PW`, `last` in `s6`, `s7`, `committed` in `s9`, `s8`,
    and what is left `afterFirst` of the first claim. -/
def I231W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  I214 env ret top regs m R M ∧ ∃ (segment lanePt : List E) (last committed : E) (tk : Model.TState),
    Rest env M regs t inst output
      (VerifyKeccakW.afterFirst (shOf regs) inst
        (VerifyKeccakW.firstOf inst (inst.drop 4 ++ segment) (weightsOf (Model.eqKernelRust lanePt)) committed last)
        committed) tk ∧
    PW env top regs R M inst segment (Model.eqKernelRust lanePt) ∧ R .x22 = (Model.limbs last).1 ∧
    R .x23 = (Model.limbs last).2 ∧ R .x25 = (Model.limbs committed).1 ∧ R .x24 = (Model.limbs committed).2

end Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.elist_rd' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.elist_rd

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.Agree.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.Agree.refl

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.Agree.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.Agree.trans

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.Agree.store'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.Agree.store

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.Agree.call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.Agree.call

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.Agree.frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.Agree.frame

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.wl_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.wl_frame

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.vl_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.vl_keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.limbs_weight'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.limbs_weight

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.weightsOf_length'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.weightsOf_length

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.wts_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.wts_full

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.dtQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.dtQ

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.dtM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.dtM

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.nsM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.nsM

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.ekM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.ekM

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.vlS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.vlS

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.vlQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.vlQ

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.vlM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Mid.vlM
