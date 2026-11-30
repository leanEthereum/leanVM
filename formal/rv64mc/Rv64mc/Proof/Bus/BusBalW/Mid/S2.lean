/-
  Rv64mc.Proof.Bus.BusBalW.Mid.S2

  The middle's second join and its lemmas: `concat`'s functional contract at its call (`cat_sealedF`, from
  `ConcatSliceEW.FnT`, the slices as a parameter), a slice's prefix (`elist_take`), the run after the bytecode's
  value (`afterVal`, `afterSc_run`); `S2F`, `BusBalT.BS2Inv` with the values after `concat` (instruction 318).

  ## Main definitions

  * `CatPreF`, `CatPostF`, `afterVal`, `S2F`

  ## Main results

  * `cat_sealedF`, `elist_take`, `slice_mk`, `evec_of_fresh`, `tr_call`, `fr_set_ne`, `vw_rng2`, `lb_le`, `afterSc_run`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.S1
import Rv64mc.Proof.Bus.BusBalT.Bs2a
import Rv64mc.Proof.Runtime.ConcatSliceEW

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BaseM BS2Inv CatPre CatPost FSlot frs slot_post sliceT_of_slOk)
open Rv64mc.Proof.Transcript.TranscriptReprT (OwnedT)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- `concat`'s arguments with the slices `xss`, sealed: `CatPre` and `ConcatSlice.Pre`. -/
@[irreducible] def CatPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (xss : List (List E)) (r : Reg → Word) (M' : MachineState) : Prop :=
  CatPre env ret top regs m r M' ∧ ConcatSlice.Pre env xss r M'

/-- After `concat`, sealed: `CatPost` and `ConcatSlice.Post`. -/
@[irreducible] def CatPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (xss : List (List E)) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CatPost env ret top regs m r M' r' m' ∧ ConcatSlice.Post env xss r M' r' m'

/-- **`concat`'s functional contract at its call**, from `CatPreF` to `CatPostF`. -/
theorem cat_sealedF {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcat : Runtime.ConcatSliceEW.FnT env p j needC)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (xss : List (List E)) :
    HoldsT env p j needC (CatPreF env ret top regs m xss) (CatPostF env ret top regs m xss) SretVecOut
      (Stop := AbortStop) := by
  refine Isa.TContract.mono (hcat xss) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CatPreF at hcp
    obtain ⟨hcp, hX⟩ := hcp
    refine ⟨?_, hX⟩
    unfold CatPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, ⟨s1, s2, sal⟩, e12, h0, h1, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    obtain ⟨hwA, hoA, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 32) s1 (by omega)
    have hnx := hB.1.1.2.1
    have hE := hW'.heapEnd_le
    unfold Runtime.ConcatSliceET.PreT SretPre
    rw [e2, e12]
    simp only [show (2#64).toNat = 2 from rfl]
    refine ⟨hoS, hwS, al, by decide, hoA, hwA, sal, fun k hk => ?_⟩
    have a8 : r .x11 + BitVec.ofNat 64 (16 * 0 + 8) = r .x11 + 8#64 := rfl
    have a16 : r .x11 + BitVec.ofNat 64 (16 * 1) = r .x11 + 16#64 := rfl
    have a24 : r .x11 + BitVec.ofNat 64 (16 * 1 + 8) = r .x11 + 24#64 := rfl
    have a0 : r .x11 + BitVec.ofNat 64 (16 * 0) = r .x11 := BitVec.add_zero _
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, a0, a8]
      exact sliceT_of_slOk h0 hnx hE
    · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, a16, a24]
      exact sliceT_of_slOk h1 hnx hE
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CatPreF at hcp
    have hcp0 := hcp.1
    unfold CatPre at hcp0
    obtain ⟨e2, hS, -, -, -, -, hB⟩ := hcp0
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold CatPostF CatPost
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => by
        unfold SretVecOut at h; simpa only [Layouts.Vec.byteSize] using h
    exact ⟨⟨b, k1, k2, hP.1.1⟩, hP.2⟩

/-- **A slice's prefix** of `n` elements. -/
theorem elist_take {q : Word} {xs : List E} (h : EListAt M q (xs.map Model.limbs)) (n : Nat) :
    EListAt M q ((xs.take n).map Model.limbs) := by
  refine ⟨?_, fun k hk => ?_⟩
  · have h1 := h.1
    simp only [List.length_map, List.length_take, Layouts.E.byteSize] at h1 ⊢
    omega
  · have hk' : k < (xs.map Model.limbs).length := by
      simp only [List.length_map, List.length_take] at hk ⊢; omega
    have := h.2 k hk'
    simp only [List.getElem_map, List.getElem_take] at this ⊢
    exact this

/-- **A slice of `concat`'s array** at `a`, slot `k`: its pointer `q` and length words in `Y`, its elements at `q` in
    `X` with some capacity's `VecOk`, the heap below `NEXT` kept from `X` to `Y`. -/
theorem slice_mk {X Y : MachineState} {sp a q c l : Word} {k : Nat} {xs : List E}
    (hq : Y.getMem (a + BitVec.ofNat 64 (16 * k)) = q)
    (hl : Y.getMem (a + BitVec.ofNat 64 (16 * k + 8)) = BitVec.ofNat 64 xs.length)
    (hE : EListAt X q (xs.map Model.limbs)) (hv : GkrT.VecOk env X c q l) (hle : xs.length ≤ l.toNat)
    (hk : ∀ b : Word, b.toNat < (env.next X).toNat → Y.getMem b = X.getMem b)
    (hn : (env.next X).toNat ≤ (env.next Y).toNat) : ConcatSlice.Slice env Y sp a k xs := by
  obtain ⟨hb, hlc, -⟩ := hv
  unfold ConcatSlice.Slice
  rw [hq, hl]
  rcases hb with h0 | ⟨-, hL, hal⟩
  · have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨⟨rfl, hE.1, fun k hk => absurd hk (by simp)⟩, .inl rfl⟩
  · unfold Env.Live at hL
    have hE1 := hE.1
    simp only [List.length_map, Layouts.E.byteSize] at hE1
    refine ⟨⟨by rw [List.length_map], hE.keep fun b hb => hk b ?_⟩, .inr ⟨hal, .inl (by omega), by omega⟩⟩
    unfold InRange at hb
    simp only [List.length_map, Layouts.E.byteSize] at hb
    omega

/-- **A fresh vector of some elements is live.** -/
theorem evec_of_fresh {X Y : MachineState} {A : Word} {xs : List E}
    (h : Rv64mc.Spec.Multilinear.FreshVecE env X Y A xs) (hne : xs ≠ []) : Spec.Bus.EVecAt env Y A xs := by
  obtain ⟨ptr, cap, hV, hf⟩ := h
  have hle : xs.length ≤ cap := by simpa only [List.length_map] using hV.len_le
  have : 0 < xs.length := List.length_pos_of_ne_nil hne
  rcases hf with h0 | ⟨-, hf⟩
  · omega
  · refine ⟨ptr, cap, hV, ?_⟩
    unfold Env.Live
    simp only [List.length_map, Layouts.E.byteSize] at hf ⊢
    omega

/-- **The transcript across a call** from `sp` (at or above the stack's limit) writing only below `top`. -/
theorem tr_call {a : Arg} {X Y : MachineState} {tj : Model.TState} {sp : Word} {out : Word → Prop}
    (hA : PreA env a regs m) (h2 : regs .x2 = top) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ sp.toNat)
    (hsp : sp.toNat ≤ top.toNat) (hB : BaseM env ret top regs m X) (hT : TranscriptAt env X (regs .x12) tj)
    (hf : env.Frame sp out X Y) (hout : ∀ b, out b → sp.toNat ≤ b.toNat ∧ b.toNat < top.toNat) :
    TranscriptAt env Y (regs .x12) tj := by
  have hl := env.layout
  have hnX := hB.1.1.2.1
  refine tr_kv hA h2 hC (by omega) hB hT hf.1 fun b hb => ?_
  rcases hb with hb | hb
  · exact hf.getMem_below_next hnX hb fun ho => by have := hout b ho; omega
  · exact hf.getMem_above hlim (by omega) fun ho => by have := hout b ho; omega

/-- A word below the stack's limit or at or above `top` across a store into the frame. -/
theorem fr_set_ne {X : MachineState} {b : Word} (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hb : b.toNat < env.stackLimit.toNat ∨ top.toNat ≤ b.toNat) {c v : Word} (hc : 18446744073709550464 ≤ c.toNat) :
    (X.setMem (top + c) v).getMem b = X.getMem b := by
  have e := top_sub (top := top) (by omega) (c := c) (by omega)
  refine MachineState.getMem_setMem_ne fun hbe => ?_
  subst hbe
  rw [e] at hb
  omega

/-- The value words lie in `[top - 992, top - 592)`. -/
theorem vw_rng2 {x : Word} (h : VW top x) : top.toNat - 992 ≤ x.toNat ∧ x.toNat < top.toNat - 592 := by
  unfold VW at h
  generalize top.toNat = t at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide : 592 ≤ 984) t)⟩
  · exact ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide : 968 ≤ 992) t) h1,
      Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide : 592 ≤ 888) t)⟩
  · exact ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide : 864 ≤ 992) t) h1, h2⟩

/-- `log_bytecode` at most the point's length, from their words. -/
theorem lb_le {w1 w2 : Word} {lb n : Nat} (h : w1.toNat ≤ w2.toNat) (e1 : w1 = BitVec.ofNat 64 lb)
    (e2 : w2 = BitVec.ofNat 64 n) (h1 : lb < 2 ^ 64) (h2 : n < 2 ^ 64) : lb ≤ n := by
  rw [e1, e2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  exact h

/-- **`fromShare` after the bytecode's value** `bv`: the checked evaluation, then `fromFw`. -/
def afterVal (l : Model.LayoutRust) (bc : Model.BytecodeRust) (v : V1) (share : E) (slotPoint : List E) (claim bv : E) :
    Model.TM Model.BusResultRust := do
  let bytecodePoint := v.point.take l.logBytecode ++ slotPoint
  Model.TM.whenChecked (do
    let d ← Model.TM.ofOption (Model.dotRust (Model.eqKernelRust slotPoint) v.weights)
    Model.TM.require (claim = d * bv)
    let e ← Model.TM.ofOption (Model.evaluateRust bc bytecodePoint)
    Model.TM.require (e = bv))
  Model.TM.ofOption (fromFw l v share bytecodePoint)

theorem afterSc_run (l : Model.LayoutRust) (bc : Model.BytecodeRust) (v : V1) (share : E) (pt : List E) (c : E)
    (t : Model.TState) :
    (afterSc l bc v share pt c).run t =
      (Model.TM.nextScalar.run t).bind fun r => (afterVal l bc v share pt c r.1).run r.2 := rfl

/-- **After `concat`, with values** (instruction 318): `BS2Inv`; the run from there (`afterVal` at the bytecode's
    value `bv`), the transcript at `tc`, `MidV`, the share's and the claim's limbs as in `S1F`, `bv`'s at `sp + 0x90`,
    `sp + 0x98`, the sumcheck's point at `x19`, the bytecode point at `sp + 0x240`, `log_bytecode` at most the
    point's length. -/
def S2F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  BS2Inv env ret top regs m R M ∧ ∃ v share pt c bv tc,
    a.G = (afterVal a.l a.bc v share pt c bv).run tc ∧ TrF env a regs M tc ∧ MidV env a top M v ∧
    M.getMem (top + 18446744073709551024#64) = (Model.limbs share).1 ∧
    M.getMem (top + 18446744073709551032#64) = (Model.limbs share).2 ∧
    M.getMem (top + 18446744073709550640#64) = (Model.limbs c).1 ∧
    M.getMem (top + 18446744073709550632#64) = (Model.limbs c).2 ∧
    M.getMem (top + 18446744073709550608#64) = (Model.limbs bv).1 ∧
    M.getMem (top + 18446744073709550616#64) = (Model.limbs bv).2 ∧
    pt.length = 4 ∧ EListAt M (R .x19) (pt.map Model.limbs) ∧ LiveE env M (R .x19) (16 * pt.length) ∧
    Spec.Bus.EVecAt env M (top + 18446744073709551040#64) (v.point.take a.l.logBytecode ++ pt) ∧
    a.l.logBytecode ≤ v.point.length

end Rv64mc.Proof.Bus.BusBalW.Mid
