/-
  Rv64mc.Proof.Bus.GkrW.Fin

  The epilogue of `verify_gkr_grand_products` and the stores into the result before it, with values: `GkrT.Fin`'s
  parts carrying the spec's `Post` (`FInvF`). An error's three stores give `Post`'s `none` case (`err3_post`: the
  tag `usize::MAX` at the slot's first word); the `Ok`'s eight stores give its `some` case (`ok8_post`: both vectors
  `FreshVecE` from their words' `VecW`, the count's limbs at `+ 24`, the transcript kept). The transcript is rebuilt
  in a later memory from its own `360` bytes and the entry's proof (`tr_reG`, as `SumcheckW.tr_reF`).

  ## Main results

  * `out_aboveG`, `anchorF`, `reproofG`, `tr_reG`, `ok8_get`, `err3_post`, `ok8_post`
  * `fin_okF`, `err_okF`, `okr_okF`
-/

import Rv64mc.Proof.Bus.GkrW.Defs

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM Out PostT FInv XInv OInv Ok8 VecOk err3 ok8)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {t : Model.TState}

/-! ## The transcript in a later memory -/

/-- `Out` lies at or above the entry's stack pointer, in the slot or the transcript. -/
theorem out_aboveG (hS : Spec.Bus.VerifyGkr.Pre env t regs m) (h2 : regs .x2 = top) {b : Word}
    (h : Out regs m b) :
    top.toNat ≤ b.toNat ∧ ((regs .x10).toNat ≤ b.toNat ∧ b.toNat < (regs .x10).toNat + 64 ∨
      (regs .x12).toNat ≤ b.toNat ∧ b.toNat < (regs .x12).toNat + 360) := by
  obtain ⟨-, hT1, hS1, -⟩ := hS
  rw [h2] at hT1 hS1
  unfold InFrame at hT1 hS1
  simp only [Layouts.Transcript.byteSize, Layouts.ResultGkr.byteSize] at hT1 hS1
  rcases h with h | h | h
  · unfold InRange at h; omega
  · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; omega
  · rw [h, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]
    simp only [Layouts.Transcript.stream_offset]
    omega

/-- **The entry's heap and proof kept** by a memory the entry's frame (`Out`) reaches. -/
theorem anchorF (hS : Spec.Bus.VerifyGkr.Pre env t regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hf : env.Frame top (Out regs m) m M) :
    HeapKept env m M ∧ Keeps m M (proofAddr m (regs .x12)) Layouts.Proof.byteSize := by
  have hlay := env.layout
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hf.1 hf.2.1
  have hh : HeapKept env m M := HeapKept.of_frame hf hnx fun b h => by have := (out_aboveG hS h2 h).1; omega
  refine ⟨hh, ?_⟩
  have hq := hS.2.2.2.1
  have hA1 := hS.2.2.2.2.1
  have hA2 := hS.2.2.2.2.2
  have hap := hS.1.proof_apart
  rw [h2] at hq
  unfold ProofSafe at hq
  rcases hq with hq | hq
  · exact hh.keeps hq
  · refine Env.Frame.keeps_above hf hlim hq fun b hb h => ?_
    have := (out_aboveG hS h2 h).2
    unfold Apart at hA2 hap
    unfold InRange at hb
    unfold proofAddr at hA2 hb
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize, Layouts.ResultGkr.byteSize] at hA2 hap hb
    omega

/-- **A transcript read through its own `360` bytes from `M1`**, its proof stated in `M` (as
    `SumcheckW`'s `TranscriptAt.reproof`). -/
theorem reproofG {M1 : MachineState} {a : Word} {tj : Model.TState} (ht : TranscriptAt env M1 a tj)
    (ha : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64) (hk : Keeps M1 M a Layouts.Transcript.byteSize)
    (hp : ProofAt env M (M.getMem (a + BitVec.ofNat 64 Layouts.Transcript.proof)) tj.proof) :
    TranscriptAt env M a tj := by
  obtain ⟨hb1, hb2, hs, -, hap, h1, h2, h3⟩ := ht
  simp only [Layouts.Transcript.byteSize, Layouts.Transcript.sponge, Layouts.Transcript.proof,
    Layouts.Transcript.stream_offset, Layouts.Transcript.opening_offset, Layouts.Transcript.checked] at *
  have get : ∀ k, k + 8 ≤ 360 → M.getMem (a + BitVec.ofNat 64 k) = M1.getMem (a + BitVec.ofNat 64 k) :=
    fun k hkn => keeps_get hk ha hkn
  refine ⟨hb1, hb2, hs.keep (by simpa using (by omega : a.toNat + 328 < 2 ^ 64)) ?_, hp, ?_,
    by rw [get _ (by decide)]; exact h1, by rw [get _ (by decide)]; exact h2, ?_⟩
  · simpa using hk.mono (a' := a) (n' := 328) (by simp) (by omega)
  · rw [get _ (by decide)]; exact hap
  · rw [getByte_congr]; exact h3
    have h352 : (a + 352#64).toNat = a.toNat + 352 := toNat_add_ofNat (by omega)
    apply hk
    constructor <;> rw [toNat_alignToDword, h352] <;> omega

/-- **The transcript at `tj` rebuilt in `M`** from its `360` bytes in `M1` and the entry's proof, which `tj`
    reads: `M` with `BaseM`. -/
theorem tr_reG (hS : Spec.Bus.VerifyGkr.Pre env t regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hB : BaseM env ret top regs m M) {M1 : MachineState}
    {tj : Model.TState} (hT1 : TranscriptAt env M1 (regs .x12) tj) (hpf : tj.proof = t.proof)
    (hk : Keeps M1 M (regs .x12) Layouts.Transcript.byteSize) : TranscriptAt env M (regs .x12) tj := by
  obtain ⟨hh, hq⟩ := anchorF hS h2 hlim hB.1.1
  refine reproofG hT1 hS.2.1.2 hk ?_
  have e : M.getMem (regs .x12 + BitVec.ofNat 64 Layouts.Transcript.proof) = proofAddr m (regs .x12) := hB.2.2.2
  rw [e, hpf]
  exact hS.1.proof.keep hh hq

/-! ## The result's stores -/

/-- The eight stores of the `Ok` keep every word outside the slot. -/
theorem ok8_get {a : Word} (ha : a.toNat + 64 < 2 ^ 64) (v0 v1 v2 v3 v4 v5 v6 v7 : Word) (b : Word)
    (hb : ¬ InRange a 64 b) : (Ok8 M a v0 v1 v2 v3 v4 v5 v6 v7).getMem b = M.getMem b := by
  unfold InRange at hb
  simp only [Ok8]
  repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
    (try simp only [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))]

/-- **An `Err`'s three stores give `Post`'s `none` case.** -/
theorem err3_post (hC : Ctx env top regs m) (hG : G t regs = none) (r' : Reg → Word) (a b : Word) :
    Spec.Bus.VerifyGkr.Post env t regs m r'
      (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a).setMem (regs .x10 + 16#64) b) := by
  have hl := hC.wS.lt
  have hX : (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a).setMem
      (regs .x10 + 16#64) b).getMem (regs .x10 + BitVec.ofNat 64 Layouts.ResultGkr.tagOffset) =
      BitVec.ofNat 64 Layouts.ResultGkr.Err.tag := by
    rw [show regs .x10 + BitVec.ofNat 64 Layouts.ResultGkr.tagOffset = regs .x10 from BitVec.add_zero _,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
      MachineState.getMem_setMem_eq]
  unfold Spec.Bus.VerifyGkr.Post
  rw [show (Model.verifyGkrRust (regs .x11).toNat).run t = none from hG]
  exact hX

/-- **A vector stored into the slot at `a` from its words' `VecW`** is `FreshVecE`. -/
theorem vec_post {a c q l : Word} {xs : List E} {M' : MachineState} (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hn : env.next M' = env.next M) (hk : ∀ b, b.toNat < top.toNat → M'.getMem b = M.getMem b)
    (h0 : M'.getMem a = c) (h8 : M'.getMem (a + 8#64) = q) (h16 : M'.getMem (a + 16#64) = l)
    (hv : VecOk env M c q l) (hw : VecW env m M c q l xs) : Spec.Multilinear.FreshVecE env m M' a xs := by
  have hlay := env.layout
  obtain ⟨hl, he⟩ := hw.1
  have hlt := he.1
  simp only [List.length_map, Layouts.E.byteSize] at hlt
  have hml : (xs.map Model.limbs).length = xs.length := by simp
  have hlx : l.toNat = xs.length := by rw [hl, BitVec.toNat_ofNat]; omega
  have hle := hv.2.1
  have hcl := hv.2.2
  have hfr : (16 * l.toNat = 0) ∨ q.toNat + 16 * l.toNat ≤ (env.next M).toNat := by
    rcases hw.2 with h | h
    · left; rw [h] at hle; simp only [BitVec.toNat_ofNat] at hle; omega
    · right; unfold Env.Fresh at h; simp only [Layouts.E.byteSize] at h; omega
  refine ⟨q, c.toNat, ⟨?_, ?_, ?_, ?_, by omega, he.keep fun b hb => hk b ?_⟩, ?_⟩
  · exact h8
  · have e0 : a + BitVec.ofNat 64 Layouts.Vec.cap = a := BitVec.add_zero a
    unfold vecCap
    rw [e0, h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · show M'.getMem (a + 16#64) = _
    rw [h16]; exact hl
  · simp only [List.length_map]; omega
  · unfold InRange at hb
    simp only [List.length_map, Layouts.E.byteSize] at hb
    rcases hfr with h | h <;> omega
  · rcases hw.2 with h | h
    · exact .inl (by rw [h]; rfl)
    · exact .inr (by unfold Env.Fresh at h ⊢; rw [hn]; exact h)

set_option hygiene false in
/-- A word of the `Ok`'s eight stores read back. -/
local macro "rd8" : tactic => `(tactic| (
  simp only [Ok8, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  repeat first
    | rw [MachineState.getMem_setMem_eq]
    | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]))

/-- **The `Ok`'s eight stores give `Post`'s `some` case**: both vectors `FreshVecE`, the count's limbs at `+ 24`,
    the transcript kept. -/
theorem ok8_post (hS : Spec.Bus.VerifyGkr.Pre env t regs m) (h2 : regs .x2 = top) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hB : BaseM env ret top regs m M)
    {v0 v1 v2 v3 v4 v5 v6 v7 : Word} {pt vs : List E} {tj : Model.TState}
    (hp : VecOk env M v0 v1 v2) (hv : VecOk env M v5 v6 v7)
    (hG : G t regs = some ((Model.ofLimbsW (v3, v4), pt, vs), tj)) (hT : TrW env t regs M tj)
    (hwp : VecW env m M v0 v1 v2 pt) (hwv : VecW env m M v5 v6 v7 vs) (r' : Reg → Word) :
    Spec.Bus.VerifyGkr.Post env t regs m r' (Ok8 M (regs .x10) v0 v1 v2 v3 v4 v5 v6 v7) := by
  have hlay := env.layout
  have hl := hC.wS.lt
  have hS1 := hS.2.2.1
  rw [h2] at hS1
  unfold InFrame at hS1
  simp only [Layouts.ResultGkr.byteSize] at hS1
  have hnM := hB.1.1.2.1
  have hget := ok8_get (M := M) (a := regs .x10) (by omega) v0 v1 v2 v3 v4 v5 v6 v7
  have hn : env.next (Ok8 M (regs .x10) v0 v1 v2 v3 v4 v5 v6 v7) = env.next M :=
    hget _ fun h => hC.wS.ne_next h.1 h.2 rfl
  have hk : ∀ b : Word, b.toNat < top.toNat → (Ok8 M (regs .x10) v0 v1 v2 v3 v4 v5 v6 v7).getMem b = M.getMem b :=
    fun b hb => hget b fun h => by unfold InRange at h; omega
  have hT' : TranscriptAt env (Ok8 M (regs .x10) v0 v1 v2 v3 v4 v5 v6 v7) (regs .x12) tj := by
    have hB' := (ok8 (v3 := v3) (v4 := v4) hB hC hlim hp hv).1
    have hST := hC.apST
    unfold Apart at hST
    simp only [Layouts.Transcript.byteSize] at hST
    exact tr_reG hS h2 (by omega) hB' hT.1 hT.2 fun b hb => hget b fun h => by
      unfold InRange at h hb; simp only [Layouts.Transcript.byteSize] at hb; omega
  have hE : EAt (Ok8 M (regs .x10) v0 v1 v2 v3 v4 v5 v6 v7) (regs .x10 + 24#64)
      (Model.limbs (Model.ofLimbsW (v3, v4))) := by
    rw [Model.limbs_ofLimbsW]
    simp only [EAt, Layouts.E.c0, Layouts.E.c1]
    constructor <;> rd8
  unfold Spec.Bus.VerifyGkr.Post
  rw [show (Model.verifyGkrRust (regs .x11).toNat).run t = some ((Model.ofLimbsW (v3, v4), pt, vs), tj) from hG]
  exact ⟨vec_post (top := top) (by omega) hnM hn hk (by rd8) (by rd8) (by rd8) hp hwp, hE,
    vec_post (top := top) (by omega) hnM hn hk (by rd8) (by rd8) (by rd8) hv hwv, hT'⟩

/-! ## The parts -/

set_option rv_sym.heap true in
/-- **The epilogue and the return**, `Post` carried. -/
theorem fin_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState}
    (hk : ∀ r' m', HoldsT.post env (PostF env t) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, FInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨⟨hR, ⟨hM, hT, hO, hP⟩, hRes⟩, hx⟩ := hI
  have hk' : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' →
      Spec.Bus.VerifyGkr.Post env t regs m R m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩ :=
    fun r' m' ⟨hQ, hc⟩ hx' => hk r' m' ⟨⟨hQ.1, hQ.2.1, hQ.2.2.1, ⟨hQ.2.2.2, hx'⟩⟩, hc⟩
  clear hk
  obtain ⟨hF, hcd, hst, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
  rv_introT hR
  rv_symT hp with [hlim]
  refine hk' _ _ ⟨⟨?_, hF, hst, hT, h2 ▸ hO, hP, hRes⟩, hcd⟩ hx
  simp only [AbiRegs, Tactic.rf]
  exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩

set_option rv_sym.heap true in
/-- **An error's three stores into the result, to the epilogue**, from each of the error paths' starts: `Post`'s
    `none` case. -/
theorem err_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (pc : Nat)
    (hpc : pc = 70 ∨ pc = 840 ∨ pc = 850 ∨ pc = 856 ∨ pc = 860 ∨ pc = 870 ∨ pc = 872 ∨ pc = 882) :
    ∀ R M, XInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB⟩, hG⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  have hc0 := hB.1.2.1
  have hX := PLift.up (And.intro hB hG)
  clear hB h2 h8 hG
  have hwS := hC.wS
  have haS := hC.aS
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rv_introT hR
    rv_symT hp stop [78] with [hlim]
    refine hfin _ _ ⟨⟨?_, err3 hX.down.1 hC hlim _ _⟩, err3_post hC hX.down.2 _ _ _⟩
    rfl

set_option rv_sym.heap true in
/-- **`Ok((count, point, values))` into the result, to the epilogue**: `Post`'s `some` case. -/
theorem okr_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hS : Spec.Bus.VerifyGkr.Pre env t regs m)
    (h2' : regs .x2 = top)
    (hfin : ∀ R M, FInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 814, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB, hP, hV⟩, pt, vs, tj, hG, hT, hwp, hwv⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  have hc0 := hB.1.2.1
  have hX := PLift.up (ok8_post (v3 := R .x27) (v4 := R .x26) (v5 := R .x21) (v6 := R .x24) (v7 := R .x23) hS h2'
    hC hlim hB hP hV hG hT hwp hwv)
  have hY := PLift.up (ok8 (v3 := R .x27) (v4 := R .x26) hB hC hlim hP hV)
  clear hB h2 h8 hP hV hG hT hwp hwv
  have hwS := hC.wS
  have haS := hC.aS
  rv_introT hR
  rv_symT hp stop [78] with [hlim]
  refine hfin _ _ ⟨⟨?_, hY.down⟩, hX.down _⟩
  rfl

end Rv64mc.Proof.Bus.GkrW

/-- info: 'Rv64mc.Proof.Bus.GkrW.fin_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.fin_okF

/-- info: 'Rv64mc.Proof.Bus.GkrW.err_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.err_okF

/-- info: 'Rv64mc.Proof.Bus.GkrW.okr_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.okr_okF
