/-
  Rv64mc.Proof.Bus.GkrW.EntryLem

  What the entry of `verify_gkr_grand_products`'s functional proof (`GkrW.Entry`) takes of `next_scalar`, of the
  Model and of memory.

  * `next_scalar` at both calls with its value (`ns_sealedF`: `GkrT.ns_sealed`'s total contract and the partial
    `NextScalar.spec` combined by `HoldsT.of_holds`, the transcript's state `tg` a parameter, pre and post sealed);
    its result read back from the slot `sp + 0x88` (`ns_some`, `ns_none`).
  * The mirror's run after the roots (`g_none1`, `g_none2`, `g_some`, `g_head`, `g_zero`), the proof a step keeps
    (`nextScalar_proof`), the head's grind of `0` bits (`gb0`).
  * The values' six stores into `alloc(48)`'s block: what they keep (`vals6_get`), what they hold (`vals6_elist`).

  ## Main definitions

  * `NsPreF`, `NsPostF`, `ValsM`

  ## Main results

  * `ns_sealedF`, `ns_some`, `ns_none`, `ns_base`, `g_none1`, `g_none2`, `g_some`, `g_head`, `g_zero`,
    `elist_nil`, `nextScalar_proof`, `gb0`,
    `vals6_get`, `vals6_elist`, `vals_okF`, `slots2_get`
-/

import Rv64mc.Proof.Bus.GkrW.Fin

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM NsPre NsPost Vals6 frs ns_sealed)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {t : Model.TState}

/-! ## `next_scalar` with its value -/

/-- `next_scalar`'s arguments with the transcript at `tg`, sealed. -/
@[irreducible] def NsPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tg : Model.TState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  NsPre env ret top regs m r M' ∧ TranscriptAt env M' (regs .x12) tg

/-- After `next_scalar` from the transcript at `tg`, sealed: `NsPost` and the spec's `Post`. -/
@[irreducible] def NsPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tg : Model.TState)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  NsPost env ret top regs m r M' r' m' ∧ NextScalar.Post env tg r M' r' m'

/-- **`next_scalar`'s functional contract at both calls**, from `NsPreF` to `NsPostF`. -/
theorem ns_sealedF {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : Transcript.NextScalarT.specT env p j needS)
    (hnsP : NextScalar.spec env p j needS) (hS : Spec.Bus.VerifyGkr.Pre env t regs m) (h2 : regs .x2 = top)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (tg : Model.TState) :
    HoldsT env p j needS (NsPreF env ret top regs m tg) (NsPostF env ret top regs m tg)
      (NextScalar.Out Layouts.ResultE.byteSize) (Stop := AbortStop) := by
  have hsl : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  refine Isa.TContract.mono ((ns_sealed (ret := ret) hns hO hlim htop hal).of_holds (hnsP tg))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' _ ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ⟨⟨ha, hf, hst, by unfold NsPostF; exact hP⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  unfold NsPreF at hcp
  obtain ⟨hns0, hT⟩ := hcp
  refine ⟨hns0, ?_⟩
  have hns1 := hns0
  unfold NsPre at hns1
  obtain ⟨e2, e10, e11, hB⟩ := hns1
  obtain ⟨-, -, hap1, hap2⟩ := frs hO hB hlim htop (a := top + 18446744073709551336#64) (n := 24)
    (by omega) (by omega)
  have hT1 := hS.2.1
  have hq := hS.2.2.2.1
  rw [h2] at hT1 hq
  unfold InFrame at hT1
  simp only [Layouts.Transcript.byteSize] at hT1
  have e : M'.getMem (regs .x12 + BitVec.ofNat 64 Layouts.Transcript.proof) = proofAddr m (regs .x12) := hB.2.2.2
  refine ⟨by rw [e11]; exact hT, ?_, ?_, ?_, ?_, ?_⟩
  · unfold InFrame
    rw [e2, e11, hsp]
    simp only [Layouts.Transcript.byteSize]
    omega
  · unfold InFrame
    rw [e2, e10, hsp, hsl]
    simp only [Layouts.ResultE.byteSize]
    omega
  · unfold ProofSafe proofAddr
    rw [e2, e11, hsp, e]
    unfold ProofSafe at hq
    rcases hq with hq | hq
    · left; unfold Env.Live at hq ⊢; have := hB.1.1.1; omega
    · right; omega
  · rw [e10, e11]; exact hap1
  · rw [e10]; unfold proofAddr; rw [e11]; exact hap2

/-- **A `Some` read back from the slot `sp + 0x88`**: the tag `0`, the value's limbs, the transcript at `t'`. -/
theorem ns_some {tg t' : Model.TState} {x : E} {r r' : Reg → Word} {M' m' : MachineState}
    (hQ : NsPostF env ret top regs m tg r M' r' m') (e10 : r .x10 = top + 18446744073709551336#64)
    (e11 : r .x11 = regs .x12) (h : Model.TM.nextScalar.run tg = some (x, t')) :
    m'.getMem (top + 18446744073709551336#64) = 0#64 ∧
      m'.getMem (top + 18446744073709551344#64) = (Model.limbs x).1 ∧
      m'.getMem (top + 18446744073709551352#64) = (Model.limbs x).2 ∧ TranscriptAt env m' (regs .x12) t' := by
  unfold NsPostF at hQ
  have hQ := hQ.2
  unfold NextScalar.Post at hQ
  rw [h] at hQ
  obtain ⟨⟨htag, h0, h1⟩, hT⟩ := hQ
  rw [e10] at htag h0 h1
  rw [e11] at hT
  simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, Layouts.ResultE.Ok.f0, Layouts.E.c0,
    Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at htag h0 h1
  exact ⟨htag, h0, h1, hT⟩

/-- **An `Err` read back from the slot `sp + 0x88`**: the tag `1`. -/
theorem ns_none {tg : Model.TState} {r r' : Reg → Word} {M' m' : MachineState}
    (hQ : NsPostF env ret top regs m tg r M' r' m') (e10 : r .x10 = top + 18446744073709551336#64)
    (h : Model.TM.nextScalar.run tg = none) : m'.getMem (top + 18446744073709551336#64) = 1#64 := by
  unfold NsPostF at hQ
  have hQ := hQ.2
  unfold NextScalar.Post at hQ
  rw [h] at hQ
  obtain ⟨htag, -⟩ := hQ
  rw [e10] at htag
  simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Err.tag, BitVec.add_zero] at htag
  exact htag

/-- `BaseM` after `next_scalar`. -/
theorem ns_base {tg : Model.TState} {r r' : Reg → Word} {M' m' : MachineState}
    (hQ : NsPostF env ret top regs m tg r M' r' m') : BaseM env ret top regs m m' := by
  unfold NsPostF NsPost at hQ
  exact hQ.1

/-! ## The mirror after the roots -/

theorem g_none1 (h : Model.TM.nextScalar.run t = none) : G t regs = none := by
  unfold G
  rw [verifyGkr_run, h]
  rfl

theorem g_none2 {x1 : E} {t1 : Model.TState} (h1 : Model.TM.nextScalar.run t = some (x1, t1))
    (h : Model.TM.nextScalar.run t1 = none) : G t regs = none := by
  unfold G
  rw [verifyGkr_run, h1, Option.bind_some]
  dsimp only
  rw [h]
  rfl

theorem g_some {x1 x2 : E} {t1 t2 : Model.TState} (h1 : Model.TM.nextScalar.run t = some (x1, t1))
    (h2 : Model.TM.nextScalar.run t1 = some (x2, t2)) :
    G t regs = finR x2 ((Model.gkrLoopRust (regs .x11).toNat [x1, x1, x2] []).run t2) := by
  unfold G
  rw [verifyGkr_run, h1, Option.bind_some]
  dsimp only
  rw [h2, Option.bind_some]

/-- **The mirror's whole run at the head**, the count root's limbs `(a, b)`. -/
theorem g_head {x1 x2 : E} {t1 t2 : Model.TState} {a b : Word} (h1 : Model.TM.nextScalar.run t = some (x1, t1))
    (h2 : Model.TM.nextScalar.run t1 = some (x2, t2)) (ha : a = (Model.limbs x2).1) (hb : b = (Model.limbs x2).2) :
    G t regs = finR (Model.ofLimbsW (a, b)) ((Model.gkrLoopRust (regs .x11).toNat [x1, x1, x2] []).run t2) := by
  rw [g_some h1 h2, ha, hb]
  exact congrArg (finR · _) (Model.ofLimbsW_limbs x2).symm

/-- **The mirror's whole run at depth `0`**: the count root, no point, the values `[x1, x1, x2]`. -/
theorem g_zero {x1 x2 : E} {t1 t2 : Model.TState} {a b : Word} (h1 : Model.TM.nextScalar.run t = some (x1, t1))
    (h2 : Model.TM.nextScalar.run t1 = some (x2, t2)) (hd : regs .x11 = 0#64) (ha : a = (Model.limbs x2).1)
    (hb : b = (Model.limbs x2).2) : G t regs = some ((Model.ofLimbsW (a, b), [], [x1, x1, x2]), t2) := by
  rw [g_head h1 h2 ha hb, hd, BitVec.toNat_ofNat, Nat.zero_mod, gkrLoop_zero]
  rfl

/-- The empty slice at the alignment. -/
theorem elist_nil {M : MachineState} : SliceArgs EListAt M 8#64 0#64 (([] : List E).map Model.limbs) :=
  ⟨rfl, by simp, fun k hk => by simp at hk⟩

theorem nextScalar_proof {t' : Model.TState} {x : E} (h : Model.TM.nextScalar.run t = some (x, t')) :
    t'.proof = t.proof := by
  simp only [Model.TM.nextScalar, StateT.run] at h
  split at h
  · obtain ⟨s, -, hs⟩ := Option.map_eq_some_iff.1 h
    cases hs
    rfl
  · cases h

/-- The head's grind: `grinding_bits(2)` is `0`, truncated to `u32`. -/
theorem gb0 : BitVec.ofNat 64 (Model.grindingBitsRust (0#64 ++ 2#64)) <<< 32 >>> 32 = 0#64 := by
  have h : Model.grindingBitsRust (0#64 ++ 2#64) = 0 := by
    rw [Model.grindingBitsRust_eq]
    have e : (0#64 ++ 2#64 : BitVec 128).toNat = 2 := by
      rw [BitVec.toNat_append]; simp
    rw [e]
    rfl
  rw [h]
  rfl

/-! ## The values' block -/

/-- The six stores keep every word from `q + 48` on. -/
theorem vals6_get {M : MachineState} {q : Word} (hq : q.toNat + 48 < 2 ^ 64) (v0 v1 v2 v3 v4 v5 : Word) (b : Word)
    (hb : q.toNat + 48 ≤ b.toNat ∨ b.toNat + 8 ≤ q.toNat) : (Vals6 M q v0 v1 v2 v3 v4 v5).getMem b = M.getMem b := by
  simp only [Vals6]
  repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
    (try simp only [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))]

/-- **The block holds the three values** `[(a, b), (a, b), (c, d)]`. -/
theorem vals6_elist {M : MachineState} {q : Word} (hq : q.toNat + 48 < 2 ^ 64) (a b c d : Word) :
    EListAt (Vals6 M q a b a b c d) q [(a, b), (a, b), (c, d)] := by
  refine ⟨by simp only [List.length_cons, List.length_nil, Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  simp only [List.length_cons, List.length_nil] at hk
  simp only [EAt, Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
  · simp only [Vals6, List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.mul_one,
      Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
    constructor <;>
    · repeat first
        | rw [MachineState.getMem_setMem_eq]
        | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]

/-- The values' block: `Vals6` of `[x1, x1, (c, d)]`. -/
abbrev ValsM (m2 : MachineState) (q : Word) (x1 : E) (c d : Word) : MachineState :=
  Vals6 m2 q (Model.limbs x1).1 (Model.limbs x1).2 (Model.limbs x1).1 (Model.limbs x1).2 c d

/-- **The values stored into `alloc(48)`'s block** `q`, after `next_scalar`'s memory `m1` and `alloc`'s `m2`:
    `BaseM`, the block's `VecOk`, the transcript at `t2` kept, `NEXT` kept, the block holding `[x1, x1, x2]` and
    allocated by the call. -/
theorem vals_okF (hS : Spec.Bus.VerifyGkr.Pre env t regs m) (h2 : regs .x2 = top)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) {m1 m2 : MachineState}
    {q c d : Word} {x1 x2 : E} {t2 : Model.TState} (b1 : BaseM env ret top regs m m1)
    (b2 : BaseM env ret top regs m m2)
    (k2 : ∀ a : Word, (a.toNat < (env.next m1).toNat ∨ top.toNat - 416 ≤ a.toNat) → m2.getMem a = m1.getMem a)
    (hq : (env.next m1).toNat ≤ q.toNat) (hq2 : q.toNat + 48 = (env.next m2).toNat) (hal : q.toNat % 8 = 0)
    (hge : 0x10000000 ≤ (env.next m).toNat) (hT2 : TranscriptAt env m1 (regs .x12) t2) (hpf : t2.proof = t.proof)
    (hc : c = (Model.limbs x2).1) (hd : d = (Model.limbs x2).2) :
    BaseM env ret top regs m (ValsM m2 q x1 c d) ∧ GkrT.VecOk env (ValsM m2 q x1 c d) 3#64 q 3#64 ∧
      TrW env t regs (ValsM m2 q x1 c d) t2 ∧ env.next (ValsM m2 q x1 c d) = env.next m2 ∧
      EListAt (ValsM m2 q x1 c d) q ([x1, x1, x2].map Model.limbs) ∧
      env.Fresh m (ValsM m2 q x1 c d) q (Layouts.E.byteSize * 3) := by
  have hlay := env.layout
  have hnx2 := b2.1.1.2.1
  have hn1 := b1.1.1.1
  obtain ⟨b, hv⟩ := GkrT.vals6 hO b2 hlim (q := q) (by omega) hq2 hal hge (Model.limbs x1).1 (Model.limbs x1).2
    (Model.limbs x1).1 (Model.limbs x1).2 c d
  have hget := vals6_get (M := m2) (q := q) (by omega) (Model.limbs x1).1 (Model.limbs x1).2 (Model.limbs x1).1
    (Model.limbs x1).2 c d
  have hn : env.next (ValsM m2 q x1 c d) = env.next m2 := hget _ (.inl (by omega))
  have hT1 := hS.2.1
  rw [h2] at hT1
  unfold InFrame at hT1
  simp only [Layouts.Transcript.byteSize] at hT1
  refine ⟨b, hv, ⟨tr_reG hS h2 (by omega) b hT2 hpf fun e he => ?_, hpf⟩, hn, ?_, ?_⟩
  · unfold InRange at he
    simp only [Layouts.Transcript.byteSize] at he
    rw [hget e (.inl (by omega)), k2 e (.inr (by omega))]
  · have e : [x1, x1, x2].map Model.limbs =
        [((Model.limbs x1).1, (Model.limbs x1).2), ((Model.limbs x1).1, (Model.limbs x1).2), (c, d)] := by
      rw [hc, hd]; rfl
    rw [e]
    exact vals6_elist (by omega) _ _ _ _
  · unfold Env.Fresh
    rw [hn]
    simp only [Layouts.E.byteSize]
    omega

/-- The two stores into the frame's slots `sp + 0x30` and `sp + 0x38` keep every word outside the frame. -/
theorem slots2_get {X : MachineState} (hlim : 416 ≤ top.toNat) (v w a : Word)
    (ha : a.toNat < top.toNat - 416 ∨ top.toNat ≤ a.toNat) :
    ((X.setMem (top + 18446744073709551248#64) v).setMem (top + 18446744073709551256#64) w).getMem a =
      X.getMem a := by
  have e1 : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by tn
  have e2 : (top + 18446744073709551256#64).toNat = top.toNat - 360 := by tn
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e2]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1]; omega))]

end Rv64mc.Proof.Bus.GkrW
