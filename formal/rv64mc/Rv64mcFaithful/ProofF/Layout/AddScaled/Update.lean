/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Update

  **The update path** (labels 233 to 297): `other`'s coefficient `c` times the weight `w` (three `clmul`s and the
  inlined reduction, `Model.eMul w c`), added into `self`'s coefficient at `x26`; then to the outer loop's head
  (label 81) or, past `other`'s last term, the epilogue (label 308).

  ## Main definitions

  * `UMem`

  ## Main results

  * `update`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Head
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {top : Word} {m0 : MachineState}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **The registers and memory after the update's three products** (label 252): the products of the weight's limbs
`w0`, `w1` and `other`'s coefficient's `c0`, `c1` (and of their sums) in `x22`, `x23`, `x24`, `x25`, `x10`, `x11`;
`x9` the next term of `other`; the memory as at the entry outside the callees' stacks below `sp`. -/
structure Prods (env : EnvH) (r : Reg → Word) (M : MachineState) (w0 w1 c0 c1 : Word) (r' : Reg → Word)
    (M' : MachineState) : Prop where
  x2 : r' .x2 = r .x2
  x8 : r' .x8 = r .x8
  x9 : r' .x9 = r .x24
  x26 : r' .x26 = r .x26
  x27 : r' .x27 = r .x27
  x22 : r' .x22 = lo128 (Model.clmul w0 c0)
  x23 : r' .x23 = hi128 (Model.clmul w0 c0)
  x24 : r' .x24 = lo128 (Model.clmul w1 c1)
  x25 : r' .x25 = hi128 (Model.clmul w1 c1)
  x10 : r' .x10 = lo128 (Model.clmul (w0 ^^^ w1) (c1 ^^^ c0))
  x11 : r' .x11 = hi128 (Model.clmul (w0 ^^^ w1) (c1 ^^^ c0))
  mem : ∀ a : Word, ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (r .x2).toNat) → M'.getMem a = M.getMem a
  st : env.Static M'
  code : M'.code = M.code

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- **The update's three products** (labels 233 to 251). -/
theorem upd_prods (F : Fx env p i L top m0) {needC : Nat} (hC : Hyp.ClmulC env p L.clmul.idx needC)
    (hroomC : env.stackLimit.toNat + 0xc0 + needC ≤ top.toNat) {M : MachineState} {r : Reg → Word}
    {w0 w1 c0 c1 : Word}
    (h2 : r .x2 = top + 0xffffffffffffff40#64) (hS : env.Static M) (hcode : M.code = m0.code)
    (hw0 : M.getMem (r .x2 + 16#64) = w0) (hw1 : M.getMem (r .x2 + 24#64) = w1)
    (hwx : M.getMem (r .x2) = w0 ^^^ w1)
    (hc0 : M.getMem (r .x23 + 24#64) = c0) (hc1 : M.getMem (r .x23 + 32#64) = c1)
    (hgt : (r .x23).toNat + 40 ≤ 0x78000000) (hgt0 : 0x10000000 ≤ (r .x23).toNat) (hgt8 : (r .x23).toNat % 8 = 0)
    (hk : ∀ r' M', Prods env r M w0 w1 c0 c1 r' M' → At p i Q ret top rest 504 r' M') :
    At p i Q ret top rest 466 r M := by
  have hp := F.hp
  have hL := F.hL
  have hC' := Rv64mc.ProofF.Shared.keepAbove hC
  obtain ⟨wf1, -, -, -, -, -, -, wf8, -⟩ := F.win.winFacts
  have hroom := F.room
  have hal := F.al
  have hsp : (r .x2).toNat = top.toNat - 192 := by rw [h2]; exact Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  unfold At
  rv_symT hp stop [504] with [hL] using [hC']
  · omega
  · exact hS
  · omega
  · exact (F.win.callee (by omega)).after hcode
  · omega
  · omega
  · exact (F.win.callee (by omega)).after (by rw [hret1_19, hcode])
  · omega
  · omega
  · exact (F.win.callee (by omega)).after (by rw [hret2_19, hret1_19, hcode])
  · have hS' : ∀ a : Word, ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (r .x2).toNat) →
        ¬ StackW env (r .x2) (fun _ => False) a := fun a ha h => by rcases h with h | h <;> [exact ha h; exact h]
    have h24 : r .x2 ≤ r .x2 + 24#64 := by
      rw [BitVec.le_def, BitVec.toNat_add]; have : (24#64 : Word).toNat = 24 := rfl; omega
    refine hk _ _ ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, hret3_15, ?_⟩
    · show lo128 _ = _; rw [hw0, hc0]
    · show hi128 _ = _; rw [hw0, hc0]
    · show lo128 _ = _; rw [hret1_18 _ h24, hw1, hc1]
    · show hi128 _ = _; rw [hret1_18 _ h24, hw1, hc1]
    · show lo128 _ = _; rw [hwx, hc1, hc0]
    · show hi128 _ = _; rw [hwx, hc1, hc0]
    · rw [hret3_14 _ (hS' a ha), hret2_14 _ (hS' a ha), hret1_14 _ (hS' a ha)]
    · rw [hret3_19, hret2_19, hret1_19]

/-- `self`'s coefficient words after the update: the old ones plus the product's. -/
abbrev newCoef (o0 o1 w0 w1 c0 c1 : Word) : Word × Word :=
  (o0 ^^^ (Model.eMul (w0, w1) (c0, c1)).1, o1 ^^^ (Model.eMul (w0, w1) (c0, c1)).2)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- **The update's sum and stores** (labels 252 to 297): the reduction, `self`'s coefficient at `x26` updated, then
to the outer loop's head (label 81) where `other` has a term left, else to the epilogue (label 308). -/
theorem upd_store (F : Fx env p i L top m0) {M : MachineState} {r : Reg → Word} {w0 w1 c0 c1 o0 o1 : Word}
    (h2 : r .x2 = top + 0xffffffffffffff40#64) (hcode : M.code = m0.code)
    (h22 : r .x22 = lo128 (Model.clmul w0 c0)) (h23 : r .x23 = hi128 (Model.clmul w0 c0))
    (h24 : r .x24 = lo128 (Model.clmul w1 c1)) (h25 : r .x25 = hi128 (Model.clmul w1 c1))
    (h10 : r .x10 = lo128 (Model.clmul (w0 ^^^ w1) (c1 ^^^ c0)))
    (h11 : r .x11 = hi128 (Model.clmul (w0 ^^^ w1) (c1 ^^^ c0)))
    (ho0 : M.getMem (r .x26 + 24#64) = o0) (ho1 : M.getMem (r .x26 + 32#64) = o1)
    (hct : (r .x26).toNat + 40 ≤ 0x78000000) (hct0 : 0x10000000 ≤ (r .x26).toNat) (hct8 : (r .x26).toNat % 8 = 0)
    (hnext : ∀ r' M', M' = (M.setMem (r .x26 + 24#64) (newCoef o0 o1 w0 w1 c0 c1).1).setMem (r .x26 + 32#64)
        (newCoef o0 o1 w0 w1 c0 c1).2 → r' .x2 = r .x2 → r' .x8 = r .x8 → r' .x27 = r .x27 → r' .x23 = r .x9 →
        r' .x5 = M.getMem (r .x2 + 32#64) → r .x9 ≠ M.getMem (r .x2 + 8#64) → At p i Q ret top rest 162 r' M')
    (hend : ∀ r' M', M' = (M.setMem (r .x26 + 24#64) (newCoef o0 o1 w0 w1 c0 c1).1).setMem (r .x26 + 32#64)
        (newCoef o0 o1 w0 w1 c0 c1).2 → r' .x2 = r .x2 → r' .x8 = r .x8 → r' .x27 = r .x27 →
        r .x9 = M.getMem (r .x2 + 8#64) → At p i Q ret top rest 616 r' M') :
    At p i Q ret top rest 504 r M := by
  have hp := F.hp
  obtain ⟨wf1, -, -, -, -, -, -, wf8, -⟩ := F.win.winFacts
  have hroom := F.room
  have hsp : (r .x2).toNat = top.toNat - 192 := by rw [h2]; exact Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have e24 : (r .x26 + 24#64).toNat = (r .x26).toNat + 24 := by
    rw [BitVec.toNat_add]; have : (24#64 : Word).toNat = 24 := rfl; omega
  have e32 : (r .x26 + 32#64).toNat = (r .x26).toNat + 32 := by
    rw [BitVec.toNat_add]; have : (32#64 : Word).toNat = 32 := rfl; omega
  have e8 : (r .x2 + 8#64).toNat = top.toNat - 192 + 8 := by
    rw [BitVec.toNat_add, hsp]; have : (8#64 : Word).toNat = 8 := rfl; omega
  have hab : ∀ {x a v : Word} {M' : MachineState}, x.toNat < a.toNat → (M'.setMem x v).getMem a = M'.getMem a :=
    fun h => MachineState.getMem_setMem_ne fun e => by rw [e] at h; omega
  have h8k : ∀ {M' : MachineState} {v0 v1 : Word},
      ((M'.setMem (r .x26 + 24#64) v0).setMem (r .x26 + 32#64) v1).getMem (r .x2 + 8#64) = M'.getMem (r .x2 + 8#64) :=
    by intro M' v0 v1; rw [hab (by omega), hab (by omega)]
  have hV : ∀ {v0 v1 : Word}, v0 = (newCoef o0 o1 w0 w1 c0 c1).1 → v1 = (newCoef o0 o1 w0 w1 c0 c1).2 →
      (M.setMem (r .x26 + 24#64) v0).setMem (r .x26 + 32#64) v1 =
        (M.setMem (r .x26 + 24#64) (newCoef o0 o1 w0 w1 c0 c1).1).setMem (r .x26 + 32#64)
          (newCoef o0 o1 w0 w1 c0 c1).2 := by
    intro v0 v1 h0 h1; rw [h0, h1]
  have hx : c1 ^^^ c0 = c0 ^^^ c1 := BitVec.xor_comm c1 c0
  unfold At
  rv_symT hp stop [162, 616]
  · exact (F.win.after hcode).noCodeAt (by rw [inWindow_iff, e24]; omega) (by decide)
  · exact (F.win.after (by simp only [MachineState.code_setMem, hcode])).noCodeAt
      (by rw [inWindow_iff, e32]; omega) (by decide)
  all_goals
    rw [h8k] at hc
  · refine hnext _ _ (hV ?_ ?_) ?_ ?_ ?_ ?_ ?_ hc
    · simp only [ho0, h22, h23, h24, h25, h10, h11, hx]
      rw [Rv64mc.ProofF.Shared.eMul_eq_halves]
      field_norm
      ac_rfl
    · simp only [ho1, h22, h23, h24, h25, h10, h11, hx]
      rw [Rv64mc.ProofF.Shared.eMul_eq_halves]
      field_norm
      ac_rfl
    all_goals simp only [updReg, reduceCtorEq, ↓reduceIte]
  · refine hend _ _ (hV ?_ ?_) ?_ ?_ ?_ (by simpa using hc)
    · simp only [ho0, h22, h23, h24, h25, h10, h11, hx]
      rw [Rv64mc.ProofF.Shared.eMul_eq_halves]
      field_norm
      ac_rfl
    · simp only [ho1, h22, h23, h24, h25, h10, h11, hx]
      rw [Rv64mc.ProofF.Shared.eMul_eq_halves]
      field_norm
      ac_rfl
    all_goals simp only [updReg, reduceCtorEq, ↓reduceIte]

/-- **The memory after the update**: `self`'s coefficient at `c` the words `n`, every other word outside the
callees' stacks below `sp` as before; static data and code kept. -/
def UMem (env : EnvH) (sp c : Word) (n : Word × Word) (M M' : MachineState) : Prop :=
  M'.getMem (c + 24#64) = n.1 ∧ M'.getMem (c + 32#64) = n.2 ∧
    (∀ a : Word, a ≠ c + 24#64 → a ≠ c + 32#64 → ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) →
      M'.getMem a = M.getMem a) ∧ env.Static M' ∧ M'.code = M.code

/-- **The update path** (labels 233 to 297): `self`'s coefficient at `x26` (the words `o0`, `o1`) plus the weight
`w0`, `w1` times `other`'s coefficient `c0`, `c1` (`Model.eMul`); out at label 81 with `x23` `other`'s next term
(`x24`) where it is not the end (`sp + 8`), else at label 308. -/
theorem update (F : Fx env p i L top m0) {needC : Nat} (hC : Hyp.ClmulC env p L.clmul.idx needC)
    (hroomC : env.stackLimit.toNat + 0xc0 + needC ≤ top.toNat) {M : MachineState} {r : Reg → Word}
    {w0 w1 c0 c1 o0 o1 : Word}
    (h2 : r .x2 = top + 0xffffffffffffff40#64) (hS : env.Static M) (hcode : M.code = m0.code)
    (hw0 : M.getMem (r .x2 + 16#64) = w0) (hw1 : M.getMem (r .x2 + 24#64) = w1)
    (hwx : M.getMem (r .x2) = w0 ^^^ w1)
    (hc0 : M.getMem (r .x23 + 24#64) = c0) (hc1 : M.getMem (r .x23 + 32#64) = c1)
    (ho0 : M.getMem (r .x26 + 24#64) = o0) (ho1 : M.getMem (r .x26 + 32#64) = o1)
    (hgt : (r .x23).toNat + 40 ≤ 0x78000000) (hgt0 : 0x10000000 ≤ (r .x23).toNat) (hgt8 : (r .x23).toNat % 8 = 0)
    (hct : (r .x26).toNat + 40 ≤ env.alloc.top) (hct0 : 0x10000000 ≤ (r .x26).toNat) (hct8 : (r .x26).toNat % 8 = 0)
    (hnext : ∀ r' M', UMem env (r .x2) (r .x26) (newCoef o0 o1 w0 w1 c0 c1) M M' → r' .x2 = r .x2 →
      r' .x8 = r .x8 → r' .x27 = r .x27 → r' .x23 = r .x24 → r' .x5 = M.getMem (r .x2 + 32#64) →
      r .x24 ≠ M.getMem (r .x2 + 8#64) → At p i Q ret top rest 162 r' M')
    (hend : ∀ r' M', UMem env (r .x2) (r .x26) (newCoef o0 o1 w0 w1 c0 c1) M M' → r' .x2 = r .x2 →
      r' .x8 = r .x8 → r' .x27 = r .x27 → r .x24 = M.getMem (r .x2 + 8#64) → At p i Q ret top rest 616 r' M') :
    At p i Q ret top rest 466 r M := by
  obtain ⟨wf1, -, -, -, -, wf6, wf7, wf8, wf9, -⟩ := F.win.winFacts
  have hroom := F.room
  have hsp : (r .x2).toNat = top.toNat - 192 := by rw [h2]; exact Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have nS : ∀ {a : Word} {k : Nat}, a.toNat = (r .x2).toNat + k →
      ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (r .x2).toNat) := fun h ⟨_, h'⟩ => by omega
  have nH : ∀ {a : Word} {k : Nat}, a.toNat = (r .x26).toNat + k → k < 40 →
      ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (r .x2).toNat) := fun h _ ⟨h', _⟩ => by omega
  have t : ∀ {a : Word} {k : Nat}, k < 2 ^ 32 → a.toNat + k < 2 ^ 64 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k :=
    fun hk ha => by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine upd_prods F hC hroomC h2 hS hcode hw0 hw1 hwx hc0 hc1 hgt hgt0 hgt8 fun r3 M3 hP => ?_
  have hm : ∀ {a : Word} {k : Nat}, a.toNat = (r .x26).toNat + k → k < 40 → M3.getMem a = M.getMem a :=
    fun h hk => hP.mem _ (nH h hk)
  refine upd_store F (r := r3) (M := M3) (o0 := o0) (o1 := o1) (by rw [hP.x2, h2]) (by rw [hP.code, hcode])
    hP.x22 hP.x23 hP.x24 hP.x25 hP.x10 hP.x11 (by rw [hP.x26, hm (t (k := 24) (by decide) (by omega)) (by decide), ho0])
    (by rw [hP.x26, hm (t (k := 32) (by decide) (by omega)) (by decide), ho1]) (by rw [hP.x26]; omega)
    (by rw [hP.x26]; omega) (by rw [hP.x26]; exact hct8) ?_ ?_
  all_goals
    intro r' M' hM' k2 k8 k27
    have hU : UMem env (r .x2) (r .x26) (newCoef o0 o1 w0 w1 c0 c1) M M' := by
      rw [hP.x26] at hM'
      subst hM'
      have hne : r .x26 + 24#64 ≠ r .x26 + 32#64 := fun e => by
        have := congrArg BitVec.toNat e
        rw [t (k := 24) (by decide) (by omega), t (k := 32) (by decide) (by omega)] at this; omega
      refine ⟨by rw [MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq],
        MachineState.getMem_setMem_eq, fun a a1 a2 hs => ?_, ?_, by simp only [MachineState.code_setMem, hP.code]⟩
      · rw [MachineState.getMem_setMem_ne a2, MachineState.getMem_setMem_ne a1, hP.mem a hs]
      · refine env.static_setMem (env.static_setMem hP.st (.inl ?_)) (.inl ?_)
        · rw [t (k := 24) (by decide) (by omega)]; omega
        · rw [t (k := 32) (by decide) (by omega)]; omega
    have e32 : M3.getMem (r .x2 + 32#64) = M.getMem (r .x2 + 32#64) :=
      hP.mem _ (nS (t (k := 32) (by decide) (by omega)))
    have e8 : M3.getMem (r .x2 + 8#64) = M.getMem (r .x2 + 8#64) := hP.mem _ (nS (t (k := 8) (by decide) (by omega)))
    rw [hP.x2] at k2 ⊢
    rw [hP.x8] at k8
    rw [hP.x27] at k27
  · intro k23 k5 hne
    exact hnext r' M' hU k2 k8 k27 (by rw [k23, hP.x9]) (by rw [k5, e32]) (by rw [← hP.x9, ← e8]; exact hne)
  · intro heq
    exact hend r' M' hU k2 k8 k27 (by rw [← hP.x9, ← e8]; exact heq)

end Rv64mc.ProofF.Layout.AddScaled
