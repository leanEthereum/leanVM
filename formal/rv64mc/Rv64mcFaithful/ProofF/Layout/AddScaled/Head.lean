/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Head

  **One term's search** (labels 81 to 166): from the outer loop's head, `self`'s length loaded; an empty `self`
  straight to the insert path at index `0` (labels 106 to 113); one monomial to the last comparison (label 86); more
  to the search loop (labels 114 to 116, `search_loop`) and then the last comparison (`last_cmp`); then the tail and
  the equality test (`tail`). Out at label 167 (insert) or 233 (update) with the index `partitionPointRust` of
  `self`'s monomials at the predicate `· < b`.

  ## Main results

  * `pp_one`, `pp_big`, `head`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Tail

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {top : Word} {m0 : MachineState}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- `partition_point` on one element: `1` where it is below `b`, else `0`. -/
theorem pp_one {ms : List (List Nat)} {b : List Nat} (h : ms.length = 1) :
    Model.partitionPointRust ms (fun m => decide (m < b)) =
      0 + if ms[0]'(by omega) < b then 1 else 0 := by
  unfold Model.partitionPointRust
  rw [Model.partitionLoop]
  simp only [h, show ¬ (1 = 0) by decide, ↓reduceIte, show ¬ 1 < 1 by decide, predAt_lt (show 0 < ms.length by omega)]
  by_cases hb : ms[0]'(by omega) < b <;> simp [hb]

/-- `partition_point` on two or more elements: the loop's base, then the last comparison. -/
theorem pp_big {ms : List (List Nat)} {b : List Nat} (h : 2 ≤ ms.length) :
    Model.partitionPointRust ms (fun m => decide (m < b)) =
      Model.partitionLoop ms (fun m => decide (m < b)) ms.length 0 +
        if ms[Model.partitionLoop ms (fun m => decide (m < b)) ms.length 0]'
            (Model.partitionLoop_lt ms _ _ 0 (by omega) (by omega)) < b then 1 else 0 := by
  unfold Model.partitionPointRust
  simp only [show ¬ ms.length = 0 by omega, ↓reduceIte,
    predAt_lt (Model.partitionLoop_lt ms (fun m => decide (m < b)) ms.length 0 (by omega) (by omega))]
  by_cases hb : ms[Model.partitionLoop ms (fun m => decide (m < b)) ms.length 0]'
      (Model.partitionLoop_lt ms _ _ 0 (by omega) (by omega)) < b <;> simp [hb]

/-- `self`'s monomials' `partition_point` at `b`: the index the search returns. -/
abbrev ppIdx (ms : List (List Nat)) (b : List Nat) : Nat := Model.partitionPointRust ms (fun m => decide (m < b))

theorem KeepT.trans {r r' r'' : Reg → Word} (h : KeepT r r') (h' : KeepT r' r'') : KeepT r r'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.1.trans h.2.2.2.2.1, h'.2.2.2.2.2.trans h.2.2.2.2.2⟩

/-- **The tail, for the head's continuations**: entered with the head's registers kept (`KeepT`), at a base and a
last comparison whose sum is `ppIdx ms b`. -/
theorem tail_of (F : Fx env p i L top m0) (hM : Hyp.MemcmpH env p L.memcmp.idx 0) {M : MachineState}
    {ms : List (List Nat)} {b : List Nat} {ptr pb base d : Nat} (hm : MonosAt M ptr ms)
    (hb : b = [] ∨ UsizesAt M pb b) {r rt : Reg → Word} (hK : KeepT r rt) (hd : d ≤ 1)
    (hidx : ppIdx ms b = base + d) (hle : base + d ≤ ms.length)
    (h2 : r .x2 = top + 0xffffffffffffff40#64) (hS : env.Static M) (hcode : M.code = m0.code)
    (h8 : r .x8 = BitVec.ofNat 64 ptr) (h19 : rt .x19 = BitVec.ofNat 64 base) (h10 : rt .x10 = BitVec.ofNat 64 d)
    (h28 : rt .x28 = BitVec.ofNat 64 ms.length)
    (hgp : M.getMem (r .x23 + 8#64) = BitVec.ofNat 64 pb)
    (hgl : M.getMem (r .x23 + 16#64) = BitVec.ofNat 64 b.length) (hgt : (r .x23).toNat + 40 ≤ 0x78000000)
    (hgt0 : 0x10000000 ≤ (r .x23).toNat) (hgt8 : (r .x23).toNat % 8 = 0)
    (hins : ∀ r' M', SMem env (r .x2) ms.length M M' → KeepT r r' → r' .x19 = BitVec.ofNat 64 (ppIdx ms b) →
      r' .x24 = r .x23 + 40#64 → r' .x20 = BitVec.ofNat 64 (8 * ppIdx ms b) →
      r' .x9 = BitVec.ofNat 64 (32 * ppIdx ms b) → r' .x18 = BitVec.ofNat 64 b.length →
      (∀ h : ppIdx ms b < ms.length, ms[ppIdx ms b] ≠ b) → At p i Q ret top rest 334 r' M')
    (hupd : ∀ r' M', SMem env (r .x2) ms.length M M' → KeepT r r' → r' .x19 = BitVec.ofNat 64 (ppIdx ms b) →
      r' .x24 = r .x23 + 40#64 → r' .x20 = BitVec.ofNat 64 (8 * ppIdx ms b) →
      r' .x9 = BitVec.ofNat 64 (32 * ppIdx ms b) → r' .x26 = BitVec.ofNat 64 (ptr + 40 * ppIdx ms b) →
      (∃ h : ppIdx ms b < ms.length, ms[ppIdx ms b] = b) → At p i Q ret top rest 466 r' M') :
    At p i Q ret top rest 296 rt M := by
  obtain ⟨k2, k8, -, k23, -, -⟩ := id hK
  rw [hidx] at hins hupd
  rw [← k23] at hgp hgl hgt hgt0 hgt8
  refine tail F hM hm hb hd hle (by rw [k2, h2]) hS hcode (by rw [k8, h8]) h19 h10 h28 hgp hgl hgt hgt0 hgt8
    (fun r' M' hSM hK' e19 e24 e20 e9 e18 hne => hins r' M' (by rw [← k2]; exact hSM) (hK.trans hK') e19
      (by rw [e24, k23]) e20 e9 e18 hne)
    fun r' M' hSM hK' e19 e24 e20 e9 e26 heq => hupd r' M' (by rw [← k2]; exact hSM) (hK.trans hK') e19
      (by rw [e24, k23]) e20 e9 e26 heq

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- **One term's search** (label 81): `self`'s length at `x5 + 16`, its monomials `ms` at `x8` (where any),
`other`'s term at `x23` with the monomial `b`; out at label 167 (insert) or 233 (update) at the index `ppIdx ms b`. -/
theorem head (F : Fx env p i L top m0) (hM : Hyp.MemcmpH env p L.memcmp.idx 0) {M : MachineState}
    {ms : List (List Nat)} {b : List Nat} {ptr pb : Nat} (hm : ms = [] ∨ MonosAt M ptr ms)
    (hb : b = [] ∨ UsizesAt M pb b) {r : Reg → Word}
    (h2 : r .x2 = top + 0xffffffffffffff40#64) (hS : env.Static M) (hcode : M.code = m0.code)
    (h8 : r .x8 = BitVec.ofNat 64 ptr) (h27 : r .x27 = 1#64)
    (h5 : M.getMem (r .x5 + 16#64) = BitVec.ofNat 64 ms.length) (h5w : inWindow (r .x5 + 16#64) 8 = true)
    (h5a : (r .x5 + 16#64).toNat % 8 = 0)
    (hgp : M.getMem (r .x23 + 8#64) = BitVec.ofNat 64 pb)
    (hgl : M.getMem (r .x23 + 16#64) = BitVec.ofNat 64 b.length) (hgt : (r .x23).toNat + 40 ≤ 0x78000000)
    (hgt0 : 0x10000000 ≤ (r .x23).toNat) (hgt8 : (r .x23).toNat % 8 = 0)
    (hins : ∀ r' M', SMem env (r .x2) ms.length M M' → KeepT r r' → r' .x19 = BitVec.ofNat 64 (ppIdx ms b) →
      r' .x24 = r .x23 + 40#64 → r' .x20 = BitVec.ofNat 64 (8 * ppIdx ms b) →
      r' .x9 = BitVec.ofNat 64 (32 * ppIdx ms b) → r' .x18 = BitVec.ofNat 64 b.length →
      (∀ h : ppIdx ms b < ms.length, ms[ppIdx ms b] ≠ b) → At p i Q ret top rest 334 r' M')
    (hupd : ∀ r' M', SMem env (r .x2) ms.length M M' → KeepT r r' → r' .x19 = BitVec.ofNat 64 (ppIdx ms b) →
      r' .x24 = r .x23 + 40#64 → r' .x20 = BitVec.ofNat 64 (8 * ppIdx ms b) →
      r' .x9 = BitVec.ofNat 64 (32 * ppIdx ms b) → r' .x26 = BitVec.ofNat 64 (ptr + 40 * ppIdx ms b) →
      (∃ h : ppIdx ms b < ms.length, ms[ppIdx ms b] = b) → At p i Q ret top rest 466 r' M') :
    At p i Q ret top rest 162 r M := by
  have hp := F.hp
  have hL := F.hL
  have hl : ms.length < 2 ^ 32 := by
    rcases hm with h | ⟨-, h1, h2, -⟩
    · rw [h]; decide
    · omega
  unfold At
  have hlen : (M.getMem (r .x5 + 16#64)).toNat = ms.length := by rw [h5, BitVec.toNat_ofNat]; omega
  obtain ⟨wf1, -, -, -, -, -, -, wf8, -⟩ := F.win.winFacts
  have hroom := F.room
  have hsp : (r .x2).toNat = top.toNat - 192 := by rw [h2]; exact Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have hs56 : (r .x2 + 56#64).toNat = top.toNat - 192 + 56 := by
    rw [BitVec.toNat_add, hsp]; have : (56#64 : Word).toNat = 56 := rfl; omega
  rv_symT hp stop [174, 224, 240, 334]
  · exact h5w
  all_goals try (exact absurd hc_1 hc)
  all_goals try (exact absurd hc_1 hc_2)
  · exact (F.win.after hcode).noCodeAt (by rw [inWindow_iff, hs56]; omega) (by decide)
  · -- `self` empty: index 0, insert
    have hz : ms = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hc]; rfl)
    subst hz
    rv_symT hp stop [334]
    refine hins _ _ ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ rfl ?_ ?_ ?_ fun h => absurd h (by simp)
    · exact ⟨by rw [MachineState.getMem_setMem_eq, h5], fun a ha _ => MachineState.getMem_setMem_ne ha,
        env.static_setMem_stack hS (by omega), MachineState.code_setMem⟩
    all_goals simp only [updReg, reduceCtorEq, ↓reduceIte, ppIdx, Model.partitionPointRust, List.length_nil]
    all_goals first | rfl | rw [getMem_setMem_below (by
      rw [BitVec.toNat_add]; have : (16#64 : Word).toNat = 16 := rfl; omega), hgl]
  · -- two or more: the search loop, the last comparison, the tail
    have h2l : 2 ≤ ms.length := by
      have h0 : ms.length ≠ 0 := fun e => hc_1 (by rw [h5, e])
      have h1 : ms.length ≠ 1 := fun e => hc (by rw [h5, e, h27])
      omega
    replace hm : MonosAt M ptr ms := hm.resolve_left fun h => by rw [h] at h2l; exact absurd h2l (by decide)
    refine search_loop F hm hb ms.length 0 _ h2l (by omega) ?_ ?_ ?_ ?_ ?_ ?_ fun r1 hK1 e19 => ?_
    all_goals try simp only [updReg, reduceCtorEq, ↓reduceIte, h5, h8, hgp, hgl, h27]
    have hpl := Model.partitionLoop_lt ms (fun m => decide (m < b)) ms.length 0 (by omega) (by omega)
    have k1 : ∀ x : Reg, x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x12 → x ≠ .x13 → x ≠ .x14 → x ≠ .x15 → x ≠ .x16 →
        x ≠ .x17 → x ≠ .x19 → r1 x = r x → True := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    refine last_cmp F hm hb hpl e19 ?_ ?_ ?_ fun r2 hK2 e10 => ?_
    · rw [hK1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; simp only [updReg, reduceCtorEq, ↓reduceIte, h8]
    · rw [hK1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; simp only [updReg, reduceCtorEq, ↓reduceIte, hgl]
    · rw [hK1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; simp only [updReg, reduceCtorEq, ↓reduceIte, hgp]
    have kS : ∀ x : Reg, x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x11 → x ≠ .x12 → x ≠ .x13 → x ≠ .x14 →
        x ≠ .x15 → x ≠ .x16 → x ≠ .x17 → x ≠ .x19 → x ≠ .x28 → r2 x = r x :=
      fun x a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a19 a28 =>
      (hK2 x a10 a11 a12 a13 a14 a15 a16).trans ((hK1 x a5 a6 a7 a12 a13 a14 a15 a16 a17 a19).trans
        (by simp only [updReg, a10, a11, a12, a13, a19, a28, ↓reduceIte]))
    refine tail_of F hM hm hb (rt := r2) (base := Model.partitionLoop ms (fun m => decide (m < b)) ms.length 0)
      (d := if ms[Model.partitionLoop ms (fun m => decide (m < b)) ms.length 0] < b then 1 else 0)
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (by split <;> omega) (pp_big h2l) (by split <;> omega) h2 hS hcode h8 ?_ ?_ ?_
      hgp hgl hgt hgt0 hgt8 hins hupd
    all_goals first
      | exact kS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
      | skip
    · rw [hK2 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e19]
    · rw [e10]; split <;> rfl
    · rw [hK2 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hK1 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)]
      simp only [updReg, reduceCtorEq, ↓reduceIte, h5]
  · -- one: the last comparison, the tail
    have h1 : ms.length = 1 := by
      have := congrArg BitVec.toNat hc
      rw [h5, h27, BitVec.toNat_ofNat] at this
      have : (1#64 : Word).toNat = 1 := rfl
      omega
    have h0 : 0 < ms.length := by omega
    replace hm : MonosAt M ptr ms := hm.resolve_left fun h => by rw [h] at h0; exact absurd h0 (by decide)
    refine last_cmp F hm hb h0 (base := 0) ?_ ?_ ?_ ?_ fun r2 hK2 e10 => ?_
    all_goals try simp only [updReg, reduceCtorEq, ↓reduceIte, h8, hgp, hgl]
    have kS : ∀ x : Reg, x ≠ .x10 → x ≠ .x11 → x ≠ .x12 → x ≠ .x13 → x ≠ .x14 → x ≠ .x15 → x ≠ .x16 →
        x ≠ .x19 → x ≠ .x28 → r2 x = r x := fun x a10 a11 a12 a13 a14 a15 a16 a19 a28 =>
      (hK2 x a10 a11 a12 a13 a14 a15 a16).trans (by simp only [updReg, a10, a11, a19, a28, ↓reduceIte])
    refine tail_of F hM hm hb (rt := r2) (base := 0) (d := if ms[0] < b then 1 else 0)
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (by split <;> omega) (pp_one h1) (by split <;> omega) h2 hS hcode h8 ?_ ?_ ?_
      hgp hgl hgt hgt0 hgt8 hins hupd
    all_goals first
      | exact kS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)
      | skip
    · rw [hK2 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [updReg, reduceCtorEq, ↓reduceIte]
    · rw [e10]; split <;> rfl
    · rw [hK2 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [updReg, reduceCtorEq, ↓reduceIte, h5]

end Rv64mc.ProofF.Layout.AddScaled
