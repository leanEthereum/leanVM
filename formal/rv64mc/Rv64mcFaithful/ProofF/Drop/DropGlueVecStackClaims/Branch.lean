/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecStackClaims.Branch

  The branches of `drop_glue::<Vec<(StackWeight, E)>>`'s loop body: the variant test on the weight's first word `t`
  (label 38 to 42 or 48: `Eq` where `t <s 0` and `t xor 2^63 = 0`, `Ring` where it is `1`, `PlacedRing` otherwise),
  the second buffers' capacity tests (labels 42, 60, 74, into the shared site of label 26), and the cursor (label 36).

  ## Main results

  * `tag`, `tail`, `next`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecStackClaims.Free

namespace Rv64mc.ProofF.Drop.StackClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap LeanVM.Parameters
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Drop.VecVecForm (toNat_addc word_eq ne_of_toNat_ne rd At)
open Rv64mc.ProofF.Shared (Wr HS hs_block)
open Rv64mc.ProofF.Drop.VecPairs (VecOk)
open Rv64mc.GenF.Core.Ptr.DropGlueVecTStackWeightEE (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {top : Word}
  {m0 M1 : MachineState} {live own : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
  {regs : Reg → Word} {PW : Word}

/-- `t xor 2^63 = 1` only at `t = 2^63 + 1`. -/
theorem xor_one {t : Word} (h : t ^^^ 0x8000000000000000#64 = 1#64) : t = 0x8000000000000001#64 := by
  have := congrArg (· ^^^ 0x8000000000000000#64) h
  simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at this
  rw [this]; decide

set_option rv_sym.heap true in
/-- **The variant test** (label 38): on the weight's first word `t`, to `Eq`'s test (label 42) where `t = 2^63`, to
`Ring`'s point (label 48, `a0 = 1`) where `t = 2^63 + 1`, to `PlacedRing`'s (label 48, `a0 ≠ 1`, `t` in `a3`)
otherwise. -/
theorem tag (F : Fx env p i L needD top m0) {P len k : Nat} {B : Hole} {rem fin : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : St env top live own m0 M1 regs PW r M) (hl : Lp P len k r)
    (hP8 : P % 8 = 0) (hB : B ∈ rem) (hBa : B.addr ≤ P + 80 * k) (hBs : P + 80 * k + 80 ≤ B.addr + B.size)
    (hHS : HS env live own m0 M rem fin)
    (hE : m0.getMem (BitVec.ofNat 64 (P + 80 * k)) = 0x8000000000000000#64 → ∀ r',
      St env top live own m0 M1 regs PW r' M → Lp P len k r' → At p i Q ret top rest 84 r' M)
    (hR : m0.getMem (BitVec.ofNat 64 (P + 80 * k)) = 0x8000000000000001#64 → ∀ r',
      St env top live own m0 M1 regs PW r' M → Lp P len k r' → r' .x10 = 1#64 → At p i Q ret top rest 96 r' M)
    (hP : m0.getMem (BitVec.ofNat 64 (P + 80 * k)) ≠ 0x8000000000000000#64 →
      m0.getMem (BitVec.ofNat 64 (P + 80 * k)) ≠ 0x8000000000000001#64 → ∀ r',
      St env top live own m0 M1 regs PW r' M → Lp P len k r' → r' .x10 ≠ 1#64 →
      r' .x13 = m0.getMem (BitVec.ofNat 64 (P + 80 * k)) → At p i Q ret top rest 96 r' M) :
    At p i Q ret top rest 76 r M := by
  obtain ⟨hR0, hfr, hF, hSt, hcode⟩ := hS
  obtain ⟨h18, h20, h22, h23, h21⟩ := hl
  have hp := F.hp
  have hBb := hs_block F.hae hHS hB
  have hm : M.getMem (r .x23) = m0.getMem (BitVec.ofNat 64 (P + 80 * k)) := rd hHS hB h23 hBa (by omega)
  have hR' := And.intro hR0 (And.intro h20 h22)
  unfold At
  rv_introT hR'
  rv_symT hp stop [84, 96]
  all_goals try (rw [inWindow_iff, h23]; omega)
  · -- `t <s 0`, `t xor 2^63 = 0`: `Eq`
    rw [hm, BitVec.xor_eq_zero_iff] at hc
    refine hE hc _ ?_ ?_
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩
    · exact ⟨h18, rfl, rfl, h23, h21⟩
  · rw [hm] at hc
    by_cases ht : m0.getMem (BitVec.ofNat 64 (P + 80 * k)) = 0x8000000000000001#64
    · -- `t xor 2^63 = 1`: `Ring`
      refine hR ht _ ?_ ?_ ?_
      · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩
      · exact ⟨h18, rfl, rfl, h23, h21⟩
      · show M.getMem (r .x23) ^^^ 0x8000000000000000#64 = 1#64
        rw [hm, ht]; decide
    · -- `t <s 0` otherwise: `PlacedRing`
      refine hP (fun h => hc (by rw [h]; decide)) ht _ ?_ ?_ ?_ hm
      · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩
      · exact ⟨h18, rfl, rfl, h23, h21⟩
      · show M.getMem (r .x23) ^^^ 0x8000000000000000#64 ≠ 1#64
        exact fun h => ht (xor_one (by rw [← hm]; exact h))
  · -- `t ≥ 0`: `PlacedRing`
    rw [hm] at hc_1
    refine hP (fun h => ?_) (fun h => ?_) _ ?_ ?_ (by show (2#64 : Word) ≠ 1#64; decide) hm
    · rw [h] at hc_1; exact absurd hc_1 (by decide)
    · rw [h] at hc_1; exact absurd hc_1 (by decide)
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩
    · exact ⟨h18, rfl, rfl, h23, h21⟩

set_option rv_sym.heap true in
/-- **A second buffer's capacity test** (label 42 for `Eq`'s point, 60 for `Ring`'s coefficients, 74 for
`PlacedRing`'s): the `Vec<E>` at `e + o` freed at the shared site (`freeSh`) where its capacity is not zero. -/
theorem tail (F : Fx env p i L needD top m0) {pc o : Nat}
    (hpc : (pc = 84 ∧ o = 8) ∨ (pc = 120 ∧ o = 32) ∨ (pc = 148 ∧ o = 24)) {P len k : Nat} {B : Hole}
    {b0 later fin : List Hole} {r : Reg → Word} {M : MachineState} (hS : St env top live own m0 M1 regs PW r M)
    (hl : Lp P len k r) (hv : VecOk m0 (P + 80 * k + o) b0) (hP8 : P % 8 = 0)
    (hB : B ∈ later) (hBa : B.addr ≤ P + 80 * k) (hBs : P + 80 * k + 80 ≤ B.addr + B.size)
    (hHS : HS env live own m0 M (b0 ++ later) fin)
    (hk : ∀ r' M', St env top live own m0 M1 regs PW r' M' → Lp P len k r' → HS env live own m0 M' later fin →
      At p i Q ret top rest 72 r' M') :
    At p i Q ret top rest pc r M := by
  have hBb := hs_block F.hae hHS (List.mem_append_right _ hB)
  have ho : o + 16 ≤ 80 ∧ o % 8 = 0 := by rcases hpc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have ha : (r .x23 + BitVec.ofNat 64 o).toNat = P + 80 * k + o := toNat_addc hl.2.2.2.1 (by omega)
  have hm : M.getMem (r .x23 + BitVec.ofNat 64 o) = m0.getMem (BitVec.ofNat 64 (P + 80 * k + o)) :=
    rd hHS (List.mem_append_right _ hB) ha (by omega) (by omega)
  have hsh : ∀ r', St env top live own m0 M1 regs PW r' M → Lp P len k r' → r' .x10 = BitVec.ofNat 64 (o + 8) →
      r' .x13 = M.getMem (r .x23 + BitVec.ofNat 64 o) → r' .x13 ≠ 0#64 → At p i Q ret top rest 52 r' M :=
    fun r' hS' hl' h10 h13 hne => freeSh F hS' hl' hv ho.1 hP8 ho.2 h10 (h13.trans hm) hne hB hBa hBs hHS hk
  obtain ⟨hR0, hfr, hF, hSt, hcode⟩ := hS
  obtain ⟨h18, h20, h22, h23, h21⟩ := hl
  obtain ⟨c, q, hc0, hq0, hcl, hov, hb⟩ := hv
  have hp := F.hp
  unfold At
  rcases hpc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    rv_introT hR0
    rv_symT hp stop [52, 72]
    all_goals try (rw [inWindow_iff, ha]; omega)
  all_goals first
    | (have hb0 := cap_zero (hm.trans hc0) hcl hc hb
       subst hb0
       exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩ ⟨h18, h20, h22, h23, h21⟩ hHS)
    | exact hsh _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩ ⟨h18, h20, h22, h23, h21⟩ rfl rfl hc

/-- **The cursor** (label 36): to the next claim (label 38) or out to the outer buffer (label 78). -/
theorem next (F : Fx env p i L needD top m0) {P len k : Nat} {r : Reg → Word} {M : MachineState}
    (hS : St env top live own m0 M1 regs PW r M) (hl : Lp P len k r) (hk : k < len)
    (hov : P + 80 * len < 2 ^ 64)
    (hb : ∀ r', k + 1 < len → St env top live own m0 M1 regs PW r' M → Lp P len (k + 1) r' →
      At p i Q ret top rest 76 r' M)
    (hx : ∀ r', k + 1 = len → St env top live own m0 M1 regs PW r' M → At p i Q ret top rest 156 r' M) :
    At p i Q ret top rest 72 r M := by
  obtain ⟨hR, hfr, hF, hSt, hcode⟩ := hS
  obtain ⟨h18, h20, h22, h23, h21⟩ := hl
  have hp := F.hp
  have he : (r .x23 + 80#64).toNat = P + 80 * (k + 1) := by
    rw [toNat_addc h23 (by omega)]; ring
  unfold At
  rv_introT hR
  rv_symT hp stop [76, 156]
  · refine hx _ ?_ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩
    have := congrArg BitVec.toNat hc
    rw [he, h21] at this; omega
  · refine hb _ ?_ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩ ⟨h18, h20, h22, he, h21⟩
    by_contra hge
    exact hc (BitVec.eq_of_toNat_eq (by rw [he, h21]; omega))

end Rv64mc.ProofF.Drop.StackClaims
