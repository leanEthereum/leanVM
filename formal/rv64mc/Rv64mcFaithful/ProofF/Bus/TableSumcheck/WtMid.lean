/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.WtMid

  **`table_sumcheck`'s weights from their allocation** (labels 183 to 1063): `wt_alloc`, then `wbuild` for `T > 0`,
  with the data `wbuild` reads (`Dw`) carried from before the allocation: words read apart from the allocator's
  static and, in the heap, inside the blocks in use (`RdS`), which the allocation keeps and its new block avoids.

  ## Main definitions

  * `RdS`, `Dv`

  ## Main results

  * `Dv.dw`, `wt_mid`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.WtAlloc
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.WFill

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Bytecode.Evaluate (At Rd)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

/-- **A word read and kept by an allocation**: read through `Fr`, apart from the allocator's static, and in the heap
only inside a block of `lv`. -/
def RdS (env : EnvH) (top : Word) (lv : List Hole) (a : Word) : Prop :=
  Rd env top a ∧ ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
    (¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) ∨ ∃ b ∈ lv, b.Mem a.toNat)

/-- **The data the weights read**, in `M` before their allocation (`Dw` but for the weights' buffer). -/
structure Dv (env : EnvH) (top : Word) (lv : List Hole) (M : MachineState) (pp ep hp : Word) (heights : List Nat)
    (eqp pt : List E) (T : Nat) : Prop where
  ptd : ∀ j (h : j < pt.length), RdS env top lv (pp + BitVec.ofNat 64 (16 * j)) ∧
    RdS env top lv (pp + BitVec.ofNat 64 (16 * j) + 8#64) ∧
    M.getMem (pp + BitVec.ofNat 64 (16 * j)) = (Model.limbs pt[j]).1 ∧
    M.getMem (pp + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs pt[j]).2
  eqd : ∀ j, j < pt.length → RdS env top lv (ep + BitVec.ofNat 64 (16 * j)) ∧
    RdS env top lv (ep + BitVec.ofNat 64 (16 * j) + 8#64) ∧
    M.getMem (ep + BitVec.ofNat 64 (16 * j)) = (Model.limbs (eqp.getD j 0)).1 ∧
    M.getMem (ep + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs (eqp.getD j 0)).2
  hs : ∀ j (_h : j < heights.length), RdS env top lv (hp + BitVec.ofNat 64 (8 * j)) ∧
    M.getMem (hp + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 heights[j]
  elen : RdS env top lv top ∧ M.getMem top = BitVec.ofNat 64 eqp.length
  hle : heights.length ≤ T
  hmax : ∀ h ∈ heights, h ≤ pt.length
  nle : pt.length ≤ eqp.length
  elt : eqp.length < 2 ^ 64
  nsmall : pt.length < 2 ^ 58
  hpos : 0 < pt.length → 0 < heights.length

/-- **`Dv` gives `Dw`** after an allocation keeping every `RdS` word, its new block `⟨wp, alignSize (16 T)⟩` in
the heap and apart from `lv`. -/
theorem Dv.dw {env : EnvH} {top : Word} {lv : List Hole} {M M1 : MachineState} {pp ep hp wp : Word}
    {heights : List Nat} {eqp pt : List E} {T : Nat} (hD : Dv env top lv M pp ep hp heights eqp pt T)
    (hW : WindowsH env top M1) (hlo : env.alloc.bottom ≤ wp.toNat)
    (hhi : wp.toNat + alignSize (16 * T) ≤ env.alloc.top) (hal : wp.toNat % 8 = 0)
    (hdj : ∀ b ∈ lv, Disj ⟨wp.toNat, alignSize (16 * T)⟩ b)
    (hkp : ∀ a, RdS env top lv a → M1.getMem a = M.getMem a) :
    Dw env top M1 ⟨pp, ep, hp, wp⟩ heights eqp pt T := by
  have hle := le_alignSize (16 * T)
  have hlay := env.layout
  have hsl := hW.stackLimit_ge
  have rw' : ∀ a, RdS env top lv a → RdW env top wp T a := by
    rintro a ⟨hr, -, hh | ⟨b, hb, hm⟩⟩
    · refine ⟨hr, ?_⟩; unfold OffW; omega
    · refine ⟨hr, ?_⟩
      have := hdj b hb
      simp only [Disj, Hole.Mem, Hole.stop] at this hm
      unfold OffW; omega
  have hsL := env.staticLo.isLt
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun a h1 h2 => .inl (by dsimp only at h1 h2; omega), by dsimp only; omega,
    ⟨rw' _ hD.elen.1, (hkp _ hD.elen.1).trans hD.elen.2⟩, hD.hle, hD.hmax, hD.nle, hD.elt, hD.nsmall, hD.hpos⟩
  · obtain ⟨a1, a2, v1, v2⟩ := hD.ptd j hj
    exact ⟨rw' _ a1, rw' _ a2, (hkp _ a1).trans v1, (hkp _ a2).trans v2⟩
  · obtain ⟨a1, a2, v1, v2⟩ := hD.eqd j hj
    exact ⟨rw' _ a1, rw' _ a2, (hkp _ a1).trans v1, (hkp _ a2).trans v2⟩
  · obtain ⟨a1, v1⟩ := hD.hs j hj
    exact ⟨rw' _ a1, (hkp _ a1).trans v1⟩
  · dsimp only
    have e0 : (wp + BitVec.ofNat 64 (16 * j)).toNat = wp.toNat + 16 * j := toNat_off (by omega)
    have e8 : (wp + BitVec.ofNat 64 (16 * j) + 8#64).toNat = wp.toNat + 16 * j + 8 := by bv_omega
    exact ⟨⟨hW.heap (by omega) (by omega), by omega, by omega⟩, ⟨hW.heap (by omega) (by omega), by omega, by omega⟩⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **Labels 183 to 1063**: `wt_alloc`; for `T = 0` to the rows (label 1063, `Dv` excludes a coordinate); else
`wbuild` with `Dw` from `Dv` (the allocation keeps every `RdS` word, its new block is apart from `lv`) and the frame's
words from before the allocation, to the rows with the memory `M1` after the allocation and `wbuild`'s facts. -/
theorem wt_mid (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_4.addr = 0xa0002008#64) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hdat : (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo, 0x8888888888888888#64) ∈ env.data)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    {T : Nat} {pp ep hgt : Word} {heights : List Nat} {eqp pt : List E}
    (hD : Dv env top lv M pp ep hgt heights eqp pt T) (hT : T < 2 ^ 58)
    (m40 : M.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 T)
    (m48 : M.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 pt.length)
    (m20 : M.getMem (top + 18446744073709551072#64) = pp) (m98 : M.getMem (top + 18446744073709551192#64) = hgt)
    (m90 : M.getMem (top + 18446744073709551184#64) = ep) {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (h8 : r .x8 = BitVec.ofNat 64 (8 * heights.length))
    (h22 : r .x22 = BitVec.ofNat 64 heights.length)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < T ∧
      ¬ Room env.alloc τ' (alignSize (16 * T)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hz : T = 0 → ∀ r' M', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x22 = r .x22 →
      M'.getMem (top + 18446744073709551096#64) = 8#64 →
      M'.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * T) →
      M'.getMem (top + 18446744073709551040#64) = r .x21 → Mx env Out live lv τ' top ret regs m M' →
      (∀ y, y.toNat ≠ top.toNat - 528 → y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 →
        M'.getMem y = M.getMem y) → At p i Q ret top rest 2126 r' M')
    (hX : ∀ (wp : Word) r' (M1 M' : MachineState), 0 < T → r' .x2 = top + 18446744073709551040#64 →
      r' .x22 = BitVec.ofNat 64 heights.length →
      wp.toNat % 8 = 0 → env.alloc.bottom ≤ wp.toNat → wp.toNat + alignSize (16 * T) ≤ env.alloc.top →
      Mx env Out live (⟨wp.toNat, alignSize (16 * T)⟩ :: lv) (τ' + alignSize (16 * T)) top ret regs m M1 →
      (∀ y, ¬ StepW env lv (top + 18446744073709551040#64) y → y.toNat ≠ top.toNat - 168 →
        y.toNat ≠ top.toNat - 160 → y.toNat ≠ top.toNat - 152 → y.toNat ≠ top.toNat - 528 →
        y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 → M1.getMem y = M.getMem y) →
      M1.getMem (top + 18446744073709551096#64) = wp →
      M1.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * T) →
      M1.getMem (top + 18446744073709551040#64) = r .x21 →
      WtAt M' wp (wOut T heights eqp pt pt.length) → FrW env top wp T M1 M' →
      (∀ o : Word, (o.toNat < 0x78 ∨ (0x88 ≤ o.toNat ∧ o.toNat < 0xa0)) →
        M'.getMem (top + 18446744073709551040#64 + o) = M1.getMem (top + 18446744073709551040#64 + o)) →
      At p i Q ret top rest 2126 r' M') :
    At p i Q ret top rest 366 r M := by
  have hns := hD.nsmall
  refine wt_alloc hp hL hae hDA hF hH hroom h16 hM hx2 hl (by omega) m40 (n := pt.length) (by omega) m48 h2 hstop
    (fun hT0 r' M' e2 e8 e22 m38 m30 m00 hM' hk' => ⟨fun hn0 => absurd (hD.hpos (by omega)) (by have := hD.hle; omega),
      fun _ => hz hT0 r' M' e2 e8 e22 m38 m30 m00 hM' hk'⟩)
    fun wp r1 M1 hT1 e2 e8 e22 e10 e11 e18 qa qb qt m38 m30 m00 hM1 hk1 => ?_
  have hW1 := hM1.2.2.2.2.1
  have hlay := env.layout
  have hsl := hW1.stackLimit_ge
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW1
  have t576 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hfr : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 104 →
      ¬ StepW env lv (top + 18446744073709551040#64) y := by
    intro y h1 h2 h
    rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [t576] at h; omega
    · exact h
    · omega
    · omega
  have kf : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 104 → y.toNat ≠ top.toNat - 168 →
      y.toNat ≠ top.toNat - 160 → y.toNat ≠ top.toNat - 152 → y.toNat ≠ top.toNat - 528 →
      y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 → M1.getMem y = M.getMem y :=
    fun y h1 h2 => hk1 y (hfr y h1 h2)
  have e112 : (top + 18446744073709551112#64).toNat = top.toNat - 504 := toNat_neg rfl (by omega)
  have e104 : (top + 18446744073709551104#64).toNat = top.toNat - 512 := toNat_neg rfl (by omega)
  have e072 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := toNat_neg rfl (by omega)
  have e192 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := toNat_neg rfl (by omega)
  have e184 : (top + 18446744073709551184#64).toNat = top.toNat - 432 := toNat_neg rfl (by omega)
  have hkp : ∀ a, RdS env top lv a → M1.getMem a = M.getMem a := by
    rintro a ⟨⟨-, -, hr⟩, hs, hh⟩
    refine hk1 a (fun h => ?_) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, hp⟩
    · exact hr ⟨h1, by rw [t576] at h2; omega⟩
    · exact h
    · exact hs ⟨h1, h2⟩
    · rcases hh with hh | ⟨b, hb, hm⟩
      · exact hh ⟨h1, h2⟩
      · exact hp ⟨b, hb, by simp, hm⟩
  have hdj : ∀ b ∈ lv, Disj ⟨wp.toNat, alignSize (16 * T)⟩ b := by
    obtain ⟨⟨g, hA, -⟩, -⟩ := hM1
    exact (List.pairwise_cons.1 (List.pairwise_append.1 hA.1.2.2.1.disj).2.1).1
  exact wbuild hp hW1 hroom h16 hdat (hD.dw hW1 qb qt qa hdj hkp) hT1
    ((kf _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans m48)
    ((kf _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans m40) m38
    ((kf _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans m20)
    ((kf _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans m98)
    ((kf _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans m90)
    hM1.2.2.2.1 e2 e10 e11 e18 (e8.trans h8) (e22.trans h22)
    fun r' M' f2 f22 hwt hfw hko => hX wp r' M1 M' hT1 f2 f22 qa qb qt hM1 hk1 m38 m30 m00 hwt hfw hko

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.wt_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wt_mid

end Rv64mc.ProofF.Bus.TableSumcheck
