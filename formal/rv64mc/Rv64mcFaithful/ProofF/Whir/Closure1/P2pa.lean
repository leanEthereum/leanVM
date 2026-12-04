/-
  Rv64mcFaithful.ProofF.Whir.Closure1.P2pa

  **Closure 1's `PlacedRing` arm, its two scoped calls** (`evaluate_basis`, B2, labels 74 to 86): `eq_above` on the
  placement (`EqAboveC`), the load of `variables`, the bound's branch to `slice_index_fail` (labels 187 to 193) decided
  away by `PlacedFits`, and `RingWeight::evaluate` on the point's prefix `&x[..variables]` (`RingEvalC`). Each stop
  maps to the closure's: `room_of_above`, `room_of_placed`, or the Model's `none` by `basis_none_of`.

  ## Main definitions

  * `B2.S79`, `B2.S87`: the states after `eq_above` (label 79) and after `evaluate` (label 87)

  ## Main results

  * `B2.eslice_take`, `B2.KeptH.le`, `B2.claim_kept`, `B2.placed_fits`: the calls' arguments
  * `B2.b2_pr_run1`: CL at label 74 to `S79`; `B2.b2_pr_run2`: `S79` to `S87`
-/

import Rv64mcFaithful.ProofF.Whir.Closure1.P2k

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)

namespace B2

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-- **A slice's prefix** of `n` elements (as `Bus.Framework.eslice_take`). -/
theorem eslice_take {env : EnvH} {sp ptr len : Word} {xs : List E} {m : MachineState}
    (h : ESliceH env sp ptr len xs m) {n : Nat} (hn : n ≤ xs.length) :
    ESliceH env sp ptr (BitVec.ofNat 64 n) (xs.take n) m := by
  obtain ⟨-, ⟨hb, hel⟩, hw⟩ := h
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hb hel hw
  refine ⟨by rw [List.length_take, Nat.min_eq_left hn], ⟨?_, fun k hk => ?_⟩, ?_⟩
  · simp only [List.length_map, List.length_take, GenF.Layouts.E.byteSize]; omega
  · simp only [List.length_map, List.length_take] at hk
    have := hel k (by omega)
    simpa [List.getElem_take] using this
  · rcases hw with h0 | ⟨h1, h2, h3⟩
    · exact .inl (by simp [h0])
    · by_cases hx : xs.take n = []
      · exact .inl hx
      right
      have h0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · simp [h] at hx
        · exact h
      simp only [List.length_take, Nat.min_eq_left hn, GenF.Layouts.E.byteSize]
      rw [inWindow_iff] at h2 ⊢
      exact ⟨h1, by omega, by omega⟩

/-- **Fewer bytes are kept.** -/
theorem KeptH.le {e : EnvH} {live own : List Hole} {sp a : Word} {m m' : Nat} (h : KeptH e live own sp a m)
    (hm : m' ≤ m) : KeptH e live own sp a m' := fun x h1 h2 => h x h1 (by omega)

/-- **Bytes of claim `k`**, `o` to `o + m`, are kept by a scoped callee entered at `sp` with the blocks `lv`. -/
theorem claim_kept {X : Ctx} {top : Word} (hs : Sp X top n)
    (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m) {k : Nat} (hk : k < X.cs.length) {o m : Nat}
    (ho : o + 8 ≤ GenF.Layouts.StackClaim.byteSize) (hm : o + m ≤ GenF.Layouts.StackClaim.byteSize)
    {lv : List Hole} (hlv : ∀ b ∈ X.live, b ∈ lv) :
    KeptH X.env lv [] X.sp (X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) + BitVec.ofNat 64 o) m := by
  have hle := hs.sp_le
  obtain ⟨e, -, -⟩ := claim_word hP hk ho
  obtain ⟨-, -, -, -, hcl, -⟩ := hP
  rcases hcl with h0 | ⟨-, -, hK, -⟩
  · rw [h0] at hk; simp at hk
  replace hK : KeptH X.env X.live [] (X.regs .x2) X.cp (GenF.Layouts.StackClaim.byteSize * X.cs.length) := hK
  have hK' := hK.mono (fun b hb _ => ⟨hlv b hb, List.not_mem_nil⟩) hle
  intro x h1 h2
  rw [e] at h1 h2
  simp only [GenF.Layouts.StackClaim.byteSize] at h1 h2 hm hK'
  exact hK' x (by omega) (by omega)

/-- **A placed claim's `variables`** are at most the point's length. -/
theorem placed_fits {X : Ctx} (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m) {k : Nat}
    (hk : k < X.cs.length) {pl : Model.PlacementRust} {w : Model.RingWeightRust}
    (hpw : X.cs[k].1 = .placedRing pl w) : pl.variableCount ≤ X.pt.length :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2 _ (List.getElem_mem hk) pl w hpw

/-- **The state at label 79**, after `eq_above`: CL's memory facts, the cursors, `x20`, `x21`, `x22`, `eq_above`'s
value `a` in `a0`, `a1`, and the heap. -/
def S79 (X : Ctx) (k : Nat) (wp : Word) (ws : List E) (bW : List Hole) (pl : Model.PlacementRust) (a : E)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X M ∧ Sl X wp M ∧ k < X.cs.length ∧ wsOf X.cs X.pt k = some ws ∧ Wb X M wp ws bW ∧
    pl.eqAbove X.pt = some a ∧ r .x9 = wp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8) ∧
    r .x18 = BitVec.ofNat 64 (X.cs.length - k) ∧ r .x20 = X.regs .x11 ∧ r .x21 = X.regs .x12 ∧
    r .x22 = X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) ∧ r .x10 = (Model.limbs a).1 ∧
    r .x11 = (Model.limbs a).2 ∧ Hp X M bW (wδ X.cs.length)

set_option rv_sym.heap true in
/-- **`eq_above`** (labels 74 to 78): `placement.eq_above(point)` on claim `k`'s `PlacedRing` weight, to label 79
with its value. -/
theorem b2_pr_run1 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {wp : Word}
    {bW : List Hole} {k : Nat} {ws : List E} (hH : Hyp env p i L n need X Q ret top) (hk : k < X.cs.length)
    {pl : Model.PlacementRust} {w : Model.RingWeightRust} (hpw : X.cs[k].1 = .placedRing pl w)
    (kS : ∀ a r M, S79 X k wp ws bW pl a r M → AtV p i Q ret top rest 158 r M)
    {r : Reg → Word} {M : MachineState} (h : CLAt X k wp ws bW r M) : AtV p i Q ret top rest 148 r M := by
  have hs := hyp_sp hH
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hle := hs.sp_le
  have hlim := hs.2.2.1
  have hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨hFr, hKp, hSl, -, hws, hWb, -, r9, r18, r20, r21, r22, g, lv, hA, hpm, hfr, hhi⟩ := id h
  have h2 := hFr.1
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlen := wsOf_length hk.le hws
  have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hpm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨eb, hsw, -⟩ := claim_at hKp hk
  rw [hpw] at hsw
  obtain ⟨-, hpa, -⟩ := hsw
  have hAb := Fx.hAb pl X.pt lv [] (X.τ + wδ X.cs.length)
  have hX := pt_slice hs hP hKp
  obtain ⟨c48, -, c8⟩ := claim_word hP hk (o := 48) (by decide)
  have g1 : (X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) + BitVec.ofNat 64 48).toNat % 8 = 0 := by
    rw [c48]; simp only [GenF.Layouts.StackClaim.byteSize]; omega
  have g2 := claim_rd hs hP hk (o := 48) (m := GenF.Layouts.Placement.byteSize) (by decide) (by decide) (by decide)
  have g3 := claim_kept hs hP hk (o := 48) (m := GenF.Layouts.Placement.byteSize) (by decide) (by decide) hlvX
  have g5 : KeptH X.env lv [] X.sp (X.regs .x11) (GenF.Layouts.E.byteSize * X.pt.length) :=
    hP.2.2.2.2.2.2.2.2.2.2.2.1.mono (fun b hb _ => ⟨hlvX b hb, List.not_mem_nil⟩) hle
  have g6 : HeapPre X.env.alloc lv [] (X.τ + wδ X.cs.length) M := ⟨g, hA, fun _ h => absurd h List.not_mem_nil, hhi⟩
  have g7 := placed_fits hP hk hpw
  have p0 : pl.variableCount < 2 ^ 64 := hpa.1
  have p1 : M.getMem (X.cp + BitVec.ofNat 64 (80 * k) + 48#64) = BitVec.ofNat 64 pl.variableCount := by
    have h := hpa.2.1
    have e : ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Placement.variables = x := fun x => BitVec.add_zero x
    rwa [e] at h
  have p2 : M.getMem (X.cp + BitVec.ofNat 64 (80 * k) + 56#64) = pl.index := by
    have h := hpa.2.2
    rw [BitVec.add_assoc, BitVec.add_assoc] at h
    rw [BitVec.add_assoc]
    exact h
  -- the state at label 79 from `eq_above`'s return
  have hfin := fun (regs : Reg → Word) (m1 : MachineState)
      (hf : FrameW (HeapW X.env lv [] (fun _ _ _ => False) regs M) M m1) (h2r : regs .x2 = X.sp)
      (hst : X.env.Static m1) (hcd : m1.code = M.code) =>
    And.intro (fun (r' : Reg → Word) (h2' : r' .x2 = X.sp) =>
      (cl_frame hs hP hFr hKp hSl hWb (by omega) hA hpm h2r hf hst hcd h2').1)
      (cl_frame hs hP hFr hKp hSl hWb (by omega) hA hpm h2r hf hst hcd h2r).2
  have hHp := fun (m1 : MachineState) (R : List Hole → Prop)
      (hpost : HeapPost X.env.alloc lv [] (X.τ + wδ X.cs.length) 0 (fun live' => live' = lv ∧ R live') m1) =>
    hp_scoped hs hA hpm hfr hhi hpost
  have stash := Stash.mk (And.intro hfin (And.intro hHp (And.intro kS (And.intro hS (And.intro hws (And.intro r9
    r18))))))
  have hR := And.intro h2 (And.intro r20 (And.intro r21 r22))
  clear hEn hS hfin hHp kS hws hA hpm hfr hhi r9 r18 hFr hKp hSl hWb hP h hlvX
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [158] with [hL] using [hAb]
  all_goals obtain ⟨hfin, hHp, kS, hS, hws, r9, r18⟩ := stash.out
  any_goals first
    | exact g2 | exact g3 | exact g5 | exact g6 | exact hX.2.1.2 | exact hX.2.2
  · intro fr st r' m' ⟨h10, hr⟩ ha
    exact hS fr st r' m' ⟨h10, .inl (room_of_above hk hpw hr)⟩ ha
  · have hHp2 := hHp m1 _ hret1_16
    obtain ⟨-, -, -, -, -, ⟨a, hav, h10, h11⟩, -, -⟩ := hret1_16
    obtain ⟨hFr2, hKp2, hSl2, hWb2⟩ := hfin _ m1 hret1_14 rfl hret1_15 hret1_17
    exact kS a _ _ ⟨hFr2 _ (Tactic.rf_get_x2 ..), hKp2, hSl2, hk, hws, hWb2, hav,
      (Tactic.rf_get_x9 ..).trans r9, (Tactic.rf_get_x18 ..).trans r18,
      Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., (Tactic.rf_get_x10 ..).trans h10,
      (Tactic.rf_get_x11 ..).trans h11, hHp2⟩

/-- **The state at label 87**, after `RingWeight::evaluate`: CL's memory facts with claim `k`'s weight `a * b` known,
the cursors, `x21`, `x22`, `a` in `x23`, `x24`, `b` in `a0`, `a1`, and the heap. -/
def S87 (X : Ctx) (k : Nat) (wp : Word) (ws : List E) (bW : List Hole) (a b : E) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X M ∧ Sl X wp M ∧ k < X.cs.length ∧ wsOf X.cs X.pt (k + 1) = some (ws ++ [a * b]) ∧
    Wb X M wp ws bW ∧ r .x9 = wp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8) ∧
    r .x18 = BitVec.ofNat 64 (X.cs.length - k) ∧ r .x21 = X.regs .x12 ∧
    r .x22 = X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) ∧ r .x23 = (Model.limbs a).1 ∧
    r .x24 = (Model.limbs a).2 ∧ r .x10 = (Model.limbs b).1 ∧ r .x11 = (Model.limbs b).2 ∧
    Hp X M bW (wδ X.cs.length)

set_option rv_sym.heap true in
/-- **The prefix's evaluation** (labels 79 to 86): `variables` loaded, the bound's branch to `slice_index_fail` not
taken (`PlacedFits`), `RingWeight::evaluate(&weight, &point[..variables])`, to label 87 with its value. -/
theorem b2_pr_run2 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {wp : Word}
    {bW : List Hole} {k : Nat} {ws : List E} (hH : Hyp env p i L n need X Q ret top) (hk : k < X.cs.length)
    {pl : Model.PlacementRust} {w : Model.RingWeightRust} (hpw : X.cs[k].1 = .placedRing pl w) {a : E}
    (kS : ∀ b r M, S87 X k wp ws bW a b r M → AtV p i Q ret top rest 174 r M)
    {r : Reg → Word} {M : MachineState} (h : S79 X k wp ws bW pl a r M) : AtV p i Q ret top rest 158 r M := by
  have hs := hyp_sp hH
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hle := hs.sp_le
  have hlim := hs.2.2.1
  have hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨hFr, hKp, hSl, -, hws, hWb, hav, r9, r18, r20, r21, r22, r10, r11, g, lv, hA, hpm, hfr, hhi⟩ := id h
  have h2 := hFr.1
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlen := wsOf_length hk.le hws
  have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hpm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨eb, hsw, heb⟩ := claim_at hKp hk
  rw [hpw] at hsw
  obtain ⟨-, hpa, hev⟩ := hsw
  have e0 : ∀ x : Word, x + BitVec.ofNat 64 0 = x := fun x => BitVec.add_zero x
  have hRW := Fx.hRW w (X.pt.take pl.variableCount) lv [] (X.τ + wδ X.cs.length)
  have hX := pt_slice hs hP hKp
  have g7 := placed_fits hP hk hpw
  have hXt := eslice_take hX g7
  have hlt : (X.pt.take pl.variableCount).length = pl.variableCount := by rw [List.length_take]; omega
  have p0 : pl.variableCount < 2 ^ 64 := hpa.1
  have p1 : M.getMem (X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) + 48#64) =
      BitVec.ofNat 64 pl.variableCount := by
    have h := hpa.2.1
    have e : ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Placement.variables = x := fun x => BitVec.add_zero x
    rwa [e] at h
  have q1 : M.getMem (X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) + 48#64) =
      BitVec.ofNat 64 (X.pt.take pl.variableCount).length := by rw [p1, hlt]
  have hpl : (X.regs .x12).toNat = X.pt.length := by
    have hb := hX.2.1.1
    simp only [List.length_map, GenF.Layouts.E.byteSize] at hb
    rw [hX.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hvl : (M.getMem (X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) + 48#64)).toNat =
      pl.variableCount := by
    rw [p1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt p0]
  have w48 := (claim_word hP hk (o := 48) (by decide)).2.1
  obtain ⟨c0, -, c8⟩ := claim_word hP hk (o := 0) (by decide)
  rw [e0] at c0
  have g1 : (X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k)).toNat % 8 = 0 := by
    rw [c0]; simp only [GenF.Layouts.StackClaim.byteSize]; omega
  have g2 := claim_rd hs hP hk (o := 0) (m := GenF.Layouts.RingWeight.byteSize) (by decide) (by decide) (by decide)
  rw [e0] at g2
  have g3 : ∃ bs, RingWeightOwnsH M (X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k)) w bs ∧
      ∀ b ∈ bs, b ∈ lv ∧ InHeapB X.env b :=
    ⟨eb, by rw [← e0 (X.cp + _)]; exact hev, fun b hb => ⟨hlvX b (heb b hb).1, (heb b hb).2⟩⟩
  have g5 : KeptH X.env lv [] X.sp (X.regs .x11) (GenF.Layouts.E.byteSize * (X.pt.take pl.variableCount).length) :=
    KeptH.le (hP.2.2.2.2.2.2.2.2.2.2.2.1.mono (fun b hb _ => ⟨hlvX b hb, List.not_mem_nil⟩) hle) (by
      simp only [GenF.Layouts.E.byteSize]; omega)
  have g6 : HeapPre X.env.alloc lv [] (X.τ + wδ X.cs.length) M := ⟨g, hA, fun _ h => absurd h List.not_mem_nil, hhi⟩
  -- the state at label 87 from `evaluate`'s return
  have hfin := fun (regs : Reg → Word) (m1 : MachineState)
      (hf : FrameW (HeapW X.env lv [] (fun _ _ _ => False) regs M) M m1) (h2r : regs .x2 = X.sp)
      (hst : X.env.Static m1) (hcd : m1.code = M.code) =>
    And.intro (fun (r' : Reg → Word) (h2' : r' .x2 = X.sp) =>
      (cl_frame hs hP hFr hKp hSl hWb (by omega) hA hpm h2r hf hst hcd h2').1)
      (cl_frame hs hP hFr hKp hSl hWb (by omega) hA hpm h2r hf hst hcd h2r).2
  have hHp := fun (m1 : MachineState) (R : List Hole → Prop)
      (hpost : HeapPost X.env.alloc lv [] (X.τ + wδ X.cs.length) 0 (fun live' => live' = lv ∧ R live') m1) =>
    hp_scoped hs hA hpm hfr hhi hpost
  have stash := Stash.mk (And.intro hfin (And.intro hHp (And.intro kS (And.intro hS (And.intro hws (And.intro r9
    (And.intro r18 hav)))))))
  have hR := And.intro h2 (And.intro r20 (And.intro r21 (And.intro r22 (And.intro r10 r11))))
  clear hEn hS hfin hHp kS hws hA hpm hfr hhi r9 r18 hFr hKp hSl hWb hP h hlvX hev heb hav
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [174] with [hL] using [hRW]
  all_goals obtain ⟨hfin, hHp, kS, hS, hws, r9, r18, hav⟩ := stash.out
  any_goals first
    | exact g2 | exact g5 | exact g6 | exact hXt.2.1.2 | exact hXt.2.2 | exact w48
    | (exfalso; rw [BitVec.lt_def] at hc; omega)
  · intro fr st r' m' ⟨h10, hrn⟩ ha
    rcases hrn with hr | hnone
    · exact hS fr st r' m' ⟨h10, .inl (room_of_placed hk hpw hr)⟩ ha
    · exact hS fr st r' m' ⟨h10, .inr (basis_none_of hk hws (by
        rw [hpw]; simp [Model.StackWeightRust.evaluate, hav, hnone]))⟩ ha
  · have hHp2 := hHp m2 _ hret2_16
    obtain ⟨-, -, -, -, -, b, hb, h10, h11⟩ := hret2_16
    obtain ⟨hFr2, hKp2, hSl2, hWb2⟩ := hfin _ m2 hret2_14 rfl hret2_15 hret2_17
    exact kS b _ _ ⟨hFr2 _ (Tactic.rf_get_x2 ..), hKp2, hSl2, hk,
      wsOf_succ hk hws (by rw [hpw]; simp [Model.StackWeightRust.evaluate, hav, hb]), hWb2,
      (Tactic.rf_get_x9 ..).trans r9, (Tactic.rf_get_x18 ..).trans r18, Tactic.rf_get_x21 .., Tactic.rf_get_x22 ..,
      Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., (Tactic.rf_get_x10 ..).trans h10, (Tactic.rf_get_x11 ..).trans h11,
      hHp2⟩

end B2

end Rv64mc.ProofF.Whir.Closure1
