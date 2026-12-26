module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Desc
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.DyingNext.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEDyingNext

/-!
# `dying_next`: the lazy root's descent with none left

As `Root.lean` for an empty tree: the descent from the lazy root to its first leaf (`zd_step`,
`zx_mid`, `zx7_step`), whose path the climb at `z` then frees (`pz_leaf`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Verifier.FieldEDyingNext
open ProverAsm.Bus.X64.LayoutTables (UsizeAt.of_eq Node)

set_option Elab.async false

@[expose] public section

sym_walk wZd := run code (jumpTable code) cuts zd.i zd.S
sym_walk wZx0 := run code (jumpTable code) cuts (zx 0).i (zx 0).S
sym_walk wZx1 := run code (jumpTable code) cuts (zx 1).i (zx 1).S
sym_walk wZx2 := run code (jumpTable code) cuts (zx 2).i (zx 2).S
sym_walk wZx3 := run code (jumpTable code) cuts (zx 3).i (zx 3).S
sym_walk wZx4 := run code (jumpTable code) cuts (zx 4).i (zx 4).S
sym_walk wZx5 := run code (jumpTable code) cuts (zx 5).i (zx 5).S
sym_walk wZx6 := run code (jumpTable code) cuts (zx 6).i (zx 6).S
sym_walk wZx7 := run code (jumpTable code) cuts (zx 7).i (zx 7).S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A load of the descent by 8 before the last.** -/
theorem zx_mid (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S) {j : Nat}
    (hj : j < 7) {Sy : SState}
    (hw : run code (jumpTable code) cuts (zx j).i (zx j).S = some [⟨[], Sy, .at (zx (j + 1)).i⟩])
    (hok : edgeOk2 [(19, .load 4 544 8)] (zx j) (zx (j + 1)) 4 Sy [] = true)
    (hcov : ((zx j).dirty ++ []).all (covered [(19, .load 4 544 8)] [] (zx j) (zx (j + 1))) = true)
    (hww : writesWithin Sy [] = true)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (zx j) (PZx rt σ0 m0 fr j) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (29 + j) g st := by
  obtain ⟨n, h, hfr, hc0, ⟨hM, h0, h64⟩, h8, h8', hND⟩ := hA.p
  rw [show (g 22).toNat - j = ((g 22).toNat - j - 1) + 1 by omega] at hND
  refine Eventually.mono (desc_step (P' := PZx rt σ0 m0 fr (j + 1)) hp hpre hS hA hw hok hcov hww
    rfl rfl rfl (nB := 552) rfl rfl rfl rfl rfl ⟨by decide, le_rfl⟩ hND (by omega) hM (by simp)
    fun g' d' hs' hM' hg hN => ?_) fun st' hst => ?_
  · have e22 := hg 22 (by decide)
    refine ⟨n, h, hfr, hc0, ⟨hM', UsizeAt.of_eq h0 fun _ _ => hs' _, UsizeAt.of_eq h64 fun _ _ => hs' _⟩,
      e22 ▸ h8, e22 ▸ h8', ?_⟩
    rw [e22, show (g 22).toNat - (j + 1) = (g 22).toNat - j - 1 by omega]
    exact hN
  · obtain ⟨g', hA', hg⟩ := hst
    refine .inr ⟨29 + (j + 1), g', by rw [node_zx (by omega), fact_zx rt σ0 m0 fr (by omega)]; exact hA', ?_⟩
    rw [μ_zx, μ_zx, hg 22 (by decide)]
    unfold desc
    omega

theorem zx0_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (zx 0) (PZx rt σ0 m0 fr 0) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (29 + 0) g st :=
  zx_mid hp hpre hS (by decide) wZx0 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem zx1_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (zx 1) (PZx rt σ0 m0 fr 1) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (29 + 1) g st :=
  zx_mid hp hpre hS (by decide) wZx1 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem zx2_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (zx 2) (PZx rt σ0 m0 fr 2) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (29 + 2) g st :=
  zx_mid hp hpre hS (by decide) wZx2 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem zx3_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (zx 3) (PZx rt σ0 m0 fr 3) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (29 + 3) g st :=
  zx_mid hp hpre hS (by decide) wZx3 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem zx4_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (zx 4) (PZx rt σ0 m0 fr 4) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (29 + 4) g st :=
  zx_mid hp hpre hS (by decide) wZx4 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem zx5_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (zx 5) (PZx rt σ0 m0 fr 5) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (29 + 5) g st :=
  zx_mid hp hpre hS (by decide) wZx5 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem zx6_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (zx 6) (PZx rt σ0 m0 fr 6) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (29 + 6) g st :=
  zx_mid hp hpre hS (by decide) wZx6 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

/-- The path's first node is the front edge's leaf. -/
theorem step0_addr (hpre : DyingNextPre rt S σ0 fr m0) {n : Node} {h k : Nat} (hs : Sit fr n h k) :
    (stepAt n k 0).addr = (frontEdge n k).1 := by
  obtain ⟨-, -, -, -, -, -, hh⟩ := path_facts hpre hs
  unfold stepAt
  cases hp : path n k with
  | nil => rw [hp] at hh; cases hh
  | cons x t =>
    rw [hp] at hh
    simp only [List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
    simp [hh.1]

/-- **The empty tree's first leaf**: the climb that frees the path starts at it. -/
theorem pz_leaf (hpre : DyingNextPre rt S σ0 fr m0) {n : Node} {h : Nat} (hfr : fr = .root n h)
    (hc0 : count n = 0) {d : MachineData} (hB : BaseB rt σ0 m0 fr [] d) {g' : Nat → BitVec 64}
    (ht : frontEdge n 0 = (g' 19, 0)) : PZ rt σ0 m0 fr g' d := by
  have hs : Sit fr n h 0 := .inr ⟨hfr, rfl⟩
  obtain ⟨-, -, -, -, -, hl, -⟩ := path_facts hpre hs
  refine ⟨n, h, 0, 0, hs, by omega, by simpa [freedTo] using hB, by omega, ?_⟩
  rw [step0_addr hpre hs, ht]

/-- **The last load of 8**: 8 more steps, or the first leaf. -/
theorem zx7_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (zx 7) (PZx rt σ0 m0 fr 7) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (29 + 7) g st := by
  obtain ⟨n, h, hfr, hc0, ⟨hM, h0, h64⟩, h8, h8', hND⟩ := hA.p
  rw [show (g 22).toNat - 7 = ((g 22).toNat - 8) + 1 by omega] at hND
  have hc : Std (zx 7) = true := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZx7 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- 8 more steps
    have hne : (g 22).toNat ≠ 8 := fun h8e => by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, cmp_eq, envAt_vars, Bool.not_eq_true', beq_eq_false_iff_ne,
        ne_eq] at this
      exact this (BitVec.eq_of_toNat_eq (by rw [add_neg8 (by omega)]; simp [h8e]))
    have e22 : (gOf [(19, .load 4 544 8), (22, .bin .add .W64 (.lit 18446744073709551608) (.var 22))]
        ((zx 7).envAt k g st.data) 22).toNat = (g 22).toNat - 8 := by
      rw [gOf_some rfl]
      simp only [Sym.eval, envAt_vars]
      exact add_neg8 (by omega)
    have hB := desc_leaf (B := zx 0) (P' := PZx rt σ0 m0 fr 0) (σ := [(19, .load 4 544 8),
        (22, .bin .add .W64 (.lit 18446744073709551608) (.var 22))]) hpre hS hA hm hpc rfl
        (by decide) (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl hc rfl (nB := 552) rfl
        rfl rfl rfl rfl ⟨by decide, le_rfl⟩ hND (by omega) hM (by simp) fun hs' hM' hN =>
      ⟨n, h, hfr, hc0, ⟨hM', UsizeAt.of_eq h0 fun _ _ => hs' _, UsizeAt.of_eq h64 fun _ _ => hs' _⟩,
        by rw [e22]; omega, by rw [e22]; omega, by rw [e22, Nat.sub_zero]; exact hN⟩
    refine .done _ (.inr ⟨29 + 0, _, by rw [node_zx (by decide), fact_zx rt σ0 m0 fr (by decide)]; exact hB, ?_⟩)
    rw [μ_zx, μ_zx, e22]
    unfold desc
    omega
  · -- the first leaf
    have he : (g 22).toNat = 8 := by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, cmp_eq, envAt_vars, Bool.not_eq_false', beq_iff_eq] at this
      have := congrArg BitVec.toNat this
      rw [add_neg8 h8'] at this
      simp at this
      omega
    rw [he] at hND
    have hB := desc_leaf (B := z) (P' := PZ rt σ0 m0 fr) (σ := [(19, .load 4 544 8)]) hpre hS hA hm
        hpc rfl (by decide) (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl hc rfl (nB := 544)
        rfl rfl rfl rfl rfl ⟨by decide, by decide⟩ hND (fun _ => le_rfl) hM (by simp)
        fun hs' hM' hN => by
      obtain ⟨ht, -⟩ := nodeD_zero hN
      exact pz_leaf hpre hfr hc0
        ⟨hM', UsizeAt.of_eq h0 fun _ _ => hs' _, UsizeAt.of_eq h64 fun _ _ => hs' _⟩ ht
    refine .done _ (.inr ⟨23, _, hB, ?_⟩)
    rw [μ_zx, μ_z]
    exact block_lt (by decide) (climb_lt _ le_rfl)

/-- **The descent a step at a time**: another step, the first leaf, or the loop by 8. -/
theorem zd_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn zd (PZd rt σ0 m0 fr) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 28 g st := by
  obtain ⟨n, h, hfr, hc0, ⟨hM, h0, h64⟩, h24, hlt, h22, hND⟩ := hA.p
  have hle : (g 22).toNat ≤ h := by omega
  rw [show h - (g 21).toNat = (h - (g 21).toNat - 1) + 1 by omega] at hND
  have hc : Std zd = true := rfl
  have e21 : (BinOp.apply .add .W64 (g 21) (BitVec.ofNat 64 1)).toNat = (g 21).toNat + 1 :=
    add_one (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZd ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    trivial⟩
  · -- another step
    have hne : (g 21).toNat + 1 ≠ (g 22).toNat := fun he => by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, cmp_eq, envAt_vars, Bool.not_eq_true', beq_eq_false_iff_ne,
        ne_eq] at this
      exact this (BitVec.eq_of_toNat_eq (by rw [e21]; exact he.symm))
    have g21 : (gOf [(19, .load 4 544 8), (21, .bin .add .W64 (.var 21) (.lit 1))]
        (zd.envAt k g st.data) 21).toNat = (g 21).toNat + 1 := by
      rw [gOf_some rfl]; exact e21
    have hB := desc_leaf (B := zd) (P' := PZd rt σ0 m0 fr) (σ := [(19, .load 4 544 8),
        (21, .bin .add .W64 (.var 21) (.lit 1))]) hpre hS hA hm hpc rfl (by decide) (by heavy_decide)
        (by heavy_decide) (by heavy_decide) rfl hc rfl (nB := 552) rfl rfl rfl rfl rfl
        ⟨by decide, le_rfl⟩ hND (by omega) hM (by simp) fun hs' hM' hN =>
      ⟨n, h, hfr, hc0, ⟨hM', UsizeAt.of_eq h0 fun _ _ => hs' _, UsizeAt.of_eq h64 fun _ _ => hs' _⟩,
        by rw [gOf_cut rfl]; exact h24, by rw [g21, gOf_cut rfl]; omega,
        by rw [gOf_cut rfl, gOf_cut rfl]; exact h22,
        by rw [g21, show h - ((g 21).toNat + 1) = h - (g 21).toNat - 1 by omega]; exact hN⟩
    refine .done _ (.inr ⟨28, _, hB, ?_⟩)
    rw [μ_zd, μ_zd, g21, gOf_cut rfl]
    unfold desc
    omega
  · -- the first leaf
    have he : (g 21).toNat + 1 = (g 22).toNat := by
      have := hcd.2.1
      simp only [SBool.eval, Sym.eval, cmp_eq, envAt_vars, Bool.not_eq_false', beq_iff_eq] at this
      rw [← e21, ← this]
    have h8 : h < 8 := by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, cmp_ult, envAt_vars, decide_eq_true_eq] at this
      simp at this
      omega
    rw [show h - (g 21).toNat - 1 = 0 by omega] at hND
    have hB := desc_leaf (B := z) (P' := PZ rt σ0 m0 fr) (σ := [(19, .load 4 544 8)])
        hpre hS hA hm hpc rfl (by decide) (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl hc
        rfl (nB := 544) rfl rfl rfl rfl rfl ⟨by decide, by decide⟩ hND (fun _ => le_rfl) hM (by simp)
        fun hs' hM' hN => by
      obtain ⟨ht, -⟩ := nodeD_zero hN
      exact pz_leaf hpre hfr hc0
        ⟨hM', UsizeAt.of_eq h0 fun _ _ => hs' _, UsizeAt.of_eq h64 fun _ _ => hs' _⟩ ht
    refine .done _ (.inr ⟨23, _, hB, ?_⟩)
    rw [μ_z, μ_zd]
    exact block_lt (by decide) (climb_lt _ le_rfl)
  · -- the loop by 8
    have he : (g 21).toNat + 1 = (g 22).toNat := by
      have := hcd.2.1
      simp only [SBool.eval, Sym.eval, cmp_eq, envAt_vars, Bool.not_eq_false', beq_iff_eq] at this
      rw [← e21, ← this]
    have h8 : 8 ≤ h := by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, cmp_ult, envAt_vars, decide_eq_false_iff_not] at this
      simp at this
      omega
    have g22 : (gOf [(19, .load 4 544 8), (22, .bin .sub .W64 (.var 24)
        (.bin .add .W64 (.var 21) (.lit 1)))] (zd.envAt k g st.data) 22).toNat = h - h % 8 := by
      rw [gOf_some rfl]
      simp only [Sym.eval, envAt_vars]
      rw [sub_toNat (by rw [e21]; omega), e21]
      omega
    have hB := desc_leaf (B := zx 0) (P' := PZx rt σ0 m0 fr 0) (σ := [(19, .load 4 544 8),
        (22, .bin .sub .W64 (.var 24) (.bin .add .W64 (.var 21) (.lit 1)))]) hpre hS hA hm hpc rfl
        (by decide) (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl hc rfl (nB := 552) rfl
        rfl rfl rfl rfl ⟨by decide, le_rfl⟩ hND (by omega) hM (by simp) fun hs' hM' hN =>
      ⟨n, h, hfr, hc0, ⟨hM', UsizeAt.of_eq h0 fun _ _ => hs' _, UsizeAt.of_eq h64 fun _ _ => hs' _⟩,
        by rw [g22]; omega, by rw [g22]; omega,
        by rw [g22, show h - h % 8 - 0 = h - (g 21).toNat - 1 by omega]; exact hN⟩
    refine .done _ (.inr ⟨29 + 0, _, by rw [node_zx (by decide), fact_zx rt σ0 m0 fr (by decide)]; exact hB, ?_⟩)
    rw [μ_zx, μ_zd, g22]
    unfold desc
    omega

end

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext
