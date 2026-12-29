module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Desc
public import ProverAsm.Bus.X64.LayoutOf.DropForms.ZRoot
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormVec4

/-!
# `drop_glue::<Vec<Form>>`: the lazy root's descent with no entry

From an empty tree's root to its first leaf, as in `DropForms/ZRoot.lean`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.VecForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq cmp_ult envAt_vars gOf_some gOf_cut add_neg8 add_one
  sub_toNat nodeD_zero count restBlocks frontEdge freedTo)
open ProverAsm.Bus.X64.LayoutOf.DropForms
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormVec4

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
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **A load of the descent by 8 before the last.** -/
theorem zx_mid (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S) {j : Nat}
    (hj : j < 7) {Sy : SState}
    (hw : run code (jumpTable code) cuts (zx j).i (zx j).S = some [⟨[], Sy, .at (zx (j + 1)).i⟩])
    (hok : edgeOk2 [(19, .load 2 544 8)] (zx j) (zx (j + 1)) 2 Sy [] = true)
    (hcov : ((zx j).dirty ++ []).all (covered [(19, .load 2 544 8)] [] (zx j) (zx (j + 1))) = true)
    (hww : writesWithin Sy [] = true)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (zx j) (PZx rt σ0 m0 fs ns j) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (31 + j) g st := by
  obtain ⟨i, n, h, hT, hc0, h8, h8', hND⟩ := hA.p
  rw [show (g 29).toNat - j = ((g 29).toNat - j - 1) + 1 by omega] at hND
  obtain ⟨L, hM, hL⟩ := hT.live
  refine Eventually.mono (desc_step (P' := PZx rt σ0 m0 fs ns (j + 1)) hp hpre hS hA rfl hw hok hcov hww
    rfl (nB := 552) rfl rfl rfl rfl rfl ⟨by decide, le_rfl⟩ hND (by omega) hM hL
    fun g' d' hM' hg hN => ?_) fun st' hst => ?_
  · have e29 := hg 29 (by decide)
    refine ⟨i, n, h, hT.step (hg 20 (by decide)) hM', hc0,
      e29 ▸ h8, e29 ▸ h8', ?_⟩
    rw [e29, show (g 29).toNat - (j + 1) = (g 29).toNat - j - 1 by omega]
    exact hN
  · obtain ⟨g', hA', hg⟩ := hst
    refine .inr ⟨31 + (j + 1), g', at_node rt σ0 m0 fs ns (node_zx (by omega)) (fact_zx rt σ0 m0 fs ns (by omega))
      hA', ?_⟩
    rw [μ_zx (by omega), μ_zx (by omega), hg 29 (by decide)]
    exact inTree_lt (hg 4 (by decide)) (hg 20 (by decide)) (by unfold desc; omega)

theorem zx0_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (zx 0) (PZx rt σ0 m0 fs ns 0) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (31 + 0) g st :=
  zx_mid hp hpre hS (by decide) wZx0 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem zx1_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (zx 1) (PZx rt σ0 m0 fs ns 1) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (31 + 1) g st :=
  zx_mid hp hpre hS (by decide) wZx1 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem zx2_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (zx 2) (PZx rt σ0 m0 fs ns 2) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (31 + 2) g st :=
  zx_mid hp hpre hS (by decide) wZx2 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem zx3_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (zx 3) (PZx rt σ0 m0 fs ns 3) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (31 + 3) g st :=
  zx_mid hp hpre hS (by decide) wZx3 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem zx4_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (zx 4) (PZx rt σ0 m0 fs ns 4) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (31 + 4) g st :=
  zx_mid hp hpre hS (by decide) wZx4 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem zx5_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (zx 5) (PZx rt σ0 m0 fs ns 5) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (31 + 5) g st :=
  zx_mid hp hpre hS (by decide) wZx5 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem zx6_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (zx 6) (PZx rt σ0 m0 fs ns 6) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (31 + 6) g st :=
  zx_mid hp hpre hS (by decide) wZx6 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

/-- **The last load of 8**: 8 more steps, or the first leaf. -/
theorem zx7_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (zx 7) (PZx rt σ0 m0 fs ns 7) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (31 + 7) g st := by
  obtain ⟨i, n, h, hT, hc0, h8, h8', hND⟩ := hA.p
  rw [show (g 29).toNat - 7 = ((g 29).toNat - 8) + 1 by omega] at hND
  obtain ⟨L, hM, hL⟩ := hT.live
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZx7 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- 8 more steps
    have hne : (g 29).toNat ≠ 8 := fun h8e => by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, cmp_eq, envAt_vars, Bool.not_eq_true', beq_eq_false_iff_ne,
        ne_eq] at this
      exact this (BitVec.eq_of_toNat_eq (by rw [add_neg8 (by omega)]; simp [h8e]))
    let σ : List (Nat × Sym) := [(19, .load 2 544 8), (29, .bin .add .W64 (.lit 18446744073709551608) (.var 29))]
    have e29 : (gOf σ ((zx 7).envAt k g st.data) 29).toNat = (g 29).toNat - 8 := by
      rw [gOf_some rfl]
      simp only [Sym.eval, envAt_vars]
      exact add_neg8 (by omega)
    have hB := desc_leaf (B := zx 0) (P' := PZx rt σ0 m0 fs ns 0) (σ := σ) hpre hS hA rfl hm hpc rfl rfl
      (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl (nB := 552) rfl rfl rfl rfl rfl
      ⟨by decide, le_rfl⟩ hND (by omega) hM hL fun hM' hN =>
      ⟨i, n, h, hT.step (gOf_cut rfl) hM', hc0,
        by rw [e29]; omega, by rw [e29]; omega, by rw [e29, Nat.sub_zero]; exact hN⟩
    refine .done _ (.inr ⟨31 + 0, _, at_node rt σ0 m0 fs ns (node_zx (by decide)) (fact_zx rt σ0 m0 fs ns
      (by decide)) hB, ?_⟩)
    rw [μ_zx (by decide), μ_zx (by decide), e29]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold desc; omega)
  · -- the first leaf
    have he : (g 29).toNat = 8 := by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, cmp_eq, envAt_vars, Bool.not_eq_false', beq_iff_eq] at this
      have := congrArg BitVec.toNat this
      rw [add_neg8 h8'] at this
      simp at this
      omega
    rw [he] at hND
    have hB := desc_leaf (B := z) (P' := PZ rt σ0 m0 fs ns) (σ := [(19, .load 2 544 8)])
      hpre hS hA rfl hm hpc rfl rfl (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl (nB := 544)
      rfl rfl rfl rfl rfl ⟨by decide, by decide⟩ hND (fun _ => le_rfl) hM hL fun hM' hN => by
      obtain ⟨ht, -⟩ := nodeD_zero hN
      obtain ⟨hs0, hl0⟩ := step0_addr hT.2.2.2.2.1
      exact ⟨i, n, h, 0, 0, by simpa [freedTo] using hT.step (gOf_cut rfl) hM', by omega, hl0,
        by rw [hs0, ht]⟩
    refine .done _ (.inr ⟨39, _, at_node rt σ0 m0 fs ns node_z (fact_z rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_zx (by decide), μ_z]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by
      have := climb_lt (endIdx ns (gOf [(19, .load 2 544 8)] ((zx 7).envAt k g st.data) 20).toNat
        (gOf [(19, .load 2 544 8)] ((zx 7).envAt k g st.data) 19)) (q := 3) (by decide)
      omega)

/-- **The descent a step at a time**: another step, the first leaf, or the loop by 8. -/
theorem zd_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) zd (PZd rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 30 g st := by
  obtain ⟨i, n, h, hT, hc0, h22, hlt, h28, hND⟩ := hA.p
  have hle : (g 28).toNat ≤ h := by omega
  rw [show h - (g 27).toNat = (h - (g 27).toNat - 1) + 1 by omega] at hND
  obtain ⟨L, hM, hL⟩ := hT.live
  have e27 : (BinOp.apply .add .W64 (g 27) (BitVec.ofNat 64 1)).toNat = (g 27).toNat + 1 :=
    add_one (by have := (g 28).isLt; omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZd ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    trivial⟩
  · -- another step
    have hne : (g 27).toNat + 1 ≠ (g 28).toNat := fun he => by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, cmp_eq, envAt_vars, Bool.not_eq_true', beq_eq_false_iff_ne,
        ne_eq] at this
      exact this (BitVec.eq_of_toNat_eq (by rw [e27]; exact he.symm))
    let σ : List (Nat × Sym) := [(19, .load 2 544 8), (27, .bin .add .W64 (.var 27) (.lit 1))]
    have g27 : (gOf σ (zd.envAt k g st.data) 27).toNat = (g 27).toNat + 1 := by
      rw [gOf_some rfl]; exact e27
    have hB := desc_leaf (B := zd) (P' := PZd rt σ0 m0 fs ns) (σ := σ) hpre hS hA rfl hm hpc rfl rfl
      (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl (nB := 552) rfl rfl rfl rfl rfl
      ⟨by decide, le_rfl⟩ hND (by omega) hM hL fun hM' hN =>
      ⟨i, n, h, hT.step (gOf_cut rfl) hM', hc0,
        by rw [gOf_cut rfl]; exact h22, by rw [g27, gOf_cut rfl]; omega, by rw [gOf_cut rfl]; exact h28,
        by rw [g27, show h - ((g 27).toNat + 1) = h - (g 27).toNat - 1 by omega]; exact hN⟩
    refine .done _ (.inr ⟨30, _, at_node rt σ0 m0 fs ns node_zd (fact_zd rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_zd, μ_zd, g27, gOf_cut (j := 22) rfl]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold desc; omega)
  · -- the first leaf
    have he : (g 27).toNat + 1 = (g 28).toNat := by
      have := hcd.2.1
      simp only [SBool.eval, Sym.eval, cmp_eq, envAt_vars, Bool.not_eq_false', beq_iff_eq] at this
      rw [← e27, ← this]
    have h8 : h < 8 := by
      have := hcd.1
      simp [SBool.eval, Sym.eval, cmp_ult] at this
      omega
    rw [show h - (g 27).toNat - 1 = 0 by omega] at hND
    have hB := desc_leaf (B := z) (P' := PZ rt σ0 m0 fs ns) (σ := [(19, .load 2 544 8)])
      hpre hS hA rfl hm hpc rfl rfl (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl (nB := 544)
      rfl rfl rfl rfl rfl ⟨by decide, by decide⟩ hND (fun _ => le_rfl) hM hL fun hM' hN => by
      obtain ⟨ht, -⟩ := nodeD_zero hN
      obtain ⟨hs0, hl0⟩ := step0_addr hT.2.2.2.2.1
      exact ⟨i, n, h, 0, 0, by simpa [freedTo] using hT.step (gOf_cut rfl) hM', by omega, hl0,
        by rw [hs0, ht]⟩
    refine .done _ (.inr ⟨39, _, at_node rt σ0 m0 fs ns node_z (fact_z rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_zd, μ_z]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by
      have := climb_lt (endIdx ns (gOf [(19, .load 2 544 8)] (zd.envAt k g st.data) 20).toNat
        (gOf [(19, .load 2 544 8)] (zd.envAt k g st.data) 19)) (q := 3) (by decide)
      omega)

  · -- the loop by 8
    have he : (g 27).toNat + 1 = (g 28).toNat := by
      have := hcd.2.1
      simp only [SBool.eval, Sym.eval, cmp_eq, envAt_vars, Bool.not_eq_false', beq_iff_eq] at this
      rw [← e27, ← this]
    have h8 : 8 ≤ h := by
      have := hcd.1
      simp [SBool.eval, Sym.eval, cmp_ult] at this
      omega
    let σ : List (Nat × Sym) := [(19, .load 2 544 8),
      (29, .bin .sub .W64 (.var 22) (.bin .add .W64 (.var 27) (.lit 1)))]
    have g29 : (gOf σ (zd.envAt k g st.data) 29).toNat = h - h % 8 := by
      rw [gOf_some rfl]
      simp only [Sym.eval, envAt_vars]
      rw [sub_toNat (by rw [e27]; omega), e27]
      omega
    have hB := desc_leaf (B := zx 0) (P' := PZx rt σ0 m0 fs ns 0) (σ := σ) hpre hS hA rfl hm hpc rfl rfl
      (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl (nB := 552) rfl rfl rfl rfl rfl
      ⟨by decide, le_rfl⟩ hND (by omega) hM hL fun hM' hN =>
      ⟨i, n, h, hT.step (gOf_cut rfl) hM', hc0,
        by rw [g29]; omega, by rw [g29]; omega,
        by rw [g29, show h - h % 8 - 0 = h - (g 27).toNat - 1 by omega]; exact hN⟩
    refine .done _ (.inr ⟨31 + 0, _, at_node rt σ0 m0 fs ns (node_zx (by decide)) (fact_zx rt σ0 m0 fs ns
      (by decide)) hB, ?_⟩)
    rw [μ_zx (by decide), μ_zd, g29]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold desc; omega)
end

end

end ProverAsm.Bus.X64.LayoutOf.Tail.VecForms
