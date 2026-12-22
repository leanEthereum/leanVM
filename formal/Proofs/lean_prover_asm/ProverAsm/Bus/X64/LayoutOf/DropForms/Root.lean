module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Desc
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.DropForms.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormForm2

/-!
# `drop_glue::<[Form]>`: the lazy root's descent with entries

From a form's root down its first edges to the first leaf: a step at a time while the steps done
(ghost 27) are below the height's low three bits (`rd_step`), then by 8 (`rx_mid`, a step of
`desc_step` per load; `rx7_step` the last load of 8, then 8 more or the leaf).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq cmp_ult envAt_vars gOf_some gOf_cut add_neg8 add_one
  sub_toNat nodeD_zero count restBlocks frontEdge)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormForm2

set_option Elab.async false

@[expose] public section

sym_walk wRd := run code (jumpTable code) cuts rd.i rd.S
sym_walk wRx0 := run code (jumpTable code) cuts (rx 0).i (rx 0).S
sym_walk wRx1 := run code (jumpTable code) cuts (rx 1).i (rx 1).S
sym_walk wRx2 := run code (jumpTable code) cuts (rx 2).i (rx 2).S
sym_walk wRx3 := run code (jumpTable code) cuts (rx 3).i (rx 3).S
sym_walk wRx4 := run code (jumpTable code) cuts (rx 4).i (rx 4).S
sym_walk wRx5 := run code (jumpTable code) cuts (rx 5).i (rx 5).S
sym_walk wRx6 := run code (jumpTable code) cuts (rx 6).i (rx 6).S
sym_walk wRx7 := run code (jumpTable code) cuts (rx 7).i (rx 7).S

/-- A later phase of the same tree, form and entries left, is below. -/
theorem inTree_lt {g g' : Nat → BitVec 64} (h4 : g' 4 = g 4) (h20 : g' 20 = g 20) {e ph ph' : Nat}
    (hph : ph' < ph) : inTree g' e ph' < inTree g e ph := by
  unfold inTree; rw [h4, h20]; omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **A load of the descent by 8 before the last.** -/
theorem rx_mid (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S) {j : Nat}
    (hj : j < 7) {Sy : SState}
    (hw : run code (jumpTable code) cuts (rx j).i (rx j).S = some [⟨[], Sy, .at (rx (j + 1)).i⟩])
    (hok : edgeOk2 [(19, .load 2 544 8)] (rx j) (rx (j + 1)) 2 Sy [] = true)
    (hcov : ((rx j).dirty ++ []).all (covered [(19, .load 2 544 8)] [] (rx j) (rx (j + 1))) = true)
    (hww : writesWithin Sy [] = true)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (rx j) (PRx rt σ0 m0 fs ns j) g st) :
    Next k rt S σ0 fs ns m0 (9 + j) g st := by
  obtain ⟨i, n, h, hT, ⟨hk, h23⟩, h8, h8', hND⟩ := hA.p
  rw [show (g 29).toNat - j = ((g 29).toNat - j - 1) + 1 by omega] at hND
  obtain ⟨L, hM, hL⟩ := hT.live
  refine Eventually.mono (desc_step (P' := PRx rt σ0 m0 fs ns (j + 1)) hp hpre hS hA rfl hw hok hcov hww
    rfl (nB := 552) rfl rfl rfl rfl rfl ⟨by decide, le_rfl⟩ hND (by omega) hM hL
    fun g' d' hM' hg hN => ?_) fun st' hst => ?_
  · have e29 := hg 29 (by decide)
    refine ⟨i, n, h, hT.step (hg 20 (by decide)) hM', ⟨hk, (hg 23 (by decide)).trans h23⟩,
      e29 ▸ h8, e29 ▸ h8', ?_⟩
    rw [e29, show (g 29).toNat - (j + 1) = (g 29).toNat - j - 1 by omega]
    exact hN
  · obtain ⟨g', hA', hg⟩ := hst
    refine .inr ⟨9 + (j + 1), g', at_node rt σ0 m0 fs ns (node_rx (by omega)) (fact_rx rt σ0 m0 fs ns (by omega))
      hA', ?_⟩
    rw [μ_rx (by omega), μ_rx (by omega), hg 29 (by decide), hg 23 (by decide)]
    exact inTree_lt (hg 4 (by decide)) (hg 20 (by decide)) (by unfold desc; omega)

theorem rx0_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (rx 0) (PRx rt σ0 m0 fs ns 0) g st) :
    Next k rt S σ0 fs ns m0 (9 + 0) g st :=
  rx_mid hp hpre hS (by decide) wRx0 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem rx1_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (rx 1) (PRx rt σ0 m0 fs ns 1) g st) :
    Next k rt S σ0 fs ns m0 (9 + 1) g st :=
  rx_mid hp hpre hS (by decide) wRx1 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem rx2_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (rx 2) (PRx rt σ0 m0 fs ns 2) g st) :
    Next k rt S σ0 fs ns m0 (9 + 2) g st :=
  rx_mid hp hpre hS (by decide) wRx2 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem rx3_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (rx 3) (PRx rt σ0 m0 fs ns 3) g st) :
    Next k rt S σ0 fs ns m0 (9 + 3) g st :=
  rx_mid hp hpre hS (by decide) wRx3 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem rx4_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (rx 4) (PRx rt σ0 m0 fs ns 4) g st) :
    Next k rt S σ0 fs ns m0 (9 + 4) g st :=
  rx_mid hp hpre hS (by decide) wRx4 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem rx5_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (rx 5) (PRx rt σ0 m0 fs ns 5) g st) :
    Next k rt S σ0 fs ns m0 (9 + 5) g st :=
  rx_mid hp hpre hS (by decide) wRx5 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem rx6_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (rx 6) (PRx rt σ0 m0 fs ns 6) g st) :
    Next k rt S σ0 fs ns m0 (9 + 6) g st :=
  rx_mid hp hpre hS (by decide) wRx6 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

/-- **The last load of 8**: 8 more steps, or the first leaf. -/
theorem rx7_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (rx 7) (PRx rt σ0 m0 fs ns 7) g st) :
    Next k rt S σ0 fs ns m0 (9 + 7) g st := by
  obtain ⟨i, n, h, hT, ⟨hk, h23⟩, h8, h8', hND⟩ := hA.p
  rw [show (g 29).toNat - 7 = ((g 29).toNat - 8) + 1 by omega] at hND
  obtain ⟨L, hM, hL⟩ := hT.live
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRx7 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- 8 more steps
    have hne : (g 29).toNat ≠ 8 := fun h8e => by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, cmp_eq, envAt_vars, Bool.not_eq_true', beq_eq_false_iff_ne,
        ne_eq] at this
      exact this (BitVec.eq_of_toNat_eq (by rw [add_neg8 (by omega)]; simp [h8e]))
    let σ : List (Nat × Sym) := [(19, .load 2 544 8), (29, .bin .add .W64 (.lit 18446744073709551608) (.var 29))]
    have e29 : (gOf σ ((rx 7).envAt k g st.data) 29).toNat = (g 29).toNat - 8 := by
      rw [gOf_some rfl]
      simp only [Sym.eval, envAt_vars]
      exact add_neg8 (by omega)
    have hB := desc_leaf (B := rx 0) (P' := PRx rt σ0 m0 fs ns 0) (σ := σ) hpre hS hA rfl hm hpc rfl rfl
      (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl (nB := 552) rfl rfl rfl rfl rfl
      ⟨by decide, le_rfl⟩ hND (by omega) hM hL fun hM' hN =>
      ⟨i, n, h, hT.step (gOf_cut rfl) hM', ⟨hk, by rw [gOf_cut rfl]; exact h23⟩,
        by rw [e29]; omega, by rw [e29]; omega, by rw [e29, Nat.sub_zero]; exact hN⟩
    refine .done _ (.inr ⟨9 + 0, _, at_node rt σ0 m0 fs ns (node_rx (by decide)) (fact_rx rt σ0 m0 fs ns
      (by decide)) hB, ?_⟩)
    rw [μ_rx (by decide), μ_rx (by decide), e29, gOf_cut (j := 23) rfl]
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
    have hB := desc_leaf (B := DropForms.rt) (P' := PRt rt σ0 m0 fs ns) (σ := [(19, .load 2 544 8)])
      hpre hS hA rfl hm hpc rfl rfl (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl (nB := 544)
      rfl rfl rfl rfl rfl ⟨by decide, by decide⟩ hND (fun _ => le_rfl) hM hL fun hM' hN => by
      obtain ⟨ht, -⟩ := nodeD_zero hN
      exact ⟨i, n, h, hT.step (gOf_cut rfl) hM', ⟨hk, by rw [gOf_cut rfl]; exact h23⟩, ht⟩
    refine .done _ (.inr ⟨17, _, at_node rt σ0 m0 fs ns node_rt (fact_rt rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_rx (by decide), μ_rt, gOf_cut (j := 23) rfl]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold phB; omega)

/-- **The descent a step at a time**: another step, the first leaf, or the loop by 8. -/
theorem rd_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) rd (PRd rt σ0 m0 fs ns) g st) :
    Next k rt S σ0 fs ns m0 8 g st := by
  obtain ⟨i, n, h, hT, ⟨hk, h23⟩, h22, hlt, h28, hND⟩ := hA.p
  have hle : (g 28).toNat ≤ h := by omega
  rw [show h - (g 27).toNat = (h - (g 27).toNat - 1) + 1 by omega] at hND
  obtain ⟨L, hM, hL⟩ := hT.live
  have e27 : (BinOp.apply .add .W64 (g 27) (BitVec.ofNat 64 1)).toNat = (g 27).toNat + 1 :=
    add_one (by have := (g 28).isLt; omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRd ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    trivial⟩
  · -- another step
    have hne : (g 27).toNat + 1 ≠ (g 28).toNat := fun he => by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, cmp_eq, envAt_vars, Bool.not_eq_true', beq_eq_false_iff_ne,
        ne_eq] at this
      exact this (BitVec.eq_of_toNat_eq (by rw [e27]; exact he.symm))
    let σ : List (Nat × Sym) := [(19, .load 2 544 8), (27, .bin .add .W64 (.var 27) (.lit 1))]
    have g27 : (gOf σ (rd.envAt k g st.data) 27).toNat = (g 27).toNat + 1 := by
      rw [gOf_some rfl]; exact e27
    have hB := desc_leaf (B := rd) (P' := PRd rt σ0 m0 fs ns) (σ := σ) hpre hS hA rfl hm hpc rfl rfl
      (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl (nB := 552) rfl rfl rfl rfl rfl
      ⟨by decide, le_rfl⟩ hND (by omega) hM hL fun hM' hN =>
      ⟨i, n, h, hT.step (gOf_cut rfl) hM', ⟨hk, by rw [gOf_cut rfl]; exact h23⟩,
        by rw [gOf_cut rfl]; exact h22, by rw [g27, gOf_cut rfl]; omega, by rw [gOf_cut rfl]; exact h28,
        by rw [g27, show h - ((g 27).toNat + 1) = h - (g 27).toNat - 1 by omega]; exact hN⟩
    refine .done _ (.inr ⟨8, _, at_node rt σ0 m0 fs ns node_rd (fact_rd rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_rd, μ_rd, g27, gOf_cut (j := 22) rfl, gOf_cut (j := 23) rfl]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold desc; omega)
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
    have g29 : (gOf σ (rd.envAt k g st.data) 29).toNat = h - h % 8 := by
      rw [gOf_some rfl]
      simp only [Sym.eval, envAt_vars]
      rw [sub_toNat (by rw [e27]; omega), e27]
      omega
    have hB := desc_leaf (B := rx 0) (P' := PRx rt σ0 m0 fs ns 0) (σ := σ) hpre hS hA rfl hm hpc rfl rfl
      (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl (nB := 552) rfl rfl rfl rfl rfl
      ⟨by decide, le_rfl⟩ hND (by omega) hM hL fun hM' hN =>
      ⟨i, n, h, hT.step (gOf_cut rfl) hM', ⟨hk, by rw [gOf_cut rfl]; exact h23⟩,
        by rw [g29]; omega, by rw [g29]; omega,
        by rw [g29, show h - h % 8 - 0 = h - (g 27).toNat - 1 by omega]; exact hN⟩
    refine .done _ (.inr ⟨9 + 0, _, at_node rt σ0 m0 fs ns (node_rx (by decide)) (fact_rx rt σ0 m0 fs ns
      (by decide)) hB, ?_⟩)
    rw [μ_rx (by decide), μ_rd, g29, gOf_cut (j := 23) rfl]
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
    have hB := desc_leaf (B := DropForms.rt) (P' := PRt rt σ0 m0 fs ns) (σ := [(19, .load 2 544 8)])
      hpre hS hA rfl hm hpc rfl rfl (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl (nB := 544)
      rfl rfl rfl rfl rfl ⟨by decide, by decide⟩ hND (fun _ => le_rfl) hM hL fun hM' hN => by
      obtain ⟨ht, -⟩ := nodeD_zero hN
      exact ⟨i, n, h, hT.step (gOf_cut rfl) hM', ⟨hk, by rw [gOf_cut rfl]; exact h23⟩, ht⟩
    refine .done _ (.inr ⟨17, _, at_node rt σ0 m0 fs ns node_rt (fact_rt rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_rd, μ_rt, gOf_cut (j := 23) rfl]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold phB; omega)

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
