module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Desc
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.DyingNext.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEDyingNext

/-!
# `dying_next`: the lazy root's descent with an entry left

The descent from the lazy root down its first edges to the first leaf: a step at a time while the
steps done (ghost 21) are below the height's low three bits (`rd_step`), then by 8 (`rx_mid`, a
step of `desc_step` per load; `rx7_step` the last load of 8, then 8 more or the leaf).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Verifier.FieldEDyingNext
open ProverAsm.Bus.X64.LayoutTables (UsizeAt.of_eq)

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

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A load of the descent by 8 before the last.** -/
theorem rx_mid (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S) {j : Nat}
    (hj : j < 7) {Sy : SState}
    (hw : run code (jumpTable code) cuts (rx j).i (rx j).S = some [⟨[], Sy, .at (rx (j + 1)).i⟩])
    (hok : edgeOk2 [(19, .load 4 544 8)] (rx j) (rx (j + 1)) 4 Sy [] = true)
    (hcov : ((rx j).dirty ++ []).all (covered [(19, .load 4 544 8)] [] (rx j) (rx (j + 1))) = true)
    (hww : writesWithin Sy [] = true)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (rx j) (PRx rt σ0 m0 fr j) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (3 + j) g st := by
  obtain ⟨n, h, ⟨hs, hk, hM, h1, h23⟩, hfr, h8, h8', hND⟩ := hA.p
  rw [show (g 22).toNat - j = ((g 22).toNat - j - 1) + 1 by omega] at hND
  refine Eventually.mono (desc_step (P' := PRx rt σ0 m0 fr (j + 1)) hp hpre hS hA hw hok hcov hww
    rfl rfl rfl (nB := 552) rfl rfl rfl rfl rfl ⟨by decide, le_rfl⟩ hND (by omega) hM (by simp)
    fun g' d' hs' hM' hg hN => ?_) fun st' hst => ?_
  · have e22 := hg 22 (by decide)
    refine ⟨n, h, ⟨hs, hk, hM', UsizeAt.of_eq h1 fun _ _ => hs' _, (hg 23 (by decide)).trans h23⟩,
      hfr, e22 ▸ h8, e22 ▸ h8', ?_⟩
    rw [e22, show (g 22).toNat - (j + 1) = (g 22).toNat - j - 1 by omega]
    exact hN
  · obtain ⟨g', hA', hg⟩ := hst
    refine .inr ⟨3 + (j + 1), g', by rw [node_rx (by omega), fact_rx rt σ0 m0 fr (by omega)]; exact hA', ?_⟩
    rw [μ_rx (by omega), μ_rx (by omega), hg 22 (by decide)]
    unfold desc
    omega

theorem rx0_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (rx 0) (PRx rt σ0 m0 fr 0) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (3 + 0) g st :=
  rx_mid hp hpre hS (by decide) wRx0 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem rx1_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (rx 1) (PRx rt σ0 m0 fr 1) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (3 + 1) g st :=
  rx_mid hp hpre hS (by decide) wRx1 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem rx2_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (rx 2) (PRx rt σ0 m0 fr 2) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (3 + 2) g st :=
  rx_mid hp hpre hS (by decide) wRx2 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem rx3_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (rx 3) (PRx rt σ0 m0 fr 3) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (3 + 3) g st :=
  rx_mid hp hpre hS (by decide) wRx3 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem rx4_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (rx 4) (PRx rt σ0 m0 fr 4) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (3 + 4) g st :=
  rx_mid hp hpre hS (by decide) wRx4 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem rx5_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (rx 5) (PRx rt σ0 m0 fr 5) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (3 + 5) g st :=
  rx_mid hp hpre hS (by decide) wRx5 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem rx6_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (rx 6) (PRx rt σ0 m0 fr 6) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (3 + 6) g st :=
  rx_mid hp hpre hS (by decide) wRx6 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

/-- **The last load of 8**: 8 more steps, or the first leaf. -/
theorem rx7_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (rx 7) (PRx rt σ0 m0 fr 7) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 (3 + 7) g st := by
  obtain ⟨n, h, ⟨hs, hk, hM, h1, h23⟩, hfr, h8, h8', hND⟩ := hA.p
  rw [show (g 22).toNat - 7 = ((g 22).toNat - 8) + 1 by omega] at hND
  have hc : Std (rx 7) = true := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRx7 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- 8 more steps
    have hne : (g 22).toNat ≠ 8 := fun h8e => by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, cmp_eq, envAt_vars, Bool.not_eq_true', beq_eq_false_iff_ne,
        ne_eq] at this
      exact this (BitVec.eq_of_toNat_eq (by rw [add_neg8 (by omega)]; simp [h8e]))
    have e22 : (gOf [(19, .load 4 544 8), (22, .bin .add .W64 (.lit 18446744073709551608) (.var 22))]
        ((rx 7).envAt k g st.data) 22).toNat = (g 22).toNat - 8 := by
      rw [gOf_some rfl]
      simp only [Sym.eval, envAt_vars]
      exact add_neg8 (by omega)
    have hB := desc_leaf (B := rx 0) (P' := PRx rt σ0 m0 fr 0) (σ := [(19, .load 4 544 8),
        (22, .bin .add .W64 (.lit 18446744073709551608) (.var 22))]) hpre hS hA hm hpc rfl
        (by decide) (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl hc rfl (nB := 552) rfl
        rfl rfl rfl rfl ⟨by decide, le_rfl⟩ hND (by omega) hM (by simp) fun hs' hM' hN =>
      ⟨n, h, ⟨hs, hk, hM', UsizeAt.of_eq h1 fun _ _ => hs' _, by rw [gOf_cut rfl]; exact h23⟩, hfr,
        by rw [e22]; omega, by rw [e22]; omega, by rw [e22, Nat.sub_zero]; exact hN⟩
    refine .done _ (.inr ⟨3 + 0, _, by rw [node_rx (by decide), fact_rx rt σ0 m0 fr (by decide)]; exact hB, ?_⟩)
    · rw [μ_rx (by decide), μ_rx (by decide), e22]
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
    refine .done _ (.inr ⟨1, gOf [(19, .load 4 544 8)] ((rx 7).envAt k g st.data), ?_, ?_⟩)
    · refine desc_leaf (B := DyingNext.rt) (P' := PRt rt σ0 m0 fr) hpre hS hA hm hpc (σ := [(19, .load 4 544 8)]) (by simp) (by decide)
        (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl hc rfl (nB := 544) rfl rfl rfl rfl
        rfl ⟨by decide, by decide⟩ hND (fun _ => le_rfl) hM (by simp) fun hs' hM' hN => ?_
      obtain ⟨ht, -⟩ := nodeD_zero hN
      refine ⟨n, h, ⟨hs, hk, hM', UsizeAt.of_eq h1 fun _ _ => hs' _, ?_⟩, hfr, by rw [ht], by rw [ht]⟩
      rw [gOf_cut (by simp)]; exact h23
    · rw [μ_rx (by decide), μ_rt]
      exact block_lt (by decide) blk_pos

/-- **The descent a step at a time**: another step, the first leaf, or the loop by 8. -/
theorem rd_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn rd (PRd rt σ0 m0 fr) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 2 g st := by
  obtain ⟨n, h, ⟨hs, hk, hM, h1, h23⟩, hfr, h24, hlt, h22, hND⟩ := hA.p
  have hle : (g 22).toNat ≤ h := by omega
  rw [show h - (g 21).toNat = (h - (g 21).toNat - 1) + 1 by omega] at hND
  have hc : Std rd = true := rfl
  have e21 : (BinOp.apply .add .W64 (g 21) (BitVec.ofNat 64 1)).toNat = (g 21).toNat + 1 :=
    add_one (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRd ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    trivial⟩
  · -- another step
    have hne : (g 21).toNat + 1 ≠ (g 22).toNat := fun he => by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, cmp_eq, envAt_vars, Bool.not_eq_true', beq_eq_false_iff_ne,
        ne_eq] at this
      exact this (BitVec.eq_of_toNat_eq (by rw [e21]; exact he.symm))
    have g21 : (gOf [(19, .load 4 544 8), (21, .bin .add .W64 (.var 21) (.lit 1))]
        (rd.envAt k g st.data) 21).toNat = (g 21).toNat + 1 := by
      rw [gOf_some rfl]; exact e21
    have hB := desc_leaf (B := rd) (P' := PRd rt σ0 m0 fr) (σ := [(19, .load 4 544 8),
        (21, .bin .add .W64 (.var 21) (.lit 1))]) hpre hS hA hm hpc rfl (by decide) (by heavy_decide)
        (by heavy_decide) (by heavy_decide) rfl hc rfl (nB := 552) rfl rfl rfl rfl rfl
        ⟨by decide, le_rfl⟩ hND (by omega) hM (by simp) fun hs' hM' hN =>
      ⟨n, h, ⟨hs, hk, hM', UsizeAt.of_eq h1 fun _ _ => hs' _, by rw [gOf_cut rfl]; exact h23⟩, hfr,
        by rw [gOf_cut rfl]; exact h24, by rw [g21, gOf_cut rfl]; omega,
        by rw [gOf_cut rfl, gOf_cut rfl]; exact h22,
        by rw [g21, show h - ((g 21).toNat + 1) = h - (g 21).toNat - 1 by omega]; exact hN⟩
    refine .done _ (.inr ⟨2, _, hB, ?_⟩)
    rw [μ_rd, μ_rd, g21, gOf_cut rfl]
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
    have hB := desc_leaf (B := DyingNext.rt) (P' := PRt rt σ0 m0 fr) (σ := [(19, .load 4 544 8)])
        hpre hS hA hm hpc rfl (by decide) (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl hc
        rfl (nB := 544) rfl rfl rfl rfl rfl ⟨by decide, by decide⟩ hND (fun _ => le_rfl) hM (by simp)
        fun hs' hM' hN => by
      obtain ⟨ht, -⟩ := nodeD_zero hN
      exact ⟨n, h, ⟨hs, hk, hM', UsizeAt.of_eq h1 fun _ _ => hs' _, by rw [gOf_cut rfl]; exact h23⟩,
        hfr, by rw [ht], by rw [ht]⟩
    refine .done _ (.inr ⟨1, _, hB, ?_⟩)
    rw [μ_rt]
    exact block_lt (by decide) blk_pos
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
        (.bin .add .W64 (.var 21) (.lit 1)))] (rd.envAt k g st.data) 22).toNat = h - h % 8 := by
      rw [gOf_some rfl]
      simp only [Sym.eval, envAt_vars]
      rw [sub_toNat (by rw [e21]; omega), e21]
      omega
    have hB := desc_leaf (B := rx 0) (P' := PRx rt σ0 m0 fr 0) (σ := [(19, .load 4 544 8),
        (22, .bin .sub .W64 (.var 24) (.bin .add .W64 (.var 21) (.lit 1)))]) hpre hS hA hm hpc rfl
        (by decide) (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl hc rfl (nB := 552) rfl
        rfl rfl rfl rfl ⟨by decide, le_rfl⟩ hND (by omega) hM (by simp) fun hs' hM' hN =>
      ⟨n, h, ⟨hs, hk, hM', UsizeAt.of_eq h1 fun _ _ => hs' _, by rw [gOf_cut rfl]; exact h23⟩, hfr,
        by rw [g22]; omega, by rw [g22]; omega,
        by rw [g22, show h - h % 8 - 0 = h - (g 21).toNat - 1 by omega]; exact hN⟩
    refine .done _ (.inr ⟨3 + 0, _, by rw [node_rx (by decide), fact_rx rt σ0 m0 fr (by decide)]; exact hB, ?_⟩)
    rw [μ_rx (by decide), μ_rd, g22]
    unfold desc
    omega

end

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext
