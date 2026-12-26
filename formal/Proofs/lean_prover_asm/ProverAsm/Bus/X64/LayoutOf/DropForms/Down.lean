module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Hand
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Desc
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.DropForms.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormForm2

/-!
# `drop_glue::<[Form]>`: the descent to the next leaf edge

From the edge after the entry, down the first edges to a leaf: a step at a time while the steps
done (ghost 27) are below the height's low three bits (`nr_step`), then by 8 (`nx0_step` the edge
word's node, `nx_mid` a step of `desc_step`, `nx7_step` the last load of 8). At the leaf, the
entry's key in its node (`to_kn`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Step stepAt count frontEdge restBlocks Live NodeD SlotD
  nodeD_succ nodeD_zero slot_next slot_node split_len gOf_some gOf_cut envAt_vars add_one add_eq mul_eq
  add_neg8 sub_toNat cond_succ cond_sub8 cond_lt8 lookup_none not_dec_true not_dec_false)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormForm2

set_option Elab.async false

@[expose] public section

sym_walk wNr := run code (jumpTable code) cuts nr.i nr.S
sym_walk wNx0 := run code (jumpTable code) cuts (nx 0).i (nx 0).S
sym_walk wNx1 := run code (jumpTable code) cuts (nx 1).i (nx 1).S
sym_walk wNx2 := run code (jumpTable code) cuts (nx 2).i (nx 2).S
sym_walk wNx3 := run code (jumpTable code) cuts (nx 3).i (nx 3).S
sym_walk wNx4 := run code (jumpTable code) cuts (nx 4).i (nx 4).S
sym_walk wNx5 := run code (jumpTable code) cuts (nx 5).i (nx 5).S
sym_walk wNx6 := run code (jumpTable code) cuts (nx 6).i (nx 6).S
sym_walk wNx7 := run code (jumpTable code) cuts (nx 7).i (nx 7).S

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {fs : List FormRs}
  {ns : List (Option Node)} {i : Nat} {n : Node} {h kk : Nat} {pre : List Step} {s : Step}
  {post : List Step}

/-- `BaseN` across a step that moves the memory, its ghosts 20 and 22 to 25 kept. -/
theorem baseN_step {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hB : BaseN rt σ0 m0 fs ns i n h kk pre s post g d)
    (hM : ∀ L, MemL rt σ0 m0 ns L d → MemL rt σ0 m0 ns L d')
    (hg : ∀ j, j = 20 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 → g' j = g j) :
    BaseN rt σ0 m0 fs ns i n h kk pre s post g' d' := by
  obtain ⟨hT, ⟨hk, h23⟩, hsp, hne, h25, h22, h24⟩ := hB
  exact ⟨hT.step (hg 20 (by omega)) hM, ⟨hk, by rw [hg 23 (by omega)]; exact h23⟩, hsp, hne,
    by rw [hg 25 (by omega)]; exact h25, by rw [hg 22 (by omega)]; exact h22,
    by rw [hg 24 (by omega)]; exact h24⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **An edge word's node**, loaded at a cut whose region 2 is the word (8 bytes). -/
theorem slot_load {i : Nat} {n : Node} {h kk : Nat} {pre : List Step} {s : Step} {post : List Step}
    (hB : BaseN rt σ0 m0 fs ns i n h kk pre s post g st.data) {tgt : BitVec 64 × Nat} {r : Nat}
    (hSD : SlotD m0.dmem (restBlocks n kk) (pre.map Step.blk) tgt (r + 1) (g 26))
    (h2 : (A.regions g)[2]? = some (g 26, 8)) :
    ∃ c : Node, (A.envAt k g st.data).load 2 0 8 = c.addr ∧
      NodeD m0.dmem (restBlocks n kk) (pre.map Step.blk) tgt r c.addr := by
  obtain ⟨c, hcu, hND, b, hbL, o, ho, hba⟩ := slot_node hSD
  obtain ⟨L, hM, hL⟩ := hB.1.live
  refine ⟨c, ?_, hND⟩
  rw [load_in (o' := o) (o := 0) hM (hL _ hbL) (by rw [h2, hba]) (by omega)
    (by rw [Nat.add_zero, off, ← hba]; exact hcu), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `BaseN`'s entry's node, a block of 640 bytes. -/
theorem baseN_facts (hpre : DropFormsPre rt S σ0 fs ns m0) {i : Nat} {n : Node} {h kk : Nat}
    {pre : List Step} {s : Step} {post : List Step} {d : MachineData}
    (hB : BaseN rt σ0 m0 fs ns i n h kk pre s post g d) :
    (g 24).toNat = s.idx ∧ (g 22).toNat = pre.length ∧ count n < 2 ^ 64 ∧ kk < count n ∧ s.idx < 11 := by
  obtain ⟨hT, ⟨hk, -⟩, hsp, hne, -, h22, h24⟩ := hB
  obtain ⟨-, -, -, hlt, hlen11, -⟩ := slot_start hpre hT hk hsp hne
  have hl := split_len hsp
  have hlen := (path_facts hpre hT).2.2.2.1
  refine ⟨by rw [h24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
    by rw [h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], count_lt hpre hT, hk, by omega⟩

/-- **The key's ghosts at the edge into `kn`**: `3 ·` the entry's index (31) and its key's base (30). -/
theorem kn_ghosts {σ : List (Nat × Sym)} (h31 : σ.lookup 31 =
      some (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 24) (.lit 2))))
    (h30 : σ.lookup 30 = some (keyNext (.var 25) (.var 24))) (h24 : (g 24).toNat < 2 ^ 60) :
    (gOf σ (A.envAt k g st.data) 31).toNat = 3 * (g 24).toNat ∧
      gOf σ (A.envAt k g st.data) 30 = off (g 25) (8 + 24 * (g 24).toNat) := by
  refine ⟨?_, by rw [gOf_some h30]; exact keyNext_eval rfl rfl⟩
  rw [gOf_some h31]
  show (BinOp.apply .add .W64 (g 24) (BinOp.apply .mul .W64 (g 24) (BitVec.ofNat 64 2))).toNat = _
  rw [add_eq, mul_eq, three_of, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The descent a step at a time**: another step, the entry's key at the leaf, or the loop by 8. -/
theorem nr_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) nr (PNr rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 21 g st := by
  obtain ⟨i, n, h, kk, pre, s, post, hBN, h2728, h28, hSD⟩ := hA.p
  have hc : Std0 nr = true := by decide
  obtain ⟨h24n, h22n, -, -, hidx⟩ := baseN_facts hpre hBN
  have h28le : (g 28).toNat ≤ (g 22).toNat := by rw [h28]; exact Nat.mod_le _ _
  rw [show (g 22).toNat - (g 27).toNat = ((g 22).toNat - (g 27).toNat - 1) + 1 by omega] at hSD
  have h2 : (nr.regions g)[2]? = some (g 26, 8) := by rw [Cut.regions_get]; rfl
  obtain ⟨c, hc0, hND⟩ := slot_load (A := nr) (k := k) hBN hSD h2
  have hcs := cond_succ (nr.envAt k g st.data) (by simp only [envAt_vars]; have := (g 28).isLt; omega)
  have c8 := cond_lt8 (nr.envAt k g st.data) 22
  simp only [envAt_vars] at hcs c8
  obtain ⟨L, hM, hL⟩ := hBN.1.live
  have hmem : ∀ {Sy : SState} {st' : MachineState}, Match (nr.envAt k g st.data) Sy st'.data →
      writesWithin Sy [] = true → ∀ L', MemL rt σ0 m0 ns L' st.data → MemL rt σ0 m0 ns L' st'.data :=
    fun hm hww _ hL' => memL_leaf hpre hS hA hc hm hww (by decide) hL'
  have hnext : ∀ (σ : List (Nat × Sym)), σ.lookup 26 = some (.bin .add .W64 (.load 2 0 8) (.lit 544)) →
      gOf σ (nr.envAt k g st.data) 26 = c.addr + BitVec.ofNat 64 544 := fun σ hσ => by
    rw [gOf_some hσ]; simp only [Sym.eval]; rw [hc0, add_eq]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wNr ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    trivial⟩
  · -- another step
    have hne1 : (g 28).toNat ≠ (g 27).toNat + 1 := by
      have : (!(SBool.cmp .eq .W64 (.var 28) (.bin .add .W64 (.var 27) (.lit 1))).eval
        (nr.envAt k g st.data)) = true := hcd.1
      rw [hcs] at this; exact not_dec_true this
    rw [show (g 22).toNat - (g 27).toNat - 1 = ((g 22).toNat - (g 27).toNat - 2) + 1 by omega] at hND
    have hSD' := slot_next hND
    have hLc := (nodeD_succ hND).1
    let σ : List (Nat × Sym) := [(26, .bin .add .W64 (.load 2 0 8) (.lit 544)),
      (27, .bin .add .W64 (.var 27) (.lit 1))]
    have e27 : (gOf σ (nr.envAt k g st.data) 27).toNat = (g 27).toNat + 1 := by
      rw [gOf_some rfl]; exact add_one (x := g 27) (by have := (g 28).isLt; omega)
    have hB := next_df (B := nr) (P' := PNr rt σ0 m0 fs ns) (σ := σ) (p := 2) (lim := []) hA hm hpc
      (by heavy_decide) rfl (by heavy_decide)
      (fresh_in hpre hS (memL_leaf hpre hS hA hc hm (lim := []) (by heavy_decide) (by decide) hM) (by rw [gOf_cut rfl]; exact (base0 hA hc).1)
        rfl rfl rfl (hL _ hLc) (o := 544) (hnext _ rfl) ⟨by decide, by simp⟩)
      (fun q hq => by cases hq)
      ⟨i, n, h, kk, pre, s, post, baseN_step hBN (hmem hm (by heavy_decide)) fun j hj => by
          rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact gOf_cut rfl,
        by rw [e27, gOf_cut rfl]; omega, by rw [gOf_cut rfl, gOf_cut rfl]; exact h28,
        by rw [hnext _ rfl, e27, gOf_cut rfl,
          show (g 22).toNat - ((g 27).toNat + 1) = (g 22).toNat - (g 27).toNat - 2 + 1 by omega]
           exact hSD'⟩
    refine .done _ (.inr ⟨21, _, at_node rt σ0 m0 fs ns node_nr (fact_nr rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_nr, μ_nr, e27, gOf_cut (j := 22) rfl, gOf_cut (j := 23) rfl]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold desc; omega)
  · -- the leaf: the entry's key in its node
    have h8 : (g 22).toNat < 8 := by
      have : (SBool.cmp .ult .W64 (.var 22) (.lit 8)).eval (nr.envAt k g st.data) = true := hcd.1
      rw [c8] at this; exact of_decide_eq_true this
    have heq : (g 28).toNat = (g 27).toNat + 1 := by
      have : (!(SBool.cmp .eq .W64 (.var 28) (.bin .add .W64 (.var 27) (.lit 1))).eval
        (nr.envAt k g st.data)) = false := hcd.2.1
      rw [hcs] at this; exact not_dec_false this
    rw [show (g 22).toNat - (g 27).toNat - 1 = 0 by rw [Nat.mod_eq_of_lt h8] at h28; omega] at hND
    let σ : List (Nat × Sym) := [(19, .load 2 0 8),
      (31, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 24) (.lit 2))), (30, keyNext (.var 25) (.var 24))]
    obtain ⟨e31, e30⟩ := kn_ghosts (A := nr) (k := k) (st := st) (σ := σ) rfl rfl (by rw [h24n]; omega)
    have hB := to_kn (σ := σ) hpre hS hA hc hm hpc (by heavy_decide) (by heavy_decide) (by heavy_decide)
      hBN (by rw [gOf_some rfl, show (Sym.load 2 0 8).eval (nr.envAt k g st.data) = c.addr from hc0]; exact hND) (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl)
      (gOf_cut rfl) e31 e30
    refine .done _ (.inr ⟨5, _, at_node rt σ0 m0 fs ns node_kn (fact_kn rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_kn, μ_nr, gOf_cut (j := 23) rfl]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold phB; omega)
  · -- the loop by 8
    have h8 : 8 ≤ (g 22).toNat := by
      have : (SBool.cmp .ult .W64 (.var 22) (.lit 8)).eval (nr.envAt k g st.data) = false := hcd.1
      rw [c8] at this; exact Nat.le_of_not_lt (of_decide_eq_false this)
    have heq : (g 28).toNat = (g 27).toNat + 1 := by
      have : (!(SBool.cmp .eq .W64 (.var 28) (.bin .add .W64 (.var 27) (.lit 1))).eval
        (nr.envAt k g st.data)) = false := hcd.2.1
      rw [hcs] at this; exact not_dec_false this
    have hr8 : 8 ≤ (g 22).toNat - (g 27).toNat - 1 := by omega
    rw [show (g 22).toNat - (g 27).toNat - 1 = ((g 22).toNat - (g 27).toNat - 2) + 1 by omega] at hND
    have hSD' := slot_next hND
    have hLc := (nodeD_succ hND).1
    let σ : List (Nat × Sym) := [(26, .bin .add .W64 (.load 2 0 8) (.lit 544)),
      (29, .bin .sub .W64 (.var 22) (.bin .add .W64 (.var 27) (.lit 1)))]
    have e29 : (gOf σ (nr.envAt k g st.data) 29).toNat = (g 22).toNat - (g 27).toNat - 1 := by
      rw [gOf_some rfl]
      show (BinOp.apply .sub .W64 (g 22) (BinOp.apply .add .W64 (g 27) (BitVec.ofNat 64 1))).toNat = _
      rw [sub_toNat (by rw [add_one (by have := (g 28).isLt; omega)]; omega),
        add_one (by have := (g 28).isLt; omega)]
      omega
    have hB := next_df (B := nx 0) (P' := PNx rt σ0 m0 fs ns 0) (σ := σ) (p := 2) (lim := []) hA hm hpc
      (by heavy_decide) rfl (by heavy_decide)
      (fresh_in hpre hS (memL_leaf hpre hS hA hc hm (lim := []) (by heavy_decide) (by decide) hM) (by rw [gOf_cut rfl]; exact (base0 hA hc).1)
        rfl rfl rfl (hL _ hLc) (o := 544) (hnext _ rfl) ⟨by decide, by simp⟩)
      (fun q hq => by cases hq)
      ⟨i, n, h, kk, pre, s, post, baseN_step hBN (hmem hm (by heavy_decide)) fun j hj => by
          rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact gOf_cut rfl,
        by rw [e29]; omega, by rw [e29]; omega,
        by simp only [↓reduceIte]; rw [hnext _ rfl, e29,
          show (g 22).toNat - (g 27).toNat - 1 = (g 22).toNat - (g 27).toNat - 2 + 1 by omega]
           exact hSD'⟩
    refine .done _ (.inr ⟨22 + 0, _, at_node rt σ0 m0 fs ns (node_nx (by decide))
      (fact_nx rt σ0 m0 fs ns (by decide)) hB, ?_⟩)
    rw [μ_nx (by decide), μ_nr, e29, gOf_cut (j := 23) rfl]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold desc; omega)

/-- **The loop by 8's first load**: the edge word's node. -/
theorem nx0_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (nx 0) (PNx rt σ0 m0 fs ns 0) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (22 + 0) g st := by
  obtain ⟨i, n, h, kk, pre, s, post, hBN, h8d, h8le, hSD⟩ := hA.p
  obtain ⟨L, hM, hL⟩ := hBN.1.live
  simp only [↓reduceIte] at hSD
  have hc : Std0 (nx 0) = true := by decide
  rw [show (g 29).toNat = ((g 29).toNat - 1) + 1 by omega] at hSD
  have h2 : ((nx 0).regions g)[2]? = some (g 26, 8) := by rw [Cut.regions_get]; rfl
  obtain ⟨c, hc0, hND⟩ := slot_load (A := nx 0) (k := k) hBN hSD h2
  rw [show (g 29).toNat - 1 = ((g 29).toNat - 2) + 1 by omega] at hND
  have hLc := (nodeD_succ hND).1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wNx0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have g19 : gOf [(19, .load 2 0 8)] ((nx 0).envAt k g st.data) 19 = c.addr := by
    rw [gOf_some rfl]; exact hc0
  have hB := next_df (B := nx 1) (P' := PNx rt σ0 m0 fs ns 1) (σ := [(19, .load 2 0 8)]) (p := 2) (lim := [])
    hA hm hpc (by heavy_decide) rfl (by heavy_decide)
    (fresh_node hpre hS (memL_leaf hpre hS hA hc hm (lim := []) (by heavy_decide) (by decide) hM) (by rw [gOf_cut rfl]; exact (base0 hA hc).1)
      rfl rfl rfl (hL _ hLc) g19 ⟨by decide, by simp⟩)
    (fun q hq => by cases hq)
    ⟨i, n, h, kk, pre, s, post, baseN_step hBN (fun _ hL' => memL_leaf hpre hS hA hc hm (lim := [])
        (by heavy_decide) (by decide) hL') fun j hj => by
        rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact gOf_cut rfl,
      by rw [gOf_cut rfl]; exact h8d, by rw [gOf_cut rfl]; exact h8le,
      by simp only [Nat.one_ne_zero, ↓reduceIte]; rw [g19, gOf_cut rfl,
        show (g 29).toNat - 1 = (g 29).toNat - 2 + 1 by omega]; exact hND⟩
  refine .done _ (.inr ⟨22 + 1, _, at_node rt σ0 m0 fs ns (node_nx (by decide))
    (fact_nx rt σ0 m0 fs ns (by decide)) hB, ?_⟩)
  rw [μ_nx (by decide), μ_nx (by decide), gOf_cut (j := 29) rfl, gOf_cut (j := 23) rfl]
  exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold desc; omega)

/-- **A load of the loop by 8 before the last.** -/
theorem nx_mid (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S) {j : Nat}
    (hj : 1 ≤ j ∧ j < 7) {Sy : SState}
    (hw : run code (jumpTable code) cuts (nx j).i (nx j).S = some [⟨[], Sy, .at (nx (j + 1)).i⟩])
    (hok : edgeOk2 [(19, .load 2 544 8)] (nx j) (nx (j + 1)) 2 Sy [] = true)
    (hcov : ((nx j).dirty ++ []).all (covered [(19, .load 2 544 8)] [] (nx j) (nx (j + 1))) = true)
    (hww : writesWithin Sy [] = true)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (nx j) (PNx rt σ0 m0 fs ns j) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (22 + j) g st := by
  obtain ⟨i, n, h, kk, pre, s, post, hBN, h8d, h8le, hND⟩ := hA.p
  simp only [show j ≠ 0 by omega, ↓reduceIte] at hND
  rw [show (g 29).toNat - j = ((g 29).toNat - j - 1) + 1 by omega] at hND
  obtain ⟨L, hM, hL⟩ := hBN.1.live
  have hc : Std0 (nx j) = true := by
    obtain ⟨h1, h2⟩ := hj
    match j, h1, h2 with
    | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ => decide
  refine Eventually.mono (desc_step (P' := PNx rt σ0 m0 fs ns (j + 1)) hp hpre hS hA hc hw hok hcov hww
    (by rw [Cut.regions_get]; simp [nx, mk, rs0, show j ≠ 0 by omega]) (nB := 552)
    (by simp [nx, mk, rs0]) (by simp [nx, mk]) (by simp [nx, mk]) rfl rfl ⟨by decide, le_rfl⟩ hND (by omega)
    hM hL fun g' d' hM' hg hN => ?_) fun st' hst => ?_
  · have e29 := hg 29 (by decide)
    refine ⟨i, n, h, kk, pre, s, post, baseN_step hBN hM' fun j hj => hg j (by omega), e29 ▸ h8d,
      e29 ▸ h8le, ?_⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [e29, show (g 29).toNat - (j + 1) = (g 29).toNat - j - 1 by omega]
    exact hN
  · obtain ⟨g', hA', hg⟩ := hst
    refine .inr ⟨22 + (j + 1), g', at_node rt σ0 m0 fs ns (node_nx (by omega)) (fact_nx rt σ0 m0 fs ns (by omega))
      hA', ?_⟩
    rw [μ_nx (by omega), μ_nx (by omega), hg 29 (by decide), hg 23 (by decide)]
    exact inTree_lt (hg 4 (by decide)) (hg 20 (by decide)) (by unfold desc; omega)

theorem nx1_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (nx 1) (PNx rt σ0 m0 fs ns 1) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (22 + 1) g st :=
  nx_mid hp hpre hS (by decide) wNx1 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem nx2_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (nx 2) (PNx rt σ0 m0 fs ns 2) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (22 + 2) g st :=
  nx_mid hp hpre hS (by decide) wNx2 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem nx3_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (nx 3) (PNx rt σ0 m0 fs ns 3) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (22 + 3) g st :=
  nx_mid hp hpre hS (by decide) wNx3 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem nx4_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (nx 4) (PNx rt σ0 m0 fs ns 4) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (22 + 4) g st :=
  nx_mid hp hpre hS (by decide) wNx4 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem nx5_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (nx 5) (PNx rt σ0 m0 fs ns 5) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (22 + 5) g st :=
  nx_mid hp hpre hS (by decide) wNx5 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

theorem nx6_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (nx 6) (PNx rt σ0 m0 fs ns 6) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (22 + 6) g st :=
  nx_mid hp hpre hS (by decide) wNx6 (by heavy_decide) (by heavy_decide) (by heavy_decide) hA

/-- **The loop by 8's last load**: 8 more steps from the next edge word, or the leaf. -/
theorem nx7_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (nx 7) (PNx rt σ0 m0 fs ns 7) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 (22 + 7) g st := by
  obtain ⟨i, n, h, kk, pre, s, post, hBN, h8d, h8le, hND⟩ := hA.p
  simp only [show (7 : Nat) ≠ 0 by decide, ↓reduceIte] at hND
  have hc : Std0 (nx 7) = true := by decide
  obtain ⟨h24n, -, -, -, hidx⟩ := baseN_facts hpre hBN
  rw [show (g 29).toNat - 7 = ((g 29).toNat - 8) + 1 by omega] at hND
  obtain ⟨hLv, a', h544, hND', -⟩ := nodeD_succ hND
  obtain ⟨L, hM, hL⟩ := hBN.1.live
  have h2 : ((nx 7).regions g)[2]? = some ((g 19, 640).1, 552) := by rw [Cut.regions_get]; rfl
  have hc0 : ((nx 7).envAt k g st.data).load 2 544 8 = a' :=
    (load_tree hM (hL _ hLv) h2 (by simp) h544).trans (by simp)
  have hcs := cond_sub8 ((nx 7).envAt k g st.data) (by simp only [envAt_vars]; omega)
  simp only [envAt_vars] at hcs
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wNx7 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- 8 more steps
    have hne8 : (g 29).toNat - 8 ≠ 0 := by
      have : (!(SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) (.var 29)) (.lit 0)).eval
        ((nx 7).envAt k g st.data)) = true := hcd.1
      rw [hcs] at this; exact not_dec_true this
    rw [show (g 29).toNat - 8 = ((g 29).toNat - 9) + 1 by omega] at hND'
    have hSD' := slot_next hND'
    have hLa := (nodeD_succ hND').1
    let σ : List (Nat × Sym) := [(26, .bin .add .W64 (.load 2 544 8) (.lit 544)),
      (29, .bin .add .W64 (.lit 18446744073709551608) (.var 29))]
    have g26 : gOf σ ((nx 7).envAt k g st.data) 26 = a' + BitVec.ofNat 64 544 := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [hc0, add_eq]
    have g29 : (gOf σ ((nx 7).envAt k g st.data) 29).toNat = (g 29).toNat - 8 := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; exact add_neg8 h8le
    have hB := next_df (B := nx 0) (P' := PNx rt σ0 m0 fs ns 0) (σ := σ) (p := 2) (lim := [])
      hA hm hpc (by heavy_decide) rfl (by heavy_decide)
      (fresh_in hpre hS (memL_leaf hpre hS hA hc hm (lim := []) (by heavy_decide) (by decide) hM) (by rw [gOf_cut rfl]; exact (base0 hA hc).1)
        rfl rfl rfl (hL _ hLa) (o := 544) g26 ⟨by decide, by simp⟩)
      (fun q hq => by cases hq)
      ⟨i, n, h, kk, pre, s, post, baseN_step hBN (fun _ hL' => memL_leaf hpre hS hA hc hm (lim := [])
          (by heavy_decide) (by decide) hL') fun j hj => by
          rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact gOf_cut rfl,
        by rw [g29]; omega, by rw [g29]; omega,
        by simp only [↓reduceIte]; rw [g26, g29, show (g 29).toNat - 8 = (g 29).toNat - 9 + 1 by omega]
           exact hSD'⟩
    refine .done _ (.inr ⟨22 + 0, _, at_node rt σ0 m0 fs ns (node_nx (by decide))
      (fact_nx rt σ0 m0 fs ns (by decide)) hB, ?_⟩)
    rw [μ_nx (by decide), μ_nx (by decide), g29, gOf_cut (j := 23) rfl]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold desc; omega)
  · -- the leaf: the entry's key in its node
    have he8 : (g 29).toNat - 8 = 0 := by
      have : (!(SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) (.var 29)) (.lit 0)).eval
        ((nx 7).envAt k g st.data)) = false := hcd.1
      rw [hcs] at this; exact not_dec_false this
    rw [he8] at hND'
    let σ : List (Nat × Sym) := [(19, .load 2 544 8),
      (31, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 24) (.lit 2))), (30, keyNext (.var 25) (.var 24))]
    obtain ⟨e31, e30⟩ := kn_ghosts (A := nx 7) (k := k) (st := st) (σ := σ) rfl rfl (by rw [h24n]; omega)
    have hB := to_kn (σ := σ) hpre hS hA hc hm hpc (by heavy_decide) (by heavy_decide) (by heavy_decide)
      hBN (by rw [gOf_some rfl, show (Sym.load 2 544 8).eval ((nx 7).envAt k g st.data) = a' from hc0]; exact hND') (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl)
      (gOf_cut rfl) e31 e30
    refine .done _ (.inr ⟨5, _, at_node rt σ0 m0 fs ns node_kn (fact_kn rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_kn, μ_nx (by decide), gOf_cut (j := 23) rfl]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold phB; omega)

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
