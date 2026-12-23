module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Tree
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.DropForms.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormForm2

/-!
# `drop_glue::<[Form]>`: a form's root

At a form with a root (`fo`), its length and height decide (`fo_step`): with entries, the lazy root's
descent to the first leaf (`rd`, `rx 0`, or the root itself a leaf, `rt`); with none, the same descent
(`zd`, `zx 0`) or the root a leaf, whose path the drop's end frees (`z`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero c_lt8 c_and7 sb_not cmp_eq envAt_vars gOf_some gOf_cut
  lookup_none NodeD descend restBlocks_zero frontAt_zero and7_toNat count restBlocks frontEdge freedTo path
  stepAt)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormForm2

set_option Elab.async false

@[expose] public section

sym_walk wFo := run code (jumpTable code) cuts fo.i fo.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- The root's block: a leaf's at height `0`, an internal node's above. -/
theorem root_size {i : Nat} {n : Node} {h : Nat} (hn : ns[i]? = some (some n))
    (hnd : NodeAt m0.dmem h none n) : (n.addr, if h = 0 then 544 else 640) ∈ treeBlocks ns := by
  have hb := root_block hn
  obtain ⟨a, keys, edges⟩ := n
  rw [NodeAt.eq_def] at hnd
  obtain ⟨-, -, -, -, h0, hint⟩ := hnd
  split
  · rename_i hh; simpa [Node.size, h0 hh] using hb
  · rename_i hh
    have hlen := (hint (by omega)).1
    have he : edges ≠ [] := fun he => by rw [he] at hlen; simp at hlen
    simpa [Node.size, he] using hb

omit [Host] in
/-- **The root as a descent's node**, at its height. -/
theorem root_nd {n : Node} {h : Nat} (hnd : NodeAt m0.dmem h none n) :
    NodeD m0.dmem (restBlocks n 0) [] (frontEdge n 0) h n.addr :=
  ⟨n, none, rfl, shapeAt_of_nodeAt n h none hnd, rfl, fun b hb => ⟨by rw [restBlocks_zero]; exact hb,
    List.not_mem_nil⟩⟩

/-- **At a form's root.** -/
theorem fo_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) fo (PFo rt σ0 m0 fs ns) g st) :
    Next k rt S σ0 fs ns m0 1 g st := by
  obtain ⟨i, n, hi, hil, hn, h19, h21, hM⟩ := hA.p
  have hc : Std0 fo = true := by decide
  have hr2 : (fo.regions g)[2]? = some (off (reg m0 .rdi) (24 * i), 24) := by
    rw [Cut.regions_get]; simp [fo, mk, rs0, h21]
  obtain ⟨n', hh, hn', -, h0, h8, h16, hnd⟩ := (root_word hpre hil).resolve_left fun hx => by
    have := hx.1; rw [hn] at this; cases this
  rw [hn] at hn'
  cases hn'
  have hmap := form_mapped h0 h8 h16
  have l8 : (fo.envAt k g st.data).load 2 8 8 = BitVec.ofNat 64 hh :=
    load_slice hpre hS hA hc hil (by decide) hmap hr2 (o := 8) (by decide) h8
  have l16 : (fo.envAt k g st.data).load 2 16 8 = BitVec.ofNat 64 (count n) :=
    load_slice hpre hS hA hc hil (by decide) hmap hr2 (o := 16) (by decide) h16
  have hh64 : hh < 2 ^ 64 := h8.1
  have hc64 : count n < 2 ^ 64 := h16.1
  have h17 := (base0 hA hc).1
  have hblk := root_size hn hnd
  have hND := root_nd hnd
  -- the ghosts a leaf sets, and those it keeps
  have keep : ∀ {σ : List (Nat × Sym)} {j : Nat}, (∀ q ∈ σ, q.1 ≠ j) →
      gOf σ (fo.envAt k g st.data) j = g j := fun h => gOf_cut (lookup_none h)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wFo
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, sb_not, c_zero, c_lt8, c_and7, Bool.not_eq_true',
    Bool.not_eq_false', and_true, Sym.eval, l8, l16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh64,
    Nat.mod_eq_of_lt hc64, decide_eq_true_eq, decide_eq_false_iff_not] at hcd
  all_goals have hM' := memL_leaf hpre hS hA hc hm (lim := [(0, 0, 80)]) (by heavy_decide) (by decide) hM
  all_goals try (exfalso; omega)
  · -- [0] no entry, the root a leaf: the path's climb
    have hh0 : hh = 0 := hcd.1
    have hc0 : count n = 0 := hcd.2
    subst hh0
    have hT := tree_start (g := gOf [] (fo.envAt k g st.data)) (by rw [keep (by simp)]; exact hi) hil hn hnd hM'
    obtain ⟨hfe, -⟩ := (descend (shapeAt_of_nodeAt n 0 none hnd)).1 rfl
    obtain ⟨hs0, hl0⟩ := step0_addr (frontAt_zero n 0 none |>.mpr (shapeAt_of_nodeAt n 0 none hnd))
    refine .done _ (.inr ⟨39, _, at_node rt σ0 m0 fs ns node_z (fact_z rt σ0 m0 fs ns) (next_df (B := z)
      (P' := PZ rt σ0 m0 fs ns) hA hm hpc (σ := []) (p := 2) (lim := [(0, 0, 80)]) (by heavy_decide) rfl
      (by heavy_decide) (fresh_node hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) (by rw [keep (by simp)]; exact h17)
        rfl rfl rfl hblk (by rw [keep (by simp), h19]) (by simp)) (fun q hq => by cases hq)
      ⟨i, n, 0, 0, 0, by simpa [freedTo] using hT, by omega, hl0, by rw [keep (by simp), h19, hs0, hfe]⟩), ?_⟩)
    rw [μ_z, μ_fo]
    exact tree_lt_fo (keep (by simp)) (keep (by simp)) (by omega) (by
      have := climb_lt (endIdx ns (gOf [] (fo.envAt k g st.data) 20).toNat (gOf [] (fo.envAt k g st.data) 19))
        (q := 3) (by decide)
      omega)
  · -- [1] no entry, the descent by 8
    have hh0 : hh ≠ 0 := hcd.2.2.1
    have hc0 : count n = 0 := hcd.2.2.2
    let σ : List (Nat × Sym) := [(29, .load 2 8 8)]
    have hT := tree_start (g := gOf σ (fo.envAt k g st.data)) (by rw [keep (by simp [σ])]; exact hi) hil hn hnd hM'
    have g29 : (gOf σ (fo.envAt k g st.data) 29).toNat = hh := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh64]
    refine .done _ (.inr ⟨31 + 0, _, at_node rt σ0 m0 fs ns (node_zx (by decide)) (fact_zx rt σ0 m0 fs ns
      (by decide)) (next_df (B := zx 0) (P' := PZx rt σ0 m0 fs ns 0) hA hm hpc (σ := σ) (p := 2)
      (lim := [(0, 0, 80)]) (by heavy_decide) rfl (by heavy_decide)
      (fresh_node hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) (by rw [keep (by simp [σ])]; exact h17) rfl rfl
        rfl hblk (by rw [keep (by simp [σ]), h19]) (by simp [hh0])) (fun q hq => by cases hq)
      ⟨i, n, hh, hT, hc0, by rw [g29]; omega, by rw [g29]; omega,
        by rw [g29, Nat.sub_zero, keep (by simp [σ]), h19]; exact hND⟩), ?_⟩)
    rw [μ_zx (by decide), μ_fo]
    exact tree_lt_fo (keep (by simp [σ])) (keep (by simp [σ])) (by omega) (by
      have := desc_lt (x := (gOf σ (fo.envAt k g st.data) 29).toNat - 0) (ph := 8 - 0)
        (by have := (gOf σ (fo.envAt k g st.data) 29).isLt; omega) (by decide)
      omega)
  · -- [3] no entry, the descent a step at a time
    have hh0 : hh % 8 ≠ 0 := hcd.1
    have hc0 : count n = 0 := hcd.2.2
    let σ : List (Nat × Sym) := [(22, .load 2 8 8), (27, .lit 0), (28, .bin .and .W64 (.load 2 8 8) (.lit 7))]
    have hT := tree_start (g := gOf σ (fo.envAt k g st.data)) (by rw [keep (by simp [σ])]; exact hi) hil hn hnd hM'
    have g22 : (gOf σ (fo.envAt k g st.data) 22).toNat = hh := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh64]
    have g27 : (gOf σ (fo.envAt k g st.data) 27).toNat = 0 := by rw [gOf_some rfl]; rfl
    have g28 : (gOf σ (fo.envAt k g st.data) 28).toNat = hh % 8 := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [and7_toNat, l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh64]
    refine .done _ (.inr ⟨30, _, at_node rt σ0 m0 fs ns node_zd (fact_zd rt σ0 m0 fs ns)
      (next_df (B := zd) (P' := PZd rt σ0 m0 fs ns) hA hm hpc (σ := σ) (p := 2) (lim := [(0, 0, 80)])
      (by heavy_decide) rfl (by heavy_decide)
      (fresh_node hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) (by rw [keep (by simp [σ])]; exact h17) rfl rfl
        rfl hblk (by rw [keep (by simp [σ]), h19]) (by simp [show hh ≠ 0 by omega]))
      (fun q hq => by cases hq)
      ⟨i, n, hh, hT, hc0, g22, by rw [g27, g28]; omega, g28,
        by rw [g27, Nat.sub_zero, keep (by simp [σ]), h19]; exact hND⟩), ?_⟩)
    rw [μ_zd, μ_fo]
    exact tree_lt_fo (keep (by simp [σ])) (keep (by simp [σ])) (by omega) (by
      have := desc_lt (x := (gOf σ (fo.envAt k g st.data) 22).toNat - (gOf σ (fo.envAt k g st.data) 27).toNat)
        (ph := 9) (by rw [g22, g27]; omega) (by decide)
      omega)
  · -- [4] entries, the root a leaf: the first leaf
    have hh0 : hh = 0 := hcd.1
    have hc0 : count n ≠ 0 := hcd.2
    subst hh0
    let σ : List (Nat × Sym) := [(23, .load 2 16 8)]
    have hT := tree_start (g := gOf σ (fo.envAt k g st.data)) (by rw [keep (by simp [σ])]; exact hi) hil hn hnd hM'
    have g23 : gOf σ (fo.envAt k g st.data) 23 = BitVec.ofNat 64 (count n - 0) := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [l16, Nat.sub_zero]
    obtain ⟨hfe, -⟩ := (descend (shapeAt_of_nodeAt n 0 none hnd)).1 rfl
    refine .done _ (.inr ⟨17, _, at_node rt σ0 m0 fs ns node_rt (fact_rt rt σ0 m0 fs ns)
      (next_df (B := DropForms.rt) (P' := PRt rt σ0 m0 fs ns) hA hm hpc (σ := σ) (p := 2) (lim := [(0, 0, 80)])
      (by heavy_decide) rfl (by heavy_decide)
      (fresh_node hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) (by rw [keep (by simp [σ])]; exact h17) rfl rfl
        rfl hblk (by rw [keep (by simp [σ]), h19]) (by simp))
      (fun q hq => by cases hq)
      ⟨i, n, 0, hT, ⟨by omega, g23⟩, by rw [hfe, keep (by simp [σ]), h19]⟩), ?_⟩)
    rw [μ_rt, μ_fo]
    exact tree_lt_fo (keep (by simp [σ])) (keep (by simp [σ]))
      (by rw [g23, BitVec.toNat_ofNat]; omega) (by unfold phB; omega)
  · -- [6] entries, the descent by 8
    have hh8 : 8 ≤ hh := Nat.le_of_not_lt hcd.1
    have hh0 : hh % 8 = 0 := hcd.2.1
    have hc0 : count n ≠ 0 := hcd.2.2.2
    let σ : List (Nat × Sym) := [(23, .load 2 16 8), (29, .load 2 8 8)]
    have hT := tree_start (g := gOf σ (fo.envAt k g st.data)) (by rw [keep (by simp [σ])]; exact hi) hil hn hnd hM'
    have g23 : gOf σ (fo.envAt k g st.data) 23 = BitVec.ofNat 64 (count n - 0) := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [l16, Nat.sub_zero]
    have g29 : (gOf σ (fo.envAt k g st.data) 29).toNat = hh := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh64]
    refine .done _ (.inr ⟨9 + 0, _, at_node rt σ0 m0 fs ns (node_rx (by decide)) (fact_rx rt σ0 m0 fs ns
      (by decide)) (next_df (B := rx 0) (P' := PRx rt σ0 m0 fs ns 0) hA hm hpc (σ := σ) (p := 2)
      (lim := [(0, 0, 80)]) (by heavy_decide) rfl (by heavy_decide)
      (fresh_node hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) (by rw [keep (by simp [σ])]; exact h17) rfl rfl
        rfl hblk (by rw [keep (by simp [σ]), h19]) (by simp [show hh ≠ 0 by omega]))
      (fun q hq => by cases hq)
      ⟨i, n, hh, hT, ⟨by omega, g23⟩, by rw [g29]; omega, by rw [g29]; omega,
        by rw [g29, Nat.sub_zero, keep (by simp [σ]), h19]; exact hND⟩), ?_⟩)
    rw [μ_rx (by decide), μ_fo]
    exact tree_lt_fo (keep (by simp [σ])) (keep (by simp [σ]))
      (by rw [g23, BitVec.toNat_ofNat]; omega) (by
        have := desc_lt (x := (gOf σ (fo.envAt k g st.data) 29).toNat - 0) (ph := 8 - 0)
          (by have := (gOf σ (fo.envAt k g st.data) 29).isLt; omega) (by decide)
        omega)
  · -- [7] entries, the descent a step at a time
    have hh0 : hh % 8 ≠ 0 := hcd.1
    have hc0 : count n ≠ 0 := hcd.2.2
    let σ : List (Nat × Sym) := [(22, .load 2 8 8), (23, .load 2 16 8), (27, .lit 0),
      (28, .bin .and .W64 (.load 2 8 8) (.lit 7))]
    have hT := tree_start (g := gOf σ (fo.envAt k g st.data)) (by rw [keep (by simp [σ])]; exact hi) hil hn hnd hM'
    have g22 : (gOf σ (fo.envAt k g st.data) 22).toNat = hh := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh64]
    have g23 : gOf σ (fo.envAt k g st.data) 23 = BitVec.ofNat 64 (count n - 0) := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [l16, Nat.sub_zero]
    have g27 : (gOf σ (fo.envAt k g st.data) 27).toNat = 0 := by rw [gOf_some rfl]; rfl
    have g28 : (gOf σ (fo.envAt k g st.data) 28).toNat = hh % 8 := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [and7_toNat, l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh64]
    refine .done _ (.inr ⟨8, _, at_node rt σ0 m0 fs ns node_rd (fact_rd rt σ0 m0 fs ns)
      (next_df (B := rd) (P' := PRd rt σ0 m0 fs ns) hA hm hpc (σ := σ) (p := 2) (lim := [(0, 0, 80)])
      (by heavy_decide) rfl (by heavy_decide)
      (fresh_node hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) (by rw [keep (by simp [σ])]; exact h17) rfl rfl
        rfl hblk (by rw [keep (by simp [σ]), h19]) (by simp [show hh ≠ 0 by omega]))
      (fun q hq => by cases hq)
      ⟨i, n, hh, hT, ⟨by omega, g23⟩, g22, by rw [g27, g28]; omega, g28,
        by rw [g27, Nat.sub_zero, keep (by simp [σ]), h19]; exact hND⟩), ?_⟩)
    rw [μ_rd, μ_fo]
    exact tree_lt_fo (keep (by simp [σ])) (keep (by simp [σ]))
      (by rw [g23, BitVec.toNat_ofNat]; omega) (by
        have := desc_lt (x := (gOf σ (fo.envAt k g st.data) 22).toNat - (gOf σ (fo.envAt k g st.data) 27).toNat)
          (ph := 9) (by rw [g22, g27]; omega) (by decide)
        omega)

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
