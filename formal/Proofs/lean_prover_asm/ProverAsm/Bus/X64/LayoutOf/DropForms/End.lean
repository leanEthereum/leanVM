module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Path
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.LayoutOf.DropForms.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormForm2

/-!
# `drop_glue::<[Form]>`: the climb that frees the front's path, with no entry left

At the path's `j`th node (`z`, after `free` of the one below, `za`), its `parent` word decides
(`parent_word`): below the root, `free` it (`zl_step`) and go up; at the root, `free` it (`zc_step`),
and the tree is gone: the next form (`zr`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero sb_not envAt_vars gOf_some gOf_cut gOf_ptr Live HeadAt chain_get
  stepAt_eq path_size stepAt freedTo path count restBlocks pathBlocks_eq Step)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormForm2

set_option Elab.async false

@[expose] public section

sym_walk wZ := run code (jumpTable code) cuts z.i z.S
sym_walk wZa := run code (jumpTable code) cuts za.i za.S
sym_walk wZl := run code (jumpTable code) cuts zl.i zl.S
sym_walk wZc := run code (jumpTable code) cuts zc.i zc.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The `parent` word** of the path's `a`th node, live, region 2 at the cut: the next node's
address, nonzero, below the root; `0` at the root. -/
theorem parent_word (hpre : DropFormsPre rt S σ0 fs ns m0) {A : Cut2} {i : Nat} {n : Node} {h kk j : Nat}
    {C : List (BitVec 64 × Nat)} {g' : Nat → BitVec 64} {d : MachineData}
    (hT : TreeAt rt σ0 m0 fs ns i n h kk j C g' d) {a : Nat} (ha : a < (path n kk).length)
    {L : List (BitVec 64 × Nat)} (hM : MemL rt σ0 m0 ns L st.data)
    (hL : (stepAt n kk a).blk ∈ L) (hr : (A.regions g)[2]? = some ((stepAt n kk a).addr, 544)) :
    (a + 1 < (path n kk).length → (A.envAt k g st.data).load 2 0 8 = (stepAt n kk (a + 1)).addr ∧
        (stepAt n kk (a + 1)).addr.toNat ≠ 0) ∧
      (¬a + 1 < (path n kk).length → (A.envAt k g st.data).load 2 0 8 = 0) := by
  obtain ⟨hin, -, -, -, hc, -⟩ := path_facts hpre hT
  obtain ⟨hhead, -, -⟩ := chain_get hc a ha
  have hsz : 8 ≤ (stepAt n kk a).blk.2 := by
    have := path_size n kk (stepAt n kk a) (by rw [stepAt_eq ha]; exact List.getElem_mem ha)
    simp only [Step.blk]; omega
  have hr' : (A.regions g)[2]? = some ((stepAt n kk a).blk.1, 544) := hr
  have hoff : ∀ v, UsizeAt m0.dmem (stepAt n kk a).addr v → UsizeAt m0.dmem (off (stepAt n kk a).blk.1 0) v :=
    fun v hv => by simpa [off, Step.blk] using hv
  rw [← stepAt_eq ha] at hhead
  refine ⟨fun hj1 => ?_, fun hj1 => ?_⟩
  · simp only [hj1, ↓reduceDIte, ← stepAt_eq hj1] at hhead
    refine ⟨(load_tree (c := A) (k := k) hM hL hr' (o := 0) hsz (hoff _ hhead.2.2.1)).trans (by simp), ?_⟩
    have hb := hin (stepAt n kk (a + 1)) (by rw [stepAt_eq hj1]; exact List.getElem_mem hj1)
    exact (tree_facts hpre ((rest_tree hT.2.2.1 kk).subset hb)).2.2.2.1
  · simp only [hj1, ↓reduceDIte] at hhead
    exact (load_tree (c := A) (k := k) hM hL hr' (o := 0) hsz (hoff _ hhead.2.2)).trans (by simp)

/-- **The path's `j`th node**: below the root, the climb's `free` of it (`zl`); at the root, the
root's (`zc`). -/
theorem z_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) z (PZ rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 39 g st := by
  obtain ⟨i, n, h, kk, j, hT, hck, hj, h19⟩ := hA.p
  have hc : Std0 z = true := by decide
  obtain ⟨hx, hxF, hfj⟩ := freed_split hpre hT hj
  obtain ⟨L, hM, hL⟩ := hT.live
  have hLx := hL _ ⟨hx, hxF⟩
  have hr : (z.regions g)[2]? = some ((stepAt n kk j).addr, 544) := by
    rw [Cut.regions_get]; simp [z, mk, rs0, h19]
  obtain ⟨hpa, hpr⟩ := parent_word (A := z) (k := k) (st := st) hpre hT hj hM hLx hr
  have hlen := (path_facts hpre hT).2.2.2.1
  have hidx := endIdx_step hpre hT hck hj
  rw [← hT.1] at hidx
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZ ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, c_zero, and_true, Sym.eval] at hcd
  · -- the root
    have hj1 : ¬j + 1 < (path n kk).length := fun hj1 => by
      have := (hpa hj1).2
      simp only [(hpa hj1).1] at hcd
      exact this (of_decide_eq_true hcd)
    refine .done _ (.inr ⟨2, _, at_node rt σ0 m0 fs ns node_zc (fact_zc rt σ0 m0 fs ns)
      (next_df (B := zc) (P' := PZc rt σ0 m0 fs ns) hA hm hpc (σ := [(19, .ptr 2 0)]) (p := 2) (lim := [])
        (by heavy_decide) rfl (by heavy_decide) (fresh2_none (by decide)) (fun q hq => by cases hq)
        ⟨i, n, h, kk, j, hT.step (gOf_cut rfl) fun _ h => memL_leaf hpre hS hA hc hm (lim := [])
          (by heavy_decide) (by decide) h, hck, by omega, gOf_ptr rfl hr⟩), ?_⟩)
    rw [μ_zc, μ_z]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold phB; omega)
  · -- below the root
    have hj1 : j + 1 < (path n kk).length := Classical.byContradiction fun hj1 => by
      simp only [hpr hj1] at hcd
      exact of_decide_eq_false hcd rfl
    have hy := (path_facts hpre hT).1 (stepAt n kk (j + 1)) (by rw [stepAt_eq hj1]; exact List.getElem_mem hj1)
    have hsz := path_size n kk (stepAt n kk (j + 1)) (by rw [stepAt_eq hj1]; exact List.getElem_mem hj1)
    have hyF : (stepAt n kk (j + 1)).blk ∉ freedTo n kk j := fun h' =>
      (freed_split hpre hT hj1).2.1 (by rw [hfj]; exact List.mem_append_left _ h')
    have g25 : gOf [(19, .ptr 2 0), (25, .load 2 0 8)] (z.envAt k g st.data) 25 =
        (stepAt n kk (j + 1)).addr := by
      rw [gOf_some rfl]; exact (hpa hj1).1
    refine .done _ (.inr ⟨40, _, at_node rt σ0 m0 fs ns node_zl (fact_zl rt σ0 m0 fs ns)
      (next_df (B := zl) (P' := PZl rt σ0 m0 fs ns) hA hm hpc (σ := [(19, .ptr 2 0), (25, .load 2 0 8)]) (p := 2)
        (lim := []) (by heavy_decide) rfl (by heavy_decide)
        (fresh_node hpre hS (memL_leaf hpre hS hA hc hm (lim := []) (by heavy_decide) (by decide) hM) (by rw [gOf_cut rfl]; exact (base0 hA hc).1)
          rfl rfl rfl (hL _ ⟨hy, hyF⟩) g25 ⟨by decide, by simpa [Step.blk] using hsz⟩)
        (fun q hq => by cases hq)
        ⟨i, n, h, kk, j, hT.step (gOf_cut rfl) fun _ h => memL_leaf hpre hS hA hc hm (lim := [])
          (by heavy_decide) (by decide) h, hck, hj1, gOf_ptr rfl hr, g25⟩), ?_⟩)
    rw [μ_zl, μ_z]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by
      rw [gOf_ptr (j := 19) rfl hr, gOf_cut (j := 20) rfl, h19, hidx]; omega)

/-- **After a path node's `free`**, at its parent: below the root, free it (`zl`); at the root, the
root's `free` (`zc`). -/
theorem za_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) za (PZa rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 41 g st := by
  obtain ⟨i, n, h, kk, j, hT, hck, hj1, h25⟩ := hA.p
  have hc : Std0 za = true := by decide
  obtain ⟨hx, hxF, hfj⟩ := freed_split hpre hT hj1
  obtain ⟨L, hM, hL⟩ := hT.live
  have hLx := hL _ ⟨hx, hxF⟩
  have hr : (za.regions g)[2]? = some ((stepAt n kk (j + 1)).addr, 544) := by
    rw [Cut.regions_get]; simp [za, mk, rs0, h25]
  obtain ⟨hpa, hpr⟩ := parent_word (A := za) (k := k) (st := st) hpre hT hj1 hM hLx hr
  have hlen := (path_facts hpre hT).2.2.2.1
  have hidx := endIdx_step hpre hT hck hj1
  rw [← hT.1] at hidx
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZa ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, sb_not, c_zero, and_true, Bool.not_eq_true',
    Bool.not_eq_false', Sym.eval] at hcd
  · -- below the root
    have hj2 : j + 2 < (path n kk).length := Classical.byContradiction fun hj2 => by
      simp only [hpr hj2] at hcd
      exact of_decide_eq_false hcd rfl
    have hy := (path_facts hpre hT).1 (stepAt n kk (j + 2)) (by rw [stepAt_eq hj2]; exact List.getElem_mem hj2)
    have hsz := path_size n kk (stepAt n kk (j + 2)) (by rw [stepAt_eq hj2]; exact List.getElem_mem hj2)
    have hyF : (stepAt n kk (j + 2)).blk ∉ freedTo n kk (j + 1) := fun h' =>
      (freed_split hpre hT hj2).2.1 (by rw [hfj]; exact List.mem_append_left _ h')
    let σ : List (Nat × Sym) := [(19, .ptr 2 0), (25, .load 2 0 8)]
    have g19 : gOf σ (za.envAt k g st.data) 19 = (stepAt n kk (j + 1)).addr := gOf_ptr rfl hr
    have g25 : gOf σ (za.envAt k g st.data) 25 = (stepAt n kk (j + 2)).addr := by
      rw [gOf_some rfl]; exact (hpa hj2).1
    refine .done _ (.inr ⟨40, _, at_node rt σ0 m0 fs ns node_zl (fact_zl rt σ0 m0 fs ns)
      (next_df (B := zl) (P' := PZl rt σ0 m0 fs ns) hA hm hpc (σ := σ) (p := 2)
        (lim := []) (by heavy_decide) rfl (by heavy_decide)
        (fresh_node hpre hS (memL_leaf hpre hS hA hc hm (lim := []) (by heavy_decide) (by decide) hM) (by rw [gOf_cut rfl]; exact (base0 hA hc).1)
          rfl rfl rfl (hL _ ⟨hy, hyF⟩) g25 ⟨by decide, by simpa [Step.blk] using hsz⟩)
        (fun q hq => by cases hq)
        ⟨i, n, h, kk, j + 1, hT.step (gOf_cut rfl) fun _ h => memL_leaf hpre hS hA hc hm (lim := [])
          (by heavy_decide) (by decide) h, hck, hj2, g19, g25⟩), ?_⟩)
    rw [μ_zl, μ_za, g19]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by rw [gOf_cut (j := 20) rfl, h25, hidx]; omega)
  · -- the root
    have hj2 : ¬j + 2 < (path n kk).length := fun hj2 => by
      have := (hpa hj2).2
      simp only [(hpa hj2).1] at hcd
      exact this (of_decide_eq_true hcd)
    have g19 : gOf [(19, .ptr 2 0)] (za.envAt k g st.data) 19 = (stepAt n kk (j + 1)).addr := gOf_ptr rfl hr
    refine .done _ (.inr ⟨2, _, at_node rt σ0 m0 fs ns node_zc (fact_zc rt σ0 m0 fs ns)
      (next_df (B := zc) (P' := PZc rt σ0 m0 fs ns) hA hm hpc (σ := [(19, .ptr 2 0)]) (p := 2) (lim := [])
        (by heavy_decide) rfl (by heavy_decide) (fresh2_none (by decide)) (fun q hq => by cases hq)
        ⟨i, n, h, kk, j + 1, hT.step (gOf_cut rfl) fun _ h => memL_leaf hpre hS hA hc hm (lim := [])
          (by heavy_decide) (by decide) h, hck, by omega, g19⟩), ?_⟩)
    rw [μ_zc, μ_za]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold phB; omega)

/-- **`free` of a path's node below the root**, then at its parent. -/
theorem zl_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : DropFormsPre rt S σ0 fs ns m0)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) zl (PZl rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 40 g st := by
  obtain ⟨i, n, h, kk, j, hT, hck, hj1, h19, h25⟩ := hA.p
  have hj : j < (path n kk).length := by omega
  obtain ⟨hx, hxF, hfx⟩ := freed_split hpre hT hj
  obtain ⟨hx1, hx1F, hfx1⟩ := freed_split hpre hT hj1
  have hlen := (path_facts hpre hT).2.2.2.1
  have hsz := path_size n kk (stepAt n kk (j + 1)) (by rw [stepAt_eq hj1]; exact List.getElem_mem hj1)
  have hyF : (stepAt n kk (j + 1)).blk ∉ freedTo n kk j := fun h' => hx1F (by rw [hfx]; exact List.mem_append_left _ h')
  have hyx : (stepAt n kk (j + 1)).blk ≠ (stepAt n kk j).blk := fun he => by
    have := path_inj hpre hT hj1 hj (by simpa [Step.blk] using congrArg Prod.fst he)
    omega
  obtain ⟨L, L', hM, hLx, hL', hcont⟩ := hT.free ⟨hx, hxF⟩
  have hidx := endIdx_step hpre hT hck hj
  have hidx1 := endIdx_step hpre hT hck hj1
  rw [← hT.1] at hidx hidx1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZl ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine Eventually.mono (free_step (B := za) (P' := PZa rt σ0 m0 fs ns) (p := 3) (res := [])
    hfree hSr hpre hA (by decide) hm hpc (by heavy_decide) (by heavy_decide) (v := .var 19) (by heavy_decide)
    (x := (stepAt n kk j).blk) h19 hLx hM
    (fun r b n' hr2 hb => ?_) rfl (by simp) (by heavy_decide) (by heavy_decide) rfl rfl
    (fun _ _ _ => fresh2_none (by decide))
    fun d2 hM2 => ⟨i, n, h, kk, j, by rw [hfx]; exact hcont g d2 rfl hM2, hck, hj1, h25⟩)
    fun st2 hA2 => .inr ⟨41, g, at_node rt σ0 m0 fs ns node_za (fact_za rt σ0 m0 fs ns) hA2, ?_⟩
  · have hr2' : r = 2 := by
      have := regions_lt (B := zl.toCut) (g' := g) hb
      simp [zl, mk, rs0] at this
      omega
    subst hr2'
    rw [Cut.regions_get] at hb
    simp only [zl, mk, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, hL' _ ⟨hx1, hyF⟩ hyx, 0, by simpa [Step.blk] using hsz, by rw [h25, BitVec.add_zero]; rfl⟩
  · rw [μ_za, μ_zl, h25, h19, hidx, hidx1]
    exact inTree_lt rfl rfl (by omega)

/-- **`free` of the root**: the tree gone, the next form. -/
theorem zc_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : DropFormsPre rt S σ0 fs ns m0)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) zc (PZc rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 2 g st := by
  obtain ⟨i, n, h, kk, j, hT, hck, hjl, h19⟩ := hA.p
  have hj : j < (path n kk).length := by omega
  obtain ⟨hx, hxF, hfx⟩ := freed_split hpre hT hj
  have hall : freedTo n kk (j + 1) = DyingNext.pathBlocks n kk := by
    rw [freedTo, hjl, List.take_length, pathBlocks_eq]
  obtain ⟨L, L', hM, hLx, -, hcont⟩ := hT.free ⟨hx, hxF⟩
  have hi := hT.1
  have hil := hT.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZc ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine Eventually.mono (free_step (B := zr) (P' := PZr rt σ0 m0 fs ns) (p := 2) (res := [])
    hfree hSr hpre hA (by decide) hm hpc (by heavy_decide) (by heavy_decide) (v := .var 19) (by heavy_decide)
    (x := (stepAt n kk j).blk) h19 hLx hM
    (fun r b n' hr2 hb => ?_) rfl (by simp) (by heavy_decide) (by heavy_decide) rfl rfl
    (fun _ _ _ => fresh2_none (by decide))
    fun d2 hM2 => ⟨i, hi, hil, TreeAt.done (by rw [← hall, hfx]; exact hcont g d2 rfl hM2) hck⟩)
    fun st2 hA2 => .inr ⟨3, g, at_node rt σ0 m0 fs ns node_zr (fact_zr rt σ0 m0 fs ns) hA2, ?_⟩
  · have := regions_lt (B := zc.toCut) (g' := g) hb
    simp [zc, mk, rs0] at this
    omega
  · rw [μ_zr, μ_zc]
    unfold inTree
    have : 0 < phB := by unfold phB; decide
    omega

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
