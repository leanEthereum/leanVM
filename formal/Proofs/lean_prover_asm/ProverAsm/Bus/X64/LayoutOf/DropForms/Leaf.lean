module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Hand
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.LayoutOf.DropForms.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormForm2

/-!
# `drop_glue::<[Form]>`: the entries of the front's leaf and their keys

At the first leaf (`rt`) and after each entry's key, the front's leaf decides (`Hand`): the climb
that frees the path, the climb to the next entry, or the next entry in the leaf (`kl`). At an
entry's key (`kl` in a leaf, `kn` in an internal node) the code reads its capacity: `0`, nothing to
free, on to the next entry; else `free` of its buffer (`kf`), then on (`ka`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Step stepAt count frontEdge kvAt restBlocks Live gOf_some
  gOf_cut envAt_vars ult_len add_one add_eq mul_eq)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormForm2

set_option Elab.async false

@[expose] public section

sym_walk wRt := run code (jumpTable code) cuts DropForms.rt.i DropForms.rt.S
sym_walk wKl := run code (jumpTable code) cuts kl.i kl.S
sym_walk wKn := run code (jumpTable code) cuts kn.i kn.S
sym_walk wKf := run code (jumpTable code) cuts kf.i kf.S
sym_walk wKa := run code (jumpTable code) cuts ka.i ka.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **At the first leaf**: its first entry, or the climb to it. -/
theorem rt_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) DropForms.rt (PRt rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 17 g st := by
  obtain ⟨i, n, h, hT, ⟨hk, h23⟩, hfe⟩ := hA.p
  have hc : Std0 DropForms.rt = true := by decide
  obtain ⟨-, hlen11, hword⟩ := leaf_head hT
  rw [hfe] at hword
  obtain ⟨L, hM, hL⟩ := hT.live
  have hb : (g 19, 544) ∈ L := hL _ ⟨by have := leaf_live hT; rwa [hfe] at this, List.not_mem_nil⟩
  have h2 : (DropForms.rt.regions g)[2]? = some ((g 19, 544).1, 544) := by rw [Cut.regions_get]; rfl
  have hload := load_len (c := DropForms.rt) (k := k) (st := st) hM hb h2 (by simp) hlen11 hword
  have hult := ult_len (env := DropForms.rt.envAt k g st.data) (x := .lit 0) hlen11 hload
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRt ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the leaf's first entry
    have hlt : 0 < (stepAt n 0 0).len := by
      have : (SBool.cmp .ult .W64 (.lit 0) (.un (.zext .W16) .W32 (.load 2 538 2))).eval
          (DropForms.rt.envAt k g st.data) = true := hcd.1
      rw [hult] at this; simpa [Sym.eval] using this
    let σ : List (Nat × Sym) := [(24, .lit 0), (28, .lit 1), (31, .lit 0), (30, keyNext (.ptr 2 0) (.lit 0))]
    have hB := to_kl (σ := σ) hpre hS hA hc hm hpc (by heavy_decide) (by heavy_decide) (by heavy_decide)
      hT hk hfe hlt (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) (by rw [gOf_cut rfl]; exact h23)
      (by rw [gOf_some rfl]; rfl) (by rw [gOf_some rfl]; rfl) (by rw [gOf_some rfl]; rfl)
      (by rw [gOf_some rfl]; exact keyNext_eval (ptr_eval h2) rfl)
    refine .done _ (.inr ⟨4, _, at_node rt σ0 m0 fs ns node_kl (fact_kl rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_kl, μ_rt, gOf_cut (j := 23) rfl]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by unfold phB; omega)
  · -- no entry in the leaf: the climb
    have hle : (stepAt n 0 0).len ≤ 0 := by
      have : (SBool.cmp .ult .W64 (.lit 0) (.un (.zext .W16) .W32 (.load 2 538 2))).eval
          (DropForms.rt.envAt k g st.data) = false := hcd.1
      rw [hult] at this; simpa [Sym.eval] using this
    have hB := to_cl (σ := [(22, .lit 0)]) hpre hS hA hc hm hpc (by heavy_decide) (by heavy_decide)
      (by heavy_decide) hT hk hfe hle (gOf_cut rfl) (gOf_cut rfl) (by rw [gOf_some rfl]; rfl)
      (by rw [gOf_cut rfl]; exact h23)
    refine .done _ (.inr ⟨18, _, at_node rt σ0 m0 fs ns node_cl (fact_cl rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_cl, μ_rt, gOf_cut (j := 23) rfl]
    have := climb_lt (gOf [(22, .lit 0)] (DropForms.rt.envAt k g st.data) 22).toNat (q := 0) (by decide)
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by omega)

/-- The facts at the front's leaf after the entry `kk`'s key: the leaf (19) live, region 2, its key
count against the edge (ghost 28 in `kl` and `ka`). -/
theorem leaf_after {A : Cut2} {i : Nat} {n : Node} {h kk j : Nat} {L : List (BitVec 64 × Nat)}
    (hT : TreeAt rt σ0 m0 fs ns i n h (kk + 1) j [] g st.data) (hM : MemL rt σ0 m0 ns L st.data)
    (hL : ∀ b, Live (restBlocks n (kk + 1)) [] b → b ∈ L) {x : Nat}
    (hfe : frontEdge n (kk + 1) = (g 19, x)) (h2 : (A.regions g)[2]? = some (g 19, 544)) {X : Sym}
    (hX : (X.eval (A.envAt k g st.data)).toNat = x) :
    (g 19, 544) ∈ L ∧ x ≤ 11 ∧
      (SBool.cmp .ult .W64 X (.un (.zext .W16) .W32 (.load 2 538 2))).eval (A.envAt k g st.data) =
        decide (x < (stepAt n (kk + 1) 0).len) := by
  obtain ⟨hidx, hlen11, hword⟩ := leaf_head hT
  rw [hfe] at hword hidx
  have hb : (g 19, 544) ∈ L := hL _ ⟨by have := leaf_live hT; rwa [hfe] at this, List.not_mem_nil⟩
  have hload := load_len (c := A) (k := k) (st := st) hM hb h2 (by simp) hlen11 hword
  refine ⟨hb, by simp at hidx; omega, ?_⟩
  rw [ult_len hlen11 hload, hX]

/-- The key's capacity, `0` or not, at a key cut (`kl`, `kn`): its node `a` of `sz` bytes. -/
theorem key_facts {A : Cut2} {i : Nat} {n : Node} {h kk : Nat} {L : List (BitVec 64 × Nat)}
    (hT : TreeAt rt σ0 m0 fs ns i n h (kk + 1) kk [] g st.data) (hk : kk < count n)
    (hM : MemL rt σ0 m0 ns L st.data) {a : BitVec 64} {sz : Nat} (hb : (a, sz) ∈ L) (hsz : 544 ≤ sz)
    (ha : (kvAt n h kk).1 = a) {X : Nat} (hX : (kvAt n h kk).2.2 = X)
    (h3 : (A.regions g)[3]? = some (g 30, 24)) (h30 : g 30 = off a (8 + 24 * X)) :
    ∃ hj : kk < (keyBufs n).length,
      (SBool.cmp .eq .W64 (.load 3 0 8) (.lit 0)).eval (A.envAt k g st.data) =
        decide (((keyBufs n)[kk]).cap = 0) ∧
      (Sym.load 3 8 8).eval (A.envAt k g st.data) = ((keyBufs n)[kk]).ptr := by
  obtain ⟨hj, hcap, hptr, h63⟩ := key_loads (A := A) (k := k) (st := st) hM hb hsz hT.2.2.2.1 hk ha
    (by rw [h3, h30, hX])
  exact ⟨hj, c_load hcap (by omega), hptr⟩

/-- **The entry `kk`'s key in a leaf.** -/
theorem kl_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) kl (PKey rt σ0 m0 fs ns true) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 4 g st := by
  obtain ⟨i, n, h, kk, hT, ⟨hk, h23⟩, hkv1, hkv2, -, -, h30, ⟨sz, hsz, hlive⟩, hfe⟩ := hA.p
  simp only [↓reduceIte] at hkv1 h30 hlive hfe
  have hc : Std0 kl = true := by decide
  have hcn := count_lt hpre hT
  obtain ⟨L, hM, hL⟩ := hT.live
  have h2 : (kl.regions g)[2]? = some (g 19, 544) := by rw [Cut.regions_get]; rfl
  have h3 : (kl.regions g)[3]? = some (g 30, 24) := by rw [Cut.regions_get]; rfl
  obtain ⟨hj, hcz, hptr⟩ := key_facts (A := kl) (k := k) hT hk hM (hL _ ⟨hlive, List.not_mem_nil⟩) hsz hkv1
    hkv2 h3 h30
  obtain ⟨hb, h28, hult⟩ := leaf_after (A := kl) (k := k) hT hM (fun b hb => hL b hb) hfe h2
    (X := .var 28) rfl
  have hleft := c_left (env := kl.envAt k g st.data) (c := count n - kk) h23 (by omega) (by omega)
  have hnz := fun {b : Bool} => node_cond (A := kl) (k := k) (b := b) hpre hM hb h2
  have e23 : ∀ σ : List (Nat × Sym), σ.lookup 23 = some (.bin .sub .W64 (.var 23) (.lit 1)) →
      gOf σ (kl.envAt k g st.data) 23 = BinOp.apply .sub .W64 (g 23) (BitVec.ofNat 64 1) :=
    fun σ hσ => by rw [gOf_some hσ]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wKl
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_,
    fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- no entry left, the key's capacity `0`
    have hl0 : count n - kk - 1 = 0 := by have := hcd.1; dsimp only at this; rw [hleft] at this; simpa using this
    have hc0 : ((keyBufs n)[kk]).cap = 0 := by have := hcd.2.1; dsimp only at this; rw [hcz] at this; simpa using this
    refine .done _ (.inr ?_)
    rw [μ_kl]
    exact go_z (σ := []) hpre hS hA hc hm hpc (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (hT.key_zero hj hc0) (by omega) (by rw [hfe]) (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) _
  all_goals try first
    | exact absurd (hnz hcd.2.1) (by decide)
    | exact absurd (hnz hcd.2.2.1) (by decide)
    | exact absurd (hnz hcd.2.2.2.1) (by decide)
  · -- no entry after the edge: the climb
    have hge : ¬(g 28).toNat < (stepAt n (kk + 1) 0).len := by
      have : (!(SBool.cmp .ult .W64 (.var 28) (.un (.zext .W16) .W32 (.load 2 538 2))).eval
        (kl.envAt k g st.data)) = true := hcd.1
      rw [hult] at this; simpa using this
    have hl0 : count n - kk - 1 ≠ 0 := by have := hcd.2.2.1; dsimp only at this; rw [hleft] at this; simpa using this
    have hc0 : ((keyBufs n)[kk]).cap = 0 := by have := hcd.2.2.2.1; dsimp only at this; rw [hcz] at this; simpa using this
    refine .done _ (.inr ?_)
    rw [μ_kl]
    exact go_cl (σ := [(22, .lit 0), (23, .bin .sub .W64 (.var 23) (.lit 1))]) hpre hS hA hc hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide) (hT.key_zero hj hc0) (by omega) hcn h23 hfe
      (by omega) (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) (by rw [gOf_some rfl]; rfl) (e23 _ rfl) _
  · -- the next entry in the leaf
    have hlt : (g 28).toNat < (stepAt n (kk + 1) 0).len := by
      have : (!(SBool.cmp .ult .W64 (.var 28) (.un (.zext .W16) .W32 (.load 2 538 2))).eval
        (kl.envAt k g st.data)) = false := hcd.1
      rw [hult] at this; simpa using this
    have hl0 : count n - kk - 1 ≠ 0 := by have := hcd.2.2.1; dsimp only at this; rw [hleft] at this; simpa using this
    have hc0 : ((keyBufs n)[kk]).cap = 0 := by have := hcd.2.2.2.1; dsimp only at this; rw [hcz] at this; simpa using this
    refine .done _ (.inr ?_)
    rw [μ_kl]
    exact go_kl (σ := [(24, .var 28), (28, .bin .add .W64 (.var 28) (.lit 1)),
        (31, .bin .add .W64 (.var 28) (.bin .mul .W64 (.var 28) (.lit 2))), (30, keyNext (.ptr 2 0) (.var 28)),
        (23, .bin .sub .W64 (.var 23) (.lit 1))]) hpre hS hA hc hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide) (hT.key_zero hj hc0) (by omega) hcn h23 hfe hlt
      (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) (e23 _ rfl) (by rw [gOf_some rfl]; rfl)
      (by rw [gOf_some rfl]; exact add_one (x := g 28) (by omega))
      (by rw [gOf_some rfl]; show (BinOp.apply .add .W64 (g 28) (BinOp.apply .mul .W64 (g 28)
            (BitVec.ofNat 64 2))).toNat = _
          rw [add_eq, mul_eq, three_of, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (by rw [gOf_some rfl]; exact keyNext_eval (ptr_eval h2) rfl) _
  · -- the key's `free`
    have hc0 : ((keyBufs n)[kk]).cap ≠ 0 := by have := hcd.1; dsimp only at this; rw [hcz] at this; simpa using this
    have hB := next_df (B := kf) (P' := PKf rt σ0 m0 fs ns) (σ := [(32, .load 3 8 8)]) (p := 3) (lim := [])
      hA hm hpc (by heavy_decide) rfl (by heavy_decide) (fresh2_none (by decide)) (fun q hq => by cases hq)
      ⟨i, n, h, kk, hT.step (gOf_cut rfl) fun _ hL' => memL_leaf hpre hS hA hc hm (lim := [])
          (by heavy_decide) (by decide) hL', ⟨hk, by rw [gOf_cut rfl]; exact h23⟩, hj, hc0,
        by rw [gOf_some rfl]; exact hptr, by rw [gOf_cut rfl, gOf_cut rfl]; exact hfe⟩
    refine .done _ (.inr ⟨6, _, at_node rt σ0 m0 fs ns node_kf (fact_kf rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_kf, μ_kl, gOf_cut (j := 23) rfl]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by omega)

/-- **The entry `kk`'s key in an internal node** (25), the front at the next leaf's first edge (19). -/
theorem kn_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) kn (PKey rt σ0 m0 fs ns false) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 5 g st := by
  obtain ⟨i, n, h, kk, hT, ⟨hk, h23⟩, hkv1, hkv2, -, -, h30, ⟨sz, hsz, hlive⟩, hfe⟩ := hA.p
  simp only [Bool.false_eq_true, ↓reduceIte] at hkv1 h30 hlive hfe
  have hc : Std0 kn = true := by decide
  have hcn := count_lt hpre hT
  obtain ⟨L, hM, hL⟩ := hT.live
  have h2 : (kn.regions g)[2]? = some (g 19, 544) := by rw [Cut.regions_get]; rfl
  have h3 : (kn.regions g)[3]? = some (g 30, 24) := by rw [Cut.regions_get]; rfl
  obtain ⟨hj, hcz, hptr⟩ := key_facts (A := kn) (k := k) hT hk hM (hL _ ⟨hlive, List.not_mem_nil⟩) hsz hkv1
    hkv2 h3 h30
  obtain ⟨hb, -, hult⟩ := leaf_after (A := kn) (k := k) hT hM (fun b hb => hL b hb) hfe h2
    (X := .lit 0) rfl
  have hleft := c_left (env := kn.envAt k g st.data) (c := count n - kk) h23 (by omega) (by omega)
  have hnz := fun {b : Bool} => node_cond (A := kn) (k := k) (b := b) hpre hM hb h2
  have e23 : ∀ σ : List (Nat × Sym), σ.lookup 23 = some (.bin .sub .W64 (.var 23) (.lit 1)) →
      gOf σ (kn.envAt k g st.data) 23 = BinOp.apply .sub .W64 (g 23) (BitVec.ofNat 64 1) :=
    fun σ hσ => by rw [gOf_some hσ]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wKn
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the key's `free`
    have hc0 : ((keyBufs n)[kk]).cap ≠ 0 := by
      have : (!(SBool.cmp .eq .W64 (.load 3 0 8) (.lit 0)).eval (kn.envAt k g st.data)) = true := hcd.1
      rw [hcz] at this; simpa using this
    have hB := next_df (B := kf) (P' := PKf rt σ0 m0 fs ns) (σ := [(28, .lit 0), (32, .load 3 8 8)]) (p := 3)
      (lim := []) hA hm hpc (by heavy_decide) rfl (by heavy_decide) (fresh2_none (by decide))
      (fun q hq => by cases hq)
      ⟨i, n, h, kk, hT.step (gOf_cut rfl) fun _ hL' => memL_leaf hpre hS hA hc hm (lim := [])
          (by heavy_decide) (by decide) hL', ⟨hk, by rw [gOf_cut rfl]; exact h23⟩, hj, hc0,
        by rw [gOf_some rfl]; exact hptr, by rw [gOf_cut rfl, gOf_some rfl]; exact hfe⟩
    refine .done _ (.inr ⟨6, _, at_node rt σ0 m0 fs ns node_kf (fact_kf rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_kf, μ_kn, gOf_cut (j := 23) rfl]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by omega)
  · -- no entry left, the key's capacity `0`
    have hl0 : count n - kk - 1 = 0 := by have := hcd.1; dsimp only at this; rw [hleft] at this; simpa using this
    have hc0 : ((keyBufs n)[kk]).cap = 0 := by
      have : (!(SBool.cmp .eq .W64 (.load 3 0 8) (.lit 0)).eval (kn.envAt k g st.data)) = false := hcd.2.1
      rw [hcz] at this; simpa using this
    refine .done _ (.inr ?_)
    rw [μ_kn]
    exact go_z (σ := []) hpre hS hA hc hm hpc (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (hT.key_zero hj hc0) (by omega) (by rw [hfe]) (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) _
  · exact absurd (hnz hcd.1) (by decide)
  · -- no entry in the leaf: the climb
    have hge : ¬0 < (stepAt n (kk + 1) 0).len := by
      have : (!(SBool.cmp .ult .W64 (.lit 0) (.un (.zext .W16) .W32 (.load 2 538 2))).eval
        (kn.envAt k g st.data)) = true := hcd.1
      rw [hult] at this; simpa using this
    have hl0 : count n - kk - 1 ≠ 0 := by have := hcd.2.2.1; dsimp only at this; rw [hleft] at this; simpa using this
    have hc0 : ((keyBufs n)[kk]).cap = 0 := by
      have : (!(SBool.cmp .eq .W64 (.load 3 0 8) (.lit 0)).eval (kn.envAt k g st.data)) = false :=
        hcd.2.2.2.1
      rw [hcz] at this; simpa using this
    refine .done _ (.inr ?_)
    rw [μ_kn]
    exact go_cl (σ := [(22, .lit 0), (23, .bin .sub .W64 (.var 23) (.lit 1))]) hpre hS hA hc hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide) (hT.key_zero hj hc0) (by omega) hcn h23 hfe
      (by omega) (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) (by rw [gOf_some rfl]; rfl) (e23 _ rfl) _
  · -- the leaf's first entry
    have hlt : 0 < (stepAt n (kk + 1) 0).len := by
      have : (!(SBool.cmp .ult .W64 (.lit 0) (.un (.zext .W16) .W32 (.load 2 538 2))).eval
        (kn.envAt k g st.data)) = false := hcd.1
      rw [hult] at this; simpa using this
    have hl0 : count n - kk - 1 ≠ 0 := by have := hcd.2.2.1; dsimp only at this; rw [hleft] at this; simpa using this
    have hc0 : ((keyBufs n)[kk]).cap = 0 := by
      have : (!(SBool.cmp .eq .W64 (.load 3 0 8) (.lit 0)).eval (kn.envAt k g st.data)) = false :=
        hcd.2.2.2.1
      rw [hcz] at this; simpa using this
    refine .done _ (.inr ?_)
    rw [μ_kn]
    exact go_kl (σ := [(24, .lit 0), (28, .lit 1), (31, .lit 0), (30, keyNext (.ptr 2 0) (.lit 0)),
        (23, .bin .sub .W64 (.var 23) (.lit 1))]) hpre hS hA hc hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide) (hT.key_zero hj hc0) (by omega) hcn h23 hfe hlt
      (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) (e23 _ rfl) (by rw [gOf_some rfl]; rfl)
      (by rw [gOf_some rfl]; rfl) (by rw [gOf_some rfl]; rfl) (by rw [gOf_some rfl]; exact keyNext_eval (ptr_eval h2) rfl) _

/-- **The `free` of the entry `kk`'s key's buffer**, then on (`ka`). -/
theorem kf_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : DropFormsPre rt S σ0 fs ns m0)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) kf (PKf rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 6 g st := by
  obtain ⟨i, n, h, kk, hT, hl, hj, hcap, h32, hfe⟩ := hA.p
  have hlive : (g 19, 544) ∈ restBlocks n (kk + 1) := by have := leaf_live hT; rwa [hfe] at this
  obtain ⟨L, L', hM, hLx, hL', hcont⟩ := hT.key_free hj hcap
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wKf ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine Eventually.mono (free_step (B := ka) (P' := PKa rt σ0 m0 fs ns) (p := 3) (res := [])
    hfree hSr hpre hA (by decide) hm hpc (by heavy_decide) (by heavy_decide) (v := .var 32) (by heavy_decide)
    (x := (((keyBufs n)[kk]).ptr, 8 * ((keyBufs n)[kk]).cap)) h32 hLx hM
    (fun r b n' hr2 hb => ?_) rfl (by simp) (by heavy_decide) (by heavy_decide) rfl rfl
    (fun _ _ _ => fresh2_none (by decide))
    fun d2 hM2 => ⟨i, n, h, kk, hcont g d2 rfl hM2, hl, hfe⟩)
    fun st2 hA2 => .inr ⟨7, g, at_node rt σ0 m0 fs ns node_ka (fact_ka rt σ0 m0 fs ns) hA2, ?_⟩
  · have hr2' : r = 2 := by
      have := regions_lt (B := kf.toCut) (g' := g) hb
      simp [kf, mk, rs0] at this
      omega
    subst hr2'
    rw [Cut.regions_get] at hb
    simp only [kf, mk, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, hL' _ ⟨hlive, List.not_mem_nil⟩, 0, le_rfl, (BitVec.add_zero _).symm⟩
  · rw [μ_ka, μ_kf]
    exact inTree_lt rfl rfl (by omega)

/-- **After the `free` of the entry `kk`'s key**: the climb that frees the path, the climb to the
next entry, or the next entry in the leaf. -/
theorem ka_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) ka (PKa rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 7 g st := by
  obtain ⟨i, n, h, kk, hT, ⟨hk, h23⟩, hfe⟩ := hA.p
  have hc : Std0 ka = true := by decide
  have hcn := count_lt hpre hT
  obtain ⟨L, hM, hL⟩ := hT.live
  have h2 : (ka.regions g)[2]? = some (g 19, 544) := by rw [Cut.regions_get]; rfl
  obtain ⟨hb, h28, hult⟩ := leaf_after (A := ka) (k := k) hT hM (fun b hb => hL b hb) hfe h2
    (X := .var 28) rfl
  have hleft := c_left (env := ka.envAt k g st.data) (c := count n - kk) h23 (by omega) (by omega)
  have hnz := fun {b : Bool} => node_cond (A := ka) (k := k) (b := b) hpre hM hb h2
  have e23 : ∀ σ : List (Nat × Sym), σ.lookup 23 = some (.bin .sub .W64 (.var 23) (.lit 1)) →
      gOf σ (ka.envAt k g st.data) 23 = BinOp.apply .sub .W64 (g 23) (BitVec.ofNat 64 1) :=
    fun σ hσ => by rw [gOf_some hσ]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wKa
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_,
    fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- no entry left
    have hl0 : count n - kk - 1 = 0 := by have := hcd.1; dsimp only at this; rw [hleft] at this; simpa using this
    refine .done _ (.inr ?_)
    rw [μ_ka]
    exact go_z (σ := []) hpre hS hA hc hm hpc (by heavy_decide) (by heavy_decide) (by heavy_decide)
      hT (by omega) (by rw [hfe]) (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) _
  all_goals try first
    | exact absurd (hnz hcd.2.1) (by decide)
    | exact absurd (hnz hcd.2.2.1) (by decide)
    | exact absurd (hnz hcd.2.2.2.1) (by decide)
  · -- no entry after the edge: the climb
    have hge : ¬(g 28).toNat < (stepAt n (kk + 1) 0).len := by
      have : (!(SBool.cmp .ult .W64 (.var 28) (.un (.zext .W16) .W32 (.load 2 538 2))).eval
        (ka.envAt k g st.data)) = true := hcd.1
      rw [hult] at this; simpa using this
    have hl0 : count n - kk - 1 ≠ 0 := by have := hcd.2.2.1; dsimp only at this; rw [hleft] at this; simpa using this
    refine .done _ (.inr ?_)
    rw [μ_ka]
    exact go_cl (σ := [(22, .lit 0), (23, .bin .sub .W64 (.var 23) (.lit 1))]) hpre hS hA hc hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide) hT (by omega) hcn h23 hfe
      (by omega) (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) (by rw [gOf_some rfl]; rfl) (e23 _ rfl) _
  · -- the next entry in the leaf
    have hlt : (g 28).toNat < (stepAt n (kk + 1) 0).len := by
      have : (!(SBool.cmp .ult .W64 (.var 28) (.un (.zext .W16) .W32 (.load 2 538 2))).eval
        (ka.envAt k g st.data)) = false := hcd.1
      rw [hult] at this; simpa using this
    have hl0 : count n - kk - 1 ≠ 0 := by have := hcd.2.2.1; dsimp only at this; rw [hleft] at this; simpa using this
    refine .done _ (.inr ?_)
    rw [μ_ka]
    exact go_kl (σ := [(24, .var 28), (28, .bin .add .W64 (.var 28) (.lit 1)),
        (31, .bin .add .W64 (.var 28) (.bin .mul .W64 (.var 28) (.lit 2))), (30, keyNext (.ptr 2 0) (.var 28)),
        (23, .bin .sub .W64 (.var 23) (.lit 1))]) hpre hS hA hc hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide) hT (by omega) hcn h23 hfe hlt
      (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) (e23 _ rfl) (by rw [gOf_some rfl]; rfl)
      (by rw [gOf_some rfl]; exact add_one (x := g 28) (by omega))
      (by rw [gOf_some rfl]; show (BinOp.apply .add .W64 (g 28) (BinOp.apply .mul .W64 (g 28)
            (BitVec.ofNat 64 2))).toNat = _
          rw [add_eq, mul_eq, three_of, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (by rw [gOf_some rfl]; exact keyNext_eval (ptr_eval h2) rfl) _

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
