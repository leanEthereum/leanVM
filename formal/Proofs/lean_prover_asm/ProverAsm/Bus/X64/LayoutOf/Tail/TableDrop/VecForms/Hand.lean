module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Table
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Hand
public import ProverAsm.Heavy

/-!
# `drop_glue::<Vec<Form>>`: from the front's leaf to the next entry

The edges into the cuts `z`, `cl`, `kl` and `kn`, as `DropForms/Hand.lean` has them for the drop of a slice.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.VecForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Step stepAt count frontEdge kvAt restBlocks Live c_zero NodeD nodeD_zero
  sub_toNat add_eq mul_eq)
open ProverAsm.Bus.X64.LayoutOf.DropForms
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **No entry left**: to the climb that frees the path, from the front edge's leaf (19). -/
theorem to_z (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) A P g st (dRel σ0 ns)) (hA0 : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + z.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A z 3 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered σ [] A z) = true) (hww : writesWithin Sy [] = true)
    {i : Nat} {n : Node} {h kk : Nat} (hT : TreeAt rt σ0 m0 fs ns i n h kk kk [] g st.data)
    (hk : count n ≤ kk) (hfe : (frontEdge n kk).1 = g 19)
    (e19 : gOf σ (A.envAt k g st.data) 19 = g 19) (e20 : gOf σ (A.envAt k g st.data) 20 = g 20) :
    At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) z (PZ rt σ0 m0 fs ns)
      (gOf σ (A.envAt k g st.data)) st' (dRel σ0 ns) :=
  next_df hA hm hpc hok rfl hcov (fresh2_none (by decide)) (fun q hq => by cases hq)
    (pz_of hT hk e20 (fun _ hL => memL_leaf hpre hS hA hA0 hm hww (by decide) hL) (by rw [e19, hfe]))

/-- **No entry after the leaf's edge `x`**: to the climb to the next entry. -/
theorem to_cl (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) A P g st (dRel σ0 ns)) (hA0 : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + cl.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A cl 3 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered σ [] A cl) = true) (hww : writesWithin Sy [] = true)
    {i : Nat} {n : Node} {h kk : Nat} (hT : TreeAt rt σ0 m0 fs ns i n h kk kk [] g st.data)
    (hk : kk < count n) {x : Nat} (hfe : frontEdge n kk = (g 19, x)) (hle : (stepAt n kk 0).len ≤ x)
    (e19 : gOf σ (A.envAt k g st.data) 19 = g 19) (e20 : gOf σ (A.envAt k g st.data) 20 = g 20)
    (e22 : gOf σ (A.envAt k g st.data) 22 = BitVec.ofNat 64 0)
    (e23 : gOf σ (A.envAt k g st.data) 23 = BitVec.ofNat 64 (count n - kk)) :
    At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) cl (PCl rt σ0 m0 fs ns)
      (gOf σ (A.envAt k g st.data)) st' (dRel σ0 ns) :=
  next_df hA hm hpc hok rfl hcov (fresh2_none (by decide)) (fun q hq => by cases hq)
    (pcl_of hT hk e23 e20 (fun _ hL => memL_leaf hpre hS hA hA0 hm hww (by decide) hL) (by rw [e19, hfe])
      (by rw [hfe]; exact hle) e22)

/-- **The entry after the leaf's edge `x`**: to its key, in the leaf (19). -/
theorem to_kl (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) A P g st (dRel σ0 ns)) (hA0 : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + kl.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A kl 3 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered σ [] A kl) = true) (hww : writesWithin Sy [] = true)
    {i : Nat} {n : Node} {h kk : Nat} (hT : TreeAt rt σ0 m0 fs ns i n h kk kk [] g st.data)
    (hk : kk < count n) {x : Nat} (hfe : frontEdge n kk = (g 19, x)) (hlt : x < (stepAt n kk 0).len)
    (e17 : gOf σ (A.envAt k g st.data) 17 = g 17)
    (e19 : gOf σ (A.envAt k g st.data) 19 = g 19) (e20 : gOf σ (A.envAt k g st.data) 20 = g 20)
    (e23 : gOf σ (A.envAt k g st.data) 23 = BitVec.ofNat 64 (count n - kk))
    (e24 : (gOf σ (A.envAt k g st.data) 24).toNat = x)
    (e28 : (gOf σ (A.envAt k g st.data) 28).toNat = x + 1)
    (e31 : (gOf σ (A.envAt k g st.data) 31).toNat = 3 * x)
    (e30 : gOf σ (A.envAt k g st.data) 30 = off (g 19) (8 + 24 * x)) :
    At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) kl (PKey rt σ0 m0 fs ns true)
      (gOf σ (A.envAt k g st.data)) st' (dRel σ0 ns) := by
  have hlen := (leaf_head hT).2.1
  have hlive := leaf_live hT
  rw [hfe] at hlive
  obtain ⟨L, hML, hLL⟩ := hT.live
  have ht := hLL _ ⟨hlive, List.not_mem_nil⟩
  have hM' := memL_leaf hpre hS hA hA0 hm hww (by decide) hML
  refine next_df hA hm hpc hok rfl hcov ?_ ?_
    (pkey_of hT hk e23 e20 (fun _ hL => memL_leaf hpre hS hA hA0 hm hww (by decide) hL)
      (by rw [e19, hfe]) (by rw [e24, hfe]) (by rw [hfe]; exact hlt) (by rw [e28, hfe])
      (by rw [e31, e24]) (by rw [e30, e19, e24]))
  · exact fresh_key hpre hS hM' (by rw [e17]; exact (base0 hA hA0).1) rfl rfl
      rfl ht e19 le_rfl ht e30 (by omega) (by decide)
  · refine key_alias ?_
    have h2 : (kl.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[2]? =
        some (gOf σ (A.envAt k g st.data) 19, 544) := by
      show (kl.regions _)[2]? = _
      rw [Cut.regions_get]; rfl
    have h3 : (kl.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[3]? =
        some (gOf σ (A.envAt k g st.data) 30, 24) := by
      show (kl.regions _)[3]? = _
      rw [Cut.regions_get]; rfl
    have h31 : gOf σ (A.envAt k g st.data) 31 = BitVec.ofNat 64 (3 * x) :=
      BitVec.eq_of_toNat_eq (by rw [e31, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    rw [Env.base_eq h3, e30]
    unfold keyAt
    rw [eval_mkAdd64, eval_mkBin, ptr_eval h2, e19]
    simp only [Sym.eval, DyingNext.envAt_vars, h31, mul_eq]
    exact (key_off (g 19) x).symm

/-- **The descent at the next leaf** (19), the entry's key in its node `s` (25) above it: to `kn`. -/
theorem to_kn (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) A P g st (dRel σ0 ns)) (hA0 : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + kn.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A kn 2 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered σ [] A kn) = true) (hww : writesWithin Sy [] = true)
    {i : Nat} {n : Node} {h kk : Nat} {pre : List Step} {s : Step} {post : List Step}
    (hB : BaseN rt σ0 m0 fs ns i n h kk pre s post g st.data)
    (hN : NodeD m0.dmem (restBlocks n kk) (pre.map Step.blk) (frontEdge n (kk + 1)) 0
      (gOf σ (A.envAt k g st.data) 19))
    (e17 : gOf σ (A.envAt k g st.data) 17 = g 17) (e20 : gOf σ (A.envAt k g st.data) 20 = g 20)
    (e23 : gOf σ (A.envAt k g st.data) 23 = g 23) (e24 : gOf σ (A.envAt k g st.data) 24 = g 24)
    (e25 : gOf σ (A.envAt k g st.data) 25 = g 25)
    (e31 : (gOf σ (A.envAt k g st.data) 31).toNat = 3 * (g 24).toNat)
    (e30 : gOf σ (A.envAt k g st.data) 30 = off (g 25) (8 + 24 * (g 24).toNat)) :
    At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) kn (PKey rt σ0 m0 fs ns false)
      (gOf σ (A.envAt k g st.data)) st' (dRel σ0 ns) := by
  obtain ⟨hT, ⟨hk, h23⟩, hsp, hne, h25, -, h24⟩ := hB
  obtain ⟨hfe0, hLv⟩ := nodeD_zero hN
  obtain ⟨hsb, hsF, hsz, hlt, hlen11, -⟩ := slot_start hpre hT hk hsp hne
  obtain ⟨hsr, -⟩ := kv_live hpre hT hk hsp
  have hkv := hsp.2.2.2.1
  have h24n : (g 24).toNat = s.idx := by rw [h24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hT1 : TreeAt rt σ0 m0 fs ns i n h (kk + 1) kk [] (gOf σ (A.envAt k g st.data)) st'.data :=
    (TreeAt.next (by rw [hsp.2.2.2.2.1]; exact hT) hk).step e20
      (fun _ hL => memL_leaf hpre hS hA hA0 hm hww (by decide) hL)
  obtain ⟨L, hML, hLL⟩ := hT.live
  have hM' := memL_leaf hpre hS hA hA0 hm hww (by decide) hML
  have ht := hLL _ hLv
  have hu := hLL _ ⟨hsb, hsF⟩
  have h30 : gOf σ (A.envAt k g st.data) 30 = off s.blk.1 (8 + 24 * s.idx) := by rw [e30, h25, h24n]; rfl
  refine next_df hA hm hpc hok rfl hcov ?_ ?_ ⟨i, n, h, kk, hT1, ⟨hk, by rw [e23]; exact h23⟩,
    by rw [hkv]; simp [e25, h25], by rw [hkv, e24, h24n], by simp [hkv, List.length_eq_zero_iff, hne],
    by rw [e31, e24], by simpa [e24, e25] using e30,
    ⟨640, by omega, by simpa [e25, h25, Step.blk, hsz] using hsr⟩, by rw [hfe0]; simp⟩
  · exact fresh_key hpre hS hM' (by rw [e17]; exact (base0 hA hA0).1) rfl rfl
      rfl ht rfl le_rfl hu h30 (by simp only [Step.blk, hsz]; omega) le_rfl
  · refine key_alias ?_
    have h3 : (kn.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[3]? =
        some (gOf σ (A.envAt k g st.data) 30, 24) := by
      show (kn.regions _)[3]? = _
      rw [Cut.regions_get]; rfl
    have h31 : gOf σ (A.envAt k g st.data) 31 = BitVec.ofNat 64 (3 * s.idx) :=
      BitVec.eq_of_toNat_eq (by rw [e31, h24n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    rw [Env.base_eq h3, h30]
    unfold keyAt
    rw [eval_mkAdd64, eval_mkBin]
    simp only [Sym.eval, DyingNext.envAt_vars, h31, mul_eq, e25, h25]
    exact (key_off s.addr s.idx).symm

/-! ### After an entry's key: one entry fewer left -/

/-- **No entry left after the entry `kk`**: the climb that frees the path. -/
theorem go_z (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) A P g st (dRel σ0 ns)) (hA0 : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + z.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A z 3 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered σ [] A z) = true) (hww : writesWithin Sy [] = true)
    {i : Nat} {n : Node} {h kk : Nat} (hT : TreeAt rt σ0 m0 fs ns i n h (kk + 1) (kk + 1) [] g st.data)
    (hk : count n ≤ kk + 1) (hfe : (frontEdge n (kk + 1)).1 = g 19)
    (e4 : gOf σ (A.envAt k g st.data) 4 = g 4)
    (e19 : gOf σ (A.envAt k g st.data) 19 = g 19) (e20 : gOf σ (A.envAt k g st.data) 20 = g 20)
    (ph : Nat) :
    ∃ j' g', At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0)
      (node j') (fact rt σ0 m0 fs ns j') g' st' (dRel σ0 ns) ∧
      μ ns j' g' st'.data < inTree g ((g 23).toNat + 1) ph :=
  ⟨39, _, at_node rt σ0 m0 fs ns node_z (fact_z rt σ0 m0 fs ns)
    (to_z hpre hS hA hA0 hm hpc hok hcov hww hT hk hfe e19 e20),
    by rw [μ_z]; exact inTree_lt_e e4 e20 (by omega) (climbs_lt (by decide) (by decide))⟩

/-- **No entry after the edge `x`, entries left after the entry `kk`**: the climb to the next. -/
theorem go_cl (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) A P g st (dRel σ0 ns)) (hA0 : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + cl.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A cl 3 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered σ [] A cl) = true) (hww : writesWithin Sy [] = true)
    {i : Nat} {n : Node} {h kk : Nat} (hT : TreeAt rt σ0 m0 fs ns i n h (kk + 1) (kk + 1) [] g st.data)
    (hk1 : kk + 1 < count n) (hc : count n < 2 ^ 64) (h23 : g 23 = BitVec.ofNat 64 (count n - kk))
    {x : Nat} (hfe : frontEdge n (kk + 1) = (g 19, x)) (hle : (stepAt n (kk + 1) 0).len ≤ x)
    (e4 : gOf σ (A.envAt k g st.data) 4 = g 4)
    (e19 : gOf σ (A.envAt k g st.data) 19 = g 19) (e20 : gOf σ (A.envAt k g st.data) 20 = g 20)
    (e22 : gOf σ (A.envAt k g st.data) 22 = BitVec.ofNat 64 0)
    (e23 : gOf σ (A.envAt k g st.data) 23 = BinOp.apply .sub .W64 (g 23) (BitVec.ofNat 64 1)) (ph : Nat) :
    ∃ j' g', At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0)
      (node j') (fact rt σ0 m0 fs ns j') g' st' (dRel σ0 ns) ∧
      μ ns j' g' st'.data < inTree g ((g 23).toNat + 1) ph := by
  obtain ⟨he, hlt⟩ := left_dec hk1 hc h23 e23
  refine ⟨18, _, at_node rt σ0 m0 fs ns node_cl (fact_cl rt σ0 m0 fs ns)
    (to_cl hpre hS hA hA0 hm hpc hok hcov hww hT hk1 hfe hle e19 e20 e22 he), ?_⟩
  rw [μ_cl]
  have := climbs_lt (a := 4) (p := (gOf σ (A.envAt k g st.data) 22).toNat) (q := 0) (by decide) (by decide)
  exact inTree_lt_e e4 e20 (by omega) (by omega)

/-- **The entry after the edge `x`, entries left after the entry `kk`**: its key, in the leaf. -/
theorem go_kl (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) A P g st (dRel σ0 ns)) (hA0 : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + kl.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A kl 3 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered σ [] A kl) = true) (hww : writesWithin Sy [] = true)
    {i : Nat} {n : Node} {h kk : Nat} (hT : TreeAt rt σ0 m0 fs ns i n h (kk + 1) (kk + 1) [] g st.data)
    (hk1 : kk + 1 < count n) (hc : count n < 2 ^ 64) (h23 : g 23 = BitVec.ofNat 64 (count n - kk))
    {x : Nat} (hfe : frontEdge n (kk + 1) = (g 19, x)) (hlt : x < (stepAt n (kk + 1) 0).len)
    (e4 : gOf σ (A.envAt k g st.data) 4 = g 4) (e17 : gOf σ (A.envAt k g st.data) 17 = g 17)
    (e19 : gOf σ (A.envAt k g st.data) 19 = g 19) (e20 : gOf σ (A.envAt k g st.data) 20 = g 20)
    (e23 : gOf σ (A.envAt k g st.data) 23 = BinOp.apply .sub .W64 (g 23) (BitVec.ofNat 64 1))
    (e24 : (gOf σ (A.envAt k g st.data) 24).toNat = x)
    (e28 : (gOf σ (A.envAt k g st.data) 28).toNat = x + 1)
    (e31 : (gOf σ (A.envAt k g st.data) 31).toNat = 3 * x)
    (e30 : gOf σ (A.envAt k g st.data) 30 = off (g 19) (8 + 24 * x)) (ph : Nat) :
    ∃ j' g', At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0)
      (node j') (fact rt σ0 m0 fs ns j') g' st' (dRel σ0 ns) ∧
      μ ns j' g' st'.data < inTree g ((g 23).toNat + 1) ph := by
  obtain ⟨he, hlt'⟩ := left_dec hk1 hc h23 e23
  refine ⟨4, _, at_node rt σ0 m0 fs ns node_kl (fact_kl rt σ0 m0 fs ns)
    (to_kl hpre hS hA hA0 hm hpc hok hcov hww hT hk1 hfe hlt e17 e19 e20 he e24 e28 e31 e30), ?_⟩
  rw [μ_kl]
  exact inTree_lt_e e4 e20 (by omega) (phase_lt (by decide) (by unfold phB; decide))

end

end

end ProverAsm.Bus.X64.LayoutOf.Tail.VecForms
