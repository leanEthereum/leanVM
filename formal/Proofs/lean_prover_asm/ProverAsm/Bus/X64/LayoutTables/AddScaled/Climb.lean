module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Front

/-!
# `Form::add_scaled`: `other`'s front, the climb to the next entry

At the front edge's leaf (`lt` the first, `o1` the others): an entry after the edge is the leaf's
(`kv`); else the climb (`ac`), a parent at a time (DyingNext's `Split`, nothing freed) while the edge
it came from has no entry after it. At the entry's node `s` the descent to the next leaf edge starts at
the edge after the entry (`SlotD`, `slot_of_split`): a step at a time (`ed`) or by 8 (`ex 0`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (count NodeD SlotD Live nodeBlocks frontEdge kvAt Split Step
  Step.blk stepAt FrontAt path path_chain path_split chain_get stepAt_eq stepAt_pre split_get split_len
  leaf_facts path_size path_sub pathBlocks_eq gOf_some gOf_cut envAt_vars c_zero c_lt8 c_and7 and7_toNat
  add_one add_eq mul_eq not_dec_true not_dec_false sb_not slot_addr zext16 cmp_ult16 ult_len)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-! ## The path in `other`'s tree -/

/-- A region's base, through a pointer. -/
theorem ptr_eval [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : env.regions[r]? = some (b, n)) : (Sym.ptr r 0).eval env = b := by
  show env.base r + BitVec.ofInt 64 0 = b
  rw [Env.base_eq h]
  exact BitVec.add_zero _

/-- Three times a key's index. -/
theorem triple_toNat {x : BitVec 64} (h : x.toNat ≤ 11) :
    (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2))).toNat = 3 * x.toNat := by
  rw [add_eq, mul_eq, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show x.toNat * 2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show x.toNat + x.toNat * 2 < 2 ^ 64 by omega)]
  omega

/-- A node of the path is a node of the tree. -/
theorem path_blk {t : Node} {k : Nat} {x : Step} (hx : x ∈ path t k) : x.blk ∈ nodeBlocks t :=
  rest_node (path_sub t k _ (by rw [pathBlocks_eq]; exact List.mem_map_of_mem hx))

/-- `other`'s tree's live shape after `k` entries. -/
theorem other_front {m0 : MachineData} {g : FormRs} {tg : Option Node} {t : Node} {h : Nat}
    (ho : OtherAt m0 g tg t h) {k : Nat} (hk : k ≤ count t) : FrontAt m0.dmem h none t k :=
  front_of_shape (ProverAsm.Bus.X64.LayoutOf.DropForms.shapeAt_of_nodeAt t h none ho.2.2.2.2.1) k hk

section
variable {d : DataMem} {t : Node} {h k : Nat}

/-- **The path's `j`th node**: a node of the tree, at least 544 bytes, its key count, its edge; below
the last its parent and the edge's index, the parent 640 bytes; the last's parent null. -/
theorem step_info (hF : FrontAt d h none t k) {j : Nat} (hj : j < (path t k).length) :
    (stepAt t k j).blk ∈ nodeBlocks t ∧ 544 ≤ (stepAt t k j).size ∧ (stepAt t k j).len ≤ 11 ∧
      WordAt d (off (stepAt t k j).addr 538) 2 (stepAt t k j).len ∧ (stepAt t k j).idx ≤ (stepAt t k j).len ∧
      (j + 1 < (path t k).length → UsizeAt d (stepAt t k j).addr (stepAt t k (j + 1)).addr.toNat ∧
        WordAt d (off (stepAt t k j).addr 536) 2 (stepAt t k (j + 1)).idx ∧ (stepAt t k (j + 1)).size = 640) ∧
      (j + 1 = (path t k).length → UsizeAt d (stepAt t k j).addr 0) := by
  obtain ⟨hc, -, -, -⟩ := path_chain t h k none hF
  obtain ⟨hhead, hidx, h640⟩ := chain_get hc j hj
  have hmem : stepAt t k j ∈ path t k := by rw [stepAt_eq hj]; exact List.getElem_mem hj
  rw [← stepAt_eq hj] at hidx
  refine ⟨path_blk hmem, path_size t k _ hmem, by rw [stepAt_eq hj]; exact hhead.1,
    by rw [stepAt_eq hj]; exact hhead.2.1, hidx, fun hj1 => ?_, fun hj1 => ?_⟩
  · rw [dite_eq_left hj1] at hhead
    obtain ⟨-, -, h1, h2⟩ := hhead
    rw [stepAt_eq hj, stepAt_eq hj1]
    exact ⟨h1, h2, h640 hj1⟩
  · rw [dite_eq_right (show ¬(j + 1 < (path t k).length) by omega)] at hhead
    rw [stepAt_eq hj]
    exact hhead.2.2

/-- **The climb at the path's node `j + 1`**: an entry after its edge, it is the entry's node `s`;
none, the climb goes on. -/
theorem climb_at {pre : List Step} {s : Step} {post : List Step} (hsp : Split d t h k pre s post) {j : Nat}
    (hj : j < pre.length) :
    ((stepAt t k (j + 1)).idx < (stepAt t k (j + 1)).len → pre.length = j + 1 ∧ stepAt t k (j + 1) = s) ∧
      ((stepAt t k (j + 1)).len ≤ (stepAt t k (j + 1)).idx → j + 1 < pre.length) := by
  have hl := split_len hsp
  have hj1 : j + 1 < (path t k).length := by omega
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hpj : pre.length = j + 1 := by
      by_contra hne
      have h' := (split_get hsp.1).2 (j + 1) (by omega)
      rw [List.getElem?_eq_getElem hj1, ← stepAt_eq hj1] at h'
      have := hsp.2.1 _ (List.mem_of_getElem? h'.symm)
      omega
    exact ⟨hpj, by rw [← hpj]; exact stepAt_pre hsp.1⟩
  · by_contra hne
    have hpj : pre.length = j + 1 := by omega
    have := hsp.2.2.1
    rw [← stepAt_pre hsp.1, hpj] at this
    omega

/-- **The entry's node**: a node of the tree, its entry, at most eleven keys; above a climb, 640
bytes. -/
theorem s_info (hF : FrontAt d h none t k) {pre : List Step} {s : Step} {post : List Step}
    (hsp : Split d t h k pre s post) :
    s.blk ∈ nodeBlocks t ∧ 544 ≤ s.size ∧ s.idx < s.len ∧ s.len ≤ 11 ∧ (pre ≠ [] → s.size = 640) := by
  have hl := split_len hsp
  have hpl : pre.length < (path t k).length := by omega
  have hsa := stepAt_pre hsp.1
  obtain ⟨hb, hsz, h11, -⟩ := step_info hF hpl
  rw [hsa] at hb hsz h11
  refine ⟨hb, hsz, hsp.2.2.1, h11, fun hne => ?_⟩
  have hpos := List.length_pos_of_ne_nil hne
  have := ((step_info hF (j := pre.length - 1) (by omega)).2.2.2.2.2.1 (by omega)).2.2
  rwa [show pre.length - 1 + 1 = pre.length by omega, hsa] at this

end

/-- **The edge after the entry**: the descent to the next leaf edge starts at its word, in the entry's
node. -/
theorem slot_of_split {d : DataMem} {t : Node} {h k : Nat} {pre : List Step} {s : Step} {post : List Step}
    (hsp : Split d t h k pre s post) (hne : pre ≠ []) (hsb : s.blk ∈ nodeBlocks t) (hsz : s.size = 640)
    (hlt : s.idx < s.len) (hl11 : s.len ≤ 11) :
    SlotD d (nodeBlocks t) [] (frontEdge t (k + 1)) pre.length
      (s.addr + BitVec.ofNat 64 (544 + 8 * (s.idx + 1))) := by
  obtain ⟨c, hcu, hcs, hcf, hcb⟩ := hsp.2.2.2.2.2.2 hne
  exact ⟨List.length_pos_of_ne_nil hne, ⟨s.blk, ⟨hsb, List.not_mem_nil⟩, 544 + 8 * (s.idx + 1),
    by simp only [Step.blk, hsz]; omega, rfl⟩, c, _, hcu, hcs, hcf.symm,
    fun b hb => ⟨rest_node (hcb b hb), List.not_mem_nil⟩⟩

/-! ## The entry's bounds and the descent's facts -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64}
  {st st' : MachineState}

/-- **`kv`'s bounds**: three times the index below 31, `288(%rsp)` 16-byte aligned. -/
theorem kv_bd (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {g'' : Nat → BitVec 64}
    {d : MachineData} (h17 : g'' 17 = rspOf m0 - BitVec.ofNat 64 368) (h34 : (g'' 34).toNat < 31) :
    ∀ q ∈ kv.bounds, (q.1.eval (kv.envAt k g'' d)).toNat < q.2 := by
  obtain ⟨hS0, -⟩ := (ctx hpre hS).stack
  have h16 := (pre_parts hpre).2.2.1
  have hb : (kv.envAt k g'' d).base 0 = rspOf m0 - BitVec.ofNat 64 368 := by
    rw [Env.base_eq (region_get (k := k) (g' := g'') (d := d) (c := kv) (by decide) (i := 0) (by decide))]
    exact h17
  have hlo := rsp_sub (x := rspOf m0) (n := 368) (by omega)
  intro q hq
  simp only [kv, mk, aligned, alignFactAt, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact h34
  · show (BinOp.apply .and .W64 ((kv.envAt k g'' d).base 0 + BitVec.ofInt 64 296) (BitVec.ofNat 64 15)).toNat < 1
    rw [and15_toNat, hb, show BitVec.ofInt 64 296 = BitVec.ofNat 64 296 from rfl,
      toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
    omega

/-- `BaseE` across a leaf that writes nothing, its ghosts 22, 31, 32, 33 kept. -/
theorem baseE_leaf (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hcA : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) (hw : writesWithin Sy [] = true)
    {t : Node} {h kk : Nat} {pre : List Step} {s : Step} {post : List Step}
    (hB : BaseE rt σ0 m0 f g tf tg t h kk pre s post g' st.data) {g'' : Nat → BitVec 64}
    (hg : ∀ j, j = 22 ∨ j = 31 ∨ j = 32 ∨ j = 33 → g'' j = g' j) :
    BaseE rt σ0 m0 f g tf tg t h kk pre s post g'' st'.data := by
  obtain ⟨hB0, hsp, hne, h32, h33, h31⟩ := hB
  exact ⟨base_leaf hpre hS hA hcA hm hw hB0 (hg 22 (by omega)), hsp, hne,
    by rw [hg 32 (by omega)]; exact h32, by rw [hg 33 (by omega)]; exact h33,
    by rw [hg 31 (by omega)]; exact h31⟩

end

/-! ## The walks -/

sym_walk wLt := run code jt cuts lt.i lt.S
sym_walk wO1 := run code jt cuts o1.i o1.S
sym_walk wAc := run code jt cuts ac.i ac.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

local notation "Out0" => Out 368 (xs0 m0 tf) σ0 S m0

/-- **The front edge's leaf** (region 6, `x` its edge's index): the path's node 0, its key count
compared. -/
theorem leaf_next (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 368 Out0 (Hp σ0 m0) A P g' st (rtRel σ0.own))
    (hc : Std0 A = true) {t : Node} {h kk : Nat} (hB : Base rt σ0 m0 f g tf tg t h kk g' st.data)
    {pre : List Step} {s : Step} {post : List Step} (hsp : Split m0.dmem t h kk pre s post)
    (hr6 : (A.regions g')[6]? = some ((frontEdge t kk).1, 544)) {x : Sym}
    (hx : (x.eval (A.envAt k g' st.data)).toNat = (frontEdge t kk).2) :
    ((stepAt t kk 0).addr = (frontEdge t kk).1 ∧ (stepAt t kk 0).idx = (frontEdge t kk).2 ∧
      ((frontEdge t kk).1, 544) ∈ nodeBlocks t ∧ (stepAt t kk 0).len ≤ 11) ∧
    (SBool.cmp .ult .W64 x (.un (.zext .W16) .W32 (.load 6 538 2))).eval (A.envAt k g' st.data) =
      decide ((frontEdge t kk).2 < (stepAt t kk 0).len) := by
  have hF := other_front hB.1 (k := kk) (by have := hB.2.1; omega)
  obtain ⟨ha, hi, hsz, h11, hlen, -⟩ := leaf_facts hF hsp
  have h0 : 0 < (path t kk).length := by have := split_len hsp; omega
  have hb0 : ((frontEdge t kk).1, 544) ∈ nodeBlocks t := by
    have := (step_info hF h0).1; simp only [Step.blk, ha, hsz] at this; exact this
  have hload := other_word hpre hS hA hc hr6 (node_blk hB.1.1 hb0) (o := 538) (o' := 538) (w := 2)
    (by decide) rfl (by simp) (by rw [← ha]; exact hlen) (show _ < 2 ^ (8 * 2) by omega)
  refine ⟨⟨ha, hi, hb0, h11⟩, ?_⟩
  rw [ult_len h11 hload, hx]


/-- `ac` from the front edge's leaf, no entry after its edge: the climb from the path's node 0. -/
theorem ac_of_leaf (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 368 Out0 (Hp σ0 m0) A P g' st (rtRel σ0.own))
    (hc : Std0 A = true) {t : Node} {h kk : Nat} (hB : Base rt σ0 m0 f g tf tg t h kk g' st.data)
    {pre : List Step} {s : Step} {post : List Step} (hsp : Split m0.dmem t h kk pre s post)
    (hr6 : (A.regions g')[6]? = some ((frontEdge t kk).1, 544))
    (hle : (stepAt t kk 0).len ≤ (frontEdge t kk).2) {st' : MachineState} {Sy : SState}
    (hm : Match (A.envAt k g' st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + ac.i))
    (hok : edgeOk2 [(32, .ptr 6 0), (36, .load 6 0 8), (35, .lit 0)] A ac 6 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered [(32, .ptr 6 0), (36, .load 6 0 8), (35, .lit 0)] [] A ac) = true)
    (hww : writesWithin Sy [] = true) :
    At2 k m0 368 Out0 (Hp σ0 m0) ac (PAc rt σ0 m0 f g tf tg)
      (gOf [(32, .ptr 6 0), (36, .load 6 0 8), (35, .lit 0)] (A.envAt k g' st.data)) st' (rtRel σ0.own) := by
  have hF := other_front hB.1 (k := kk) (by have := hB.2.1; omega)
  obtain ⟨ha, hi, hsz, -, -, -, hout⟩ := leaf_facts hF hsp
  have hne := hout (by rw [hi]; exact hle)
  have hl := split_len hsp
  have h1 : 1 < (path t kk).length := by have := List.length_pos_of_ne_nil hne; omega
  obtain ⟨hb0, -, -, -, -, hpar, -⟩ := step_info hF (j := 0) (by omega)
  obtain ⟨hu, -, h640⟩ := hpar h1
  obtain ⟨hb1, -⟩ := step_info hF h1
  have hb0' : ((frontEdge t kk).1, 544) ∈ nodeBlocks t := by
    simp only [Step.blk, ha, hsz] at hb0; exact hb0
  have hload : (A.envAt k g' st.data).load 6 0 8 = (stepAt t kk 1).addr :=
    (node_load hpre hS hA hc hB.1 hb0' hr6 (o := 0) (by simp)
      (by rw [show off (frontEdge t kk).1 0 = (frontEdge t kk).1 from BitVec.add_zero _, ← ha]; exact hu)).trans
      (by simp)
  have g32 : gOf [(32, .ptr 6 0), (36, .load 6 0 8), (35, .lit 0)] (A.envAt k g' st.data) 32 =
      (frontEdge t kk).1 := by rw [gOf_some rfl]; exact ptr_eval hr6
  have g36 : gOf [(32, .ptr 6 0), (36, .load 6 0 8), (35, .lit 0)] (A.envAt k g' st.data) 36 =
      (stepAt t kk 1).addr := by rw [gOf_some rfl]; exact hload
  refine next_oth (B := ac) (P' := PAc rt σ0 m0 f g tf tg) hpre hS hA hc hm hpc rfl rfl hok hcov
    (by decide) (by decide) (fun r hr b n hb => ?_) rfl (fun q hq => by simp [ac, mk] at hq)
    ⟨t, h, kk, pre, s, post, 0, base_leaf hpre hS hA hc hm hww hB (gOf_cut rfl), hsp,
      List.length_pos_of_ne_nil hne, by rw [g32, ha], g36, by rw [gOf_some rfl]; rfl⟩
  rcases reg_two (B := ac) (x := 32) (n0 := 544) (y := 36) (n1 := 544) rfl hr hb with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hb0', 0, by simp, by rw [g32, BitVec.add_zero]⟩
  · exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hb1, 0, by simp [Step.blk, h640],
      by rw [g36, BitVec.add_zero]; rfl⟩

/-- `kv` from the front edge's leaf, an entry after its edge (`x`): the leaf's entry `kk`, the front after
it. -/
theorem kv_of_leaf (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 368 Out0 (Hp σ0 m0) A P g' st (rtRel σ0.own))
    (hc : Std0 A = true) {t : Node} {h kk : Nat} (hB : Base rt σ0 m0 f g tf tg t h kk g' st.data)
    {pre : List Step} {s : Step} {post : List Step} (hsp : Split m0.dmem t h kk pre s post)
    (hlt : (frontEdge t kk).2 < (stepAt t kk 0).len) {σ : List (Nat × Sym)} {st' : MachineState}
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + kv.i))
    (hok : edgeOk2 σ A kv 6 Sy [] = true) (hcov : (A.dirty ++ []).all (covered σ [] A kv) = true)
    (hww : writesWithin Sy [] = true) (h17 : σ.lookup 17 = none) (h5 : σ.lookup 5 = none)
    (h22 : σ.lookup 22 = none)
    (g32 : gOf σ (A.envAt k g' st.data) 32 = (frontEdge t kk).1)
    (g33 : (gOf σ (A.envAt k g' st.data) 33).toNat = (frontEdge t kk).2)
    (g34 : (gOf σ (A.envAt k g' st.data) 34).toNat = 3 * (frontEdge t kk).2)
    (g23 : gOf σ (A.envAt k g' st.data) 23 = (frontEdge t kk).1)
    (g24 : (gOf σ (A.envAt k g' st.data) 24).toNat = (frontEdge t kk).2 + 1) :
    At2 k m0 368 Out0 (Hp σ0 m0) kv (PKv rt σ0 m0 f g tf tg) (gOf σ (A.envAt k g' st.data)) st' (rtRel σ0.own) := by
  have hF := other_front hB.1 (k := kk) (by have := hB.2.1; omega)
  obtain ⟨ha, hi, hsz, h11, -, hin, -⟩ := leaf_facts hF hsp
  obtain ⟨rfl, rfl⟩ := hin (by rw [hi]; exact hlt)
  obtain ⟨hb0, -⟩ := step_info hF (j := 0) (by have := split_len hsp; omega)
  have hb0' : ((frontEdge t kk).1, 544) ∈ nodeBlocks t := by
    simp only [Step.blk, ha, hsz] at hb0; exact hb0
  obtain ⟨-, -, -, hkv, -, hfe, -⟩ := hsp
  refine next_oth (B := kv) (P' := PKv rt σ0 m0 f g tf tg) hpre hS hA hc hm hpc h17 h5 hok hcov
    (by decide) (by decide) (fun r hr b n hb => ?_) rfl
    (kv_bd hpre hS (by rw [gOf_cut h17]; exact (base0 hA hc).1) (by rw [g34]; omega))
    ⟨t, h, kk, base_leaf hpre hS hA hc hm hww hB (gOf_cut h22), ?_, by rw [g34, g33], ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := kv) (x := 32) (n0 := 544) rfl hr hb
    exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hb0', 0, by simp, by rw [g32, BitVec.add_zero]⟩
  · rw [hkv, g32, g33, ← ha, ← hi]
  · rw [hfe rfl, g23, g24, ha, hi]

/-- **The first leaf**: its first entry, or the climb. -/
theorem lt_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) lt (PLt rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      (At2 k m0 368 Out0 (Hp σ0 m0) kv (PKv rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .kv g'' < μ .lt g') ∨
      (At2 k m0 368 Out0 (Hp σ0 m0) ac (PAc rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .ac g'' < μ .lt g')) st := by
  have hS' : 368 ≤ S := by unfold addScaledStack at hS; omega
  obtain ⟨t, h, hB, hfe⟩ := hA.p
  have hc : Std0 lt = true := by decide
  obtain ⟨pre, s, post, hsp⟩ := path_split t h 0 none (other_front hB.1 (Nat.zero_le _)) hB.2.1
  have hr6 : (lt.regions g')[6]? = some ((frontEdge t 0).1, 544) := by rw [hfe]; rfl
  have hr6' : (lt.envAt k g' st.data).regions[6]? = some ((frontEdge t 0).1, 544) := hr6
  obtain ⟨⟨ha, hi, hb0, h11⟩, hult⟩ := leaf_next hpre hS' hA hc hB hsp hr6 (x := .lit 0)
    (by rw [hfe]; rfl)
  have hp6 : (Sym.ptr 6 0).eval (lt.envAt k g' st.data) = (frontEdge t 0).1 := ptr_eval hr6'
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLt ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- its first entry
    have hlt : (frontEdge t 0).2 < (stepAt t 0 0).len := by
      have a := hcd.1; dsimp only at a; rw [hult] at a; simpa using a
    refine .done _ ⟨_, .inl ⟨kv_of_leaf (σ := [(32, .ptr 6 0), (33, .lit 0), (34, .lit 0), (23, .ptr 6 0),
      (24, .lit 1)]) hpre hS' hA hc hB hsp hlt hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel)
      rfl rfl rfl (by rw [gOf_some rfl]; exact hp6) (by rw [gOf_some rfl, hfe]; rfl)
      (by rw [gOf_some rfl, hfe]; rfl) (by rw [gOf_some rfl]; exact hp6) (by rw [gOf_some rfl, hfe]; rfl), mu_rank rfl
          (by simp [Pos.Ok]) (by decide)⟩⟩
  · -- the climb
    have hle : (stepAt t 0 0).len ≤ (frontEdge t 0).2 := by
      have a := hcd.1; dsimp only at a; rw [hult] at a; simpa using a
    exact .done _ ⟨_, .inr ⟨ac_of_leaf hpre hS' hA hc hB hsp hr6 hle hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel), mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩⟩

/-- **The next entry**: at the front edge's leaf, its entry after the edge, or the climb; the leaf is
not null. -/
theorem o1_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) o1 (PO1 rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      (At2 k m0 368 Out0 (Hp σ0 m0) kv (PKv rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .kv g'' < μ .o1 g') ∨
      (At2 k m0 368 Out0 (Hp σ0 m0) ac (PAc rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .ac g'' < μ .o1 g')) st := by
  have hS' : 368 ≤ S := by unfold addScaledStack at hS; omega
  obtain ⟨t, h, kk, hB, -, hfe⟩ := hA.p
  have hc : Std0 o1 = true := by decide
  obtain ⟨pre, s, post, hsp⟩ := path_split t h kk none (other_front hB.1 (by have := hB.2.1; omega)) hB.2.1
  have hr6 : (o1.regions g')[6]? = some ((frontEdge t kk).1, 544) := by rw [hfe]; rfl
  have hr6' : (o1.envAt k g' st.data).regions[6]? = some ((frontEdge t kk).1, 544) := hr6
  have h24 : ((Sym.var 24).eval (o1.envAt k g' st.data)).toNat = (frontEdge t kk).2 := by rw [hfe]; rfl
  obtain ⟨⟨ha, hi, hb0, h11⟩, hult⟩ := leaf_next hpre hS' hA hc hB hsp hr6 h24
  have hp6 : (Sym.ptr 6 0).eval (o1.envAt k g' st.data) = (frontEdge t kk).1 := ptr_eval hr6'
  have hnz : (frontEdge t kk).1 ≠ 0 :=
    (blk_ok hpre (List.mem_append_right _ (node_blk hB.1.1 hb0))).2.2.2.2.2
  have hz := c_zero (env := o1.envAt k g' st.data) (x := .ptr 6 0)
  rw [hp6, decide_eq_false fun h0 => hnz (BitVec.eq_of_toNat_eq (by simpa using h0))] at hz
  have hidx : (frontEdge t kk).2 ≤ 11 := by
    have := (step_info (other_front hB.1 (k := kk) (by have := hB.2.1; omega)) (j := 0)
      (by have := split_len hsp; omega)).2.2.2.2.1
    rw [hi] at this; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wO1
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_,
    fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · have a := hcd.2.1; dsimp only at a; rw [hz] at a; cases a
  · have a := hcd.2.2.2.1; dsimp only at a; rw [hz] at a; cases a
  · have a := hcd.2.2.2.1; dsimp only at a; rw [hz] at a; cases a
  · have a := hcd.2.2.1; dsimp only at a; rw [hz] at a; cases a
  · -- the climb
    have hle : (stepAt t kk 0).len ≤ (frontEdge t kk).2 := by
      have a := hcd.1; dsimp only at a; rw [sb_not, hult] at a; simpa using a
    exact .done _ ⟨_, .inr ⟨ac_of_leaf hpre hS' hA hc hB hsp hr6 hle hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel), mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩⟩
  · -- the leaf's entry
    have hlt : (frontEdge t kk).2 < (stepAt t kk 0).len := by
      have a := hcd.1; dsimp only at a; rw [sb_not, hult] at a; simpa using a
    have e24 : (g' 24).toNat = (frontEdge t kk).2 := h24
    refine .done _ ⟨_, .inl ⟨kv_of_leaf (σ := [(32, .ptr 6 0), (33, .var 24),
      (34, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 24) (.lit 2))), (23, .ptr 6 0),
      (24, .bin .add .W64 (.var 24) (.lit 1))]) hpre hS' hA hc hB hsp hlt hm hpc (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl rfl rfl (by rw [gOf_some rfl]; exact hp6)
      (by rw [gOf_some rfl]; exact h24)
      (by rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [triple_toNat (by omega), e24])
      (by rw [gOf_some rfl]; exact hp6)
      (by rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [add_one (by omega), e24]), mu_rank rfl
          (by simp [Pos.Ok]) (by decide)⟩⟩

/-- **The climb** at the path's node `j`: its parent's edge has no entry after it, climb on; else the
parent is the entry's node, and the descent to the next leaf edge starts at the edge after the entry, by
8 or a step at a time. Past the root (`unwrap_failed`) is unreachable. -/
theorem ac_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) ac (PAc rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      (At2 k m0 368 Out0 (Hp σ0 m0) ac (PAc rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .ac g'' < μ .ac g') ∨
      (At2 k m0 368 Out0 (Hp σ0 m0) (ex 0) (PEx rt σ0 m0 f g tf tg 0) g'' st' (rtRel σ0.own) ∧
        μ (.ex 0) g'' < μ .ac g') ∨
      (At2 k m0 368 Out0 (Hp σ0 m0) ed (PEd rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .ed g'' < μ .ac g')) st := by
  have hS' : 368 ≤ S := by unfold addScaledStack at hS; omega
  obtain ⟨t, h, kk, pre, s, post, j, hB, hsp, hj, h32, h36, h35⟩ := hA.p
  have hc : Std0 ac = true := by decide
  have hF := other_front hB.1 (k := kk) (by have := hB.2.1; omega)
  have hl := split_len hsp
  have hlen := (path_chain t h kk none hF).2.1
  have hh := hB.1.2.2.1.1
  have hj0 : j < (path t kk).length := by omega
  have hj1 : j + 1 < (path t kk).length := by omega
  obtain ⟨hbj, hszj, -, -, -, hparj, -⟩ := step_info hF hj0
  obtain ⟨-, hw536, -⟩ := hparj hj1
  obtain ⟨hbj1, hsz1, hl11, hw538, hidx1, hpar1, -⟩ := step_info hF hj1
  have hr6 : (ac.regions g')[6]? = some ((stepAt t kk j).blk.1, 544) := by
    show some (g' 32, 544) = _; rw [h32]; rfl
  have hr7 : (ac.regions g')[7]? = some ((stepAt t kk (j + 1)).blk.1, 544) := by
    show some (g' 36, 544) = _; rw [h36]; rfl
  have hr7' : (ac.envAt k g' st.data).regions[7]? = some ((stepAt t kk (j + 1)).blk.1, 544) := hr7
  have l536 := other_word hpre hS' hA hc hr6 (node_blk hB.1.1 hbj) (o := 536) (o' := 536) (w := 2)
    (by decide) rfl (by simp only [Step.blk]; omega) hw536 (show _ < 2 ^ (8 * 2) by omega)
  have l538 := other_word hpre hS' hA hc hr7 (node_blk hB.1.1 hbj1) (o := 538) (o' := 538) (w := 2)
    (by decide) rfl (by simp only [Step.blk]; omega) hw538 (show _ < 2 ^ (8 * 2) by omega)
  have hz16 := zext16 (v := (stepAt t kk (j + 1)).idx) (by omega)
  have hult : (SBool.cmp .ult .W16 (.un (.zext .W16) .W32 (.load 6 536 2)) (.load 7 538 2)).eval
      (ac.envAt k g' st.data) = decide ((stepAt t kk (j + 1)).idx < (stepAt t kk (j + 1)).len) := by
    simp only [SBool.eval, Sym.eval, l536, l538, hz16]; exact cmp_ult16 (by omega) (by omega)
  have hp7 : (Sym.ptr 7 0).eval (ac.envAt k g' st.data) = (stepAt t kk (j + 1)).addr := ptr_eval hr7'
  have hnz : (stepAt t kk (j + 1)).addr ≠ 0 :=
    (blk_ok hpre (List.mem_append_right _ (node_blk hB.1.1 hbj1))).2.2.2.2.2
  have hz := c_zero (env := ac.envAt k g' st.data) (x := .ptr 7 0)
  rw [hp7, decide_eq_false fun h0 => hnz (BitVec.eq_of_toNat_eq (by simpa using h0))] at hz
  have e1 : (BinOp.apply .add .W64 (g' 35) (BitVec.ofNat 64 1)).toNat = j + 1 := by
    rw [add_one (by omega), h35]
  have cz := c_zero (env := ac.envAt k g' st.data) (x := .bin .add .W64 (.var 35) (.lit 1))
  have c8 := c_lt8 (env := ac.envAt k g' st.data) (x := .bin .add .W64 (.var 35) (.lit 1))
  have c7 := c_and7 (env := ac.envAt k g' st.data) (x := .bin .add .W64 (.var 35) (.lit 1))
  simp only [Sym.eval, envAt_vars, e1] at cz c8 c7
  -- the edge after the entry, when the parent is the entry's node
  have hslot : ∀ hlt : (stepAt t kk (j + 1)).idx < (stepAt t kk (j + 1)).len,
      (Sym.bin .add .W64 (.lit 552) (.bin .add .W64 (.ptr 7 0)
        (.bin .mul .W64 (.un (.zext .W16) .W32 (.load 6 536 2)) (.lit 8)))).eval (ac.envAt k g' st.data) =
        s.addr + BitVec.ofNat 64 (544 + 8 * (s.idx + 1)) := fun hlt => by
    obtain ⟨-, hys⟩ := (climb_at hsp hj).1 hlt
    simp only [Sym.eval]
    rw [show (ac.envAt k g' st.data).base 7 + BitVec.ofInt 64 0 = _ from hp7, l536, hz16, slot_addr, hys]
  have hidx : ∀ hlt : (stepAt t kk (j + 1)).idx < (stepAt t kk (j + 1)).len,
      ((Sym.un (.zext .W16) .W32 (.load 6 536 2)).eval (ac.envAt k g' st.data)).toNat = s.idx := fun hlt => by
    obtain ⟨-, hys⟩ := (climb_at hsp hj).1 hlt
    simp only [Sym.eval]
    rw [l536, hz16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hys]
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wAc
    ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- past the root: unreachable
    have a := hcd.1; dsimp only at a; rw [hz] at a; cases a
  · -- climb on
    have hge : (stepAt t kk (j + 1)).len ≤ (stepAt t kk (j + 1)).idx := by
      have a := hcd.1; dsimp only at a; rw [sb_not, hult] at a; simpa using a
    have hlt2 := (climb_at hsp hj).2 hge
    have hj2 : j + 1 + 1 < (path t kk).length := by omega
    obtain ⟨hu1, -, h640'⟩ := hpar1 hj2
    obtain ⟨hbj2, -⟩ := step_info hF hj2
    have l0 : (ac.envAt k g' st.data).load 7 0 8 = (stepAt t kk (j + 1 + 1)).addr :=
      (node_load hpre hS' hA hc hB.1 hbj1 hr7 (o := 0) (by simp only [Step.blk]; omega)
        (by rw [show off (stepAt t kk (j + 1)).blk.1 0 = (stepAt t kk (j + 1)).addr from BitVec.add_zero _]
            exact hu1)).trans (by simp)
    have g32 : gOf [(32, .ptr 7 0), (36, .load 7 0 8), (35, .bin .add .W64 (.var 35) (.lit 1))]
        (ac.envAt k g' st.data) 32 = (stepAt t kk (j + 1)).addr := by rw [gOf_some rfl]; exact hp7
    have g36 : gOf [(32, .ptr 7 0), (36, .load 7 0 8), (35, .bin .add .W64 (.var 35) (.lit 1))]
        (ac.envAt k g' st.data) 36 = (stepAt t kk (j + 1 + 1)).addr := by rw [gOf_some rfl]; exact l0
    refine .done _ ⟨_, .inl ⟨next_oth (B := ac) (P' := PAc rt σ0 m0 f g tf tg)
      (σ := [(32, .ptr 7 0), (36, .load 7 0 8), (35, .bin .add .W64 (.var 35) (.lit 1))])
      hpre hS' hA hc hm hpc rfl rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (fun r hr b n hb => ?_) rfl (fun q hq => by simp [ac, mk] at hq)
      ⟨t, h, kk, pre, s, post, j + 1, base_leaf hpre hS' hA hc hm (by decide +kernel) hB (gOf_cut rfl), hsp,
        hlt2, g32, g36, by rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; exact e1⟩, mu_loc rfl rfl
            (by simp only [loc, upC]; rw [gOf_some (j := 35) rfl]; simp only [Sym.eval, envAt_vars]; rw
                [e1, h35]; have := (g' 35).isLt; omega)⟩⟩
    rcases reg_two (B := ac) (x := 32) (n0 := 544) (y := 36) (n1 := 544) rfl hr hb with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hbj1, 0, by simp only [Step.blk]; omega,
        by rw [g32, BitVec.add_zero]; rfl⟩
    · exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hbj2, 0, by simp [Step.blk, h640'],
        by rw [g36, BitVec.add_zero]; rfl⟩
  · -- the entry's node at height 0: unreachable
    have a := hcd.1; dsimp only at a; rw [cz] at a; simp at a
  · -- the descent by 8
    have a1 := hcd.1; have a2 := hcd.2.1; have a4 := hcd.2.2.2.1
    dsimp only at a1 a2 a4
    rw [sb_not, c8] at a1; rw [c7] at a2; rw [sb_not, hult] at a4
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Bool.not_eq_false'] at a1 a2 a4
    obtain ⟨hpj, hys⟩ := (climb_at hsp hj).1 a4
    have hne : pre ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨hsb, -, hslt, hs11, hs640⟩ := s_info hF hsp
    have hsd := slot_of_split hsp hne hsb (hs640 hne) hslt hs11
    refine .done _ ⟨_, .inr (.inl ⟨next_oth (B := ex 0) (P' := PEx rt σ0 m0 f g tf tg 0)
      (σ := [(32, .ptr 7 0), (33, .un (.zext .W16) .W32 (.load 6 536 2)), (36, .bin .add .W64 (.lit 552)
        (.bin .add .W64 (.ptr 7 0) (.bin .mul .W64 (.un (.zext .W16) .W32 (.load 6 536 2)) (.lit 8)))),
        (35, .bin .add .W64 (.var 35) (.lit 1)), (31, .bin .add .W64 (.var 35) (.lit 1))])
      hpre hS' hA hc hm hpc rfl rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (fun r hr b n hb => ?_) rfl (fun q hq => by simp [ex, mk] at hq)
      ⟨t, h, kk, pre, s, post, ⟨base_leaf hpre hS' hA hc hm (by decide +kernel) hB (gOf_cut rfl), hsp, hne,
          by rw [gOf_some rfl, hp7, hys], by rw [gOf_some rfl]; exact hidx a4,
          by rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [e1, hpj]⟩,
        by rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [e1]; omega,
        by rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [e1]; omega,
        by simp only [↓reduceIte]; rw [gOf_some (j := 36) rfl, hslot a4, gOf_some (j := 35) rfl]; simp only
            [Sym.eval, envAt_vars]
           rw [e1, ← hpj]; exact hsd⟩, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)⟩
    obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := ex 0) (x := 36) (n0 := 8) rfl hr hb
    exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hsb, 544 + 8 * (s.idx + 1),
      by simp only [Step.blk, hs640 hne]; omega, by rw [gOf_some rfl, hslot a4]; rfl⟩
  · -- below 8 and a multiple of 8, not zero: unreachable
    have a1 := hcd.1; have a2 := hcd.2.1; have a3 := hcd.2.2.1
    dsimp only at a1 a2 a3
    rw [sb_not, c8] at a1; rw [c7] at a2; rw [cz] at a3
    simp only [decide_eq_false_iff_not, decide_eq_true_eq, Bool.not_eq_false'] at a1 a2 a3
    omega
  · -- the descent a step at a time
    have a1 := hcd.1; have a3 := hcd.2.2.1
    dsimp only at a1 a3
    rw [c7] at a1; rw [sb_not, hult] at a3
    simp only [decide_eq_false_iff_not, decide_eq_true_eq, Bool.not_eq_false'] at a1 a3
    obtain ⟨hpj, hys⟩ := (climb_at hsp hj).1 a3
    have hne : pre ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨hsb, -, hslt, hs11, hs640⟩ := s_info hF hsp
    have hsd := slot_of_split hsp hne hsb (hs640 hne) hslt hs11
    refine .done _ ⟨_, .inr (.inr ⟨next_oth (B := ed) (P' := PEd rt σ0 m0 f g tf tg)
      (σ := [(32, .ptr 7 0), (33, .un (.zext .W16) .W32 (.load 6 536 2)), (36, .bin .add .W64 (.lit 552)
        (.bin .add .W64 (.ptr 7 0) (.bin .mul .W64 (.un (.zext .W16) .W32 (.load 6 536 2)) (.lit 8)))),
        (35, .lit 0), (34, .bin .and .W64 (.bin .add .W64 (.var 35) (.lit 1)) (.lit 7)),
        (31, .bin .add .W64 (.var 35) (.lit 1))])
      hpre hS' hA hc hm hpc rfl rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (fun r hr b n hb => ?_) rfl (fun q hq => by simp [ed, mk] at hq)
      ⟨t, h, kk, pre, s, post, ⟨base_leaf hpre hS' hA hc hm (by decide +kernel) hB (gOf_cut rfl), hsp, hne,
          by rw [gOf_some rfl, hp7, hys], by rw [gOf_some rfl]; exact hidx a3,
          by rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [e1, hpj]⟩,
        by rw [gOf_some rfl, gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [and7_toNat, e1]
           show 0 % 2 ^ 64 < _; omega,
        by rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [and7_toNat, e1, hpj],
        by rw [gOf_some (j := 36) rfl, hslot a3, gOf_some (j := 35) rfl]; show SlotD _ _ _ _ (pre.length - 0 % 2 ^ 64) _
           rw [Nat.zero_mod, Nat.sub_zero]; exact hsd⟩, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)⟩
    obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := ed) (x := 36) (n0 := 8) rfl hr hb
    exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hsb, 544 + 8 * (s.idx + 1),
      by simp only [Step.blk, hs640 hne]; omega, by rw [gOf_some rfl, hslot a3]; rfl⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
