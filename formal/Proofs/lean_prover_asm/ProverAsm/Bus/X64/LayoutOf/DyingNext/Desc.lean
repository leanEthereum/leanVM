module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Edge

/-!
# `dying_next`: a step of a descent

A descent's node (`NodeD`) at height `r + 1` holds its first child at 544 (`nodeD_succ`), which
leads to the same leaf edge at height `r`; at height `0` the node is that edge's leaf
(`nodeD_zero`). `desc_step`: a leaf of one load `movq 544(%node), %node` and no write, from a cut
with the node as region 4 to a cut with the child as region 4: shared by the descents' loops by 8
(`rx`, `zx`, `nx`), each cut instantiating it with its own walk and checks.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables
open ProverX64V3Clmul.Verifier.FieldEDyingNext

/-! ## Descents' nodes -/

section
variable {D : DataMem} {bs F : List (BitVec 64 × Nat)} {tgt : BitVec 64 × Nat}

/-- **A step down** from a descent's node at height `r + 1`: its block (640 bytes) is live, its first
child's address at 544, a descent's node at height `r`, whose block is live, of 640 bytes above a
leaf. -/
theorem nodeD_succ {r : Nat} {a : BitVec 64} (h : NodeD D bs F tgt (r + 1) a) :
    Live bs F (a, 640) ∧ ∃ a', UsizeAt D (off a 544) a'.toNat ∧ NodeD D bs F tgt r a' ∧
      Live bs F (a', if r = 0 then 544 else 640) := by
  obtain ⟨c, par, rfl, hS, ht, hL⟩ := h
  obtain ⟨-, hd⟩ := descend hS
  obtain ⟨c', h1, h2, h3, h4, h5⟩ := hd (by omega)
  refine ⟨hL _ h5, c'.addr, h1, ⟨c', _, rfl, h2, h3 ▸ ht, fun b hb => hL b (h4 b hb)⟩, ?_⟩
  simp only [Nat.add_sub_cancel] at h2
  obtain ⟨hd0, hd1⟩ := descend h2
  split
  · exact hL _ (h4 _ (hd0 (by assumption)).2)
  · obtain ⟨-, -, -, -, -, h⟩ := hd1 (by omega)
    exact hL _ (h4 _ h)

/-- **At height `0`** the node is the leaf of the target edge, at its first edge. -/
theorem nodeD_zero {a : BitVec 64} (h : NodeD D bs F tgt 0 a) : tgt = (a, 0) ∧ Live bs F (a, 544) := by
  obtain ⟨c, par, rfl, hS, ht, hL⟩ := h
  obtain ⟨hd0, -⟩ := descend hS
  obtain ⟨h1, h2⟩ := hd0 rfl
  exact ⟨ht ▸ h1, hL _ h2⟩

/-- A descent's node in agreeing memory is one. -/
theorem nodeD_mono {bs' F' : List (BitVec 64 × Nat)} (hL : ∀ b, Live bs F b → Live bs' F' b)
    {r : Nat} {a : BitVec 64} (h : NodeD D bs F tgt r a) : NodeD D bs' F' tgt r a := by
  obtain ⟨c, par, h1, h2, h3, h4⟩ := h
  exact ⟨c, par, h1, h2, h3, fun b hb => hL b (h4 b hb)⟩

/-- **A descent's node above a leaf** holds, at 544, the edge word of the next step. -/
theorem slot_next {r : Nat} {a : BitVec 64} (h : NodeD D bs F tgt (r + 1) a) :
    SlotD D bs F tgt (r + 1) (a + BitVec.ofNat 64 544) := by
  obtain ⟨hL, a', h544, ⟨c, par, rfl, hS, ht, hcL⟩, -⟩ := nodeD_succ h
  exact ⟨by omega, ⟨(a, 640), hL, 544, by simp, rfl⟩, c, par, h544, hS, ht, hcL⟩

/-- **An edge word's node** is a descent's node, one step down. -/
theorem slot_node {r : Nat} {a : BitVec 64} (h : SlotD D bs F tgt (r + 1) a) :
    ∃ c : Node, UsizeAt D a c.addr.toNat ∧ NodeD D bs F tgt r c.addr ∧
      ∃ b, Live bs F b ∧ ∃ o, o + 8 ≤ b.2 ∧ a = b.1 + BitVec.ofNat 64 o := by
  obtain ⟨-, hb, c, par, hu, hS, ht, hL⟩ := h
  exact ⟨c, hu, ⟨c, par, rfl, hS, ht, hL⟩, hb⟩

end

/-! ## A leaf that writes nothing -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}
  {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState}

/-- **A leaf that writes nothing** leaves all memory. -/
theorem same_all {Out : BitVec 64 → Prop} (hA : At2 k m0 64 Out Hn A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [] = true) (a : BitVec 64) :
    st'.data.dmem.get? a = st.data.dmem.get? a :=
  hm.sameOutside_within hA.wf hw a fun ⟨_, hq, _⟩ => by cases hq

/-- A `usize` across a leaf that writes nothing. -/
theorem usize_same {Out : BitVec 64 → Prop} (hA : At2 k m0 64 Out Hn A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [] = true) {a : BitVec 64}
    {v : Nat} (h : UsizeAt st.data.dmem a v) : UsizeAt st'.data.dmem a v :=
  UsizeAt.of_eq h fun _ _ => same_all hA hm hw _

/-- **A word of a live block not freed**, loaded at a cut whose region `r` is the block from `o`. -/
theorem load_live {F : List (BitVec 64 × Nat)}
    (hM : Mem rt σ0 m0 fr.blocks F st.data) {b : BitVec 64 × Nat} (hb : Live fr.blocks F b) {r n o v : Nat}
    (hr : (A.regions g)[r]? = some (b.1, n)) (ho : o + 8 ≤ b.2) (h : UsizeAt m0.dmem (off b.1 o) v) :
    (A.envAt k g st.data).load r o 8 = BitVec.ofNat 64 v :=
  load_usize (by rw [base_of (env := A.envAt k g st.data) hr]; exact keep_usize hM hb.1 hb.2 ho h)

omit [Host] in
/-- A ghost `σ` does not give is the cut's. -/
theorem gOf_none [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none, Sym.eval]

/-- A ghost `σ` does not give is the cut's ghost. -/
theorem gOf_cut {σ : List (Nat × Sym)} {c : Cut2} {d : MachineData} {j : Nat} (h : σ.lookup j = none) :
    gOf σ (c.envAt k g d) j = g j :=
  gOf_none h

omit [Host] in
/-- A ghost `σ` gives. -/
theorem gOf_some [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} {v : Sym}
    (h : σ.lookup j = some v) : gOf σ env j = v.eval env := by
  simp only [gOf, sv, h, Option.getD_some]

omit [Host] in
/-- A ghost `σ` gives as a region's base. -/
theorem gOf_ptr [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j r : Nat} {b : BitVec 64} {n : Nat}
    (h : σ.lookup j = some (.ptr r 0)) (hr : env.regions[r]? = some (b, n)) : gOf σ env j = b := by
  rw [gOf_some h]
  show env.base r + BitVec.ofInt 64 0 = b
  rw [Env.base_eq hr]
  exact BitVec.add_zero _

/-- **A leaf of a descent's step**: it loads the node's first child (`σ` gives ghost 19) and writes
nothing; the next cut has the child as region 4, of `nB` bytes. -/
theorem desc_leaf (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (h19 : σ.lookup 19 = some (.load 4 544 8))
    (hσ : σ.all (fun q => q.1 != 17 && q.1 != 5 && q.1 != 4 && q.1 != 18) = true)
    (hok : edgeOk2 σ A B 4 Sy [] = true) (hcov : (A.dirty ++ []).all (covered σ [] A B) = true)
    (hww : writesWithin Sy [] = true) (hA4 : (A.regions g)[4]? = some (g 19, 552))
    (hc : Std A = true) (hB : Std B = true) {nB : Nat} (hB4 : B.rs[4]? = some (19, nB))
    (hlen : B.rs.length = 5) (hborn : B.born = [4]) (hal : B.aliases = []) (hbd : B.bounds = [])
    (hnB : 0 < nB ∧ nB ≤ 552) {F : List (BitVec 64 × Nat)} {tgt : BitVec 64 × Nat} {r : Nat}
    (hND : NodeD m0.dmem fr.blocks F tgt (r + 1) (g 19)) (hn0 : r = 0 → nB ≤ 544)
    (hM : Mem rt σ0 m0 fr.blocks F st.data) (hF : ∀ f ∈ F, f ∈ fr.blocks)
    (hP' : (∀ a, st'.data.dmem.get? a = st.data.dmem.get? a) → Mem rt σ0 m0 fr.blocks F st'.data →
      NodeD m0.dmem fr.blocks F tgt r (gOf σ (A.envAt k g st.data) 19) →
      P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn B P' (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hL, a', h544, hND', hL'⟩ := nodeD_succ hND
  have hg19 : gOf σ (A.envAt k g st.data) 19 = a' := by
    rw [gOf_some h19]
    exact (load_live (A := A) (k := k) hM hL hA4 (by simp) h544).trans (by simp)
  have hM' := mem_leaf hpre hS hA hc hm hww (by decide) hF hM
  refine next_std hA hm hpc hok hal hbd hcov ?_
    (hP' (same_all hA hm hww) hM' (by rw [hg19]; exact hND'))
  refine fresh_mk hpre hS hA hc hm hσ hB hlen hborn hL'.1 hnB.1 (o := 0) ?_ ?_
  · by_cases hr : r = 0 <;> simp only [hr, ↓reduceIte] <;> omega
  · rw [Cut.regions_get, hB4]
    simp [hg19]

/-- **One step of a descent** whose walk is the one leaf. -/
theorem desc_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn A P g st) {Sy : SState}
    (hw : run code (jumpTable code) cuts A.i A.S = some [⟨[], Sy, .at B.i⟩])
    (hok : edgeOk2 [(19, .load 4 544 8)] A B 4 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered [(19, .load 4 544 8)] [] A B) = true)
    (hww : writesWithin Sy [] = true) (hA4 : (A.regions g)[4]? = some (g 19, 552))
    (hc : Std A = true) (hB : Std B = true) {nB : Nat} (hB4 : B.rs[4]? = some (19, nB))
    (hlen : B.rs.length = 5) (hborn : B.born = [4]) (hal : B.aliases = []) (hbd : B.bounds = [])
    (hnB : 0 < nB ∧ nB ≤ 552) {F : List (BitVec 64 × Nat)} {tgt : BitVec 64 × Nat} {r : Nat}
    (hND : NodeD m0.dmem fr.blocks F tgt (r + 1) (g 19)) (hn0 : r = 0 → nB ≤ 544)
    (hM : Mem rt σ0 m0 fr.blocks F st.data) (hF : ∀ f ∈ F, f ∈ fr.blocks)
    (hP' : ∀ (g' : Nat → BitVec 64) (d' : MachineData), (∀ a, d'.dmem.get? a = st.data.dmem.get? a) →
      Mem rt σ0 m0 fr.blocks F d' → (∀ j, j ≠ 19 → g' j = g j) →
      NodeD m0.dmem fr.blocks F tgt r (g' 19) → P' g' d') :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn B P' g' st' ∧
      ∀ j, j ≠ 19 → g' j = g j) st := by
  have hg : ∀ j, j ≠ 19 → gOf [(19, .load 4 544 8)] (A.envAt k g st.data) j = g j := fun j hj =>
    gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hj])
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, ?_, hg⟩, trivial⟩
  exact desc_leaf hpre hS hA hm hpc (by simp) (by decide) hok hcov hww hA4 hc hB hB4 hlen hborn hal hbd
    hnB hND hn0 hM hF fun hs hM' hN => hP' _ _ hs hM' hg hN

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
