module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Entry

/-!
# `drop_glue::<[Form]>`: an edge between two cuts

`next_df`: `At2.next` between two of the function's cuts (no bounds), the frame grown by `covered`.
A cut's regions past the frame and the GOT slot are new at an edge: a range of a tree block (born,
`fresh_tree`) or the form `i`'s bytes in the slice (`fresh_slice`). `tree_facts`, `slice_facts`: a
tree block's and the slice's facts from the precondition.
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (inRange_off apart_symm)
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A leaf at a cut** of the function: `B` has no bounds; the frame grows by `covered`. -/
theorem next_df (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) A P g st (dRel σ0 ns)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hbd : B.bounds = [])
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hfr : Fresh2 m0 st'.data (Out 80 (treeBlocks ns) σ0 S m0) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) B P' (gOf σ (A.envAt k g st.data)) st' (dRel σ0 ns) :=
  hA.next hm hpc hok hfr hal (fun q hq => by rw [hbd] at hq; cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) .inr) hP

/-- **A tree block**: live at the entry, data memory, not wrapping, not at `0`, apart from the
stack. -/
theorem tree_facts (hpre : DropFormsPre rt S σ0 fs ns m0) {t : BitVec 64 × Nat} (ht : t ∈ treeBlocks ns) :
    t ∈ σ0.live ∧ Mapped m0.dmem t.1 t.2 ∧ t.1.toNat + t.2 ≤ 2 ^ 64 ∧ t.1.toNat ≠ 0 ∧
      Apart t.1 t.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
  obtain ⟨hrt, -, -, -, -, hbl, -⟩ := pre_parts hpre
  obtain ⟨hlive, hmap, hnw⟩ := hbl t ht
  have h0 := (hrt.2.2.1.2.2 t hlive).2.2.1
  exact ⟨hlive, hmap, hnw, fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h)),
    (pre_apart hpre).2.2.2.1 t ht⟩

/-- **A range of a tree block, new at a cut** `B` whose regions from `p` on are born, read-only
ranges of tree blocks, and whose only region not read-only is the frame. -/
theorem fresh_tree (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S) {g' : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} {d : MachineData} (hM : MemL rt σ0 m0 ns L d)
    (h0 : (B.regions g')[0]? = some (rspOf m0 - BitVec.ofNat 64 80, 88))
    (hnro : ∀ r, r < B.rs.length → r ∉ B.ro → r = 0) {p : Nat}
    (hreg : ∀ r, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → r ∈ B.born ∧ r ∈ B.ro ∧
      0 < n ∧ ∃ t ∈ L, ∃ o, o + n ≤ t.2 ∧ b = t.1 + BitVec.ofNat 64 o) :
    Fresh2 m0 d (Out 80 (treeBlocks ns) σ0 S m0) B g' p := by
  have hC := ctx hpre hS
  intro r hr b n hb
  obtain ⟨hborn, hro, hn, t, ht, o, hon, rfl⟩ := hreg r hr b n hb
  obtain ⟨-, -, hnw, -, hap⟩ := tree_facts hpre (memL_tree hM ht)
  have hapF := apart_frame hC hap
  have hbo : (t.1 + BitVec.ofNat 64 o).toNat = t.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun i hi => by rw [addr_add]; exact memL_mapped hM ht _ (by omega), by unfold NoWrap; omega,
    fun r2 b2 n2 hne hb2 hro2 => ?_, fun h => absurd hborn h, fun _ i hi => .inl (.inr (.inr ?_))⟩
  · have hr2 : r2 = 0 := hnro r2 (regions_lt (B := B.toCut) hb2) (hro2.resolve_left (not_not.mpr hro))
    subst hr2
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    unfold Apart at hapF ⊢
    rw [hbo]
    omega
  · refine ⟨t, memL_tree hM ht, ?_⟩
    rw [addr_add]
    exact inRange_off (by omega) (by have := (tree_facts hpre (memL_tree hM ht)).2.2.2.1; omega)

/-- **The form `i`'s first `n` bytes** (`n ≤ 24`), mapped at the entry: the function's to read,
apart from the frame. -/
theorem slice_facts (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S) {i n : Nat} (hi : i < fs.length)
    (hn : n ≤ 24) (hmap : Mapped m0.dmem (off (reg m0 .rdi) (24 * i)) n) :
    (∀ j < n, Mine (treeBlocks ns) σ0 S m0 (off (reg m0 .rdi) (24 * i) + BitVec.ofNat 64 j)) ∧
      NoWrap (off (reg m0 .rdi) (24 * i)) n ∧
      Apart (off (reg m0 .rdi) (24 * i)) n (rspOf m0 - BitVec.ofNat 64 80) 88 ∧
      (off (reg m0 .rdi) (24 * i)).toNat = (reg m0 .rdi).toNat + 24 * i := by
  have hC := ctx hpre hS
  obtain ⟨hnw, hst, -⟩ := pre_apart hpre
  unfold NoWrap at hnw
  have ho : (off (reg m0 .rdi) (24 * i)).toNat = (reg m0 .rdi).toNat + 24 * i :=
    toNat_add_ofNat _ _ (by omega)
  have hmine : ∀ j < n, Mine (treeBlocks ns) σ0 S m0 (off (reg m0 .rdi) (24 * i) + BitVec.ofNat 64 j) :=
    fun j hj => by
      have := slice_mine hpre (j := 24 * i + j) (by omega) (by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact hmap j hj)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have hapS : Apart (off (reg m0 .rdi) (24 * i)) n (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold Apart at hst ⊢; rw [ho]; omega
  exact ⟨hmine, by unfold NoWrap; omega, apart_frame hC hapS, ho⟩

/-- **The form `i`'s bytes, new at a cut** `B` whose region 2 they are (not born, read-only), its
only region past the GOT slot. -/
theorem fresh_slice (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S) {g' : Nat → BitVec 64}
    {d : MachineData} (hk : KeptRel (dRel σ0 ns) m0.dmem d.dmem)
    (h0 : (B.regions g')[0]? = some (rspOf m0 - BitVec.ofNat 64 80, 88)) (hlen : B.rs.length = 3)
    (hro : 2 ∈ B.ro) (hnb : 2 ∉ B.born) (hnro : ∀ r, r < B.rs.length → r ∉ B.ro → r = 0) {i n : Nat} (hi : i < fs.length) (hn : n ≤ 24)
    (hmap : Mapped m0.dmem (off (reg m0 .rdi) (24 * i)) n)
    (h2 : (B.regions g')[2]? = some (off (reg m0 .rdi) (24 * i), n)) :
    Fresh2 m0 d (Out 80 (treeBlocks ns) σ0 S m0) B g' 2 := by
  have hC := ctx hpre hS
  obtain ⟨hmine, hnw, hap, -⟩ := slice_facts hpre hS hi hn hmap
  intro r hr b n' hb
  have hr2 : r = 2 := by
    have := regions_lt (B := B.toCut) (g' := g') hb
    omega
  subst hr2
  rw [h2, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨fun j hj => hk.getRt (fun h => h.elim (hmine j hj).2.1 (hmine j hj).2.2.2) (hmap j hj), hnw,
    fun r2 b2 n2 hne hb2 hro2 => ?_,
    fun _ j hj => (hmine j hj).not_out hC, fun hb => absurd hb hnb⟩
  · have hr2 : r2 = 0 := hnro r2 (regions_lt (B := B.toCut) hb2) (hro2.resolve_left (not_not.mpr hro))
    subst hr2
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact hap

/-- **A range of a tree block, new at a cut** `B` whose third and last region it is (born,
read-only), `sz` bytes at `o` of the tree block `t`. -/
theorem fresh_in (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S) {g' : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} {d : MachineData} (hM : MemL rt σ0 m0 ns L d) (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 80) {x sz : Nat}
    (hrs : B.rs = [(17, 88), (18, 8), (x, sz)]) (hborn : B.born = [2]) (hro : B.ro = [1, 2])
    {t : BitVec 64 × Nat} (ht : t ∈ L) {o : Nat} (hx : g' x = t.1 + BitVec.ofNat 64 o)
    (hsz : 0 < sz ∧ o + sz ≤ t.2) : Fresh2 m0 d (Out 80 (treeBlocks ns) σ0 S m0) B g' 2 := by
  refine fresh_tree hpre hS hM (by rw [Cut.regions_get, hrs]; simp [h17])
    (fun r hr hnr => ?_) fun r hr b n hb => ?_
  · rw [hrs] at hr
    rw [hro] at hnr
    simp only [List.length_cons, List.length_nil] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnr
    omega
  · have hr2 : r = 2 := by have := regions_lt (B := B.toCut) hb; rw [hrs] at this; simp at this; omega
    subst hr2
    rw [Cut.regions_get, hrs] at hb
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨by rw [hborn]; simp, by rw [hro]; simp, hsz.1, t, ht, o, hsz.2, hx⟩

/-- **A node of a tree, new at a cut** `B` whose third and last region it is (born, read-only), the
first `sz` bytes of the tree block `t`. -/
theorem fresh_node (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S) {g' : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} {d : MachineData} (hM : MemL rt σ0 m0 ns L d) (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 80) {x sz : Nat}
    (hrs : B.rs = [(17, 88), (18, 8), (x, sz)]) (hborn : B.born = [2]) (hro : B.ro = [1, 2])
    {t : BitVec 64 × Nat} (ht : t ∈ L) (hx : g' x = t.1) (hsz : 0 < sz ∧ sz ≤ t.2) :
    Fresh2 m0 d (Out 80 (treeBlocks ns) σ0 S m0) B g' 2 :=
  fresh_in hpre hS hM h17 hrs hborn hro ht (o := 0) (by rw [hx, BitVec.add_zero]) ⟨hsz.1, by omega⟩

/-- **A node and an entry's key, new at a cut** `B` whose regions 2 and 3 they are (born,
read-only): the first 544 bytes of the tree block `t`, 24 bytes at `o` of the tree block `u`. -/
theorem fresh_key (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S) {g' : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} {d : MachineData} (hM : MemL rt σ0 m0 ns L d) (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 80)
    (hrs : B.rs = [(17, 88), (18, 8), (19, 544), (30, 24)]) (hborn : B.born = [2, 3])
    (hro : B.ro = [1, 2, 3]) {t u : BitVec 64 × Nat} (ht : t ∈ L) (h19 : g' 19 = t.1)
    (h544 : 544 ≤ t.2) (hu : u ∈ L) {o : Nat} (h30 : g' 30 = off u.1 o) (ho : o + 24 ≤ u.2)
    {p : Nat} (hp : 2 ≤ p) : Fresh2 m0 d (Out 80 (treeBlocks ns) σ0 S m0) B g' p := by
  refine fresh_tree hpre hS hM (by rw [Cut.regions_get, hrs]; simp [h17])
    (fun r hr hnr => ?_) fun r hr b n hb => ?_
  · rw [hrs] at hr
    rw [hro] at hnr
    simp only [List.length_cons, List.length_nil] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnr
    omega
  · have hr4 : r < 4 := by have := regions_lt (B := B.toCut) hb; rw [hrs] at this; simpa using this
    rw [Cut.regions_get, hrs] at hb
    rcases (show r = 2 ∨ r = 3 by omega) with rfl | rfl
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by rw [hborn]; simp, by rw [hro]; simp, by decide, t, ht, 0, by omega,
        by rw [h19, BitVec.add_zero]⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by rw [hborn]; simp, by rw [hro]; simp, by decide, u, hu, o, ho, h30⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
