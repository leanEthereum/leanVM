module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Ret

/-!
# `drop_glue::<[Form]>`: the forms

The form `i` is at `off RDI (24 · i)` (`formAt_eval`, `off_24`). Its words are the function's to
read, as at the entry (`load_slice`); its root word is `0` exactly for an empty form (`root_word`).
`to_form`: a leaf at the form loop's head `f` with the trees before the form `j` freed.
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq load_usize base_of count)
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

/-- The form `x`'s address, `RDI + 24 · x`, as a ghost's value. -/
def formSym (x : Sym) : Sym := .bin .add .W64 (.var 5) (.bin .mul .W64 x (.lit 24))

theorem formSym_eval [Kraken.Labels] (env : Env) (x : Sym) :
    (formSym x).eval env = env.vars 5 + x.eval env * 24#64 := by
  simp only [formSym, Sym.eval, add_eq, mul_eq]

/-- `3 · x · 8` is `24 · x`. -/
theorem three_eight (x : BitVec 64) : (x + x * 2#64) * 8#64 = x * 24#64 := by
  rw [BitVec.add_mul, BitVec.mul_assoc, BitVec.mul_comm x, BitVec.mul_comm x, ← BitVec.add_mul,
    BitVec.mul_comm]
  rfl

theorem formAt_eval [Kraken.Labels] (env : Env) : formAt.eval env = env.vars 5 + env.vars 20 * 24#64 := by
  rw [show formAt = .bin .add .W64 (.var 5) (.bin .mul .W64 (.bin .add .W64 (.var 20)
    (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 8)) from rfl]
  simp only [Sym.eval, add_eq, mul_eq]
  rw [← three_eight]

/-- `b + 24 · x` as an offset. -/
theorem off_24 (b x : BitVec 64) : b + x * 24#64 = off b (24 * x.toNat) := by
  rw [off, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm]

/-- A form's 24 bytes from its three words. -/
theorem form_mapped {d : DataMem} {a : BitVec 64} {u v w : Nat} (h0 : UsizeAt d a u) (h8 : UsizeAt d (off a 8) v)
    (h16 : UsizeAt d (off a 16) w) : Mapped d a 24 := fun j hj => by
  by_cases j8 : j < 8
  · exact DyingNext.usize_mapped h0 j j8
  by_cases j16 : j < 16
  · have := DyingNext.usize_mapped h8 (j - 8) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
  · have := DyingNext.usize_mapped h16 (j - 16) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (j - 16) = j by omega] at this

theorem formB_pos : 2 ≤ formB := by unfold formB; decide

/-- **A later form's measure is below**: `L - i` forms left, then less. -/
theorem form_lt {L i a b : Nat} (hi : i < L) (ha : a < formB) :
    (L - (i + 1)) * formB + a < (L - i) * formB + b := by
  have : (L - (i + 1)) * formB + formB ≤ (L - i) * formB := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {A c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **The form `i` at the entry.** -/
theorem form_at (hpre : DropFormsPre rt S σ0 fs ns m0) {i : Nat} (hi : i < fs.length) :
    ∃ hi' : i < ns.length, FormAt m0.dmem (off (reg m0 .rdi) (24 * i)) fs[i] ns[i] := by
  obtain ⟨-, -, -, hlen, hf, -⟩ := pre_parts hpre
  exact ⟨by omega, hf i hi (by omega)⟩

omit [Host] in
/-- A tree's root is a tree block. -/
theorem root_block {n : Node} {i : Nat} (hn : ns[i]? = some (some n)) :
    (n.addr, Node.size (match n with | .mk _ _ e => e)) ∈ treeBlocks ns := by
  obtain ⟨a, keys, edges⟩ := n
  refine List.mem_flatMap.mpr ⟨some (.mk a keys edges), List.mem_of_getElem? hn, ?_⟩
  simp [formBlocks, Node.blocks, Node.addr]

omit [Host] in
/-- The trees from the form `i` on: the form `i`'s, then those after it. -/
theorem drop_tree {i : Nat} {t : Option Node} (hn : ns[i]? = some t) :
    treeBlocks (ns.drop i) = formBlocks t ++ treeBlocks (ns.drop (i + 1)) := by
  have hi : i < ns.length := (List.getElem?_eq_some_iff.mp hn).1
  have ht : ns[i] = t := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hn)
  simp only [treeBlocks, List.drop_eq_getElem_cons hi, List.flatMap_cons, ht]

omit [Host] in
/-- The form `i`'s root's block is among the trees' from `i` on. -/
theorem root_block_drop {n : Node} {i : Nat} (hn : ns[i]? = some (some n)) :
    (n.addr, Node.size (match n with | .mk _ _ e => e)) ∈ treeBlocks (ns.drop i) := by
  obtain ⟨a, keys, edges⟩ := n
  rw [drop_tree hn]
  exact List.mem_append_left _ (by simp [formBlocks, Node.blocks, Node.addr])

/-- **The form `i`'s root word**: its root's address, not `0`, or `0` for an empty form. -/
theorem root_word (hpre : DropFormsPre rt S σ0 fs ns m0) {i : Nat} (hi : i < fs.length) :
    (ns[i]? = some none ∧ UsizeAt m0.dmem (off (reg m0 .rdi) (24 * i)) 0 ∧
      UsizeAt m0.dmem (off (off (reg m0 .rdi) (24 * i)) 16) 0) ∨
    ∃ n hh, ns[i]? = some (some n) ∧ n.addr ≠ 0 ∧ UsizeAt m0.dmem (off (reg m0 .rdi) (24 * i)) n.addr.toNat ∧
      UsizeAt m0.dmem (off (off (reg m0 .rdi) (24 * i)) 8) hh ∧
      UsizeAt m0.dmem (off (off (reg m0 .rdi) (24 * i)) 16) (count n) ∧ NodeAt m0.dmem hh none n := by
  obtain ⟨hi', hf⟩ := form_at hpre hi
  have hn : ns[i]? = some ns[i] := List.getElem?_eq_getElem hi'
  rcases ht : ns[i] with _ | n
  · rw [ht] at hf hn
    exact .inl ⟨hn, hf.1, hf.2.1⟩
  · rw [ht] at hf hn
    obtain ⟨hh, h0, h8, h16, hnd, he⟩ := hf
    have hb := root_block (ns := ns) hn
    have h0' := (tree_facts hpre hb).2.2.2.1
    refine .inr ⟨n, hh, hn, fun h => h0' (by rw [h]; rfl), h0, h8, ?_, hnd⟩
    unfold count
    rw [he]
    exact h16

/-- **A word of the form `i`**, loaded at a cut whose region 2 is its first `n` bytes, mapped at the
entry. -/
theorem load_slice (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) c P g st (dRel σ0 ns)) (hc : Std0 c = true)
    {i n o v : Nat} (hi : i < fs.length) (hn : n ≤ 24) (hmap : Mapped m0.dmem (off (reg m0 .rdi) (24 * i)) n)
    (hr : (c.regions g)[2]? = some (off (reg m0 .rdi) (24 * i), n)) (ho : o + 8 ≤ n)
    (h : UsizeAt m0.dmem (off (off (reg m0 .rdi) (24 * i)) o) v) :
    (c.envAt k g st.data).load 2 o 8 = BitVec.ofNat 64 v := by
  obtain ⟨hmine, -⟩ := slice_facts hpre hS hi hn hmap
  refine load_usize ?_
  rw [base_of (env := c.envAt k g st.data) hr]
  refine UsizeAt.of_eq h fun t ht => ?_
  have := mine_kept (ctx hpre hS) hA (std0_dirty hc) (hmine (o + t) (by omega))
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact this

/-- **To the forms' loop head** at the form `j`, the trees before it freed: the form's index `x`
(ghost 20), its address (21). -/
theorem to_form (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) A P g st (dRel σ0 ns)) (hA0 : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + f.i))
    {x : Sym} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 [(20, x), (21, formSym x)] A f 2 Sy lim = true)
    (hcov : (A.dirty ++ lim).all (covered [(20, x), (21, formSym x)] [] A f) = true)
    (hw : writesWithin Sy lim = true) (hl : LimF lim = true) {j : Nat}
    (hx : (x.eval (A.envAt k g st.data)).toNat = j) (hj : j < fs.length)
    (hM : MemL rt σ0 m0 ns (treeBlocks (ns.drop j)) st.data) :
    At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) f (PF rt σ0 m0 fs ns)
      (gOf [(20, x), (21, formSym x)] (A.envAt k g st.data)) st' (dRel σ0 ns) := by
  have e20 : gOf [(20, x), (21, formSym x)] (A.envAt k g st.data) 20 = x.eval (A.envAt k g st.data) :=
    DyingNext.gOf_some rfl
  have e21 : gOf [(20, x), (21, formSym x)] (A.envAt k g st.data) 21 =
      (formSym x).eval (A.envAt k g st.data) := DyingNext.gOf_some rfl
  have e5 : gOf [(20, x), (21, formSym x)] (A.envAt k g st.data) 5 = g 5 := DyingNext.gOf_cut rfl
  have e17 : gOf [(20, x), (21, formSym x)] (A.envAt k g st.data) 17 = g 17 := DyingNext.gOf_cut rfl
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have ha21 : gOf [(20, x), (21, formSym x)] (A.envAt k g st.data) 21 = off (reg m0 .rdi) (24 * j) := by
    rw [e21, formSym_eval, DyingNext.envAt_vars, h5, off_24, hx]
  have hmap : Mapped m0.dmem (off (reg m0 .rdi) (24 * j)) 8 := by
    rcases root_word hpre hj with ⟨-, h0, -⟩ | ⟨n, hh, -, -, h0, -⟩
    · exact DyingNext.usize_mapped h0
    · exact DyingNext.usize_mapped h0
  refine next_df hA hm hpc hok rfl hcov ?_ ?_ ⟨j, by rw [e20]; exact hx, hj, ha21,
    memL_leaf hpre hS hA hA0 hm hw hl hM⟩
  · refine fresh_slice hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) ?_ rfl (by decide) (by decide)
      (by decide) hj (n := 8) (by decide) hmap ?_
    · rw [Cut.regions_get]; simp only [f, mk, rs0]; simp [e17, (base0 hA hA0).1]
    · rw [Cut.regions_get]; simp only [f, mk, rs0]; simp [ha21]
  · intro q hq
    simp only [f, mk, List.mem_singleton] at hq
    subst hq
    rw [formAt_eval, Env.base_eq (b := off (reg m0 .rdi) (24 * j)) (n := 8) (by
      show (f.regions _)[2]? = _
      rw [Cut.regions_get]; simp only [f, mk, rs0]; simp [ha21])]
    simp only [DyingNext.envAt_vars, e20, e5, h5]
    rw [off_24, hx]
    exact (BitVec.add_zero _).symm

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
