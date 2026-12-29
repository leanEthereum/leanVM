module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Table
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Forms
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Cuts
public meta import ProverAsm.Bus.X64.LayoutOf.DropForms.Form
public meta import ProverAsm.Bus.X64.LayoutOf.DropForms.Forms
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormVec4

/-!
# `drop_glue::<Vec<Form>>`: the loop over the forms

At its head (`f_step`) an empty form goes to the loop's end, a form with a root to `fo`. After the root's `free`, or
after an empty form (`zr_step`): the next form, or the end.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.VecForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero envAt_vars gOf_some gOf_cut)
open ProverAsm.Bus.X64.LayoutOf.DropForms
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormVec4

set_option Elab.async false

@[expose] public section

sym_walk wF := run code (jumpTable code) cuts f.i f.S
sym_walk wZr := run code (jumpTable code) cuts zr.i zr.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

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

/-- **At the loop's head**: an empty form skipped, or the form's root. -/
theorem f_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) f (PF rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 0 g st := by
  obtain ⟨i, hi, hil, h21, hM⟩ := hA.p
  have hc : Std0 f = true := by decide
  have hr2 : (f.regions g)[2]? = some (off (reg m0 .rdi) (24 * i), 8) := by
    rw [Cut.regions_get]; simp [f, mk, rs0, h21]
  have hroot := root_word hpre hil
  have hmap8 : Mapped m0.dmem (off (reg m0 .rdi) (24 * i)) 8 := by
    rcases hroot with ⟨-, h0, -⟩ | ⟨n, hh, -, -, h0, -⟩ <;> exact DyingNext.usize_mapped h0
  have hload : ∀ v, UsizeAt m0.dmem (off (reg m0 .rdi) (24 * i)) v →
      (f.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 v := fun v h =>
    load_slice hpre hS hA hc hil (by decide) hmap8 hr2 (o := 0) (by decide)
      (by rw [off, BitVec.add_zero]; exact h)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, c_zero, and_true, Sym.eval] at hcd
  all_goals rcases hroot with ⟨hn, h0, -⟩ | ⟨n, hh, hn, ha0, h0, h8, h16, hnd⟩
  all_goals simp only [hload _ h0] at hcd
  · -- an empty form
    rw [drop_tree hn] at hM
    refine .done _ (.inr ⟨3, _, at_node rt σ0 m0 fs ns node_zr (fact_zr rt σ0 m0 fs ns) (next_df (B := zr)
      (P' := PZr rt σ0 m0 fs ns) hA hm hpc (σ := []) (p := 2) (lim := []) (by heavy_decide) rfl (by heavy_decide)
      (fresh2_none (by decide)) (fun q hq => by cases hq)
      ⟨i, by rw [gOf_cut (j := 20) rfl]; exact hi, hil,
        memL_leaf hpre hS hA hc hm (lim := []) (by heavy_decide) (by decide) hM⟩), ?_⟩)
    unfold μ
    simp only [↓reduceIte, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 2 by decide]
    rw [gOf_cut (j := 4) rfl, gOf_cut (j := 20) rfl]
    have := formB_pos
    omega
  · exfalso
    simp at hcd
    exact ha0 (BitVec.eq_of_toNat_eq (by simpa [Nat.mod_eq_of_lt n.addr.isLt] using hcd))
  · exact absurd hcd (by simp)
  · -- a root
    have hmap24 := form_mapped h0 h8 h16
    have e19 : gOf [(19, .load 2 0 8)] (f.envAt k g st.data) 19 = n.addr := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [hload _ h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e : ∀ j, j ≠ 19 → gOf [(19, .load 2 0 8)] (f.envAt k g st.data) j = g j := fun j hj =>
      gOf_cut (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hj])
    have hr2' : (fo.regions (gOf [(19, .load 2 0 8)] (f.envAt k g st.data)))[2]? =
        some (off (reg m0 .rdi) (24 * i), 24) := by
      rw [Cut.regions_get]; simp [fo, mk, rs0, e 21 (by decide), h21]
    refine .done _ (.inr ⟨1, _, at_node rt σ0 m0 fs ns node_fo (fact_fo rt σ0 m0 fs ns) (next_df (B := fo)
      (P' := PFo rt σ0 m0 fs ns) hA hm hpc (σ := [(19, .load 2 0 8)]) (p := 2) (lim := [])
      (by heavy_decide) rfl (by heavy_decide) ?_ ?_
      ⟨i, n, by rw [e 20 (by decide)]; exact hi, hil, hn, e19, by rw [e 21 (by decide)]; exact h21,
        memL_leaf hpre hS hA hc hm (lim := []) (by heavy_decide) (by decide) hM⟩), ?_⟩)
    · refine fresh_slice hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) ?_ rfl (by decide) (by decide)
        (by decide) hil (n := 24) (by decide) hmap24 hr2'
      rw [Cut.regions_get]; simp [fo, mk, rs0, e 17 (by decide), (base0 hA hc).1]
    · intro q hq
      simp only [fo, mk, List.mem_singleton] at hq
      subst hq
      rw [formAt_eval, Env.base_eq hr2']
      simp only [envAt_vars, e 20 (by decide), e 5 (by decide)]
      rw [off_24, hi, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
      exact (BitVec.add_zero _).symm
    · unfold μ
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      rw [e 4 (by decide), e 20 (by decide)]
      have := formB_pos
      omega

/-- **After a form**: the next form, or the loop's end. -/
theorem zr_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) zr (PZr rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 3 g st := by
  obtain ⟨i, hi, hil, hM⟩ := hA.p
  have hc : Std0 zr = true := by decide
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hlen := len_rsi hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZr ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, c_eq, and_true] at hcd
  all_goals rw [next_toNat hpre (env := zr.envAt k g st.data) hi hil] at hcd
  all_goals simp only [Sym.eval, envAt_vars, h4, hlen] at hcd
  · have he : i + 1 = fs.length := of_decide_eq_true hcd
    rw [he, drop_len hpre] at hM
    exact .done _ (.inl ⟨_, next_df (B := en) (P' := fun _ d => MemL rt σ0 m0 ns [] d) hA hm hpc (σ := []) (p := 2)
      (lim := []) (by heavy_decide) rfl (by heavy_decide) (fresh2_none (by decide)) (fun q hq => by cases hq)
      (memL_leaf hpre hS hA hc hm (lim := []) (by heavy_decide) (by decide) hM)⟩)
  · have hne : i + 1 ≠ fs.length := of_decide_eq_false hcd
    refine .done _ (.inr ⟨0, _, to_form hpre hS hA hc hm hpc (x := nextI) (lim := [])
      (by heavy_decide) (by heavy_decide) (by heavy_decide) (by decide)
      (next_toNat hpre (env := zr.envAt k g st.data) hi hil) (by omega) hM, ?_⟩)
    have e20 := next_toNat hpre (env := zr.envAt k g st.data) hi hil
    unfold μ
    simp only [↓reduceIte, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 2 by decide]
    rw [gOf_cut (j := 4) rfl, gOf_some (j := 20) rfl, e20, hi, h4, hlen]
    exact form_lt (by omega) (by have := formB_pos; omega)

end

end

end ProverAsm.Bus.X64.LayoutOf.Tail.VecForms
