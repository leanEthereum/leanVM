module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Form
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.DropForms.Cuts
public meta import ProverAsm.Bus.X64.LayoutOf.DropForms.Form
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormForm2

/-!
# `drop_glue::<[Form]>`: the forms' loop

From the entry, an empty slice returns; otherwise the loop's head `f` at the form `0`
(`entry_step`). At `f` (`f_step`) an empty form is skipped: the next form or the return; a form with a
root goes to `fo`. After the root's `free` (`zr_step`): the next form or the return.
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero cmp_eq envAt_vars add_one gOf_some gOf_cut)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormForm2

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wF := run code (jumpTable code) cuts f.i f.S
sym_walk wZr := run code (jumpTable code) cuts zr.i zr.S

/-- `cmpq` with `je` on two values. -/
theorem c_eq [Kraken.Labels] {env : Env} {x y : Sym} :
    (SBool.cmp .eq .W64 x y).eval env = decide ((x.eval env).toNat = (y.eval env).toNat) := by
  simp only [SBool.eval, cmp_eq]
  by_cases h : (x.eval env).toNat = (y.eval env).toNat
  · rw [decide_eq_true h, beq_iff_eq]; exact BitVec.eq_of_toNat_eq h
  · rw [decide_eq_false h, beq_eq_false_iff_ne]; exact fun he => h (by rw [he])

/-- The next form's index. -/
abbrev nextI : Sym := .bin .add .W64 (.var 20) (.lit 1)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- The forms' count is RSI's at the entry. -/
theorem len_rsi (hpre : DropFormsPre rt S σ0 fs ns m0) : (reg m0 .rsi).toNat = fs.length :=
  (pre_parts hpre).2.2.1

/-- No trees past the last form. -/
theorem drop_len (hpre : DropFormsPre rt S σ0 fs ns m0) : treeBlocks (ns.drop fs.length) = [] := by
  rw [← (pre_parts hpre).2.2.2.1, List.drop_length]
  rfl

/-- **The next form or the return**, from a cut with the form `i`'s index (ghost 20), the trees up to it
freed, by `i + 1 = len`. -/
theorem next_or_ret (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) A P g st (dRel σ0 ns)) (hA0 : Std0 A = true)
    {i : Nat} (hM : MemL rt σ0 m0 ns (treeBlocks (ns.drop (i + 1))) st.data) {Sy : SState}
    {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hcd : decide (i + 1 = fs.length) = true)
    {a : Sym} (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk 80 A.toCut Sy a lim = true) (hl : LimF (A.dirty ++ lim) = true) :
    Done rt S σ0 ns m0 st' := by
  have he : i + 1 = fs.length := of_decide_eq_true hcd
  rw [he, drop_len hpre] at hM
  exact ret_done hpre hS hA hA0 hm hpc hok hl hM

/-- The next form's index, `i + 1`, below the count. -/
theorem next_toNat (hpre : DropFormsPre rt S σ0 fs ns m0) {env : Env} {i : Nat}
    (hi : (env.vars 20).toNat = i) (hil : i < fs.length) : (nextI.eval env).toNat = i + 1 := by
  have := len_rsi hpre
  have := (reg m0 .rsi).isLt
  simp only [Sym.eval]
  rw [add_one (by omega), hi]

/-- **At the entry**: the return for an empty slice, else the form `0`. -/
theorem entry_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 ns m0 st' ∨ ∃ j g',
      At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (node j) (fact rt σ0 m0 fs ns j) g' st' (dRel σ0 ns))
      ⟨m0, Host.addrOf k⟩ := by
  have hA := (entry_at (k := k) hpre hS).toRel (rel := dRel σ0 ns)
  have hc : Std0 entry = true := by decide
  have hM : MemL rt σ0 m0 ns (treeBlocks ns) m0 := ⟨[], hA.p⟩
  have h4 : (g0 m0 4) = reg m0 .rsi := hA.fixed.regs .rsi
  have hlen := len_rsi hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, c_zero, and_true, Sym.eval, envAt_vars, h4, hlen] at hcd
  · -- an empty slice
    have h0 : fs.length = 0 := of_decide_eq_true hcd
    have hn : ns = [] := List.length_eq_zero_iff.mp ((pre_parts hpre).2.2.2.1.trans h0)
    subst hn
    exact .done _ (.inl (ret_done hpre hS hA hc hm hpc (lim := [(0, 0, 80)]) (by heavy_decide) (by decide)
      hM))
  · -- the form `0`
    have h0 : 0 < fs.length := Nat.pos_of_ne_zero (of_decide_eq_false hcd)
    exact .done _ (.inr ⟨0, _, to_form hpre hS hA hc hm hpc (x := .lit 0) (lim := [(0, 0, 80)])
      (by heavy_decide) (by heavy_decide) (by heavy_decide) (by decide) rfl h0 hM⟩)

/-- **At the forms' loop head**: an empty form skipped, or the form's root. -/
theorem f_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) f (PF rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 0 g st := by
  obtain ⟨i, hi, hil, h21, hM⟩ := hA.p
  have hc : Std0 f = true := by decide
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hlen := len_rsi hpre
  have hr2 : (f.regions g)[2]? = some (off (reg m0 .rdi) (24 * i), 8) := by
    rw [Cut.regions_get]; simp [f, mk, rs0, h21]
  have hroot := root_word hpre hil
  have hmap8 : Mapped m0.dmem (off (reg m0 .rdi) (24 * i)) 8 := by
    rcases hroot with ⟨-, h0, -⟩ | ⟨n, hh, -, -, h0, -⟩ <;> exact DyingNext.usize_mapped h0
  have hload : ∀ v, UsizeAt m0.dmem (off (reg m0 .rdi) (24 * i)) v →
      (f.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 v := fun v h =>
    load_slice hpre hS hA hc hil (by decide) hmap8 hr2 (o := 0) (by decide)
      (by rw [off, BitVec.add_zero]; exact h)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    trivial⟩
  all_goals simp only [CondsOk, AllOf, c_eq, and_true] at hcd
  all_goals try rw [next_toNat hpre (env := f.envAt k g st.data) hi hil] at hcd
  all_goals simp only [Sym.eval, envAt_vars, h4, hlen, DyingNext.and_self] at hcd
  all_goals rcases hroot with ⟨hn, h0, -⟩ | ⟨n, hh, hn, ha0, h0, h8, h16, hnd⟩
  all_goals simp only [hload _ h0] at hcd
  · -- an empty form, the last: the return
    rw [drop_tree hn] at hM
    exact .done _ (.inl (next_or_ret hpre hS hA hc hM hm hcd.1 hpc (lim := [])
      (by heavy_decide) (by decide)))
  · exfalso
    have := hcd.2
    simp at this
    exact ha0 (BitVec.eq_of_toNat_eq (by simpa [Nat.mod_eq_of_lt n.addr.isLt] using this))
  · -- an empty form, another after it
    rw [drop_tree hn] at hM
    have hne : i + 1 ≠ fs.length := of_decide_eq_false hcd.1
    refine .done _ (.inr ⟨0, _, to_form hpre hS hA hc hm hpc (x := nextI) (lim := [])
      (by heavy_decide) (by heavy_decide) (by heavy_decide) (by decide)
      (next_toNat hpre (env := f.envAt k g st.data) hi hil) (by omega) hM, ?_⟩)
    have e20 := next_toNat hpre (env := f.envAt k g st.data) hi hil
    unfold μ
    simp only [↓reduceIte]
    rw [gOf_cut (j := 4) rfl, gOf_some (j := 20) rfl, e20, hi, h4, hlen]
    exact form_lt (by omega) (by have := formB_pos; omega)
  · exfalso
    have := hcd.2
    simp at this
    exact ha0 (BitVec.eq_of_toNat_eq (by simpa [Nat.mod_eq_of_lt n.addr.isLt] using this))
  · -- an empty form
    exfalso
    exact absurd hcd (by simp)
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

/-- **After a root's `free`**: the next form or the return. -/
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
  · exact .done _ (.inl (next_or_ret hpre hS hA hc hM hm hcd hpc (lim := []) (by heavy_decide) (by decide)))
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

end ProverAsm.Bus.X64.LayoutOf.DropForms
