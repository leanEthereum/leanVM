module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Vec
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Calloc

/-!
# `stack_offsets`: the fill's four-lane and scalar loops

`t4_step`: four elements stored, then the loop again, or its end: the sort's call when the buffer is
filled, else the scalar loop. `t1_step`: one element stored, then the loop again, or its end: the
sort's call, or for one size, which needs no sort, `calloc(8 n, 1)` (`calloc_call`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Layout
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Verifier.MultilinearStackOffsets

set_option Elab.async false

@[expose] public section

sym_walk wT4 := run code (jumpTable code) cuts t4.i t4.S

sym_walk wT1 := run code (jumpTable code) cuts t1.i t1.S

/-- RDX four further. -/
def rdx4 : Sym := .bin .add .W64 (.lit 4) (.var 29)

/-- The edge from `t4` to itself: four elements further. -/
def σ44 : List (Nat × Sym) :=
  [(29, rdx4), (41, .bin .add .W64 (.var 41) (.lit 4)), (42, .bin .add .W64 (.var 42) (.lit 4)),
    (43, .bin .add .W64 (.var 43) (.lit 4)), (44, .bin .add .W64 (.var 44) (.lit 4)),
    (28, .bin .add .W64 (.var 26) (.bin .mul .W64 rdx4 (.lit 8)))]

/-- The edge from `t4` to `t1`: the elements the four-lane loop filled. -/
def σ41 : List (Nat × Sym) :=
  [(29, .var 30), (28, .bin .add .W64 (.var 26) (.bin .mul .W64 (.var 30) (.lit 8)))]

/-- RAX one further. -/
def rax1 : Sym := .bin .add .W64 (.var 29) (.lit 1)

/-- The edge from `t1` to itself: one element further. -/
def σ11 : List (Nat × Sym) :=
  [(29, rax1), (28, .bin .add .W64 (.var 26) (.bin .mul .W64 rax1 (.lit 8)))]

/-- `Filled` `K` further, from the `K` words at its end. -/
theorem Filled.pushK {d : DataMem} {b : BitVec 64} {j K : Nat} (h : Filled d b j)
    (hw : ∀ t < K, UsizeAt d (b + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (8 * t)) (j + t)) :
    Filled d b (j + K) := fun i hi => by
  by_cases hij : i < j
  · exact h i hij
  · have := hw (i - j) (by omega)
    rwa [addr_add, show 8 * j + 8 * (i - j) = 8 * i by omega, show j + (i - j) = i by omega] at this

/-- **The four words the four-lane loop stores**: word `t` the element `j + t`. -/
theorem words4 [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {b : BitVec 64} (hb : env.regions[10]? = some (b, 32))
    (hw : ∀ t < 4, ∀ u < 8, findWrite 10 (8 * t + u) Sy.mem = some (.var (41 + t), u)) {j : Nat}
    (hl : ∀ l < 4, (env.vars (41 + l)).toNat = j + l) :
    ∀ t < 4, UsizeAt m.dmem (b + BitVec.ofNat 64 (8 * t)) (j + t) := by
  intro t ht
  have := Coarsen.usize_leaf (off := 8 * t) (v := .var (41 + t)) hm hb (by omega) (hw t ht)
  rwa [show (Sym.var (41 + t)).eval env = env.vars (41 + t) from rfl, hl t ht] at this

theorem add4 (x : BitVec 64) : BinOp.apply .add .W64 (BitVec.ofNat 64 4) x = x + BitVec.ofNat 64 4 := by
  rw [add64, BitVec.add_comm]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData}

/-- **The fill's four-lane loop**: four elements stored; the loop again, or the sort's call, or the
scalar loop, each further. -/
theorem t4_step (hp : Placed code k) (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) t4 (PT4 rt σ0 m0 sizes) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) t4 (PT4 rt σ0 m0 sizes) g' st' (rtRel σ0.own) ∧
        (g 29).toNat < (g' 29).toNat) ∨
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) t1 (PT1 rt σ0 m0 sizes) g' st' (rtRel σ0.own) ∧
        (g 29).toNat < (g' 29).toNat) ∨
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) si (PS true rt σ0 m0 sizes) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) sd (PS false rt σ0 m0 sizes) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, h27, σ1, hbuf, j, hj4, hjlt, h29, h30, h28, hlanes, hF⟩ := hA.p
  have hn8 := len8 hpre
  have h3 : (g 3).toNat = sizes.length := by
    rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]; exact (pre_parts hpre).2.2.2.1
  have hle : sizes.length / 4 * 4 ≤ sizes.length := Nat.div_mul_le_self _ _
  have hb10 : (t4.envAt k g st.data).regions[10]? = some (g 28, 32) := rfl
  have h29' : g 29 = BitVec.ofNat 64 j := BitVec.eq_of_toNat_eq (by rw [h29]; simp; omega)
  have hbo : g 28 = g 26 + BitVec.ofNat 64 (8 * j) := by
    rw [h28, h29']; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hjn : 8 * j + 32 ≤ 8 * sizes.length := by omega
  have hleaf : ∀ {st' : MachineState} {Sy : SState}, Match (t4.envAt k g st.data) Sy st'.data →
      writesWithin Sy [(0, 0, 80), (10, 0, 32)] = true →
      (∀ t < 4, ∀ u < 8, findWrite 10 (8 * t + u) Sy.mem = some (.var (41 + t), u)) →
      BufAt rt σ0 m0 sizes.length σ1 g st'.data ∧ Filled st'.data.dmem (g 26) (j + 4) :=
    fun hm hw hwr => by
      refine ⟨BufAt.leaf hpre hS hA rfl hb10 hbo hjn hm hw (by decide) hbuf, ?_⟩
      refine (Filled.leaf hpre hS hA rfl hb10 hbo hjn hm hw (by decide) hbuf hF).pushK ?_
      rw [← hbo]
      exact words4 hm hb10 hwr hlanes
  have hold : ∀ i < 32, Hp σ0 m0 g (g 28 + BitVec.ofNat 64 i) := fun i hi => by
    rw [hbo, addr_add]; exact (hbuf.2.2.1.2.2 (8 * j + i) (by omega)).1
  have hexit : (SBool.not (SBool.cmp .eq .W64 (.var 30) rdx4)).eval
      (t4.envAt k g st.data) = false → j + 4 = sizes.length / 4 * 4 := fun h => by
    have : g 30 = g 29 + BitVec.ofNat 64 4 := by
      simpa [SBool.eval, Sym.eval, eqW, add4, rdx4] using h
    have := congrArg BitVec.toNat this
    rw [h30, BitVec.toNat_add, h29, BitVec.toNat_ofNat] at this
    omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wT4
    ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the loop again
    obtain ⟨hbuf', hF'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have hne : g 30 ≠ g 29 + BitVec.ofNat 64 4 := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eqW, add4, rdx4] using this
    have hlt : j + 4 < sizes.length / 4 * 4 := by
      have h1 : j + 4 ≤ sizes.length / 4 * 4 := by omega
      rcases Nat.lt_or_eq_of_le h1 with h | h
      · exact h
      · exfalso; apply hne; apply BitVec.eq_of_toNat_eq
        rw [h30, BitVec.toNat_add, h29, BitVec.toNat_ofNat]; omega
    have e29n : (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 29)).toNat = j + 4 := by
      rw [add4, BitVec.toNat_add, h29, BitVec.toNat_ofNat]; omega
    have e28 : BinOp.apply .add .W64 (g 26) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 29)) (BitVec.ofNat 64 8)) =
        g 26 + BitVec.ofNat 64 (8 * (j + 4)) := by
      rw [add64, mul8]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [mul8_toNat (by rw [e29n]; omega), e29n, BitVec.toNat_ofNat]; omega
    have hslot : NewBlk σ0 m0 σ1 st'.data (gOf σ44 (t4.envAt k g st.data) 28) 32 := by
      have := hbuf'.2.2.1.sub (o := 8 * (j + 4)) (n' := 32) (by omega) (by decide)
      rw [← e28] at this
      exact this
    refine .done _ (.inl ⟨_, hA.next (B := t4) hm hpc (σ := σ44) (p := 10)
      (lim := [(0, 0, 80), (10, 0, 32)]) (by decide +kernel)
      (fresh_slot hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl
        (fun r hr => by interval_cases r <;> rfl) rfl (by decide) (by decide) rfl hslot)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σ44) (ex := []) (B := t4) (r := 10)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb10
        (Hb := Hp σ0 m0 (gOf σ44 (t4.envAt k g st.data))) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, σ1, hbuf', j + 4, by omega, hlt, e29n, h30,
        by show BinOp.apply .add .W64 (g 26) (BinOp.apply .mul .W64
              (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 29)) (BitVec.ofNat 64 8)) =
            g 26 + BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 29) * BitVec.ofNat 64 8
           rw [add64, mul8],
        fun l hl => ?_, hF'⟩, ?_⟩)
    · simp only [t4, List.mem_singleton] at hq
      subst hq
      rw [Env.base_eq (env := t4.envAt k (gOf σ44 (t4.envAt k g st.data)) st'.data)
        (b := gOf σ44 (t4.envAt k g st.data) 28) (n := 32) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · have hl' := hlanes l hl
      interval_cases l <;>
        (show (BinOp.apply .add .W64 (g _) (BitVec.ofNat 64 4)).toNat = _
         rw [add64, BitVec.toNat_add, BitVec.toNat_ofNat, hl']; omega)
    · show (g 29).toNat < (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 29)).toNat
      rw [e29n, h29]; omega
  · -- the scalar loop
    obtain ⟨hbuf', hF'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have hx := hexit hc.2.1
    have hne : sizes.length ≠ sizes.length / 4 * 4 := fun h => by
      have : (g 3 == g 30) = false := by simpa [SBool.eval, Sym.eval, eqW] using hc.1
      simp only [beq_eq_false_iff_ne, ne_eq] at this
      exact this (BitVec.eq_of_toNat_eq (by rw [h3, h30]; exact h))
    have e28 : BinOp.apply .add .W64 (g 26) (BinOp.apply .mul .W64 (g 30) (BitVec.ofNat 64 8)) =
        g 26 + BitVec.ofNat 64 (8 * (j + 4)) := by
      rw [add64, mul8]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [mul8_toNat (by omega), h30, BitVec.toNat_ofNat]; omega
    have hslot : NewBlk σ0 m0 σ1 st'.data (gOf σ41 (t4.envAt k g st.data) 28) 8 := by
      have := hbuf'.2.2.1.sub (o := 8 * (j + 4)) (n' := 8) (by omega) (by decide)
      rw [← e28] at this
      exact this
    refine .done _ (.inr (.inl ⟨_, hA.next (B := t1) hm hpc (σ := σ41) (p := 10)
      (lim := [(0, 0, 80), (10, 0, 32)]) (by decide +kernel)
      (fresh_slot hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl
        (fun r hr => by interval_cases r <;> rfl) rfl (by decide) (by decide) rfl hslot)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σ41) (ex := []) (B := t1) (r := 10)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb10
        (Hb := Hp σ0 m0 (gOf σ41 (t4.envAt k g st.data))) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, σ1, hbuf', j + 4, by omega,
        by show (g 30).toNat = _; rw [h30]; omega,
        by show BinOp.apply .add .W64 (g 26) (BinOp.apply .mul .W64 (g 30) (BitVec.ofNat 64 8)) =
          g 26 + g 30 * BitVec.ofNat 64 8; rw [add64, mul8],
        hF'⟩, by show (g 29).toNat < (g 30).toNat; rw [h29, h30]; omega⟩))
    simp only [t1, List.mem_singleton] at hq
    subst hq
    rw [Env.base_eq (env := t1.envAt k (gOf σ41 (t4.envAt k g st.data)) st'.data)
      (b := gOf σ41 (t4.envAt k g st.data) 28) (n := 8) rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · -- the call of the sort
    obtain ⟨hbuf', hF'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have hx := hexit hc.2.2.1
    have h21 : ¬ sizes.length < 21 := by simpa [SBool.eval, Sym.eval, ult64, h3] using hc.1
    have heq : sizes.length = sizes.length / 4 * 4 := by
      have : g 3 = g 30 := by simpa [SBool.eval, Sym.eval, eqW] using hc.2.1
      have := congrArg BitVec.toNat this; rw [h3, h30] at this; exact this
    refine .done _ (.inr (.inr (.inr ⟨_, hA.next (B := sd) hm hpc (σ := []) (p := 10)
      (lim := [(0, 0, 80), (10, 0, 32)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := []) (ex := []) (B := sd) (r := 10)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb10
        (Hb := Hp σ0 m0 (gOf [] (t4.envAt k g st.data))) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, decide_eq_false h21, by omega, σ1, hbuf',
        by rw [hx, ← heq] at hF'; exact hF'⟩⟩)))
  · -- the call of the sort
    obtain ⟨hbuf', hF'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have hx := hexit hc.2.2.1
    have h21 : sizes.length < 21 := by simpa [SBool.eval, Sym.eval, ult64, h3] using hc.1
    have heq : sizes.length = sizes.length / 4 * 4 := by
      have : g 3 = g 30 := by simpa [SBool.eval, Sym.eval, eqW] using hc.2.1
      have := congrArg BitVec.toNat this; rw [h3, h30] at this; exact this
    refine .done _ (.inr (.inr (.inl ⟨_, hA.next (B := si) hm hpc (σ := []) (p := 10)
      (lim := [(0, 0, 80), (10, 0, 32)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := []) (ex := []) (B := si) (r := 10)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb10
        (Hb := Hp σ0 m0 (gOf [] (t4.envAt k g st.data))) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, decide_eq_true h21, by omega, σ1, hbuf',
        by rw [hx, ← heq] at hF'; exact hF'⟩⟩)))

omit [Host] in
/-- The model's order of one size. -/
theorem order_one {sizes : List Nat} (h : sizes.length = 1) : offsetsOrder sizes = [0] := by
  refine (sorted_eq_order sizes (ys := [0]) ?_ (List.pairwise_singleton _ _)).symm
  rw [h]; rfl

/-- **The fill's scalar loop**: one element stored; the loop again, or the sort's call, or for one
size `calloc(8 n, 1)`. -/
theorem t1_step (hp : Placed code k) (hcal : CallocSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : StackOffsetsPre rt S σ0 sizes m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) t1 (PT1 rt σ0 m0 sizes) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) t1 (PT1 rt σ0 m0 sizes) g' st' (rtRel σ0.own) ∧
        (g 29).toNat < (g' 29).toNat) ∨
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) si (PS true rt σ0 m0 sizes) g' st' (rtRel σ0.own)) ∨
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) sd (PS false rt σ0 m0 sizes) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) pc (PPc rt σ0 m0 sizes) g' st' (rtRel σ0.own)) st := by
  have hS : 80 ≤ S := by omega
  obtain ⟨hdf, h27, σ1, hbuf, j, hjlt, h29, h28, hF⟩ := hA.p
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hn8 := len8 hpre
  have h3 : (g 3).toNat = sizes.length := by
    rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]; exact (pre_parts hpre).2.2.2.1
  have hb10 : (t1.envAt k g st.data).regions[10]? = some (g 28, 8) := rfl
  have h29' : g 29 = BitVec.ofNat 64 j := BitVec.eq_of_toNat_eq (by rw [h29]; simp; omega)
  have hbo : g 28 = g 26 + BitVec.ofNat 64 (8 * j) := by
    rw [h28, h29']; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hjn : 8 * j + 8 ≤ 8 * sizes.length := by omega
  have hleaf : ∀ {st' : MachineState} {Sy : SState}, Match (t1.envAt k g st.data) Sy st'.data →
      writesWithin Sy [(0, 0, 80), (10, 0, 8)] = true →
      (∀ u < 8, findWrite 10 (0 + u) Sy.mem = some (.var 29, u)) →
      BufAt rt σ0 m0 sizes.length σ1 g st'.data ∧ Filled st'.data.dmem (g 26) (j + 1) :=
    fun hm hw hwr => by
      refine ⟨BufAt.leaf hpre hS hA rfl hb10 hbo hjn hm hw (by decide) hbuf, ?_⟩
      refine (Filled.leaf hpre hS hA rfl hb10 hbo hjn hm hw (by decide) hbuf hF).push ?_
      rw [← hbo]
      have := Coarsen.usize_leaf (off := 0) (v := .var 29) hm hb10 (by omega) hwr
      rwa [show (Sym.var 29).eval (t1.envAt k g st.data) = g 29 from rfl, h29,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hold : ∀ i < 8, Hp σ0 m0 g (g 28 + BitVec.ofNat 64 i) := fun i hi => by
    rw [hbo, addr_add]; exact (hbuf.2.2.1.2.2 (8 * j + i) (by omega)).1
  have hexit : (SBool.not (SBool.cmp .eq .W64 (.var 3) rax1)).eval
      (t1.envAt k g st.data) = false → j + 1 = sizes.length := fun h => by
    have : g 3 = g 29 + BitVec.ofNat 64 1 := by
      simpa [SBool.eval, Sym.eval, eqW, add64, rax1] using h
    have := congrArg BitVec.toNat this
    rw [h3, BitVec.toNat_add, h29, BitVec.toNat_ofNat] at this
    omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wT1
    ⟨trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the loop again
    obtain ⟨hbuf', hF'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have hne : g 3 ≠ g 29 + BitVec.ofNat 64 1 := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eqW, add64, rax1] using this
    have hlt : j + 1 < sizes.length := by
      rcases Nat.lt_or_eq_of_le (show j + 1 ≤ sizes.length by omega) with h | h
      · exact h
      · exfalso; apply hne; apply BitVec.eq_of_toNat_eq
        rw [h3, BitVec.toNat_add, h29, BitVec.toNat_ofNat]; omega
    have e29n : (BinOp.apply .add .W64 (g 29) (BitVec.ofNat 64 1)).toNat = j + 1 := by
      rw [add64, BitVec.toNat_add, h29, BitVec.toNat_ofNat]; omega
    have e28 : BinOp.apply .add .W64 (g 26) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (g 29) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)) =
        g 26 + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [add64, mul8]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [mul8_toNat (by rw [e29n]; omega), e29n, BitVec.toNat_ofNat]; omega
    have hslot : NewBlk σ0 m0 σ1 st'.data (gOf σ11 (t1.envAt k g st.data) 28) 8 := by
      have := hbuf'.2.2.1.sub (o := 8 * (j + 1)) (n' := 8) (by omega) (by decide)
      rw [← e28] at this
      exact this
    refine .done _ (.inl ⟨_, hA.next (B := t1) hm hpc (σ := σ11) (p := 10)
      (lim := [(0, 0, 80), (10, 0, 8)]) (by decide +kernel)
      (fresh_slot hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl
        (fun r hr => by interval_cases r <;> rfl) rfl (by decide) (by decide) rfl hslot)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σ11) (ex := []) (B := t1) (r := 10)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb10
        (Hb := Hp σ0 m0 (gOf σ11 (t1.envAt k g st.data))) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, σ1, hbuf', j + 1, hlt, e29n,
        by show BinOp.apply .add .W64 (g 26) (BinOp.apply .mul .W64
              (BinOp.apply .add .W64 (g 29) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)) =
            g 26 + BinOp.apply .add .W64 (g 29) (BitVec.ofNat 64 1) * BitVec.ofNat 64 8
           rw [add64, mul8],
        hF'⟩, ?_⟩)
    · simp only [t1, List.mem_singleton] at hq
      subst hq
      rw [Env.base_eq (env := t1.envAt k (gOf σ11 (t1.envAt k g st.data)) st'.data)
        (b := gOf σ11 (t1.envAt k g st.data) 28) (n := 8) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · show (g 29).toNat < (BinOp.apply .add .W64 (g 29) (BitVec.ofNat 64 1)).toNat
      rw [e29n, h29]; omega
  · -- the call of the sort
    obtain ⟨hbuf', hF'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have hx := hexit hc.2.2.1
    have h21 : ¬ sizes.length < 21 := by simpa [SBool.eval, Sym.eval, ult64, h3] using hc.1
    refine .done _ (.inr (.inr (.inl ⟨_, hA.next (B := sd) hm hpc (σ := []) (p := 10)
      (lim := [(0, 0, 80), (10, 0, 8)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := []) (ex := []) (B := sd) (r := 10)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb10
        (Hb := Hp σ0 m0 (gOf [] (t1.envAt k g st.data))) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, decide_eq_false h21, by omega, σ1, hbuf',
        by rw [hx] at hF'; exact hF'⟩⟩)))
  · -- the call of the sort
    obtain ⟨hbuf', hF'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have hx := hexit hc.2.2.1
    have h21 : sizes.length < 21 := by simpa [SBool.eval, Sym.eval, ult64, h3] using hc.1
    have hn1 : sizes.length ≠ 1 := fun h => by
      have : (g 3 == BitVec.ofNat 64 1) = false := by simpa [SBool.eval, Sym.eval, eqW] using hc.2.1
      simp only [beq_eq_false_iff_ne, ne_eq] at this
      exact this (BitVec.eq_of_toNat_eq (by rw [h3, h]; rfl))
    refine .done _ (.inr (.inl ⟨_, hA.next (B := si) hm hpc (σ := []) (p := 10)
      (lim := [(0, 0, 80), (10, 0, 8)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := []) (ex := []) (B := si) (r := 10)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb10
        (Hb := Hp σ0 m0 (gOf [] (t1.envAt k g st.data))) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, decide_eq_true h21, by omega, σ1, hbuf',
        by rw [hx] at hF'; exact hF'⟩⟩))
  · -- one size: `calloc(8 n, 1)`
    obtain ⟨hbuf', hF'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have hx := hexit hc.2.1
    have hj0 : j = 0 := by
      have : g 3 = BitVec.ofNat 64 1 := by simpa [SBool.eval, Sym.eval, eqW] using hc.1
      have := congrArg BitVec.toNat this; rw [h3] at this; simp at this; omega
    subst hj0
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (t1.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := t1.envAt k g st.data) (b := g 17) (n := 88) rfl, base17 hA]
      exact BitVec.add_zero _
    have hrdi : (reg st1.data .rdi).toNat = 8 * sizes.length := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.var 27) rfl]; exact h27
    have hrsi : (reg st1.data .rsi).toNat = 1 := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi (.lit 1) rfl]; rfl
    have hord : UsizesAt st1.data.dmem (g 26) (offsetsOrder sizes) := by
      rw [order_one (by omega)]
      refine ⟨by have := hbuf'.2.2.1.2.1; unfold NoWrap at this ⊢; simp; omega, fun i hi => ?_⟩
      simp only [List.length_singleton] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact hF' 0 (by omega)
    have hscr : ∀ i < 8 * sizes.length, ¬scratch st1.data Sr (g 26 + BitVec.ofNat 64 i) :=
      fun i hi h => by
        obtain ⟨hm', ho⟩ := stack_ok hpre (callee_scratch hpre hSr hrsp h).2.2
        rcases (hbuf'.2.2.1.2.2 i hi).1 with h' | h'
        · exact ho h'
        · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm'; cases hm'
    have hPc := callee_rtPre hpre hSr hrsp hk0 hbuf'.1
    refine Eventually.mono (At2.call hA hm hpc (hcal σ1) ⟨hPc, by rw [hrdi, hrsi]; omega, (Coarsen.df_leaf hm).trans hdf⟩ rfl
      (σ := []) (res := [(.rax, 32)]) (resM := []) (p := 10) (lim := [(0, 0, 80), (10, 0, 8)])
      (clim := []) (cp := [])
      (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => .inr (.inr (.inr ⟨_, h⟩))
    intro st2 ⟨hpost, hdf2⟩
    obtain ⟨σ2, hal, hz⟩ := hpost
    refine ⟨CallEff.of_rt hal.1 hk0 hbuf'.1.2.2 (fun a h => .inl (.inl h))
        (fun a h => .inl (callee_scratch hpre hSr hrsp h).1) (fun a h => h.elim)
        (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi))
        (call_apart hpre hS hSr hA (fun r hr => by interval_cases r <;> rfl) rfl (by decide)
          hbuf'.1 hrsp (fun b n hb i hi => ?_) (G := fun _ => False) (fun _ _ _ _ _ _ h => h)),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => (Coarsen.cov_blk (σ := []) (ex := exOf [(.rax, 32)] []) (B := pc)
        (r := 10) (gC_gok _ _ _ _ _) (by decide +kernel) (by decide +kernel) hb10
        (Hb := Hp σ0 m0 (gC [] [(.rax, 32)] [] (t1.envAt k g st.data) st2.data)) hold h).elim .inl
        fun h => .inr (.inl h)) (fun h => .inr (.inl h)),
      calloc_pc hbuf'.1 hbuf'.2.1 hbuf'.2.2.1 hbuf'.2.2.2.1 hbuf'.2.2.2.2 hord h27 (by omega) hrdi
        hrsi hk0 hscr ⟨σ2, hal, hz⟩ hdf2 rfl⟩
    have hb' : (some (g 28, 8) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    rw [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hbo, addr_add]
    exact ⟨(hbuf'.2.2.1.2.2 (8 * 0 + i) (by omega)).1, (hbuf'.2.2.1.2.2 (8 * 0 + i) (by omega)).2⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
