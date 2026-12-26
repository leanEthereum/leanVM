module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.LoopKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.MultilinearStackOffsets

/-!
# `stack_offsets`: the fill's vector loop

`v_step`: 16 elements stored, then the loop again, or its end: the sort's call when the buffer is
filled, else the four-lane or the scalar loop.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Verifier.MultilinearStackOffsets

set_option Elab.async false

@[expose] public section

sym_walk wV := run code (jumpTable code) cuts v.i v.S

/-- `RSI` 128 bytes further (`SUB $-128`). -/
def rsi128 : Sym := .bin .sub .W64 (.var 29) (.lit 18446744073709551488)

/-- The edge from `v` to itself: 16 elements further. -/
def σVV : List (Nat × Sym) :=
  [(29, rsi128), (28, .bin .add .W64 (.var 26) rsi128), (41, .bin .add .W64 (.var 41) (.lit 16)),
    (42, .bin .add .W64 (.var 42) (.lit 16)), (43, .bin .add .W64 (.var 43) (.lit 16)),
    (44, .bin .add .W64 (.var 44) (.lit 16))]

/-- The edge from `v` to `t1`: the elements the vector loop filled. -/
def σV1 : List (Nat × Sym) :=
  [(29, .var 31), (28, .bin .add .W64 (.var 26) (.bin .mul .W64 (.var 31) (.lit 8)))]

/-- The edge from `v` to `t4`: the elements the vector loop filled, the four-lane loop's end, the
lanes. -/
def σV4 : List (Nat × Sym) :=
  [(29, .var 31), (30, .bin .and .W64 (.lit 1152921504606846972) (.var 3)), (41, .var 31),
    (42, .bin .or .W64 (.var 31) (.lit 1)), (43, .bin .or .W64 (.var 31) (.lit 2)),
    (44, .bin .or .W64 (.var 31) (.lit 3)),
    (28, .bin .add .W64 (.var 26) (.bin .mul .W64 (.var 31) (.lit 8)))]

theorem sub128 (x : BitVec 64) :
    BinOp.apply .sub .W64 x (BitVec.ofNat 64 18446744073709551488) = x + BitVec.ofNat 64 128 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := x.isLt
  norm_num
  omega

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext]

theorem eqW (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

/-- **The 16 words the vector loop stores**: word `t` the element `j + t`. -/
theorem words16 [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {b : BitVec 64} (hb : env.regions[10]? = some (b, 128))
    (hw : ∀ t < 16, ∀ u < 8, findWrite 10 (8 * t + u) Sy.mem = some (laneSym t, u)) {j : Nat}
    (hl : ∀ l < 4, (env.vars (41 + l)).toNat = j + l) (hj : j + 16 < 2 ^ 64) :
    ∀ t < 16, UsizeAt m.dmem (b + BitVec.ofNat 64 (8 * t)) (j + t) := by
  intro t ht
  have := Coarsen.usize_leaf (off := 8 * t) (v := laneSym t) hm hb (by omega) (hw t ht)
  convert this using 1
  unfold laneSym
  split
  · rename_i h
    show j + t = (env.vars (41 + t)).toNat
    rw [hl t h]
  · rename_i h
    show j + t = (BinOp.apply .add .W64 (env.vars (41 + t % 4)) (BitVec.ofNat 64 (t / 4 * 4))).toNat
    rw [add64, BitVec.toNat_add, BitVec.toNat_ofNat, hl (t % 4) (by omega),
      Nat.mod_eq_of_lt (show t / 4 * 4 < 2 ^ 64 by omega)]
    omega

/-- `Filled` 16 further, from the 16 words at its end. -/
theorem Filled.push16 {d : DataMem} {b : BitVec 64} {j : Nat} (h : Filled d b j)
    (hw : ∀ t < 16, UsizeAt d (b + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (8 * t)) (j + t)) :
    Filled d b (j + 16) := fun i hi => by
  by_cases hij : i < j
  · exact h i hij
  · have := hw (i - j) (by omega)
    rwa [addr_add, show 8 * j + 8 * (i - j) = 8 * i by omega, show j + (i - j) = i by omega] at this

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData}

/-- **The fill's vector loop**: 16 elements stored; the loop again, or the sort's call, or the
four-lane or scalar loop, each further. -/
theorem v_step (hp : Placed code k) (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v (PV rt σ0 m0 sizes) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v (PV rt σ0 m0 sizes) g' st' (rtRel σ0.own) ∧
        (g 29).toNat / 8 < (g' 29).toNat / 8) ∨
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) t4 (PT4 rt σ0 m0 sizes) g' st' (rtRel σ0.own) ∧
        (g 29).toNat / 8 < (g' 29).toNat) ∨
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) t1 (PT1 rt σ0 m0 sizes) g' st' (rtRel σ0.own) ∧
        (g 29).toNat / 8 < (g' 29).toNat) ∨
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) si (PS true rt σ0 m0 sizes) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) sd (PS false rt σ0 m0 sizes) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, h27, σ1, hbuf, j, hj16, hjlt, h29, h30, h31, h28, hlanes, hF⟩ := hA.p
  have hn8 := len8 hpre
  have hn63 : 8 * sizes.length < 2 ^ 63 := (pre_parts hpre).2.2.2.2.2.2.1
  have h3 : (g 3).toNat = sizes.length := by
    rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]; exact (pre_parts hpre).2.2.2.1
  have hle : sizes.length / 16 * 16 ≤ sizes.length := Nat.div_mul_le_self _ _
  have hb10 : (v.envAt k g st.data).regions[10]? = some (g 28, 128) := rfl
  have h29' : g 29 = BitVec.ofNat 64 (8 * j) := BitVec.eq_of_toNat_eq (by rw [h29]; simp; omega)
  have hbo : g 28 = g 26 + BitVec.ofNat 64 (8 * j) := by rw [h28, h29']
  have hjn : 8 * j + 128 ≤ 8 * sizes.length := by omega
  -- across any leaf: the buffer, the filled words, the 16 new ones
  have hleaf : ∀ {st' : MachineState} {Sy : SState}, Match (v.envAt k g st.data) Sy st'.data →
      writesWithin Sy [(0, 0, 80), (10, 0, 128)] = true →
      (∀ t < 16, ∀ u < 8, findWrite 10 (8 * t + u) Sy.mem = some (laneSym t, u)) →
      BufAt rt σ0 m0 sizes.length σ1 g st'.data ∧ Filled st'.data.dmem (g 26) (j + 16) :=
    fun hm hw hwr => by
      refine ⟨BufAt.leaf hpre hS hA rfl hb10 hbo hjn hm hw (by decide) hbuf, ?_⟩
      refine (Filled.leaf hpre hS hA rfl hb10 hbo hjn hm hw (by decide) hbuf hF).push16 ?_
      rw [← hbo]
      exact words16 hm hb10 hwr hlanes (by omega)
  -- the old 128 bytes are the heap's
  have hold : ∀ i < 128, Hp σ0 m0 g (g 28 + BitVec.ofNat 64 i) := fun i hi => by
    rw [hbo, addr_add]; exact (hbuf.2.2.1.2.2 (8 * j + i) (by omega)).1
  have hexit : (SBool.not (SBool.cmp .eq .W64 (.var 30) rsi128)).eval
      (v.envAt k g st.data) = false → j + 16 = sizes.length / 16 * 16 := fun h => by
    have : g 30 = g 29 + BitVec.ofNat 64 128 := by
      simpa [SBool.eval, Sym.eval, eqW, sub128, rsi128] using h
    have := congrArg BitVec.toNat this
    rw [h30, BitVec.toNat_add, h29, BitVec.toNat_ofNat] at this
    omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wV
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the loop again
    obtain ⟨hbuf', hF'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have hne : g 30 ≠ g 29 + BitVec.ofNat 64 128 := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eqW, sub128, rsi128] using this
    have hlt : j + 16 < sizes.length / 16 * 16 := by
      have h1 : j + 16 ≤ sizes.length / 16 * 16 := by omega
      rcases Nat.lt_or_eq_of_le h1 with h | h
      · exact h
      · exfalso; apply hne; apply BitVec.eq_of_toNat_eq
        rw [h30, BitVec.toNat_add, h29, BitVec.toNat_ofNat]; omega
    have e29n : (BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 18446744073709551488)).toNat =
        8 * (j + 16) := by
      rw [sub128, BitVec.toNat_add, h29, BitVec.toNat_ofNat]; omega
    have e28 : BinOp.apply .add .W64 (g 26) (BinOp.apply .sub .W64 (g 29)
        (BitVec.ofNat 64 18446744073709551488)) = g 26 + BitVec.ofNat 64 (8 * (j + 16)) := by
      rw [add64]; congr 1; exact BitVec.eq_of_toNat_eq (by rw [e29n]; simp; omega)
    have hslot : NewBlk σ0 m0 σ1 st'.data (gOf σVV (v.envAt k g st.data) 28) 128 := by
      have := hbuf'.2.2.1.sub (o := 8 * (j + 16)) (n' := 128) (by omega) (by decide)
      rw [← e28] at this
      exact this
    refine .done _ (.inl ⟨_, hA.next (B := v) hm hpc (σ := σVV) (p := 10)
      (lim := [(0, 0, 80), (10, 0, 128)]) (by decide +kernel)
      (fresh_slot hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl
        (fun r hr => by interval_cases r <;> rfl) rfl
        (by decide) (by decide) rfl hslot)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σVV) (ex := []) (B := v) (r := 10)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb10
        (Hb := Hp σ0 m0 (gOf σVV (v.envAt k g st.data))) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, σ1, hbuf', j + 16, by omega, hlt, e29n, h30, h31,
        by show BinOp.apply .add .W64 (g 26) _ = g 26 + _; rw [add64]; rfl,
        fun l hl => ?_, hF'⟩, ?_⟩)
    · simp only [v, List.mem_singleton] at hq
      subst hq
      rw [Env.base_eq (env := v.envAt k (gOf σVV (v.envAt k g st.data)) st'.data)
        (b := gOf σVV (v.envAt k g st.data) 28) (n := 128) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · have hl' := hlanes l hl
      interval_cases l <;>
        (show (BinOp.apply .add .W64 (g _) (BitVec.ofNat 64 16)).toNat = _
         rw [add64, BitVec.toNat_add, BitVec.toNat_ofNat, hl']; omega)
    · show (g 29).toNat / 8 < (BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 18446744073709551488)).toNat / 8
      rw [e29n, h29]; omega
  · -- the call of the sort
    obtain ⟨hbuf', hF'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have hx := hexit hc.2.2.1
    have h21 : ¬ sizes.length < 21 := by simpa [SBool.eval, Sym.eval, ult64, h3] using hc.1
    have heq : sizes.length = sizes.length / 16 * 16 := by
      have : g 3 = g 31 := by simpa [SBool.eval, Sym.eval, eqW] using hc.2.1
      have := congrArg BitVec.toNat this; rw [h3, h31] at this; exact this
    refine .done _ (.inr (.inr (.inr (.inr ⟨_, hA.next (B := sd) hm hpc (σ := []) (p := 10)
      (lim := [(0, 0, 80), (10, 0, 128)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := []) (ex := []) (B := sd) (r := 10)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb10
        (Hb := Hp σ0 m0 (gOf [] (v.envAt k g st.data))) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, decide_eq_false h21, by omega, σ1, hbuf',
        by rw [hx, ← heq] at hF'; exact hF'⟩⟩))))
  · -- the call of the sort
    obtain ⟨hbuf', hF'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have hx := hexit hc.2.2.1
    have h21 : sizes.length < 21 := by simpa [SBool.eval, Sym.eval, ult64, h3] using hc.1
    have heq : sizes.length = sizes.length / 16 * 16 := by
      have : g 3 = g 31 := by simpa [SBool.eval, Sym.eval, eqW] using hc.2.1
      have := congrArg BitVec.toNat this; rw [h3, h31] at this; exact this
    refine .done _ (.inr (.inr (.inr (.inl ⟨_, hA.next (B := si) hm hpc (σ := []) (p := 10)
      (lim := [(0, 0, 80), (10, 0, 128)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := []) (ex := []) (B := si) (r := 10)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb10
        (Hb := Hp σ0 m0 (gOf [] (v.envAt k g st.data))) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, decide_eq_true h21, by omega, σ1, hbuf',
        by rw [hx, ← heq] at hF'; exact hF'⟩⟩))))
  · -- the scalar loop
    obtain ⟨hbuf', hF'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have hx := hexit hc.2.2.1
    have hne : sizes.length ≠ sizes.length / 16 * 16 := fun h => by
      have : (g 3 == g 31) = false := by simpa [SBool.eval, Sym.eval, eqW] using hc.2.1
      simp only [beq_eq_false_iff_ne, ne_eq] at this
      exact this (BitVec.eq_of_toNat_eq (by rw [h3, h31]; exact h))
    have e28 : BinOp.apply .add .W64 (g 26) (BinOp.apply .mul .W64 (g 31) (BitVec.ofNat 64 8)) =
        g 26 + BitVec.ofNat 64 (8 * (j + 16)) := by
      rw [add64, mul8]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [mul8_toNat (by omega), h31, BitVec.toNat_ofNat]; omega
    have hslot : NewBlk σ0 m0 σ1 st'.data (gOf σV1 (v.envAt k g st.data) 28) 8 := by
      have := hbuf'.2.2.1.sub (o := 8 * (j + 16)) (n' := 8) (by omega) (by decide)
      rw [← e28] at this
      exact this
    refine .done _ (.inr (.inr (.inl ⟨_, hA.next (B := t1) hm hpc (σ := σV1) (p := 10)
      (lim := [(0, 0, 80), (10, 0, 128)]) (by decide +kernel)
      (fresh_slot hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl
        (fun r hr => by interval_cases r <;> rfl) rfl (by decide) (by decide) rfl hslot)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σV1) (ex := []) (B := t1) (r := 10)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb10
        (Hb := Hp σ0 m0 (gOf σV1 (v.envAt k g st.data))) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, σ1, hbuf', j + 16, by omega,
        by show (g 31).toNat = _; rw [h31]; omega,
        by show BinOp.apply .add .W64 (g 26) (BinOp.apply .mul .W64 (g 31) (BitVec.ofNat 64 8)) =
          g 26 + g 31 * BitVec.ofNat 64 8; rw [add64, mul8],
        hF'⟩, by show (g 29).toNat / 8 < (g 31).toNat; rw [h29, h31]; omega⟩)))
    simp only [t1, List.mem_singleton] at hq
    subst hq
    rw [Env.base_eq (env := t1.envAt k (gOf σV1 (v.envAt k g st.data)) st'.data)
      (b := gOf σV1 (v.envAt k g st.data) 28) (n := 8) rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · -- the four-lane loop
    obtain ⟨hbuf', hF'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have hx := hexit hc.2.2.1
    have hne : sizes.length ≠ sizes.length / 16 * 16 := fun h => by
      have : (g 3 == g 31) = false := by simpa [SBool.eval, Sym.eval, eqW] using hc.2.1
      simp only [beq_eq_false_iff_ne, ne_eq] at this
      exact this (BitVec.eq_of_toNat_eq (by rw [h3, h31]; exact h))
    have h12 : ¬ sizes.length % 16 < 4 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, test12, decide_eq_false_iff_not] at this
      rw [show (v.envAt k g st.data).vars 3 = g 3 from rfl, h3] at this
      exact this
    have e28 : BinOp.apply .add .W64 (g 26) (BinOp.apply .mul .W64 (g 31) (BitVec.ofNat 64 8)) =
        g 26 + BitVec.ofNat 64 (8 * (j + 16)) := by
      rw [add64, mul8]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [mul8_toNat (by omega), h31, BitVec.toNat_ofNat]; omega
    have hslot : NewBlk σ0 m0 σ1 st'.data (gOf σV4 (v.envAt k g st.data) 28) 32 := by
      have := hbuf'.2.2.1.sub (o := 8 * (j + 16)) (n' := 32) (by omega) (by decide)
      rw [← e28] at this
      exact this
    have h31m : (g 31).toNat % 4 = 0 := by rw [h31]; omega
    refine .done _ (.inr (.inl ⟨_, hA.next (B := t4) hm hpc (σ := σV4) (p := 10)
      (lim := [(0, 0, 80), (10, 0, 128)]) (by decide +kernel)
      (fresh_slot hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl
        (fun r hr => by interval_cases r <;> rfl) rfl (by decide) (by decide) rfl hslot)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σV4) (ex := []) (B := t4) (r := 10)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb10
        (Hb := Hp σ0 m0 (gOf σV4 (v.envAt k g st.data))) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, σ1, hbuf', j + 16, by omega, by omega,
        by show (g 31).toNat = _; rw [h31]; omega, mask4 h3 hn63,
        by show BinOp.apply .add .W64 (g 26) (BinOp.apply .mul .W64 (g 31) (BitVec.ofNat 64 8)) =
          g 26 + g 31 * BitVec.ofNat 64 8; rw [add64, mul8],
        fun l hl => ?_, hF'⟩, by show (g 29).toNat / 8 < (g 31).toNat; rw [h29, h31]; omega⟩))
    · simp only [t4, List.mem_singleton] at hq
      subst hq
      rw [Env.base_eq (env := t4.envAt k (gOf σV4 (v.envAt k g st.data)) st'.data)
        (b := gOf σV4 (v.envAt k g st.data) 28) (n := 32) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · interval_cases l
      · show (g 31).toNat = _; rw [h31]; omega
      · show (BinOp.apply .or .W64 (g 31) (BitVec.ofNat 64 1)).toNat = _
        rw [or_small h31m (by decide), h31]; omega
      · show (BinOp.apply .or .W64 (g 31) (BitVec.ofNat 64 2)).toNat = _
        rw [or_small h31m (by decide), h31]; omega
      · show (BinOp.apply .or .W64 (g 31) (BitVec.ofNat 64 3)).toNat = _
        rw [or_small h31m (by decide), h31]; omega

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
