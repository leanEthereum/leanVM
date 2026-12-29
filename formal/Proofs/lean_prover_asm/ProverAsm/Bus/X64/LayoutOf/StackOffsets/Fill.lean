module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Kit
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Start
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.MultilinearStackOffsets

/-!
# `stack_offsets`: after `malloc`

`pm_step`: a null buffer ends at `handle_error`; else the fill starts, in its vector loop (`v`) from
`16` elements, its four-lane loop (`t4`) from `4`, its scalar loop (`t1`) below.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Verifier.MultilinearStackOffsets

set_option Elab.async false

@[expose] public section

sym_walk wPm := run code (jumpTable code) cuts pm.i pm.S

/-- The edge from `pm` to `v`: nothing filled, the vector loop's end in bytes and elements, the
lanes `0, 1, 2, 3`. -/
def σPV : List (Nat × Sym) :=
  [(29, .lit 0), (30, .bin .and .W64 (.var 27) (.lit 18446744073709551488)),
    (31, .bin .and .W64 (.var 3) (.lit 1152921504606846960)), (28, .var 26), (41, .lit 0),
    (42, .lit 1), (43, .lit 2), (44, .lit 3)]

/-- The edge from `pm` to `t4`: nothing filled, the loop's end, the lanes `0, 1, 2, 3`. -/
def σP4 : List (Nat × Sym) :=
  [(29, .lit 0), (30, .bin .and .W64 (.lit 1152921504606846972) (.var 3)), (28, .var 26),
    (41, .lit 0), (42, .lit 1), (43, .lit 2), (44, .lit 3)]

/-- The edge from `pm` to `t1`: nothing filled. -/
def σP1 : List (Nat × Sym) := [(29, .lit 0), (28, .var 26)]

/-- `x` with its low `k` bits cleared, below `2^w`. -/
theorem and_mask (x w k : Nat) (hx : x < 2 ^ w) (hk : k ≤ w) :
    x &&& (2 ^ w - 2 ^ k) = x / 2 ^ k * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  have hm : 2 ^ w - 2 ^ k = 2 ^ k * (2 ^ (w - k) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_cancel' hk]
  by_cases hik : k ≤ i
  · by_cases hiw : i < w
    · have : (2 ^ w - 2 ^ k).testBit i = true := by
        rw [hm, Nat.mul_comm, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
        simp [hik]; omega
      simp [this, hik, Nat.sub_add_cancel hik]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have h2 : x.testBit (i - k + k) = false := by rw [Nat.sub_add_cancel hik]; exact this
      simp [this, h2]
  · have : (2 ^ w - 2 ^ k).testBit i = false := by
      rw [hm, Nat.mul_comm, Nat.testBit_mul_two_pow]
      simp; omega
    simp [this, hik]

theorem andW (x y : BitVec 64) : BinOp.apply .and .W64 x y = x &&& y := by
  simp [BinOp.apply, low, ext]

theorem ult64 (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

/-- `8 n` with its low 7 bits cleared: `8 (n / 16 · 16)`. -/
theorem mask128 {x : BitVec 64} {n : Nat} (h : x.toNat = 8 * n) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 18446744073709551488)).toNat = 8 * (n / 16 * 16) := by
  rw [andW, BitVec.toNat_and, BitVec.toNat_ofNat, h,
    show 18446744073709551488 % 2 ^ 64 = 2 ^ 64 - 2 ^ 7 by norm_num,
    and_mask _ _ _ (by have := x.isLt; omega) (by norm_num)]
  omega

/-- `n` with its low 4 bits cleared, `n < 2^60`. -/
theorem mask16 {x : BitVec 64} {n : Nat} (h : x.toNat = n) (hn : 8 * n < 2 ^ 63) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 1152921504606846960)).toNat = n / 16 * 16 := by
  rw [andW, BitVec.toNat_and, BitVec.toNat_ofNat, h,
    show 1152921504606846960 % 2 ^ 64 = 2 ^ 60 - 2 ^ 4 by norm_num,
    and_mask _ _ _ (by omega) (by norm_num)]
  norm_num

/-- `n` with its low 2 bits cleared, `n < 2^60`. -/
theorem mask4 {x : BitVec 64} {n : Nat} (h : x.toNat = n) (hn : 8 * n < 2 ^ 63) :
    (BinOp.apply .and .W64 (BitVec.ofNat 64 1152921504606846972) x).toNat = n / 4 * 4 := by
  rw [andW, BitVec.toNat_and, BitVec.toNat_ofNat, h, Nat.and_comm,
    show 1152921504606846972 % 2 ^ 64 = 2 ^ 60 - 2 ^ 2 by norm_num,
    and_mask _ _ _ (by omega) (by norm_num)]
  norm_num

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData}

/-- **After `malloc`**: a null buffer ends at `handle_error`; else one of the fill's loops. -/
theorem pm_step {Stp : MachineState → Prop} (hst : ∀ st, AllocStop st → Stp st)
    (hp : Placed code k) (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) pm (PPm rt σ0 m0 sizes) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done Stp rt S σ0 sizes m0 st' ∨
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v (PV rt σ0 m0 sizes) g' st' (rtRel σ0.own)) ∨
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) t4 (PT4 rt σ0 m0 sizes) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) t1 (PT1 rt σ0 m0 sizes) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, h27, hnpos, σ1, hrt, hcase⟩ := hA.p
  have hn8 := len8 hpre
  have hn63 : 8 * sizes.length < 2 ^ 63 := (pre_parts hpre).2.2.2.2.2.2.1
  have h3 : (g 3).toNat = sizes.length := by
    rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]; exact (pre_parts hpre).2.2.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPm ⟨rfl, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (.inr (hst _ (.inr ⟨hpc.1, by
      rw [show reg st'.data .rdi = _ from hm.regs .rdi (.lit 8) rfl]
      show BitVec.ofNat 64 8 ≠ 0
      decide⟩))))
  · have hcA := hc.1; have hcz := hc.2.2.1
    have h16 : ¬ sizes.length < 16 := by simpa [SBool.eval, Sym.eval, ult64, h3] using hcA
    have hz : g 26 ≠ 0#64 := by
      have : (BinOp.apply .and .W64 (g 26) (g 26) == 0#64) = false := by
        simpa [SBool.eval, Sym.eval, eq64] using hcz
      simpa [and64] using this
    obtain ⟨-, hbuf⟩ := hcase.resolve_left fun h => hz h.1
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hbuf' : BufAt rt σ0 m0 sizes.length σ1 g st'.data :=
      ⟨rtAt_leaf (lim := []) hpre hS hA rfl hm (by decide +kernel) (by decide +kernel) hbuf.1,
        hbuf.2.1, hbuf.2.2.1.kept hk, hbuf.2.2.2⟩
    have hslot : NewBlk σ0 m0 σ1 st'.data (g 26) 128 := by
      have := hbuf'.2.2.1.sub (o := 0) (n' := 128) (by omega) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    refine .done _ (.inr (.inl ⟨_, hA.next (B := v) hm hpc (σ := σPV) (p := 10) (lim := [])
      (by decide +kernel)
      (fresh_slot hpre hS hA (fun r hr => rfl) rfl (fun r hr => by interval_cases r <;> rfl) rfl
        (by decide) (by decide) rfl hslot)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, σ1, hbuf', 0, rfl, by omega, rfl, mask128 h27,
        mask16 h3 hn63,
        by show g 26 = g 26 + BitVec.ofNat 64 0; simp,
        fun l hl => by interval_cases l <;> rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩))
    simp only [v, List.mem_singleton] at hq
    subst hq
    rw [Env.base_eq (env := v.envAt k (gOf σPV (pm.envAt k g st.data)) st'.data) (b := g 26)
      (n := 128) rfl]
    simp [Sym.eval, BinOp.apply, low, ext]
    show g 26 + BitVec.ofNat 64 0 = g 26
    simp
  · have hcA := hc.1; have hcB := hc.2.1; have hcz := hc.2.2.1
    have h16 : sizes.length < 16 := by simpa [SBool.eval, Sym.eval, ult64, h3] using hcA
    have h4 : ¬ sizes.length < 4 := by simpa [SBool.eval, Sym.eval, ult64, h3] using hcB
    have hz : g 26 ≠ 0#64 := by
      have : (BinOp.apply .and .W64 (g 26) (g 26) == 0#64) = false := by
        simpa [SBool.eval, Sym.eval, eq64] using hcz
      simpa [and64] using this
    obtain ⟨-, hbuf⟩ := hcase.resolve_left fun h => hz h.1
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hbuf' : BufAt rt σ0 m0 sizes.length σ1 g st'.data :=
      ⟨rtAt_leaf (lim := []) hpre hS hA rfl hm (by decide +kernel) (by decide +kernel) hbuf.1,
        hbuf.2.1, hbuf.2.2.1.kept hk, hbuf.2.2.2⟩
    have hslot : NewBlk σ0 m0 σ1 st'.data (g 26) 32 := by
      have := hbuf'.2.2.1.sub (o := 0) (n' := 32) (by omega) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    refine .done _ (.inr (.inr (.inl ⟨_, hA.next (B := t4) hm hpc (σ := σP4) (p := 10) (lim := [])
      (by decide +kernel)
      (fresh_slot hpre hS hA (fun r hr => rfl) rfl (fun r hr => by interval_cases r <;> rfl) rfl
        (by decide) (by decide) rfl hslot)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, σ1, hbuf', 0, rfl, by omega, rfl, mask4 h3 hn63,
        by show g 26 = g 26 + BitVec.ofNat 64 0 * BitVec.ofNat 64 8; simp,
        fun l hl => by interval_cases l <;> rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩)))
    simp only [t4, List.mem_singleton] at hq
    subst hq
    rw [Env.base_eq (env := t4.envAt k (gOf σP4 (pm.envAt k g st.data)) st'.data) (b := g 26)
      (n := 32) rfl]
    simp [Sym.eval, BinOp.apply, low, ext]
    show g 26 + BitVec.ofNat 64 0 * 8#64 = g 26
    simp
  · have hcA := hc.1; have hcz := hc.2.1
    have h4 : sizes.length < 4 := by simpa [SBool.eval, Sym.eval, ult64, h3] using hcA
    have hz : g 26 ≠ 0#64 := by
      have : (BinOp.apply .and .W64 (g 26) (g 26) == 0#64) = false := by
        simpa [SBool.eval, Sym.eval, eq64] using hcz
      simpa [and64] using this
    obtain ⟨-, hbuf⟩ := hcase.resolve_left fun h => hz h.1
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hbuf' : BufAt rt σ0 m0 sizes.length σ1 g st'.data :=
      ⟨rtAt_leaf (lim := []) hpre hS hA rfl hm (by decide +kernel) (by decide +kernel) hbuf.1,
        hbuf.2.1, hbuf.2.2.1.kept hk, hbuf.2.2.2⟩
    have hslot : NewBlk σ0 m0 σ1 st'.data (g 26) 8 := by
      have := hbuf'.2.2.1.sub (o := 0) (n' := 8) (by omega) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    refine .done _ (.inr (.inr (.inr ⟨_, hA.next (B := t1) hm hpc (σ := σP1) (p := 10) (lim := [])
      (by decide +kernel)
      (fresh_slot hpre hS hA (fun r hr => rfl) rfl (fun r hr => by interval_cases r <;> rfl) rfl
        (by decide) (by decide) rfl hslot)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, σ1, hbuf', 0, hnpos, rfl,
        by show g 26 = g 26 + BitVec.ofNat 64 0 * BitVec.ofNat 64 8; simp,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩)))
    simp only [t1, List.mem_singleton] at hq
    subst hq
    rw [Env.base_eq (env := t1.envAt k (gOf σP1 (pm.envAt k g st.data)) st'.data) (b := g 26)
      (n := 8) rfl]
    simp [Sym.eval, BinOp.apply, low, ext]
    show g 26 + BitVec.ofNat 64 0 * 8#64 = g 26
    simp

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
