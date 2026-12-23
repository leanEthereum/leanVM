module

public import ProverAsm.Bus.X64.LayoutTables.Kit
public import Elf.X64.Sym.Cfg.Got

/-!
# `dying_next`: loads, a leaf's words, conditions

- `load_bytes`, `load_usize`, `load_word`: what a load from a region reads.
- `usize_wrote`, `usize_kept`: a `usize` a leaf wrote, or one it left as the cut had it.
- `gOf_none`, `gOf_cut`, `gOf_some`, `gOf_ptr`: the ghosts at an edge.
- `cmp_eq`, `cmp_ult`, `and_self`, `zext16`: the conditions' operations on values; `c_zero`, `c_one`,
  `c_lt8`, `c_and7`, `c_one32`: a leaf's conditions on any value.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables

/-! ## Loads -/

/-- **A load of bytes** that are `x`'s: its low `n` bytes. -/
theorem load_bytes [Kraken.Labels] {env : Env} {r off n : Nat} {x : BitVec 64}
    (h : ∀ i < n, env.mem0.get? (env.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      some (byteOf x i)) :
    env.load r off n = BitVec.ofNat 64 (x.toNat % 2 ^ (8 * n)) := by
  have hbs : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off) ((List.range n).map (byteOf x)) := by
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [h i hi, List.getElem_map, List.getElem_range]
  rw [Env.load_of_bytesAt (by simp) hbs]
  have := ofBytes_byteOf x 0 n
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  rw [this, BitVec.ofInt_natCast]

/-- **A load of a `usize`.** -/
theorem load_usize [Kraken.Labels] {env : Env} {r off v : Nat}
    (h : UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 off) v) :
    env.load r off 8 = BitVec.ofNat 64 v := by
  rw [load_bytes (bytes_of_usizeAt h), BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide),
    Nat.mod_eq_of_lt h.1]

/-- **A load of a word** of `n` bytes. -/
theorem load_word [Kraken.Labels] {env : Env} {r off n v : Nat} (hn : n ≤ 8)
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) n v) (hv : v < 2 ^ (8 * n)) :
    env.load r off n = BitVec.ofNat 64 v := by
  have hv64 : v < 2 ^ 64 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
  rw [load_bytes (x := BitVec.ofNat 64 v) fun i hi => by
    rw [ProverAsm.Runtime.WordAt.byte h hi, byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64, Nat.pow_mul]]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64, Nat.mod_eq_of_lt hv]

/-- A region's base is its ghost. -/
theorem base_of [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : env.regions[r]? = some (b, n)) : env.base r = b := Env.base_eq h

/-! ## A leaf's words -/

/-- **A `usize` a leaf wrote** at `off` of region `r`. -/
theorem usize_wrote [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {r : Nat} {b : BitVec 64} {n o : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : o + 8 ≤ n) (hw : ∀ t < 8, findWrite r (o + t) Sy.mem = some (v, t)) :
    UsizeAt m.dmem (off b o) (v.eval env).toNat :=
  usizeAt_of_bytes fun t ht => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (o + t) (by omega)]
    unfold memByte
    rw [hw t ht]

/-- **Bytes a leaf left**: as the cut's memory had them. -/
theorem kept_bytes [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {r : Nat} {b : BitVec 64} {n o w : Nat} (hb : env.regions[r]? = some (b, n))
    (hoff : o + w ≤ n) (hw : ∀ t < w, findWrite r (o + t) Sy.mem = none) :
    ∀ t < w, m.dmem.get? (off b o + BitVec.ofNat 64 t) =
      env.mem0.get? (off b o + BitVec.ofNat 64 t) := fun t ht => by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (o + t) (by omega)]
  unfold memByte
  rw [hw t ht]

/-- **A `usize` a leaf left.** -/
theorem usize_kept [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {r : Nat} {b : BitVec 64} {n o v : Nat} (hb : env.regions[r]? = some (b, n))
    (hoff : o + 8 ≤ n) (hw : ∀ t < 8, findWrite r (o + t) Sy.mem = none)
    (h : UsizeAt env.mem0 (off b o) v) : UsizeAt m.dmem (off b o) v :=
  UsizeAt.of_eq h (kept_bytes hm hb hoff hw)

/-! ## Ghosts at an edge -/

/-- A ghost `σ` does not give is the cut's. -/
theorem gOf_none [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none, Sym.eval]

/-- A ghost `σ` does not give is the cut's ghost. -/
theorem gOf_cut [Host] {k : Nat} {g : Nat → BitVec 64} {σ : List (Nat × Sym)} {c : Cut2} {d : MachineData}
    {j : Nat} (h : σ.lookup j = none) :
    gOf σ (c.envAt k g d) j = g j :=
  gOf_none h

/-- A ghost `σ` gives. -/
theorem gOf_some [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} {v : Sym}
    (h : σ.lookup j = some v) : gOf σ env j = v.eval env := by
  simp only [gOf, sv, h, Option.getD_some]

/-- A ghost `σ` gives as a region's base. -/
theorem gOf_ptr [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j r : Nat} {b : BitVec 64} {n : Nat}
    (h : σ.lookup j = some (.ptr r 0)) (hr : env.regions[r]? = some (b, n)) : gOf σ env j = b := by
  rw [gOf_some h]
  show env.base r + BitVec.ofInt 64 0 = b
  rw [Env.base_eq hr]
  exact BitVec.add_zero _

/-- A ghost `σ` does not give. -/
theorem lookup_none {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q t ih =>
    obtain ⟨a, b⟩ := q
    have ha : a ≠ j := h _ List.mem_cons_self
    simp only [List.lookup_cons, show (j == a) = false from beq_eq_false_iff_ne.mpr ha.symm]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- A `usize`'s bytes are data memory. -/
theorem usize_mapped {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : Mapped d a 8 :=
  fun i hi => by rw [bytes_of_usizeAt h i hi]; rfl

/-! ## Operations -/

theorem not_dec_true {p : Prop} [Decidable p] (h : (!decide p) = true) : ¬p := by simpa using h

theorem not_dec_false {p : Prop} [Decidable p] (h : (!decide p) = false) : p := by simpa using h


@[simp] theorem envAt_vars [Host] (c : Cut2) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) (j : Nat) :
    (c.envAt k g d).vars j = g j := rfl


theorem cmp_eq (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

theorem cmp_ult (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

theorem and_self (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply, low, ext]

theorem add_eq (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext]

theorem sub_eq (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp [BinOp.apply, low, ext]

theorem and_eq (x y : BitVec 64) : BinOp.apply .and .W64 x y = x &&& y := by
  simp [BinOp.apply, low, ext]

theorem mul_eq (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

/-- The low three bits of a word. -/
theorem and7_toNat (x : BitVec 64) : (BinOp.apply .and .W64 x (BitVec.ofNat 64 7)).toNat = x.toNat % 8 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3

/-- `addq $-8`. -/
theorem add_neg8 {x : BitVec 64} (h : 8 ≤ x.toNat) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) x).toNat = x.toNat - 8 := by
  rw [add_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  omega

/-- `incq`. -/
theorem add_one {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 1)).toNat = x.toNat + 1 := by
  rw [add_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `subq`. -/
theorem sub_toNat {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (BinOp.apply .sub .W64 x y).toNat = x.toNat - y.toNat := by
  rw [sub_eq, BitVec.toNat_sub]
  have := x.isLt
  omega

/-- `cmpq $8`. -/
theorem cond_lt8 [Kraken.Labels] (env : Env) (j : Nat) :
    (SBool.cmp .ult .W64 (.var j) (.lit 8)).eval env = decide ((env.vars j).toNat < 8) := by
  simp [SBool.eval, Sym.eval, cmp_ult]

/-- `andq $7` with `je`. -/
theorem cond_and7 [Kraken.Labels] (env : Env) (j : Nat) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.lit 7)) (.lit 0)).eval env =
      decide ((env.vars j).toNat % 8 = 0) := by
  simp only [SBool.eval, Sym.eval, cmp_eq]
  rw [← and7_toNat]
  by_cases h : (BinOp.apply .and .W64 (env.vars j) (BitVec.ofNat 64 7)).toNat = 0
  · rw [decide_eq_true h, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa using h)
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    exact fun he => h (by rw [he]; rfl)

/-- `testq` with `je`. -/
theorem cond_zero [Kraken.Labels] (env : Env) (j : Nat) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env =
      decide ((env.vars j).toNat = 0) := by
  simp only [SBool.eval, Sym.eval, cmp_eq, and_self]
  by_cases h : (env.vars j).toNat = 0
  · rw [decide_eq_true h, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa using h)
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    exact fun he => h (by rw [he]; rfl)

/-- The equality test of the step loop: `incq %r8; cmpq %r8, %rdx`. -/
theorem cond_succ [Kraken.Labels] (env : Env) (h : (env.vars 27).toNat + 1 < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.var 28) (.bin .add .W64 (.var 27) (.lit 1))).eval env =
      decide ((env.vars 28).toNat = (env.vars 27).toNat + 1) := by
  simp only [SBool.eval, Sym.eval, cmp_eq]
  have e := add_one (x := env.vars 27) h
  by_cases hq : (env.vars 28).toNat = (env.vars 27).toNat + 1
  · rw [decide_eq_true hq, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [e, hq])
  · rw [decide_eq_false hq, beq_eq_false_iff_ne]
    exact fun he => hq (by rw [he, e])

/-- The loop by 8's test: `addq $-8; jne`. -/
theorem cond_sub8 [Kraken.Labels] (env : Env) (h : 8 ≤ (env.vars 29).toNat) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) (.var 29)) (.lit 0)).eval env =
      decide ((env.vars 29).toNat - 8 = 0) := by
  simp only [SBool.eval, Sym.eval, cmp_eq]
  have e := add_neg8 (x := env.vars 29) h
  by_cases hq : (env.vars 29).toNat - 8 = 0
  · rw [decide_eq_true hq, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [e, hq]; rfl)
  · rw [decide_eq_false hq, beq_eq_false_iff_ne]
    exact fun he => hq (by rw [← e, he]; rfl)

section
variable [Kraken.Labels] {env : Env} {x : Sym}

/-! ### A leaf's conditions on any value -/

theorem sb_not (b : SBool) : (SBool.not b).eval env = !(b.eval env) := rfl

theorem c_zero : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env =
    decide ((x.eval env).toNat = 0) := by
  simp only [SBool.eval, Sym.eval, cmp_eq, and_self]
  by_cases h : (x.eval env).toNat = 0
  · rw [decide_eq_true h, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa using h)
  · rw [decide_eq_false h, beq_eq_false_iff_ne]; exact fun he => h (by rw [he]; rfl)

theorem c_one : (SBool.cmp .eq .W64 x (.lit 1)).eval env = decide ((x.eval env).toNat = 1) := by
  simp only [SBool.eval, Sym.eval, cmp_eq]
  by_cases h : (x.eval env).toNat = 1
  · rw [decide_eq_true h, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa using h)
  · rw [decide_eq_false h, beq_eq_false_iff_ne]; exact fun he => h (by rw [he]; rfl)

theorem c_lt8 : (SBool.cmp .ult .W64 x (.lit 8)).eval env = decide ((x.eval env).toNat < 8) := by
  simp [SBool.eval, Sym.eval, cmp_ult]

theorem c_and7 : (SBool.cmp .eq .W64 (.bin .and .W64 x (.lit 7)) (.lit 0)).eval env =
    decide ((x.eval env).toNat % 8 = 0) := by
  simp only [SBool.eval, Sym.eval, cmp_eq]
  rw [← and7_toNat]
  by_cases h : (BinOp.apply .and .W64 (x.eval env) (BitVec.ofNat 64 7)).toNat = 0
  · rw [decide_eq_true h, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa using h)
  · rw [decide_eq_false h, beq_eq_false_iff_ne]; exact fun he => h (by rw [he]; rfl)

theorem c_one32 : (SBool.cmp .eq .W32 x (.lit 1)).eval env =
    decide ((x.eval env).toNat % 2 ^ 32 = 1) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits]
  by_cases h : (x.eval env).toNat % 2 ^ 32 = 1
  · rw [decide_eq_true h, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro he; apply h
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

end

/-- The edge after index `i` of a node at `x`: `552 + x + 8 i`. -/
theorem slot_addr (x : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 552)
        (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8))) =
      x + BitVec.ofNat 64 (544 + 8 * (i + 1)) := by
  rw [add_eq, add_eq, mul_eq, show 544 + 8 * (i + 1) = 552 + i * 8 by omega, BitVec.ofNat_add,
    BitVec.ofNat_mul]
  ac_rfl

/-- `cmpw`: an unsigned comparison of values below `2^16`. -/
theorem cmp_ult16 {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    CmpOp.apply .ult .W16 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- `movzwl`: a value below `2^16` zero-extended. -/
theorem zext16 {v : Nat} (hv : v < 2 ^ 16) :
    UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- `cmpq %rax, %r` with `jae`/`jb` on a zero-extended key count, loaded from region `r`. -/
theorem ult_len [Kraken.Labels] {env : Env} {x : Sym} {r len : Nat} (hlen : len ≤ 11)
    (h : env.load r 538 2 = BitVec.ofNat 64 len) :
    (SBool.cmp .ult .W64 x (.un (.zext .W16) .W32 (.load r 538 2))).eval env =
      decide ((x.eval env).toNat < len) := by
  simp only [SBool.eval, Sym.eval, h, zext16 (show len < 2 ^ 16 by omega), cmp_ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega)]

/-- `cmpl $1`, the low 32 bits of a `usize`. -/
theorem cmp32_one (v : Nat) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 (v % 2 ^ 32)) (BitVec.ofNat 64 1) = (v % 2 ^ 32 == 1) := by
  simp only [CmpOp.apply, low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
