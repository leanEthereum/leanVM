module

public import ProverAsm.Bus.X64.Sort.IpnKey.Facts

/-!
# An `ipnsort` by a key word: its compare

`KeyElem`: elements of `sz` bytes (`At`), each compared by its key, the word at `ko` (`keyAt`), as
`ipnsort<(usize, Placement)>` (by `index`) and `ipnsort<Range<usize>>` (by `start`) compare them. `KeyElem.scan`: the
`ScanElem` of their scan (`keyShape`), its compare one `cmp` of two keys: RAX, RCX the first two keys (ghosts 18, 19),
R9 the key before `i` (21), R8 `i`'s key's word (region 1).
-/

namespace ProverAsm.Bus.X64.Sort.IpnKey

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

/-- Elements of `sz` bytes compared by the word at `ko`, their key. -/
structure KeyElem (α : Type) (sz ko : Nat) where
  dflt : α
  At : DataMem → BitVec 64 → α → Prop
  key : α → Nat
  moves : Moves At sz
  keyAt : ∀ d a x, At d a x → UsizeAt d (off a ko) (key x)
  mapped : ElemMapped At sz
  hko : ko + 8 ≤ sz

variable {α : Type} {sz ko : Nat}

section
variable (K : KeyElem α sz ko)

/-- Element `i`'s key. -/
def kw (xs : List α) (i : Nat) : Nat := K.key (xs.getD i K.dflt)

/-- Element `i`'s key, as the code reads it. -/
def kb (xs : List α) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (kw K xs i)

end

section
variable {K : KeyElem α sz ko}

/-- A key is a `usize`. -/
theorem kw_lt {d : DataMem} {v : BitVec 64} {xs : List α} (hv : ElemsAt K.At sz d v xs) {i : Nat}
    (hi : i < xs.length) : kw K xs i < 2 ^ 64 := by
  rw [kw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact (K.keyAt _ _ _ (hv i hi)).1

theorem kb_toNat {d : DataMem} {v : BitVec 64} {xs : List α} (hv : ElemsAt K.At sz d v xs) {i : Nat}
    (hi : i < xs.length) : (kb K xs i).toNat = kw K xs i := by
  rw [kb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (kw_lt hv hi)]

/-- **A key's load**: from a region at it, the slice in the environment's memory. -/
theorem load_key [Kraken.Labels] {env : Env} {r nr o : Nat} {b v : BitVec 64} {xs : List α}
    (hb : env.regions[r]? = some (b, nr)) (hv : ElemsAt K.At sz env.mem0 v xs) {i : Nat}
    (hi : i < xs.length) (ho : b + BitVec.ofNat 64 o = v + BitVec.ofNat 64 (sz * i + ko)) :
    env.load r o 8 = kb K xs i := by
  rw [kb, kw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  refine Coarsen.load_usize hb ?_
  rw [ho]
  have := K.keyAt _ _ _ (hv i hi)
  simp only [off, addr_add] at this
  exact this

end

/-! ## The compare -/

/-- The scan's compare, `cur < prev`. -/
def brk : SBool := .cmp .ult .W64 (.load 1 0 8) (.var 21)

/-- The scan's break: `cur < prev` for a non-descending run, its negation for a strictly descending one. -/
def brkC : Bool → SBool
  | true => brk.not
  | false => brk

/-- The first comparison, of the second key with the first. -/
def c0C (sz ko : Nat) : SBool := (SBool.cmp .ult .W64 (.load 1 (sz + ko) 8) (.load 1 ko 8)).not

/-- From `c0` to the scan at `2`: the first two keys, `i = 2`, the key before it, element `2`'s key's address. -/
def σ0 (sz ko : Nat) : List (Nat × Sym) :=
  [(18, .load 1 ko 8), (19, .load 1 (sz + ko) 8), (20, .lit 2), (21, .load 1 (sz + ko) 8),
    (22, .bin .add .W64 (.var 5) (.lit (2 * sz + ko)))]

/-- The scan's next step: `i + 1`, the key read, the next key's address. -/
def σ1 (sz : Nat) : List (Nat × Sym) :=
  [(20, .bin .add .W64 (.var 20) (.lit 1)), (21, .load 1 0 8), (22, .ptr 1 sz)]

section
variable [Kraken.Labels] {K : KeyElem α sz ko} {E : Env} {xs : List α}

theorem key_c0 (hn : 2 ≤ xs.length) (hr : E.regions[1]? = some (E.vars 5, 2 * sz))
    (hv : ElemsAt K.At sz E.mem0 (E.vars 5) xs) :
    ((c0C sz ko).eval E = true ↔ K.key (xs.getD 0 K.dflt) ≤ K.key (xs.getD 1 K.dflt)) ∧
      (gOf (σ0 sz ko) E 18 = kb K xs 0 ∧ gOf (σ0 sz ko) E 19 = kb K xs 1 ∧ gOf (σ0 sz ko) E 21 = kb K xs (2 - 1)) ∧
      gOf (σ0 sz ko) E 17 = E.vars 17 ∧ gOf (σ0 sz ko) E 20 = BitVec.ofNat 64 2 ∧
      gOf (σ0 sz ko) E 22 = E.vars 5 + BitVec.ofNat 64 (2 * sz + ko) := by
  have L0 : E.load 1 ko 8 = kb K xs 0 := load_key hr hv (by omega) (by rw [Nat.mul_zero, Nat.zero_add])
  have L1 : E.load 1 (sz + ko) 8 = kb K xs 1 := load_key hr hv (by omega) (by rw [Nat.mul_one])
  have k0 := kb_toNat hv (show 0 < xs.length by omega)
  have k1 := kb_toNat hv (show 1 < xs.length by omega)
  refine ⟨?_, ⟨L0, L1, L1⟩, rfl, rfl, ?_⟩
  · show (!(SBool.cmp .ult .W64 (.load 1 (sz + ko) 8) (.load 1 ko 8)).eval E) = true ↔ _
    rw [ev_ult, ev_load, ev_load, L0, L1, k0, k1, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  · show BinOp.apply .add .W64 (E.vars 5) (BitVec.ofNat 64 (2 * sz + ko)) = _
    simp only [BinOp.apply, low_W64, ext_W64]

theorem key_scan {v : BitVec 64} {i : Nat} (hi2 : 2 ≤ i) (hi : i < xs.length)
    (hG : E.vars 18 = kb K xs 0 ∧ E.vars 19 = kb K xs 1 ∧ E.vars 21 = kb K xs (i - 1))
    (h22 : E.vars 22 = v + BitVec.ofNat 64 (sz * i + ko)) (hr : E.regions[1]? = some (E.vars 22, 8))
    (hv : ElemsAt K.At sz E.mem0 v xs) :
    (∀ down, (brkC down).eval E = true ↔
      (K.key (xs.getD (i - 1) K.dflt) ≤ K.key (xs.getD i K.dflt) ↔ down = true)) ∧
      (gOf (σ1 sz) E 18 = kb K xs 0 ∧ gOf (σ1 sz) E 19 = kb K xs 1 ∧ gOf (σ1 sz) E 21 = kb K xs (i + 1 - 1)) := by
  have L : E.load 1 0 8 = kb K xs i :=
    load_key hr hv hi (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h22])
  have ki := kb_toNat hv hi
  have kp := kb_toNat hv (show i - 1 < xs.length by omega)
  have hb : brk.eval E = decide (kw K xs i < kw K xs (i - 1)) := by
    rw [brk, ev_ult, ev_load, ev_var, L, hG.2.2, ki, kp]
  refine ⟨fun down => ?_, ⟨hG.1, hG.2.1, ?_⟩⟩
  · unfold kw at hb
    cases down
    · show brk.eval E = true ↔ _
      rw [hb, decide_eq_true_iff]; simp only [Bool.false_eq_true, iff_false, Nat.not_le]
    · show (!brk.eval E) = true ↔ _
      rw [hb, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]; simp only [iff_true]
  · show E.load 1 0 8 = _
    rw [L, Nat.add_sub_cancel]

theorem key_fin {v : BitVec 64} (hn : 2 ≤ xs.length) (hG : E.vars 18 = kb K xs 0 ∧ E.vars 19 = kb K xs 1)
    (hv : ElemsAt K.At sz E.mem0 v xs) :
    (SBool.cmp .ult .W64 (.var 19) (.var 18)).not.eval E = true ↔
      K.key (xs.getD 0 K.dflt) ≤ K.key (xs.getD 1 K.dflt) := by
  have k0 := kb_toNat hv (show 0 < xs.length by omega)
  have k1 := kb_toNat hv (show 1 < xs.length by omega)
  show (!(SBool.cmp .ult .W64 (.var 19) (.var 18)).eval E) = true ↔ _
  rw [ev_ult, ev_var, ev_var, hG.1, hG.2, k0, k1, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
  rfl

end

/-- **The scan of a monomorph by a key word.** -/
def KeyElem.scan (K : KeyElem α sz ko) : ScanElem α sz where
  dflt := K.dflt
  At := K.At
  moves := K.moves
  mapped := K.mapped
  Le x y := K.key x ≤ K.key y
  le_trans _ _ _ := Nat.le_trans
  hsz := by have := K.hko; omega
  H := keyShape
  ko := ko
  hko := K.hko
  hrsz := by decide
  c0C := c0C sz ko
  brk := brkC
  finC := (SBool.cmp .ult .W64 (.var 19) (.var 18)).not
  σ0 := σ0 sz ko
  σ1 := σ1 sz
  G g xs i := g 18 = kb K xs 0 ∧ g 19 = kb K xs 1 ∧ g 21 = kb K xs (i - 1)
  GF g xs := g 18 = kb K xs 0 ∧ g 19 = kb K xs 1
  c0_ok _ _ hn hr hv := key_c0 hn hr hv
  scan_ok _ _ _ _ hi2 hi hG h22 hr hv := key_scan hi2 hi hG h22 hr hv
  σ1_eq E := ⟨rfl, by show BinOp.apply .add .W64 (E.vars 20) (BitVec.ofNat 64 1) = _; simp only [BinOp.apply,
    low_W64, ext_W64], rfl⟩
  al_ok _ _ _ _ _ q hq := by cases hq
  fin_G _ _ _ h := ⟨h.1, h.2.1⟩
  fin_ok _ _ _ hn hG hv := key_fin hn hG hv

end

end ProverAsm.Bus.X64.Sort.IpnKey
