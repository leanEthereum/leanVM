module

public import ProverAsm.Bus.X64.Sort.IpnP.Walks
public import ProverAsm.Bus.X64.Sort.Tail
public import ProverAsm.Bus.X64.Sort.Move
public import ProverAsm.Contract.Sort.Unstable
public import ProverAsm.Model.Sort.Run

/-!
# `ipnsort<(usize, Placement)>`: the facts its cuts carry

Over the slice `v` (RDI at the entry) of the `n ≥ 21` elements `xs`, each key `kw xs i` the word at `24 i + 16`.

- `Base`: the direction flag clear, the runtime's invariant, the slice holding `xs` (the scan writes nothing).
- `PScan down`: the scan at `2 ≤ i < n`, the first `i` elements a strictly descending (`down`) or a non-descending run.
- `PFin`: the run is the whole slice.
- `PRv`: the reverse after `k < n / 2` swaps, the slice holding `revK xs k`.
-/

namespace ProverAsm.Bus.X64.Sort.IpnP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

/-- An element: `(usize, (variables, index))`. -/
abbrev T := Nat × Nat × Nat

/-- Element `i`'s key. -/
def kw (xs : List T) (i : Nat) : Nat := (xs.getD i (0, 0, 0)).2.2

/-- Element `i`'s key, as the code reads it. -/
def kb (xs : List T) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (kw xs i)

/-- A strictly descending run. -/
def Desc (xs : List T) (i : Nat) : Prop := Adj (fun a b : T => b.2.2 < a.2.2) xs i

/-- A non-descending run. -/
def Asc (xs : List T) (i : Nat) : Prop := Adj (fun a b : T => a.2.2 ≤ b.2.2) xs i

section
variable (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData)

/-- What the scan's cuts keep: the direction flag, the runtime's invariant, the slice. -/
def Base (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ ElemsAt TripleAt 24 d.dmem (reg m0 .rdi) xs

/-- `c0`'s facts. -/
def PC0 (_ : Nat → BitVec 64) (d : MachineData) : Prop := Base rt σ xs m0 d

/-- The scan at `i`: `i` (ghost 20), the first two keys (18, 19), the key before `i` (21), `i`'s key's address
(22); the run so far. -/
def PScan (down : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ xs m0 d ∧ ∃ i, 2 ≤ i ∧ i < xs.length ∧ g 20 = BitVec.ofNat 64 i ∧ g 18 = kb xs 0 ∧
    g 19 = kb xs 1 ∧ g 21 = kb xs (i - 1) ∧ g 22 = reg m0 .rdi + BitVec.ofNat 64 (24 * i + 16) ∧
    down = decide (kw xs 1 < kw xs 0) ∧ (if down then Desc xs i else Asc xs i)

/-- The run is the whole slice. -/
def PFin (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ xs m0 d ∧ g 18 = kb xs 0 ∧ g 19 = kb xs 1 ∧
    (kw xs 1 < kw xs 0 → Desc xs xs.length) ∧ (¬kw xs 1 < kw xs 0 → Asc xs xs.length)

/-- The reverse after `k` swaps: the offsets `24 k` (ghost 24), `24 (n - 1 - k)` (25), `24 (n / 2)` (23). -/
def PRv (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ Desc xs xs.length ∧ ∃ k, k < xs.length / 2 ∧
    ElemsAt TripleAt 24 d.dmem (reg m0 .rdi) (revK xs k) ∧ g 24 = BitVec.ofNat 64 (24 * k) ∧
    g 25 = BitVec.ofNat 64 (24 * (xs.length - 1 - k)) ∧ g 23 = BitVec.ofNat 64 (24 * (xs.length / 2)) ∧
    g 26 = reg m0 .rdi + BitVec.ofNat 64 (24 * k) ∧ g 27 = reg m0 .rdi + BitVec.ofNat 64 (24 * (xs.length - 1 - k))

end

/-! ## Keys -/

theorem kw_eq {xs : List T} {i : Nat} (hi : i < xs.length) : kw xs i = xs[i].2.2 := by
  rw [kw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- A key is a `usize`. -/
theorem kw_lt {d : DataMem} {v : BitVec 64} {xs : List T} (hv : ElemsAt TripleAt 24 d v xs) {i : Nat}
    (hi : i < xs.length) : kw xs i < 2 ^ 64 := by
  rw [kw_eq hi]; exact (hv i hi).2.2.1

theorem kb_toNat {d : DataMem} {v : BitVec 64} {xs : List T} (hv : ElemsAt TripleAt 24 d v xs) {i : Nat}
    (hi : i < xs.length) : (kb xs i).toNat = kw xs i := by
  rw [kb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (kw_lt hv hi)]

/-- **A key's load**: from a region at it, the slice in the environment's memory. -/
theorem load_key [Kraken.Labels] {env : Env} {r nr o : Nat} {b v : BitVec 64} {xs : List T}
    (hb : env.regions[r]? = some (b, nr)) (hv : ElemsAt TripleAt 24 env.mem0 v xs) {i : Nat}
    (hi : i < xs.length) (ho : b + BitVec.ofNat 64 o = v + BitVec.ofNat 64 (24 * i + 16)) :
    env.load r o 8 = kb xs i := by
  rw [kb, kw_eq hi]
  refine Coarsen.load_usize hb ?_
  rw [ho]
  have := (hv i hi).2.2
  simp only [off, addr_add] at this
  exact this

/-- The slice's bytes are data memory. -/
theorem elems_mapped {d : DataMem} {v : BitVec 64} {xs : List T} (hv : ElemsAt TripleAt 24 d v xs) :
    Mapped d v (24 * xs.length) := fun a ha => by
  have hi : a / 24 < xs.length := by omega
  have ht := hv (a / 24) hi
  have ea : a = 24 * (a / 24) + a % 24 := (Nat.div_add_mod a 24).symm
  have hby : ∀ {b : BitVec 64} {x : Nat} (o : Nat), UsizeAt d b x → o < 8 →
      (d.get? (b + BitVec.ofNat 64 o)).isSome := fun o hu ho => by
    rw [(bytes_of_usizeAt hu) o ho]; rfl
  rcases (by omega : a % 24 < 8 ∨ 8 ≤ a % 24 ∧ a % 24 < 16 ∨ 16 ≤ a % 24) with h | h | h
  · have := hby (a % 24) ht.1 h
    simp only [off, addr_add, ← ea] at this; exact this
  · have := hby (a % 24 - 8) ht.2.1 (by omega)
    simp only [off, addr_add] at this
    rwa [show 24 * (a / 24) + 8 + (a % 24 - 8) = a by omega] at this
  · have := hby (a % 24 - 16) ht.2.2 (by omega)
    simp only [off, addr_add] at this
    rwa [show 24 * (a / 24) + 16 + (a % 24 - 16) = a by omega] at this

/-! ## The code's arithmetic -/

theorem and_m8 (a : Nat) (h : a < 2 ^ 64) : a &&& (2 ^ 64 - 8) = 8 * (a / 8) := by
  have e1 : 8 * (a / 8) = (a >>> 3) <<< 3 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  have e2 : (2 ^ 64 - 8 : Nat) = (2 ^ 61 - 1) <<< 3 := by decide
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : 3 ≤ i
  · simp only [hi, decide_true, Bool.true_and]
    by_cases h2 : i - 3 < 61
    · simp [h2, show 3 + (i - 3) = i by omega]
    · have : a.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h2, show 3 + (i - 3) = i by omega, this]
  · simp [hi]

section
variable [Kraken.Labels] {E : Env}

theorem ev_ult (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval E = decide ((a.eval E).toNat < (b.eval E).toNat) := by
  show CmpOp.apply .ult .W64 (a.eval E) (b.eval E) = _
  simp only [CmpOp.apply, low_W64, BitVec.ult]

theorem ev_eq (a b : Sym) : (SBool.cmp .eq .W64 a b).eval E = decide (a.eval E = b.eval E) := by
  show CmpOp.apply .eq .W64 (a.eval E) (b.eval E) = _
  simp only [CmpOp.apply, low_W64]
  by_cases h : a.eval E = b.eval E <;> simp [h]

@[simp] theorem ev_not (b : SBool) : (SBool.not b).eval E = !b.eval E := rfl
@[simp] theorem ev_load (r o n : Nat) : (Sym.load r o n).eval E = E.load r o n := rfl
@[simp] theorem ev_var (j : Nat) : (Sym.var j).eval E = E.vars j := rfl
@[simp] theorem ev_lit (n : Nat) : (Sym.lit n).eval E = BitVec.ofNat 64 n := rfl

theorem ev_add (a b : Sym) : (Sym.bin .add .W64 a b).eval E = a.eval E + b.eval E := by
  show BinOp.apply .add .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]

/-- The reverse's end offset. -/
theorem ev_endS {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : 24 * n < 2 ^ 64) :
    endS.eval E = BitVec.ofNat 64 (24 * (n / 2)) := by
  show BinOp.apply .add .W64 (BinOp.apply .and .W64 (BinOp.apply .mul .W64 (E.vars 4) (BitVec.ofNat 64 4))
    (BitVec.ofNat 64 18446744073709551608)) (BinOp.apply .mul .W64 (BinOp.apply .and .W64
      (BinOp.apply .mul .W64 (E.vars 4) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709551608))
      (BitVec.ofNat 64 2)) = _
  simp only [BinOp.apply, low_W64, ext_W64, h4]
  apply BitVec.eq_of_toNat_eq
  have h4n : (BitVec.ofNat 64 n * BitVec.ofNat 64 4).toNat = 4 * n := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hand : (BitVec.ofNat 64 n * BitVec.ofNat 64 4 &&& BitVec.ofNat 64 18446744073709551608).toNat = 8 * (n / 2) := by
    rw [BitVec.toNat_and, h4n, BitVec.toNat_ofNat, show 18446744073709551608 % 2 ^ 64 = 2 ^ 64 - 8 by decide,
      and_m8 _ (by omega)]
    omega
  rw [BitVec.toNat_add, BitVec.toNat_mul, hand, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits]
  omega

/-- The last element's offset. -/
theorem ev_lastS {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : 24 * n < 2 ^ 64) (h1 : 1 ≤ n) :
    lastS.eval E = BitVec.ofNat 64 (24 * (n - 1)) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.vars 4)
    (BinOp.apply .mul .W64 (E.vars 4) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 18446744073709551592) = _
  simp only [BinOp.apply, low_W64, ext_W64, h4]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

end

end

end ProverAsm.Bus.X64.Sort.IpnP
