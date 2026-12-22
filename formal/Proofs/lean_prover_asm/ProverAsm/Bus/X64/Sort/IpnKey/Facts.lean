module

public import ProverAsm.Bus.X64.Sort.IpnKey.Cuts
public import ProverAsm.Bus.X64.Sort.Tail
public import ProverAsm.Bus.X64.Sort.Move
public import ProverAsm.Contract.Sort.Unstable
public import ProverAsm.Model.Sort.Run

/-!
# An `ipnsort` by a key word: the elements, the code and the facts its cuts carry

`KeyElem`: elements of `sz` bytes (`At`), each compared by its key, the word at `ko` (`keyAt`). `ScanCode`: a
monomorph's code, its walks from the shared cuts (`IpnKey.Cuts`) and their checks, each walk's leaves in the one shape
both monomorphs compile to (`c0Leaves`, `scanLeaves`).

Over the slice `v` (RDI at the entry) of the `n ≥ 21` elements `xs`, `kw xs i` element `i`'s key:
- `Base`: the direction flag clear, the runtime's invariant, the slice holding `xs` (the scan writes nothing);
- `PScan down`: the scan at `2 ≤ i < n`, the first `i` elements a strictly descending (`down`) or a non-descending run;
- `PFin`: the run is the whole slice.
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
  mapped : ∀ d a x, At d a x → Mapped d a sz
  hko : ko + 8 ≤ sz

variable {α : Type} {sz ko : Nat}

/-- The order, by the key. -/
abbrev KeyElem.Le (K : KeyElem α sz ko) (x y : α) : Prop := K.key x ≤ K.key y

theorem KeyElem.local (K : KeyElem α sz ko) : Local K.At sz := fun d d' a x h he => K.moves d d' a a x h he

/-- Element `i < n`'s key lies in the first `n` elements. -/
theorem KeyElem.key_le (K : KeyElem α sz ko) {i n : Nat} (hi : i < n) : sz * i + ko + 8 ≤ sz * n := by
  have := Nat.mul_le_mul_left sz hi
  rw [Nat.mul_succ] at this
  have := K.hko
  omega

/-! ## The code -/

/-- The scan's break, as the walks state it. -/
def brk : SBool := .cmp .ult .W64 (.load 1 0 8) (.var 21)

/-- The scan's break condition with its value: `cur < prev` for a non-descending run, its negation for a strictly
descending one. -/
def brkC : Bool → Bool → SBool × Bool
  | true, b => (brk.not, b)
  | false, b => (brk, b)

/-- The first comparison, of the second key with the first. -/
def c0C (sz ko : Nat) : SBool := (SBool.cmp .ult .W64 (.load 1 (sz + ko) 8) (.load 1 ko 8)).not

/-- `c0`'s leaves: a non-descending run, or a strictly descending one. -/
abbrev c0Leaves (sz ko : Nat) (S : SState) : List Leaf :=
  [⟨[(c0C sz ko, true)], S, .at 20⟩, ⟨[(c0C sz ko, false)], S, .at 9⟩]

/-- The scan's leaves: the tail call, `fin` (refuted), the next element, `fin`. -/
abbrev scanLeaves (down : Bool) (ql : Label) (S0 S1 S2 : SState) : List Leaf :=
  [⟨[((SBool.cmp .eq .W64 (.var 20) (.var 4)).not, true), brkC down true], S0, .out ql⟩,
    ⟨[((SBool.cmp .eq .W64 (.var 20) (.var 4)).not, false), brkC down true], S1, .at 33⟩,
    ⟨[((SBool.cmp .eq .W64 (.var 4) (.bin .add .W64 (.var 20) (.lit 1))).not, true), brkC down false], S2,
      .at (scanCut down).i⟩,
    ⟨[((SBool.cmp .eq .W64 (.var 4) (.bin .add .W64 (.var 20) (.lit 1))).not, false), brkC down false], S2, .at 33⟩]

/-- **A monomorph's scan**: its code, the cuts its walks stop at, its `quicksort`'s label, and the walks from the
shared cuts with their checks. -/
structure ScanCode (sz ko : Nat) where
  code : List Directive
  jt : List (Nat × Nat)
  cuts : List Nat
  ql : Label
  wE : ∃ S, run code jt cuts entry.i entry.S = some [⟨[], S, .at 1⟩] ∧ edgeOk2 [] entry (c0 sz) 1 S [] = true ∧
    writesWithin S [] = true
  wC0 : ∃ S, run code jt cuts (c0 sz).i (c0 sz).S = some (c0Leaves sz ko S) ∧
    edgeOk2 (σ0 sz ko) (c0 sz) up 1 S [] = true ∧ edgeOk2 (σ0 sz ko) (c0 sz) dn 1 S [] = true ∧
    writesWithin S [] = true
  wScan : ∀ down, ∃ S0 S1 S2, run code jt cuts (scanCut down).i (scanCut down).S = some (scanLeaves down ql S0 S1 S2) ∧
    ProverAsm.Commit.X64.Finish.tailOk 0 (scanCut down).toCut S0 [] = true ∧ writesWithin S0 [] = true ∧
    (S0.reg .rdi = some (.var 5) ∧ S0.reg .rsi = some (.var 4) ∧ S0.reg .rdx = some (.lit 0) ∧
      S0.reg .rcx = some limS) ∧
    edgeOk2 (σ1 sz) (scanCut down) (scanCut down) 1 S2 [] = true ∧ edgeOk2 [] (scanCut down) fin 1 S2 [] = true ∧
    writesWithin S2 [] = true

/-! ## The facts -/

section
variable (K : KeyElem α sz ko)

/-- Element `i`'s key. -/
def kw (xs : List α) (i : Nat) : Nat := K.key (xs.getD i K.dflt)

/-- Element `i`'s key, as the code reads it. -/
def kb (xs : List α) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (kw K xs i)

/-- A strictly descending run. -/
def Desc (xs : List α) (i : Nat) : Prop := Adj (fun a b => K.key b < K.key a) xs i

/-- A non-descending run. -/
def Asc (xs : List α) (i : Nat) : Prop := Adj (fun a b => K.key a ≤ K.key b) xs i

variable (rt : Runtime) (σ : RtState) (xs : List α) (m0 : MachineData)

/-- What the scan's cuts keep: the direction flag, the runtime's invariant, the slice. -/
def Base (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ ElemsAt K.At sz d.dmem (reg m0 .rdi) xs

/-- `c0`'s facts. -/
def PC0 (_ : Nat → BitVec 64) (d : MachineData) : Prop := Base K rt σ xs m0 d

/-- The scan at `i`: `i` (ghost 20), the first two keys (18, 19), the key before `i` (21), `i`'s key's address
(22); the run so far. -/
def PScan (down : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base K rt σ xs m0 d ∧ ∃ i, 2 ≤ i ∧ i < xs.length ∧ g 20 = BitVec.ofNat 64 i ∧ g 18 = kb K xs 0 ∧
    g 19 = kb K xs 1 ∧ g 21 = kb K xs (i - 1) ∧ g 22 = reg m0 .rdi + BitVec.ofNat 64 (sz * i + ko) ∧
    down = decide (kw K xs 1 < kw K xs 0) ∧ (if down then Desc K xs i else Asc K xs i)

/-- The run is the whole slice. -/
def PFin (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base K rt σ xs m0 d ∧ g 18 = kb K xs 0 ∧ g 19 = kb K xs 1 ∧
    (kw K xs 1 < kw K xs 0 → Desc K xs xs.length) ∧ (¬kw K xs 1 < kw K xs 0 → Asc K xs xs.length)

end

/-! ## Keys -/

section
variable {K : KeyElem α sz ko}

theorem kw_eq {xs : List α} {i : Nat} (hi : i < xs.length) : kw K xs i = K.key xs[i] := by
  rw [kw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- A key is a `usize`. -/
theorem kw_lt {d : DataMem} {v : BitVec 64} {xs : List α} (hv : ElemsAt K.At sz d v xs) {i : Nat}
    (hi : i < xs.length) : kw K xs i < 2 ^ 64 := by
  rw [kw_eq hi]; exact (K.keyAt _ _ _ (hv i hi)).1

theorem kb_toNat {d : DataMem} {v : BitVec 64} {xs : List α} (hv : ElemsAt K.At sz d v xs) {i : Nat}
    (hi : i < xs.length) : (kb K xs i).toNat = kw K xs i := by
  rw [kb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (kw_lt hv hi)]

/-- **A key's load**: from a region at it, the slice in the environment's memory. -/
theorem load_key [Kraken.Labels] {env : Env} {r nr o : Nat} {b v : BitVec 64} {xs : List α}
    (hb : env.regions[r]? = some (b, nr)) (hv : ElemsAt K.At sz env.mem0 v xs) {i : Nat}
    (hi : i < xs.length) (ho : b + BitVec.ofNat 64 o = v + BitVec.ofNat 64 (sz * i + ko)) :
    env.load r o 8 = kb K xs i := by
  rw [kb, kw_eq hi]
  refine Coarsen.load_usize hb ?_
  rw [ho]
  have := K.keyAt _ _ _ (hv i hi)
  simp only [off, addr_add] at this
  exact this

/-- The slice's bytes are data memory. -/
theorem elems_mapped {d : DataMem} {v : BitVec 64} {xs : List α} (hv : ElemsAt K.At sz d v xs) :
    Mapped d v (sz * xs.length) := fun a ha => by
  have hsz : 0 < sz := by have := K.hko; omega
  have hi : a / sz < xs.length := by
    rw [Nat.div_lt_iff_lt_mul hsz]; rw [Nat.mul_comm] at ha; exact ha
  have := K.mapped _ _ _ (hv (a / sz) hi) (a % sz) (Nat.mod_lt _ hsz)
  simp only [off, addr_add] at this
  rwa [Nat.div_add_mod] at this

end

/-! ## The code's arithmetic -/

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

end

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

/-- No byte lies in ranges that are empty. -/
theorem noLim [Kraken.Labels] {env : Env} {a : BitVec 64} {l : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ l, q.2.2 ≤ q.2.1) : ¬InLim env l a := fun ⟨q, hq, _, _, _, h1, h2⟩ => by
  have := hl q hq; omega

theorem lim_small : ∀ j < 64, (BinOp.apply .xor .W32 (BinOp.apply .add .W32 (BitVec.ofNat 64 j) (BitVec.ofNat 64 j))
    (BitVec.ofNat 64 126)).toNat % 2 ^ 32 ≤ 127 := by decide

/-- The quicksort's limit is at most `127`. -/
theorem lim_le [Kraken.Labels] (E : Env) : (limS.eval E).toNat % 2 ^ 32 ≤ 127 := by
  have key : ∀ c : BitVec 64, c.toNat < 64 →
      (BinOp.apply .xor .W32 (BinOp.apply .add .W32 c c) (BitVec.ofNat 64 126)).toNat % 2 ^ 32 ≤ 127 := fun c hc => by
    have := lim_small c.toNat hc
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  refine key _ ?_
  show (UnOp.apply .clz .W64 (BinOp.apply .or .W64 (E.vars 4) (BitVec.ofNat 64 1))).toNat < 64
  simp only [UnOp.apply, BinOp.apply, low_W64, ext_W64]
  have hne : E.vars 4 ||| BitVec.ofNat 64 1 ≠ 0#64 := fun h => by
    have := congrArg (fun x => x.getLsbD 0) h
    simp at this
  have := BitVec.clz_lt_iff_ne_zero.2 hne
  rw [BitVec.lt_def] at this
  simpa using this

end

end ProverAsm.Bus.X64.Sort.IpnKey
