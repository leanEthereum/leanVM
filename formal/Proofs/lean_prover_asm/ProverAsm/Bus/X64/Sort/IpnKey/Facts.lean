module

public import ProverAsm.Bus.X64.Sort.IpnKey.Cuts
public import ProverAsm.Bus.X64.Sort.Tail
public import ProverAsm.Bus.X64.Sort.Move
public import ProverAsm.Contract.Sort.Unstable
public import ProverAsm.Model.Sort.Run

/-!
# An `ipnsort`'s scan: the elements, the code and the facts its cuts carry

`ScanElem`: elements of `sz` bytes (`At`) and how a monomorph's scan compares them. `ScanCode`: a monomorph's code,
its walks from the shared cuts (`IpnKey.Cuts`) and their checks, each walk's leaves in the one shape the monomorphs
compile to (`c0Leaves`, `scanLeaves`).

Over the slice `v` (RDI at the entry) of the `n ≥ 21` elements `xs`:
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

/-- The elements of `sz` bytes and **how a monomorph's scan compares them**: the order `Le`, the scan's cuts (`H`)
and its window of `H.rsz` bytes at `ko` in element `i`, the conditions its walks branch on and the ghosts its
compare keeps:
- `c0C`, true when the first two elements are in order (the run non-descending), `σ0` `c0`'s edge to the scan;
- `brk down`, true when the scan's run breaks at `i`, `σ1` its next element's edge;
- `finC`, at `fin`, `c0C` again from the ghosts kept;
- `G g xs i`: the compare's ghosts at the scan at `i` (the element before `i`, the first two's order), `GF` at `fin`.
The `_ok` fields evaluate the conditions and the edges' ghosts. -/
structure ScanElem (α : Type) (sz : Nat) where
  dflt : α
  At : DataMem → BitVec 64 → α → Prop
  moves : Moves At sz
  mapped : ElemMapped At sz
  Le : α → α → Prop
  le_trans : ∀ a b c, Le a b → Le b c → Le a c
  hsz : 8 ≤ sz
  H : Shape
  ko : Nat
  hko : ko + H.rsz ≤ sz
  hrsz : 0 < H.rsz
  c0C : SBool
  brk : Bool → SBool
  finC : SBool
  σ0 : List (Nat × Sym)
  σ1 : List (Nat × Sym)
  G : (Nat → BitVec 64) → List α → Nat → Prop
  GF : (Nat → BitVec 64) → List α → Prop
  c0_ok : ∀ [Kraken.Labels] (E : Env) (xs : List α), 2 ≤ xs.length → E.regions[1]? = some (E.vars 5, 2 * sz) →
    ElemsAt At sz E.mem0 (E.vars 5) xs →
    (c0C.eval E = true ↔ Le (xs.getD 0 dflt) (xs.getD 1 dflt)) ∧ G (gOf σ0 E) xs 2 ∧ gOf σ0 E 17 = E.vars 17 ∧
      gOf σ0 E 20 = BitVec.ofNat 64 2 ∧ gOf σ0 E 22 = E.vars 5 + BitVec.ofNat 64 (2 * sz + ko)
  scan_ok : ∀ [Kraken.Labels] (E : Env) (xs : List α) (v : BitVec 64) (i : Nat), 2 ≤ i → i < xs.length →
    G E.vars xs i → E.vars 22 = v + BitVec.ofNat 64 (sz * i + ko) → E.regions[1]? = some (E.vars 22, H.rsz) →
    ElemsAt At sz E.mem0 v xs →
    (∀ down, (brk down).eval E = true ↔ (Le (xs.getD (i - 1) dflt) (xs.getD i dflt) ↔ down = true)) ∧
      G (gOf σ1 E) xs (i + 1)
  σ1_eq : ∀ [Kraken.Labels] (E : Env), gOf σ1 E 17 = E.vars 17 ∧ gOf σ1 E 20 = E.vars 20 + BitVec.ofNat 64 1 ∧
    gOf σ1 E 22 = E.base 1 + BitVec.ofInt 64 sz
  al_ok : ∀ [Kraken.Labels] (E : Env) (xs : List α) (i : Nat), G E.vars xs i →
    E.regions[1]? = some (E.vars 22, H.rsz) → ∀ q ∈ H.al, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2
  fin_G : ∀ g xs i, G g xs i → GF g xs
  fin_ok : ∀ [Kraken.Labels] (E : Env) (xs : List α) (v : BitVec 64), 2 ≤ xs.length → GF E.vars xs →
    ElemsAt At sz E.mem0 v xs → (finC.eval E = true ↔ Le (xs.getD 0 dflt) (xs.getD 1 dflt))

variable {α : Type} {sz : Nat}

theorem ScanElem.local (C : ScanElem α sz) : Local C.At sz := fun d d' a x h he => C.moves d d' a a x h he

/-- Element `i`'s window lies in the first `n` elements. -/
theorem ScanElem.win_le (C : ScanElem α sz) {i n : Nat} (hi : i < n) : sz * i + C.ko + C.H.rsz ≤ sz * n := by
  have := Nat.mul_le_mul_left sz hi
  rw [Nat.mul_succ] at this
  have := C.hko
  omega

/-! ## The code -/

/-- `c0`'s leaves: a non-descending run, or a strictly descending one. -/
abbrev c0Leaves (C : ScanElem α sz) (S : SState) : List Leaf :=
  [⟨[(C.c0C, true)], S, .at C.H.upI⟩, ⟨[(C.c0C, false)], S, .at C.H.dnI⟩]

/-- The scan's leaves: the tail call, `fin` (refuted), the next element, `fin`. -/
abbrev scanLeaves (C : ScanElem α sz) (down : Bool) (ql : Label) (S0 S1 S2 : SState) : List Leaf :=
  [⟨[((SBool.cmp .eq .W64 (.var 20) (.var 4)).not, true), (C.brk down, true)], S0, .out ql⟩,
    ⟨[((SBool.cmp .eq .W64 (.var 20) (.var 4)).not, false), (C.brk down, true)], S1, .at C.H.finI⟩,
    ⟨[((SBool.cmp .eq .W64 (.var 4) (.bin .add .W64 (.var 20) (.lit 1))).not, true), (C.brk down, false)], S2,
      .at (scanCut C.H down).i⟩,
    ⟨[((SBool.cmp .eq .W64 (.var 4) (.bin .add .W64 (.var 20) (.lit 1))).not, false), (C.brk down, false)], S2,
      .at C.H.finI⟩]

/-- **A monomorph's scan**: its code, the cuts its walks stop at, its `quicksort`'s label, and the walks from the
shared cuts with their checks. `c0`'s edges may write the frame (a push). -/
structure ScanCode (C : ScanElem α sz) where
  code : List Directive
  jt : List (Nat × Nat)
  cuts : List Nat
  ql : Label
  wE : ∃ S, run code jt cuts (entry C.H).i (entry C.H).S = some [⟨[], S, .at 1⟩] ∧
    edgeOk2 [] (entry C.H) (c0 C.H sz) 1 S [] = true ∧ writesWithin S [] = true
  wC0 : ∃ S, run code jt cuts (c0 C.H sz).i (c0 C.H sz).S = some (c0Leaves C S) ∧
    edgeOk2 C.σ0 (c0 C.H sz) (up C.H) 1 S [(0, 0, C.H.F)] = true ∧
    edgeOk2 C.σ0 (c0 C.H sz) (dn C.H) 1 S [(0, 0, C.H.F)] = true ∧ writesWithin S [(0, 0, C.H.F)] = true
  wScan : ∀ down, ∃ S0 S1 S2, run code jt cuts (scanCut C.H down).i (scanCut C.H down).S =
      some (scanLeaves C down ql S0 S1 S2) ∧
    ProverAsm.Commit.X64.Finish.tailOk C.H.F (scanCut C.H down).toCut S0 [] = true ∧ writesWithin S0 [] = true ∧
    (S0.reg .rdi = some (.var 5) ∧ S0.reg .rsi = some (.var 4) ∧ S0.reg .rdx = some (.lit 0) ∧
      S0.reg .rcx = some limS) ∧
    edgeOk2 C.σ1 (scanCut C.H down) (scanCut C.H down) 1 S2 [] = true ∧
    edgeOk2 [] (scanCut C.H down) (fin C.H) 1 S2 [] = true ∧ writesWithin S2 [] = true

/-! ## The facts -/

section
variable (C : ScanElem α sz)

/-- A strictly descending run. -/
def Desc (xs : List α) (i : Nat) : Prop := Adj (fun a b => ¬C.Le a b) xs i

/-- A non-descending run. -/
def Asc (xs : List α) (i : Nat) : Prop := Adj C.Le xs i

variable (rt : Runtime) (σ : RtState) (xs : List α) (m0 : MachineData)

/-- What the scan's cuts keep: the direction flag, the runtime's invariant, the slice. -/
def Base (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ ElemsAt C.At sz d.dmem (reg m0 .rdi) xs

/-- `c0`'s facts. -/
def PC0 (_ : Nat → BitVec 64) (d : MachineData) : Prop := Base C rt σ xs m0 d

/-- The scan at `i`: `i` (ghost 20), `i`'s window's address (22), the compare's ghosts; the run so far, strictly
descending (`down`) when the first two elements are not in order. -/
def PScan (down : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base C rt σ xs m0 d ∧ ∃ i, 2 ≤ i ∧ i < xs.length ∧ g 20 = BitVec.ofNat 64 i ∧
    g 22 = reg m0 .rdi + BitVec.ofNat 64 (sz * i + C.ko) ∧ C.G g xs i ∧
    (down = true ↔ ¬C.Le (xs.getD 0 C.dflt) (xs.getD 1 C.dflt)) ∧ (if down then Desc C xs i else Asc C xs i)

/-- The run is the whole slice. -/
def PFin (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base C rt σ xs m0 d ∧ C.GF g xs ∧ (¬C.Le (xs.getD 0 C.dflt) (xs.getD 1 C.dflt) → Desc C xs xs.length) ∧
    (C.Le (xs.getD 0 C.dflt) (xs.getD 1 C.dflt) → Asc C xs xs.length)

end

/-- The slice's bytes are data memory. -/
theorem elems_mapped {C : ScanElem α sz} {d : DataMem} {v : BitVec 64} {xs : List α}
    (hv : ElemsAt C.At sz d v xs) : Mapped d v (sz * xs.length) := ElemsAt.mapped C.mapped hv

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

/-- The frame's dirty bytes, from a cut to the next, the frame's base kept. -/
theorem frame_cov [Kraken.Labels] {F : Nat} {E E' : Env} {b : BitVec 64} {a : BitVec 64}
    (h0 : E.regions[0]? = some (b, F + 8)) (h0' : E'.regions[0]? = some (b, F + 8))
    (h : InLim E [(0, 0, F)] a) : InLim E' [(0, 0, F)] a := by
  obtain ⟨q, hq, b1, n1, hb1, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb1
  obtain ⟨rfl, rfl⟩ := hb1
  exact ⟨_, List.mem_singleton_self _, _, _, h0', h1, h2⟩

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
