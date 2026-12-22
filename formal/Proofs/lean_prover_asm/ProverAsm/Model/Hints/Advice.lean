module

public import Spec.Prover.Execute

/-!
# The hints a compiled program carries, as the statement's `Advice`

`cpu::hints` takes its hint ops from the `isa` crate (`pub use isa::{BitsDest, RHint}`): `RHint`
and `BitsDest` (`crates/isa/src/lib.rs`), keyed by pc in `CompiledProgram::hints`, with the witness
streams by name beside them. The model mirrors them (`Off` and `u32` fields as `UInt32`, `K` as
`K`, `String` as `String`) and maps them to the statement's `Hint` and `Advice` as
`CompiledProgram::export_hints` writes them for the Lean executor (`crates/isa/src/export_hints.rs`):
field for field, a print hint dropped (`RHint.toSpec`, `toAdvice`).

What the executor's model needs of the statement's tabulation (`Ctx.of`), for advice of distinct
pcs and distinct stream names, as the compiler gives:

- `hintTable_getElem?`: the hints at `pc` are the list given for `pc`, `[]` for a pc without hints,
  inside the program;
- `streamTable_getElem?`: the stream `name` is the entries given for `name`.
-/

namespace ProverAsm.Model.Hints

open LeanVM.Parameters LeanVM.Prover.Exec

@[expose] public section

/-! ## The model -/

/-- `isa::BitsDest`. -/
inductive RBitsDest where
  | stack (base : UInt32)
  | heap (ptr : UInt32)

/-- `isa::RHint`. -/
inductive RHint where
  | frameAddress (offset : UInt32)
  | allocFrames (ptr size «end» : UInt32) (startInverse : K) (tail : UInt32)
  | alloc (ptr size : UInt32)
  | allocDyn (ptr size : UInt32)
  | allocArm (ptr sel : UInt32) (sizes : List UInt32)
  | cellAddress (ptr cell : UInt32)
  | witnessStack (name : String) (base len : UInt32)
  | witnessHeap (name : String) (ptr lo len : UInt32)
  | log2Ceil (bits : RBitsDest) (dst nbits floor : UInt32)
  | bitDecompose (value : UInt32) (bits : RBitsDest) (nbits : UInt32)
  | bitDecomposeExp (value : UInt32) (bits : RBitsDest) (nbits : UInt32)
  | digitDecomposeExp (value : UInt32) (dst : RBitsDest) (nbits ndigits digitBits start : UInt32)
      (startCell : Option UInt32)
  | windowsExp (value : UInt32) (dest : RBitsDest) (pos start width count : UInt32)
  | fieldLimbs (value base len : UInt32)
  | inverse (value dst : UInt32)
  | print (label : String) (cell : UInt32)

/-- A destination as the statement's. -/
def RBitsDest.toSpec : RBitsDest → BitsDest
  | .stack base => .stack base.toNat
  | .heap ptr => .heap ptr.toNat

/-- A hint as the statement's, `export_hints`'s map: field for field, a print hint none. -/
def RHint.toSpec : RHint → Option Hint
  | .frameAddress offset => some (.frameAddress offset.toNat)
  | .allocFrames ptr size e startInverse tail =>
    some (.allocFrames ptr.toNat size.toNat e.toNat startInverse tail.toNat)
  | .alloc ptr size => some (.alloc ptr.toNat size.toNat)
  | .allocDyn ptr size => some (.allocDyn ptr.toNat size.toNat)
  | .allocArm ptr sel sizes => some (.allocArm ptr.toNat sel.toNat (sizes.map UInt32.toNat))
  | .cellAddress ptr cell => some (.cellAddress ptr.toNat cell.toNat)
  | .witnessStack name base len => some (.witnessStack name base.toNat len.toNat)
  | .witnessHeap name ptr lo len => some (.witnessHeap name ptr.toNat lo.toNat len.toNat)
  | .log2Ceil bits dst nbits floor => some (.log2Ceil bits.toSpec dst.toNat nbits.toNat floor.toNat)
  | .bitDecompose value bits nbits => some (.bitDecompose value.toNat bits.toSpec nbits.toNat)
  | .bitDecomposeExp value bits nbits => some (.bitDecomposeExp value.toNat bits.toSpec nbits.toNat)
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    some (.digitDecomposeExp value.toNat dst.toSpec nbits.toNat ndigits.toNat digitBits.toNat
      start.toNat (startCell.map UInt32.toNat))
  | .windowsExp value dest pos start width count =>
    some (.windowsExp value.toNat dest.toSpec pos.toNat start.toNat width.toNat count.toNat)
  | .fieldLimbs value base len => some (.fieldLimbs value.toNat base.toNat len.toNat)
  | .inverse value dst => some (.inverse value.toNat dst.toNat)
  | .print _ _ => none

/-- `export_hints`: `main`'s frame size, each pc's hints without its print hints, the witness
streams. (The Rust sorts the pcs; the statement's table does not depend on their order when they
are distinct, `hintTable_getElem?`.) -/
def toAdvice (mainFrame : UInt32) (hints : List (UInt32 × List RHint))
    (streams : List (String × List (List E))) : Advice :=
  ⟨mainFrame.toNat, hints.map fun (pc, hs) ↦ (pc.toNat, hs.filterMap RHint.toSpec), streams⟩

/-! ## The statement's tables -/

/-- The hints by pc, as `Ctx.of` tabulates them over a program of `n` slots. -/
def hintTable (n : Nat) (hints : List (Nat × List Hint)) : Array (List Hint) :=
  hints.foldl (fun hs (pc, h) ↦ hs.setIfInBounds pc h) (Array.replicate n [])

/-- `Ctx.of`'s hint table is `hintTable`. -/
theorem ctxOf_hints {prog : LeanVM.Semantics.LeanIsaProgram} {adv : Advice} {C : Ctx}
    (h : Ctx.of prog adv = .ok C) : C.hints = hintTable (2 ^ prog.logSize) adv.hints := by
  unfold Ctx.of at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · cases h; rfl

/-- The streams, as `Ctx.of` tabulates them. -/
def streamTable (streams : List (String × List (List E))) : Std.HashMap String (Array (List E)) :=
  Std.HashMap.ofList (streams.map fun (n, es) ↦ (n, es.toArray))

/-- `Ctx.of`'s stream table is `streamTable`. -/
theorem ctxOf_streams {prog : LeanVM.Semantics.LeanIsaProgram} {adv : Advice} {C : Ctx}
    (h : Ctx.of prog adv = .ok C) : C.streams = streamTable adv.streams := by
  unfold Ctx.of at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · cases h; rfl

private theorem foldl_setIfInBounds_getElem? :
    ∀ (hints : List (Nat × List Hint)) (t : Array (List Hint)) (pc : Nat),
      hints.Pairwise (fun a b ↦ a.1 ≠ b.1) →
      (hints.foldl (fun hs (pc, h) ↦ hs.setIfInBounds pc h) t)[pc]? =
        if pc < t.size then some ((hints.lookup pc).getD (t[pc]?.getD [])) else none
  | [], t, pc, _ => by
    simp only [List.foldl_nil, List.lookup_nil, Option.getD_none]
    by_cases h : pc < t.size
    · rw [ite_eq_left h, Array.getElem?_eq_getElem h, Option.getD_some]
    · rw [ite_eq_right h]; exact Array.getElem?_eq_none (by omega)
  | (q, h) :: rest, t, pc, hd => by
    rw [List.foldl_cons, foldl_setIfInBounds_getElem? rest _ pc (List.pairwise_cons.mp hd).2,
      Array.size_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases hpc : pc < t.size
    · rw [ite_eq_left hpc, ite_eq_left hpc]
      congr 1
      by_cases hq : q = pc
      · subst hq
        -- No later entry has pc `q`.
        have hnone : rest.lookup q = none := by
          rw [List.lookup_eq_none_iff]
          intro p hp
          simpa using (List.pairwise_cons.mp hd).1 p hp
        simp [hnone, hpc]
      · have hne : (pc == q) = false := by simpa using Ne.symm hq
        simp [List.lookup_cons, hne, hq]
    · rw [ite_eq_right hpc, ite_eq_right hpc]

/-- **The hints at `pc`**: the list given for it, `[]` for a pc without hints, inside the
program; none outside it. -/
theorem hintTable_getElem? {n : Nat} {hints : List (Nat × List Hint)}
    (hd : hints.Pairwise (fun a b ↦ a.1 ≠ b.1)) (pc : Nat) :
    (hintTable n hints)[pc]? = if pc < n then some ((hints.lookup pc).getD []) else none := by
  rw [hintTable, foldl_setIfInBounds_getElem? hints _ pc hd, Array.size_replicate]
  by_cases h : pc < n
  · rw [ite_eq_left h, ite_eq_left h, Array.getElem?_replicate, ite_eq_left h, Option.getD_some]
  · rw [ite_eq_right h, ite_eq_right h]

/-- **The stream `name`**: the entries given for it. -/
theorem streamTable_getElem? {streams : List (String × List (List E))}
    (hd : streams.Pairwise (fun a b ↦ a.1 ≠ b.1)) (name : String) :
    (streamTable streams)[name]? = (streams.lookup name).map List.toArray := by
  unfold streamTable
  cases hl : streams.lookup name with
  | none =>
    rw [Option.map_none]
    apply Std.HashMap.getElem?_ofList_of_contains_eq_false
    rw [List.map_map, Bool.eq_false_iff]
    intro hc
    obtain ⟨p, hp, hpn⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
    rw [List.lookup_eq_none_iff] at hl
    have := hl p hp
    simp only [Function.comp_apply] at hpn
    simp [← hpn] at this
  | some es =>
    rw [Option.map_some]
    refine Std.HashMap.getElem?_ofList_of_mem (k := name) (beq_self_eq_true name) ?_ ?_
    · rw [List.pairwise_map]
      exact hd.imp fun h ↦ by simpa using h
    · obtain ⟨l₁, l₂, hsplit, -⟩ := List.lookup_eq_some_iff.mp hl
      exact List.mem_map.mpr ⟨(name, es), by rw [hsplit]; simp, rfl⟩

end

end ProverAsm.Model.Hints
