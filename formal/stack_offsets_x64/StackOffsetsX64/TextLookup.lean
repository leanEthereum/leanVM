module

public import Kraken.Layout
public import Kraken.X64.Semantics

/-!
# Directive and label lookups that the kernel decides

Kraken's `Executable.withAddresses` is defined by well-founded recursion, which the kernel does not reliably
unfold. `addressed` is the same walk by structural recursion, and `keysAt` and `labelAt` are
`directivesAtAddress` and `labels.label?` over it. The directives that a concrete executable holds at an
address, and the address it binds to a label, then follow from a closed equation that `decide +kernel` checks:
`directivesAtAddress_of_keys` and `label?_of_labelAt`.

`keysAt` compares each directive with its size as a pair, since `Sized` derives no `DecidableEq`.

`interp_labels_append` drops the size-zero label directives that precede a row at its address: Kraken's step
there interprets the row alone.
-/

@[expose] public section

namespace StackOffsetsX64.TextLookup

open Kraken

variable {Instr Const : Type}

/-- `Executable.withAddresses ⟨start, program⟩` by structural recursion. -/
def addressed : Int64 → List (Sized (Directive Instr Const)) → List (Addressable (Directive Instr Const))
  | _, [] => []
  | start, d :: ds => { d with addr := start } :: addressed (start + .ofNat d.size) ds

private theorem withAddresses_eq (e : Executable Instr Const) : e.withAddresses = addressed e.startAddr e.program := by
  obtain ⟨start, program⟩ := e
  induction program generalizing start with
  | nil => rw [Executable.withAddresses, addressed]
  | cons d ds ih => rw [Executable.withAddresses, addressed, ih]

/-- Each directive with its size. -/
def keys (ds : List (Sized (Directive Instr Const))) : List (Directive Instr Const × Nat) :=
  ds.map fun d => (d.directive, d.size)

/-- `keys (e.directivesAtAddress pc)`, computed over `addressed`. -/
def keysAt (e : Executable Instr Const) (pc : Int64) : List (Directive Instr Const × Nat) :=
  keys (((addressed e.startAddr e.program).dropWhile (·.addr ≠ pc)).takeWhile (·.addr = pc) |>.map (·.toSized))

/-- `e.labels.label? name`, computed over `addressed`. -/
def labelAt (e : Executable Instr Const) (name : Kraken.Label) : Option Int64 :=
  (addressed e.startAddr e.program).findSome? fun d => if d.directive.isLabel name then some d.addr else none

private theorem keys_inj {xs ys : List (Sized (Directive Instr Const))} (h : keys xs = keys ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [keys]
  | cons x xs ih =>
    cases ys with
    | nil => simp [keys] at h
    | cons y ys =>
      obtain ⟨xd, xs'⟩ := x
      obtain ⟨yd, ys'⟩ := y
      simp only [keys, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1, h.1.2, ih h.2]

/-- If `keysAt e pc` is `keys ds`, then `e` holds the directives `ds` at `pc`. -/
theorem directivesAtAddress_of_keys {e : Executable Instr Const} {pc : Int64}
    {ds : List (Sized (Directive Instr Const))} (h : keysAt e pc = keys ds) : e.directivesAtAddress pc = ds := by
  apply keys_inj
  rw [← h, keysAt, Executable.directivesAtAddress, withAddresses_eq]

/-- If `labelAt e name` is `some addr`, then `e` binds the label `name` to `addr`. -/
theorem label?_of_labelAt {e : Executable Instr Const} {name : Kraken.Label} {addr : Int64}
    (h : labelAt e name = some addr) : e.labels.label? name = some addr := by
  change e.withAddresses.findSome? _ = _
  rw [withAddresses_eq]
  exact h

/-- Size-zero label directives before `ds` leave the interpretation of `ds` unchanged. -/
theorem interp_labels_append [Labels] (names : List Kraken.Label) (ds : List (Sized _root_.Directive))
    (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects) :
    Directives.interp ((names.map fun name => ⟨.label name, 0⟩) ++ ds) s pc ret =
      Directives.interp ds s pc ret := by
  induction names with
  | nil => rfl
  | cons name names ih =>
    simp only [List.map_cons, List.cons_append, Directives.interp, Directive.interp]
    rw [show pc + Int64.ofNat 0 = pc by simp]
    exact ih

end StackOffsetsX64.TextLookup
