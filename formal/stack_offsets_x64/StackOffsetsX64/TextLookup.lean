module

public import Kraken.Layout

/-!
# Directive and label lookups that the kernel decides

Kraken's `Executable.withAddresses` recurses by well-founded recursion, which neither the kernel nor `decide`
evaluates, so the proofs that a concrete executable holds a directive at an address or binds a label used to
unfold it with `simp` over the whole program. `addressed` is the same walk by structural recursion
(`withAddresses_eq`), and `keysAt` and `labelAt` are `directivesAtAddress` and `labels.label?` over it. A
placement then follows from a closed equation that `decide +kernel` checks (`directivesAtAddress_of_keys`,
`label?_of_labelAt`), as `Body.lean`'s `textRows` does for the body.

`keysAt` compares each directive with its size as a pair, since `Sized` derives no `DecidableEq`.
-/

@[expose] public section

namespace StackOffsetsX64.TextLookup

open Kraken

variable {Instr Const : Type}

/-- `Executable.withAddresses ⟨start, program⟩` by structural recursion. -/
def addressed : Int64 → List (Sized (Directive Instr Const)) → List (Addressable (Directive Instr Const))
  | _, [] => []
  | start, d :: ds => { d with addr := start } :: addressed (start + .ofNat d.size) ds

theorem withAddresses_eq (e : Executable Instr Const) : e.withAddresses = addressed e.startAddr e.program := by
  obtain ⟨start, program⟩ := e
  induction program generalizing start with
  | nil => rw [Executable.withAddresses]; rfl
  | cons d ds ih => rw [Executable.withAddresses, ih]; rfl

/-- Each directive with its size. -/
def keys (ds : List (Sized (Directive Instr Const))) : List (Directive Instr Const × Nat) :=
  ds.map fun d => (d.directive, d.size)

/-- `e.directivesAtAddress pc`, through `keys`. -/
def keysAt (e : Executable Instr Const) (pc : Int64) : List (Directive Instr Const × Nat) :=
  keys (((addressed e.startAddr e.program).dropWhile (·.addr ≠ pc)).takeWhile (·.addr = pc) |>.map (·.toSized))

/-- `e.labels.label? name` over `addressed`. -/
def labelAt (e : Executable Instr Const) (name : Label) : Option Int64 :=
  (addressed e.startAddr e.program).findSome? fun d => if d.directive.isLabel name then some d.addr else none

theorem keys_inj {xs ys : List (Sized (Directive Instr Const))} (h : keys xs = keys ys) : xs = ys := by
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

theorem directivesAtAddress_of_keys {e : Executable Instr Const} {pc : Int64}
    {ds : List (Sized (Directive Instr Const))} (h : keysAt e pc = keys ds) : e.directivesAtAddress pc = ds := by
  apply keys_inj
  rw [← h, keysAt, Executable.directivesAtAddress, withAddresses_eq]

theorem label?_of_labelAt {e : Executable Instr Const} {name : Label} {addr : Int64}
    (h : labelAt e name = some addr) : e.labels.label? name = some addr := by
  change e.withAddresses.findSome? _ = _
  rw [withAddresses_eq]
  exact h

end StackOffsetsX64.TextLookup
