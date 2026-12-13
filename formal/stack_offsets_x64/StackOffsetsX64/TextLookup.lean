module

public import Kraken.Layout
public import Kraken.X64.OmniSemantics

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

`RowsAt code labels e` is the placement that the modules of this library state for their rows: at each address
of a row of `code`, `e` holds the labels of `labels` bound there followed by the row, and `e` binds each label to
its address. `RowsAt.of_check` derives it from `directivesCheck` and `labelsCheck`, which `decide +kernel`
evaluates, and `DirectivesAt.executes_of_mem` and `RowsAt.executes` give the step of `e` at a row's address.
`DirectivesAt` is the part of `RowsAt` about the directives, without the label bindings. `DirectivesAt.append` and `RowsAt.append` carry
the placement of rows from an executable of their own into one that holds other directives before and after
them, under `appendCheck`, a closed check on addresses and labels that does not decide the rows again.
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

/-- The label directives that `labels` binds at `pc`, of size zero. -/
def labelsAt (labels : List (Kraken.Label × Int64)) (pc : Int64) : List (Sized (Directive Instr Const)) :=
  (labels.filter (·.2 == pc)).map fun (name, _) => ⟨.label name, 0⟩

/-- The executable at `start` that places each row of `code` after the labels of `labels` bound at its
address. -/
def rowsText (start : Int64) (code : List (Int64 × Sized (Directive Instr Const)))
    (labels : List (Kraken.Label × Int64)) : Executable Instr Const :=
  ⟨start, code.flatMap fun (pc, instr) => labelsAt labels pc ++ [instr]⟩

/-- The directives of the rows `code` placed in `e`: at each row's address, `e` holds the labels of `labels` bound
there followed by the row's directive. -/
def DirectivesAt (code : List (Int64 × Sized (Directive Instr Const))) (labels : List (Kraken.Label × Int64))
    (e : Executable Instr Const) : Prop :=
  ∀ pc instr, (pc, instr) ∈ code → e.directivesAtAddress pc = labelsAt labels pc ++ [instr]

/-- The rows `code` placed in `e`: their directives (`DirectivesAt`), and `e` resolves every label of `labels` to
its address. -/
structure RowsAt (code : List (Int64 × Sized (Directive Instr Const))) (labels : List (Kraken.Label × Int64))
    (e : Executable Instr Const) : Prop where
  directiveAt : DirectivesAt code labels e
  labelAt : ∀ name addr, (name, addr) ∈ labels → e.labels.label? name = some addr

/-- Whether `e` holds each row of `code` after the labels of `labels` bound at its address: a closed check that
`decide +kernel` evaluates. -/
def directivesCheck [DecidableEq (Directive Instr Const)] (code : List (Int64 × Sized (Directive Instr Const)))
    (labels : List (Kraken.Label × Int64)) (e : Executable Instr Const) : Bool :=
  code.all fun (pc, instr) => decide (keysAt e pc = keys (labelsAt labels pc ++ [instr]))

/-- Whether `e` binds each label of `labels` to its address: a closed check that `decide +kernel` evaluates. -/
def labelsCheck (labels : List (Kraken.Label × Int64)) (e : Executable Instr Const) : Bool :=
  labels.all fun (name, addr) => decide (labelAt e name = some addr)

/-- The labels that `labelsCheck` accepts are bound at their addresses. -/
theorem label?_of_labelsCheck {labels : List (Kraken.Label × Int64)} {e : Executable Instr Const}
    (bound : labelsCheck labels e = true) :
    ∀ name addr, (name, addr) ∈ labels → e.labels.label? name = some addr :=
  fun _ _ label => label?_of_labelAt (of_decide_eq_true (List.all_eq_true.mp bound _ label))

/-- `DirectivesAt code labels e` from `directivesCheck`. -/
theorem DirectivesAt.of_check [DecidableEq (Directive Instr Const)]
    {code : List (Int64 × Sized (Directive Instr Const))} {labels : List (Kraken.Label × Int64)}
    {e : Executable Instr Const} (check : directivesCheck code labels e = true) : DirectivesAt code labels e :=
  fun _ _ row => directivesAtAddress_of_keys (of_decide_eq_true (List.all_eq_true.mp check _ row))

/-- `RowsAt code labels e` from `directivesCheck` and `labelsCheck`. -/
theorem RowsAt.of_check [DecidableEq (Directive Instr Const)] {code : List (Int64 × Sized (Directive Instr Const))}
    {labels : List (Kraken.Label × Int64)} {e : Executable Instr Const}
    (directives : directivesCheck code labels e = true) (bound : labelsCheck labels e = true) :
    RowsAt code labels e where
  directiveAt := .of_check directives
  labelAt := label?_of_labelsCheck bound

/-- The address after the directives `ds` placed from `start`: `start` plus the sum of their sizes. -/
def endAddr : Int64 → List (Sized (Directive Instr Const)) → Int64
  | start, [] => start
  | start, d :: ds => endAddr (start + .ofNat d.size) ds

private theorem addressed_append (start : Int64) (ds₁ ds₂ : List (Sized (Directive Instr Const))) :
    addressed start (ds₁ ++ ds₂) = addressed start ds₁ ++ addressed (endAddr start ds₁) ds₂ := by
  induction ds₁ generalizing start with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, addressed, endAddr, ih]

private theorem endAddr_append (start : Int64) (ds₁ ds₂ : List (Sized (Directive Instr Const))) :
    endAddr start (ds₁ ++ ds₂) = endAddr (endAddr start ds₁) ds₂ := by
  induction ds₁ generalizing start with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, endAddr, ih]

private theorem directivesAtAddress_eq (e : Executable Instr Const) (pc : Int64) :
    e.directivesAtAddress pc =
      (((addressed e.startAddr e.program).dropWhile (·.addr ≠ pc)).takeWhile (·.addr = pc)).map (·.toSized) := by
  rw [Executable.directivesAtAddress, withAddresses_eq]

private theorem takeWhile_append_of_nil {α : Type} {p : α → Bool} {xs ys : List α} (h : ys.takeWhile p = []) :
    (xs ++ ys).takeWhile p = xs.takeWhile p := by
  induction xs with
  | nil => simpa using h
  | cons x xs ih => simp only [List.cons_append, List.takeWhile_cons, ih]

/-- The directives that `⟨start, ds₁⟩` holds at `pc` stay those of `⟨start, ds₁ ++ ds₂⟩` if there are some and
`ds₁` does not end at `pc`. -/
private theorem directivesAtAddress_append_left {start pc : Int64} {ds₁ ds₂ : List (Sized (Directive Instr Const))}
    (present : (⟨start, ds₁⟩ : Executable Instr Const).directivesAtAddress pc ≠ [])
    (ends : endAddr start ds₁ ≠ pc) :
    (⟨start, ds₁ ++ ds₂⟩ : Executable Instr Const).directivesAtAddress pc =
      (⟨start, ds₁⟩ : Executable Instr Const).directivesAtAddress pc := by
  rw [directivesAtAddress_eq] at present ⊢
  rw [directivesAtAddress_eq]
  have dropped : ((addressed start ds₁).dropWhile (·.addr ≠ pc)).isEmpty = false := by
    cases h : (addressed start ds₁).dropWhile (·.addr ≠ pc) with
    | nil => exact absurd (by rw [h]; rfl) present
    | cons _ _ => rfl
  have after : (addressed (endAddr start ds₁) ds₂).takeWhile (·.addr = pc) = [] := by
    cases ds₂ with
    | nil => rfl
    | cons d ds => simp [addressed, ends]
  simp only [addressed_append, List.dropWhile_append, dropped, Bool.false_eq_true, ↓reduceIte,
    takeWhile_append_of_nil after]

/-- The directives that `⟨endAddr start ds₁, ds₂⟩` holds at `pc` are those of `⟨start, ds₁ ++ ds₂⟩` if no directive
of `ds₁` lies at `pc`. -/
private theorem directivesAtAddress_append_right {start pc : Int64} {ds₁ ds₂ : List (Sized (Directive Instr Const))}
    (absent : ∀ d ∈ addressed start ds₁, d.addr ≠ pc) :
    (⟨start, ds₁ ++ ds₂⟩ : Executable Instr Const).directivesAtAddress pc =
      (⟨endAddr start ds₁, ds₂⟩ : Executable Instr Const).directivesAtAddress pc := by
  rw [directivesAtAddress_eq, directivesAtAddress_eq]
  simp only [addressed_append]
  rw [List.dropWhile_append_of_pos (fun d mem => decide_eq_true (absent d mem))]

private theorem label?_eq (e : Executable Instr Const) (name : Kraken.Label) :
    e.labels.label? name = labelAt e name := by
  change e.withAddresses.findSome? _ = _
  rw [withAddresses_eq]
  rfl

private theorem labelAt_none {start : Int64} {ds : List (Sized (Directive Instr Const))} {name : Kraken.Label}
    (unbound : ds.all (fun d => !d.directive.isLabel name) = true) :
    labelAt (⟨start, ds⟩ : Executable Instr Const) name = none := by
  induction ds generalizing start with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at unbound
    simp only [labelAt, addressed, List.findSome?_cons, unbound.1, Bool.false_eq_true, ↓reduceIte]
    exact ih unbound.2

private theorem labelAt_append (start : Int64) (ds₁ ds₂ : List (Sized (Directive Instr Const)))
    (name : Kraken.Label) :
    labelAt (⟨start, ds₁ ++ ds₂⟩ : Executable Instr Const) name =
      (labelAt (⟨start, ds₁⟩ : Executable Instr Const) name).or
        (labelAt (⟨endAddr start ds₁, ds₂⟩ : Executable Instr Const) name) := by
  simp only [labelAt, addressed_append, List.findSome?_append]

/-- Whether the rows `code`, placed from `mid`, stay placed between `ds₁` and `ds₃` (`DirectivesAt.append`,
`RowsAt.append`): `ds₁` from `start` ends at `mid`, `ds₂` from `mid` ends at `stop`, every address in `ds₁` lies
below `mid`, every row lies at or above `mid` and not at `stop`, and `ds₁` binds no label of `labels`. A closed
check that `decide +kernel` evaluates. -/
def appendCheck (start mid stop : Int64) (ds₁ ds₂ : List (Sized (Directive Instr Const)))
    (code : List (Int64 × Sized (Directive Instr Const))) (labels : List (Kraken.Label × Int64)) : Bool :=
  endAddr start ds₁ == mid && endAddr mid ds₂ == stop &&
    (addressed start ds₁).all (fun d => decide (d.addr.toBitVec.toNat < mid.toBitVec.toNat)) &&
    code.all (fun (pc, _) => decide (mid.toBitVec.toNat ≤ pc.toBitVec.toNat) && pc != stop) &&
    labels.all fun (name, _) => ds₁.all fun d => !d.directive.isLabel name

/-- Rows whose directives `⟨mid, ds₂⟩` holds have the same directives in `⟨start, ds₁ ++ ds₂ ++ ds₃⟩`, which places
`ds₁` before `ds₂` and `ds₃` after it, under `appendCheck`. -/
theorem DirectivesAt.append {code : List (Int64 × Sized (Directive Instr Const))}
    {labels : List (Kraken.Label × Int64)} {start mid stop : Int64}
    {ds₁ ds₂ ds₃ : List (Sized (Directive Instr Const))} (placed : DirectivesAt code labels ⟨mid, ds₂⟩)
    (check : appendCheck start mid stop ds₁ ds₂ code labels = true) :
    DirectivesAt code labels ⟨start, ds₁ ++ ds₂ ++ ds₃⟩ := by
  simp only [appendCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at check
  obtain ⟨⟨⟨⟨starts, stops⟩, below⟩, rows⟩, _⟩ := check
  intro pc instr row
  obtain ⟨above, notStop⟩ : mid.toBitVec.toNat ≤ pc.toBitVec.toNat ∧ pc ≠ stop := rows _ row
  have middle : (⟨start, ds₁ ++ ds₂⟩ : Executable Instr Const).directivesAtAddress pc =
      labelsAt labels pc ++ [instr] := by
    rw [directivesAtAddress_append_right (fun d mem eq => by have := below d mem; rw [eq] at this; omega),
      starts]
    exact placed pc instr row
  rw [directivesAtAddress_append_left (by simp [middle]) (by rw [endAddr_append, starts, stops]; exact notStop.symm),
    middle]

/-- Rows placed in `⟨mid, ds₂⟩` are placed in `⟨start, ds₁ ++ ds₂ ++ ds₃⟩`, which places `ds₁` before `ds₂` and
`ds₃` after it, under `appendCheck`. -/
theorem RowsAt.append {code : List (Int64 × Sized (Directive Instr Const))} {labels : List (Kraken.Label × Int64)}
    {start mid stop : Int64} {ds₁ ds₂ ds₃ : List (Sized (Directive Instr Const))}
    (placed : RowsAt code labels ⟨mid, ds₂⟩) (check : appendCheck start mid stop ds₁ ds₂ code labels = true) :
    RowsAt code labels ⟨start, ds₁ ++ ds₂ ++ ds₃⟩ where
  directiveAt := placed.directiveAt.append check
  labelAt name addr label := by
    simp only [appendCheck, Bool.and_eq_true, beq_iff_eq] at check
    have bound := placed.labelAt name addr label
    rw [label?_eq] at bound ⊢
    rw [labelAt_append, labelAt_append, labelAt_none (List.all_eq_true.mp check.2 _ label), check.1.1.1.1, bound]
    rfl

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

namespace StackOffsetsX64.TextLookup

/-- Under `DirectivesAt code labels e`, a step of `e` at the address of a row of `code` interprets that row's
directive alone, with the labels of `e`. -/
theorem DirectivesAt.step {code : List (Int64 × Kraken.Sized Directive)} {labels : List (Kraken.Label × Int64)}
    {e : Executable} (placed : DirectivesAt code labels e) {pc : Int64} {instr : Kraken.Sized Directive}
    (row : (pc, instr) ∈ code) (s : MachineData) (next : MachineState → Effects) :
    e.step ⟨s, pc⟩ next = @Directives.interp e.labels [instr] s pc (fun pc s => next ⟨s, pc⟩) := by
  simp only [Executable.step, placed pc instr row, labelsAt]
  letI := e.labels
  have labels := interp_labels_append ((labels.filter (·.2 == pc)).map Prod.fst) [instr] s pc
    (fun pc s => next ⟨s, pc⟩)
  simpa only [List.map_map, Function.comp_def] using labels

/-- `e` executes `instr` alone at `pc`: a step from `pc` interprets `instr`, with the labels of `e`. -/
def Executes (e : Executable) (pc : Int64) (instr : Kraken.Sized Directive) : Prop :=
  ∀ s post, step1 e ⟨s, pc⟩ post ↔
    (@Directives.interp e.labels [instr] s pc (fun pc s => .done ⟨s, pc⟩)).All post

/-- Under `DirectivesAt code labels e`, `e` executes each row of `code` at its address. -/
theorem DirectivesAt.executes_of_mem {code : List (Int64 × Kraken.Sized Directive)}
    {labels : List (Kraken.Label × Int64)} {e : Executable} (placed : DirectivesAt code labels e) {pc : Int64}
    {instr : Kraken.Sized Directive} (row : (pc, instr) ∈ code) : Executes e pc instr := by
  intro s post
  unfold step1
  rw [placed.step row]

/-- Under `RowsAt code labels e`, `e` executes the row of index `i` of `code` at its address. -/
theorem RowsAt.executes {code : List (Int64 × Kraken.Sized Directive)} {labels : List (Kraken.Label × Int64)}
    {e : Executable} (placed : RowsAt code labels e) {i : Nat} {pc : Int64} {instr : Kraken.Sized Directive}
    (row : code[i]? = some (pc, instr)) : Executes e pc instr :=
  placed.directiveAt.executes_of_mem (List.mem_of_getElem? row)

end StackOffsetsX64.TextLookup
