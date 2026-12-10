/-
  LeanVM.Guest.FreeMachine

  The `KECCAK` hinted values a run takes, as a function of the pcs it runs (`vTrace`), and the reference run's pcs
  (`refPcs`).
-/

module

public import Statement.Prover.Execute
public import LeanVM.Prover.ExecuteKeccak
import LeanVM.Prover.ExecuteCompleteLog

/-!
# The hinted values' machine

A `KECCAK` taking a hinted value (`flags.free`) reads the entry the last `keccakFree` hint popped (`St.free`), which
may sit at an earlier pc (the hint is at the first instruction its `KECCAK`'s lowering emits; `free_skip` pops one
no `KECCAK` takes). The executor's cursors and pending entry are a function of the pcs it runs (`FreeM`: `freeStep`
per pc, the hints there (`freeHint`), then its instruction), and so are its `KECCAK`s' values (`freeVals`, `vTrace`).
`FreeHinted`: each `KECCAK` taking a hinted value finds an entry pending that gives one.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover.Exec

@[expose] public section

/-! ## The machine -/

/-- The hints at pc `pc`. -/
abbrev pcHints (C : Ctx) (pc : ℕ) : List Hint := (C.hints[pc]?).getD []

/-- Entry `i` of stream `S`, empty past its end. -/
def streamEntry (C : Ctx) (S : String) (i : ℕ) : List E := (((C.streams[S]?).getD #[])[i]?).getD []

/-- The executor's cursors (by stream) and pending entry. -/
abbrev FreeM : Type := (String → ℕ) × Option (E × E)

/-- No entry popped, none pending. -/
def FreeM.init : FreeM := (fun _ ↦ 0, none)

/-- The cursors with stream `S`'s one further. -/
def freeBump (c : String → ℕ) (S : String) : String → ℕ := fun S' ↦ c S' + if S == S' then 1 else 0

/-- **A hint on the machine**: each stream it pops one further; a `keccakFree` hint's entry pending. -/
def freeHint (C : Ctx) (m : FreeM) : Hint → FreeM
  | .keccakFree S => (freeBump m.1 S, some ((streamEntry C S (m.1 S)).getD 0 0, (streamEntry C S (m.1 S)).getD 1 0))
  | .witnessStack S _ _ | .witnessHeap S _ _ _ => (freeBump m.1 S, m.2)
  | _ => m

/-- The hints at a pc on the machine. -/
def freeHintsAt (C : Ctx) (pc : ℕ) (m : FreeM) : FreeM := (pcHints C pc).foldl (freeHint C) m

/-- **A pc on the machine**: its hints, then a `KECCAK` taking a hinted value takes the pending entry. -/
def freeStep (C : Ctx) (m : FreeM) (pc : ℕ) : FreeM :=
  match C.ops[pc]? with
  | some (.keccak _ _ _ f) => if f.free then ((freeHintsAt C pc m).1, none) else freeHintsAt C pc m
  | _ => freeHintsAt C pc m

/-- The machine after the pcs `pcs`. -/
def freeRun (C : Ctx) (m : FreeM) (pcs : List ℕ) : FreeM := pcs.foldl (freeStep C) m

/-- The value the `KECCAK` at a pc takes (`kFree`), none for another instruction. -/
def freeValAt (C : Ctx) (m : FreeM) (pc : ℕ) : List (Vector UInt8 18) :=
  match C.ops[pc]? with
  | some (.keccak _ _ _ f) => [kFree f (freeHintsAt C pc m).2]
  | _ => []

/-- **The values the `KECCAK`s at the pcs `pcs` take**, in order. -/
def freeVals (C : Ctx) : FreeM → List ℕ → List (Vector UInt8 18)
  | _, [] => []
  | m, pc :: pcs => freeValAt C m pc ++ freeVals C (freeStep C m pc) pcs

/-- **The value the `j`-th `KECCAK` of a run on the pcs `pcs` takes.** -/
def vTrace (C : Ctx) (pcs : List ℕ) (j : ℕ) : Vector UInt8 18 :=
  (freeVals C FreeM.init pcs).getD j (Vector.replicate 18 0)

/-- **Each `KECCAK` taking a hinted value finds an entry pending that gives one**, on a run on the pcs `pcs`. -/
def FreeHinted (C : Ctx) (pcs : List ℕ) : Prop :=
  ∀ k pc ins out imm f, pcs[k]? = some pc → C.ops[pc]? = some (.keccak ins out imm f) → f.free = true →
    (kHint f (freeHintsAt C pc (freeRun C FreeM.init (pcs.take k))).2).isSome = true

theorem freeVals_append (C : Ctx) : ∀ (m : FreeM) (a b : List ℕ),
    freeVals C m (a ++ b) = freeVals C m a ++ freeVals C (freeRun C m a) b
  | _, [], _ => rfl
  | m, pc :: a, b => by
    simp only [List.cons_append, freeVals, freeVals_append C (freeStep C m pc) a b, List.append_assoc]
    rfl

/-- **The value of the `KECCAK` at index `k` of the pcs**, its index among their `KECCAK`s the number before it:
`kFree` of the entry pending after its pc's hints. -/
theorem vTrace_at {C : Ctx} {pcs : List ℕ} {k pc : ℕ} {ins : Array ℕ} {out : ℕ} {imm : K} {f : KeccakFlags}
    (hget : pcs[k]? = some pc) (hop : C.ops[pc]? = some (.keccak ins out imm f)) :
    vTrace C pcs (freeVals C FreeM.init (pcs.take k)).length =
      kFree f (freeHintsAt C pc (freeRun C FreeM.init (pcs.take k))).2 := by
  obtain ⟨hk, hpc⟩ := List.getElem?_eq_some_iff.mp hget
  rw [vTrace, ← List.take_append_drop k pcs, freeVals_append, List.take_append_drop,
    List.drop_eq_getElem_cons hk, hpc, freeVals, freeValAt, hop, List.getD_eq_getElem?_getD, ← List.append_assoc,
    List.getElem?_append_left (by simp)]
  simp

/-- A `KECCAK` taking a hinted value takes the value its pending entry gives. -/
theorem kFree_some {f : KeccakFlags} {a b : E} {v : Vector UInt8 18} (hf : f.free = true)
    (h : hintedValue a b (if f.enc then 4 else 18) = some v) : kFree f (some (a, b)) = v := by
  simp [kFree, kHint, hf, h]

/-- The exponent of a power of `g` below `2^63`, `0` for another word. -/
noncomputable def pcIdx (x : K) : ℕ :=
  open Classical in if h : ∃ p, p < 2 ^ 63 ∧ g ^ p = x then h.choose else 0

theorem pcIdx_gpow {p : ℕ} (hp : p < 2 ^ 63) : pcIdx (g ^ p) = p := by
  have h : ∃ q, q < 2 ^ 63 ∧ g ^ q = g ^ p := ⟨p, hp, rfl⟩
  have e : pcIdx (g ^ p) = h.choose := dite_eq_left h
  rw [e]
  exact gpow_inj h.choose_spec.1 hp h.choose_spec.2

/-- **The pcs of the reference run's first `n` steps**, with the hinted values `free`. -/
noncomputable def refPcs {κ : ℕ} (prog : LeanIsaProgram) (img : MemoryImage κ) (free : Registers K → Vector UInt8 18)
    (n : ℕ) : List ℕ :=
  (List.range n).map fun k ↦ ((run prog img free k Registers.initial).map fun r ↦ pcIdx r.pc).getD 0

theorem refPcs_take {κ : ℕ} (prog : LeanIsaProgram) (img : MemoryImage κ) (free : Registers K → Vector UInt8 18)
    {k n : ℕ} (h : k ≤ n) : (refPcs prog img free n).take k = refPcs prog img free k := by
  simp only [refPcs, ← List.map_take, List.take_range, Nat.min_eq_left h]

end

end LeanVM.Guest.EndExec
