/-
  LeanVM.Guest.Compiled.Obl.Lookup

  Selectors read from constant tables: the obligations of `verify_bus_gkr`, whose dispatches read
  their selectors from tables it fills with constants, at an index its range check bounds.
-/

module

public import LeanVM.Guest.Compiled.Obl.GuestU
public import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.ValRef
import LeanVM.Core.Value.Bits
import LeanVM.Guest.Data.ValNames.«verify_bus_gkr»

/-!
# Constant tables

A word read at `p = tb·idx` is a table's entry: `idx = g^k`, `k < n` (by the analysis over the
atoms before `p`), and each of `tb`'s words `0 .. n - 1` is a constant `g^e`, `e < b`, stored
before `p` (memory is written once, so the read is the stored constant). `lookupOk` decides
that, `lookup_holds` gives the fact `.mem p 0 b` at the statement after `p`'s (`lookFacts`).

`verify_bus_gkr` fills `depth_odd` (the parity of each depth, `g^0` or `g^1`) and `four_rem` (each
depth's count of radix-four layers modulo `4`) and reads both at `g_bus_mu`, its range-checked
depth: `odd_g` selects the radix-four layers' arm, `rem_g` is the arm's argument `4`, which
`gkr_layers` dispatches on. `lookTab` lists them, `look_obl` gives `OblFn`.
-/

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Compiler LeanVM.Compiler.Obl LeanVM.Parameters LeanVM.Semantics LeanVM.Core
open LeanVM.Core.Value LeanVM.Protocol.Verifier

@[expose] public section

/-- The atoms of `pre`, as hypotheses. -/
def atomsCtx (pre : List Stmt) : List Hyp :=
  pre.filterMap fun s => match s with
    | .atom a => some (.atom a)
    | _ => none

theorem atomsCtx_holds {R : Nat → Reader → E → Prop} {C : CallRel} {rd : Reader} {σ : Val}
    {kret : List E → Prop} {pre : List Stmt} (hnr : Stmt.noRetList pre = true)
    (h : Stmt.HoldsList C rd σ pre True kret) : CtxHolds R rd σ (atomsCtx pre) := by
  intro hy hm
  simp only [atomsCtx, List.mem_filterMap] at hm
  obtain ⟨s, hs, he⟩ := hm
  split at he
  · rename_i a
    obtain rfl := Option.some.inj he
    exact atom_of_mem hnr h hs
  · exact absurd he (by simp)

/-- The statement defining `p` as a product. -/
def mulAt (body : List Stmt) (p : V) : Nat :=
  body.findIdx fun s => match s with
    | .atom (.mul d _ _) => veq d p
    | _ => false

/-- Word `k` of `tb` is a constant `g^e`, `e < b`, stored by `pre`. -/
def storedBelow (pre : List Stmt) (tb : V) (k b : Nat) : Bool :=
  pre.any fun s => match s with
    | .atom (.load c t k') => veq t tb && k' == k && match defConst pre c with
        | some a => match log2Exact a with
          | some e => decide (e < b)
          | none => false
        | none => false
    | _ => false

/-- **A read of a constant table**: `p = tb·idx` (statement `mulAt body p`), `idx` below `g^n` by
the analysis over the atoms before it, each of `tb`'s first `n` words a constant below `g^b`
stored before it. -/
def lookupOk (body : List Stmt) (p : V) (b : Nat) : Bool :=
  let pre := body.take (mulAt body p + 1)
  Stmt.noRetList pre && match defMul pre p with
    | some (tb, idx) => match bnd guestTab fuel0 (atomsCtx pre) idx with
      | some n => (List.range n).all fun k => storedBelow pre tb k b
      | none => false
    | none => false

theorem storedBelow_spec {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop}
    {pre : List Stmt} {tb : V} {k b : Nat} (hnr : Stmt.noRetList pre = true)
    (h : Stmt.HoldsList C rd σ pre True kret) (hs : storedBelow pre tb k b = true) :
    ∃ e < b, LoadHolds rd (σ tb) k (ofK (addressOfIndex e)) := by
  obtain ⟨s, hm, hk⟩ := List.any_eq_true.mp hs
  split at hk
  · rename_i c t k'
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨ht, rfl⟩, hk⟩ := hk
    obtain rfl := eq_of_veq ht
    split at hk
    · rename_i a ha
      split at hk
      · rename_i e he
        simp only [decide_eq_true_eq] at hk
        obtain ⟨w, hw, rfl⟩ := defConst_spec ha
        obtain ⟨h2, h64⟩ := log2Exact_spec he
        have hl := atom_of_mem hnr h hm
        have hc := atom_of_mem hnr h hw
        simp only [Atom.Holds] at hl hc
        refine ⟨e, hk, ?_⟩
        rw [← ofBits_two_pow e h64, h2, ← hc]
        exact hl
      · exact absurd hk (by simp)
    · exact absurd hk (by simp)
  · exact absurd hk (by simp)

/-- **A read of a constant table is below its bound**, the statements up to `p`'s holding. -/
theorem lookup_holds {κ : ℕ} {L : MemoryImage κ} (hκ : κ ≤ 32) {C : CallRel} {σ : Val}
    {kret : List E → Prop} {body : List Stmt} {p : V} {b : Nat} (hok : lookupOk body p b = true)
    (h : Stmt.HoldsList C L.read σ (body.take (mulAt body p + 1)) True kret) :
    MemB L.read (σ p) 0 b := by
  unfold lookupOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hnr, hok⟩ := hok
  split at hok
  · rename_i tb idx hd
    split at hok
    · rename_i n hn
      have hm := atom_of_mem hnr h (defMul_spec hd)
      simp only [Atom.Holds] at hm
      obtain ⟨k, hk, hidx⟩ :=
        bnd_sound guestTab_pows hκ (atomsCtx_holds (R := guestRel) hnr h) fuel0 idx n hn
      obtain ⟨e, he, hl⟩ := storedBelow_spec hnr h (List.all_eq_true.mp hok k (List.mem_range.mpr hk))
      intro v hv
      rw [hm, hidx, ← gen_pow_eq_ofK, B1.loadHolds_mul_gen_pow, Nat.add_zero] at hv
      exact ⟨e, he, B1.loadHolds_unique hv hl⟩
    · exact absurd hok (by simp)
  · exact absurd hok (by simp)

/-- The facts of the reads `ls`: each `(p, b)` a bound `b` on the word at `p`, at the statement
after `p`'s. -/
def lookFacts (body : List Stmt) (ls : List (V × Nat)) : List (Nat × Hyp) :=
  ls.map fun l => (mulAt body l.1 + 1, .mem l.1 0 l.2)

/-- **The functions whose selectors read constant tables**: by index, the reads and their bounds. -/
def lookTab : List (Nat × List (V × Nat)) :=
  [(idx% verify_bus_gkr, [(.n (val% «verify_bus_gkr» "odd_g~0"), 2),
    (.n (val% «verify_bus_gkr» "rem_g~0"), 4)])]

/-- **A function's decided check**: each read is a constant table's, and the analysis accepts it
with their facts. -/
def lookOkF (g : Fn) (ls : List (V × Nat)) : Bool :=
  ls.all (fun l => lookupOk g.body l.1 l.2) && chkFnX guestTab (lookFacts g.body ls) [] g

/-- `lookOkF` of function `j`. -/
noncomputable def lookOk (j : ℕ) (ls : List (V × Nat)) : Bool :=
  lookOkF (coreProgram.getD j default) ls

/-- **A function's obligations**, from its decided check. -/
theorem look_obl {j : ℕ} {ls : List (V × Nat)} (hok : lookOk j ls = true) :
    OblFn (coreProgram.getD j default) := by
  simp only [lookOk, lookOkF, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hl, hc⟩ := hok
  apply oblFn_of_chkX hc
  · intro κ L _ h2 C σ _ _ p hp hpre
    simp only [lookFacts, List.mem_map] at hp
    obtain ⟨l, hl', rfl⟩ := hp
    exact lookup_holds (h2.trans maxLogMem_le) (hl l hl') hpre
  · intro _ _ _ _ _ _ _ _ i hi
    exact absurd hi List.not_mem_nil

/-- **The analysis accepts the functions of `lookTab`** with their facts. -/
theorem lookTab_ok : ∀ e ∈ lookTab, lookOk e.1 e.2 = true := by
  decide +kernel

end
end LeanVM.Guest.Compiled.Obl
