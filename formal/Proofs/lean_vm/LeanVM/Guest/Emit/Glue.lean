/-
  LeanVM.Guest.Emit.Glue

  What the generated glue (`Emit/Glue/Fn*`, `Emit/All`) reads: `CtxOf` and `EmitAt` from a pack's
  checks.
-/

module

public import LeanVM.Guest.Emit.Spec
import LeanVM.Guest.Checked.PowTree
import LeanVM.Guest.Bytecode
public import LeanVM.Guest.B2C.ShareOk
public import LeanVM.Guest.B2C.CplOk

/-!
# The emitter's glue

A pack's `Emit` module decides, per function, `emitOk` and `tablesOk` at a context `Fn.«k».emitCtx`
and choices `Fn.«k».emitChoices` (`lake exe guest-cert`). `emitAt_of` and `ctxOf_of` turn that,
with the function's links to the program (`Checked/Link*`), into `EmitAt j`; `Emit/All.lean` takes
each function's `RunSound` from it under `EmitSound`; `Sound.lean` reads it with
`emit_sound`.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Check LeanVM.Guest.Exec

@[expose] public section

/-- Each named entry is the entry pc of a function of that name. -/
def EntriesOk (es : List (FnId × ℕ)) : Prop :=
  ∀ p ∈ es, ∃ i, 1 ≤ i ∧ i < nFns ∧ (coreOf i).id = p.1 ∧ (fnOf i).entryPc = p.2

theorem EntriesOk.nil : EntriesOk [] := fun _ h ↦ by simp at h

theorem EntriesOk.cons {f : FnId} {e : ℕ} {es : List (FnId × ℕ)} (i : ℕ) (h1 : 1 ≤ i) (h2 : i < nFns)
    (hn : (coreOf i).id = f) (he : (fnOf i).entryPc = e) (h : EntriesOk es) : EntriesOk ((f, e) :: es) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨i, h1, h2, hn, he⟩
  · exact h p hp

/-- `1 ≤ i` and `i < nFns`, in one test. -/
theorem idx_ok {i : ℕ} (h : (Nat.blt 0 i && Nat.blt i nFns) = true) : 1 ≤ i ∧ i < nFns := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact h

/-- `EntriesOk.cons` from callee `i`'s links to the program (`coreOf i = c`, `fnOf i = d`): the generated glue
passes the links and `rfl`s, no tactic. -/
theorem EntriesOk.link {f : FnId} {e : ℕ} {es : List (FnId × ℕ)} {c : Core.Fn} {d : CompiledFunction} (i : ℕ)
    (hb : (Nat.blt 0 i && Nat.blt i nFns) = true) (hc : coreOf i = c) (hd : fnOf i = d) (hn : c.id = f)
    (he : d.entryPc = e) (h : EntriesOk es) : EntriesOk ((f, e) :: es) :=
  EntriesOk.cons i (idx_ok hb).1 (idx_ok hb).2 (hc ▸ hn) (hd ▸ he) h

/-- The program's halting pc, `main`'s context's. -/
theorem final_halt : (Registers.final guestProgram).pc = addressOfIndex (2 ^ 19 - 1) := by
  show addressOfIndex (2 ^ guestProgram.logSize - 1) = _
  rw [guest_logSize]

/-- A context's cuts, the certificate's that know something (`cutKnows`), are the certificate's. -/
theorem cuts_filter {X : Ctx} {C : Cert} (h : X.cuts = C.cuts.filter cutKnows) : ∀ c ∈ X.cuts, c ∈ C.cuts :=
  fun _ hc ↦ (List.mem_filter.mp (h ▸ hc)).1

/-- `CtxOf` from its parts, the callees' entries by `EntriesOk`. -/
theorem ctxOf_of {j : ℕ} {X : Ctx} (hE : X.entry = (fnOf j).entryPc) (hM : X.main = (j == 1))
    (hP : X.pows = Data.powTree) (hes : EntriesOk X.entries)
    (hH : X.main = false ∨ (Registers.final guestProgram).pc = addressOfIndex X.halt)
    (hpre : X.pre = (certOf j).pre) (hsem : X.sem = (certOf j).sem) (hmem : X.mem = (certOf j).mem)
    (hcuts : ∀ c ∈ X.cuts, c ∈ (certOf j).cuts) (hpost : X.post = (certOf j).post) : CtxOf j X := by
  refine ⟨hE, hM, hP ▸ PowTree.ok_of_okW Checked.powTree_ok, fun f e h ↦ ?_, fun hm ↦ ?_, hpre, hsem, hmem, hcuts,
    hpost⟩
  · unfold entryOf at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨i, h1, h2, hn, he⟩ := hes p (List.mem_of_find?_eq_some hp)
    refine ⟨i, h1, h2, ?_, he⟩
    rw [hn]
    simpa using List.find?_some hp
  · rcases hH with h | h
    · rw [h] at hm; cases hm
    · exact h

/-- **`EmitAt` from a pack's checks**: the context, the code, tables, windows' static and returns'
checks and the calls' arities at the callees' signatures `ss` (one `Bool`), `ss` the program's, the cells the certificate's, whether the frame is
`main`'s, the callees' contracts (`calleesOk`) and indices, and the cuts' offsets (`cutsOk`). -/
theorem emitAt_of {j : ℕ} {X : Ctx} {A : Choices} {ss : List Sig} (hX : CtxOf j X)
    (h : (emitOk X (coreOf j) A (fnOf j).code && tablesOk X glob.jt (coreOf j) A &&
      staticFast (coreOf j) (certOf j) && retOk (coreOf j) (certOf j) &&
      (arityOk (coreOf j) ss && entryOk (coreOf j) (certOf j) A)) = true)
    (hs : (certOf j).callees.map glob.sig = ss)
    (hl : A.locs = (certOf j).locs) (hf : (certOf j).facts.fpOne = (j == 1)) (hc : calleesOk X ss = true)
    (hg : (certOf j).callees.all good = true) (hcut : cutsOk X (coreOf j) A = true) : EmitAt j X A := by
  simp only [Bool.and_eq_true] at h
  subst hs
  exact ⟨hX, h.1.1.1.1, h.1.1.1.2, hl, hf, h.1.1.2, h.1.2, h.2.1, h.2.2, hc, hg, hcut⟩


/-- `ctxOf_of` from function `j`'s links to the program (`fnOf j = d`, `certOf j = C`). -/
theorem ctxOf_link {j : ℕ} {X : Ctx} {d : CompiledFunction} {C : Cert} (hd : fnOf j = d) (hC : certOf j = C)
    (hE : X.entry = d.entryPc) (hM : X.main = (j == 1)) (hP : X.pows = Data.powTree) (hes : EntriesOk X.entries)
    (hH : X.main = false ∨ (Registers.final guestProgram).pc = addressOfIndex X.halt)
    (hpre : X.pre = C.pre) (hsem : X.sem = C.sem) (hmem : X.mem = C.mem) (hcuts : X.cuts = C.cuts.filter cutKnows)
    (hpost : X.post = C.post) : CtxOf j X := by
  subst hd hC
  exact ctxOf_of hE hM hP hes hH hpre hsem hmem (cuts_filter hcuts) hpost

/-- The callees' signatures, one link each. -/
theorem sigs_cons {i : ℕ} {is : List ℕ} {s : Sig} {ss : List Sig} (h : glob.sig i = s) (t : is.map glob.sig = ss) :
    (i :: is).map glob.sig = s :: ss := by
  rw [List.map_cons, h, t]

/-- `emitAt_of` from function `j`'s links to the program (`coreOf j = c`, `fnOf j = d`, `certOf j = C`). -/
theorem emitAt_link {j : ℕ} {X : Ctx} {A : Choices} {ss : List Sig} {c : Core.Fn} {d : CompiledFunction} {C : Cert}
    (hc : coreOf j = c) (hd : fnOf j = d) (hC : certOf j = C) (hX : CtxOf j X)
    (h : (emitOk X c A d.code && tablesOk X glob.jt c A && staticFast c C && retOk c C &&
      (arityOk c ss && entryOk c C A)) = true)
    (hs : C.callees.map glob.sig = ss) (hl : A.locs = C.locs) (hf : C.facts.fpOne = (j == 1))
    (hcl : calleesOk X ss = true) (hg : C.callees.all good = true) (hcut : cutsOk X c A = true) : EmitAt j X A := by
  subst hc hd hC
  exact emitAt_of hX h hs hl hf hcl hg hcut
end
end LeanVM.Guest.Emit
