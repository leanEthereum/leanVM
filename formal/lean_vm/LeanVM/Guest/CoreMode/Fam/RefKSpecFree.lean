/-
  LeanVM.Guest.CoreMode.Fam.RefKSpecFree

  The functions of the guest's core IR with a free `KECCAK` atom (`freeFns`), decided by the kernel on ranges of the
  core IR: any other function's node takes no entries (`keccakExactAtF_of_not_free`, `KNode.of_exactAt`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpecDefs

/-!
# The functions with free `KECCAK` atoms

`Fn.hasFree fn`: some atom of `fn`'s body, in nested blocks too, takes a hinted value. `freeIds a n`: the indices of
the functions with one among the `n` from the `a`-th of `coreProgram`; the ranges join into
`freeIds_all : freeIds 0 coreProgram.length = freeFns`, so a node of any other function has no free `KECCAK` on its
path (`freeAtoms_nil`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **Some atom of the body is a free `KECCAK`**, in nested blocks too. -/
def _root_.LeanVM.Guest.Core.Fn.hasFree (fn : Fn) : Bool := !Stmt.atomsAll (fun a => !Atom.isFree a) fn.body

/-- The indices of the functions with a free `KECCAK` atom among the `n` from the `a`-th. -/
noncomputable def freeIds (a n : ℕ) : List FnId :=
  ((coreProgram.drop a).take n).filterMap fun fn => cond fn.hasFree (some fn.id) none

/-- **The functions with a free `KECCAK` atom**, by index: `sp_layer`, `main_loop2`, `main_loop3`. -/
def freeFns : List FnId := [fn_idx% «sp_layer», fn_idx% «main_loop2», fn_idx% «main_loop3»]

/-- The entries of `freeFns` among the `n` functions from the `a`-th. -/
def freeFnsIn (a n : ℕ) : List FnId := freeFns.filter fun i => Nat.blt a i && Nat.ble i (a + n)

theorem freeIds_append (a n m : ℕ) : freeIds a (n + m) = freeIds a n ++ freeIds (a + n) m := by
  unfold freeIds
  rw [List.take_add, List.filterMap_append, List.drop_drop]

theorem freeIds_0 : freeIds 0 300 = freeFnsIn 0 300 := by decide +kernel
theorem freeIds_300 : freeIds 300 260 = freeFnsIn 300 260 := by decide +kernel
theorem freeIds_560 : freeIds 560 360 = freeFnsIn 560 360 := by decide +kernel
theorem freeIds_920 : freeIds 920 (core_count% - 920) = freeFnsIn 920 (core_count% - 920) := by
  decide +kernel

/-- **The functions with a free `KECCAK` atom are `freeFns`.** -/
theorem freeIds_all : freeIds 0 coreProgram.length = freeFns := by
  have e : coreProgram.length = 300 + 260 + 360 + (core_count% - 920) := by rw [coreProgram_length]
  rw [e, freeIds_append, freeIds_append, freeIds_append, freeIds_0, freeIds_300, freeIds_560, freeIds_920]
  decide +kernel

/-- A function of the guest with a free `KECCAK` atom is in `freeFns`. -/
theorem hasFree_of_mem {fn : Fn} (hfn : fn ∈ coreProgram) (h : fn.hasFree = true) : fn.id ∈ freeFns := by
  rw [← freeIds_all, freeIds, List.drop_zero, List.take_length]
  exact List.mem_filterMap.mpr ⟨fn, hfn, by rw [h]; rfl⟩

/-- **No free `KECCAK` on a path of a function outside `freeFns`.** -/
theorem freeAtoms_nil {f : FnId} (hf : f ∉ freeFns) (σ : Val) :
    freeAtoms ((Memory.Tree.node f σ [] []).events coreProgram) = [] := by
  unfold Tree.events
  simp only [Tree.name, Tree.val]
  cases hfind : coreProgram.find? f with
  | none => rfl
  | some fn =>
    have hn : fn.id = f := by simpa using List.find?_some hfind
    have hk : fn.hasFree = false := by
      cases h : fn.hasFree
      · rfl
      · exact absurd (hn ▸ hasFree_of_mem (List.mem_of_find?_eq_some hfind) h) hf
    have hb : Stmt.atomsAll (fun a => !Atom.isFree a) fn.body = true := by simpa [Fn.hasFree] using hk
    have hp := walk_partnered (σ := σ) (q := fun _ _ => false) fn.body (blockNextOk_of_atomsAll _ hb)
    simp only
    cases hw : walk σ fn.body with
    | ret es vs =>
      rw [hw] at hp
      simp only [Out.evs] at hp
      simp only [freeAtoms, List.filterMap_eq_nil_iff]
      intro e he
      cases e with
      | atom a =>
        cases ha : Atom.isFree a
        · simp [ha]
        · obtain ⟨_, _, hq⟩ := hp a he ha
          exact absurd hq Bool.false_ne_true
      | _ => rfl
    | fall _ => simp [freeAtoms]
    | stuck => simp [freeAtoms]

variable {P : Core.Program} {tk : FnId → V → Bool} {rd : Reader} {σ : Val}

/-- **A node of a function outside `freeFns` takes no entries**: exact, it is `KeccakExactAtF` with none. -/
theorem keccakExactAtF_of_not_free {f : FnId} (hf : f ∉ freeFns) (h : KeccakExactAt coreProgram rd f σ) :
    KeccakExactAtF coreProgram rd f σ [] :=
  keccakExactAtF_nil (freeAtoms_nil hf σ) h

/-- **`KNode` of a function outside `freeFns`** from a node lemma concluding `KeccakExactAt`, as `KNode.of_data`. -/
theorem KNode.of_exactAt {f : FnId} {sp : V → KeccakState} (hf : f ∉ freeFns) (D : Val → Prop) (hD : D σ)
    (hc : ∀ σ', (∀ v, tk f v = false → v ∉ coreProgram.temps f → σ' v = σ v) → D σ → D σ')
    (hn : ∀ σ' (rdm rd : Reader) (fn : Fn) (es : List Ev) (vs : List V), coreProgram.find? f = some fn →
      walk σ' fn.body = .ret es vs → (∀ e ∈ es, e.Holds rdm σ') → D σ' →
      (∀ p, tk f p = true → (p ∈ fn.params ∨ ∃ e ∈ es, p ∈ e.uses) → rd.TokenOf (σ' p) (sp p)) →
      KeccakExactAt coreProgram rd f σ') :
    KNode coreProgram tk f σ sp [] :=
  KNode.of_data D hD hc fun σ' rdm rd fn es vs hf' hw hes hd ht =>
    keccakExactAtF_of_not_free hf (hn σ' rdm rd fn es vs hf' hw hes hd ht)

end

end LeanVM.Guest.EndExec
