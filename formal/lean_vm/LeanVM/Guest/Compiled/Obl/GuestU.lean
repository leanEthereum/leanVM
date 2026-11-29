/-
  LeanVM.Guest.Compiled.Obl.GuestU

  The guest's precondition `World.U`, and a guest function's obligations over the core program.
-/

module

public import LeanVM.Compiler.Sound.Obl.CheckXSound
public import LeanVM.Guest.Compiled.Obl.GuestTab
public import LeanVM.Guest.ExpTables
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.B1.Tables.Basic

/-!
# The guest's precondition

`guestU`: the table's bounds (`guestTab`), relation `0` the exponent table with its window section,
relation `1` the window table and a `memRel` tag a word read through the argument and bounded
(`guestRel`, B1's `ExpTables`, `ExpWinTab`, `WinTabs`), and the `ext` functions' relations
(`guestX`).

`OblFn g`: `g`'s obligations under `guestU`, on a memory of `2^κ` words, `minLogMem ≤ κ ≤
maxLogMem`, for every call relation within the core program's whose calls meet their callees'
preconditions and the table's postconditions (`CallsOk`), at every valuation meeting `g`'s own
precondition. `oblFn_of_chkX`: from the analysis with facts and `ext` sites, the facts and the
sites' `ext` preconditions shown under the same hypotheses.
-/

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Compiler LeanVM.Compiler.Obl LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-- **The guest's relations**: tag `0` the exponent table and its window section, tag `1` the
window table, and `memRel c n` the word at the argument times `g^c`, read, `g^e` with `e < n`. -/
def guestRel (t : Nat) (rd : Reader) (v : E) : Prop :=
  (t = 0 → B1.ExpTables rd v ∧ B1.ExpWinTab rd v) ∧ (t = 1 → B1.WinTabs rd v) ∧
    (2 ^ 32 ≤ t → ∃ e < (t - 2 ^ 32) % 2 ^ 16,
      LoadHolds rd v ((t - 2 ^ 32) / 2 ^ 16) (ofK (addressOfIndex e)))

theorem memRel_decode {c n : Nat} (hn : n < 2 ^ 16) :
    2 ^ 32 ≤ memRel c n ∧ (memRel c n - 2 ^ 32) % 2 ^ 16 = n ∧ (memRel c n - 2 ^ 32) / 2 ^ 16 = c := by
  unfold memRel
  refine ⟨by omega, by omega, by omega⟩

/-- A word read through `v` at `g^c`, bounded, is relation `memRel c n` of `v`. -/
theorem guestRel_memRel {rd : Reader} {v : E} {c n : Nat} (hn : n < 2 ^ 16)
    (h : ∃ e < n, LoadHolds rd v c (ofK (addressOfIndex e))) : guestRel (memRel c n) rd v := by
  obtain ⟨h0, h1, h2⟩ := memRel_decode (c := c) hn
  refine ⟨fun h' => by omega, fun h' => by omega, fun _ => ?_⟩
  rw [h1, h2]
  exact h

/-- **The guest's precondition** (`World.U`). -/
def guestU (rd : Reader) : String → List E → Prop := UOf guestTab guestRel guestX rd

/-- **What a call relation of the guest gives at a call**: the core program's relation, the
callee's precondition, the table's postconditions. -/
def CallsOk (rd : Reader) (C : CallRel) : Prop :=
  ∀ f a r, C f a r → coreProgram.Rel rd f a r ∧ guestU rd f a ∧
    SigPost (guestTab.sig f) (a ++ r) ∧ XPost guestRel rd (guestTab.sig f) (a ++ r)

/-- **A guest function's obligations, over the core program.** -/
def OblFn (g : Fn) : Prop :=
  ∀ (κ : ℕ) (L : MemoryImage κ), minLogMem ≤ κ → κ ≤ maxLogMem → ∀ (C : CallRel) (σ : Val),
    CallsOk L.read C → guestU L.read g.name (g.params.map σ) →
    OblList C (guestU L.read) L.read σ g.body True

/-- A function's own `ext` precondition, from its precondition `guestU`. -/
theorem own_spec {rd : Reader} {f : String} {a : List E} {s : XSpec} (h : guestU rd f a)
    (he : (guestTab.sig f).ext = true) (hs : xSpecOf f = some s) : s.Holds rd a :=
  h.2 he s hs

theorem getD_range_map {σ : Val} {n k : ℕ} (h : k < n) :
    (((List.range n).map V.n).map σ).getD k 0 = σ (.n k) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

theorem nameKey_inj {s t : String} (h : Obl.nameKey s = Obl.nameKey t) : s = t := by
  unfold Obl.nameKey at h
  have h1 : s.toByteArray.data.toList = t.toByteArray.data.toList :=
    (List.map_injective_iff.mpr fun _ _ hab => UInt8.toNat_inj.mp hab) h
  have h2 : s.toByteArray = t.toByteArray := by
    have := Array.toList_inj.mp h1
    cases hs : s.toByteArray
    cases ht : t.toByteArray
    rw [hs, ht] at this
    simp only at this
    rw [this]
  exact String.toByteArray_inj.mp h2

/-- A statement of a body holds, the statements before a later one holding and returning nowhere. -/
theorem holds_at {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {body : List Stmt}
    {k n : ℕ} {s : Stmt} {ss : List Stmt} (hk : k < n) (hnr : Stmt.noRetList (body.take n) = true)
    (hd : body.drop k = s :: ss) (h : Stmt.HoldsList C rd σ (body.take n) True kret) :
    Stmt.HoldsList C rd σ [s] True kret := by
  have e : body.take n = body.take k ++ ([s] ++ ss.take (n - k - 1)) := by
    rw [← List.take_append_drop k (body.take n), List.take_take, Nat.min_eq_left hk.le,
      List.drop_take, hd]
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
    rw [hm, List.take_succ_cons, show m + 1 - 1 = m by omega]
    rfl
  rw [e] at h hnr
  rw [B1.Tables.tb_noRetList_append, Bool.and_eq_true, B1.Tables.tb_noRetList_append,
    Bool.and_eq_true] at hnr
  rw [holdsList_append, holdsList_noRet _ hnr.1, holdsList_append, holdsList_noRet _ hnr.2.1] at h
  exact h.2.1

/-- An atom of a body's statements returning nowhere holds where they do. -/
theorem atom_of_mem {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {pre : List Stmt}
    {a : Atom} (hnr : Stmt.noRetList pre = true) (h : Stmt.HoldsList C rd σ pre True kret)
    (ha : Stmt.atom a ∈ pre) : a.Holds rd σ := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem ha
  rw [B1.Tables.tb_noRetList_append, Bool.and_eq_true] at hnr
  rw [holdsList_append, holdsList_noRet _ hnr.1] at h
  exact h.2.1

/-! ## Values the statements before a site define -/

/-- The product `a · c` an atom of `pre` puts at `u`. -/
def defMul (pre : List Stmt) (u : V) : Option (V × V) :=
  pre.findSome? fun s => match s with
    | .atom (.mul d a c) => if veq d u then some (a, c) else none
    | _ => none

/-- The constant's low bits an atom of `pre` puts at `u`. -/
def defConst (pre : List Stmt) (u : V) : Option Nat :=
  pre.findSome? fun s => match s with
    | .atom (.const d c) => if veq d u then lowBits c else none
    | _ => none

/-- `u` and `v` are one value, or products of one value by equal constants, by atoms of `pre`. -/
def sameVal (pre : List Stmt) (u v : V) : Bool :=
  veq u v || match defMul pre u, defMul pre v with
    | some (a1, c1), some (a2, c2) => veq a1 a2 && match defConst pre c1, defConst pre c2 with
        | some w1, some w2 => w1 == w2
        | _, _ => false
    | _, _ => false

/-- An atom of `pre` sets `u` to `g^n`. -/
def gpConst (pre : List Stmt) (u : V) (n : Nat) : Bool :=
  match defConst pre u with
  | some a => decide (K.ofBits a = addressOfIndex n)
  | none => false

theorem defMul_spec {pre : List Stmt} {u a c : V} (h : defMul pre u = some (a, c)) :
    Stmt.atom (.mul u a c) ∈ pre := by
  obtain ⟨s, hs, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · split at hf
    · rename_i hd
      obtain rfl := eq_of_veq hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact hs
    · exact absurd hf (by simp)
  · exact absurd hf (by simp)

theorem defConst_spec {pre : List Stmt} {u : V} {w : Nat} (h : defConst pre u = some w) :
    ∃ c, Stmt.atom (.const u c) ∈ pre ∧ c = ofK (K.ofBits w) := by
  obtain ⟨s, hs, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · rename_i c
    split at hf
    · rename_i hd
      obtain rfl := eq_of_veq hd
      exact ⟨c, hs, lowBits_spec hf⟩
    · exact absurd hf (by simp)
  · exact absurd hf (by simp)

theorem sameVal_spec {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {pre : List Stmt}
    {u v : V} (hnr : Stmt.noRetList pre = true) (h : Stmt.HoldsList C rd σ pre True kret)
    (hs : sameVal pre u v = true) : σ u = σ v := by
  unfold sameVal at hs
  rcases Bool.or_eq_true_iff.mp hs with hs | hs
  · rw [eq_of_veq hs]
  split at hs
  · rename_i a1 c1 a2 c2 hu hv
    simp only [Bool.and_eq_true] at hs
    obtain ⟨ha, hs⟩ := hs
    split at hs
    · rename_i w1 w2 h1 h2
      obtain rfl := eq_of_beq hs
      obtain rfl := eq_of_veq ha
      obtain ⟨k1, hk1, e1⟩ := defConst_spec h1
      obtain ⟨k2, hk2, e2⟩ := defConst_spec h2
      have m1 := atom_of_mem hnr h (defMul_spec hu)
      have m2 := atom_of_mem hnr h (defMul_spec hv)
      have d1 := atom_of_mem hnr h hk1
      have d2 := atom_of_mem hnr h hk2
      simp only [Atom.Holds] at m1 m2 d1 d2
      rw [m1, m2, d1, d2, e1, e2]
    · exact absurd hs (by simp)
  · exact absurd hs (by simp)

theorem gpConst_spec {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {pre : List Stmt}
    {u : V} {n : Nat} (hnr : Stmt.noRetList pre = true) (h : Stmt.HoldsList C rd σ pre True kret)
    (hc : gpConst pre u n = true) : σ u = Protocol.Verifier.gen ^ n := by
  unfold gpConst at hc
  split at hc
  · rename_i a ha
    obtain ⟨c, hc', rfl⟩ := defConst_spec ha
    have d := atom_of_mem hnr h hc'
    simp only [Atom.Holds] at d
    simp only [decide_eq_true_eq] at hc
    rw [d, hc, ← Value.gen_pow_eq_ofK]
  · exact absurd hc (by simp)

/-- **The powers the table lists are right.** -/
theorem guestTab_pows : PowsOk guestTab := by
  unfold PowsOk
  decide +kernel

theorem maxLogMem_le : maxLogMem ≤ 32 := by decide

/-- **A function the analysis with facts and `ext` sites accepts has its obligations**, its facts
and its sites' `ext` preconditions shown wherever the statements before them hold. -/
theorem oblFn_of_chkX {g : Fn} {facts : List (Nat × Hyp)} {xs : List Nat}
    (h : chkFnX guestTab facts xs g = true)
    (hf : ∀ {κ : ℕ} (L : MemoryImage κ), minLogMem ≤ κ → κ ≤ maxLogMem → ∀ (C : CallRel)
      (σ : Val), CallsOk L.read C → guestU L.read g.name (g.params.map σ) → ∀ p ∈ facts,
      Stmt.HoldsList C L.read σ (g.body.take p.1) True (fun _ => True) →
        p.2.Holds guestRel L.read σ)
    (hx : ∀ {κ : ℕ} (L : MemoryImage κ), minLogMem ≤ κ → κ ≤ maxLogMem → ∀ (C : CallRel)
      (σ : Val), CallsOk L.read C → guestU L.read g.name (g.params.map σ) → ∀ i ∈ xs, ∀ s ss,
      g.body.drop i = s :: ss → Stmt.HoldsList C L.read σ (g.body.take i) True (fun _ => True) →
        XSite guestX guestTab L.read σ s) :
    OblFn g := by
  intro κ L h1 h2 C σ hC hpre
  exact fnX_obl_of_chk guestTab_pows (h2.trans maxLogMem_le)
    (fun f a r hc => (hC f a r hc).2.2) h (hf L h1 h2 C σ hC hpre) (hx L h1 h2 C σ hC hpre) hpre.1

end
end LeanVM.Guest.Compiled.Obl
