module

public import LeanVM.Guest.CoreMode.Core

/-!
# The heap contracts' table

Which functions take their own heap signature as their contract (`CFun.hc`) is a table (`HcEnt`, one per such
function: its entry, heap signature, entry and return frame cells, parameter and returned word counts), generated as
`hcTab` (`Gen/HcTab.lean`). The contracts at every entry are the table's (`ctOf`) with the semantic contracts of the
program's core data (`ctOfS`, `CtLink`, `ctOk_of`), and two decidable checks tie the
table to each function's view: a function names, at its own entry and at each callee entry of its environment, the
contract the table holds there (`ctB`, giving `CtOk`). `Trie.entries` lists a trie's entries, so that the signatures an
environment holds are a list (`mem_entries`).
-/

namespace LeanVM.Guest.Exec.Trie

@[expose] public section

variable {α : Type}

/-- A trie's entries with their keys: key `0` at the root, `2m+1` at key `m` of the left child,
`2m+2` at the right one's. -/
def entries : Trie α → List (ℕ × α)
  | nil => []
  | node v l r => (v.map fun a ↦ (0, a)).toList ++ (l.entries.map fun p ↦ (2 * p.1 + 1, p.2)) ++
      (r.entries.map fun p ↦ (2 * p.1 + 2, p.2))

theorem mem_entries : ∀ {t : Trie α} {n : ℕ} {a : α}, t.get n = some a → (n, a) ∈ t.entries
  | nil, n, a, h => by rw [get_eq_getC] at h; cases h
  | node v l r, n, a, h => by
    simp only [entries, List.mem_append, List.mem_map]
    by_cases h0 : n = 0
    · subst h0
      have h : v = some a := h
      subst h
      exact Or.inl (Or.inl (by simp))
    · have hb : Nat.beq n 0 = false := by cases n with | zero => exact absurd rfl h0 | succ m => rfl
      have h : (bif Nat.beq (n % 2) 1 then l.get (n / 2) else r.get (n / 2 - 1)) = some a := by
        have h : (bif Nat.beq n 0 then v else bif Nat.beq (n % 2) 1 then l.get (n / 2) else r.get (n / 2 - 1)) =
            some a := by
          refine Eq.trans ?_ h
          show _ = Bool.rec (motive := fun _ ↦ Option α) (Bool.rec (motive := fun _ ↦ Option α)
            (r.get (Nat.sub (Nat.div n 2) 1)) (l.get (Nat.div n 2)) (Nat.beq (Nat.mod n 2) 1)) v (Nat.beq n 0)
          rw [rec_eq_cond, rec_eq_cond]; rfl
        rwa [hb, Bool.cond_false] at h
      by_cases h1 : n % 2 = 1
      · rw [show Nat.beq (n % 2) 1 = true by rw [Nat.beq_eq]; exact h1, Bool.cond_true] at h
        exact Or.inl (Or.inr ⟨(n / 2, a), mem_entries h, by simp only [Prod.mk.injEq, and_true]; omega⟩)
      · rw [show Nat.beq (n % 2) 1 = false from Bool.eq_false_iff.mpr (fun hh ↦ h1 (Nat.eq_of_beq_eq_true hh)),
          Bool.cond_false] at h
        exact Or.inr ⟨(n / 2 - 1, a), mem_entries h, by simp only [Prod.mk.injEq, and_true]; omega⟩

end

end LeanVM.Guest.Exec.Trie

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Check (getF)

variable {κ : ℕ}

@[expose] public section

/-- **A heap contract's entry in the table**: the function's entry pc, its heap signature, its entry and return
frame cells, its parameter and returned word counts. -/
structure HcEnt where
  entry : ℕ
  h : HSig
  ent : List ℕ
  ret : List ℕ
  np : ℕ
  nr : ℕ
  deriving DecidableEq

/-- The table's entry of core data on its own heap contract. -/
noncomputable def hcEnt (Cf : CFun) : HcEnt :=
  ⟨Cf.frame.entry, Cf.H.sig, Cf.frame.sig.entry, Cf.frame.sig.ret, Cf.fn.params.length, retN Cf.fn.body⟩

/-- The table's entry at pc `t`, if any. -/
def hcFind (tab : List HcEnt) (t : ℕ) : Option HcEnt := tab.find? fun e ↦ e.entry == t

/-- No entry of the table at pc `t`. -/
def hcNone (tab : List HcEnt) (t : ℕ) : Bool := tab.all fun e ↦ e.entry != t

/-- **The contracts of the table**: at a table entry its heap contract, elsewhere the mode signature's. -/
noncomputable def ctOf (img : MemoryImage κ) (tab : List HcEnt) : Mode.Cts := fun t ↦
  (hcFind tab t).map fun e ↦ heapCtrL img e.h e.ent e.ret e.np e.nr

/-- **Core data `Cf` of `K` agrees with the table**: at its own entry the table holds its heap contract iff
`Cf.hc`; at each callee entry of its environment the table holds the callee's heap contract iff `Cf.hcs` names
the callee, at the signature `Cf` assumes of it. -/
noncomputable def ctB (tab : List HcEnt) (K : Mode.Cert) (Cf : CFun) : Bool :=
  (bif Cf.hc then decide (hcFind tab K.F.entry = some ⟨K.F.entry, Cf.H.sig, K.F.sig.entry, K.F.sig.ret,
    Cf.fn.params.length, retN Cf.fn.body⟩) else hcNone tab K.F.entry) &&
  bif Cf.hcs.isEmpty then tab.all (fun e ↦ (K.E.sigs.get e.entry).isNone)
  else K.E.sigs.entries.all fun p ↦
    match (getF Cf.X.ents p.1).bind (fun f ↦ (Cf.hcs.lookup f).map fun q ↦ (f, q)) with
    | some (f, q) => decide (hcFind tab p.1 = some ⟨p.1, Cf.sigOf f, p.2.entry, p.2.ret, q.1, q.2⟩)
    | none => hcNone tab p.1

theorem hcFind_none {tab : List HcEnt} {t : ℕ} (h : hcNone tab t = true) : hcFind tab t = none := by
  unfold hcFind
  rw [List.find?_eq_none]
  intro e he
  have := List.all_eq_true.mp h e he
  simpa using this

theorem hcFind_some {tab : List HcEnt} {t : ℕ} {e : HcEnt} (h : hcFind tab t = some e) : e ∈ tab ∧ e.entry = t :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem hcFind_get {tab : List HcEnt} {t : ℕ} {sigs : Trie Mode.Sig}
    (h : (tab.all fun e ↦ (sigs.get e.entry).isNone) = true) {G : Mode.Sig} (hG : sigs.get t = some G) :
    hcFind tab t = none := by
  cases hf : hcFind tab t with
  | none => rfl
  | some e =>
    obtain ⟨he, het⟩ := hcFind_some hf
    have := List.all_eq_true.mp h e he
    rw [het, hG] at this
    cases this

theorem ctOf_none {img : MemoryImage κ} {tab : List HcEnt} {t : ℕ} (h : hcFind tab t = none) :
    ctOf img tab t = none := by
  simp [ctOf, h]

/-- **The table's contracts are the ones core data agreeing with it assumes**, before the semantic contracts. -/
theorem ctBase_of_ctB {img : MemoryImage κ} {tab : List HcEnt} {K : Mode.Cert} {Cf : CFun} (h : ctB tab K Cf = true) :
    ctOf img tab K.F.entry =
        (bif Cf.hc then some (heapCtr img Cf.H.sig K.F.sig Cf.fn.params.length (retN Cf.fn.body)) else none) ∧
      ∀ t G f, K.E.sigs.get t = some G → getF Cf.X.ents t = some f → ctOf img tab t = hcAt img Cf G f := by
  unfold ctB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun t G f hG hf ↦ ?_⟩
  · cases hc : Cf.hc
    · rw [hc, Bool.cond_false] at h1
      rw [Bool.cond_false]
      exact ctOf_none (hcFind_none h1)
    · rw [hc, Bool.cond_true, decide_eq_true_iff] at h1
      simp only [ctOf, h1, Option.map_some]
      rfl
  · cases hs : Cf.hcs.isEmpty
    · rw [hs, Bool.cond_false, List.all_eq_true] at h2
      have hp := h2 (t, G) (Trie.mem_entries hG)
      simp only [hf, Option.bind_some] at hp
      cases hq : Cf.hcs.lookup f with
      | none =>
        rw [hq] at hp
        rw [ctOf_none (hcFind_none hp)]
        simp [hcAt, hq]
      | some q =>
        rw [hq, Option.map_some, decide_eq_true_iff] at hp
        simp only [ctOf, hp, Option.map_some, hcAt, hq]
        rfl
    · rw [hs, Bool.cond_true] at h2
      rw [ctOf_none (hcFind_get h2 hG)]
      simp [hcAt, List.isEmpty_iff.mp hs]

/-! ## The semantic contracts -/

/-- **The contracts of the program**: the table's (`ctOf`), with, at the entry of core data of `T`, its semantic
contract (`CFun.sm` at its own index), if any, over its mode signature in the environment `E0`. -/
noncomputable def ctOfS (img : MemoryImage κ) (tab : List HcEnt) (E0 : Mode.Env) (T : List CFun) : Mode.Cts := fun t ↦
  match T.find? fun C ↦ C.frame.entry == t with
  | some C => semCt img E0 C.frame.sig (C.sm C.fn.id) C.frame.tsig (ctOf img tab t)
  | none => ctOf img tab t

/-- **Core data `Cf` of `K` among the program's core data `T`**: it is the one at its entry, of `K`'s mode signature,
`K`'s jump table `E0`'s; and each callee its context names by entry is the function of the core data of `T` there, of
the signature `K`'s environment holds, with the semantic contract and the tokens `Cf` assumes of it. -/
structure CtLink (E0 : Mode.Env) (T : List CFun) (K : Mode.Cert) (Cf : CFun) : Prop where
  own : T.find? (fun C ↦ C.frame.entry == K.F.entry) = some Cf
  fsig : Cf.frame.sig = K.F.sig
  jt : K.E.jtLo = E0.jtLo ∧ K.E.jtHi = E0.jtHi
  callee : ∀ t G f, K.E.sigs.get t = some G → getF Cf.X.ents t = some f →
    ∃ C, T.find? (fun C ↦ C.frame.entry == t) = some C ∧ C.frame.sig = G ∧ C.fn.id = f ∧ C.sm f = Cf.sm f ∧
      C.frame.tsig = Cf.frame.tsigAt t

/-- A contract with a semantic contract reads only the environment's jump table bounds. -/
theorem semCt_env {img : MemoryImage κ} {E E' : Mode.Env} (h3 : E.jtLo = E'.jtLo) (h4 : E.jtHi = E'.jtHi)
    (G : Mode.Sig) (S : Option SemC) (T : TSig) (base : Option Mode.Ctr) :
    semCt img E G S T base = semCt img E' G S T base := by
  unfold semCt semCtr
  simp only [Mode.entryAbs_congr h3 h4 G]

/-- **The program's contracts are the ones core data assumes**: agreeing with the table (`ctB`), among the program's
core data (`CtLink`). -/
theorem ctOk_of {img : MemoryImage κ} {tab : List HcEnt} {E0 : Mode.Env} {T : List CFun} {K : Mode.Cert} {Cf : CFun}
    (hb : ctB tab K Cf = true) (hl : CtLink E0 T K Cf) : CtOk img (ctOfS img tab E0 T) K Cf := by
  obtain ⟨hb1, hb2⟩ := ctBase_of_ctB (img := img) hb
  refine ⟨?_, fun t G f hG hf ↦ ?_⟩
  · simp only [ctOfS, hl.own]
    rw [hl.fsig, hb1, semCt_env hl.jt.1 hl.jt.2]
  · obtain ⟨C, hC, hCs, hCf, hCm, hCt⟩ := hl.callee t G f hG hf
    simp only [ctOfS, hC]
    rw [hCs, hCf, hCm, hCt, hb2 t G f hG hf, semCt_env hl.jt.1 hl.jt.2]

/-- **The core data at an entry**, when no two of `T` share one. -/
theorem find_entry {T : List CFun} (hn : (T.map (·.frame.entry)).Nodup) {Cf : CFun} (hT : Cf ∈ T) :
    T.find? (fun C ↦ C.frame.entry == Cf.frame.entry) = some Cf := by
  induction T with
  | nil => cases hT
  | cons C T ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons]
    rcases List.mem_cons.mp hT with rfl | hT
    · simp
    · have hne : (C.frame.entry == Cf.frame.entry) = false := by
        rw [beq_eq_false_iff_ne]
        exact fun h ↦ hn.1 (h ▸ List.mem_map_of_mem hT)
      rw [hne]
      exact ih hn.2 hT

end

end LeanVM.Guest.CoreMode
