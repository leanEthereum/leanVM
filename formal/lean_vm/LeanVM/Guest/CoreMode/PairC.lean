/-
  LeanVM.Guest.CoreMode.PairC

  The pairing by positions over the heap check with calls: `PairHeap`'s facts with `WrittenC` and
  `ReadsOkC`, and the pairing at a call.
-/

module

public import LeanVM.Guest.CoreMode.PairSpec
public import LeanVM.Guest.CoreMode.HeapCSig
import LeanVM.Guest.CoreMode.PairHeap
import LeanVM.Guest.Bridge.Track

/-!
# The pairing over `WrittenC`

The pairing's steps (`PairSpec`) for a path whose events' needs are written before them in the sense
of the check with calls (`ReadsOkC`), the written cells `WrittenC` (a call's callee guarantees count): atoms
that are no stores add only what is written already (`written_extendC`, `atoms_writtenC`), a `DEREF` at an
offset of the oracle reads a cell written before it (`pair_readC`), a fall-through's next split
(`pair_fallC`), the return (`pair_retC`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Bridge
open LeanVM.Guest.Exec (natSeq natSeq_eq)
open LeanVM.Guest.Check (getF)

public section

variable {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {ws0 : List E}

theorem writtenC_append {a b : List Ev} {x : K} (h : WrittenC sigOf H rd σ ws0 (a ++ b) x) :
    WrittenC sigOf H rd σ ws0 a x ∨ ∃ e ∈ b, EvW sigOf H rd σ e x := by
  rcases h with h | ⟨e, he, hw⟩
  · exact Or.inl (Or.inl h)
  · rcases List.mem_append.mp he with he | he
    · exact Or.inl (Or.inr ⟨e, he, hw⟩)
    · exact Or.inr ⟨e, he, hw⟩

/-- **Atoms that are no stores add nothing to `WrittenC`** on a path whose needs are written before
them, but those among `fs`. -/
theorem written_extendC {fs : List Atom} : ∀ {as : List Atom} {pre rest : List Ev},
    ReadsAt sigOf H rd σ ws0 pre (as.map Ev.atom ++ rest) → (∀ a ∈ as, a ∉ fs → stopS H.readT a = false) →
      ∀ {x : K}, WrittenC sigOf H rd σ ws0 (pre ++ as.map Ev.atom) x → WrittenC sigOf H rd σ ws0 pre x ∨
        ∃ a ∈ fs, H.kindOk a = true ∧ Writes σ a x
  | [], pre, _, _, _, x, hx => Or.inl (by simpa using hx)
  | a :: as, pre, rest, hrw, hq, x, hx => by
    have hrw' : ReadsAt sigOf H rd σ ws0 (pre ++ [Ev.atom a]) (as.map Ev.atom ++ rest) :=
      ReadsAt.shift (X := [Ev.atom a]) hrw fun e he ↦ by rw [List.mem_singleton.mp he]; trivial
    have hx' : WrittenC sigOf H rd σ ws0 ((pre ++ [Ev.atom a]) ++ as.map Ev.atom) x := by
      simpa [List.append_assoc] using hx
    rcases written_extendC hrw' (fun b hb hn ↦ hq b (List.mem_cons_of_mem _ hb) hn) hx' with h | h
    · rcases writtenC_append h with h | ⟨e, he, hw⟩
      · exact Or.inl h
      · rw [List.mem_singleton] at he
        subst he
        by_cases hf : a ∈ fs
        · exact Or.inr ⟨a, hf, hw⟩
        · exact Or.inl (ReadsAt.head (es := as.map Ev.atom ++ rest) hrw hw.1
            x (reads_of_writes (hq a List.mem_cons_self hf) hw.2))
    · exact Or.inr h

/-- The atoms `as ++ bs` before a position stop no read but `as`' flow atoms. -/
theorem stop_of_flow {as bs : List Atom} (hq : ∀ a ∈ as, flowAtom a = false → stopS H.readT a = false)
    (hbs : ∀ a ∈ bs, stopS H.readT a = false) : ∀ a ∈ as ++ bs, a ∉ as.filter flowAtom → stopS H.readT a = false := by
  intro a ha hn
  rcases List.mem_append.mp ha with ha | ha
  · cases hfa : flowAtom a
    · exact hq a ha hfa
    · exact absurd (List.mem_filter.mpr ⟨ha, hfa⟩) hn
  · exact hbs a ha

/-- **The atoms `as ++ bs` add to `WrittenC` only what `as`' flow atoms of the certificate's kind write**
(`written_extendC`). -/
theorem written_flowK {as bs : List Atom} {pre rest : List Ev}
    (hrw : ReadsAt sigOf H rd σ ws0 pre ((as ++ bs).map Ev.atom ++ rest))
    (hq : ∀ a ∈ as, flowAtom a = false → stopS H.readT a = false) (hbs : ∀ a ∈ bs, stopS H.readT a = false)
    {x : K} (hx : WrittenC sigOf H rd σ ws0 (pre ++ (as ++ bs).map Ev.atom) x) :
    WrittenC sigOf H rd σ ws0 pre x ∨
      ∃ a ∈ as, flowAtom a = true ∧ H.kindOk a = true ∧ Ev.atom a ∈ (as ++ bs).map Ev.atom ∧ Writes σ a x := by
  rcases written_extendC (fs := as.filter flowAtom) hrw (stop_of_flow hq hbs) hx with h | ⟨a, ha, hk, hwa⟩
  · exact Or.inl h
  · rw [List.mem_filter] at ha
    exact Or.inr ⟨a, ha.1, ha.2, hk, by simp [ha.1], hwa⟩

/-- A flow atom is a hint, no atom of the token pass. -/
theorem kindOk_flow (htok : H.tok = true) {a : Atom} (hfa : flowAtom a = true) : H.kindOk a = false := by
  cases a with
  | hint h => simp [HCert.kindOk, kindB, htok]
  | _ => simp [flowAtom] at hfa

/-- **The atoms `as ++ bs` add nothing to the token pass's `WrittenC`** (`written_flowK`, its flow atoms hints). -/
theorem written_flowT {as bs : List Atom} {pre rest : List Ev} (htok : H.tok = true)
    (hrw : ReadsAt sigOf H rd σ ws0 pre ((as ++ bs).map Ev.atom ++ rest))
    (hq : ∀ a ∈ as, flowAtom a = false → stopS H.readT a = false) (hbs : ∀ a ∈ bs, stopS H.readT a = false)
    {x : K} (hx : WrittenC sigOf H rd σ ws0 (pre ++ (as ++ bs).map Ev.atom) x) : WrittenC sigOf H rd σ ws0 pre x := by
  rcases written_flowK hrw hq hbs hx with h | ⟨a, -, hf, hk, -⟩
  · exact h
  · rw [kindOk_flow htok hf] at hk
    cases hk

/-- **The events `evs` after `pre` add nothing to the token pass's `WrittenC`**, in any pass reading as `H` does
(`HCert.readT`) whose needs before the events `es` are written. -/
abbrev TokQuiet (H : HCert) (rd : Reader) (σ : Val) (ws0 : List E) (pre es evs : List Ev) : Prop :=
  ∀ (sigOf' : FnId → HSig) (H' : HCert), H'.tok = true → H'.readT = H.readT → ReadsAt sigOf' H' rd σ ws0 pre es →
    ∀ x, WrittenC sigOf' H' rd σ ws0 (pre ++ evs) x → WrittenC sigOf' H' rd σ ws0 pre x

/-- **A pairing's hints' atoms and reads are quiet to the token pass** (`written_flowT`). -/
theorem tokQuiet_atoms {as bs : List Atom} {pre rest : List Ev}
    (hq : ∀ a ∈ as, flowAtom a = false → stopS H.readT a = false) (hbs : ∀ a ∈ bs, stopS H.readT a = false) :
    TokQuiet H rd σ ws0 pre ((as ++ bs).map Ev.atom ++ rest) ((as ++ bs).map Ev.atom) := by
  intro sigOf' H' htok hrT hrw x hx
  rw [← hrT] at hq hbs
  exact written_flowT htok hrw hq hbs hx

/-- **The atoms `as ++ bs` add to `WrittenC` only what `as`' flow atoms write** (`written_extendC`). -/
theorem written_flowC {as bs : List Atom} {pre rest : List Ev}
    (hrw : ReadsAt sigOf H rd σ ws0 pre ((as ++ bs).map Ev.atom ++ rest))
    (hq : ∀ a ∈ as, flowAtom a = false → stopS H.readT a = false) (hbs : ∀ a ∈ bs, stopS H.readT a = false)
    {x : K} (hx : WrittenC sigOf H rd σ ws0 (pre ++ (as ++ bs).map Ev.atom) x) :
    WrittenC sigOf H rd σ ws0 pre x ∨ ∃ a ∈ as, flowAtom a = true ∧ Ev.atom a ∈ (as ++ bs).map Ev.atom ∧ Writes σ a x :=
  (written_flowK hrw hq hbs hx).imp_right fun ⟨a, ha, hf, _, hm, hw⟩ ↦ ⟨a, ha, hf, hm, hw⟩

/-- **Atoms on the path add to `WrittenC` only what those among `fs` write.** -/
theorem atoms_writtenC {fs as : List Atom} {ss : List Stmt} {pre es : List Ev} {vs : List V}
    (hp : walk σ (as.map Stmt.atom ++ ss) = .ret es vs) (hrw : ReadsAt sigOf H rd σ ws0 pre es)
    (hq : ∀ a ∈ as, a ∉ fs → stopS H.readT a = false) :
    ∃ es', walk σ ss = .ret es' vs ∧ es = as.map Ev.atom ++ es' ∧
      ∀ x, WrittenC sigOf H rd σ ws0 (pre ++ as.map Ev.atom) x → WrittenC sigOf H rd σ ws0 pre x ∨
        ∃ a ∈ fs, H.kindOk a = true ∧ Writes σ a x := by
  obtain ⟨es', hes', rfl⟩ := walk_atoms_ret hp
  exact ⟨es', hes', rfl, fun x hx ↦ written_extendC (rest := es') (by simpa [List.append_assoc] using hrw) hq hx⟩

/-- **At an offset of the oracle, the heap cell its `DEREF` reads is written**, over `WrittenC`. -/
theorem pair_readC {X : AlignCtx} {O S OT ST : Exec.Trie Unit} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)}
    {pa : ℕ → Option (List Stmt)} (hok : PairSpec X H O S OT ST body code d pa) {i : ℕ} {pos : List Stmt}
    (hat : pa i = some pos) {o1 o2 o3 : ℕ}
    (hins : code[i]? = some (.deref o1 o2 o3 .cell)) (hO : hasP O i = true) (hjt : jtd X o1 o2 o3 = false)
    {pre es : List Ev} {vs : List V} (hp : walk σ pos = .ret es vs)
    (hrw : ReadsAt sigOf H rd σ ws0 pre es) :
    ∃ (as : List Atom) (dv pv : V) (off : ℕ),
      List.Forall₂ (Pairs X) (as.filter flowAtom) (((d.2.2.lookup (X.entry + i)).getD []).filter isaFlowHint) ∧
      cellsAt X o1 o2 o3 dv pv off = true ∧ (H.readWit dv pv off).isSome ∧ Ev.atom (.load dv pv off) ∈ es ∧
      H.isTv dv = hasP OT i ∧ (H.kindOk (.load dv pv off) = true → WrittenC sigOf H rd σ ws0 pre (cellAt σ pv off) ∨
        ∃ a ∈ as, flowAtom a = true ∧ H.kindOk a = true ∧ Ev.atom a ∈ es ∧ Writes σ a (cellAt σ pv off)) := by
  obtain ⟨ins, as, p, hins', hpos, hq, hpairs, hcase⟩ := hok.step hat
  rw [hins] at hins'
  cases hins'
  rcases hcase with ⟨-, ⟨o1', o2', o3', bs, dv, pv, off, cs, pos', heq, hz, hb, -, hcell, -, hO', -, hOT, -⟩ |
    ⟨-, -, -, -, hO'⟩⟩ | ⟨oc, od, of, heq, -⟩
  · simp only [OffsetInstruction.deref.injEq] at heq
    obtain ⟨rfl, rfl, rfl, -⟩ := heq
    have hrd : (H.readWit dv pv off).isSome = true := by rw [← hO', hO]
    rw [hpos, hz, ← List.append_assoc, ← List.map_append] at hp
    obtain ⟨es1, hes1, rfl⟩ := walk_atoms_ret hp
    rw [walk_atom_cons] at hes1
    obtain ⟨es2, -, rfl⟩ := pre_eq_ret hes1
    refine ⟨as, dv, pv, off, hpairs, hcell, hrd, by simp, by rw [hOT, hrd, Bool.true_and], fun hk ↦ ?_⟩
    have hR : Reads H σ (.load dv pv off) (cellAt σ pv off) := ⟨hrd, rfl⟩
    have hw := hrw ((as ++ bs).map Ev.atom) (.atom (.load dv pv off)) es2 (by simp) (evM_atoms _) hk _ hR
    exact (written_flowK (rest := Ev.atom (.load dv pv off) :: es2) (by simpa [List.append_assoc] using hrw) hq hb
      hw).imp_right fun ⟨a, ha, hf, hk, hm, hwa⟩ ↦ ⟨a, ha, hf, hk, List.mem_append_left _ hm, hwa⟩
  · rcases hO' with hO' | ⟨o1', o2', o3', heq, hj⟩
    · simp [hO] at hO'
    · simp only [OffsetInstruction.deref.injEq] at heq
      obtain ⟨rfl, rfl, rfl, -⟩ := heq
      simp [hjt] at hj
  · cases heq

/-- **At an offset of the token oracle, its `DEREF` reads the cell of a `load` of a token value**, written before it
or by a flow atom of the certificate's kind (`pair_readC`; the jump table's reads load no token). -/
theorem pair_readT {X : AlignCtx} {O S OT ST : Exec.Trie Unit} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)}
    {pa : ℕ → Option (List Stmt)} (hok : PairSpec X H O S OT ST body code d pa) {i : ℕ} {pos : List Stmt}
    (hat : pa i = some pos) {o1 o2 o3 : ℕ} (hins : code[i]? = some (.deref o1 o2 o3 .cell)) (hOT : hasP OT i = true)
    {pre es : List Ev} {vs : List V} (hp : walk σ pos = .ret es vs) (hrw : ReadsAt sigOf H rd σ ws0 pre es) :
    ∃ (as : List Atom) (dv pv : V) (off : ℕ), cellsAt X o1 o2 o3 dv pv off = true ∧ Ev.atom (.load dv pv off) ∈ es ∧
      H.isTv dv = true ∧ (H.kindOk (.load dv pv off) = true → WrittenC sigOf H rd σ ws0 pre (cellAt σ pv off) ∨
        ∃ a ∈ as, flowAtom a = true ∧ H.kindOk a = true ∧ Ev.atom a ∈ es ∧ Writes σ a (cellAt σ pv off)) := by
  obtain ⟨ins, as, p, hins', hpos, hq, -, hcase⟩ := hok.step hat
  rw [hins] at hins'
  cases hins'
  rcases hcase with ⟨-, ⟨o1', o2', o3', bs, dv, pv, off, cs, pos', heq, hz, hb, -, hcell, -, -, -, hOT', -⟩ |
    ⟨-, -, hOT', -, -⟩⟩ | ⟨oc, od, of, heq, -⟩
  · simp only [OffsetInstruction.deref.injEq] at heq
    obtain ⟨rfl, rfl, rfl, -⟩ := heq
    rw [hOT, eq_comm, Bool.and_eq_true] at hOT'
    obtain ⟨hrd, htv⟩ := hOT'
    rw [hpos, hz, ← List.append_assoc, ← List.map_append] at hp
    obtain ⟨es1, hes1, rfl⟩ := walk_atoms_ret hp
    rw [walk_atom_cons] at hes1
    obtain ⟨es2, -, rfl⟩ := pre_eq_ret hes1
    refine ⟨as, dv, pv, off, hcell, by simp, htv, fun hk ↦ ?_⟩
    have hR : Reads H σ (.load dv pv off) (cellAt σ pv off) := ⟨hrd, rfl⟩
    have hw := hrw ((as ++ bs).map Ev.atom) (.atom (.load dv pv off)) es2 (by simp) (evM_atoms _) hk _ hR
    exact (written_flowK (rest := Ev.atom (.load dv pv off) :: es2) (by simpa [List.append_assoc] using hrw) hq hb
      hw).imp_right fun ⟨a, ha, hf, hk, hm, hwa⟩ ↦ ⟨a, ha, hf, hk, List.mem_append_left _ hm, hwa⟩
  · rw [hOT] at hOT'; cases hOT'
  · cases heq

/-- **Past an instruction other than a jump**, over `WrittenC`. -/
theorem pair_fallC {X : AlignCtx} {O S OT ST : Exec.Trie Unit} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)}
    {pa : ℕ → Option (List Stmt)} (hok : PairSpec X H O S OT ST body code d pa) {i : ℕ} {pos : List Stmt}
    (hat : pa i = some pos)
    (hnj : ∀ oc od of, code[i]? ≠ some (.jump oc od of)) :
    ∃ pos', pa (i + 1) = some pos' ∧ ∃ as : List Atom,
      List.Forall₂ (Pairs X) (as.filter flowAtom) (((d.2.2.lookup (X.entry + i)).getD []).filter isaFlowHint) ∧
      ∀ {σ : Val} {pre es : List Ev} {vs : List V}, walk σ pos = .ret es vs →
        ReadsAt sigOf H rd σ ws0 pre es →
        ∃ evs es', es = evs ++ es' ∧ walk σ pos' = .ret es' vs ∧ (∀ e ∈ evs, Quiet e) ∧
          ∀ x, WrittenC sigOf H rd σ ws0 (pre ++ evs) x →
          WrittenC sigOf H rd σ ws0 pre x ∨
            (∃ a ∈ as, flowAtom a = true ∧ H.kindOk a = true ∧ Ev.atom a ∈ evs ∧ Writes σ a x) ∨
          ∃ (o1 o2 o3 : ℕ) (dv pv : V) (off : ℕ), code[i]? = some (.deref o1 o2 o3 .cell) ∧
            hasP S i = !H.isTv dv ∧ hasP ST i = H.isTv dv ∧ cellsAt X o1 o2 o3 dv pv off = true ∧
            H.kindOk (.load dv pv off) = true ∧ Ev.atom (.load dv pv off) ∈ evs ∧ x = cellAt σ pv off := by
  obtain ⟨ins, as, p, hins, hpos, hq, hpairs, hcase⟩ := hok.step hat
  rcases hcase with ⟨-, hc⟩ | ⟨oc, od, of, rfl, -⟩
  swap
  · exact absurd hins (hnj oc od of)
  have hfs : ∀ a ∈ as, a ∉ as.filter flowAtom → stopS H.readT a = false := fun a ha hn ↦ by
    cases hfa : flowAtom a
    · exact hq a ha hfa
    · exact absurd (List.mem_filter.mpr ⟨ha, hfa⟩) hn
  have hflow : ∀ {σ : Val} {x : K} {evs : List Ev}, (∀ a ∈ as, Ev.atom a ∈ evs) →
      (∃ a ∈ as.filter flowAtom, H.kindOk a = true ∧ Writes σ a x) →
        ∃ a ∈ as, flowAtom a = true ∧ H.kindOk a = true ∧ Ev.atom a ∈ evs ∧ Writes σ a x :=
    fun hin ⟨a, ha, hk, hw⟩ ↦ by
      rw [List.mem_filter] at ha; exact ⟨a, ha.1, ha.2, hk, hin a ha.1, hw⟩
  rcases hc with ⟨o1, o2, o3, bs, dv, pv, off, cs, pos', rfl, hz, hb, hcs, hcell, hat', -, hS, -, hST⟩ | ⟨hat', -⟩
  · refine ⟨pos', hat', as, hpairs, fun {σ pre es vs} hp hrw ↦ ?_⟩
    have hp' : walk σ ((as ++ bs ++ .load dv pv off :: cs).map Stmt.atom ++ pos') = .ret es vs := by
      rw [← hp, hpos, hz]; simp [List.append_assoc]
    by_cases hr : (H.readWit dv pv off).isSome
    · obtain ⟨es', hes', rfl, hW⟩ := atoms_writtenC (fs := as.filter flowAtom) hp' hrw (fun a ha hn ↦ by
        simp only [List.mem_append, List.mem_cons] at ha
        rcases ha with (ha | ha) | rfl | ha
        · exact hfs a ha hn
        · exact hb a ha
        · simp only [HCert.readWit] at hr
          simp [stopS, flowAtom, isLoad, isRead, hr]
        · exact stopS_of_stopL (hcs a ha))
      refine ⟨(as ++ bs ++ .load dv pv off :: cs).map Ev.atom, es', rfl, hes', quiet_atoms _, fun x hx ↦ ?_⟩
      rcases hW x hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hflow (fun a ha ↦ by simp [ha]) h))
    · obtain ⟨es', hes', rfl, hW⟩ := atoms_writtenC (fs := as.filter flowAtom ++ [.load dv pv off]) hp' hrw
        (fun a ha hn ↦ by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hn
          rcases ha with (ha | ha) | ha | ha
          · exact hfs a ha hn.1
          · exact hb a ha
          · exact absurd ha hn.2
          · exact stopS_of_stopL (hcs a ha))
      refine ⟨(as ++ bs ++ .load dv pv off :: cs).map Ev.atom, es', rfl, hes', quiet_atoms _, fun x hx ↦ ?_⟩
      rcases hW x hx with h | ⟨a, ha, hka, hwa⟩
      · exact Or.inl h
      · rcases List.mem_append.mp ha with ha | ha
        · exact Or.inr (Or.inl (hflow (fun a ha ↦ by simp [ha]) ⟨a, ha, hka, hwa⟩))
        · rw [List.mem_singleton] at ha
          subst ha
          exact Or.inr (Or.inr ⟨o1, o2, o3, dv, pv, off, hins, by simpa [hr] using hS, by simpa [hr] using hST, hcell,
            hka, by simp, hwa⟩)
  · refine ⟨p, hat', as, hpairs, fun {σ pre es vs} hp hrw ↦ ?_⟩
    rw [hpos] at hp
    obtain ⟨es', hes', rfl, hW⟩ := atoms_writtenC (fs := as.filter flowAtom) hp hrw hfs
    refine ⟨as.map Ev.atom, es', rfl, hes', quiet_atoms _, fun x hx ↦ ?_⟩
    rcases hW x hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hflow (fun a ha ↦ by simp [ha]) h))

/-! ## Bodies of atoms, calls and one return -/

/-- **At a return jump** (`od = 0`, `of = 1`, never zero, not forward, cell `0` no constant pc) of
a body of atoms, calls and returns, the events past the position write nothing new but its flow
hints' atoms. -/
theorem pair_retC {X : AlignCtx} {O S OT ST : Exec.Trie Unit} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)}
    {pa : ℕ → Option (List Stmt)} (hok : PairSpec X H O S OT ST body code d pa) {i : ℕ} {pos : List Stmt}
    (hat : pa i = some pos) {oc : ℕ}
    (hci : code[i]? = some (.jump oc 0 1)) (hz : X.zeroAt oc = false) (hf : fwdJ X i oc 0 1 = false)
    (h0 : X.pcAt 0 = none) (hsf : X.selfAt 1 = false)
    {pre es : List Ev} {vs : List V} (hp : walk σ pos = .ret es vs) (hrw : ReadsAt sigOf H rd σ ws0 pre es) :
    ∃ as : List Atom, List.Forall₂ (Pairs X) (as.filter flowAtom) (((d.2.2.lookup (X.entry + i)).getD []).filter isaFlowHint) ∧
      (∀ e ∈ es, Quiet e) ∧ ∀ x, WrittenC sigOf H rd σ ws0 (pre ++ es) x → WrittenC sigOf H rd σ ws0 pre x ∨
        ∃ a ∈ as, flowAtom a = true ∧ Ev.atom a ∈ es ∧ Writes σ a x := by
  obtain ⟨as, bs, s, rest, hpos, hq, hbs, hpairs, -, hh⟩ := hok.head hat hci hz hf
  obtain ⟨vs', rfl⟩ : ∃ vs', s = .ret vs' := by
    cases s with
    | ret vs' => exact ⟨vs', rfl⟩
    | atom a => exact hh.elim
    | ite c zb nb => exact absurd hh.2.1 (by simp [hsf])
    | match_ x arms => exact absurd hh.2.1 (by simp [hsf])
    | call f args rets =>
      obtain ⟨-, s, t, o, -, ht, -⟩ := hh
      simp [h0] at ht
    | callIf c f args =>
      obtain ⟨-, t, ht, -⟩ := hh
      simp [h0] at ht
    | dispatch x fs args rets => exact absurd rfl hh.2.1
  refine ⟨as, hpairs, ?_⟩
  rw [hpos] at hp
  obtain ⟨es', hes', rfl⟩ := walk_atoms_ret hp
  rw [Bridge.walk_ret_cons] at hes'
  simp only [Out.ret.injEq] at hes'
  obtain ⟨rfl, -⟩ := hes'
  obtain ⟨-, -, -, hW⟩ := atoms_writtenC (fs := as.filter flowAtom) (ss := .ret vs' :: rest) (pre := pre)
    (es := (as ++ bs).map Ev.atom ++ []) (vs := vs) hp hrw (stop_of_flow hq hbs)
  refine ⟨quiet_app (quiet_atoms _) quiet_nil, fun x hx ↦ ?_⟩
  rcases hW x (by simpa using hx) with h | ⟨a, ha, -, hwa⟩
  · exact Or.inl h
  · rw [List.mem_filter] at ha
    exact Or.inr ⟨a, ha.1, ha.2, by simp [ha.1], hwa⟩

/-- **At a return jump, the token pass**: the events past the position add no cell (`pair_retC`, its flow atoms
hints). -/
theorem pair_retT {X : AlignCtx} {O S OT ST : Exec.Trie Unit} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)}
    {pa : ℕ → Option (List Stmt)} (hok : PairSpec X H O S OT ST body code d pa) (htok : H.tok = true) {i : ℕ}
    {pos : List Stmt} (hat : pa i = some pos) {oc : ℕ}
    (hci : code[i]? = some (.jump oc 0 1)) (hz : X.zeroAt oc = false) (hf : fwdJ X i oc 0 1 = false)
    (h0 : X.pcAt 0 = none) (hsf : X.selfAt 1 = false)
    {pre es : List Ev} {vs : List V} (hp : walk σ pos = .ret es vs) (hrw : ReadsAt sigOf H rd σ ws0 pre es) :
    ∀ x, WrittenC sigOf H rd σ ws0 (pre ++ es) x → WrittenC sigOf H rd σ ws0 pre x := by
  obtain ⟨as, bs, s, rest, hpos, hq, hbs, -, -, hh⟩ := hok.head hat hci hz hf
  obtain ⟨vs', rfl⟩ : ∃ vs', s = .ret vs' := by
    cases s with
    | ret vs' => exact ⟨vs', rfl⟩
    | atom a => exact hh.elim
    | ite c zb nb => exact absurd hh.2.1 (by simp [hsf])
    | match_ x arms => exact absurd hh.2.1 (by simp [hsf])
    | call f args rets =>
      obtain ⟨-, s, t, o, -, ht, -⟩ := hh
      simp [h0] at ht
    | callIf c f args =>
      obtain ⟨-, t, ht, -⟩ := hh
      simp [h0] at ht
    | dispatch x fs args rets => exact absurd rfl hh.2.1
  rw [hpos] at hp
  obtain ⟨es', hes', rfl⟩ := walk_atoms_ret hp
  rw [Bridge.walk_ret_cons] at hes'
  simp only [Out.ret.injEq] at hes'
  obtain ⟨rfl, -⟩ := hes'
  intro x hx
  exact written_flowT (rest := []) htok (by simpa using hrw) hq hbs (by simpa using hx)

end

end LeanVM.Guest.CoreMode
