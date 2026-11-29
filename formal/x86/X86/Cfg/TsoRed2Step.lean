module

public import X86.Cfg.TsoRed2

/-!
# The reduction, an in-step thread's step

A thread that does not lag (no entry in the replay) sees on TSO exactly what its disciplined SC view holds
(`Coupled2.inStep_view`): its buffer is all its own bytes, already in SC memory, and its `ro` and `shared` bytes are
memory's. So by `frame_outcome` its TSO step on its full view has only the outcomes of its SC step with the rest of
its view added back (`Coupled2.inStep_step`), and the same holds for a locked step on memory with its buffer empty
(`Coupled2.locked_step`).
-/

namespace X86.Conc

open Std

@[expose] public section

/-- An entry of an owned prefix is owned. -/
theorem ownedEntry_of_mem_ownedPrefix {g : Ghost} {i : Nat} {b : List Entry} {e : Entry}
    (h : e ∈ ownedPrefix g i b) : OwnedEntry g i e :=
  @of_decide_eq_true _ (Classical.propDecidable _) (List.all_eq_true.mp List.all_takeWhile e h)

/-- A byte no entry stores is not buffered. -/
theorem bufGet_eq_none {b : List Entry} {p : BitVec 64} (h : ∀ e ∈ b, p ∉ e.bytes) : bufGet b p = none := by
  induction b with
  | nil => rfl
  | cons e es ih =>
    simp only [bufGet, ih fun e' he' ↦ h e' (List.mem_cons_of_mem _ he'), Option.none_or]
    exact ExtHashMap.getElem?_eq_none (h e (by simp))

variable [Host]

/-- A thread with no replayed entry has only its owned prefix buffered. -/
theorem Coupled2.ownedPrefix_eq {O : Oracle} {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled2 O τ x l y) {j : Nat} (hj : lagOf j l = []) : ownedPrefix x.2 j (τ.buf j) = τ.buf j := by
  have h := hc.buf j
  rw [hj, List.append_nil] at h
  exact h.symm

/-- **A thread that does not lag sees on TSO what its disciplined SC view holds.** -/
theorem Coupled2.inStep_view {O : Oracle} {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled2 O τ x l y) {j : Nat} (hj : lagOf j l = []) (t : Thread) :
    ∀ p, accOf x.2 j t p → x.1.mem[p]? = (τ.view j)[p]? := by
  intro p hp
  have hb := hc.ownedPrefix_eq hj
  have hn : x.2.own p ≠ .thread j → bufGet (τ.buf j) p = none := fun hne ↦
    bufGet_eq_none fun e he hp' ↦ hne (ownedEntry_of_mem_ownedPrefix (hb ▸ he) p hp')
  rw [hc.mem p, TState.view, getElem?_bufMem]
  rcases hp with ho | ho | ⟨ho, _⟩
  · rw [ho]
    simp only [hb]
  · rw [ho, hn (by rw [ho]; exact Owner.noConfusion)]
  · rw [ho, hn (by rw [ho]; exact Owner.noConfusion)]

/-- **An in-step thread's TSO step has only its SC step's outcomes**, with the rest of its view added back. -/
theorem Coupled2.inStep_step (hF : KrakenFrame) {O : Oracle} {τ : TState} {x y : CState × Ghost}
    {l : List (Nat × Entry)} (hc : Coupled2 O τ x l y) {j : Nat} (hj : lagOf j l = []) {t : Thread}
    {P : MachineState → Prop} (h : step1 Host.exe (t.view (restrictTo x.1.mem (accOf x.2 j t))) P) :
    step1 Host.exe (t.view (τ.view j)) fun s' ↦ ∃ s0, Outcome (t.view (restrictTo x.1.mem (accOf x.2 j t))) s0 ∧
      P s0 ∧ s0.pc = s'.pc ∧ { s'.data with dmem := s0.data.dmem } = s0.data ∧
      Combines s0.data.dmem (restrictTo (τ.view j) fun p ↦ ¬ accOf x.2 j t p) s'.data.dmem :=
  frame_outcome hF (combines_restrict (hc.inStep_view hj t)) h

/-- With its buffer empty a thread sees memory, and its locked step on memory has only its SC step's outcomes. -/
theorem Coupled2.locked_step (hF : KrakenFrame) {O : Oracle} {τ : TState} {x y : CState × Ghost}
    {l : List (Nat × Entry)} (hc : Coupled2 O τ x l y) {j : Nat} (hj : τ.buf j = []) {t : Thread}
    {P : MachineState → Prop} (h : step1 Host.exe (t.view (restrictTo x.1.mem (accOf x.2 j t))) P) :
    step1 Host.exe (t.view τ.c.mem) fun s' ↦ ∃ s0, Outcome (t.view (restrictTo x.1.mem (accOf x.2 j t))) s0 ∧
      P s0 ∧ s0.pc = s'.pc ∧ { s'.data with dmem := s0.data.dmem } = s0.data ∧
      Combines s0.data.dmem (restrictTo τ.c.mem fun p ↦ ¬ accOf x.2 j t p) s'.data.dmem := by
  have hl : lagOf j l = [] := by
    have h := hc.buf j
    rw [hj] at h
    exact (List.append_eq_nil_iff.mp h.symm).2
  have hv : τ.view j = τ.c.mem := by rw [TState.view, hj]; rfl
  have := hc.inStep_step hF hl h
  rw [hv] at this
  exact this


/-- `written` at `p` depends only on the memories at `p`. -/
theorem written_congr {t : Thread} {V D V' D' : DataMem} {p : BitVec 64} (hV : V[p]? = V'[p]?)
    (hD : D[p]? = D'[p]?) : written t V D p = written t V' D' p := by
  simp only [written, hV, hD]

/-- A byte not written stays not written where the memories agree. -/
theorem written_false {t : Thread} {V D V' D' : DataMem} {p : BitVec 64} (h : written t V D p = false)
    (h' : D'[p]? = V'[p]?) : written t V' D' p = false := by
  simp only [written, Bool.or_eq_false_iff, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h ⊢
  exact ⟨h.1, h'⟩

/-- **The entry of a step on a larger memory is its entry on the smaller one**, when it writes only bytes of the
smaller one (`KrakenStores`). -/
theorem entryOf_frame {t : Thread} {d F D d0 D0 : DataMem} (hc : Combines d F D) (hc0 : Combines d0 F D0)
    (hw : ∀ p, written t d d0 p = true → p ∈ d) : entryOf t D D0 = entryOf t d d0 := by
  have hb : D0.filter (fun p _ ↦ written t D D0 p) = d0.filter (fun p _ ↦ written t d d0 p) := by
    apply ExtHashMap.ext_getElem?
    intro p
    simp only [ExtHashMap.getElem?_filter']
    have e1 : D[p]? = d[p]?.or F[p]? := hc.2 p
    have e2 : D0[p]? = d0[p]?.or F[p]? := hc0.2 p
    cases hF : F[p]? with
    | none =>
      rw [hF, Option.or_none] at e1 e2
      rw [written_congr (t := t) e1 e2, e2]
    | some v =>
      rw [hF] at e1 e2
      have hn : ∀ m : DataMem, Disjoint m F → m[p]? = none := fun m hm ↦ by
        cases hm' : m[p]? with
        | none => rfl
        | some _ =>
          have := hm p (by change (m[p]?).isSome; rw [hm']; rfl)
          change F[p]? = none at this
          rw [hF] at this
          cases this
      have hd := hn d hc.1
      have hd0 := hn d0 hc0.1
      rw [hd, Option.none_or] at e1
      rw [hd0, Option.none_or] at e2
      have hwf : written t d d0 p = false := by
        cases hx : written t d d0 p with
        | false => rfl
        | true =>
          have := ExtHashMap.mem_iff_isSome_getElem?.mp (hw p hx)
          rw [hd] at this
          cases this
      rw [written_false hwf (by rw [e1, e2]), hd0, e2]
      rfl
  unfold entryOf
  simp only
  rw [hb]

end

end X86.Conc
