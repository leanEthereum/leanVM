module

public import X86.Cfg.Tac2
public import X86.Spec.Alloc

/-!
# Frame-value tables, and a call that frees

A step's frame values as one table `WordsAt d B tbl` (offsets from `B` and their values), carried as `CallFrame`'s
words are, each step one decided check: through a walk (`WordsAt.walk`, the entries missed by its writes, decided by
`wordsAvoid`), through a callee writing a window (`WordsAt.call`, decided by `wordsOff`), and the entries a walk
writes (`words_walk`: its symbolic words against a table of `Sym`s, decided by `symsAt`), joined by `WordsAt.append`.
`CallFrame.free`: a call whose contract keeps bytes outside a freed range (`SavedOut`, `free`'s Post) instead of
`Saved`; `CallFrame.rebase` starts a new `CallFrame` after it.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-! ## Tables -/

theorem WordsAt.append {d : DataMem} {B : BitVec 64} {t₁ t₂ : List (Nat × BitVec 64)} (h₁ : WordsAt d B t₁)
    (h₂ : WordsAt d B t₂) : WordsAt d B (t₁ ++ t₂) := fun p hp => by
  rcases List.mem_append.mp hp with h | h
  · exact h₁ p h
  · exact h₂ p h

theorem WordsAt.sub {d : DataMem} {B : BitVec 64} {t t' : List (Nat × BitVec 64)} (h : WordsAt d B t)
    (hs : ∀ p ∈ t', p ∈ t) : WordsAt d B t' := fun p hp => h p (hs p hp)

/-- A table through a walk whose writes miss its entries (`wordsAvoid`), other regions' writes apart. -/
theorem WordsAt.walk [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} {B : BitVec 64} {tbl : List (Nat × BitVec 64)}
    (h : WordsAt d.dmem B tbl) (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    {r sz : Nat} (hr : R[r]? = some (B, sz)) (hav : wordsAvoid tbl r sz lim = true)
    (hap : ∀ q ∈ lim, q.1 ≠ r → ∀ b sz', R[q.1]? = some (b, sz') → Apart b q.2.2 B sz) :
    WordsAt st.data.dmem B tbl :=
  (CallFrame.walk (m0 := d) ⟨h, rfl, fun _ h => h⟩ hm hwf hw hr hav hap).words

/-- A table through a walk writing only its own region. -/
theorem WordsAt.walk1 [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} {B : BitVec 64} {tbl : List (Nat × BitVec 64)}
    (h : WordsAt d.dmem B tbl) (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    {r sz : Nat} (hr : R[r]? = some (B, sz)) (hav : wordsAvoid tbl r sz lim = true)
    (hl : lim.all (fun p => p.1 == r) = true) : WordsAt st.data.dmem B tbl :=
  (CallFrame.walk1 (m0 := d) ⟨h, rfl, fun _ h => h⟩ hm hwf hw hr hav hl).words

/-- A table through a callee writing the window `[lo, lo + n)` of `B` (`wordsOff`). -/
theorem WordsAt.call {d d' : DataMem} {B : BitVec 64} {N lo n : Nat} {tbl : List (Nat × BitVec 64)}
    (h : WordsAt d B tbl) (hn : NoWrap B N) (hoff : wordsOff tbl N lo n = true) (hlo : lo + n ≤ N)
    (hf : SameOutside d d' (InRange (B + BitVec.ofNat 64 lo) n)) : WordsAt d' B tbl :=
  h.keep hf (words_off hn hoff hlo)

/-- The table's entries are words the walk leaves in region `r`, as symbols. -/
def symsAt (S : SState) (r sz : Nat) (tbl : List (Nat × Sym)) : Bool :=
  tbl.all fun p => decide (p.1 + 8 ≤ sz) && loadSym S.mem r p.1 8 == p.2

/-- **The words a walk writes**, as a table of their symbols' values (decided by `symsAt`). -/
theorem words_walk [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) (hwf : E.WF) {r sz sz' : Nat}
    {B : BitVec 64} (hr : S.regions[r]? = some sz) (hb : E.regions[r]? = some (B, sz')) {tbl : List (Nat × Sym)}
    (hs : symsAt S r sz tbl = true) : WordsAt d.dmem B (tbl.map fun p => (p.1, p.2.eval E)) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have h := List.all_eq_true.mp hs q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [hm.word hwf hr hb h.1, h.2]

/-! ## A call that frees -/

/-- What a frame keeps through a callee that frees `Rf`: its words, DF, and every byte outside `Rf` mapped at the
function's entry `m0`. -/
structure CallFrameOut (m0 : MachineData) (B : BitVec 64) (ws : List (Nat × BitVec 64)) (Rf : BitVec 64 → Prop)
    (d : MachineData) : Prop where
  words : WordsAt d.dmem B ws
  df : d.df = m0.df
  kept : ∀ q, ¬Rf q → (m0.dmem.get? q).isSome → (d.dmem.get? q).isSome

/-- A new `CallFrame` from what a frame kept through a free, its base any state the current one keeps. -/
theorem CallFrame.rebase {m0 m1 d : MachineData} {B : BitVec 64} {ws : List (Nat × BitVec 64)}
    {Rf : BitVec 64 → Prop} (h : CallFrameOut m0 B ws Rf d) (hdf : m1.df = m0.df) (hk : Kept m1.dmem d.dmem) :
    CallFrame m1 B ws d :=
  ⟨h.words, h.df.trans hdf.symm, hk⟩

/-- `Kept` from the entry, outside a freed range. -/
theorem CallFrameOut.kept_of {m0 d : MachineData} {B : BitVec 64} {ws : List (Nat × BitVec 64)}
    {Rf : BitVec 64 → Prop} (h : CallFrameOut m0 B ws Rf d) {a : BitVec 64} {n : Nat} (hm : Mapped m0.dmem a n)
    (ha : ∀ i < n, ¬Rf (a + BitVec.ofNat 64 i)) : Mapped d.dmem a n :=
  fun i hi => h.kept _ (ha i hi) (hm i hi)

section
variable [Host]

/-- **A call step through a callee that frees** `Rf` (its Post projected by `hQ` to a frame and `SavedOut`): the
continuation receives the Post, what the frame keeps outside `Rf`, the callee-saved registers. -/
theorem CallFrame.free {k i : Nat} {l : Label} {env : Env} {st : MachineState} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} {R : MachineState → Prop} {m0 : MachineData} {B : BitVec 64}
    {ws : List (Nat × BitVec 64)} (hcf : CallFrame m0 B ws st.data) (hpc : Stop.Ok env k st (.call l i))
    (hspec : Spec (Labels.label l) P Q) (hP : P st.data) {X Rf : BitVec 64 → Prop}
    (hQ : ∀ d', Q st.data d' → SameOutside st.data.dmem d'.dmem X ∧ Alloc.SavedOut st.data d' Rf)
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬X (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j))
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      CallFrameOut m0 B ws Rf st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  call_leaf hpc hspec hP fun st' hpc' hsp hq => by
    obtain ⟨hf, hcs, hko, hdf⟩ := hQ _ hq
    exact cont st' hpc' hsp hq ⟨hcf.words.keep hf hX, hdf.trans hcf.df,
      fun q hq hm => hko q hq (hcf.kept q hm)⟩ hcs

end

end

end X86.Cfg
