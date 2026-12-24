module

public import ProverAsm.Layout.X64.Build.S2BPl

/-!
# `split_stack` (S2), its placements' scan: the kit

From `c829` the scan reads the layout's `210` placements (ghost 171, `g 40` the start's pointer) and pushes `(i, p)`
for each `Some p` onto the pairs' `Vec` (ghosts 166 to 168). The placements' bytes are the start's at every cut
(`plAt_now`: none is a cut's dirty byte, outer memory or unmapped), so a leaf's test of placement `k`'s tag word reads
the model's `pl[k]` (`tag_eval`, `plWord_eval`).

- `σIs_gOf`: an edge's ghosts from a leaf `σIs` checks;
- `walkStepB`: a walk whose every leaf `walkOkBG` checks;
- `plAt_now`: the placements at a cut of the placements;
- `start_g41`, `at2_c829P`: the placements' count `210`, `c829` as `c829P`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Bus.Callees (OptPlacementAt)
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution
open LeanVM.Protocol.Verifier (Placement)

set_option Elab.async false

@[expose] public section

/-! ## A leaf's ghosts -/

theorem lookup_mem {α : Type} {σ : List (Nat × α)} {j : Nat} {s : α} (h : σ.lookup j = some s) : (j, s) ∈ σ := by
  induction σ with
  | nil => cases h
  | cons q σ ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i he
      cases h
      rw [show j = q.1 from beq_iff_eq.mp he]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_ne_none {α : Type} {l : List (Nat × α)} {q : Nat × α} (hq : q ∈ l) : l.lookup q.1 ≠ none := by
  induction l with
  | nil => cases hq
  | cons x l ih =>
    simp only [List.lookup]
    split
    · exact fun h => by cases h
    · rename_i hne
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [beq_self_eq_true] at hne
        cases hne
      · exact ih hq

section
variable [Kraken.Labels]

/-- **The ghosts `σIs σ l` gives**: `l`'s entries, the others kept. -/
theorem σIs_gOf {σ l : List (Nat × Sym)} (h : σIs σ l = true) (env : Env) (j : Nat) :
    gOf σ env j = ((l.lookup j).getD (.var j)).eval env := by
  unfold σIs at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨hl, hσ⟩ := h
  unfold gOf sv
  cases hj : l.lookup j with
  | some v =>
    have := hl _ (lookup_mem hj)
    rw [beq_iff_eq] at this
    rw [this]
  | none =>
    cases hs : σ.lookup j with
    | none => rfl
    | some s =>
      have := hσ _ (lookup_mem hs)
      rw [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with h1 | h1
      · obtain ⟨q, hq, hq1⟩ := List.any_eq_true.mp h1
        rw [beq_iff_eq] at hq1
        have := lookup_ne_none hq
        rw [hq1] at this
        exact absurd hj this
      · simp only at h1
        rw [h1]
        rfl

/-- `σIs σ []`: the ghosts kept. -/
theorem σIs_nil {σ : List (Nat × Sym)} (h : σIs σ [] = true) (env : Env) : gOf σ env = env.vars :=
  funext fun j => σIs_gOf h env j

end

/-! ## A walk -/

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A walk of the placements** whose leaves pass `leafOkB` and `f` (`walkOkBG`). -/
theorem walkStepB (hp : Placed code k) (hA : At2 k m0 8 Out H A P g st) {tgt : Nat → Option EdgeB}
    {f : Leaf → Bool} (hw : walkOkBG A tgt f = true) {Q : MachineState → Prop}
    (cont : ∀ lf, leafOkB A tgt (limS2 A) lf = true → f lf = true → ∀ st',
      lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st :=
  At2.walkOk hp hA (walkOkBG_leaves hw) (fun _ hl => leafOkB_ret (Bool.and_eq_true _ _ |>.mp hl).1)
    fun lf hl => cont lf (Bool.and_eq_true _ _ |>.mp hl).1 (Bool.and_eq_true _ _ |>.mp hl).2

end

/-! ## The placements at a cut -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop} {A : Cut2} {X : (Nat → BitVec 64) → RtState → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **No placements' byte is a cut's dirty byte**: the `Pool`'s, the frame's, `IN_TASK`'s or a block's handed out. -/
theorem plByte_notDirty (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R A X g st) {xs : List (Nat × Nat)} {dx : List (Nat × Nat × Nat)}
    (hAr : A.rs = rsB xs) (hAd : A.dirty = dirtyS2 true true ++ dx)
    (hb : ∀ σ, X g σ st.data → BlksB σs T sc m0 (A.envAt k g st.data) dx g σ st.data) {q : BitVec 64}
    (hq : PlByte a m0 q) (hd : InLim (A.envAt k g st.data) A.dirty q) : False := by
  obtain ⟨⟨⟨hB, σ, ⟨-, hx⟩, -⟩, -⟩, h83, -⟩ := id hA.p
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  obtain ⟨t, ht, hrest⟩ := hd
  by_cases hp : (t.1 != rPool) = true
  · have hl : InLim (A.envAt k g st.data) (limS2 A) q := ⟨t, List.mem_filter.mpr ⟨ht, hp⟩, hrest⟩
    exact plByte_walk h hS8 hq (limB_byte h hA hAr hAd hg56 (hb σ hx).1 (hb σ hx).2 hl)
  · have htD : t ∈ dirtyD := by
      rw [hAd] at ht
      have : ∀ t ∈ dirtyS2 true true ++ dx, (t.1 != rPool) = false → t ∈ dirtyD ∨ t ∈ dx := by
        intro t ht hp
        rcases List.mem_append.mp ht with ht | ht
        · have : ∀ t ∈ dirtyS2 true true, (t.1 != rPool) = false → t ∈ dirtyD := by decide
          exact .inl (this t ht hp)
        · exact .inr ht
      rcases this t ht (by simpa using hp) with h1 | h1
      · exact h1
      · obtain ⟨b, hB', hin⟩ := (hb σ hx).2 q ⟨t, h1, hrest⟩
        exact (plByte_walk h hS8 hq (.inr (.inr ⟨b, hB'.1, hB'.2, hin⟩))).elim
    rcases dirtyD_in h hA (rest := (rsB xs).drop rD) (by rw [hAr]; exact rsB_eq xs) hg56 h83 ⟨t, htD, hrest⟩ with
      hf | hi | hpw
    · exact plByte_notFrag h hS8 hq hf
    · exact (h.inputs hq.1).2.2.2.2.2.2.2 hi
    · exact (h.inputs hq.1).2.2.2.1 hpw.mem

/-- **The placements at a cut of the placements**: the start's, at `g 40`. -/
theorem plAt_now (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R A X g st) {xs : List (Nat × Nat)} {dx : List (Nat × Nat × Nat)}
    (hAr : A.rs = rsB xs) (hAd : A.dirty = dirtyS2 true true ++ dx)
    (hb : ∀ σ, X g σ st.data → BlksB σs T sc m0 (A.envAt k g st.data) dx g σ st.data) :
    PlAt a m0 (g 40) a.layout.placements st.data.dmem := by
  obtain ⟨⟨⟨hB, -⟩, -⟩, -⟩ := id hA.p
  refine (start_pl h hB).keep fun q hq => hA.frame q fun hw => ?_
  rcases hw with hd | hH | ho | hu
  · exact plByte_notDirty h hS8 hA hAr hAd hb hq hd
  · exact hH
  · exact plByte_notOut h hq ho
  · unfold Unm at hu
    have := hq.2.2
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

end

/-! ## Reading a placement -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem off_off (b : BitVec 64) (x y : Nat) : off (off b x) y = off b (x + y) := by
  unfold off
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A `usize` word at `off b o` read by a leaf at region `r`'s offset `o`, `b` the region's base. -/
theorem load_usize {env : Env} {r o n : Nat} {b : BitVec 64} (hb : env.base r = b)
    (h : UsizeAt env.mem0 (off b o) n) : (Sym.load r o 8).eval env = BitVec.ofNat 64 n := by
  show env.load r o 8 = _
  rw [NativeRustcProverX64.Transcript.load_word (w := n.toUInt64) (by rw [hb]; exact h.2)]
  rfl

/-- **Placement `i`'s tag test** reads the model: placement `i` is `None`. -/
theorem tag_eval {env : Env} {a : BuildArgs} {m0 : MachineData} {pl : List (Option Placement)} {i : Nat}
    (hi : i < pl.length) (hpl : PlAt a m0 (env.base (rD + 2)) pl env.mem0) :
    (tagC i).eval env = pl[i].isNone := by
  have hp := hpl.2.2 i hi
  unfold tagC
  cases hq : pl[i] with
  | none =>
    rw [hq] at hp
    rw [SBool.eval, SBool.eval, Sym.eval, load_usize rfl hp]
    decide
  | some p =>
    rw [hq] at hp
    rw [SBool.eval, SBool.eval, Sym.eval, load_usize rfl hp.1]
    rfl

/-- **Placement `i`'s words** as a leaf reads them: its `variables` and `index`. -/
theorem plWord_eval {env : Env} {a : BuildArgs} {m0 : MachineData} {pl : List (Option Placement)} {i : Nat}
    (hi : i < pl.length) (hpl : PlAt a m0 (env.base (rD + 2)) pl env.mem0) {p : Placement} (hp : pl[i] = some p) :
    (Sym.load (rD + 2) (24 * i + 8) 8).eval env = BitVec.ofNat 64 p.variableCount ∧
      (Sym.load (rD + 2) (24 * i + 16) 8).eval env = BitVec.ofNat 64 p.index := by
  have h := hpl.2.2 i hi
  rw [hp] at h
  exact ⟨load_usize rfl (by rw [← off_off]; exact h.2.1), load_usize rfl (by rw [← off_off]; exact h.2.2)⟩

end

end

end ProverAsm.Layout.X64.Build
