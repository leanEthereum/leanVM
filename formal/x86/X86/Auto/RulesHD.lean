module

public import X86.Auto.RulesE

/-!
# Element regions in distinct heap ranges

`nextOkHD`/`leafToHD`/`auto_toHD`: a leaf at a cut placing any number of element regions, each in its own heap range
(the heap indices of `B.hregs` distinct, decided): their apartness follows from the heap ranges' (`At2H.hpair`), so
only each region's place is left. A caller's words a loop reads through pointers (`&from`, `&lane`, `&bits`) are
heap ranges of their own size, each the element region placed at the head.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- A leaf at cut `B` whose element regions (the last ones of `B.rs`) lie in distinct heap ranges. -/
def nextOkHD (σ0 : List (Nat × Sym)) (A B : Cut2H) (S : SState) : Bool :=
  edgeOk2H (solveσ σ0 A.toCut B.toCut S) A B (B.rs.length - B.hregs.length)
    (relinE (solveσ σ0 A.toCut B.toCut S) A.toCut B.toCut S) (limOf S) && decide (B.hregs.map (·.2)).Nodup &&
    B.aliases.all (aliasOkL (infer (solveσ σ0 A.toCut B.toCut S) [] A.toCut B.toCut
      (relinE (solveσ σ0 A.toCut B.toCut S) A.toCut B.toCut S)) A.toCut B.toCut)

/-- Each element region a whole heap range: region `(j, n)`, heap range `(.var j, .lit n)`. -/
def wholeOk (B : Cut2H) : Bool := B.hregs.all fun q => match B.rs[q.1]?, B.heap[q.2]? with
  | some (j, n), some (.var j', .lit n') => j == j' && n == n' && decide (n < 2 ^ 64)
  | _, _ => false

theorem pw_idx {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) (hs : ∀ x y, R x y → R y x)
    {i j : Nat} {x y : α} (hx : l[i]? = some x) (hy : l[j]? = some y) (hij : i ≠ j) : R x y := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  have hp := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_or_gt_of_ne hij with hl | hl
  · exact hp i j hi hj hl
  · exact hs _ _ (hp j i hj hi hl)

theorem nodup_map_ne {α β : Type} {f : α → β} {a b : α} :
    ∀ {l : List α}, (l.map f).Nodup → a ∈ l → b ∈ l → a ≠ b → f a ≠ f b
  | [], _, ha, _, _ => nomatch ha
  | x :: xs, hn, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with e1 | a1
    · rcases List.mem_cons.mp hb with e2 | b1
      · exact absurd (e1.trans e2.symm) hab
      · exact fun e => hn.1 (by rw [← e1, e]; exact List.mem_map_of_mem b1)
    · rcases List.mem_cons.mp hb with e2 | b1
      · exact fun e => hn.1 (by rw [← e2, ← e]; exact List.mem_map_of_mem a1)
      · exact nodup_map_ne hn.2 a1 b1 hab

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **A leaf at cut `B` with element regions in distinct heap ranges**: the decided edge, each region inside its heap
range, `B`'s facts. -/
theorem leafToHD (hA : At2H k m0 fsz O A P g st) {σ0 : List (Nat × Sym)} {cs : List (SBool × Bool)}
    (hok : nextOkHD σ0 A B S = true) {Q : MachineState → Prop}
    (hQ : ∀ st', Match (A.envAt k g st.data) S st'.data → CondsOk (A.envAt k g st.data) cs →
      (∀ q ∈ B.hregs, ∀ b n, (B.regions (edgeG σ0 A B S (A.envAt k g st.data)))[q.1]? = some (b, n) →
        ∃ x, (A.H k g st.data)[q.2]? = some x ∧ Within b n x.1 x.2) ∧
      P' (edgeG σ0 A B S (A.envAt k g st.data)) st'.data ∧
      (At2H k m0 fsz O B P' (edgeG σ0 A B S (A.envAt k g st.data)) st' → Q st')) :
    ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .at B.i⟩ st' → Eventually (stepX) Q st' := by
  simp only [nextOkHD, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨he, hnd⟩, hal⟩ := hok
  have he' := he
  simp only [edgeOk2H, Bool.and_eq_true] at he'
  obtain ⟨-, hho⟩ := he'
  simp only [hregsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hho
  obtain ⟨⟨⟨-, hall⟩, hpos⟩, -⟩ := hho
  intro st' ⟨hm, hc, hpc⟩
  obtain ⟨hel, hP, hq⟩ := hQ st' hm hc
  refine .done _ (hq (hA.next (relinE_match _ _ _ hm) hpc he hel (fun r1 r2 b1 b2 n1 n2 h1' h2' hne hb1 hb2 => ?_)
    (fun q hq => aliasL_of (fun _ _ => rfl) (List.all_eq_true.mp hal q hq)) hP))
  have hq : ∀ r b n, B.rs.length - B.hregs.length ≤ r →
      (B.regions (edgeG σ0 A B S (A.envAt k g st.data)))[r]? = some (b, n) →
      ∃ q ∈ B.hregs, q.1 = r ∧ 0 < n ∧ ∃ x, (A.H k g st.data)[q.2]? = some x ∧ Within b n x.1 x.2 := by
    intro r b n hr hb
    have hl := lt_of_region hb
    rcases hall r hl with h | h
    · omega
    · simp only [isH, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨q, hq, rfl⟩ := h
      have hn : 0 < n := by
        rw [Cut.regions_get] at hb
        obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.mp hb
        simp only [Prod.mk.injEq] at e
        exact e.2 ▸ hpos p (List.mem_of_getElem? hp)
      exact ⟨q, hq, rfl, hn, hel q hq b n hb⟩
  obtain ⟨q1, hq1, e1, hn1, x1, hx1, hw1⟩ := hq r1 b1 n1 h1' hb1
  obtain ⟨q2, hq2, e2, hn2, x2, hx2, hw2⟩ := hq r2 b2 n2 h2' hb2
  have hne' : q1.2 ≠ q2.2 := nodup_map_ne hnd hq1 hq2 fun e => hne (by rw [← e1, ← e2, e])
  have hs := pw_idx hA.hpair (fun _ _ h => h.elim (fun h => .inr (.inl h))
    fun h => h.elim .inl fun h => .inr (.inr h.symm)) hx1 hx2 hne'
  unfold Within at hw1 hw2
  rcases hs with h | h | h
  · omega
  · omega
  · unfold Apart at h ⊢
    omega

/-- **A leaf at cut `B` whose element regions are whole heap ranges** (`wholeOk`: region `(j, n)` from heap range
`(.var j, .lit n)`, decided): no obligation but `B`'s facts. -/
theorem leafToHW (hA : At2H k m0 fsz O A P g st) {σ0 : List (Nat × Sym)} {cs : List (SBool × Bool)}
    (hok : nextOkHD σ0 A B S = true) (hw : wholeOk B = true) {Q : MachineState → Prop}
    (hQ : ∀ st', Match (A.envAt k g st.data) S st'.data → CondsOk (A.envAt k g st.data) cs →
      P' (edgeG σ0 A B S (A.envAt k g st.data)) st'.data ∧
      (At2H k m0 fsz O B P' (edgeG σ0 A B S (A.envAt k g st.data)) st' → Q st')) :
    ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .at B.i⟩ st' → Eventually (stepX) Q st' := by
  refine leafToHD (P' := P') hA hok fun st' hm hc => ?_
  obtain ⟨hP, hq⟩ := hQ st' hm hc
  refine ⟨fun q hq' b n hb => ?_, hP, hq⟩
  have he := hok
  simp only [nextOkHD, edgeOk2H, Bool.and_eq_true] at he
  have hH : B.H k (edgeG σ0 A B S (A.envAt k g st.data)) st'.data = A.H k g st.data :=
    hsub_eval (fun _ _ => rfl) he.1.1.1.2
  have hq2 := List.all_eq_true.mp hw q hq'
  rw [← hH]
  split at hq2
  · rename_i j n' j' n'' hr hh
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq2
    obtain ⟨⟨rfl, rfl⟩, hlt⟩ := hq2
    rw [Cut.regions_get, hr] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨_, by unfold Cut2H.H heapOf; rw [List.getElem?_map, hh]; rfl, ?_⟩
    show _ ≤ _ ∧ _
    simp only [Sym.eval, vars_envAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · cases hq2

end

end

open Lean

/-- `auto_toHD hA B P' [l…] (with σ)?`: a leaf at cut `B` with element regions in distinct heap ranges (`leafToHD`);
the regions' places are left first. -/
syntax "auto_toHD " term:max term:max term:max " [" term,* "]" (" with " term:max)? (&" pre " "(" tacticSeq ")")? :
  tactic

macro_rules
  | `(tactic| auto_toHD $hA $B $P [$ls,*] $[with $σ]? $[pre ($t)]?) => do
    let σ ← match σ with
      | some s => pure s
      | none => `([])
    let t ← match t with
      | some t => pure t
      | none => `(Lean.Parser.Tactic.tacticSeq| skip)
    let (st', hm, hc, hB) := (mkIdent `st', mkIdent `hm, mkIdent `hc, mkIdent `hB)
    `(tactic| (
      refine (leafToHD $hA (σ0 := $σ) (B := $B) (P' := $P) (by decide +kernel)
        fun $st' $hm $hc => ⟨?el, ?inv, fun $hB => ?cont⟩)
      case' cont => try auto_close $hB [$ls,*]
      case' inv => ($t); auto_vc [$ls,*]))

/-- `auto_toHW hA B P' [l…] (with σ)?`: a leaf at cut `B` whose element regions are whole heap ranges
(`leafToHW`): only `B`'s facts. -/
syntax "auto_toHW " term:max term:max term:max " [" term,* "]" (" with " term:max)? (&" pre " "(" tacticSeq ")")? :
  tactic

macro_rules
  | `(tactic| auto_toHW $hA $B $P [$ls,*] $[with $σ]? $[pre ($t)]?) => do
    let σ ← match σ with
      | some s => pure s
      | none => `([])
    let t ← match t with
      | some t => pure t
      | none => `(Lean.Parser.Tactic.tacticSeq| skip)
    let (st', hm, hc, hB) := (mkIdent `st', mkIdent `hm, mkIdent `hc, mkIdent `hB)
    `(tactic| (
      refine (leafToHW $hA (σ0 := $σ) (B := $B) (P' := $P) (by decide +kernel) (by decide +kernel)
        fun $st' $hm $hc => ⟨?inv, fun $hB => ?cont⟩)
      case' cont => try auto_close $hB [$ls,*]
      case' inv => ($t); auto_vc [$ls,*]))

end X86.Auto
