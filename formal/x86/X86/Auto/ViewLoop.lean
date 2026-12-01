module

public import X86.Auto.RulesE
public import X86.Auto.ViewBytes
public import X86.Auto.EvArith
public meta import Lean.Elab.Tactic
public meta import X86.Auto.Vc

/-!
# Loops at one cut: the loop's own leaf, the measure, the conditions as `Nat` facts

- `At2H.upLoop`: a loop at cut `c` whose counter `f` grows, bounded by `N` in the invariant, its key `κ` (the outer
  loop's values) kept: from one step to the loop's exits, `Sym.loop` inside.
- `leafSelf`/`auto_self`: a leaf back at its own cut (a byte loop's next byte) whose edge keeps every region's ghost
  (`selfOk`, decided): the element regions' places and apartness are the source's, so only the invariant is left.
- `conds h [l…] [f…]`: a leaf's conditions `h` (and local facts `f…`, copied) in `toNat` form, the definitions `l…`
  unfolded, every conjunction split (offset exit tests `-n + (i + c) == c` as `i = n`, carries, by `EvArith`), for
  `auto_bv` (the executor's `toNat` at width `Width.W64.bits` is another
  `omega` atom than at `64`).
- `pfx_full`, `toNat_succ`: a byte loop's prefix complete at its last byte, its counter stepped.
- `cells_simp`: membership in literal cell lists unfolded.
- `Sep.nwIn`, `Sep.off`: a sub-cell (a prefix, a field at an offset) of a `Sep`'s cell: inside it, not wrapping.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- The ghosts `js` an edge keeps: `infer` gives each nothing or itself. -/
def keptOk (σ0 : List (Nat × Sym)) (A B : Cut2H) (S : SState) (js : List Nat) : Bool :=
  js.all fun j => match (infer (solveσ σ0 A.toCut B.toCut S) [] A.toCut B.toCut
      (relinE (solveσ σ0 A.toCut B.toCut S) A.toCut B.toCut S)).lookup j with
    | none => true
    | some (.var i) => i == j
    | some _ => false

/-- A leaf back at its own cut `A`: the edge (`nextOkH2`), every region's ghost kept, two regions or more. -/
def selfOk (σ0 : List (Nat × Sym)) (A : Cut2H) (S : SState) : Bool :=
  nextOkH2 σ0 A A S && keptOk σ0 A A S (A.rs.map (·.1)) && decide (2 ≤ A.rs.length)

section
variable [XHostV] {k fsz : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- A ghost an edge keeps. -/
theorem edgeG_kept {σ0 : List (Nat × Sym)} {B : Cut2H} {env : Env} {js : List Nat} (h : keptOk σ0 A B S js = true)
    {j : Nat} (hj : j ∈ js) : edgeG σ0 A B S env j = env.vars j := by
  show At2H.g' (solveσ σ0 A.toCut B.toCut S) A B (relinE (solveσ σ0 A.toCut B.toCut S) A.toCut B.toCut S) env j = _
  have hj' := List.all_eq_true.mp h j hj
  split at hj'
  · next e => exact At2H.g'_keep e
  · next i e =>
    rw [At2H.g'_eq e, ev_var, show i = j from beq_iff_eq.mp hj']
  · cases hj'

/-- **A leaf back at its own cut** with every region's ghost kept: the regions' places and apartness are the
source's; `P'` and the continuation are left. -/
theorem leafSelf (hA : At2H k m0 fsz O A P g st) {σ0 : List (Nat × Sym)} {cs : List (SBool × Bool)}
    (hok : selfOk σ0 A S = true) {Q : MachineState → Prop}
    (hQ : ∀ st', Match (A.envAt k g st.data) S st'.data → CondsOk (A.envAt k g st.data) cs →
      P' (edgeG σ0 A A S (A.envAt k g st.data)) st'.data ∧
      (At2H k m0 fsz O A P' (edgeG σ0 A A S (A.envAt k g st.data)) st' → Q st')) :
    ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .at A.i⟩ st' → Eventually (stepX) Q st' := by
  simp only [selfOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨h1, hk⟩, h2⟩ := hok
  have hr : A.regions (edgeG σ0 A A S (A.envAt k g st.data)) = A.regions g :=
    List.map_congr_left fun p hp => by rw [edgeG_kept hk (List.mem_map_of_mem hp)]; rfl
  refine leafToH2 hA h1 fun st' hm hc => ⟨?_, ?_, hQ st' hm hc⟩
  · rw [hr]; exact hA.hin
  · rw [hr]
    intro b1 n1 b2 n2 hb1 hb2
    exact hA.wf.disjoint _ _ _ _ _ _ (by omega) hb1 hb2

/-- **A loop at one cut**: each step reaches the exits `Q` (at the key `κ`) or the cut again with the key kept and
the counter `f` larger; `f` below `N` in the invariant. -/
theorem At2H.upLoop {α : Type} {c : Cut2H} {κ : (Nat → BitVec 64) → α} {f : (Nat → BitVec 64) → Nat} {N : Nat}
    (Q : α → MachineState → Prop) (hb : ∀ g d, P g d → f g < N)
    (step : ∀ g st, At2H k m0 fsz O c P g st → Eventually (stepX) (fun st' => Q (κ g) st' ∨
      ∃ g', At2H k m0 fsz O c P g' st' ∧ κ g' = κ g ∧ f g < f g') st)
    (hA : At2H k m0 fsz O c P g st) : Eventually (stepX) (Q (κ g)) st :=
  Sym.loop (fun n st => ∃ g', At2H k m0 fsz O c P g' st ∧ κ g' = κ g ∧ n = N - f g')
    (fun _ _ ⟨g', hA', hk, hn⟩ => Eventually.mono (step g' _ hA') fun _ h => h.elim (fun q => .inl (hk ▸ q))
      fun ⟨g'', hB, h1, h2⟩ => .inr ⟨_, by have := hb _ _ hB.p; have := hb _ _ hA'.p; omega, g'', hB,
        h1.trans hk, rfl⟩)
    ⟨g, hA, rfl, rfl⟩

end

section
variable [AllocModel] {d : DataMem} {own ro : List V.Rng}

/-- A sub-cell of a cell of a `Sep` does not wrap. -/
theorem V.Sep.nwIn (h : V.Sep d own ro) {X : V.Rng} (hX : X ∈ own ++ ro) {a : BitVec 64} {n : Nat}
    (hw : V.Wi (a, n) X) : NoWrap a n :=
  nowrap_within hw (h.nw X hX)

/-- `n` bytes at offset `o` of a cell of a `Sep`: inside it, not wrapping. -/
theorem V.Sep.off (h : V.Sep d own ro) {x : BitVec 64} {l : Nat} (hX : (x, l) ∈ own ++ ro) {o n : Nat}
    (ho : o + n ≤ l) (hn : 0 < n) : NoWrap (x + BitVec.ofNat 64 o) n ∧ V.Wi (x + BitVec.ofNat 64 o, n) (x, l) :=
  have hw := V.wi_off (h.nw _ hX) ho hn
  ⟨h.nwIn hX hw, hw⟩

end

/-- A byte loop's prefix complete: equal at the last byte `j = n - 1`. -/
theorem pfx_full {d : DataMem} {a b : BitVec 64} {j n : Nat} (h : X86.bytesOf d a j = X86.bytesOf d b j)
    (he : (d.get? (a + BitVec.ofNat 64 j)).getD 0 = (d.get? (b + BitVec.ofNat 64 j)).getD 0) (hn : j + 1 = n) :
    X86.bytesOf d a n = X86.bytesOf d b n := hn ▸ V.pfx_succ h he

/-- `x + 1` below `2 ^ 64`. -/
theorem toNat_succ {x : BitVec 64} {N : Nat} (h : x.toNat < N) (hN : N < 2 ^ 64) : (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

end

open Lean Elab Tactic Meta in
/-- Splits the conjunctions of hypothesis `n` into hypotheses (inaccessible names). -/
meta partial def splitAndHyp (n : Name) : TacticM Unit := withMainContext do
  let some d := (← getLCtx).findFromUserName? n | return
  let t ← whnfR (← instantiateMVars d.type)
  if t.isAppOfArity ``And 2 then
    let a ← mkFreshUserName `c
    let b ← mkFreshUserName `c
    evalTactic (← `(tactic| obtain ⟨$(mkIdent a), $(mkIdent b)⟩ := $(mkIdent n)))
    splitAndHyp a
    splitAndHyp b

/-- `split_hyp h`: the conjunctions of `h` as hypotheses. -/
syntax "split_hyp " ident : tactic

elab_rules : tactic
  | `(tactic| split_hyp $h) => splitAndHyp h.getId

/-- `conds h [l…] [f…]`: the conditions `h` of a leaf (`CondsOk`) and copies of the local facts `f…` in `toNat` form
(flags normalized, ghosts evaluated, `l…` unfolded), for `omega`. -/
syntax "conds " ident " [" term,* "]" (" [" ident,* "]")? : tactic

macro_rules
  | `(tactic| conds $h [$ls,*] $[[$fs,*]]?) => do
    let fs := (fs.map (·.getElems)).getD #[]
    let ls ← ls.getElems.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    let mut ts : Array (Lean.TSyntax `tactic) :=
      #[← `(tactic| try simp only [CondsOk, AllOf, and_true, ev_var, vars_envAt, $ls:simpLemma,*] at $h:ident)]
    for f in fs do
      let f' := Lean.mkIdent (f.getId.appendAfter "'")
      ts := ts.push (← `(tactic| have $f' := $f:ident))
      ts := ts.push (← `(tactic| try simp only [$ls:simpLemma,*] at $f':ident))
      ts := ts.push (← `(tactic| try simp only [bitvec_to_nat, Width.bits, Nat.reduceMod, Nat.reducePow] at $f':ident))
    ts := ts.push (← `(tactic| try simp only [ev_ite, sev_and, sev_or, ev_var, ev_lit, ev_bin, ev_un, sev_not,
      sev_cmp, vars_envAt, ap_add, ap_sub, ap_mul, ap_shl, cmp_eq, cmp_ult, cmp_eq32_and, cmp_eq16_and, low32_and,
      cmp_eq32_lit, cmp_ult32_lit, cmp_eq16_lit, cmp_ult16_lit, cmp_eq32_ofNat, cmp_ult32_ofNat, cmp_eq16_ofNat,
      cmp_ult16_ofNat, msb32, cmp_eq32, cmp_ult32, cmp_eq16, cmp_ult16, setcc_or_zero, setcc_zero, setcc_or_zeroP,
      setcc_zeroP, ugt_of, and_self64, nand_eq_true, nand_eq_false, ite_true, ite_false, ap_neg, ofNat_mOne,
      mul_allOnes, neg_add_beq, neg_add_beq', neg_add_eq, neg_add_eq', cmp_addC, Nat.reduceMod, Nat.reducePow,
      $ls:simpLemma,*] at $h:ident))
    ts := ts.push (← `(tactic| try simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.or_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne,
      decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true, ne_eq, BitVec.toNat_eq, BitVec.lt_def,
      BitVec.le_def, $ls:simpLemma,*] at $h:ident))
    ts := ts.push (← `(tactic| try simp only [bitvec_to_nat, Width.bits, Nat.reduceMod, Nat.reducePow, Nat.reduceMul,
      Nat.reduceAdd] at $h:ident))
    ts := ts.push (← `(tactic| split_hyp $h:ident))
    for f in fs do
      ts := ts.push (← `(tactic| split_hyp $(Lean.mkIdent (f.getId.appendAfter "'")):ident))
    `(tactic| ($[$ts];*))

/-- `cells_simp [l…]`: a goal over the members of literal cell lists (`∀ c ∈ [x, y], …`, `∃ c ∈ F ++ G, …`) as a
conjunction (disjunction) over the cells, `l…` unfolded. -/
macro "cells_simp" " [" ls:term,* "]" : tactic => do
  let base := #[``List.mem_cons, ``List.not_mem_nil, ``or_false, ``forall_eq_or_imp, ``forall_eq, ``List.cons_append,
    ``List.nil_append, ``exists_eq_or_imp, ``exists_eq_left].map Lean.mkIdent
  let ls ← (base ++ ls.getElems).mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  `(tactic| simp only [$ls:simpLemma,*])

/-- `auto_self hA P' [l…] (pre (t))?`: a leaf back at the cut of `hA` (`leafSelf`), `P'` by `t` then `auto_vc [l…]`. -/
syntax "auto_self " term:max term:max " [" term,* "]" (&" pre " "(" tacticSeq ")")? : tactic

macro_rules
  | `(tactic| auto_self $hA $P [$ls,*] $[pre ($t)]?) => do
    let t ← match t with
      | some t => pure t
      | none => `(Lean.Parser.Tactic.tacticSeq| skip)
    let (st', hm, hc, hB) := (Lean.mkIdent `st', Lean.mkIdent `hm, Lean.mkIdent `hc, Lean.mkIdent `hB)
    `(tactic| (
      refine (leafSelf $hA (σ0 := []) (P' := $P) (by decide +kernel) fun $st' $hm $hc => ⟨?inv, fun $hB => ?cont⟩)
      case' cont => try auto_close $hB [$ls,*]
      case' inv => ($t); auto_vc [$ls,*]))

end X86.Auto
