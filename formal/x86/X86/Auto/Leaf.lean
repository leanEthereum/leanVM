module

public import X86.Auto.Vc
public import X86.Auto.Frame
public meta import Lean.Elab.Tactic
public meta import X86.Auto.Vc

/-!
# Leaf macros and the add-and-carve rule

- `leafAddCarve`: a leaf at a cut that adds a heap range and carves an element region from it (a caller's word the
  loop reads, `From_iter_3`'s `base`): `leafAdd` to the cut without its element regions, then `At2H.carveH`.
- `auto_to hA B P' [l…] (with σ)? (pre (tac))?`, `auto_toH …`, `auto_add …` (`tac` runs first on the invariant's
  goal, to add facts that need the leaf's `hm`), `auto_ret hA`, `auto_retW hA ws`, `auto_no [l…]`:
  one line per leaf. Each applies its rule with the edge decided by `decide +kernel`, names the leaf's state and facts
  `st'`, `hm`, `hc` (and `h1 … h4` for returns, `x`, `l`, `hxl` for a new heap range), runs `auto_vc [l…]` on the
  target invariant, and closes the continuation (`At2H … → Q`) by `auto_close`. What `auto_vc` leaves is left, in
  order; the continuation, if `auto_close` cannot close it, comes after.
- `auto_leaves ret (t) cut (t) call (t) trap (t)`: `auto_leaves` with its arms named, each optional (in this order):
  a leaf of a kind without an arm fails as such (`auto_leaves ret (…) trap (…)` for a function with only those).
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- `B` without its element regions and aliases, its regions the first `p`: the cut a leaf reaches before a carve. -/
def preCut (B : Cut2H) (p : Nat) : Cut2H := { B with rs := B.rs.take p, hregs := [], aliases := [] }

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **A leaf at a cut with one more heap range and an element region carved from it**: the edge to `preCut B p` with
one more heap range (decided, `addOk`), then the carve (decided, `carveOk`); the new range's facts, the element inside
its heap range, `B`'s facts over the carve's ghosts. -/
theorem leafAddCarve (hA : At2H k m0 fsz O A P g st) {σ0 : List (Nat × Sym)} {cs : List (SBool × Bool)} {p j n h : Nat}
    {x : Sym} (hok : addOk σ0 A (preCut B p) S = true) (hcv : carveOk (preCut B p) B j n h x = true)
    {Q : MachineState → Prop}
    (hQ : ∀ st', Match (A.envAt k g st.data) S st'.data → CondsOk (A.envAt k g st.data) cs →
      ∀ (xe : BitVec 64) (l : Nat),
        ((preCut B p).H k (edgeG σ0 A (preCut B p) S (A.envAt k g st.data)) st'.data).getLast? = some (xe, l) →
      NoWrap xe l ∧ Mapped st'.data.dmem xe l ∧ (0 < l → ∀ o ∈ O, Apart xe l o.1 o.2) ∧
      (∀ y ∈ heapOf A.heap ((preCut B p).envAt k (edgeG σ0 A (preCut B p) S (A.envAt k g st.data)) st'.data),
        SepH y.1 y.2 xe l) ∧
      (∀ (r : Nat) (b : BitVec 64) (n : Nat),
        ((preCut B p).regions (edgeG σ0 A (preCut B p) S (A.envAt k g st.data)))[r]? = some (b, n) → SepH b n xe l) ∧
      (∃ y, ((preCut B p).H k (edgeG σ0 A (preCut B p) S (A.envAt k g st.data)) st'.data)[h]? = some y ∧
        Within (carveG (preCut B p) B j x ((preCut B p).envAt k (edgeG σ0 A (preCut B p) S (A.envAt k g st.data))
          st'.data) j) n y.1 y.2) ∧
      P' (carveG (preCut B p) B j x ((preCut B p).envAt k (edgeG σ0 A (preCut B p) S (A.envAt k g st.data)) st'.data))
        st'.data ∧
      (At2H k m0 fsz O B P' (carveG (preCut B p) B j x ((preCut B p).envAt k (edgeG σ0 A (preCut B p) S
        (A.envAt k g st.data)) st'.data)) st' → Q st')) :
    ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .at B.i⟩ st' → Eventually (stepX) Q st' :=
  leafAdd hA hok (P' := fun _ _ => True) fun st' hm hc xe l hxl => by
    obtain ⟨h1, h2, h3, h4, h5, ⟨y, hy, hW⟩, hP, hq⟩ := hQ st' hm hc xe l hxl
    exact ⟨h1, h2, h3, h4, h5, trivial, fun hB0 => hq (At2H.carveH hB0 j n h x hcv hy hW hP)⟩

end

end

open Lean

/-- `auto_close h [l…]`: a continuation `At2H … B P' g' st' → Q st'` given `h : At2H …`: `Q` one of the shapes a step
states (`At2H`, `∃ g, At2H ∧ facts`, `Ret ∨ …`, `∃ J, Unm ∧ At2H …`, and any nesting of `∨`, `∃` and those, e.g.
`Ret ∨ ∃ g, (inner ∧ …) ∨ (outer ∧ …)`), its facts by `auto_vc [l…]`. -/
syntax "auto_close " term:max " [" term,* "]" : tactic

macro_rules
  | `(tactic| auto_close $h [$ls,*]) => `(tactic| first
      | exact $h
      | exact ⟨_, $h⟩
      | exact .inr ⟨_, $h⟩
      | exact .inr $h
      | exact ⟨_, $h, by auto_vc [$ls,*]⟩
      | exact .inr ⟨_, $h, by auto_vc [$ls,*]⟩
      | exact ⟨_, by assumption, $h⟩
      | exact .inr ⟨_, by assumption, $h⟩
      | exact ⟨_, by assumption, $h, by auto_vc [$ls,*]⟩
      | exact .inr ⟨_, by assumption, $h, by auto_vc [$ls,*]⟩
      | (refine .inl ?_; auto_close $h [$ls,*])
      | (refine .inr ?_; auto_close $h [$ls,*])
      | (apply Exists.intro; auto_close $h [$ls,*])
      | (refine ⟨$h, ?_⟩; auto_vc [$ls,*]; done)
      | (refine ⟨by assumption, ?_⟩; auto_close $h [$ls,*]))

/-- `auto_to hA B P' [l…] (with σ)?`: a leaf at cut `B` (`leafTo`, `σ` the edge's substitution, `[]` by default,
`named` from the entry). -/
syntax "auto_to " term:max term:max term:max " [" term,* "]" (" with " term:max)? (&" pre " "(" tacticSeq ")")? :
  tactic

macro_rules
  | `(tactic| auto_to $hA $B $P [$ls,*] $[with $σ]? $[pre ($t)]?) => do
    let σ ← match σ with
      | some s => pure s
      | none => `([])
    let t ← match t with
      | some t => pure t
      | none => `(Lean.Parser.Tactic.tacticSeq| skip)
    let (st', hm, hc, hB) := (mkIdent `st', mkIdent `hm, mkIdent `hc, mkIdent `hB)
    `(tactic| (
      refine (leafTo $hA (σ0 := $σ) (B := $B) (P' := $P) (by decide +kernel)
        fun $st' $hm $hc => ⟨?inv, fun $hB => ?cont⟩)
      case' cont => try auto_close $hB [$ls,*]
      case' inv => ($t); auto_vc [$ls,*]))

/-- `auto_toH hA B P' [l…] (with σ)?`: a leaf at cut `B` with an element region (`leafToH`); the region's place is
left first. -/
syntax "auto_toH " term:max term:max term:max " [" term,* "]" (" with " term:max)? (&" pre " "(" tacticSeq ")")? :
  tactic

macro_rules
  | `(tactic| auto_toH $hA $B $P [$ls,*] $[with $σ]? $[pre ($t)]?) => do
    let σ ← match σ with
      | some s => pure s
      | none => `([])
    let t ← match t with
      | some t => pure t
      | none => `(Lean.Parser.Tactic.tacticSeq| skip)
    let (st', hm, hc, hB) := (mkIdent `st', mkIdent `hm, mkIdent `hc, mkIdent `hB)
    `(tactic| (
      refine (leafToH $hA (σ0 := $σ) (B := $B) (P' := $P) (by decide +kernel)
        fun $st' $hm $hc => ⟨?el, ?inv, fun $hB => ?cont⟩)
      case' cont => try auto_close $hB [$ls,*]
      case' inv => ($t); auto_vc [$ls,*]))

/-- `auto_add hA B P' [l…] (with σ)?`: a leaf at cut `B` with one more heap range (`leafAdd`); the range's ends named
by the edge's ghosts, its facts and `B`'s by `auto_vc`. -/
syntax "auto_add " term:max term:max term:max " [" term,* "]" (" with " term:max)? (&" pre " "(" tacticSeq ")")? :
  tactic

macro_rules
  | `(tactic| auto_add $hA $B $P [$ls,*] $[with $σ]? $[pre ($t)]?) => do
    let σ ← match σ with
      | some s => pure s
      | none => `([])
    let t ← match t with
      | some t => pure t
      | none => `(Lean.Parser.Tactic.tacticSeq| skip)
    let (st', hm, hc, x, l, hxl, hB) :=
      (mkIdent `st', mkIdent `hm, mkIdent `hc, mkIdent `x, mkIdent `l, mkIdent `hxl, mkIdent `hB)
    `(tactic| (
      refine (leafAdd $hA (σ0 := $σ) (B := $B) (P' := $P) (by decide +kernel)
        fun $st' $hm $hc $x $l $hxl => ?_)
      try (simp only [Cut2H.H, heapOf, List.map_cons, List.map_nil, List.getLast?_cons_cons,
        List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at $hxl:ident; obtain ⟨rfl, rfl⟩ := $hxl:ident)
      ($t)
      auto_vc [$ls,*]
      all_goals try (intro $hB:ident; auto_close $hB [$ls,*])))

/-- `auto_ret hA`: a `ret` leaf (`leafRet`), its facts `st' hm hc h1 h2 h3 h4` (pc, RSP, `Saved`, the footprint). -/
syntax "auto_ret " term:max : tactic

macro_rules
  | `(tactic| auto_ret $hA) => do
    let ids := #[`st', `hm, `hc, `h1, `h2, `h3, `h4].map mkIdent
    `(tactic| refine (leafRet $hA (by decide +kernel) fun $(ids[0]!) $(ids[1]!) $(ids[2]!) $(ids[3]!) $(ids[4]!)
      $(ids[5]!) $(ids[6]!) => ?_))

/-- `auto_retW hA ws`: a `ret` leaf that also writes the caller's regions `ws` (`leafRetW`). -/
syntax "auto_retW " term:max term:max : tactic

macro_rules
  | `(tactic| auto_retW $hA $ws) => do
    let ids := #[`st', `hm, `hc, `h1, `h2, `h3, `h4].map mkIdent
    `(tactic| refine (leafRetW $hA (ws := $ws) (by decide +kernel) fun $(ids[0]!) $(ids[1]!) $(ids[2]!) $(ids[3]!)
      $(ids[4]!) $(ids[5]!) $(ids[6]!) => ?_))

/-- `auto_no [l…]`: an infeasible leaf (a trap, a path the contract excludes), its conditions refuted by
`auto_vc [l…]` (flags normalized); what is left is `False` over the conditions `hc`. -/
syntax "auto_no" " [" term,* "]" : tactic

macro_rules
  | `(tactic| auto_no [$ls,*]) => do
    let hc := mkIdent `hc
    `(tactic| (
      refine leafNo fun $hc => ?_
      auto_vc [$ls,*]))

/-- `auto_leaves ret (t) cut (t) call (t) trap (t)`: a walk's leaf goals, each by the arm of its kind (`by_stop`);
each arm optional (in this order), a kind without one failing. -/
syntax "auto_leaves " (&"ret" " (" tacticSeq ")")? (&"cut" " (" tacticSeq ")")? (&"call" " (" tacticSeq ")")?
  (&"trap" " (" tacticSeq ")")? : tactic

macro_rules
  | `(tactic| auto_leaves $[ret ($r)]? $[cut ($a)]? $[call ($c)]? $[trap ($s)]?) => do
    let r ← r.getDM `(Lean.Parser.Tactic.tacticSeq| fail "auto_leaves: a ret leaf and no ret arm")
    let a ← a.getDM `(Lean.Parser.Tactic.tacticSeq| fail "auto_leaves: a leaf at a cut and no cut arm")
    let c ← c.getDM `(Lean.Parser.Tactic.tacticSeq| fail "auto_leaves: a call and no call arm")
    let s ← s.getDM `(Lean.Parser.Tactic.tacticSeq| fail "auto_leaves: a trap and no trap arm")
    `(tactic| auto_leaves ($r) ($a) ($c) ($s))

end X86.Auto
