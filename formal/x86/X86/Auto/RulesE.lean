module

public import X86.Auto.RulesH

/-!
# Element regions: two at a cut, bounded walks, what a leaf writes

- `carveOk2S`/`At2H.carve2S`: two elements of sizes `n1`, `n2` carved at once from one heap range (the skeleton's
  `.carve2`; `At2H.carve2` takes one size). Adjacent elements read through one register sum (`v[w - 1]` and `v[w]` at
  `-8(%r8,%rcx,8)` and `(%r8,%rcx,8)`) are ONE element of their total size (`.carve src g (v + 8 (w - 1)) 16 h`): two
  regions would give the sum two aliases and the executor takes the first.
- `nextOkH2`/`leafToH2`/`auto_toH2`: a leaf at a cut placing two element regions (a head's `elems` with two entries),
  their apartness an obligation (`nextOkH` takes one).
- `At2H.walkB`: a walk from a cut with an index bounded (`Skel.bounds`), for indexed accesses (`Sym.loadx`).
- `wrOk`/`At2H.leafOut`/`At2H.wrKeep`: a leaf writing the frame below the return slot and the first bytes of some
  regions keeps every other byte, and a function's "written only here" set.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- Two elements of `n1` and `n2` bytes carved from heap range `h`, at `x1` and `x2`. -/
def carveOk2S (A B : Cut2H) (j1 j2 n1 n2 h : Nat) (x1 x2 : Sym) : Bool :=
  B.i == A.i && B.rs == A.rs ++ [(j1, n1), (j2, n2)] && B.hregs == [(A.rs.length, h), (A.rs.length + 1, h)] &&
    edgeOk2H [(j1, x1), (j2, x2)] A B A.rs.length A.toCut2.S [] &&
    B.aliases.all (aliasOkL (infer [(j1, x1), (j2, x2)] [] A.toCut B.toCut A.toCut2.S) A.toCut B.toCut)

/-- A leaf at cut `B` with up to two element regions (the last ones of `B.rs`), its aliases modulo affine forms. -/
def nextOkH2 (σ0 : List (Nat × Sym)) (A B : Cut2H) (S : SState) : Bool :=
  edgeOk2H (solveσ σ0 A.toCut B.toCut S) A B (B.rs.length - B.hregs.length)
    (relinE (solveσ σ0 A.toCut B.toCut S) A.toCut B.toCut S) (limOf S) && decide (B.hregs.length ≤ 2) &&
    B.aliases.all (aliasOkL (infer (solveσ σ0 A.toCut B.toCut S) [] A.toCut B.toCut
      (relinE (solveσ σ0 A.toCut B.toCut S) A.toCut B.toCut S)) A.toCut B.toCut)

/-- A leaf's writes: the frame below the return slot (region 0, `fsz` bytes), or the first `n` bytes of a region
`(r, n)` of `R`. -/
def wrOk (fsz : Nat) (R : List (Nat × Nat)) (S : SState) : Bool :=
  (limOf S).all fun q => (q.1 == 0 && decide (q.2.2 ≤ fsz)) || R.any fun p => q.1 == p.1 && decide (q.2.2 ≤ p.2)

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- **Two elements carved** at a cut from heap range `h`, of sizes `n1` and `n2`, apart from each other. -/
theorem At2H.carve2S (hA : At2H k m0 fsz O A P g st) (j1 j2 n1 n2 h : Nat) (x1 x2 : Sym)
    (hok : carveOk2S A B j1 j2 n1 n2 h x1 x2 = true) {y : BitVec 64 × Nat} (hy : (A.H k g st.data)[h]? = some y)
    (hel1 : Within (At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data) j1) n1 y.1 y.2)
    (hel2 : Within (At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data) j2) n2 y.1 y.2)
    (hap : Apart (At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data) j1) n1
      (At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data) j2) n2)
    (hP : P' (At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data)) st.data) :
    At2H k m0 fsz O B P' (At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data)) st := by
  simp only [carveOk2S, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hi, hrs⟩, hh⟩, he⟩, hal⟩ := hok
  have hrg : ∀ r b n', (B.regions (At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data)))[r]? =
      some (b, n') → A.rs.length ≤ r →
      (r = A.rs.length ∧ b = At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data) j1 ∧ n' = n1) ∨
      (r = A.rs.length + 1 ∧ b = At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data) j2 ∧
        n' = n2) := by
    intro r b n' hb hr
    rw [Cut.regions_get, hrs, List.getElem?_append_right hr] at hb
    obtain ⟨t, rfl⟩ : ∃ t, r = A.rs.length + t := ⟨r - A.rs.length, by omega⟩
    rw [Nat.add_sub_cancel_left] at hb
    rcases t with _ | _ | t
    · simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      exact .inr ⟨rfl, hb.1.symm, hb.2.symm⟩
    · simp at hb
  refine hA.next hA.m (hA.pc.trans (by rw [hi])) he (fun q hq b n' hb => ?_)
    (fun r1 r2 b1 b2 n1' n2' h1 h2 hne hb1 hb2 => ?_)
    (fun q hq => aliasL_of (fun _ _ => rfl) (List.all_eq_true.mp hal q hq)) hP
  · rw [hh] at hq
    have hq1 : q.1 ≥ A.rs.length ∧ q.2 = h := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact ⟨by simp, rfl⟩
    rcases hrg q.1 b n' hb hq1.1 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact ⟨y, hq1.2 ▸ hy, hel1⟩
    · exact ⟨y, hq1.2 ▸ hy, hel2⟩
  · rcases hrg r1 b1 n1' hb1 h1 with ⟨e1, rfl, rfl⟩ | ⟨e1, rfl, rfl⟩ <;>
      rcases hrg r2 b2 n2' hb2 h2 with ⟨e2, rfl, rfl⟩ | ⟨e2, rfl, rfl⟩
    · exact absurd (e1.trans e2.symm) hne
    · exact hap
    · exact hap.symm
    · exact absurd (e1.trans e2.symm) hne

/-- **A leaf at cut `B` with two element regions**: the decided edge, each region inside its heap range, the two
apart, `B`'s facts. -/
theorem leafToH2 (hA : At2H k m0 fsz O A P g st) {σ0 : List (Nat × Sym)} {cs : List (SBool × Bool)}
    (hok : nextOkH2 σ0 A B S = true) {Q : MachineState → Prop}
    (hQ : ∀ st', Match (A.envAt k g st.data) S st'.data → CondsOk (A.envAt k g st.data) cs →
      (∀ q ∈ B.hregs, ∀ b n, (B.regions (edgeG σ0 A B S (A.envAt k g st.data)))[q.1]? = some (b, n) →
        ∃ x, (A.H k g st.data)[q.2]? = some x ∧ Within b n x.1 x.2) ∧
      (∀ b1 n1 b2 n2, (B.regions (edgeG σ0 A B S (A.envAt k g st.data)))[B.rs.length - 2]? = some (b1, n1) →
        (B.regions (edgeG σ0 A B S (A.envAt k g st.data)))[B.rs.length - 1]? = some (b2, n2) →
        Apart b1 n1 b2 n2) ∧
      P' (edgeG σ0 A B S (A.envAt k g st.data)) st'.data ∧
      (At2H k m0 fsz O B P' (edgeG σ0 A B S (A.envAt k g st.data)) st' → Q st')) :
    ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .at B.i⟩ st' → Eventually (stepX) Q st' := by
  simp only [nextOkH2, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨he, h1⟩, hal⟩ := hok
  intro st' ⟨hm, hc, hpc⟩
  obtain ⟨hel, hap, hP, hq⟩ := hQ st' hm hc
  refine .done _ (hq (hA.next (relinE_match _ _ _ hm) hpc he hel (fun r1 r2 b1 b2 n1 n2 h1' h2' hne hb1 hb2 => ?_)
    (fun q hq => aliasL_of (fun _ _ => rfl) (List.all_eq_true.mp hal q hq)) hP))
  have l1 := lt_of_region hb1
  have l2 := lt_of_region hb2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have e1 : r1 = B.rs.length - 2 := by omega
    have e2 : r2 = B.rs.length - 1 := by omega
    subst e1 e2
    exact hap _ _ _ _ hb1 hb2
  · have e1 : r1 = B.rs.length - 1 := by omega
    have e2 : r2 = B.rs.length - 2 := by omega
    subst e1 e2
    exact (hap _ _ _ _ hb2 hb1).symm

omit [XHostV] in
/-- `leafToH2`'s first obligation from the target's two element regions (decided by `rfl`) inside one heap range. -/
theorem hregs_two {g' : Nat → BitVec 64} {H : List (BitVec 64 × Nat)} {r1 r2 h j1 j2 n1 n2 : Nat}
    (hh : B.hregs = [(r1, h), (r2, h)]) (h1 : B.rs[r1]? = some (j1, n1)) (h2 : B.rs[r2]? = some (j2, n2))
    {x : BitVec 64 × Nat} (hx : H[h]? = some x) (w1 : Within (g' j1) n1 x.1 x.2) (w2 : Within (g' j2) n2 x.1 x.2) :
    ∀ q ∈ B.hregs, ∀ b n, (B.regions g')[q.1]? = some (b, n) → ∃ x, H[q.2]? = some x ∧ Within b n x.1 x.2 := by
  intro q hq b n hb
  rw [hh] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [Cut.regions_get, h1] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨x, hx, w1⟩
  · rw [Cut.regions_get, h2] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨x, hx, w2⟩

omit [XHostV] in
/-- `leafToH2`'s second obligation from the two element regions' base ghosts (decided by `rfl`). -/
theorem ap_two {g' : Nat → BitVec 64} {j1 j2 n1 n2 : Nat} (h1 : B.rs[B.rs.length - 2]? = some (j1, n1))
    (h2 : B.rs[B.rs.length - 1]? = some (j2, n2)) (hap : Apart (g' j1) n1 (g' j2) n2) :
    ∀ b1 n1' b2 n2', (B.regions g')[B.rs.length - 2]? = some (b1, n1') →
      (B.regions g')[B.rs.length - 1]? = some (b2, n2') → Apart b1 n1' b2 n2' := by
  intro b1 n1' b2 n2' hb1 hb2
  rw [Cut.regions_get, h1] at hb1
  rw [Cut.regions_get, h2] at hb2
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb1 hb2
  obtain ⟨rfl, rfl⟩ := hb1
  obtain ⟨rfl, rfl⟩ := hb2
  exact hap

/-- **A walk from a cut whose index `x` is below `B`** (`Skel.bounds`): the executor's indexed accesses need the
bound in the walk's start state, which a template does not carry. -/
theorem At2H.walkB {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    (hA : At2H k m0 fsz O A P g st) {x : Sym} {N : Nat} (hb : (x.eval (A.envAt k g st.data)).toNat < N)
    {lv : List Leaf} (hw : run code jt cuts A.i (A.toCut2.S.withBound x N) = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (stepX) R st') lv) :
    Eventually (stepX) R st :=
  walk_then hp hw hA.wf hret hA.pc (hA.m.withBound hb) cont

/-- The frame below the return slot, by the entry's RSP. -/
theorem At2H.frameBase (hA : At2H k m0 fsz O A P g st) : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

/-- **What a leaf writes** (`wrOk` decided): every byte outside the frame below the return slot and the first `n`
bytes of each region `(r, n)` of `R` is kept. -/
theorem At2H.leafOut (hA : At2H k m0 fsz O A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S st'.data) {R : List (Nat × Nat)} (hok : wrOk fsz R S = true) :
    SameOutside st.data.dmem st'.data.dmem (fun a => InRange (rspOf m0 - BitVec.ofNat 64 fsz) fsz a ∨
      ∃ p ∈ R, ∃ b sz, (A.regions g)[p.1]? = some (b, sz) ∧ b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + p.2) := by
  intro a ha
  refine (hm.sameOutside_within hA.wf (writesWithin_limOf S)) a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  have hq' := List.all_eq_true.mp hok q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hq'
  rcases hq' with ⟨h0, hf⟩ | ⟨p, hp, hr, hn⟩
  · have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) := by
      show (A.regions g)[0]? = _
      rw [Cut.regions_get, hr0]
      rfl
    rw [h0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw := hA.wf.noWrap 0 _ _ hb0
    refine ha (.inl ?_)
    rw [← At2H.frameBase hA, inRange_iff (by omega)]
    omega
  · rw [hr] at hb
    exact ha (.inr ⟨p, hp, b, sz, hb, by omega, by omega⟩)

/-- A leaf writing only the frame below the return slot (`wrOk fsz []`). -/
theorem At2H.leafFrame (hA : At2H k m0 fsz O A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S st'.data) (hok : wrOk fsz [] S = true) :
    SameOutside st.data.dmem st'.data.dmem (InRange (rspOf m0 - BitVec.ofNat 64 fsz) fsz) :=
  (At2H.leafOut hA hr0 hm hok).mono fun _ h => h.elim id fun ⟨_, hp, _⟩ => nomatch hp

/-- **A "written only in `Z`" fact kept** by a leaf (`wrOk` decided) whose frame and region prefixes lie in `Z`. -/
theorem At2H.wrKeep (hA : At2H k m0 fsz O A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8)) {d : DataMem}
    {Z : BitVec 64 → Prop} (hW : SameOutside d st.data.dmem Z) (hm : Match (A.envAt k g st.data) S st'.data)
    {R : List (Nat × Nat)} (hok : wrOk fsz R S = true)
    (hF : ∀ a, InRange (rspOf m0 - BitVec.ofNat 64 fsz) fsz a → Z a)
    (hR : ∀ p ∈ R, ∀ b sz, (A.regions g)[p.1]? = some (b, sz) → ∀ a : BitVec 64, b.toNat ≤ a.toNat →
      a.toNat < b.toNat + p.2 → Z a) :
    SameOutside d st'.data.dmem Z := fun a ha =>
  ((At2H.leafOut hA hr0 hm hok) a fun h => h.elim (fun h => ha (hF a h))
    fun ⟨p, hp, b, sz, hb, h1, h2⟩ => ha (hR p hp b sz hb a h1 h2)).trans (hW a ha)

end

end

open Lean

/-- `auto_toH2 hA B P' [l…] (with σ)?`: a leaf at cut `B` with two element regions (`leafToH2`); the regions' places
are left first, then their apartness. -/
syntax "auto_toH2 " term:max term:max term:max " [" term,* "]" (" with " term:max)? (&" pre " "(" tacticSeq ")")? :
  tactic

macro_rules
  | `(tactic| auto_toH2 $hA $B $P [$ls,*] $[with $σ]? $[pre ($t)]?) => do
    let σ ← match σ with
      | some s => pure s
      | none => `([])
    let t ← match t with
      | some t => pure t
      | none => `(Lean.Parser.Tactic.tacticSeq| skip)
    let (st', hm, hc, hB) := (mkIdent `st', mkIdent `hm, mkIdent `hc, mkIdent `hB)
    `(tactic| (
      refine (leafToH2 $hA (σ0 := $σ) (B := $B) (P' := $P) (by decide +kernel)
        fun $st' $hm $hc => ⟨?el, ?ap, ?inv, fun $hB => ?cont⟩)
      case' cont => try auto_close $hB [$ls,*]
      case' inv => ($t); auto_vc [$ls,*]))

end X86.Auto
