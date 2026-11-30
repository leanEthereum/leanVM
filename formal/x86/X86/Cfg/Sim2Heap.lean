module

public import X86.Cfg.Sim2Kit

/-!
# Symbolic cuts, phase 2: heap ranges and element regions

`At2` frames a function by its cuts' dirty ranges, literal ranges of literal-size regions, and fixed outer ranges `O`.
A loop writing a buffer of symbolic size one element per turn escapes both: its element region moves each turn, and a
block allocated inside the function is in no outer range. `At2H` adds heap ranges, `Cut2H.heap`: each a base and a
length as symbolic values over the cut's environment (`heapOf`), evaluated at the cut. The frame also allows the heap
ranges; the heap ranges do not wrap, are data memory, apart from `O` and pairwise apart (`SepH`: apart or one empty).
An element region `(r, h) ∈ Cut2H.hregs` lies inside heap range `h` (`Within`); every other region is apart from every
heap range.

An edge (`edgeOk2H`) is `edgeOk2` with: `B`'s heap ranges `A`'s, rewritten (`hsub`); a write inside an element region
of `A` covered by the heap (`coveredH`); `B`'s inherited regions from regions of `A` that are not element regions, and
`B`'s regions from `p` on its element regions, positive and not born (`hregsOk`). Element regions are new at every
edge. What is left is semantic: each new element region inside its heap range (`hel`), and new element regions apart
from each other (`hpw`; `pw_one` when there is one).
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-- A cut with heap ranges `(base, length)` and element regions `(r, h)`: region `r` inside heap range `h`. -/
structure Cut2H extends Cut2 where
  heap : List (Sym × Sym) := []
  hregs : List (Nat × Nat) := []

/-- Heap ranges at an environment. -/
def heapOf [Labels] (hp : List (Sym × Sym)) (env : Env) : List (BitVec 64 × Nat) :=
  hp.map fun q => (q.1.eval env, (q.2.eval env).toNat)

/-- Region `r` is an element region. -/
def isH (c : Cut2H) (r : Nat) : Bool := c.hregs.any (·.1 == r)

/-- Two ranges apart, or one of them empty. -/
def SepH (a : BitVec 64) (n : Nat) (b : BitVec 64) (m : Nat) : Prop := n = 0 ∨ m = 0 ∨ Apart a n b m

/-- `[b, b + n)` inside `[x, x + l)`. -/
def Within (b : BitVec 64) (n : Nat) (x : BitVec 64) (l : Nat) : Prop :=
  x.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.toNat + l

/-! ## The checks -/

/-- `B`'s heap entries rewritten are `A`'s, one by one. -/
def hsub (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) : List (Sym × Sym) → List (Sym × Sym) → Bool
  | [], [] => true
  | b :: bs, a :: as => tsub σ ex A B b.1 == some a.1 && tsub σ ex A B b.2 == some a.2 && hsub σ ex A B bs as
  | _, _ => false

/-- `B`'s first `p` regions from regions of `A` other than element regions; from `p` on, element regions; `B`'s
regions positive; `B`'s born regions below `p`. -/
def hregsOk (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2H) (p : Nat) : Bool :=
  (List.range p).all (fun r => match rmap σ ex A.toCut B.toCut r with
    | some r' => !isH A r'
    | none => false) &&
  B.hregs.all (fun q => decide (p ≤ q.1)) && (List.range B.rs.length).all (fun r => decide (r < p) || isH B r) &&
  B.rs.all (fun q => decide (0 < q.2)) && B.born.all (fun r => decide (r < p))

/-- A range of `A`: in `B`'s dirty ranges, or inside an element region of `A`. -/
def coveredH (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2H) (q : Nat × Nat × Nat) : Bool :=
  covered σ ex A.toCut2 B.toCut2 q || (isH A q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1))

/-- A walk's leaf `S` at `B`: `edgeOk2`, the heap kept, writes in element regions covered by the heap. -/
def edgeOk2H (σ0 : List (Nat × Sym)) (A B : Cut2H) (p : Nat) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  let σ := infer σ0 [] A.toCut B.toCut S
  σ.all (fun q => decide (18 ≤ q.1)) && B.regs.all (regOk σ [] A.toCut B.toCut S) &&
    B.words.all (wordOk σ [] A.toCut B.toCut S) && inherits σ [] A.toCut B.toCut p && writesWithin S lim &&
    (A.dirty ++ lim).all (coveredH σ [] A B) && bornOk σ [] A.toCut2 B.toCut2 p && labelsOk σ [] A.toCut2 B.toCut2 &&
    hsub σ [] A.toCut B.toCut B.heap A.heap && hregsOk σ [] A B p

/-! ## Lemmas -/

theorem hsub_eval [Labels] {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut} {g g' : Nat → BitVec 64}
    {d d' : MachineData} {ret ret' : BitVec 64} (hv : GOk σ ex (A.env g d ret) g') :
    ∀ {l l' : List (Sym × Sym)}, hsub σ ex A B l l' = true → heapOf l (B.env g' d' ret') = heapOf l' (A.env g d ret)
  | [], [], _ => rfl
  | b :: bs, a :: as, h => by
    simp only [hsub, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    show (b.1.eval _, (b.2.eval _).toNat) :: heapOf bs _ = (a.1.eval _, (a.2.eval _).toNat) :: heapOf as _
    rw [tsub_eval hv h1, tsub_eval hv h2, hsub_eval hv h3]
  | [], _ :: _, h => by simp [hsub] at h
  | _ :: _, [], h => by simp [hsub] at h

/-- `B`'s alias `q`: at offset 0 of a region whose base ghost `σ` gives as the alias's term rewritten. -/
def aliasOk (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (q : Sym × Nat × Int) : Bool :=
  q.2.2 == 0 && match B.rs[q.2.1]? with
    | some (j, _) => ex.contains j == false && tsub σ ex A B q.1 == some (sv σ j)
    | none => false

/-- **An alias by decision** (`aliasOk`): the alias holds at the target. -/
theorem alias_of [Labels] {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut} {g g' : Nat → BitVec 64}
    {d d' : MachineData} {ret ret' : BitVec 64} (hv : GOk σ ex (A.env g d ret) g') {q : Sym × Nat × Int}
    (h : aliasOk σ ex A B q = true) :
    q.1.eval (B.env g' d' ret') = (B.env g' d' ret').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  simp only [aliasOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h0, h⟩ := h
  split at h
  · rename_i j n hj
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hx, ht⟩ := h
    have hb : (B.regions g')[q.2.1]? = some (g' j, n) := by rw [Cut.regions_get, hj]; rfl
    rw [h0, tsub_eval hv ht, Env.base_eq (env := B.env g' d' ret') hb, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    exact (hv j hx).symm
  · cases h

theorem apart_within {b x y : BitVec 64} {n l m : Nat} (hw : Within b n x l) (h : Apart x l y m) : Apart b n y m := by
  unfold Within at hw
  unfold Apart at h ⊢
  omega

theorem nowrap_within {b x : BitVec 64} {n l : Nat} (hw : Within b n x l) (h : NoWrap x l) : NoWrap b n := by
  unfold Within at hw
  unfold NoWrap at h ⊢
  omega

theorem mapped_within {d : DataMem} {b x : BitVec 64} {n l : Nat} (hw : Within b n x l) (hnw : NoWrap x l)
    (h : Mapped d x l) : Mapped d b n := by
  intro i hi
  unfold Within at hw
  unfold NoWrap at hnw
  have he : b + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (b.toNat - x.toNat + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  rw [he]
  exact h _ (by omega)

theorem lt_of_region {c : Cut} {g : Nat → BitVec 64} {r : Nat} {x : BitVec 64 × Nat} (h : (c.regions g)[r]? = some x) :
    r < c.rs.length := by
  rw [Cut.regions_get] at h
  by_cases hr : r < c.rs.length
  · exact hr
  · rw [List.getElem?_eq_none (by omega)] at h
    cases h

theorem pos_of_region {c : Cut} {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (hpos : ∀ q ∈ c.rs, 0 < q.2) (h : (c.regions g)[r]? = some (b, n)) : 0 < n := by
  rw [Cut.regions_get] at h
  cases hq : c.rs[r]? with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hpos q (List.mem_of_getElem? hq)

/-- At most one new region: new regions are apart from each other vacuously. -/
theorem pw_one {B : Cut} {g : Nat → BitVec 64} {p : Nat} (h : B.rs.length ≤ p + 1) :
    ∀ r1 r2 b1 b2 n1 n2, p ≤ r1 → p ≤ r2 → r1 ≠ r2 → (B.regions g)[r1]? = some (b1, n1) →
      (B.regions g)[r2]? = some (b2, n2) → Apart b1 n1 b2 n2 := by
  intro r1 r2 b1 b2 n1 n2 h1 h2 hne hb1 hb2
  have := lt_of_region hb1
  have := lt_of_region hb2
  omega

/-! ## `At2H` -/

section
variable [Host]

/-- The heap ranges at a cut. -/
def Cut2H.H (c : Cut2H) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : List (BitVec 64 × Nat) :=
  heapOf c.heap (c.envAt k g d)

/-- **At cut `c`** with heap ranges: `At2`, the frame also allowing the heap ranges, element regions inside them. -/
structure At2H (k : Nat) (m0 : MachineData) (fsz : Nat) (O : List (BitVec 64 × Nat)) (c : Cut2H)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + c.i)
  fixed : Fixed m0 fsz g
  wf : (c.envAt k g st.data).WF
  m : Match (c.envAt k g st.data) c.toCut2.S st.data
  kept : Kept m0.dmem st.data.dmem
  df : st.data.df = m0.df
  frame : SameOutside m0.dmem st.data.dmem (fun a => InLim (c.envAt k g st.data) c.dirty a ∨ InOuter O a ∨
    InOuter (c.H k g st.data) a)
  outer : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → ∀ o ∈ O, Apart b n o.1 o.2
  onw : ∀ o ∈ O, NoWrap o.1 o.2
  born : ∀ r ∈ c.born, ∀ b n, (c.regions g)[r]? = some (b, n) → ∀ i < n,
    m0.dmem.get? (b + BitVec.ofNat 64 i) = none
  hnw : ∀ x ∈ c.H k g st.data, NoWrap x.1 x.2
  hmap : ∀ x ∈ c.H k g st.data, Mapped st.data.dmem x.1 x.2
  hO : ∀ x ∈ c.H k g st.data, 0 < x.2 → ∀ o ∈ O, Apart x.1 x.2 o.1 o.2
  hpair : (c.H k g st.data).Pairwise fun x y => SepH x.1 x.2 y.1 y.2
  hin : ∀ q ∈ c.hregs, ∀ b n, (c.regions g)[q.1]? = some (b, n) →
    ∃ x, (c.H k g st.data)[q.2]? = some x ∧ Within b n x.1 x.2
  hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → isH c r = false →
    ∀ x ∈ c.H k g st.data, SepH b n x.1 x.2
  p : P g st.data

variable {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- The ghosts an edge from `A` gives. -/
abbrev At2H.g' (σ0 : List (Nat × Sym)) (A B : Cut2H) (S : SState) (env : Env) : Nat → BitVec 64 :=
  gOf (infer σ0 [] A.toCut B.toCut S) env

/-- A target ghost `infer` gives. -/
theorem At2H.g'_eq {σ0 : List (Nat × Sym)} {S : SState} {env : Env} {j : Nat} {v : Sym}
    (h : (infer σ0 [] A.toCut B.toCut S).lookup j = some v) : At2H.g' σ0 A B S env j = v.eval env := by
  show (sv _ j).eval env = _
  unfold sv
  rw [h]
  rfl

/-- A target ghost `infer` keeps. -/
theorem At2H.g'_keep {σ0 : List (Nat × Sym)} {S : SState} {env : Env} {j : Nat}
    (h : (infer σ0 [] A.toCut B.toCut S).lookup j = none) : At2H.g' σ0 A B S env j = env.vars j := by
  show (sv _ j).eval env = _
  unfold sv
  rw [h]
  rfl

/-- **`B`'s aliases by decision** (`aliasOk` on each). -/
theorem At2H.aliases_of {σ0 : List (Nat × Sym)} {d d' : MachineData}
    (h : B.aliases.all (aliasOk (infer σ0 [] A.toCut B.toCut S) [] A.toCut B.toCut) = true) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k (At2H.g' σ0 A B S (A.envAt k g d)) d') =
      (B.envAt k (At2H.g' σ0 A B S (A.envAt k g d)) d').base q.2.1 + BitVec.ofInt 64 q.2.2 :=
  fun q hq => alias_of (fun _ _ => rfl) (List.all_eq_true.mp h q hq)

/-- **A walk from a cut**. -/
theorem At2H.walk {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    (hA : At2H k m0 fsz O A P g st) {lv : List Leaf} (hw : run code jt cuts A.i A.toCut2.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st :=
  walk_then hp hw hA.wf hret hA.pc hA.m cont

/-- A range of `A` covered: in `B`'s dirty ranges or in a heap range. -/
theorem coveredH_all (hA : At2H k m0 fsz O A P g st) {σ : List (Nat × Sym)} {ex : List Nat} {g' : Nat → BitVec 64}
    {d' : MachineData} {ret' : BitVec 64} (hv : GOk σ ex (A.envAt k g st.data) g') {l : List (Nat × Nat × Nat)}
    (h : l.all (coveredH σ ex A B) = true) {a : BitVec 64} (ha : InLim (A.envAt k g st.data) l a) :
    InLim (B.env g' d' ret') B.dirty a ∨ InOuter (A.H k g st.data) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hc := List.all_eq_true.mp h q hq
  simp only [coveredH, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with hc | ⟨hh, hsz⟩
  · exact .inl (covered_spec (A := A.toCut2) (B := B.toCut2) hv hc ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · right
    simp only [isH, List.any_eq_true, beq_iff_eq] at hh
    obtain ⟨e, he, hre⟩ := hh
    obtain ⟨x, hx, hwx⟩ := hA.hin e he b sz (by rw [hre]; exact hb)
    have hxm := List.mem_of_getElem? hx
    refine ⟨x, hxm, ?_⟩
    have hs := sizeAt_of (c := A.toCut) (g := g) hb
    have hnw := hA.hnw x hxm
    unfold Within at hwx
    unfold NoWrap at hnw
    rw [inRange_iff hnw]
    omega

/-- **A leaf at a cut**: at `B` with the inferred ghosts, given each new element region inside its heap range, new
element regions apart, `B`'s aliases and facts. -/
theorem At2H.next (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ0 : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2H σ0 A B p S lim = true)
    (hel : ∀ q ∈ B.hregs, ∀ b n, (B.regions (At2H.g' σ0 A B S (A.envAt k g st.data)))[q.1]? = some (b, n) →
      ∃ x, (A.H k g st.data)[q.2]? = some x ∧ Within b n x.1 x.2)
    (hpw : ∀ r1 r2 b1 b2 n1 n2, p ≤ r1 → p ≤ r2 → r1 ≠ r2 →
      (B.regions (At2H.g' σ0 A B S (A.envAt k g st.data)))[r1]? = some (b1, n1) →
      (B.regions (At2H.g' σ0 A B S (A.envAt k g st.data)))[r2]? = some (b2, n2) → Apart b1 n1 b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (At2H.g' σ0 A B S (A.envAt k g st.data)) st'.data) =
      (B.envAt k (At2H.g' σ0 A B S (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (At2H.g' σ0 A B S (A.envAt k g st.data)) st'.data) :
    At2H k m0 fsz O B P' (At2H.g' σ0 A B S (A.envAt k g st.data)) st' := by
  simp only [edgeOk2H, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hfx, hr⟩, hw⟩, hinh⟩, hlim⟩, hcov⟩, hbo⟩, hlo⟩, hhs⟩, hho⟩ := hok
  simp only [hregsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hho
  obtain ⟨⟨⟨⟨hnh, hhp⟩, hall⟩, hpos⟩, hbp⟩ := hho
  let E := A.envAt k g st.data
  let g' := At2H.g' σ0 A B S E
  have hv : GOk (infer σ0 [] A.toCut B.toCut S) [] E g' := fun _ _ => rfl
  have hk := hm.kept hA.wf
  have hwf := hA.wf
  have hH : B.H k g' st'.data = A.H k g st.data := hsub_eval hv hhs
  -- inherited regions come from regions of `A` other than element regions
  have hnh' : ∀ r < p, ∃ r', rmap (infer σ0 [] A.toCut B.toCut S) [] A.toCut B.toCut r = some r' ∧
      isH A r' = false := fun r hr => by
    have h := hnh r hr
    split at h
    · rename_i r' hr'
      exact ⟨r', hr', by simpa using h⟩
    · cases h
  -- a new region lies in a heap range
  have hel' : ∀ r b n, p ≤ r → (B.regions g')[r]? = some (b, n) → ∃ x ∈ A.H k g st.data, Within b n x.1 x.2 := by
    intro r b n hr hb
    rcases hall r (lt_of_region hb) with h | h
    · omega
    · simp only [isH, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨q, hq, rfl⟩ := h
      obtain ⟨x, hx, hwx⟩ := hel q hq b n hb
      exact ⟨x, List.mem_of_getElem? hx, hwx⟩
  have hfr : Fresh2 m0 st'.data O B.toCut2 g' p := by
    intro r hrp b n hb
    obtain ⟨x, hx, hwx⟩ := hel' r b n hrp hb
    have hn := pos_of_region hpos hb
    have hxn := hA.hnw x hx
    refine ⟨mapped_within hwx hxn ((hA.hmap x hx).of_kept hk), nowrap_within hwx hxn, fun r2 b2 n2 hne hb2 => ?_,
      fun o ho => apart_within hwx (hA.hO x hx (by unfold Within at hwx; omega) o ho),
      fun hrb => absurd (hbp r hrb) (by omega)⟩
    by_cases hr2 : p ≤ r2
    · exact hpw r r2 b b2 n n2 hrp hr2 (Ne.symm hne) hb hb2
    · obtain ⟨r2', nA, hm2, hA2, hs⟩ := inherited hv hinh (by omega) hb2
      obtain ⟨r2'', hr2'', hnh2⟩ := hnh' r2 (by omega)
      rw [hm2, Option.some.injEq] at hr2''
      subst hr2''
      have h1 := hA.hout r2' b2 nA hA2 hnh2 x hx
      have hn2 := pos_of_region hpos hb2
      unfold SepH at h1
      unfold Within at hwx
      unfold Apart at h1 ⊢
      omega
  refine ⟨hpc, hA.fixed.of_low fun j hj => by simp only [At2H.g', gOf, fixed_sv hfx hj]; rfl,
    wf_inherit2 hv hA.wf hinh (fun r' b nA hA' => .inr fun i hi => hk _ (hwf.mapped r' b nA hA' i hi)) hfr,
    Cut2.match_of (fun q hq => regOk_eval hv hm (List.all_eq_true.mp hr q hq))
      (fun w hw' i hi => by
        obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes hv hm (List.all_eq_true.mp hw w hw')
        rw [hb]
        exact hby i hi)
      (labels_inherit (A := A.toCut2) (B := B.toCut2) hv (fun l r h => hA.m.labels l r h) hlo) hal,
    hA.kept.trans hk, hm.df.trans hA.df, ?_, outer_inherit hv hA.outer hinh hfr, hA.onw,
    born_inherit (A := A.toCut2) hv hA.born hinh hbo hfr, by rw [hH]; exact hA.hnw,
    by rw [hH]; exact fun x hx => (hA.hmap x hx).of_kept hk, by rw [hH]; exact hA.hO, by rw [hH]; exact hA.hpair,
    fun q hq b n hb => by rw [hH]; exact hel q hq b n hb, fun r b n hb hnr x hx => ?_, hP⟩
  · refine (hA.frame.trans (hm.sameOutside_within hA.wf hlim)).mono fun a h => ?_
    rw [hH]
    rcases h with (h | h | h) | h
    · exact (coveredH_all hA hv hcov (inLim_append.mpr (.inl h))).elim .inl fun h => .inr (.inr h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact (coveredH_all hA hv hcov (inLim_append.mpr (.inr h))).elim .inl fun h => .inr (.inr h)
  · rw [hH] at hx
    have hrp : r < p := by
      rcases hall r (lt_of_region hb) with h | h
      · exact h
      · rw [hnr] at h
        cases h
    obtain ⟨r', nA, hm', hA', hs⟩ := inherited hv hinh hrp hb
    obtain ⟨r'', hr'', hnh2⟩ := hnh' r hrp
    rw [hm', Option.some.injEq] at hr''
    subst hr''
    have h1 := hA.hout r' b nA hA' hnh2 x hx
    unfold SepH at h1 ⊢
    unfold Apart at h1 ⊢
    omega

/-- **A `ret` leaf**: the contract's return, RSP and `Saved`, and the frame. -/
theorem At2H.exit (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk fsz A.toCut S a lim = true) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Saved m0 st'.data ∧
      SameOutside m0.dmem st'.data.dmem (fun q => InLim (A.envAt k g st.data) (A.dirty ++ lim) q ∨ InOuter O q ∨
        InOuter (A.H k g st.data) q) := by
  have hA1 : At k m0 fsz A.toCut (fun _ _ => True) (fun _ _ => True) g st :=
    ⟨hA.pc, hA.fixed, hA.wf, Cut2.match_cut hA.m, hA.kept, hA.df, fun _ h => absurd trivial h, trivial⟩
  obtain ⟨h1, h2, h3, -⟩ := At.exit hA1 hm hpc hok
  refine ⟨h1, h2, h3, (hA.frame.trans (hm.sameOutside_within hA.wf (by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2))).mono fun q h => ?_⟩
  rcases h with (h | h | h) | h
  · exact .inl (inLim_append.mpr (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inl (inLim_append.mpr (.inr h))

/-! ## What a leaf's memory holds -/

omit [Host] in
/-- **A word a leaf wrote**: the word at a region's base is the leaf's symbolic load there. -/
theorem leaf_word [Labels] {env : Env} {d : MachineData} (hm : Match env S d) (hwf : env.WF) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (h8 : 8 ≤ sz) :
    word d.dmem b = (loadSym S.mem r 0 8).eval env := by
  have h := (hm.loadSym hwf hb (o := 0) (n := 8) (by omega) (by decide)).1
  rw [BitVec.add_zero] at h
  unfold word
  rw [h]
  simp

/-- **A word a leaf kept**: 8 bytes apart from every range the leaf writes. -/
theorem At2H.keep_word (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true) {y : BitVec 64} (hy : NoWrap y 8)
    (hap : ∀ q ∈ lim, ∀ (b : BitVec 64) (nr : Nat), (A.regions g)[q.1]? = some (b, nr) →
      b.toNat + q.2.2 ≤ y.toNat ∨ y.toNat + 8 ≤ b.toNat + q.2.1) :
    word st'.data.dmem y = word st.data.dmem y :=
  (hm.sameOutside_within hA.wf hlim).word fun i hi ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    have := hap q hq b sz hb
    unfold NoWrap at hy
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

end

end

end X86.Cfg
