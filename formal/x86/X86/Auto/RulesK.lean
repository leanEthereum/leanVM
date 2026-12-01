module

public import X86.Auto.RulesHD
public import X86.Auto.RulesH
public import X86.Auto.Cuts
public import X86.Auto.ViewEntry

/-!
# Skeleton rules: carves across heap ranges, joins up to definitions, entries with label regions or definitions

- `carveOkD`/`At2H.carveHD`: an element carved at a cut that already places elements of other heap ranges (two live
  elements in different heap ranges carved one after the other); the kept elements stay in place, all apart by the
  heap ranges' separation.
- `addOkHE`/`leafAddHE`: `addOkH` with the heaps compared through the edge's substitution (`hsub`), not
  syntactically: the entry's heap in load form (`load 1 24 8`) against a cut's in ghost form (`var 20`).
- `At2.entry2L`, `entryOL`: the entry with label regions (`.rodata`) at any base ghosts `a + j` (`entryCutL`), so they
  do not collide with the named values (`At2.entry2` puts them at `18 + j`).
- `entryOD`, `V.At2H.entryVD`: the entry with known words `⟨r, o, 8, load r o 8⟩` (`entryCutD`, `selfLoadOk`): each read
  back as itself, so an edge from the entry decides a template word `.var j` for a named value `j := load r o 8`
  (`defsOf`, `Skel.known`).
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- `B`'s alias `q` is one of `A`'s (the first for its term) into a region `A` has, its term unchanged by `σ`. -/
def aliasKept (σ : List (Nat × Sym)) (A B : Cut2H) (q : Sym × Nat × Int) : Bool :=
  decide (q.2.1 < A.rs.length) && A.aliases.lookup q.1 == some q.2 && tsub σ [] A.toCut B.toCut q.1 == some q.1

/-- `B` is `A` with region `(j, n)` at `x` carved from heap range `h`, `A`'s element regions kept: every element
region's heap range distinct, `A`'s regions at their base ghosts, its aliases decided modulo affine forms. -/
def carveOkD (A B : Cut2H) (j n h : Nat) (x : Sym) : Bool :=
  B.i == A.i && B.rs == A.rs ++ [(j, n)] && B.hregs == A.hregs ++ [(A.rs.length, h)] &&
    A.hregs.all (fun q => decide (q.1 < A.rs.length)) &&
    edgeOk2H [(j, x)] A B (B.rs.length - B.hregs.length) A.toCut2.S [] && decide (B.hregs.map (·.2)).Nodup &&
    A.rs.all (fun q => sv (infer [(j, x)] [] A.toCut B.toCut A.toCut2.S) q.1 == .var q.1) &&
    B.aliases.all fun q => aliasOkL (infer [(j, x)] [] A.toCut B.toCut A.toCut2.S) A.toCut B.toCut q ||
      aliasKept (infer [(j, x)] [] A.toCut B.toCut A.toCut2.S) A B q

/-- A leaf at `B` whose heap is one more range than `A`'s, the first ones `A`'s through the edge's substitution. -/
def addOkHE (σ0 : List (Nat × Sym)) (A B : Cut2H) (S : SState) : Bool :=
  B.heap.length == A.heap.length + 1 && B.hregs.isEmpty && nextOkH σ0 A { B with heap := B.heap.dropLast } S

/-- Each word of `lw` a load of itself, `⟨r, o, 8, load r o 8⟩`, inside its region of `rs`. -/
def selfLoadOk (rs : List (Nat × Nat)) (lw : List Write) : Bool :=
  lw.all fun w => w.n == 8 && w.v == .load w.r w.off 8 && (rs[w.r]?).any fun q => decide (w.off + 8 ≤ q.2)

/-- The entry's ghosts with label `j` of `labs` at ghost `a + j`. -/
def entryGL [Labels] (m0 : MachineData) (fsz : Nat) (labs : List (Label × Nat)) (a : Nat) (j : Nat) : BitVec 64 :=
  if h : a ≤ j ∧ j - a < labs.length then (Labels.label labs[j - a].1).toBitVec else fixedG m0 fsz j

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **An element carved where elements of other heap ranges are placed**: region `(j, n)` at `x` inside heap range
`h`; the placed ones stay. -/
theorem At2H.carveHD (hA : At2H k m0 fsz O A P g st) (j n h : Nat) (x : Sym) (hok : carveOkD A B j n h x = true)
    {y : BitVec 64 × Nat} (hy : (A.H k g st.data)[h]? = some y)
    (hel : Within (carveG A B j x (A.envAt k g st.data) j) n y.1 y.2)
    (hP : P' (carveG A B j x (A.envAt k g st.data)) st.data) :
    At2H k m0 fsz O B P' (carveG A B j x (A.envAt k g st.data)) st := by
  simp only [carveOkD, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hi, hrs⟩, hh⟩, hlt⟩, he⟩, hnd⟩, hfix⟩, hal⟩ := hok
  have he' := he
  simp only [edgeOk2H, Bool.and_eq_true] at he'
  obtain ⟨-, hho⟩ := he'
  simp only [hregsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hho
  obtain ⟨⟨⟨-, hall⟩, hpos⟩, -⟩ := hho
  let g' := carveG A B j x (A.envAt k g st.data)
  -- `A`'s regions keep their places
  have hreg : ∀ r < A.rs.length, (B.regions g')[r]? = (A.regions g)[r]? := fun r hr => by
    rw [Cut.regions_get, Cut.regions_get, hrs, List.getElem?_append_left hr]
    cases hq : A.rs[r]? with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      have hq' := List.all_eq_true.mp hfix q (List.mem_of_getElem? hq)
      simp only [beq_iff_eq] at hq'
      show (sv _ q.1).eval _ = _
      rw [hq']
      rfl
  have hel' : ∀ q ∈ B.hregs, ∀ b n', (B.regions g')[q.1]? = some (b, n') →
      ∃ x, (A.H k g st.data)[q.2]? = some x ∧ Within b n' x.1 x.2 := by
    intro q hq b n' hb
    rw [hh] at hq
    rcases List.mem_append.mp hq with hq | hq
    · have hq1 := List.all_eq_true.mp hlt q hq
      simp only [decide_eq_true_eq] at hq1
      rw [hreg q.1 hq1] at hb
      exact hA.hin q hq b n' hb
    · rw [List.mem_singleton] at hq
      subst hq
      dsimp only at hb ⊢
      rw [Cut.regions_get, hrs, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hb
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨y, hy, hel⟩
  refine hA.next hA.m (hA.pc.trans (by rw [hi])) he hel' (fun r1 r2 b1 b2 n1 n2 h1' h2' hne hb1 hb2 => ?_)
    (fun q hq => ?hal) hP
  case hal =>
    have hq' := List.all_eq_true.mp hal q hq
    simp only [Bool.or_eq_true] at hq'
    rcases hq' with hq' | hq'
    · exact aliasL_of (fun _ _ => rfl) hq'
    · simp only [aliasKept, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
      obtain ⟨⟨hlt', hlk⟩, ht⟩ := hq'
      have hev := tsub_eval (B := B.toCut) (d' := st.data) (ret' := (Host.addrOf (k + B.ret)).toBitVec)
        (fun _ _ => rfl : GOk (infer [(j, x)] [] A.toCut B.toCut A.toCut2.S) [] (A.envAt k g st.data) g') ht
      have hA' := hA.m.aliases q.1 q.2.1 q.2.2 hlk
      obtain ⟨p, hp⟩ : ∃ p, A.rs[q.2.1]? = some p := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hra : (A.regions g)[q.2.1]? = some (g p.1, p.2) := by rw [Cut.regions_get, hp]; rfl
      have hrb : (B.regions g')[q.2.1]? = some (g p.1, p.2) := by rw [hreg _ hlt', hra]
      have e1 : (A.envAt k g st.data).base q.2.1 = g p.1 := Env.base_eq hra
      have e2 : (B.envAt k g' st.data).base q.2.1 = g p.1 := Env.base_eq hrb
      show q.1.eval (B.envAt k g' st.data) = _
      rw [e2]
      exact hev.trans (hA'.trans (by rw [e1]))
  have hq : ∀ r b n, B.rs.length - B.hregs.length ≤ r → (B.regions g')[r]? = some (b, n) →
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
      exact ⟨q, hq, rfl, hn, hel' q hq b n hb⟩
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

/-- **A leaf at a cut with one more heap range**, `B`'s first ranges `A`'s through the edge's substitution
(`addOkHE`): `leafAddH`'s facts over `B`'s first ranges. -/
theorem leafAddHE (hA : At2H k m0 fsz O A P g st) {σ0 : List (Nat × Sym)} {cs : List (SBool × Bool)}
    (hok : addOkHE σ0 A B S = true) {Q : MachineState → Prop}
    (hQ : ∀ st', Match (A.envAt k g st.data) S st'.data → CondsOk (A.envAt k g st.data) cs →
      ∀ (x : BitVec 64) (l : Nat),
        (B.H k (edgeG σ0 A B S (A.envAt k g st.data)) st'.data).getLast? = some (x, l) →
      NoWrap x l ∧ Mapped st'.data.dmem x l ∧ (0 < l → ∀ o ∈ O, Apart x l o.1 o.2) ∧
      (∀ y ∈ heapOf B.heap.dropLast (B.envAt k (edgeG σ0 A B S (A.envAt k g st.data)) st'.data),
        SepH y.1 y.2 x l) ∧
      (∀ (r : Nat) (b : BitVec 64) (n : Nat),
        (B.regions (edgeG σ0 A B S (A.envAt k g st.data)))[r]? = some (b, n) → SepH b n x l) ∧
      P' (edgeG σ0 A B S (A.envAt k g st.data)) st'.data ∧
      (At2H k m0 fsz O B P' (edgeG σ0 A B S (A.envAt k g st.data)) st' → Q st')) :
    ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .at B.i⟩ st' → Eventually (stepX) Q st' := by
  simp only [addOkHE, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨hlen, hr⟩, hok⟩ := hok
  have hB : B.heap.dropLast ++ [newH B] = B.heap := by
    rcases List.eq_nil_or_concat B.heap with h | ⟨L, b, h⟩
    · rw [h] at hlen
      simp at hlen
    · unfold newH
      rw [h]
      simp
  refine leafToH hA hok (P' := P') (Q := Q) fun st' hm hc => ?_
  obtain ⟨hnw, hmap, hO, hsep, hreg, hP, hq⟩ := hQ st' hm hc
    ((newH B).1.eval (B.envAt k (edgeG σ0 A B S (A.envAt k g st.data)) st'.data))
    ((newH B).2.eval (B.envAt k (edgeG σ0 A B S (A.envAt k g st.data)) st'.data)).toNat (by
    unfold Cut2H.H
    rw [← hB, heapOf_append]
    simp [heapOf])
  refine ⟨fun q hq => ?_, hP, fun hB' => hq (at2H_cut (Cut2H.with_heap hB.symm hr)
    (At2H.addHeap hB' hr (e := newH B) rfl hnw hmap hO hsep hreg hP))⟩
  have hq' : q ∈ B.hregs := hq
  rw [hr] at hq'
  cases hq'

theorem entryGL_low {m0 : MachineData} {fsz : Nat} {labs : List (Label × Nat)} {a j : Nat} (ha : 18 ≤ a)
    (hj : j < 18) : entryGL m0 fsz labs a j = fixedG m0 fsz j := by
  unfold entryGL
  rw [dite_eq_right (by omega)]

/-- **The entry with label regions at ghosts `a + j`**: `At2.entry2` for `Cut2.entryL`. -/
theorem At2.entry2L {k : Nat} {m0 : MachineData} {fsz : Nat} {rest : List (Nat × Nat)} {labs : List (Label × Nat)}
    {a : Nat} {lw : List Write} {ret : Nat} {O : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop}
    (ha : 18 ≤ a) (hwf : ((Cut2.entryL fsz rest labs a lw ret).envAt k (entryGL m0 fsz labs a) m0).WF)
    (hk : ∀ w ∈ lw, ∀ i < w.n, m0.dmem.get? (((Cut2.entryL fsz rest labs a lw ret).envAt k (entryGL m0 fsz labs a)
      m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval ((Cut2.entryL fsz rest labs a lw ret).envAt k (entryGL m0 fsz labs a) m0)) i))
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      ((Cut2.entryL fsz rest labs a lw ret).regions (entryGL m0 fsz labs a))[r]? =
      some (b, n) → ∀ o ∈ O, Apart b n o.1 o.2) (honw : ∀ o ∈ O, NoWrap o.1 o.2)
    (hP : P (entryGL m0 fsz labs a) m0) :
    At2 k m0 fsz O (Cut2.entryL fsz rest labs a lw ret) P (entryGL m0 fsz labs a) ⟨m0, Host.addrOf k⟩ := by
  let c := Cut2.entryL fsz rest labs a lw ret
  let g := entryGL m0 fsz labs a
  have hlow : ∀ j < 18, g j = fixedG m0 fsz j := fun j hj => entryGL_low ha hj
  have hb : g 17 + BitVec.ofNat 64 fsz = rspOf m0 := by
    rw [hlow 17 (by decide)]
    exact BitVec.sub_add_cancel _ _
  have hmap : Mapped m0.dmem (rspOf m0) 8 := fun i hi => by
    have := hwf.mapped 0 _ _ rfl (fsz + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, hb] at this
  have hfix : Fixed m0 fsz g := ⟨fun r => (hlow r.idx (by cases r <;> decide)).trans (fixedG_reg m0 fsz r),
    hlow 16 (by decide), hb⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun p hp => ?_) (fun w hw i hi => ?_) (fun p hp => ?_)
    (fun p hp => (by cases hp)), Kept.refl _, rfl, SameOutside.refl _ _, hout, honw, fun r hr => (by cases hr), hP⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    by_cases hr : r = .rsp
    · subst hr
      show rspOf m0 = (Sym.ptr 0 (fsz : Int)).eval _
      rw [eval_ptr (sz := fsz + 8) rfl fsz, hb]
    · simp only [show (r == Reg64.rsp) = false by cases r <;> first | rfl | exact absurd rfl hr, Bool.false_eq_true,
        ite_false]
      split
      · rename_i j hj
        obtain ⟨n, hn⟩ := findVar_spec hj
        show m0.regs.get64 r = ((c.regions g)[j + 1]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
        rw [Cut.regions_get]
        simp only [c, Cut2.entryL, Cut.entry, List.getElem?_cons_succ, hn, Option.map_some, Option.getD_some]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hlow r.idx (by cases r <;> decide)]
        exact (fixedG_reg m0 fsz r).symm
      · show m0.regs.get64 r = g r.idx
        rw [hlow r.idx (by cases r <;> decide)]
        exact (fixedG_reg m0 fsz r).symm
  · simp only [Cut2.entryL, List.mem_cons] at hw
    rcases hw with rfl | hw
    · simp only at hi ⊢
      show m0.dmem.get? (g 17 + BitVec.ofNat 64 (fsz + i)) = some (byteOf (g 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hb, hfix.ret]
      exact get?_of_word hmap hi
    · exact hk w hw i hi
  · simp only [Cut2.entryL, List.mem_mapIdx] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    show ((c.regions g)[1 + rest.length + j]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get]
    simp only [c, Cut2.entryL, Cut.entry]
    rw [show 1 + rest.length + j = rest.length + j + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), show rest.length + j - rest.length = j by omega,
      List.getElem?_mapIdx, List.getElem?_eq_getElem hj]
    simp only [Option.map_some, Option.getD_some]
    show entryGL m0 fsz labs a (a + j) = _
    unfold entryGL
    rw [dite_eq_left ⟨by omega, by omega⟩]
    simp only [show a + j - a = j by omega]

/-- **The entry with label regions** as an `At2H` (no heap range): `At2.entry2L`. -/
theorem entryOL {rest : List (Nat × Nat)} {labs : List (Label × Nat)} {a : Nat} {lw : List Write} {ret : Nat}
    (ha : 18 ≤ a) (hwf : ((Cut2.entryL fsz rest labs a lw ret).envAt k (entryGL m0 fsz labs a) m0).WF)
    (hk : ∀ w ∈ lw, ∀ i < w.n, m0.dmem.get? (((Cut2.entryL fsz rest labs a lw ret).envAt k (entryGL m0 fsz labs a)
      m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval ((Cut2.entryL fsz rest labs a lw ret).envAt k (entryGL m0 fsz labs a) m0)) i))
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), ((Cut2.entryL fsz rest labs a lw ret).regions
      (entryGL m0 fsz labs a))[r]? = some (b, n) → ∀ o ∈ O, Apart b n o.1 o.2) (honw : ∀ o ∈ O, NoWrap o.1 o.2) :
    At2H k m0 fsz O { toCut2 := Cut2.entryL fsz rest labs a lw ret } (fun _ _ => True) (entryGL m0 fsz labs a)
      ⟨m0, Host.addrOf k⟩ := by
  refine At2H.ofAt2 (At2.entry2L ha hwf hk ?_ ?_ trivial) rfl (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
    List.Pairwise.nil
  · exact fun r b n hb o ho => hout r b n hb o ((List.mem_append.mp ho).resolve_right fun h =>
      absurd h List.not_mem_nil)
  · exact fun o ho => honw o ((List.mem_append.mp ho).resolve_right fun h => absurd h List.not_mem_nil)

/-- **A word read back as itself**: `⟨r, o, 8, load r o 8⟩` holds in any environment of the machine's memory whose
region `r` is mapped and holds the word. -/
theorem self_word {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {r o : Nat} {b : BitVec 64} {n : Nat} (hr : R[r]? = some (b, n)) (hmap : Mapped d.dmem b n) (ho : o + 8 ≤ n)
    {i : Nat} (hi : i < 8) :
    d.dmem.get? ((Env.ofMachine d R vars ret).base r + BitVec.ofNat 64 (o + i)) =
      some (byteOf ((Sym.load r o 8).eval (Env.ofMachine d R vars ret)) i) := by
  have hb : (Env.ofMachine d R vars ret).base r = b := Env.base_eq hr
  have hm8 : Mapped d.dmem (b + BitVec.ofNat 64 o) 8 := fun t ht => by
    rw [← add_ofNat_add]
    exact hmap (o + t) (by omega)
  rw [hb, show (Sym.load r o 8).eval (Env.ofMachine d R vars ret) = (Env.ofMachine d R vars ret).load r o 8 from rfl,
    load_eq hr hmap ho, add_ofNat_add]
  exact get?_of_word hm8 hi

/-- **The entry with its definitions as known words** (`selfLoadOk`: each `⟨r, o, 8, load r o 8⟩`). -/
theorem entryOD {rest : List (Nat × Nat)} {lw : List Write} {ret : Nat}
    (hwf : ((Cut2.entry fsz rest [] lw ret).envAt k (entryG m0 fsz []) m0).WF)
    (hlw : selfLoadOk ((17, fsz + 8) :: rest) lw = true)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), ((Cut2.entry fsz rest [] lw ret).regions (entryG m0 fsz []))[r]? =
      some (b, n) → ∀ o ∈ O, Apart b n o.1 o.2) (honw : ∀ o ∈ O, NoWrap o.1 o.2) :
    At2H k m0 fsz O { toCut2 := Cut2.entry fsz rest [] lw ret } (fun _ _ => True) (entryG m0 fsz [])
      ⟨m0, Host.addrOf k⟩ := by
  refine At2H.ofAt2 (At2.entry2 hwf (fun w hw i hi => ?_) ?_ ?_ trivial) rfl (fun _ hx => nomatch hx)
    (fun _ hx => nomatch hx) List.Pairwise.nil
  · have h := List.all_eq_true.mp hlw w hw
    simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, hv⟩, q, hq, hle⟩ := h
    rw [hn] at hi
    have hr : ((Cut2.entry fsz rest [] lw ret).regions (entryG m0 fsz []))[w.r]? =
        some (entryG m0 fsz [] q.1, q.2) := by
      rw [Cut.regions_get]
      simp only [Cut2.entry, Cut.entry, List.mapIdx_nil, List.append_nil]
      rw [hq]
      rfl
    have hmap : Mapped m0.dmem (entryG m0 fsz [] q.1) q.2 := fun t ht => hwf.mapped w.r _ _ hr t ht
    rw [hv]
    exact self_word hr hmap hle hi
  · exact fun r b n hb o ho => hout r b n hb o ((List.mem_append.mp ho).resolve_right fun h =>
      absurd h List.not_mem_nil)
  · exact fun o ho => honw o ((List.mem_append.mp ho).resolve_right fun h => absurd h List.not_mem_nil)

end

namespace V

open X86 X86.Alloc X86.AllocModel X86.Pilot

variable [XHostV] {k fsz : Nat} {m0 : MachineData}

theorem entry_regionsD {rest : List (Nat × Nat)} {lw : List Write} {ret : Nat} :
    ((Cut2.entry fsz rest [] lw ret).envAt k (entryG m0 fsz []) m0).regions = entryCells m0 fsz rest := by
  simp only [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, Cut2.entry, Cut.entry, List.mapIdx_nil,
    List.append_nil, entryCells]

variable [AllocModel] in
/-- **The entry from views with definitions as known words** (`At2H.entryV` for `Cut2.entry fsz rest [] lw`,
`selfLoadOk`). -/
theorem At2H.entryVD {O : List (BitVec 64 × Nat)} {rest : List (Nat × Nat)} {lw : List Write} {ret : Nat}
    {ro : List Rng} (hS : Sep m0.dmem (entryCells m0 fsz rest) ro) (hpos : ∀ c ∈ rest, 0 < c.2)
    (hlw : selfLoadOk ((17, fsz + 8) :: rest) lw = true)
    (hO : ∀ c ∈ entryCells m0 fsz rest, ∀ o ∈ O, Apart c.1 c.2 o.1 o.2) (honw : ∀ o ∈ O, NoWrap o.1 o.2) :
    At2H k m0 fsz O { toCut2 := Cut2.entry fsz rest [] lw ret } (fun _ _ => True) (entryG m0 fsz [])
      ⟨m0, Host.addrOf k⟩ := by
  have hp : ∀ c ∈ entryCells m0 fsz rest, 0 < c.2 := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_cons.mp hp with rfl | hp
    · dsimp only; omega
    · exact hpos p hp
  refine entryOD (Env.wf_of ?_ ?_) hlw (fun r b n hb o ho => ?_) honw
  · rw [entry_regionsD]
    exact allOf_of_forall fun c hc => ⟨hS.map c (List.mem_append_left _ hc), hS.nw c (List.mem_append_left _ hc)⟩
  · rw [entry_regionsD]
    exact hS.pw.imp_of_mem fun ha hb h => h.apart (hp _ ha) (hp _ hb)
  · have hb' : (entryCells m0 fsz rest)[r]? = some (b, n) := by
      rw [← entry_regionsD (k := k) (ret := ret) (lw := lw)]
      exact hb
    exact hO _ (List.mem_of_getElem? hb') o ho

end V

end

end X86.Auto
