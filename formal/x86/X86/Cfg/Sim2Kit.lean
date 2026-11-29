module

public import X86.Cfg.Sim2Call

/-!
# Symbolic cuts, phase 2: the kit

- `Cut2.entry`, `entryG`, `At2.entry2`: the entry, label regions placed at their labels.
- `fresh2_alloc`: a region a callee allocated or moved, new at the call.
- `ptrAt`, `At2.arg`, `At2.argsApart`, `apart_sub`: a callee's precondition over the caller's regions.
- `Cfg.spec`: a function as a table of cuts and a measure.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-! ## The entry -/

/-- The entry's cut: `Cut.entry`'s regions `rest`, then label regions `(l, size)` (the `j`th's base ghost `18 + j`),
their words `lw`. -/
def Cut2.entry (fsz : Nat) (rest : List (Nat × Nat)) (labs : List (Label × Nat)) (lw : List Write) (ret : Nat := 0) :
    Cut2 :=
  { Cut.entry fsz (rest ++ labs.mapIdx fun j q => (18 + j, q.2)) ret with
    words := ⟨0, fsz, 8, .var 16⟩ :: lw
    labels := labs.mapIdx fun j q => (q.1, 1 + rest.length + j) }

/-- The entry's ghosts: the fixed ones, label `j`'s base (ghost `18 + j`) its label. -/
def entryG [Labels] (m0 : MachineData) (fsz : Nat) (labs : List (Label × Nat)) (j : Nat) : BitVec 64 :=
  if h : 18 ≤ j ∧ j - 18 < labs.length then (Labels.label labs[j - 18].1).toBitVec else fixedG m0 fsz j

section
variable [Host]

theorem entryG_low {m0 : MachineData} {fsz : Nat} {labs : List (Label × Nat)} {j : Nat} (hj : j < 18) :
    entryG m0 fsz labs j = fixedG m0 fsz j := by
  unfold entryG
  rw [dite_eq_right (by omega)]

/-- **The entry**: the caller's state at the function's address is at the entry cut, given the environment's
well-formedness, the label words' bytes, the regions apart from the outer ranges and the function's facts. -/
theorem At2.entry2 {k : Nat} {m0 : MachineData} {fsz : Nat} {rest : List (Nat × Nat)} {labs : List (Label × Nat)}
    {lw : List Write} {ret : Nat} {O : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hwf : ((Cut2.entry fsz rest labs lw ret).envAt k (entryG m0 fsz labs) m0).WF)
    (hk : ∀ w ∈ lw, ∀ i < w.n, m0.dmem.get? (((Cut2.entry fsz rest labs lw ret).envAt k (entryG m0 fsz labs) m0).base
      w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval ((Cut2.entry fsz rest labs lw ret).envAt k (entryG m0 fsz labs) m0)) i))
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      ((Cut2.entry fsz rest labs lw ret).regions (entryG m0 fsz labs))[r]? =
      some (b, n) → ∀ o ∈ O, Apart b n o.1 o.2) (honw : ∀ o ∈ O, NoWrap o.1 o.2) (hP : P (entryG m0 fsz labs) m0) :
    At2 k m0 fsz O (Cut2.entry fsz rest labs lw ret) P (entryG m0 fsz labs) ⟨m0, Host.addrOf k⟩ := by
  let c := Cut2.entry fsz rest labs lw ret
  let g := entryG m0 fsz labs
  have hlow : ∀ j < 18, g j = fixedG m0 fsz j := fun j hj => entryG_low hj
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
        simp only [c, Cut2.entry, Cut.entry, List.getElem?_cons_succ, hn, Option.map_some, Option.getD_some]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hlow r.idx (by cases r <;> decide)]
        exact (fixedG_reg m0 fsz r).symm
      · show m0.regs.get64 r = g r.idx
        rw [hlow r.idx (by cases r <;> decide)]
        exact (fixedG_reg m0 fsz r).symm
  · simp only [Cut2.entry, List.mem_cons] at hw
    rcases hw with rfl | hw
    · simp only at hi ⊢
      show m0.dmem.get? (g 17 + BitVec.ofNat 64 (fsz + i)) = some (byteOf (g 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hb, hfix.ret]
      exact get?_of_word hmap hi
    · exact hk w hw i hi
  · simp only [Cut2.entry, List.mem_mapIdx] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    show ((c.regions g)[1 + rest.length + j]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get]
    simp only [c, Cut2.entry, Cut.entry]
    rw [show 1 + rest.length + j = rest.length + j + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), show rest.length + j - rest.length = j by omega,
      List.getElem?_mapIdx, List.getElem?_eq_getElem hj]
    simp only [Option.map_some, Option.getD_some]
    show entryG m0 fsz labs (18 + j) = _
    unfold entryG
    rw [dite_eq_left ⟨by omega, by omega⟩]
    simp only [show 18 + j - 18 = j by omega]


variable {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}

/-! ## A new region from a callee -/

/-- **A region a callee allocated or moved**, `B`'s only new one (index `p`): data memory after the call, not wrapping,
each byte not data memory before the call or in a region `drop` of `A` the callee freed; apart from each outer range
that was data memory at the entry (positive), or given apart. `B`'s regions are not empty (`posOk`). -/
theorem fresh2_alloc (hA : At2 k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st1.data)
    {σ : List (Nat × Sym)} {ex : List Nat} {p : Nat} {drop : List Nat} {g' : Nat → BitVec 64}
    (hv : GOk σ ex (A.envAt k g st.data) g') (hinh : inherits σ ex A.toCut B.toCut p = true)
    (hdrop : ∀ r ∈ drop, ∀ r2 < p, rmap σ ex A.toCut B.toCut r2 ≠ some r) (hdb : drop.all (A.born.contains ·) = true)
    (hlen : B.rs.length = p + 1) (hpos : B.rs.all (fun q => decide (0 < q.2)) = true) {d2 : MachineData}
    {b : BitVec 64} {n : Nat} (hb : (B.regions g')[p]? = some (b, n)) (hmap : Mapped d2.dmem b n) (hnw : NoWrap b n)
    (hnew : ∀ i < n, st1.data.dmem.get? (b + BitVec.ofNat 64 i) = none ∨
      InDrop (A.envAt k g st.data) drop (b + BitVec.ofNat 64 i))
    (hO : ∀ o ∈ O, (0 < o.2 ∧ Mapped m0.dmem o.1 o.2) ∨ Apart b n o.1 o.2) : Fresh2 m0 d2 O B g' p := by
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept hA.wf
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hposB : ∀ r b n, (B.regions g')[r]? = some (b, n) → 0 < n := fun r b n h => by
    rw [Cut.regions_get] at h
    cases hq : B.rs[r]? with
    | none => rw [hq] at h; cases h
    | some q =>
      rw [hq] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have := List.all_eq_true.mp hpos q (List.mem_of_getElem? hq)
      simpa using this
  have hn : 0 < n := hposB p b n hb
  -- a byte of the new region was not data memory at the entry
  have hnone0 : ∀ i < n, m0.dmem.get? (b + BitVec.ofNat 64 i) = none := fun i hi => by
    rcases hnew i hi with h | h
    · cases h0 : m0.dmem.get? (b + BitVec.ofNat 64 i) with
      | none => rfl
      | some x =>
        have := hk01 _ (by rw [h0]; rfl)
        rw [h] at this
        cases this
    · exact inDrop_born hA hdb h
  intro r hr b' n' hb'
  have hrp : r = p := by
    rcases Nat.lt_or_ge r (p + 1) with h | h
    · omega
    · rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb'
      cases hb'
  subst hrp
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 => ?_, fun o ho => ?_, fun _ => hnone0⟩
  · have hr2 : r2 < r := by
      rcases Nat.lt_or_ge r2 (r + 1) with h | h
      · omega
      · rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb2
        cases hb2
    obtain ⟨r2', nA, hm2, hA2, hs⟩ := inherited hv hinh hr2 hb2
    by_cases hap : Apart b n b2 n2
    · exact hap
    · exfalso
      obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn (hposB r2 b2 n2 hb2) hap
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
      have hmj : (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
        rw [hj']
        exact hk1 _ (hA.wf.mapped r2' b2 nA hA2 j (by omega))
      rcases hnew i hi with h | h
      · rw [h] at hmj
        cases hmj
      · obtain ⟨rd, hrd, bd, nd, hbd, h5, h6⟩ := h
        have := same_region hA.wf hbd hA2 ⟨h5, h6⟩ ⟨h3, by omega⟩
        subst this
        exact hdrop rd hrd r2 hr2 hm2
  · rcases hO o ho with ⟨ho0, hom⟩ | h
    · by_cases hap : Apart b n o.1 o.2
      · exact hap
      · exfalso
        obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn ho0 hap
        obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
        obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
        have := hom j hj
        rw [← hj', hnone0 i hi] at this
        cases this
    · exact h

/-! ## A callee's precondition -/

/-- Register `r` of the leaf points at bytes `[o, o + len)` of region `j`. -/
def ptrAt (A : Cut) (S : SState) (r : Reg64) (j o len : Nat) : Bool :=
  S.reg r == some (.ptr j o) && decide (o + len ≤ sizeAt A j) && decide (0 < len)

/-- **A pointer argument**: its value, data memory, not wrapping, apart from the outer ranges. -/
theorem At2.arg (hA : At2 k m0 fsz O A P g st) {d1 : MachineData} (hm : Match (A.envAt k g st.data) S d1) {r : Reg64}
    {j o len : Nat} (h : ptrAt A.toCut S r j o len = true) :
    d1.regs.get64 r = (A.envAt k g st.data).base j + BitVec.ofNat 64 o ∧ Mapped d1.dmem (d1.regs.get64 r) len ∧
      NoWrap (d1.regs.get64 r) len ∧ ∀ q ∈ O, Apart (d1.regs.get64 r) len q.1 q.2 := by
  simp only [ptrAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hs, hsz⟩, hl⟩ := h
  obtain ⟨⟨b, n⟩, hb⟩ : ∃ q, (A.regions g)[j]? = some q := by
    cases h : (A.regions g)[j]? with
    | none =>
      rw [Cut.regions_get] at h
      have : sizeAt A.toCut j = 0 := by
        unfold sizeAt
        cases h' : A.rs[j]? with
        | none => rfl
        | some _ => rw [h'] at h; cases h
      omega
    | some q => exact ⟨q, rfl⟩
  have hn := sizeAt_of hb
  have hnw := hA.wf.noWrap j b n hb
  have hval : d1.regs.get64 r = b + BitVec.ofNat 64 o := by
    rw [hm.regs r _ hs]
    show (A.envAt k g st.data).base j + BitVec.ofInt 64 (o : Int) = _
    rw [Env.base_eq (env := A.envAt k g st.data) hb, BitVec.ofInt_natCast]
  have hk := hm.kept hA.wf
  rw [hval, Env.base_eq (env := A.envAt k g st.data) hb]
  have hmapA : Mapped st.data.dmem b n := fun i hi => hA.wf.mapped j b n hb i hi
  refine ⟨rfl, (hmapA.of_kept hk).shift (by omega), NoWrap.shift hnw (by omega) hl, fun q hq => ?_⟩
  have hap := hA.outer j b n hb q hq
  unfold Apart at hap ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **Two pointer arguments apart**: in different regions, or apart in one. -/
theorem At2.argsApart (hA : At2 k m0 fsz O A P g st) {d1 : MachineData} (hm : Match (A.envAt k g st.data) S d1)
    {r1 r2 : Reg64} {j1 o1 n1 j2 o2 n2 : Nat} (h1 : ptrAt A.toCut S r1 j1 o1 n1 = true)
    (h2 : ptrAt A.toCut S r2 j2 o2 n2 = true)
    (hd : (j1 != j2 || decide (o1 + n1 ≤ o2) || decide (o2 + n2 ≤ o1)) = true) :
    Apart (d1.regs.get64 r1) n1 (d1.regs.get64 r2) n2 := by
  obtain ⟨hv1, -, hn1, -⟩ := hA.arg hm h1
  obtain ⟨hv2, -, hn2, -⟩ := hA.arg hm h2
  simp only [ptrAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2
  have s1 : ∃ b n, (A.regions g)[j1]? = some (b, n) ∧ o1 + n1 ≤ n := by
    cases h : (A.regions g)[j1]? with
    | none =>
      rw [Cut.regions_get] at h
      have : sizeAt A.toCut j1 = 0 := by
        unfold sizeAt
        cases h' : A.rs[j1]? with
        | none => rfl
        | some _ => rw [h'] at h; cases h
      omega
    | some q => exact ⟨q.1, q.2, rfl, by rw [← sizeAt_of h]; exact h1.1.2⟩
  have s2 : ∃ b n, (A.regions g)[j2]? = some (b, n) ∧ o2 + n2 ≤ n := by
    cases h : (A.regions g)[j2]? with
    | none =>
      rw [Cut.regions_get] at h
      have : sizeAt A.toCut j2 = 0 := by
        unfold sizeAt
        cases h' : A.rs[j2]? with
        | none => rfl
        | some _ => rw [h'] at h; cases h
      omega
    | some q => exact ⟨q.1, q.2, rfl, by rw [← sizeAt_of h]; exact h2.1.2⟩
  obtain ⟨b1, m1, hb1, hs1⟩ := s1
  obtain ⟨b2, m2, hb2, hs2⟩ := s2
  have w1 := hA.wf.noWrap j1 b1 m1 hb1
  have w2 := hA.wf.noWrap j2 b2 m2 hb2
  rw [hv1, hv2, Env.base_eq (env := A.envAt k g st.data) hb1, Env.base_eq (env := A.envAt k g st.data) hb2]
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hd
  by_cases hj : j1 = j2
  · subst hj
    rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    omega
  · have := hA.wf.disjoint j1 j2 b1 b2 m1 m2 hj hb1 hb2
    omega

omit [Host] in
/-- A range apart from another is apart from a range inside it. -/
theorem apart_sub {a b x : BitVec 64} {n m kk : Nat} (h : Apart a n b m) (h1 : b.toNat ≤ x.toNat)
    (h2 : x.toNat + kk ≤ b.toNat + m) : Apart a n x kk := by
  unfold Apart at h ⊢
  omega

/-! ## A function as a table of cuts -/

/-- **A function by its cuts**: from each cut `node j`, with its facts `fact j`, the machine reaches `Q` or another cut
of smaller measure `μ`. -/
theorem Cfg.spec (node : Nat → Cut2) (fact : Nat → (Nat → BitVec 64) → MachineData → Prop)
    (μ : Nat → (Nat → BitVec 64) → MachineData → Nat) {Q : MachineState → Prop}
    (step : ∀ j g st, At2 k m0 fsz O (node j) (fact j) g st → Eventually (step1 Host.exe) (fun st' => Q st' ∨
      ∃ j' g', At2 k m0 fsz O (node j') (fact j') g' st' ∧ μ j' g' st'.data < μ j g st.data) st)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState} (h : At2 k m0 fsz O (node j) (fact j) g st) :
    Eventually (step1 Host.exe) Q st :=
  Sym.loop (fun n st => ∃ j g, n = μ j g st.data ∧ At2 k m0 fsz O (node j) (fact j) g st)
    (fun _ st ⟨j, g, hn, h⟩ => X86.Eventually.mono (step j g st h) fun _ h' => h'.imp id fun ⟨j', g', h2, hlt⟩ =>
      ⟨_, hn ▸ hlt, j', g', rfl, h2⟩) ⟨j, g, rfl, h⟩

/-- An edge of the table: the target cut, of smaller rank. -/
theorem Cfg.to {node : Nat → Cut2} {fact : Nat → (Nat → BitVec 64) → MachineData → Prop}
    {μ : Nat → (Nat → BitVec 64) → MachineData → Nat} {Q : MachineState → Prop} {j j' : Nat} {g g' : Nat → BitVec 64}
    {st st' : MachineState} (h : At2 k m0 fsz O (node j') (fact j') g' st')
    (hlt : μ j' g' st'.data < μ j g st.data) :
    Q st' ∨ ∃ j' g', At2 k m0 fsz O (node j') (fact j') g' st' ∧ μ j' g' st'.data < μ j g st.data :=
  .inr ⟨j', g', h, hlt⟩

end

end

end X86.Cfg
