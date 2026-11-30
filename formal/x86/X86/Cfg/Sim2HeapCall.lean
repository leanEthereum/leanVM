module

public import X86.Cfg.Sim2Heap

/-!
# Symbolic cuts with heap ranges: calls

`At2H.call`: a call leaf, the callee's contract, then the cut `B` after it. The check `callOk2H` is `callOk2` with no
new region, no copy and no freed region; the callee's ranges and the leaf's writes covered by `B`'s dirty ranges or by
the heap (`coveredH`); `B`'s first heap entries `A`'s (`hsub` over a prefix), its further ones the callee's fresh blocks
`X`; `B` without element regions. What the callee did is `CallEffH`: memory outside its ranges, the outer ranges and
`X` as it was, `Saved`, each block of `X` not data memory before the call and data memory after it, not wrapping,
apart from the outer ranges and from each other. `CallEffH.one` builds it for one block (an allocation, a
`Vec::from_elem`), `CallEffH.nil` for none.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

theorem heapOf_append [Labels] (l1 l2 : List (Sym × Sym)) (env : Env) :
    heapOf (l1 ++ l2) env = heapOf l1 env ++ heapOf l2 env := List.map_append

theorem heapOf_split [Labels] (l : List (Sym × Sym)) (n : Nat) (env : Env) :
    heapOf l env = heapOf (l.take n) env ++ heapOf (l.drop n) env := by
  rw [← heapOf_append, List.take_append_drop]

/-- A call leaf's edge to `B`: results `res` and `resM`, the callee's ranges `clim`, `B`'s heap `A`'s then fresh
blocks. -/
def callOk2H (σ0 : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2H)
    (S : SState) (lim clim : List (Nat × Nat × Nat)) : Bool :=
  let ex := exOf res resM
  let σ := infer σ0 ex A.toCut B.toCut S
  σ.all (fun q => decide (18 ≤ q.1)) && ex.all (fun j => decide (18 ≤ j)) &&
    B.regs.all (cregOk2 σ res ex A.toCut B.toCut S) &&
    B.words.all (cwordOk2 σ res resM A.toCut B.toCut S clim [] B.rs.length) &&
    inherits σ ex A.toCut B.toCut B.rs.length && writesWithin S lim &&
    (A.dirty ++ lim ++ clim).all (coveredH σ ex A B) &&
    bornOk σ ex A.toCut2 B.toCut2 B.rs.length && labelsOk σ ex A.toCut2 B.toCut2 &&
    hsub σ ex A.toCut B.toCut (B.heap.take A.heap.length) A.heap && B.hregs.isEmpty && hregsOk σ ex A B B.rs.length

/-- What a callee did from `d1` to `d2`, its fresh blocks `X`. -/
structure CallEffH (E : Env) (O X : List (BitVec 64 × Nat)) (clim : List (Nat × Nat × Nat)) (d1 d2 : MachineData) :
    Prop where
  frame : SameOutside d1.dmem d2.dmem (fun a => InLim E clim a ∨ InOuter O a ∨ InOuter X a)
  saved : Saved d1 d2
  fresh : ∀ x ∈ X, ∀ i < x.2, d1.dmem.get? (x.1 + BitVec.ofNat 64 i) = none
  map : ∀ x ∈ X, Mapped d2.dmem x.1 x.2
  nw : ∀ x ∈ X, NoWrap x.1 x.2
  apO : ∀ x ∈ X, 0 < x.2 → ∀ o ∈ O, Apart x.1 x.2 o.1 o.2
  pair : X.Pairwise fun x y => SepH x.1 x.2 y.1 y.2

/-- A callee with no fresh block. -/
theorem CallEffH.nil {E : Env} {O : List (BitVec 64 × Nat)} {clim : List (Nat × Nat × Nat)} {d1 d2 : MachineData}
    (hf : SameOutside d1.dmem d2.dmem (fun a => InLim E clim a ∨ InOuter O a)) (hs : Saved d1 d2) :
    CallEffH E O [] clim d1 d2 :=
  ⟨hf.mono fun a h => h.elim .inl fun h => .inr (.inl h), hs, fun _ h => (by cases h), fun _ h => (by cases h),
    fun _ h => (by cases h), fun _ h => (by cases h), List.Pairwise.nil⟩

/-- A callee with one fresh block `[blk, blk + n)`. -/
theorem CallEffH.one {E : Env} {O : List (BitVec 64 × Nat)} {clim : List (Nat × Nat × Nat)} {d1 d2 : MachineData}
    {blk : BitVec 64} {n : Nat}
    (hf : SameOutside d1.dmem d2.dmem (fun a => InLim E clim a ∨ InOuter O a ∨ InRange blk n a)) (hs : Saved d1 d2)
    (hfr : ∀ i < n, d1.dmem.get? (blk + BitVec.ofNat 64 i) = none) (hmap : Mapped d2.dmem blk n) (hnw : NoWrap blk n)
    (hO : 0 < n → ∀ o ∈ O, Apart blk n o.1 o.2) : CallEffH E O [(blk, n)] clim d1 d2 := by
  refine ⟨hf.mono fun a h => ?_, hs, ?_, ?_, ?_, ?_, List.pairwise_singleton _ _⟩
  · rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨_, List.mem_singleton_self _, h⟩)
  all_goals intro x hx; rw [List.mem_singleton] at hx; subst hx
  · exact hfr
  · exact hmap
  · exact hnw
  · exact hO

/-- A data-memory range and a range not data memory are apart, or one is empty. -/
theorem sep_fresh {d : DataMem} {y z : BitVec 64} {m n : Nat} (hy : Mapped d y m)
    (hz : ∀ i < n, d.get? (z + BitVec.ofNat 64 i) = none) : SepH y m z n := by
  by_cases hm : m = 0
  · exact .inl hm
  by_cases hn : n = 0
  · exact .inr (.inl hn)
  refine .inr (.inr ?_)
  by_cases hap : Apart y m z n
  · exact hap
  · exfalso
    obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by omega) (by omega) hap
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
    have := hy i hi
    rw [hj', hz j hj] at this
    cases this

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- The ghosts after a call. -/
abbrev gCH (σ0 : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2H)
    (S : SState) (env : Env) (d2 : MachineData) : Nat → BitVec 64 :=
  gC σ0 res resM A.toCut2 B.toCut2 S env d2

/-- **A call leaf**: the callee's contract, then `B` with the ghosts the results and `infer` give, its heap `A`'s and
the callee's fresh blocks. -/
theorem At2H.call (hA : At2H k m0 fsz O A P g st) {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {lim clim : List (Nat × Nat × Nat)} (hok : callOk2H σ0 res resM A B S lim clim = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEffH (A.envAt k g st.data) O (heapOf (B.heap.drop A.heap.length)
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data)) clim st1.data st2.data ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe)
      (fun st2 => At2H k m0 fsz O B P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOk2H, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfx, hrx⟩, hr⟩, hw⟩, hinh⟩, hlim⟩, hcov⟩, hbo⟩, hlo⟩, hhs⟩, hhe⟩, hho⟩ := hok
  simp only [hregsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hho
  have hnh := hho.1.1.1.1
  refine call_leaf hpc hspec hPc fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨he, hal, hP⟩ := hB st2 hq
  let E := A.envAt k g st.data
  let ex := exOf res resM
  let σ := infer σ0 ex A.toCut B.toCut S
  let g' := gCH σ0 res resM A B S E st2.data
  let X := heapOf (B.heap.drop A.heap.length) (B.envAt k g' st2.data)
  have hv : GOk σ ex E g' := fun j hj => by
    simp only [ex, exOf, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, List.mem_map, not_or,
      not_exists, not_and] at hj
    show gC σ0 res resM A.toCut2 B.toCut2 S E st2.data j = _
    unfold gC
    rw [List.find?_eq_none.mpr fun q hq he => hj.1 q hq (by simpa using he),
      List.find?_eq_none.mpr fun q hq he => hj.2 q hq (by simpa using he)]
  have hk1 := hm.kept hA.wf
  have hk2 := he.saved.2.1
  have hmap1 : ∀ r' b nA, (A.regions g)[r']? = some (b, nA) → Mapped st1.data.dmem b nA :=
    fun r' b nA hb i hi => hk1 _ (hA.wf.mapped r' b nA hb i hi)
  have hmapA : ∀ r' b nA, (A.regions g)[r']? = some (b, nA) → Mapped st2.data.dmem b nA :=
    fun r' b nA hb i hi => hk2 _ (hmap1 r' b nA hb i hi)
  have h1 : heapOf (B.heap.take A.heap.length) (B.envAt k g' st2.data) = A.H k g st.data := hsub_eval hv hhs
  have hH : B.H k g' st2.data = A.H k g st.data ++ X := by
    rw [← h1]
    exact heapOf_split _ _ _
  have hnhA : ∀ r < B.rs.length, ∃ r', rmap σ ex A.toCut B.toCut r = some r' ∧ isH A r' = false :=
    fun r hr => by
      have h := hnh r hr
      split at h
      · rename_i r' hr'
        exact ⟨r', hr', by simpa using h⟩
      · cases h
  have hfr0 : Fresh2 m0 st2.data O B.toCut2 g' B.rs.length := fresh2_none (Nat.le_refl _)
  refine ⟨by rw [hi]; exact hpc2, hA.fixed.of_low fun j hj => ?_,
    wf_inherit2 hv hA.wf hinh (fun r' b nA hb => .inr (hmapA r' b nA hb)) hfr0,
    Cut2.match_of (fun q hq => ?_) (fun w hw' j hj => ?_)
      (labels_inherit (A := A.toCut2) (B := B.toCut2) hv (fun l r h => hA.m.labels l r h) hlo) hal,
    hA.kept.trans (hk1.trans hk2), he.saved.2.2.trans (hm.df.trans hA.df), ?_, outer_inherit hv hA.outer hinh hfr0,
    hA.onw, born_inherit (A := A.toCut2) hv hA.born hinh hbo hfr0, ?_, ?_, ?_, ?_, ?_, ?_, hP⟩
  · have h1 : ex.contains j = false := by
      cases hc : ex.contains j with
      | false => rfl
      | true =>
        have := List.all_eq_true.mp hrx j (by simpa using hc)
        simp only [decide_eq_true_eq] at this
        omega
    exact (hv j h1).trans (by rw [fixed_sv hfx hj]; rfl)
  · have hc := List.all_eq_true.mp hr q hq
    simp only [cregOk2, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with (hc | ⟨hcs, hc⟩) | ⟨hrsp, hc⟩
    · have hres : ∀ jg, res.find? (fun x => x.2 == jg) = some (q.1, jg) → st2.data.regs.get64 q.1 = g' jg := by
        intro jg hj
        show _ = gC σ0 res resM A.toCut2 B.toCut2 S E st2.data jg
        unfold gC
        rw [hj]
      split at hc
      · rename_i jg hj
        rw [hj]
        exact hres jg (of_decide_eq_true hc)
      · rename_i rb o hq2
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hc⟩ := hc
        split at hc
        · rename_i jg n hj
          rw [hq2]
          have hb : (B.regions g')[rb]? = some (g' jg, n) := by rw [Cut.regions_get, hj]; rfl
          show st2.data.regs.get64 q.1 = (B.envAt k g' st2.data).base rb + BitVec.ofInt 64 0
          rw [Env.base_eq (env := B.envAt k g' st2.data) hb, show BitVec.ofInt 64 0 = 0#64 from rfl,
            BitVec.add_zero]
          exact hres jg (of_decide_eq_true hc)
        · cases hc
      · cases hc
    · rw [he.saved.1 q.1 hcs]
      exact regOk_eval hv hm hc
    · split at hc
      · rename_i r o r' o' hs ht
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        rw [Reg64.eq_of_beq hrsp, tsub_eval hv ht]
        show rspOf st2.data = E.base r + BitVec.ofInt 64 (o + 8)
        rw [hsp2, show rspOf st1.data = _ from hm.regs .rsp _ hs, BitVec.ofInt_add, ← BitVec.add_assoc]
        rfl
      · cases hc
  · have hc := List.all_eq_true.mp hw w hw'
    simp only [cwordOk2, copyWord, List.any_nil, Bool.and_false, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hwp, hwsz⟩, hc⟩, hav⟩ | hc
    · obtain ⟨r', b, nA, hA', hr', hsz, hb, hby⟩ := wordOk_bytes (d' := st2.data)
        (ret' := (Host.addrOf (k + B.ret)).toBitVec) hv hm hc
      rw [hr'] at hav
      rw [hb, ← hby j hj]
      have hnw := hA.wf.noWrap r' b nA hA'
      obtain ⟨h1, h2⟩ := range_of_addr (b := b) (n := nA) hnw (i := w.off + j) (by omega)
      refine he.frame _ fun hx => ?_
      rcases hx with hx | hx | hx
      · exact not_inLim hA.wf hA' hsz hav (by omega) (by omega) hx
      · obtain ⟨o, ho, hin⟩ := hx
        have hap := hA.outer r' b nA hA' o ho
        have honw := hA.onw o ho
        unfold NoWrap at honw
        rw [inRange_iff honw] at hin
        unfold Apart at hap
        omega
      · obtain ⟨x, hxX, hin⟩ := hx
        have hnwx := he.nw x hxX
        unfold NoWrap at hnwx
        rw [inRange_iff hnwx] at hin
        obtain ⟨t, ht, hte⟩ := addr_of_range hin.1 hin.2
        have h0 := he.fresh x hxX t ht
        rw [← hte] at h0
        have := hmap1 r' b nA hA' (w.off + j) (by omega)
        rw [h0] at this
        cases this
    · simp only [resWord, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hwp, hwn⟩, hc⟩ := hc
      split at hc
      · rename_i rA hrA
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hsz, hc⟩ := hc
        obtain ⟨b, nB, nA, hB, hA'⟩ := rmap_spec hv hrA
        have hsA := sizeAt_of hA'
        have hmap := (hmapA rA b nA hA').shift (o := w.off) (n' := 8) (by omega)
        have hval : ∀ jg, isResM res resM rA w.off jg = true →
            g' jg = word st2.data.dmem (b + BitVec.ofNat 64 w.off) := by
          intro jg hj
          simp only [isResM, Bool.and_eq_true, decide_eq_true_eq] at hj
          show gC σ0 res resM A.toCut2 B.toCut2 S E st2.data jg = _
          unfold gC
          rw [hj.2, hj.1]
          simp only
          rw [Env.base_eq (env := E) hA']
        have hv8 : w.v.eval (B.env g' st2.data (Host.addrOf (k + B.ret)).toBitVec) =
            word st2.data.dmem (b + BitVec.ofNat 64 w.off) := by
          split at hc
          · rename_i jg hj
            rw [hj]
            exact hval jg hc
          · rename_i rN o hj
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨rfl, hc⟩ := hc
            split at hc
            · rename_i jg n hjj
              rw [hj]
              have hb : (B.regions g')[rN]? = some (g' jg, n) := by rw [Cut.regions_get, hjj]; rfl
              show (B.env g' st2.data (Host.addrOf (k + B.ret)).toBitVec).base rN + BitVec.ofInt 64 0 = _
              rw [Env.base_eq (env := B.env g' st2.data (Host.addrOf (k + B.ret)).toBitVec) hb,
                show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
              exact hval jg hc
            · cases hc
          · cases hc
        rw [Env.base_eq (env := B.env g' st2.data (Host.addrOf (k + B.ret)).toBitVec) hB, hv8, BitVec.ofNat_add,
          ← BitVec.add_assoc]
        exact get?_of_word hmap (by omega)
      · cases hc
  · -- the frame
    refine (((hA.frame.trans (hm.sameOutside_within hA.wf hlim)).trans he.frame).mono fun a h => ?_)
    rw [hH]
    have cov : InLim E (A.dirty ++ lim ++ clim) a →
        InLim (B.envAt k g' st2.data) B.dirty a ∨ InOuter O a ∨ InOuter (A.H k g st.data ++ X) a := fun h =>
      (coveredH_all hA hv hcov h).elim .inl fun ⟨o, ho, h⟩ => .inr (.inr ⟨o, List.mem_append_left _ ho, h⟩)
    rcases h with ((h | h | ⟨o, ho, h⟩) | h) | (h | h | ⟨o, ho, h⟩)
    · exact cov (inLim_append.mpr (.inl (inLim_append.mpr (.inl h))))
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨o, List.mem_append_left _ ho, h⟩)
    · exact cov (inLim_append.mpr (.inl (inLim_append.mpr (.inr h))))
    · exact cov (inLim_append.mpr (.inr h))
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨o, List.mem_append_right _ ho, h⟩)
  · rw [hH]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA.hnw x hx
    · exact he.nw x hx
  · rw [hH]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ((hA.hmap x hx).of_kept hk1).of_kept hk2
    · exact he.map x hx
  · rw [hH]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA.hO x hx
    · exact he.apO x hx
  · rw [hH]
    refine List.pairwise_append.mpr ⟨hA.hpair, he.pair, fun y hy z hz => ?_⟩
    exact sep_fresh ((hA.hmap y hy).of_kept hk1) (he.fresh z hz)
  · intro q hq
    simp only [List.isEmpty_iff] at hhe
    rw [hhe] at hq
    cases hq
  · intro r b n hb hnr x hx
    rw [hH] at hx
    obtain ⟨r', nA, hm', hA', hs⟩ := inherited hv hinh (lt_of_region hb) hb
    obtain ⟨r'', hr'', hnh2⟩ := hnhA r (lt_of_region hb)
    rw [hm', Option.some.injEq] at hr''
    subst hr''
    have h1 : SepH b nA x.1 x.2 := by
      rcases List.mem_append.mp hx with hx | hx
      · exact hA.hout r' b nA hA' hnh2 x hx
      · exact sep_fresh (hmap1 r' b nA hA') (he.fresh x hx)
    unfold SepH at h1 ⊢
    unfold Apart at h1 ⊢
    omega

end

end

end X86.Cfg
