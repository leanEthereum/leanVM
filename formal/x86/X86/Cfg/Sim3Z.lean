module

public import X86.Cfg.Sim3Kit

/-!
# Symbolic cuts, phase 3: blocks of symbolic size as outer ranges

A block whose size is symbolic (a `Vec` of `n` elements, `n` an argument) is no region (a region's size is a literal):
it is an outer range, part of `O`, and the walks touch it only through callees (`memcpy`, a hash) or through a
literal-sized region carved out of it at a cut. `O` then varies from cut to cut:

- `At2.callZ`: `At2.call` whose callee adds ranges `Z` (its new blocks) to the outer ranges, `A`'s regions apart from
  them.
- `At2.congrO`: the outer ranges replaced by any that cover them, the regions apart from the new ones (a range joined
  with its neighbour, `inOuter_join`, `apart_join`; a block's written prefix growing turn by turn).
- `Cfg.specO`: `Cfg.spec` with the outer ranges a function of the cut and its ghosts.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-! ## Outer ranges -/

theorem inOuter_append_left {O Z : List (BitVec 64 × Nat)} {a : BitVec 64} (h : InOuter O a) : InOuter (O ++ Z) a :=
  let ⟨o, ho, hin⟩ := h
  ⟨o, List.mem_append_left _ ho, hin⟩

/-- Two adjacent ranges as one. -/
theorem inOuter_join {O : List (BitVec 64 × Nat)} {x : BitVec 64} {n m : Nat} (hnw : NoWrap x (n + m)) (hm : 0 < m)
    {a : BitVec 64} (h : InOuter (O ++ [(x, n), (x + BitVec.ofNat 64 n, m)]) a) : InOuter (O ++ [(x, n + m)]) a := by
  obtain ⟨o, ho, hin⟩ := h
  rcases List.mem_append.mp ho with ho | ho
  · exact ⟨o, List.mem_append_left _ ho, hin⟩
  · refine ⟨(x, n + m), List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
    unfold NoWrap at hnw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact hin.mono (by omega)
    · simp only at hin ⊢
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
      rw [inRange_iff hnw]
      omega

/-- A range apart from two adjacent ranges is apart from their union. -/
theorem apart_join {b x : BitVec 64} {k n m : Nat} (hnw : NoWrap x (n + m)) (hm : 0 < m) (h1 : Apart b k x n)
    (h2 : Apart b k (x + BitVec.ofNat 64 n) m) (hk : 0 < k) : Apart b k x (n + m) := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega)] at h2
  omega

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **Other outer ranges**: any that cover the old ones, the regions apart from them, not wrapping. -/
theorem At2.congrO {O' : List (BitVec 64 × Nat)} (hA : At2 k m0 fsz O A P g st)
    (hsub : ∀ a, InOuter O a → InOuter O' a)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ o ∈ O', Apart b n o.1 o.2)
    (honw : ∀ o ∈ O', NoWrap o.1 o.2) : At2 k m0 fsz O' A P g st :=
  { hA with
    frame := hA.frame.mono fun a h => h.elim .inl fun h => .inr (hsub a h)
    outer := hout
    onw := honw }

/-- **A call leaf that adds outer ranges**: `At2.call`, the callee's new ranges `Z` (blocks of symbolic size) joining
the outer ranges, `A`'s regions apart from them. -/
theorem At2.callZ (hA : At2 k m0 fsz O A P g st) {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {drop : List Nat} {cp : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 res resM A B p S lim clim drop cp = true) {Z : MachineData → List (BitVec 64 × Nat)}
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      (∀ z ∈ Z st2.data, NoWrap z.1 z.2) ∧
      (∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ z ∈ Z st2.data, Apart b n z.1 z.2) ∧
      CallEff (A.envAt k g st.data) (O ++ Z st2.data) B (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) p
        clim drop
        st1.data st2.data ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get? ((B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data)
        st2.data).base c.1 + BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data (O ++ Z st2.data) B (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      P' (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe)
      (fun st2 => At2 k m0 fsz (O ++ Z st2.data) B P' (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2)
      st1 := by
  simp only [callOk2, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfx, hrx⟩, hr⟩, hw⟩, hinh⟩, hlim⟩, hcov⟩, hdrop⟩, hbo⟩, hlo⟩, hnd⟩ := hok
  refine call_leaf hpc hspec hPc fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hZn, hZa, he, hcp, hfr, hal, hP⟩ := hB st2 hq
  have hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ o ∈ O ++ Z st2.data, Apart b n o.1 o.2 := fun r b n hb o ho =>
    (List.mem_append.mp ho).elim (hA.outer r b n hb o) (hZa r b n hb o)
  let E := A.envAt k g st.data
  let ex := exOf res resM
  let σ := infer σ0 ex A.toCut B.toCut S
  let g' := gC σ0 res resM A B S E st2.data
  have hnone : ∀ j, ex.contains j = false → res.find? (fun q => q.2 == j) = none ∧
      resM.find? (fun q => q.2.2 == j) = none := by
    intro j hj
    simp only [ex, exOf, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, List.mem_map, not_or,
      not_exists, not_and] at hj
    refine ⟨List.find?_eq_none.mpr fun q hq he => hj.1 q hq (by simpa using he),
      List.find?_eq_none.mpr fun q hq he => hj.2 q hq (by simpa using he)⟩
  have hv : GOk σ ex E g' := fun j hj => by
    show gC σ0 res resM A B S E st2.data j = _
    unfold gC
    rw [(hnone j hj).1, (hnone j hj).2]
  have hk1 := hm.kept hA.wf
  have hdrop' : ∀ r ∈ drop, A.born.contains r = true ∧ ∀ r2 < p, rmap σ ex A.toCut B.toCut r2 ≠ some r :=
    fun r hr => by
      have h := List.all_eq_true.mp hdrop r hr
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
      exact ⟨h.1, h.2⟩
  have hdb : drop.all (A.born.contains ·) = true := List.all_eq_true.mpr fun r hr => (hdrop' r hr).1
  -- a byte of a region of `A` outside `drop` stays data memory
  have hmapA : ∀ r' b nA, (A.regions g)[r']? = some (b, nA) → r' ∉ drop → Mapped st2.data.dmem b nA :=
    fun r' b nA hb hr i hi => by
      have hnw := hA.wf.noWrap r' b nA hb
      obtain ⟨h1, h2⟩ := range_of_addr (b := b) (n := nA) hnw hi
      exact he.kept _ (hk1 _ (hA.wf.mapped r' b nA hb i hi)) (not_inDrop hA hr hb h1 h2)
  have hwf2 : (B.envAt k g' st2.data).WF := wf_inherit2 hv hA.wf hinh (fun r' b nA hb => by
    by_cases hr : r' ∈ drop
    · exact .inl (hdrop' r' hr).2
    · exact .inr (hmapA r' b nA hb hr)) hfr
  have hkept : Kept m0.dmem st2.data.dmem := fun a ha => by
    have h1 := hk1 a (hA.kept a ha)
    by_cases hd : InDrop E drop a
    · rw [inDrop_born hA hdb hd] at ha
      cases ha
    · exact he.kept a h1 hd
  refine ⟨by rw [hi]; exact hpc2, hA.fixed.of_low fun j hj => ?_, hwf2,
    Cut2.match_of (fun q hq => ?_) (fun w hw' j hj => ?_) (labels_inherit hv (fun l r h => hA.m.labels l r h) hlo)
      hal, hkept, he.df.trans (hm.df.trans hA.df), ?_, outer_inherit hv hout hinh hfr,
    fun o ho => (List.mem_append.mp ho).elim (hA.onw o) (hZn o),
    born_inherit hv hA.born hinh hbo hfr, hP⟩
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
        show _ = gC σ0 res resM A B S E st2.data jg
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
          rw [Env.base_eq (env := B.envAt k g' st2.data) hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact hres jg (of_decide_eq_true hc)
        · cases hc
      · cases hc
    · rw [he.saved q.1 hcs]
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
    simp only [cwordOk2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with (⟨⟨⟨hwp, hwsz⟩, hc⟩, hav⟩ | ⟨hwp, hc⟩) | hc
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
        have hap := hout r' b nA hA' o ho
        have honw : NoWrap o.1 o.2 := (List.mem_append.mp ho).elim (hA.onw o) (hZn o)
        unfold NoWrap at honw
        rw [inRange_iff honw] at hin
        unfold Apart at hap
        omega
      · obtain ⟨r2, b2, n2, hp2, hb2, h3, h4⟩ := hx
        have hbB : (B.regions g')[w.r]? = some (b, sizeAt B.toCut w.r) := by
          obtain ⟨b3, nB, nA3, hB, hA3⟩ := rmap_spec hv hr'
          rw [hA', Option.some.injEq, Prod.mk.injEq] at hA3
          obtain ⟨rfl, -⟩ := hA3
          rw [hB, sizeAt_of hB]
        have hap := (hfr r2 hp2 b2 n2 hb2).2.2.1 w.r b (sizeAt B.toCut w.r) (by omega) hbB
        have hval := toNat_add_ofNat b (w.off + j) (by omega)
        unfold Apart at hap
        omega
    · simp only [copyWord, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨c, hc, ⟨⟨hcr, hco⟩, hcs⟩, hcv⟩ := hc
      split at hcv
      · rename_i v htv
        have hall := beq_iff_eq.mp (List.all_eq_true.mp hcv j (List.mem_range.mpr hj))
        obtain ⟨⟨bq, nq⟩, hA2⟩ : ∃ q, (A.regions g)[c.2.1]? = some q := by
          cases h : (A.regions g)[c.2.1]? with
          | none =>
            rw [Cut.regions_get] at h
            have : sizeAt A.toCut c.2.1 = 0 := by
              unfold sizeAt
              cases h' : A.rs[c.2.1]? with
              | none => rfl
              | some _ => rw [h'] at h; cases h
            omega
          | some q => exact ⟨q, rfl⟩
        have hsz := sizeAt_of hA2
        rw [← hcr]
        refine (hcp c hc (w.off + j) (by omega)).trans ?_
        rw [Env.base_eq (env := E) hA2, hm.withKnownMemory.mem c.2.1 bq nq hA2 (w.off + j) (by omega)]
        unfold memByte
        rw [hall, tsub_eval hv htv]
        rfl
      · cases hcv
    · simp only [resWord, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hwp, hwn⟩, hc⟩ := hc
      split at hc
      · rename_i rA hrA
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hsz, hc⟩ := hc
        obtain ⟨b, nB, nA, hB, hA'⟩ := rmap_spec hv hrA
        have hsA := sizeAt_of hA'
        have hnd : rA ∉ drop := fun hd => (hdrop' rA hd).2 w.r hwp hrA
        have hmap := (hmapA rA b nA hA' hnd).shift (o := w.off) (n' := 8) (by omega)
        have hval : ∀ jg, isResM res resM rA w.off jg = true →
            g' jg = word st2.data.dmem (b + BitVec.ofNat 64 w.off) := by
          intro jg hj
          simp only [isResM, Bool.and_eq_true, decide_eq_true_eq] at hj
          show gC σ0 res resM A B S E st2.data jg = _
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
  · intro a ha
    have hf1 := hA.frame
    have hf2 := hm.sameOutside_within hA.wf hlim
    have hnB : ∀ a, NewIn B g' p a → InLim (B.envAt k g' st2.data) B.dirty a := by
      rintro a ⟨r, b, n, hp, hb, h1, h2⟩
      have hr : r < B.rs.length := by
        rw [Cut.regions_get] at hb
        by_cases hc : r < B.rs.length
        · exact hc
        · rw [List.getElem?_eq_none (by omega)] at hb
          cases hb
      have h := List.all_eq_true.mp hnd r (List.mem_range.mpr hr)
      simp only [Bool.or_eq_true, decide_eq_true_eq, show ¬r < p by omega, false_or, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨q, hq, ⟨rfl, hq0⟩, hqs⟩ := h
      rw [sizeAt_of hb] at hqs
      exact ⟨q, hq, b, n, hb, by omega, by omega⟩
    by_cases hX : InLim E (A.dirty ++ lim ++ clim) a
    · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hX
      have hc := List.all_eq_true.mp hcov q hq
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with hc | ⟨hcd, hcs⟩
      · exact absurd (.inl (covered_spec hv hc ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)) ha
      · have hsq := sizeAt_of (c := A.toCut) hb
        have hd : InDrop E drop a := ⟨q.1, by simpa using hcd, b, sz, hb, by omega, by omega⟩
        rw [inDrop_born hA hdb hd]
        rcases he.freed a hd with hn | hn
        · exact absurd (.inl (hnB a hn)) ha
        · exact hn
    · have hX' : ¬(InLim E A.dirty a ∨ InLim E lim a ∨ InLim E clim a) := fun h => hX (by
        rw [inLim_append, inLim_append]
        rcases h with h | h | h
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr h)
      have hO : ¬InOuter (O ++ Z st2.data) a := fun h => ha (.inr h)
      have hO0 : ¬InOuter O a := fun ⟨o, ho, hin⟩ => hO ⟨o, List.mem_append_left _ ho, hin⟩
      exact (he.frame a fun h => h.elim (fun h => hX' (.inr (.inr h))) fun h => h.elim hO
        fun h => ha (.inl (hnB a h))).trans ((hf2 a fun h => hX' (.inr (.inl h))).trans
        (hf1 a fun h => h.elim (fun h => hX' (.inl h)) hO0))


/-- **A function by its cuts**, each cut with its outer ranges `Of j g`. -/
theorem Cfg.specO (node : Nat → Cut2) (Of : Nat → (Nat → BitVec 64) → List (BitVec 64 × Nat))
    (fact : Nat → (Nat → BitVec 64) → MachineData → Prop) (μ : Nat → (Nat → BitVec 64) → MachineData → Nat)
    {Q : MachineState → Prop}
    (step : ∀ j g st, At2 k m0 fsz (Of j g) (node j) (fact j) g st → Eventually (step1 Host.exe) (fun st' => Q st' ∨
      ∃ j' g', At2 k m0 fsz (Of j' g') (node j') (fact j') g' st' ∧ μ j' g' st'.data < μ j g st.data) st)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState} (h : At2 k m0 fsz (Of j g) (node j) (fact j) g st) :
    Eventually (step1 Host.exe) Q st :=
  Sym.loop (fun n st => ∃ j g, n = μ j g st.data ∧ At2 k m0 fsz (Of j g) (node j) (fact j) g st)
    (fun _ st ⟨j, g, hn, h⟩ => X86.Eventually.mono (step j g st h) fun _ h' => h'.imp id fun ⟨j', g', h2, hlt⟩ =>
      ⟨_, hn ▸ hlt, j', g', rfl, h2⟩) ⟨j, g, rfl, h⟩

end

end

end X86.Cfg
