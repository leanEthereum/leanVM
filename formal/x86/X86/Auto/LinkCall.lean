module

public import X86.Auto.Outer

/-!
# Calls whose callees free bytes of the outer ranges

`At2H.call` and `At2H.callO` ask `Saved` across the call: every byte of data memory kept. A callee that moves a
caller's block (`grow_one`'s `realloc`, `get_or_insert`'s rehash, `Mem::at` growing the page array) frees the old
block, whose bytes are in the one-byte outer ranges `J` (not data memory at the erased entry). `At2H.callJ` and
`At2H.callOJ` ask instead the callee-saved registers, DF and every byte outside `J` that was data memory kept
(`CallEffJ`); the cut's frame and `kept` hold as before (`keptJ_of`).
-/

namespace X86.Auto

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- `CallEffH` with `Saved` weakened: the callee-saved registers, DF, data memory outside `J` kept. -/
structure CallEffJ (E : Env) (O J X : List (BitVec 64 × Nat)) (clim : List (Nat × Nat × Nat)) (d1 d2 : MachineData) :
    Prop where
  frame : SameOutside d1.dmem d2.dmem (fun a => InLim E clim a ∨ InOuter O a ∨ InOuter X a)
  regs : ∀ r, calleeSaved r = true → d2.regs.get64 r = d1.regs.get64 r
  keptJ : ∀ q, ¬InOuter J q → (d1.dmem.get? q).isSome → (d2.dmem.get? q).isSome
  df : d2.df = d1.df
  fresh : ∀ x ∈ X, ∀ i < x.2, d1.dmem.get? (x.1 + BitVec.ofNat 64 i) = none
  map : ∀ x ∈ X, Mapped d2.dmem x.1 x.2
  nw : ∀ x ∈ X, NoWrap x.1 x.2
  apO : ∀ x ∈ X, 0 < x.2 → ∀ o ∈ O, Apart x.1 x.2 o.1 o.2
  pair : X.Pairwise fun x y => SepH x.1 x.2 y.1 y.2

/-- `Kept` from the entry through a call that keeps data memory outside `J`, `J` not data memory at the entry. -/
theorem keptJ_of {m0 : MachineData} {J : List (BitVec 64 × Nat)} {d d1 d2 : DataMem} (hJ : Unm m0 J)
    (h0 : Kept m0.dmem d) (h1 : Kept d d1) (h2 : ∀ q, ¬InOuter J q → (d1.get? q).isSome → (d2.get? q).isSome) :
    Kept m0.dmem d2 := fun q hq => h2 q (fun ⟨o, ho, hin⟩ => by
    have he : o.1 + BitVec.ofNat 64 (q - o.1).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
      exact BitVec.sub_add_cancel ..
    rw [← he, hJ o ho _ hin] at hq
    cases hq) (h1 q (h0 q hq))

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O J : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **A call leaf whose callee may free bytes of the outer ranges `J`** (`At2H.call` with `CallEffJ`). -/
theorem At2H.callJ (hA : At2H k m0 fsz (O ++ J) A P g st) (hJ : Unm m0 J) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {lim clim : List (Nat × Nat × Nat)} (hok : callOk2H σ0 res resM A B S lim clim = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEffJ (A.envAt k g st.data) (O ++ J) J (heapOf (B.heap.drop A.heap.length)
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data)) clim st1.data st2.data ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX)
      (fun st2 => At2H k m0 fsz (O ++ J) B P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOk2H, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfx, hrx⟩, hr⟩, hw⟩, hinh⟩, hlim⟩, hcov⟩, hbo⟩, hlo⟩, hhs⟩, hhe⟩, hho⟩ :=
    hok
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
  have hmap1 : ∀ r' b nA, (A.regions g)[r']? = some (b, nA) → Mapped st1.data.dmem b nA :=
    fun r' b nA hb i hi => hk1 _ (hA.wf.mapped r' b nA hb i hi)
  have hmapA : ∀ r' b nA, (A.regions g)[r']? = some (b, nA) → Mapped st2.data.dmem b nA :=
    fun r' b nA hb i hi => he.keptJ _ (not_inOuter (hA.wf.noWrap r' b nA hb) (fun o ho => hA.onw o
      (List.mem_append_right _ ho)) (fun o ho => hA.outer r' b nA hb o (List.mem_append_right _ ho))
      (inRange_add (hA.wf.noWrap r' b nA hb) hi)) (hmap1 r' b nA hb i hi)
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
  have hfr0 : Fresh2 m0 st2.data (O ++ J) B.toCut2 g' B.rs.length := fresh2_none (Nat.le_refl _)
  refine ⟨by rw [hi]; exact hpc2, hA.fixed.of_low fun j hj => ?_,
    wf_inherit2 hv hA.wf hinh (fun r' b nA hb => .inr (hmapA r' b nA hb)) hfr0,
    Cut2.match_of (fun q hq => ?_) (fun w hw' j hj => ?_)
      (labels_inherit (A := A.toCut2) (B := B.toCut2) hv (fun l r h => hA.m.labels l r h) hlo) hal,
    keptJ_of hJ hA.kept hk1 he.keptJ, he.df.trans (hm.df.trans hA.df), ?_, outer_inherit hv hA.outer hinh hfr0,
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
    · rw [he.regs q.1 hcs]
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
        InLim (B.envAt k g' st2.data) B.dirty a ∨ InOuter (O ++ J) a ∨ InOuter (A.H k g st.data ++ X) a := fun h =>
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
    · intro i hi
      exact he.keptJ _ (not_inOuter (hA.hnw x hx) (fun o ho => hA.onw o (List.mem_append_right _ ho))
        (fun o ho => hA.hO x hx (by omega) o (List.mem_append_right _ ho)) (inRange_add (hA.hnw x hx) hi))
        (((hA.hmap x hx).of_kept hk1) i hi)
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

variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz : Nat} {J : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
  {c : Nat}

/-- **`At2H.callO` for a callee that may free bytes of `J`**: data memory outside `J` kept, not `Saved`. -/
theorem At2H.callOJ (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : J1 m0 J) (hw : AllocWin m0 fsz c)
    {l : Label} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} {σ0 : List (Nat × Sym)}
    (hspec : Spec (Labels.label l) Pc Qc) {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {clim : List (Nat × Nat × Nat)} {i : Nat} {cs : List (SBool × Bool)}
    (hok : callOkO σ0 fsz res resM A B S clim = true) (hi : B.i = i) {K : Nat} (hK : K ≤ stack + c)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      st1.data.df = m0.df → rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz → K ≤ (rspOf st1.data).toNat →
      Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      NoWrap (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      Apart (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) base size → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      Qc st1.data st2.data →
      SameOutside st1.data.dmem st2.data.dmem (fun a => InLim (A.envAt k g st.data) clim a ∨
        InRange (rspOf st1.data - BitVec.ofNat 64 K) K a ∨ InRange base size a ∨ st1.data.dmem.get? a = none ∨
        InOuter J a) ∧
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) ∧
      (∀ q, ¬InOuter J q → (st1.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome) ∧
      st2.data.df = st1.data.df ∧
      P' (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 →
      Eventually (stepX) (fun st2 => ∃ J', J1 m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
        (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkO, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hcall, hfc⟩, hhl⟩, hal⟩ := hok
  intro st1 ⟨hm, _, hpc⟩
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := At2H.winJ hA hw hm hfc hK
  have hk1 := hm.kept hA.wf
  have hfoot := At2H.leafFoot hA hm
  have hPc' := hPc st1 hm (hA.kept.trans hk1) hfoot (hm.df.trans hA.df) (hA.rsp_call hm hfc) hK0 hWm hWn hWg
  have hA' := At2H.addFree hA hk1
  rw [List.append_assoc] at hA'
  refine Eventually.mono (At2H.callJ hA' (Unm.append hJ.1 (unm_freeJ (hA.kept.trans hk1)))
    (relinE_match σ0 A.toCut B.toCut hm) hpc hspec hPc' hi hcall fun st2 hq => ?_)
    fun st2 h => ⟨_, hJ.append (J1.free (hA.kept.trans hk1)), h⟩
  obtain ⟨hf, hr, hkJ, hdf, hP⟩ := hB st1 st2 hm hfoot hq
  refine ⟨?_, aliases_var hal _ _ _, hP⟩
  rw [List.drop_eq_nil_of_le hhl]
  refine ⟨hf.mono fun a h => ?_, hr, fun q hq => hkJ q fun h => hq (inOuter_append.mpr (.inl h)), hdf,
    fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
    List.Pairwise.nil⟩
  rcases h with h | h | h | h | ⟨o, ho, h⟩
  · exact .inl h
  · obtain ⟨o, ho, h⟩ := hWo a h
    exact .inr (.inl ⟨o, List.mem_append_left _ ho, h⟩)
  · exact .inr (.inl ⟨_, List.mem_append_left _ (reg_memO m0 fsz c), h⟩)
  · obtain ⟨o, ho, h'⟩ := in_freeJ h
    exact .inr (.inl ⟨o, List.mem_append_right _ (List.mem_append_right _ ho), h'⟩)
  · exact .inr (.inl ⟨o, List.mem_append_right _ (List.mem_append_left _ ho), h⟩)


end

end X86.Auto
