module

public import X86.Cfg.Sim2HeapCall

/-!
# Heap cuts: a callee that frees a heap range

`At2H.callFree`: `At2H.call` for a callee that frees the block of `A`'s first heap range `(x, n)`, a block born in the
function (not data memory at the entry): its bytes no longer data memory after the call, `B`'s heap `A`'s without it.
The check `freeOk2H` is `callOk2H` with `B`'s heap rewritten `A`'s tail and no element region at `A`. What the callee
did is `FreeEffH`: memory outside its ranges, the outer ranges and the block as it was, data memory outside the block
kept, the block's bytes gone.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-- A call leaf's edge to `B` after a callee that frees `A`'s first heap range. -/
def freeOk2H (σ0 : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2H)
    (S : SState) (lim clim : List (Nat × Nat × Nat)) : Bool :=
  let ex := exOf res resM
  let σ := infer σ0 ex A.toCut B.toCut S
  σ.all (fun q => decide (18 ≤ q.1)) && ex.all (fun j => decide (18 ≤ j)) &&
    B.regs.all (cregOk2 σ res ex A.toCut B.toCut S) &&
    B.words.all (cwordOk2 σ res resM A.toCut B.toCut S clim [] B.rs.length) &&
    inherits σ ex A.toCut B.toCut B.rs.length && writesWithin S lim &&
    (A.dirty ++ lim ++ clim).all (coveredH σ ex A B) &&
    bornOk σ ex A.toCut2 B.toCut2 B.rs.length && labelsOk σ ex A.toCut2 B.toCut2 &&
    hsub σ ex A.toCut B.toCut B.heap A.heap.tail && A.hregs.isEmpty && B.hregs.isEmpty &&
    hregsOk σ ex A B B.rs.length

/-- What a callee that frees the block `[x, x + n)` did from `d1` to `d2`; the block not data memory at `m0`. -/
structure FreeEffH (m0 : MachineData) (E : Env) (O : List (BitVec 64 × Nat)) (x : BitVec 64) (n : Nat)
    (clim : List (Nat × Nat × Nat)) (d1 d2 : MachineData) : Prop where
  frame : SameOutside d1.dmem d2.dmem (fun a => InLim E clim a ∨ InOuter O a ∨ InRange x n a)
  saved : ∀ r, calleeSaved r = true → d2.regs.get64 r = d1.regs.get64 r
  kept : ∀ a, ¬InRange x n a → (d1.dmem.get? a).isSome → (d2.dmem.get? a).isSome
  df : d2.df = d1.df
  gone : ∀ i < n, d2.dmem.get? (x + BitVec.ofNat 64 i) = none
  born : ∀ i < n, m0.dmem.get? (x + BitVec.ofNat 64 i) = none

theorem sepH_comm {a b : BitVec 64} {n m : Nat} (h : SepH a n b m) : SepH b m a n := by
  unfold SepH at h ⊢
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (by unfold Apart at h ⊢; omega))

/-- A byte of a range is outside a range it is apart from. -/
theorem sep_notIn {b x : BitVec 64} {nb n : Nat} (h : SepH b nb x n) (hb : NoWrap b nb) (hx : NoWrap x n) {i : Nat}
    (hi : i < nb) : ¬InRange x n (b + BitVec.ofNat 64 i) := by
  unfold NoWrap at hb hx
  rw [inRange_iff hx, toNat_add_ofNat _ _ (by omega)]
  unfold SepH at h
  rcases h with h | h | h
  · omega
  · omega
  · unfold Apart at h
    omega

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **A call leaf that frees `A`'s first heap range**: the callee's contract, then `B` with the ghosts the results and
`infer` give, its heap `A`'s tail. -/
theorem At2H.callFree (hA : At2H k m0 fsz O A P g st) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {lim clim : List (Nat × Nat × Nat)} (hok : freeOk2H σ0 res resM A B S lim clim = true) {x : BitVec 64} {n : Nat}
    (hx : (A.H k g st.data)[0]? = some (x, n))
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      FreeEffH m0 (A.envAt k g st.data) O x n clim st1.data st2.data ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX)
      (fun st2 => At2H k m0 fsz O B P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [freeOk2H, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfx, hrx⟩, hr⟩, hw⟩, hinh⟩, hlim⟩, hcov⟩, hbo⟩, hlo⟩, hhs⟩, hAe⟩, hhe⟩,
    hho⟩ := hok
  simp only [hregsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hho
  have hnh := hho.1.1.1.1
  refine call_leaf hpc hspec hPc fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨he, hal, hP⟩ := hB st2 hq
  let E := A.envAt k g st.data
  let ex := exOf res resM
  let σ := infer σ0 ex A.toCut B.toCut S
  let g' := gCH σ0 res resM A B S E st2.data
  obtain ⟨T, hAH⟩ : ∃ T, A.H k g st.data = (x, n) :: T := by
    cases h : A.H k g st.data with
    | nil => rw [h] at hx; cases hx
    | cons y T =>
      rw [h] at hx
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      exact ⟨T, by rw [hx]⟩
  have hxm : ((x, n) : BitVec 64 × Nat) ∈ A.H k g st.data := by rw [hAH]; exact List.mem_cons_self
  have memA : ∀ y ∈ T, y ∈ A.H k g st.data := fun y hy => by rw [hAH]; exact List.mem_cons_of_mem _ hy
  have hxnw : NoWrap x n := hA.hnw _ hxm
  have hpT := hA.hpair
  rw [hAH] at hpT
  have hsepT : ∀ y ∈ T, SepH y.1 y.2 x n := fun y hy => sepH_comm ((List.pairwise_cons.mp hpT).1 y hy)
  have hAh : A.hregs = [] := by simpa using hAe
  have hnotH : ∀ r, isH A r = false := fun r => by simp [isH, hAh]
  -- a byte of a region of `A` is outside the freed block
  have notInX : ∀ r' b nA, (A.regions g)[r']? = some (b, nA) → ∀ j < nA, ¬InRange x n (b + BitVec.ofNat 64 j) :=
    fun r' b nA hb j hj => sep_notIn (hA.hout r' b nA hb (hnotH r') _ hxm) (hA.wf.noWrap r' b nA hb) hxnw hj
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
    fun r' b nA hb i hi => he.kept _ (notInX r' b nA hb i hi) (hmap1 r' b nA hb i hi)
  have h1 : heapOf B.heap (B.envAt k g' st2.data) = heapOf A.heap.tail E := hsub_eval hv hhs
  have hH : B.H k g' st2.data = T := by
    show heapOf B.heap (B.envAt k g' st2.data) = T
    rw [h1, show heapOf A.heap.tail E = (heapOf A.heap E).tail from List.map_tail]
    show (A.H k g st.data).tail = T
    rw [hAH]
    rfl
  have hnhA : ∀ r < B.rs.length, ∃ r', rmap σ ex A.toCut B.toCut r = some r' ∧ isH A r' = false :=
    fun r hr => by
      have h := hnh r hr
      split at h
      · rename_i r' hr'
        exact ⟨r', hr', by simpa using h⟩
      · cases h
  have hfr0 : Fresh2 m0 st2.data O B.toCut2 g' B.rs.length := fresh2_none (Nat.le_refl _)
  have inX : ∀ a, InRange x n a → ∃ j < n, a = x + BitVec.ofNat 64 j := fun a ha => by
    unfold NoWrap at hxnw
    rw [inRange_iff hxnw] at ha
    exact addr_of_range ha.1 ha.2
  refine ⟨by rw [hi]; exact hpc2, hA.fixed.of_low fun j hj => ?_,
    wf_inherit2 hv hA.wf hinh (fun r' b nA hb => .inr (hmapA r' b nA hb)) hfr0,
    Cut2.match_of (fun q hq => ?_) (fun w hw' j hj => ?_)
      (labels_inherit (A := A.toCut2) (B := B.toCut2) hv (fun l r h => hA.m.labels l r h) hlo) hal,
    fun a ha => ?_, he.df.trans (hm.df.trans hA.df), ?_, outer_inherit hv hA.outer hinh hfr0,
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
      · exact notInX r' b nA hA' (w.off + j) (by omega) hx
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
  · -- data memory at the entry kept: the freed block was not
    have h1 := hk1 a (hA.kept a ha)
    by_cases hin : InRange x n a
    · obtain ⟨j, hj, rfl⟩ := inX a hin
      rw [he.born j hj] at ha
      cases ha
    · exact he.kept a hin h1
  · -- the frame: the freed block's bytes none before and after
    have splitH : ∀ a, InOuter (A.H k g st.data) a → InOuter T a ∨ InRange x n a := fun a ⟨o, ho, h⟩ => by
      rw [hAH] at ho
      rcases List.mem_cons.mp ho with rfl | ho
      · exact .inr h
      · exact .inl ⟨o, ho, h⟩
    have hS : SameOutside m0.dmem st2.data.dmem (fun a => (InLim (B.envAt k g' st2.data) B.dirty a ∨ InOuter O a ∨
        InOuter (B.H k g' st2.data) a) ∨ InRange x n a) := by
      refine (((hA.frame.trans (hm.sameOutside_within hA.wf hlim)).trans he.frame).mono fun a h => ?_)
      rw [hH]
      have cov : InLim E (A.dirty ++ lim ++ clim) a →
          (InLim (B.envAt k g' st2.data) B.dirty a ∨ InOuter O a ∨ InOuter T a) ∨ InRange x n a := fun h =>
        (coveredH_all hA hv hcov h).elim (fun h => .inl (.inl h)) fun h =>
          (splitH a h).elim (fun h => .inl (.inr (.inr h))) .inr
      rcases h with ((h | h | h) | h) | (h | h | h)
      · exact cov (inLim_append.mpr (.inl (inLim_append.mpr (.inl h))))
      · exact .inl (.inr (.inl h))
      · exact (splitH a h).elim (fun h => .inl (.inr (.inr h))) .inr
      · exact cov (inLim_append.mpr (.inl (inLim_append.mpr (.inr h))))
      · exact cov (inLim_append.mpr (.inr h))
      · exact .inl (.inr (.inl h))
      · exact .inr h
    intro a ha
    by_cases hin : InRange x n a
    · obtain ⟨j, hj, rfl⟩ := inX a hin
      rw [he.gone j hj, he.born j hj]
    · exact hS a fun h => h.elim ha hin
  · rw [hH]
    exact fun y hy => hA.hnw y (memA y hy)
  · rw [hH]
    intro y hy i hi
    exact he.kept _ (sep_notIn (hsepT y hy) (hA.hnw y (memA y hy)) hxnw hi)
      (((hA.hmap y (memA y hy)).of_kept hk1) i hi)
  · rw [hH]
    exact fun y hy => hA.hO y (memA y hy)
  · rw [hH]
    exact (List.pairwise_cons.mp hpT).2
  · intro q hq
    simp only [List.isEmpty_iff] at hhe
    rw [hhe] at hq
    cases hq
  · intro r b n' hb hnr y hy
    rw [hH] at hy
    obtain ⟨r', nA, hm', hA', hs⟩ := inherited hv hinh (lt_of_region hb) hb
    obtain ⟨r'', hr'', hnh2⟩ := hnhA r (lt_of_region hb)
    rw [hm', Option.some.injEq] at hr''
    subst hr''
    have h1 : SepH b nA y.1 y.2 := hA.hout r' b nA hA' hnh2 y (memA y hy)
    unfold SepH at h1 ⊢
    unfold Apart at h1 ⊢
    omega

end

end

end X86.Cfg
