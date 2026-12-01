module

public import X86.Cfg.Sim3Own

/-!
# Symbolic cuts, phase 3: calls that free or keep bytes outside the caller's regions

`AtO.call`: `At2.call` for `AtO`, its callee's effect `CallEffO`. Besides `CallEff`'s ranges the callee may change a
byte that was not data memory before the call (a block it allocates and keeps) or that was not data memory at the entry
and lies in no region of the caller's cut (`FreeOk`: a caller block erased from the entry, a block an earlier callee
allocated), and it may free such bytes: `kept` asks only the entry's data bytes and the regions' to stay data memory.
The outer ranges after the call are any `O'` covering the old ones up to bytes not data memory at the entry or dirty in
`B` (a block moved, a range carved into a new region). `CallEffO.of_eff` lifts a `CallEff`, `CallEffO.of_savedOut` a
callee that frees under `SavedOut`; `AtO.callS` keeps the outer ranges.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-- A byte a callee may change outside its ranges: not data memory before the call, or not data memory at the entry
and in no region of the caller's cut. -/
def FreeOk (m0 d1 : MachineData) (E : Env) (a : BitVec 64) : Prop :=
  d1.dmem.get? a = none ∨ (m0.dmem.get? a = none ∧ ¬InRegs E.regions a)

/-- What a callee did from `d1` to `d2`, for `AtO`: memory outside its ranges, the outer ranges, `B`'s new regions and
`FreeOk` bytes as it was; the entry's data bytes and the regions' outside `drop` still data memory; `drop`'s bytes new
or not data memory; the callee-saved registers and DF. -/
structure CallEffO (m0 : MachineData) (E : Env) (O : List (BitVec 64 × Nat)) (B : Cut2) (g' : Nat → BitVec 64)
    (p : Nat) (clim : List (Nat × Nat × Nat)) (drop : List Nat) (d1 d2 : MachineData) : Prop where
  frame : SameOutside d1.dmem d2.dmem (fun a => InLim E clim a ∨ InOuter O a ∨ NewIn B g' p a ∨ FreeOk m0 d1 E a)
  kept : ∀ a, (d1.dmem.get? a).isSome → ¬InDrop E drop a → ((m0.dmem.get? a).isSome ∨ InRegs E.regions a) →
    (d2.dmem.get? a).isSome
  freed : ∀ a, InDrop E drop a → NewIn B g' p a ∨ d2.dmem.get? a = none
  saved : ∀ r, calleeSaved r = true → d2.regs.get64 r = d1.regs.get64 r
  df : d2.df = d1.df

section
variable {m0 : MachineData} {E : Env} {O : List (BitVec 64 × Nat)} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}
  {clim : List (Nat × Nat × Nat)} {drop : List Nat} {d1 d2 : MachineData}

theorem CallEffO.of_eff (h : CallEff E O B g' p clim drop d1 d2) : CallEffO m0 E O B g' p clim drop d1 d2 :=
  ⟨h.frame.mono fun _ h => h.elim .inl fun h => .inr (h.elim .inl fun h => .inr (.inl h)),
    fun a h1 h2 _ => h.kept a h1 h2, h.freed, h.saved, h.df⟩

/-- **A callee that frees** bytes `F`, not data memory at the entry and in no region: `SavedOut` and its frame. -/
theorem CallEffO.of_savedOut {F : BitVec 64 → Prop}
    (hf : SameOutside d1.dmem d2.dmem (fun a => InLim E clim a ∨ InOuter O a ∨ NewIn B g' p a ∨ FreeOk m0 d1 E a))
    (hs : Alloc.SavedOut d1 d2 F) (hF : ∀ a, F a → m0.dmem.get? a = none ∧ ¬InRegs E.regions a) :
    CallEffO m0 E O B g' p clim [] d1 d2 :=
  ⟨hf, fun a h1 _ h3 => hs.2.1 a (fun hFa => by
      obtain ⟨h0, hr⟩ := hF a hFa
      rcases h3 with h3 | h3
      · rw [h0] at h3
        cases h3
      · exact hr h3) h1, fun _ ⟨_, h, _⟩ => (by cases h), hs.1, hs.2.2⟩

end

/-! ## The call rule -/

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **A call leaf** under `AtO`: the callee's contract, then `B` with outer ranges `O'`. -/
theorem AtO.call {O' : MachineData → List (BitVec 64 × Nat)} (hA : AtO k m0 fsz O A P g st) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {drop : List Nat} {cp : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 res resM A B p S lim clim drop cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEffO m0 (A.envAt k g st.data) O B (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) p clim drop
        st1.data st2.data ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get? ((B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data)
        st2.data).base c.1 + BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data (O' st2.data) B (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) p ∧
      (∀ a, InOuter O a → InOuter (O' st2.data) a ∨ m0.dmem.get? a = none ∨
        InLim (B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) B.dirty a) ∧
      (∀ r < p, ∀ b n, (B.regions (gC σ0 res resM A B S (A.envAt k g st.data) st2.data))[r]? = some (b, n) →
        ∀ o ∈ O' st2.data, Apart b n o.1 o.2) ∧
      (∀ o ∈ O' st2.data, NoWrap o.1 o.2) ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      P' (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually stepX
      (fun st2 => AtO k m0 fsz (O' st2.data) B P' (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨J, -, hA2⟩ := hA.at2
  simp only [callOk2, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfx, hrx⟩, hr⟩, hw⟩, hinh⟩, hlim⟩, hcov⟩, hdrop⟩, hbo⟩, hlo⟩, hnd⟩ := hok
  refine call_leaf hpc hspec hPc fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨he, hcp, hfr, hOO, hout, honw, hal, hP⟩ := hB st2 hq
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
  have hf2 := hm.sameOutside_within hA.wf hlim
  have hdrop' : ∀ r ∈ drop, A.born.contains r = true ∧ ∀ r2 < p, rmap σ ex A.toCut B.toCut r2 ≠ some r :=
    fun r hr => by
      have h := List.all_eq_true.mp hdrop r hr
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
      exact ⟨h.1, h.2⟩
  have hdb : drop.all (A.born.contains ·) = true := List.all_eq_true.mpr fun r hr => (hdrop' r hr).1
  -- a region byte, data memory before the call
  have hmap1 : ∀ r' b nA, (A.regions g)[r']? = some (b, nA) → ∀ a, InRange b nA a →
      (st1.data.dmem.get? a).isSome := fun r' b nA hb a ha => by
    have hnw := hA.wf.noWrap r' b nA hb
    rw [inRange_iff hnw] at ha
    obtain ⟨i, hi, rfl⟩ := addr_of_range ha.1 ha.2
    exact hk1 _ (hA.wf.mapped r' b nA hb i hi)
  -- a byte of a region of `A` outside `drop` stays data memory
  have hmapA : ∀ r' b nA, (A.regions g)[r']? = some (b, nA) → r' ∉ drop → Mapped st2.data.dmem b nA :=
    fun r' b nA hb hr i hi => by
      have hnw := hA.wf.noWrap r' b nA hb
      obtain ⟨h1, h2⟩ := range_of_addr (b := b) (n := nA) hnw hi
      exact he.kept _ (hk1 _ (hA.wf.mapped r' b nA hb i hi)) (not_inDrop hA2 hr hb h1 h2)
        (.inr ⟨r', b, nA, hb, addrIn hnw hi⟩)
  have hwf2 : (B.envAt k g' st2.data).WF := wf_inherit2 hv hA.wf hinh (fun r' b nA hb => by
    by_cases hr : r' ∈ drop
    · exact .inl (hdrop' r' hr).2
    · exact .inr (hmapA r' b nA hb hr)) hfr
  have hkept : Kept m0.dmem st2.data.dmem := fun a ha => by
    have h1 := hk1 a (hA.kept a ha)
    by_cases hd : InDrop E drop a
    · rw [inDrop_born hA2 hdb hd] at ha
      cases ha
    · exact he.kept a h1 hd (.inl ha)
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
  -- a byte of a range of `A`, the leaf or the callee: dirty in `B`, or in a dropped region
  have hcl : ∀ a, InLim E (A.dirty ++ lim ++ clim) a → InLim (B.envAt k g' st2.data) B.dirty a ∨ InDrop E drop a := by
    rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
    have hc := List.all_eq_true.mp hcov q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with hc | ⟨hcd, hcs⟩
    · exact .inl (covered_spec hv hc ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
    · have hsq := sizeAt_of (c := A.toCut) hb
      exact .inr ⟨q.1, by simpa using hcd, b, sz, hb, by omega, by omega⟩
  refine ⟨by rw [hi]; exact hpc2, hA.fixed.of_low fun j hj => ?_, hwf2,
    Cut2.match_of (fun q hq => ?_) (fun w hw' j hj => ?_) (labels_inherit hv (fun l r h => hA.m.labels l r h) hlo)
      hal, hkept, he.df.trans (hm.df.trans hA.df), fun a ha => ?_, fun r b n hb a hin hd => ?_,
    fun r b n hb o ho => ?_, honw, born_inherit hv hA.born hinh hbo hfr, hP⟩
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
      rcases hx with hx | hx | hx | hx
      · exact not_inLim hA.wf hA' hsz hav (by omega) (by omega) hx
      · exact not_inOuter hnw hA.onw (hA.outer r' b nA hA') (addrIn (i := w.off + j) hnw (by omega)) hx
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
      · rcases hx with hx | ⟨-, hx⟩
        · have := hmap1 r' b nA hA' _ (addrIn (i := w.off + j) hnw (by omega))
          rw [hx] at this
          cases this
        · exact hx ⟨r', b, nA, hA', addrIn hnw (by omega)⟩
    · simp only [copyWord, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨c, hc, ⟨⟨hcr, hco⟩, hcs⟩, hcv⟩ := hc
      split at hcv
      · rename_i v htv
        have hall := beq_iff_eq.mp (List.all_eq_true.mp hcv j (List.mem_range.mpr hj))
        obtain ⟨⟨bq, nq⟩, hA2'⟩ : ∃ q, (A.regions g)[c.2.1]? = some q := by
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
        have hsz := sizeAt_of hA2'
        rw [← hcr]
        refine (hcp c hc (w.off + j) (by omega)).trans ?_
        rw [Env.base_eq (env := E) hA2', hm.withKnownMemory.mem c.2.1 bq nq hA2' (w.off + j) (by omega)]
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
        have hnd' : rA ∉ drop := fun hd => (hdrop' rA hd).2 w.r hwp hrA
        have hmap := (hmapA rA b nA hA' hnd').shift (o := w.off) (n' := 8) (by omega)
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
  · -- the frame
    have hd : ¬InLim (B.envAt k g' st2.data) B.dirty a := fun h => ha (.inl h)
    have hO' : ¬InOuter (O' st2.data) a := fun h => ha (.inr (.inl h))
    have hn0 : m0.dmem.get? a ≠ none := fun h => ha (.inr (.inr h))
    by_cases hX : InLim E (A.dirty ++ lim ++ clim) a
    · rcases hcl a hX with h | h
      · exact absurd h hd
      · exact absurd (inDrop_born hA2 hdb h) hn0
    · have hX' : ¬(InLim E A.dirty a ∨ InLim E lim a ∨ InLim E clim a) := fun h => hX (by
        rw [inLim_append, inLim_append]
        rcases h with h | h | h
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr h)
      have hO : ¬InOuter O a := fun h => (hOO a h).elim hO' fun h => h.elim hn0 hd
      have h1 : st1.data.dmem.get? a ≠ none := fun h1 => by
        have := hk1 a (hA.kept a (by cases h0 : m0.dmem.get? a with
          | none => exact absurd h0 hn0
          | some _ => rfl))
        rw [h1] at this
        cases this
      exact (he.frame a fun h => h.elim (fun h => hX' (.inr (.inr h))) fun h => h.elim hO
        fun h => h.elim (fun h => hd (hnB a h)) fun h => h.elim h1 fun h => hn0 h.1).trans
        ((hf2 a fun h => hX' (.inr (.inl h))).trans (hA.frame a fun h => h.elim (fun h => hX' (.inl h))
          fun h => h.elim hO hn0))
  · -- region bytes outside the dirty ranges
    by_cases hp : r < p
    · obtain ⟨r', nA, hm', hA', hs⟩ := inherited hv hinh hp hb
      have hnw := hA.wf.noWrap r' b nA hA'
      have hinA : InRange b nA a := by
        rw [inRange_iff hnw]
        rw [inRange_iff (by omega)] at hin
        omega
      have hr'd : r' ∉ drop := fun h => (hdrop' r' h).2 r hp hm'
      have hnX : ¬InLim E (A.dirty ++ lim ++ clim) a := fun hX => by
        rcases hcl a hX with h | ⟨rd, hrd, bd, nd, hbd, h1, h2⟩
        · exact hd h
        · have hin' := hinA
          rw [inRange_iff hnw] at hin'
          have := same_region hA.wf hbd hA' ⟨h1, h2⟩ hin'
          exact hr'd (this ▸ hrd)
      have hs2 : st2.data.dmem.get? a = st1.data.dmem.get? a := he.frame a fun h => by
        rcases h with h | h | h | h
        · exact hnX (inLim_append.mpr (.inr h))
        · exact not_inOuter hnw hA.onw (hA.outer r' b nA hA') hinA h
        · obtain ⟨r2, b2, n2, hp2, hb2, h3, h4⟩ := h
          have hap := (hfr r2 hp2 b2 n2 hb2).2.2.1 r b n (by omega) hb
          rw [inRange_iff (by omega)] at hin
          unfold Apart at hap
          omega
        · rcases h with h | ⟨-, h⟩
          · have := hmap1 r' b nA hA' a hinA
            rw [h] at this
            cases this
          · exact h ⟨r', b, nA, hA', hinA⟩
      rw [hs2, hf2 a fun h => hnX (inLim_append.mpr (.inl (inLim_append.mpr (.inr h))))]
      exact hA.still r' b nA hA' a hinA fun h => hnX (inLim_append.mpr (.inl (inLim_append.mpr (.inl h))))
    · have hnw := (hfr r (by omega) b n hb).2.1
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hin
      exact absurd (hnB a ⟨r, b, n, by omega, hb, hin.1, hin.2⟩) hd
  · by_cases hp : r < p
    · exact hout r hp b n hb o ho
    · exact (hfr r (by omega) b n hb).2.2.2.1 o ho

/-- **A call leaf keeping the outer ranges**: `AtO.call` with `O' = O`. -/
theorem AtO.callS (hA : AtO k m0 fsz O A P g st) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {drop : List Nat} {cp : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 res resM A B p S lim clim drop cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEffO m0 (A.envAt k g st.data) O B (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) p clim drop
        st1.data st2.data ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get? ((B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data)
        st2.data).base c.1 + BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data O B (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      P' (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually stepX
      (fun st2 => AtO k m0 fsz O B P' (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  have hok' := hok
  simp only [callOk2, Bool.and_eq_true] at hok'
  have hinh := hok'.1.1.1.1.1.1.2
  refine AtO.call (O' := fun _ => O) hA hm hpc hspec hPc hi hok fun st2 hq => ?_
  obtain ⟨he, hcp, hfr, hal, hP⟩ := hB st2 hq
  refine ⟨he, hcp, hfr, fun a h => .inl h, fun r hr b n hb o ho => ?_, hA.onw, hal, hP⟩
  obtain ⟨r', nA, -, hA', hs⟩ := inherited gC_gok hinh hr hb
  exact (hA.outer r' b nA hA' o ho).mono hs (Nat.le_refl _)

end

end

end X86.Cfg
