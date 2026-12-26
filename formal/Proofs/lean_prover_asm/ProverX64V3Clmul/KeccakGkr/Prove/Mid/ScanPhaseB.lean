module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanKitB

/-!
# `Witness::prove`'s slot scans: phase `b`'s generic steps (x86-64)

Phase `b` of table `t` (`c347`/`c361` for table `0`, `c507`/`c523` for table `1`), generic in the
cuts:

- `inner0B`: the slot's head to its inner loop at offset `0`;
- `inner_nextB`: the inner loop's next step;
- `slot_nextB`: the slot not weighted, the next slot;
- `PB.next`, `VecB.of_eq`: the predicates at the next slot.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.KeccakGkr (slotsUpto slotW slotsUpto_succ)

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d : MachineData} {k : Nat}

omit [Kraken.Labels] in
/-- The slots up to `s + 1`, slot `s` not weighted. -/
theorem slotsUpto_succ_false {w : Array LeanVM.Parameters.E} {s : Nat} (hw : slotW w s = false) :
    slotsUpto w (s + 1) = slotsUpto w s := by
  rw [slotsUpto_succ, hw]
  simp

omit [Kraken.Labels] in
/-- The slots up to `s + 1`, slot `s` weighted. -/
theorem slotsUpto_succ_true {w : Array LeanVM.Parameters.E} {s : Nat} (hw : slotW w s = true) :
    slotsUpto w (s + 1) = slotsUpto w s ++ [s] := by
  rw [slotsUpto_succ, hw]
  rfl

/-- **Phase `b`'s `Vec` at other ghosts**, the tables' kept, the same slots before the slot. -/
theorem VecB.of_eq (h : VecB c k g d) (e : TblG g' g)
    (hup : slotsUpto (wM c k) (sOf g') = slotsUpto (wM c k) (sOf g)) : VecB c k g' d :=
  ⟨by rw [hup, slotsBuf_congr' e]; exact h.slots, by rw [hup, slotsCnt_congr e]; exact h.cnt,
    by rw [hup]; exact h.pos, by rw [hup, slotsCap_congr e]; exact h.le,
    by rw [slotsCap_congr e]; exact h.cap4, by rw [slotsCap_congr e]; exact h.capLt⟩

/-- **The next slot in phase `b`**: slot `s` not weighted, `s + 1` below the slots. -/
theorem PB.next (h : PB c k g d) (e64 : ∀ i < 64, g' i = g i) (e : TblG g' g)
    (hs : sOf g' = sOf g + 1) (hb : g' 65 = wBuf g k + BitVec.ofNat 64 (1536 * (sOf g + 1)))
    (hw : slotW (wM c k) (sOf g) = false) (hlt : sOf g + 1 < nSlots c k) : PB c k g' d :=
  ⟨by rw [tblBl_congr e]; exact h.sk.congrPre e64 e, h.prior.congr e, by rw [hs]; exact hlt,
    by rw [hb, wBuf_congr e64, hs], h.vb.of_eq e (by rw [hs, slotsUpto_succ_false hw])⟩


/-- **Table `k` scanned at its last slot**, not weighted: the `Vec` of phase `b` holds its slots. -/
theorem TblDone.of_last (hvb : VecB c k g d) (hlt : sOf g < nSlots c k)
    (hl : sOf g + 1 = nSlots c k) (hw : slotW (wM c k) (sOf g) = false) : TblDone c k g d := by
  have hsM : slotsM c k = slotsUpto (wM c k) (sOf g) := by
    rw [← slotsUpto_last hlt (by omega), slotsUpto_succ_false hw]
  exact ⟨by rw [hsM]; exact hvb.slots, by rw [hsM]; exact hvb.le, by rw [hsM]; exact hvb.cnt⟩

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **Phase `b`'s slot to its inner loop** (`c347` to `c361`, `c507` to `c523`): the offset `0`. -/
theorem inner0B (he : Entry c) {A B : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PB c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (65, 1536)]) (hAal : A.aliases = [reAlias])
    (hBrs : B.rs = rs0 ++ [(76, 8), (65, 1536)]) (hBal : B.aliases = [reAlias])
    (hBbd : B.bounds = alignFact 0 16 :: [(.var 66, 1489)])
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hWm : writesWithin S limMu = true)
    (hok : edgeOkF 18 [(66, .lit 0)] A B 10 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered [(66, .lit 0)] [] A B) = true) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH B (PBi c t) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g ∧ tOf g' = 0 := by
  have hP := hA.p
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hArs]; rfl
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hs := hm.sameOutside_within hA.wf hWm
  set g' := gOf [(66, .lit 0)] env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have eT : TblG g' g := tblG_of (by decide)
  have e64' : g' 64 = g 64 := gOf_off (by decide)
  have h66 : g' 66 = 0 := rfl
  have h76 : g' 76 = gotAddr "realloc" := (gOf_off (by decide)).trans (g76_eq hA hArs hAal)
  refine ⟨g', edge_stepX (B := B) (σ := [(66, .lit 0)]) he hA hm hpc (writesWithin_of_edgeOkF hok)
    hok hcv (by decide) (by rw [hBrs]; rfl) (fresh2_none (by rw [hBrs, rs0_eq]; decide))
    (reAlias_at (hBrs.trans rfl) h76 hBal fun _ h ↦ by cases h) hBbd (fun q hq ↦ ?_)
    fun hk _ hdf ↦ ⟨(hP.walk he ht hb0 hk hs hdf).congr e64 eT e64' (gOf_off (by decide)),
      0, by decide, h66, fun z hz ↦ absurd hz (by omega)⟩,
    by simp only [sOf, e64'], by simp only [tOf, h66]; rfl⟩
  simp only [List.mem_singleton] at hq
  subst hq
  show (g' 66).toNat < 1489
  rw [h66]
  decide

/-- **Phase `b`'s inner loop's next step** (`c361`, `c523`, back to themselves). -/
theorem inner_nextB (he : Entry c) {A : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PBi c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (65, 1536)]) (hAal : A.aliases = [reAlias])
    (hAbd : A.bounds = alignFact 0 16 :: [(.var 66, 1489)])
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + A.i))
    (hWm : writesWithin S limMu = true)
    (hok : edgeOkF 18 σinner A A 10 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered σinner [] A A) = true)
    (h0 : (wTest 0).eval (A.envAt k g st.data) = true)
    (h1 : (wTest 1).eval (A.envAt k g st.data) = true)
    (hend : endTest.eval (A.envAt k g st.data) = false) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH A (PBi c t) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g ∧ tOf g' = tOf g + 1 := by
  have hP := hA.p
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hArs]; rfl
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hs := hm.sameOutside_within hA.wf hWm
  have h9 : env.base 9 = wBuf g t + BitVec.ofNat 64 (1536 * sOf g) := by
    rw [Env.base_eq (b := g 65) (n := 1536) (regions9 hArs)]
    exact hP.base
  obtain ⟨t', ht', h66, hz, hc0, hc1, hce⟩ :=
    inner_conds' he hP.sk (by omega) hP.lt rfl rfl h9 hP.inner
  rw [h0, eq_comm, decide_eq_true_eq] at hc0
  rw [h1, eq_comm, decide_eq_true_eq] at hc1
  rw [hend, eq_comm, decide_eq_false_iff_not] at hce
  set g' := gOf σinner env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have eT : TblG g' g := tblG_of (by decide)
  have e64' : g' 64 = g 64 := gOf_off (by decide)
  have e65 : g' 65 = g 65 := gOf_off (by decide)
  have h66' : g' 66 = BitVec.ofNat 64 (48 * (t' + 1)) := by
    show (Sym.bin .add .W64 (.var 66) (.lit 48)).eval env = _
    rw [add_eval 48 (show (Sym.var 66).eval env = _ from h66)]
    congr 1
  have h76 : g' 76 = gotAddr "realloc" := (gOf_off (by decide)).trans (g76_eq hA hArs hAal)
  refine ⟨g', edge_stepX (B := A) (σ := σinner) he hA hm hpc (writesWithin_of_edgeOkF hok) hok hcv
    (by decide) hA0 (fresh2_none (by rw [hArs, rs0_eq]; decide))
    (reAlias_at hArs h76 hAal fun _ h ↦ by cases h) hAbd (fun q hq ↦ ?_)
    fun hk _ hdf ↦ ⟨(hP.toPB.walk he ht hb0 hk hs hdf).congr e64 eT e64' e65,
      InnerAt.next hz hc0 hc1 (by omega) e64' h66'⟩,
    by simp only [sOf, e64'], ?_⟩
  · simp only [List.mem_singleton] at hq
    subst hq
    show (g' 66).toNat < 1489
    rw [h66', toNat_ofNat_lt (by omega)]
    omega
  · simp only [tOf, h66', h66, toNat_ofNat_lt (show 48 * (t' + 1) < 2 ^ 64 by omega),
      toNat_ofNat_lt (show 48 * t' < 2 ^ 64 by omega)]
    omega

/-- **The next slot of phase `b`** (`c361` to `c347`, `c523` to `c507`): the inner loop's last
step's weights zero, so slot `s` is not weighted; `s + 1` below the slots. -/
theorem slot_nextB (he : Entry c) {A B : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PBi c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (65, 1536)]) (hAlab : A.labels = entryC.labels)
    (hAal : A.aliases = [reAlias])
    (hBrs : B.rs = rs0 ++ [(76, 8), (65, 1536)]) (hBal : B.aliases = [reAlias])
    (hBbd : B.bounds = [alignFact 0 16]) (hBro : ∀ r ∈ entryC.ro, r ∈ B.ro) (h8ro : 8 ∈ B.ro)
    (h8b : 8 ∉ B.born) (hb9 : (t = 0 ∧ 9 ∈ B.born) ∨ (t = 1 ∧ 9 ∉ B.born ∧ 9 ∈ B.ro))
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hWm : writesWithin S limMu = true)
    (hok : edgeOkF 18 σslot A B 9 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered σslot [] A B) = true)
    (hnl : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var (lenV t)) (.lit 6)))).eval (A.envAt k g st.data) = true)
    (h0 : (wTest 0).eval (A.envAt k g st.data) = true)
    (h1 : (wTest 1).eval (A.envAt k g st.data) = true)
    (hend : endTest.eval (A.envAt k g st.data) = true) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH B (PB c t) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1 := by
  have hP := hA.p
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hArs]; rfl
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hs := hm.sameOutside_within hA.wf hWm
  have hk1 := hm.kept_ro hA.wf
  have h9 : env.base 9 = wBuf g t + BitVec.ofNat 64 (1536 * sOf g) := by
    rw [Env.base_eq (b := g 65) (n := 1536) (regions9 hArs)]
    exact hP.base
  obtain ⟨t', ht', h66, hz, hc0, hc1, hce⟩ :=
    inner_conds' he hP.sk (by omega) hP.lt rfl rfl h9 hP.inner
  rw [h0, eq_comm, decide_eq_true_eq] at hc0
  rw [h1, eq_comm, decide_eq_true_eq] at hc1
  rw [hend, eq_comm, decide_eq_true_eq] at hce
  subst hce
  have hsl : sOf g < nSlots c t := hP.lt
  have hlt : sOf g + 1 < nSlots c t := by
    have := last_eval hP.sk (t := t) (by omega) hsl (env := env) rfl
    rw [SBool.eval, this] at hnl
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hnl
    omega
  obtain ⟨hlen, hlt63⟩ := hP.sk.len (t := t) (by omega)
  have hn64 : nSlots c t < 2 ^ 64 := by unfold nSlots; omega
  have hv64 : env.vars 64 = BitVec.ofNat 64 (sOf g) := (toNat_ofNat_eq (g 64)).symm
  set g' := gOf σslot env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have eT : TblG g' g := tblG_of (by decide)
  have h64 : g' 64 = BitVec.ofNat 64 (sOf g + 1) := succ_eval hv64
  have hsO : sOf g' = sOf g + 1 := by rw [sOf, h64, toNat_ofNat_lt (by omega)]
  have h65 : g' 65 = wBuf g t + BitVec.ofNat 64 (1536 * (sOf g + 1)) := by
    show (slotSub (.ptr 9 1576)).eval env = _
    rw [slot_next_eval h9, add_add_ofNat]
    congr 2
  have h76 : g' 76 = gotAddr "realloc" := (gOf_off (by decide)).trans (g76_eq hA hArs hAal)
  have hw : slotW (wM c t) (sOf g) = false := slotW_of_inner hz hc0 hc1
  have hPw : ∀ {d'}, Kept st.data.dmem d'.dmem → SameOutside st.data.dmem d'.dmem (InLim env limMu) →
      d'.df = st.data.df → PB c t g' d' := fun hk hs' hdf ↦
    (hP.toPB.walk he ht hb0 hk hs' hdf).next e64 eT hsO h65 hw hlt
  have hfr : Fresh2 c.m0 st'.data (Out c) B g' 8 :=
    fresh_slot he (hA.kept.trans hk1) (regions_pre_of hA hArs hAlab hBrs e64) hBrs hBro h8ro h8b
      h76 (by omega) hb9 (s := sOf g + 1) (by rw [h65, wBuf_congr e64]) hlt
      (hPw hk1 hs hm.df).sk
  refine ⟨g', edge_stepX (B := B) (σ := σslot) he hA hm hpc (writesWithin_of_edgeOkF hok) hok hcv
    (by decide) (by rw [hBrs]; rfl) (fun r hr ↦ hfr r (by omega))
    (reAlias_at (hBrs.trans rfl) h76 hBal fun _ h ↦ by cases h) hBbd (fun q hq ↦ by cases hq)
    fun hk _ hdf ↦ hPw hk (hm.sameOutside_within hA.wf hWm) hdf, hsO⟩

/-- **A weight of phase `b`'s pair nonzero**: slot `s` weighted. -/
theorem PBi.weighted (he : Entry c) {A : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PBi c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (65, 1536)]) {o : Nat} (ho : o < 2)
    (h : (wTest o).eval (A.envAt k g st.data) = false) : slotW (wM c t) (sOf g) = true := by
  have hP := hA.p
  have h9 : (A.envAt k g st.data).base 9 = wBuf g t + BitVec.ofNat 64 (1536 * sOf g) := by
    rw [Env.base_eq (b := g 65) (n := 1536) (regions9 hArs)]
    exact hP.base
  obtain ⟨t', ht', -, -, hc0, hc1, -⟩ := inner_conds' he hP.sk (by omega) hP.lt rfl rfl h9 hP.inner
  rcases (show o = 0 ∨ o = 1 by omega) with rfl | rfl
  · rw [h, eq_comm, decide_eq_false_iff_not] at hc0
    exact slotW_of_ne (z := 2 * t') (by omega) (by simpa using hc0)
  · rw [h, eq_comm, decide_eq_false_iff_not] at hc1
    exact slotW_of_ne (z := 2 * t' + 1) (by omega) (by simpa [Nat.add_assoc] using hc1)

/-- **Phase `b`'s inner loop's last step, both weights zero**: slot `s` not weighted. -/
theorem PBi.zero (he : Entry c) {A : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PBi c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (65, 1536)])
    (h0 : (wTest 0).eval (A.envAt k g st.data) = true)
    (h1 : (wTest 1).eval (A.envAt k g st.data) = true)
    (hend : endTest.eval (A.envAt k g st.data) = true) : slotW (wM c t) (sOf g) = false := by
  have hP := hA.p
  have h9 : (A.envAt k g st.data).base 9 = wBuf g t + BitVec.ofNat 64 (1536 * sOf g) := by
    rw [Env.base_eq (b := g 65) (n := 1536) (regions9 hArs)]
    exact hP.base
  obtain ⟨t', ht', -, hz, hc0, hc1, hce⟩ := inner_conds' he hP.sk (by omega) hP.lt rfl rfl h9 hP.inner
  rw [h0, eq_comm, decide_eq_true_eq] at hc0
  rw [h1, eq_comm, decide_eq_true_eq] at hc1
  rw [hend, eq_comm, decide_eq_true_eq] at hce
  subst hce
  exact slotW_of_inner hz hc0 hc1

end

end ProverX64V3Clmul.KeccakGkr.Prove
