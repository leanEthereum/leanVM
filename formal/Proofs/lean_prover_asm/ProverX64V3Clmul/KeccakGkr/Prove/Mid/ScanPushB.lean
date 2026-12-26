module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanPhaseB

/-!
# `Witness::prove`'s slot scans: phase `b`'s pushes (x86-64)

A weighted slot of phase `b` pushed into its table's `Vec` (region `9` the entry, ghost `75`,
`slotsBuf + 8 · count`), generic in the table `t` and the cuts:

- `pushAt_eval`, `g75_eq`: the entry's address;
- `push_entryB`: from the inner loop (`PBi`), room in the `Vec`, to the push's cut (`PPush`);
- `push_doneB`: a push's leaf's facts: the scans' facts and the `Vec` with slot `s` pushed;
- `TblDone.congr'`: a table scanned, at ghosts that keep its `Vec` and count.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.KeccakGkr (slotsUpto slotW)

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d : MachineData} {k : Nat}

/-- Entry `n` of the `usize`s at ghost `p`, ghost `j` holding `n`. -/
theorem pushAt_eval {env : Env} {p j n : Nat} (h : env.vars j = BitVec.ofNat 64 n) :
    (pushAt p j).eval env = env.vars p + BitVec.ofNat 64 (8 * n) := by
  show BinOp.apply .add .W64 (env.vars p) (BinOp.apply .mul .W64 (env.vars j) (BitVec.ofNat 64 8)) = _
  simp only [BinOp.apply, low_W64, ext_W64, h, ← BitVec.ofNat_mul, Nat.mul_comm n 8]

/-- A ghost an edge setting only `j` keeps. -/
theorem gOf_one {j i : Nat} {x : Sym} {env : Env} (h : j ≠ i) : gOf [(j, x)] env i = env.vars i :=
  gOf_keep fun q hq he ↦ by
    simp only [List.mem_singleton] at hq
    subst hq
    exact h he

/-- **A table scanned**, at ghosts with the same `Vec` and count. -/
theorem TblDone.congr' {j : Nat} (h : TblDone c j g d) (e1 : slotsBuf g' j = slotsBuf g j)
    (e2 : slotsCap g' j = slotsCap g j) (e3 : slotsCnt g' j = slotsCnt g j) : TblDone c j g' d :=
  ⟨by rw [e1]; exact h.slots, by rw [e2]; exact h.le, by rw [e3]; exact h.cnt⟩

/-- **Table `t`'s `Vec`'s block**: its capacity nonzero. -/
theorem tblBl_of (h : VecB c k g d) : tblBl g k = [(slotsBuf g k, 8 * (slotsCap g k).toNat)] :=
  capBl_of_ne fun h0 ↦ by have := h.cap4; rw [h0] at this; simp at this

omit [Kraken.Labels] in
/-- **A range inside a block**: `n` bytes `o` into the block at `b`. -/
theorem inRange_in {b p : BitVec 64} {o n m : Nat} (hnw : b.toNat + m ≤ 2 ^ 64) (hom : o + n ≤ m)
    (hp : InRange (b + BitVec.ofNat 64 o) n p) : InRange b m p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨i, hi, -⟩ := eq_add_of_inRange hp; omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at hp
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  omega

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **The entry's address** at a push's cut (alias `pushAt b n` of region `9`): ghost `75`. -/
theorem g75_eq {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A P g st (rtRel (RelC c)))
    (hrs : A.rs = rs0 ++ [(76, 8), (75, 8)]) {b n : Nat}
    (hal : A.aliases = reAlias :: [(pushAt b n, 9, 0)]) :
    (pushAt b n).eval (A.envAt k g st.data) = g 75 := by
  have h := hA.m.aliases (pushAt b n) 9 0 (by
    show A.aliases.lookup (pushAt b n) = _
    have h1 : (Sym.bin .add .W64 (.var b) (.bin .mul .W64 (.var n) (.lit 8)) ==
        Sym.label (gotLabel "realloc")) = false := beq_false_of_ne fun h ↦ Sym.noConfusion h
    rw [hal]
    simp [List.lookup, reAlias, pushAt, h1])
  rw [Env.base_eq (n := 8) (regions9 hrs)] at h
  simpa using h

/-- **From phase `b`'s inner loop to a push** (`c361` to `c337`, `c523` to `c584`): the pair's
weight `o` nonzero, so slot `s` weighted; room in the `Vec`; region `9` the entry. -/
theorem push_entryB (he : Entry c) {A B : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PBi c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (65, 1536)]) (hAlab : A.labels = entryC.labels)
    (hAal : A.aliases = [reAlias]) {b n cp : Nat}
    (hbV : ∀ g, slotsBuf g t = g b) (hnV : ∀ g, slotsCnt g t = g n)
    (hcV : ∀ g, slotsCap g t = g cp) (hb64 : 64 ≤ b ∧ b ≠ 75) (hn64 : 64 ≤ n ∧ n ≠ 75)
    (hBrs : B.rs = rs0 ++ [(76, 8), (75, 8)]) (hBal : B.aliases = reAlias :: [(pushAt b n, 9, 0)])
    (hBbd : B.bounds = [alignFact 0 16]) (hBro : B.ro = entryC.ro ++ [8]) (hBborn : B.born = [9])
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hWm : writesWithin S limMu = true)
    (hok : edgeOkF 18 [(75, pushAt b n)] A B 9 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered [(75, pushAt b n)] [] A B) = true)
    (hroom : (SBool.cmp .eq .W64 (.var n) (.var cp)).eval (A.envAt k g st.data) = false)
    {o : Nat} (ho : o < 2) (hw : (wTest o).eval (A.envAt k g st.data) = false) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH B (PPush c t) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g := by
  have hP := hA.p
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hArs]; rfl
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hs := hm.sameOutside_within hA.wf hWm
  have hk1 := hm.kept_ro hA.wf
  have h9 : env.base 9 = wBuf g t + BitVec.ofNat 64 (1536 * sOf g) := by
    rw [Env.base_eq (b := g 65) (n := 1536) (regions9 hArs)]
    exact hP.base
  -- slot `s` weighted
  have hwt : slotW (wM c t) (sOf g) = true := by
    obtain ⟨t', ht', -, -, hc0, hc1, -⟩ := inner_conds' he hP.sk (by omega) hP.lt rfl rfl h9 hP.inner
    rcases (show o = 0 ∨ o = 1 by omega) with rfl | rfl
    · rw [hw, eq_comm, decide_eq_false_iff_not] at hc0
      exact slotW_of_ne (z := 2 * t') (by omega) (by simpa using hc0)
    · rw [hw, eq_comm, decide_eq_false_iff_not] at hc1
      exact slotW_of_ne (z := 2 * t' + 1) (by omega) (by simpa [Nat.add_assoc] using hc1)
  -- room: the count below the capacity
  set L := (slotsUpto (wM c t) (sOf g)).length with hL
  have hcap := hP.vb.capLt
  have hle := hP.vb.le
  have hn' : g n = BitVec.ofNat 64 L := by rw [← hnV g]; exact hP.vb.cnt
  have hroom' : L < (slotsCap g t).toNat := by
    refine Nat.lt_of_le_of_ne hle fun he' ↦ ?_
    have : g n = g cp := by rw [hn', he', ← hcV g, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [show (SBool.cmp .eq .W64 (.var n) (.var cp)).eval env = (g n == g cp) from by
      simp [SBool.eval, CmpOp.apply, low_W64, Sym.eval]; rfl, this] at hroom
    simp at hroom
  -- the entry: in the `Vec`'s block, a block of the run
  set g' := gOf [(75, pushAt b n)] env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_one (by omega)
  have eT : TblG g' g := fun i hi ↦ gOf_one (by simp at hi; omega)
  have e64' : g' 64 = g 64 := gOf_one (by decide)
  have e65 : g' 65 = g 65 := gOf_one (by decide)
  have hgb : g' b = g b := gOf_one (Ne.symm hb64.2)
  have hgn : g' n = g n := gOf_one (Ne.symm hn64.2)
  have h75 : g' 75 = slotsBuf g t + BitVec.ofNat 64 (8 * L) := by
    show (pushAt b n).eval env = _
    rw [pushAt_eval (show env.vars n = _ from hn'), hbV]
    rfl
  have hblk : (slotsBuf g t, 8 * (slotsCap g t).toNat) ∈ scanBl c g (preBl g t ++ tblBl g t) :=
    ex_scanBl _ (List.mem_append_right _ (by rw [tblBl_of hP.vb]; exact List.mem_singleton_self _))
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hP.sk.run
  obtain ⟨hmap, hnw, hown⟩ := hr.sub_owned hblk (o := 8 * L) (n := 8) (by omega)
  have h76 : g' 76 = gotAddr "realloc" := (gOf_one (by decide)).trans (g76_eq hA hArs hAal)
  have hfr : Fresh2 c.m0 st'.data (Out c) B g' 8 :=
    fresh_scan he le_rfl (hA.kept.trans hk1) (regions_pre_of hA hArs hAlab hBrs e64)
      (by rw [hBro]; exact fun r hr ↦ List.mem_append_left _ hr)
      (by simp [Cut.regions, hBrs, rs0_eq]) (by rw [regions8 hBrs, h76])
      (by rw [hBro]; simp) (by rw [hBborn]; decide) (regions9 hBrs) (by decide)
      (by rw [h75]; exact fun i hi ↦ hk1 _ (hmap i hi)) (by rw [h75]; exact hnw)
      (.inl ⟨by rw [hBborn]; simp, by rw [h75]; exact hown⟩)
  refine ⟨g', edge_stepX (B := B) (σ := [(75, pushAt b n)]) he hA hm hpc
    (writesWithin_of_edgeOkF hok) hok hcv (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; show (75 : Nat) ≠ 17; decide)
    (by rw [hBrs]; rfl)
    (fun r hr ↦ hfr r (by omega)) (reAlias_at (hBrs.trans rfl) h76 hBal fun q hq ↦ ?_)
    (bnds := []) hBbd (fun q hq ↦ by cases hq) fun hk _ hdf ↦ ?_, by simp only [sOf, e64']⟩
  · simp only [List.mem_singleton] at hq
    subst hq
    show (pushAt b n).eval (B.envAt k g' st'.data) = (B.envAt k g' st'.data).base 9 + _
    rw [Env.base_eq (n := 8) (regions9 hBrs), show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
      BitVec.add_zero, pushAt_eval (show g' n = _ by rw [hgn, hn']), h75]
    show g' b + _ = _
    rw [hgb, hbV]
  · have hPB := (hP.toPB.walk he ht hb0 hk (hm.sameOutside_within hA.wf hWm) hdf).congr e64 eT
      e64' e65
    have hsO : sOf g' = sOf g := by simp only [sOf, e64']
    exact ⟨hPB.sk, hPB.prior, hPB.lt, by rw [hsO]; exact hwt, hPB.vb,
      by rw [hsO, slotsCap_congr eT]; exact hroom'⟩

/-- **A push's leaf** (from `c337`, `c414`, `c584`): the leaf writes below `mu` and the entry, the
slot into it; the scans' facts kept, the `Vec` with slot `s` pushed. -/
theorem push_doneB (he : Entry c) {A : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PPush c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (75, 8)]) {b n : Nat}
    (hAal : A.aliases = reAlias :: [(pushAt b n, 9, 0)])
    (hbV : ∀ g, slotsBuf g t = g b) (hnV : ∀ g, slotsCnt g t = g n)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hW : writesWithin S (limMu ++ [(9, 0, 8)]) = true)
    (hw : ∀ i < 8, findWrite 9 (0 + i) S.mem = some (.var 64, i)) :
    ScanK c (preBl g t ++ tblBl g t) g st'.data ∧ Prior c t g st'.data ∧
      UsizesAt st'.data.dmem (slotsBuf g t) (slotsUpto (wM c t) (sOf g + 1)) := by
  have hP := hA.p
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hArs]; rfl
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hs := hm.sameOutside_within hA.wf hW
  have hk1 := hm.kept_ro hA.wf
  set L := (slotsUpto (wM c t) (sOf g)).length with hL
  have hn' : g n = BitVec.ofNat 64 L := by rw [← hnV g]; exact hP.vb.cnt
  have h75 : g 75 = slotsBuf g t + BitVec.ofNat 64 (8 * L) := by
    rw [← g75_eq hA hArs hAal, pushAt_eval (show env.vars n = _ from hn'), hbV]
    rfl
  have h9 : env.regions[9]? = some (g 75, 8) := regions9 hArs
  have htb := tblBl_of hP.vb
  set x := (slotsBuf g t, 8 * (slotsCap g t).toNat)
  have hblk : x ∈ scanBl c g (preBl g t ++ tblBl g t) :=
    ex_scanBl _ (List.mem_append_right _ (by rw [htb]; exact List.mem_singleton_self _))
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hP.sk.run
  have hnw : (slotsBuf g t).toNat + 8 * (slotsCap g t).toNat ≤ 2 ^ 64 := hr.blockNw hblk
  have hroom := hP.room
  have h75N : (g 75).toNat = (slotsBuf g t).toNat + 8 * L := by
    rw [h75]; exact toNat_add_ofNat _ _ (by omega)
  have hnw9 : (g 75).toNat + 8 ≤ 2 ^ 64 := by omega
  have hin9 : ∀ p, InLim env [(9, 0, 8)] p → InRange x.1 x.2 p := fun p hp ↦
    inRange_in hnw (m := 8 * (slotsCap g t).toNat) (o := 8 * L) (n := 8) (by omega) (by rw [← h75]; exact inLim_region h9 le_rfl hnw9 hp)
  have hW' : ∀ p, InLim env (limMu ++ [(9, 0, 8)]) p →
      InLim env limMu p ∨ ∃ y ∈ preBl g t ++ tblBl g t, InRange y.1 y.2 p := fun p hp ↦ by
    rcases inLim_append.mp hp with h | h
    · exact .inl h
    · exact .inr ⟨x, List.mem_append_right _ (by rw [htb]; exact List.mem_singleton_self _), hin9 p h⟩
  have hsk := hP.sk.walkEx he hk1 hb0 hs hW' (hm.df.trans hP.sk.k.df)
  -- the tables before `t` kept: apart from table `t`'s block
  have hskx : ScanK c (preBl g t ++ [x]) g st.data := by rw [← htb]; exact hP.sk
  have hpre : AgreeBl (preBl g t) st.data.dmem st'.data.dmem :=
    hskx.agree_pre he hs fun p hp ↦ by
      rcases inLim_append.mp hp with h | h
      · exact .inl (limMu_stack he hb0 h)
      · exact .inr (hin9 p h)
  have hprior : Prior c t g st'.data :=
    hP.prior.keep fun _ hj ↦ hpre.of_sub (prior_mem ht hj)
  -- the slots before `s` kept: below the entry
  have hag : AgreeOn st.data.dmem st'.data.dmem (slotsBuf g t) (8 * L) := fun i hi ↦
    hs _ fun hw' ↦ by
      rcases inLim_append.mp hw' with h | h
      · exact he.block_not_stack hr hblk
          (inRange_of_lt _ (show i < 8 * (slotsCap g t).toNat by omega))
          (limMu_stack he hb0 h)
      · have h1 := inLim_region h9 le_rfl hnw9 h
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnw9, h75N,
          toNat_add_ofNat _ _ (show (slotsBuf g t).toNat + i < 2 ^ 64 by omega)] at h1
        omega
  have hx := leaf_usize hm h9 (off := 0) (by decide) hw
  simp only [show (BitVec.ofNat 64 0 : BitVec 64) = 0 from rfl, add_zero, h75] at hx
  refine ⟨hsk, hprior, ?_⟩
  rw [slotsUpto_succ_true hP.w]
  exact usizesAt_snoc hP.vb.slots hag (by rw [← hL]; exact hx) (by omega)

/-- **A push's entry's bytes**: in its table's `Vec`'s block, outer memory or unmapped at the
entry. -/
theorem push_out {A : Cut2} {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A (PPush c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (75, 8)]) {b n : Nat}
    (hAal : A.aliases = reAlias :: [(pushAt b n, 9, 0)])
    (hbV : ∀ g, slotsBuf g t = g b) (hnV : ∀ g, slotsCnt g t = g n) :
    ∀ i < 8, Out c (g 75 + BitVec.ofNat 64 i) ∨ Unm c.m0 (g 75 + BitVec.ofNat 64 i) := by
  have hP := hA.p
  set L := (slotsUpto (wM c t) (sOf g)).length with hL
  have hn' : g n = BitVec.ofNat 64 L := by rw [← hnV g]; exact hP.vb.cnt
  have h75 : g 75 = slotsBuf g t + BitVec.ofNat 64 (8 * L) := by
    rw [← g75_eq hA hArs hAal, pushAt_eval (show (A.envAt k g st.data).vars n = _ from hn'), hbV]
    rfl
  have hblk : (slotsBuf g t, 8 * (slotsCap g t).toNat) ∈ scanBl c g (preBl g t ++ tblBl g t) :=
    ex_scanBl _ (List.mem_append_right _ (by rw [tblBl_of hP.vb]; exact List.mem_singleton_self _))
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hP.sk.run
  have hnw := hr.blockNw hblk
  have hroom := hP.room
  intro i hi
  refine hr.block_out hblk (inRange_in hnw (o := 8 * L) (n := 8) (by simp only at hnw ⊢; omega) ?_)
  rw [← h75]
  exact inRange_of_lt _ hi

/-- **A push's leaf at a cut** that drops the entry (region `9`), its new regions from `p` on
fresh: `edge_stepD` with `push_doneB`'s facts. -/
theorem push_edge (he : Entry c) {A B : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PPush c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (75, 8)]) {b n : Nat}
    (hAal : A.aliases = reAlias :: [(pushAt b n, 9, 0)])
    (hAd : A.dirty = [(0, 0, 2008), (3, 0, 288), (9, 0, 8)])
    (hbV : ∀ g, slotsBuf g t = g b) (hnV : ∀ g, slotsCnt g t = g n)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hW : writesWithin S (limMu ++ [(9, 0, 8)]) = true)
    (hw : ∀ i < 8, findWrite 9 (0 + i) S.mem = some (.var 64, i)) {σ : List (Nat × Sym)} {p : Nat}
    (hok : edgeOkF 18 σ A B p S (lim0 ++ [(9, 0, 8)]) = true)
    (hcv : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered σ [] A B) = true)
    (h17 : ∀ q ∈ σ, q.1 ≠ 17) (hB0 : B.rs[0]? = some (17, 2016))
    (hfr : ScanK c (preBl g t ++ tblBl g t) g st'.data →
      Fresh2 c.m0 st'.data (Out c) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {bnds : List (Sym × Nat)} (hBbd : B.bounds = alignFact 0 16 :: bnds)
    (hbd : ∀ q ∈ bnds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    {PB' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ScanK c (preBl g t ++ tblBl g t) g st'.data → Prior c t g st'.data →
      UsizesAt st'.data.dmem (slotsBuf g t) (slotsUpto (wM c t) (sOf g + 1)) →
      PB' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 2008 (Out c) NoH B PB' (gOf σ (A.envAt k g st.data)) st' (rtRel (RelC c)) := by
  obtain ⟨hsk, hpr, hu⟩ := push_doneB he ht hA hArs hAal hbV hnV hm hW hw
  exact edge_stepD he hA (r := 9) (b := g 75) (n := 8) (regions9 hArs) hAd hm hpc hok hcv h17 hB0
    (hfr hsk) hal hBbd hbd (push_out hA hArs hAal hbV hnV) (hP hsk hpr hu)

end

end ProverX64V3Clmul.KeccakGkr.Prove
