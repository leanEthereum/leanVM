module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueInlLoop

/-!
# `AtInstance::value`'s dispatch: the inline path's end (x86-64)

From the tasks done (`c1526`), `IN_TASK` cleared (`1528`), to the dispatch's end (`c1529`) with
`P1529`:

- `pi_W`: the inline path's writes off the run's blocks, the dispatch's shared bytes and the frame
  from byte `96`;
- `slot_end`: the accumulator's words at the end: tag `1`, the value `accT c (tasksM c · 512)`;
- `acc_end`: the accumulators combine to `accM c` (`combine_one`: only `w0`'s tag is not `0`);
- `run_end`: the run holds at the end (`RunAt.of_disp`: the publication, the accumulator's writes as
  a call's output, the frame's and `IN_TASK`'s as the join's);
- `p1529_end`, `edge1526`: back at `c1529`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.FieldE (F192Unreduced)
open ProverX64V3Clmul.Mle.FillTab (Disp)
open VTramp (accOfIx gOf_keep')

public section

variable [Host] {k : Nat} {x : VI}

/-! ## Bytes the inline path does not write -/

/-- A shared byte of the head's is none of the inline path's writes but `IN_TASK`. -/
theorem shared_notW (hx : x.Ok k) {q : BitVec 64} (hs : x.c.X.Shared x.lines x.d0.dmem q)
    (hit : q ≠ x.c.X.it) : ¬x.W q := by
  rintro (h | h | h)
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
    exact hx.hr.stackX _ (.inl (hx.he.frame_stack (by omega))) hs
  · exact (hx.slot_facts h).1 hs
  · exact hit h

/-- A frame byte from `96` is none of the inline path's writes. -/
theorem frame_notW (hx : x.Ok k) {o : Nat} (h96 : 96 ≤ o) (ho : o < 2016) :
    ¬x.W (x.c.base + BitVec.ofNat 64 o) := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := hx.he.rsp_toNat
  have hst := hx.he.frame_stack ho
  rintro (h | h | h)
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  · exact (hx.slot_facts h).2.1 hst
  · exact hx.hr.stackX _ (.inl hst) (shared_it h)

/-- **A byte of a block of the run but the buffer** is as at the head. -/
theorem blk_end {L : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {d : MachineData}
    (hx : x.Ok k) (hP : PI x L g d) {b : Region} (hb : b ∈ blk1239 x.c x.g) {q : BitVec 64}
    (hin : InRange b.1 b.2 q) : d.dmem.get? q = x.d0.dmem.get? q :=
  (elem_same hx hP hb hin).trans
    (block_same hx.he hx.hr hx.inl.keep (List.mem_cons_of_mem _ hb) hin)

/-- **The first claim's `mu`** in the frame is as at the head. -/
theorem mu_end {L : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {d : MachineData}
    (hx : x.Ok k) (hP : PI x L g d) :
    AgreeOn x.d0.dmem d.dmem (BitVec.ofNat 64 (fr x.c 1560)) (24 * (firstM x.c).mu.length) :=
  .of_get fun i hi ↦ by
    have hl : (firstM x.c).mu.length = 16 := muM_length hx.he
    rw [hl] at hi
    rw [show BitVec.ofNat 64 (fr x.c 1560) = x.c.base + BitVec.ofNat 64 1576 by
      simp only [fr, BitVec.ofNat_toNat, BitVec.setWidth_eq], add_add_ofNat]
    refine (hP.2.2.2.2.1 _ (frame_notW hx (by omega) (by omega))).trans ?_
    exact frame_same hx.he hx.hr hx.inl.keep (by omega) (by omega)
      (offValue' hx.he (by omega) (.inr (by omega)) (.inr (by omega)))

/-! ## The accumulators -/

/-- Another worker's tag at the end is `0`. -/
theorem tag_end {L : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {d : MachineData}
    (hx : x.Ok k) (hP : PI x L g d) {w : Nat} (hw : w < x.c.X.T) (hne : w ≠ x.c.X.w0) :
    slotTag d.dmem (slotA (x.g 131) w) = 0 := by
  have ht := hx.hV.p.2 w hw
  have hnw := hx.bufNw
  refine (ht.of_agree fun i hi ↦ ?_).2
  have hin : InRange (x.g 131) (128 * x.c.X.T) (slotA (x.g 131) w + BitVec.ofNat 64 i) := by
    rw [slotA, add_add]; exact inRange_of_lt _ (by omega)
  refine (hP.2.2.2.2.1 _ fun h ↦ ?_).trans
    (block_same hx.he hx.hr hx.inl.keep List.mem_cons_self hin)
  rcases h with h | h | h
  · obtain ⟨j, hj, e⟩ := eq_add_of_inRange h
    exact hx.he.block_not_stack hx.hr List.mem_cons_self hin (e ▸ hx.he.frame_stack (by omega))
  · exact slot_apart hnw hx.w0T hw (Ne.symm hne) h (by unfold SlotByte; exact inRange_of_lt _ (by omega))
  · exact (hx.hr.blOff _ List.mem_cons_self _ hin).1 (shared_it h)

/-- **The accumulators combine to the worker's**: `w0`'s accumulator's value. -/
theorem combine_end {L : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {d : MachineData}
    (hx : x.Ok k) (hP : PI x L g d) :
    combine uxor uzero x.c.X.T (decT (x.g 131) x.c.X.T d.dmem) = slotDec d.dmem x.slot := by
  rw [combine_one hx.w0T fun w hw hne ↦ tag_end hx hP hw hne, decT, ite_eq_left hx.w0T]

/-- **A word of a cut at the next state**, the leaf's writes off it. -/
theorem word_next {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k x.c.m0 2008 (Out x.c) NoH A P g st)
    {w : Write} (hw : w ∈ A.words) (hn : w.n = 8)
    (hun : ∀ i < 8, st'.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i))) :
    WordAt st'.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8
      (w.v.eval (A.envAt k g st.data)).toNat := by
  refine wordAt_of_bytesAt' (fun i hi ↦ ?_) (w.v.eval _).isLt
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range, add_add_ofNat, hun i hi]
  exact hA.m.known w hw i (hn ▸ hi)

/-! ## The run -/

/-- **The pool's memory and the statics at the end** are the head's. -/
theorem pool_same {L : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {d : MachineData}
    (hx : x.Ok k) (hP : PI x L g d) (hT : 2 ≤ x.c.X.T) {q : BitVec 64}
    (hq : PoolMem x.c.X.p x.c.X.wp x.c.X.T x.d0.dmem q ∨ ProverX64V3Clmul.Runtime.Statics q) :
    d.dmem.get? q = x.d0.dmem.get? q := by
  have PP := hx.hdisp.pool hT
  rcases hq with hq | hq
  · exact (hP.2.2.2.2.1 q (shared_notW hx (.inl (.inl ⟨hT, hq⟩)) fun e ↦ PP.itApart (e ▸ hq))).trans
      (hx.inl.pool q hT hq)
  · obtain ⟨a, b, e⟩ := statics_shared hx.hr hT hq
    exact (hP.2.2.2.2.1 q (shared_notW hx a e)).trans (hx.inl.keep.shared hx.he hx.hr a b e)

/-- **The run at the end**, `IN_TASK` clear again. -/
theorem run_end {L : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {d : MachineData}
    (hx : x.Ok k) (hP : PI x L g d) (hit : d.dmem.get? x.c.X.it = some 0) :
    RunAt x.c x.lines x.bl (sp1 x.c) x.σc d := by
  have he := hx.he
  have hr := hx.hr
  obtain ⟨-, -, -, hk1, hs1, hdf, -⟩ := hP
  -- the accumulator's writes alone
  let f : Nat → UInt8 := fun i ↦ (d.dmem.get? (x.slot + BitVec.ofNat 64 i)).getD 0
  let m' : MachineData := { x.s1.data with dmem := writeBytes x.s1.data.dmem x.slot f 56 }
  have hget : ∀ p, m'.dmem.get? p =
      if (p - x.slot).toNat < 56 then some (f (p - x.slot).toNat) else x.s1.data.dmem.get? p :=
    fun p ↦ get?_writeBytes _ _ p f 56 (by decide)
  have hmS : ∀ p, InRange x.slot 56 p → m'.dmem.get? p = d.dmem.get? p := fun p hp ↦ by
    rw [hget, ite_eq_left (show (p - x.slot).toNat < 56 from hp)]
    have hs := hk1 p (hx.hk1 p (hx.slot_facts hp).2.2.2)
    simp only [f, ProverX64V3Clmul.Runtime.addr_of_sub']
    cases h : d.dmem.get? p with
    | none => rw [h] at hs; cases hs
    | some v => rfl
  have hmO : ∀ p, ¬InRange x.slot 56 p → m'.dmem.get? p = x.s1.data.dmem.get? p := fun p hp ↦ by
    rw [hget, ite_eq_right (show ¬(p - x.slot).toNat < 56 from hp)]
  have hk2 : Kept x.s1.data.dmem m'.dmem := kept_writeBytes _ _ _ 56
  have hs2 : SameOutside x.s1.data.dmem m'.dmem (InRange x.slot 56) := fun q hq ↦ hmO q hq
  have hoff : ∀ {q : BitVec 64}, InRange x.slot 56 q →
      OffRt x.σc x.c.X.T x.c.X.tbs x.c.X.off x.lines q := fun hq ↦
    block_off' hr List.mem_cons_self (hx.slot_in' hq)
  have hrt : RtAt x.c.rt x.σc m'.dmem :=
    ProverX64V3Clmul.Runtime.RtAt.of_same (hx.inl.keep.rtAt he hr) hk2 hs2
      (fun q hq ↦ (hoff hq).1)
      fun l hl i hi hq ↦ (hoff hq).2.1 l hl i hi (ProverX64V3Clmul.Mle.FillTab.inRange_self _)
  have hts : TlsScratch x.σc x.c.X.T x.c.X.tbs x.c.X.off x.lines m'.dmem :=
    VTramp.tls_frame (hx.inl.keep.tls he hr) hk2 hs2 fun p hp i hi ↦ (hoff hp).2.2 i hi
  have hit0 : x.d0.dmem.get? x.c.X.it = some 0 := by
    have := (ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp hx.hdisp.pub.inTask) 0 (by decide)
    rwa [BitVec.add_zero] at this
  have h := RunAt.of_disp he hr (m := x.s1.data) (m' := m') (S := 0) (X := fun _ ↦ False)
    (Bf := InRange (x.g 131) (128 * x.c.X.T)) (W3 := fun q ↦ InRange x.c.base 96 q ∨ q = x.c.X.it)
    (σ' := x.σc) (lines' := x.lines) (nb := []) hx.hk1 hx.inl.keep.same
    (fun q hq ↦ by
      rcases hq with hq | hq | hq | hq
      · exact .inr (.inr (by rw [hq]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _))
      · exact .inl (frame_scratch he hq)
      · exact .inr (.inl hq)
      · exact .inl (he.out_stack hq).1)
    ⟨hrt, hts, fun i hi _ hp ↦ .inr (.inr ⟨i, hi, hp⟩), fun _ hb _ ↦ hb, fun _ hp ↦ .inl hp,
      fun _ hb hn ↦ absurd hb hn⟩
    hk2 (fun q hq ↦ hmO q fun h ↦ hq (.inr (.inr (.inl (hx.slot_in' h)))))
    (fun q hq ↦ absurd (show _ < 0 from hq) (Nat.not_lt_zero _)) (fun _ hq ↦ hq.elim)
    (fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩)
    (fun q hq ↦ by
      by_cases h : InRange x.slot 56 q
      · rw [← hmS q h]; exact hq
      · rw [hmO q h] at hq; exact hk1 q hq)
    (fun q hq ↦ by
      by_cases h : InRange x.slot 56 q
      · exact (hmS q h).symm
      · refine (hs1 q fun hw ↦ ?_).trans (hmO q h).symm
        rcases hw with hw | hw | hw
        · exact hq (.inl hw)
        · exact h hw
        · exact hq (.inr hw))
    (fun q hq ↦ by
      rcases hq with hq | hq
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
        exact .inl (he.frame_stack (by omega))
      · exact .inr (.inr (by rw [hq]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))
    (fun hT ↦ ((hx.hdisp.pool hT).of_agree (σ' := x.σc) (fun q hq ↦ pool_same (L := fun _ ↦ True) (g := x.gI) hx
      ⟨fun j hj ↦ VI.gI_lt x hj, by simp [VI.gI], by simp [VI.gI], hk1, hs1, hdf, trivial⟩ hT hq) (hx.hdisp.pool hT).own).pool)
    (hit.trans hit0.symm)
    (fun hT q hq ↦ pool_same (L := fun _ ↦ True) (g := x.gI) hx
      ⟨fun j hj ↦ VI.gI_lt x hj, by simp [VI.gI], by simp [VI.gI], hk1, hs1, hdf, trivial⟩ hT
      (.inl (.inr (.inl hq))))
    hx.hB.run.2.1 (fun _ hb ↦ absurd hb List.not_mem_nil)
  simpa using h

/-! ## Back at the dispatch's end -/

omit [Host] in
/-- The accumulator's words at `c1526`. -/
theorem accWordsI_mem : ∀ w ∈ accWordsI, w ∈ c1526.words := by decide

/-- **The tasks done to the dispatch's end** (`IN_TASK` cleared): `c1529` with `P1529`. -/
theorem edge1526 (hp : Placed WitnessProve.code k) (hx : x.Ok k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.c.m0 2008 (Out x.c) NoH c1526 (PI x (L1526 x.c)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.c.m0 2008 (Out x.c) NoH c1529 (P1529 x.c) g' st') st := by
  obtain ⟨hg, h150, h152, hk1, hs1, hdf, h160, hacc⟩ := hA.p
  obtain ⟨h0, h10, h11⟩ := regs0_10_11 hx (B := c1526) (ex := []) rfl hg h152 (k := k)
    (d := st.data)
  refine At2.walk hp hA w1526 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨g, ?_⟩, trivial⟩
  set env := c1526.envAt k g st.data with henv
  set d := st'.data
  have hkS : Kept st.data.dmem d.dmem := hm.kept_ro hA.wf
  have hsS : SameOutside st.data.dmem d.dmem (· = x.c.X.it) := fun q hq ↦
    hm.sameOutside_within hA.wf (VTramp.writes_of_edgeOkF ok_w1526.1) q fun h ↦
      hq (ProverX64V3Clmul.Runtime.eq_of_inRange_one (VTramp.inLim_one h11
        (lim := [(11, 0, 1)]) (by decide) h))
  have hP : PI x (L1526 x.c) g d := ⟨hg, h150, h152, fun q hq ↦ hkS q (hk1 q hq),
    fun q hq ↦ (hsS q fun e ↦ hq (.inr (.inr e))).trans (hs1 q hq), hm.df.trans hdf, h160, hacc⟩
  have hit : d.dmem.get? x.c.X.it = some 0 := by
    have := hm.bytesAt_write h11 (o := 0) (n := 1) (by decide)
      (ProverX64V3Clmul.Runtime.wroteAt_get ok_w1526.2.2) 0 (by simp)
    simp only [BitVec.add_zero] at this
    rw [this, List.getElem_map, List.getElem_range]
    show some (Sym.byteOf (BitVec.ofNat 64 0) 0) = some 0
    decide
  -- the accumulator's words at the end
  have hb10 : env.base 10 = x.slot := Env.base_eq h10
  have hW : ∀ w ∈ accWordsI, WordAt d.dmem (x.slot + BitVec.ofNat 64 w.off) 8
      (w.v.eval env).toNat := fun w hw ↦ by
    have hw8 : w.n = 8 ∧ w.r = 10 ∧ w.off + 8 ≤ 56 := by
      simp only [accWordsI, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hb : env.base w.r = x.slot := by rw [hw8.2.1]; exact hb10
    have := word_next (st' := st') hA (accWordsI_mem w hw) hw8.1 fun i hi ↦ hsS _ fun e ↦ by
      change env.base w.r + _ = _ at e
      rw [hb] at e
      exact (hx.slot_facts (q := x.slot + BitVec.ofNat 64 (w.off + i))
        (inRange_of_lt _ (by omega))).1 (shared_it e)
    rwa [hb] at this
  have hval : ∀ j, (Sym.var j).eval env = g j := fun _ ↦ rfl
  have htag : slotTag d.dmem x.slot = 1 := by
    have := (hW ⟨10, 0, 8, .var 160⟩ (by simp [accWordsI])).2
    rw [hval, h160, BitVec.add_zero] at this
    exact this
  have hq : ∀ j < 6, slotQ d.dmem x.slot j = g (accI.getD j 0) := fun j hj ↦ by
    have hm' : ∀ {o v : Nat}, (⟨10, o, 8, .var v⟩ : Write) ∈ accWordsI →
        BitVec.ofNat 64 (wordOf d.dmem (x.slot + BitVec.ofNat 64 o) 8) = g v := fun hw ↦ by
      rw [(hW _ hw).2, hval, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [accI, List.getD_cons_zero, List.getD_cons_succ] <;>
    exact hm' (by simp [accWordsI])
  have hdec : slotDec d.dmem x.slot = accM x.c := by
    rw [slotDec, ite_eq_left htag, ← accT_all hx.he, ← hacc]
    exact ofQ_congr hq
  -- the facts
  have hag : AgreeBl (blk1239 x.c x.g) x.d0.dmem d.dmem := .of_forall fun b hb ↦ .of_get fun i hi ↦
    blk_end hx hP hb (inRange_of_lt _ hi)
  have hB := hx.hB
  have hP1529 : P1529 x.c x.g d :=
    { k := hB.k.keep (hag.of_sub fun b hb ↦ by simp [blk1239, hb]) (mu_end hx hP) hP.2.2.2.2.2.1
      ai := hB.ai.keep hag
      T := hB.T
      T57 := hB.T57
      T1 := hB.T1
      cnt := hB.cnt
      run := ⟨⟨x.lines, x.σc, run_end hx hP hit⟩, hB.run.2.1, hB.run.2.2⟩
      acc := (combine_end hx hP).trans hdec }
  -- back on the cuts
  have hreq : (c1529.envAt k g d).regions = topoR x.c := by
    show c1529.regions g = _
    unfold Cut.regions
    rw [show c1529.toCut.rs = rs0 ++ topoRs from rfl, topo_map_congr fun i hi ↦ hg i (by omega)]
    exact topoRegs hx.hA (ex := []) (List.append_nil _).symm rfl
  have hb0 : (c1529.envAt k g d).regions[0]? = some (x.c.base, 2016) := by
    rw [hreq]
    have e : (c1394.envAt k x.g x.st.data).regions = topoR x.c :=
      topoRegs hx.hA (ex := []) (List.append_nil _).symm rfl
    have := region0 hx.hA rfl
    rwa [e] at this
  refine hA.nextFO (H' := NoH) (P' := P1529 x.c) (B := c1529) (k0 := 18) (σ := []) (p := 10)
    hm hpc ok_w1526.1 (fresh2_none (le_refl _)) (fun q hq ↦ by cases hq)
    (fun q hq ↦ by
      rw [show c1529.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
      subst hq; exact align0 hx.he hb0)
    (fun a h ↦ ?_) (P1529.congr hP1529 fun i hi ↦ hg i (by omega))
  rcases h with h | h
  swap
  · exact h.elim
  obtain ⟨q, hq, h'⟩ := h
  have hq' : q ∈ c1394.dirty ∨ q = (10, 0, 56) ∨ q = (11, 0, 1) := by
    simp only [c1526, inlCut, topoCut, topoCut0, base, c1394, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq ⊢
    tauto
  rcases hq' with hq' | rfl | rfl
  · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_w1526.2.1 ⟨q, hq', h'⟩)
  · exact .inr (.inr (hx.slot_facts (VTramp.inLim_one h10 (lim := [(10, 0, 56)]) (by decide)
      ⟨_, List.mem_singleton_self _, h'⟩)).2.2.1)
  · exact .inr (.inr (.inl (by
      rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one (VTramp.inLim_one h11 (lim := [(11, 0, 1)])
        (by decide) ⟨_, List.mem_singleton_self _, h'⟩)]
      exact VI.Ok.it_out)))

end

end ProverX64V3Clmul.KeccakGkr.Prove
