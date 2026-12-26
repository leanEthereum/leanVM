module

public import ProverX64V3Clmul.KeccakGkr.Prove.Claim

/-!
# `Witness::prove`'s first claim: `mu` copied (x86-64)

From `fill_eq_doubling`'s return (`c207`) to `eq_table`'s call (`c227`): `mu[1..]` copied into the
frame at code offset `576` (`c218`, ghosts `48` to `50` `mu[0]`'s limbs), the table freed
(`c220`), then `mu[0]` and the copy written into the first claim's `mu` at code offset `1560`
(`c227`: `mu[0]` in the cut's words, `mu[1..]` from `1584`).

- `FVal`: elements in the frame, which writes that miss them keep (`FVal.keep`, `FVal.walk`);
- `frameByte`: a frame byte above a callee's stack is none of the runtime's, the callee's, the
  dispatch's or the run's blocks', and data memory;
- `regions_mu`, `regByte_mu`: a cut with the `mu` table's region;
- `PV.free`: the facts across `free` of the run's first block;
- `c207_step`, `c218_step`, `c220_step`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (ElemsAt SliceAt F192At)

@[expose] public section

variable [Kraken.Labels]

/-- **Elements in the frame**: `xs` from code offset `o` (region `0`'s `o + 16`). -/
def FVal (c : Call) (o : Nat) (xs : List LeanVM.Parameters.E) (d : MachineData) : Prop :=
  ElemsAt 24 (F192At fun _ ↦ True) d.dmem (fr c o) xs

/-- `mu[0]`. -/
abbrev mu0 (c : Call) : LeanVM.Parameters.E := (muM c).getD 0 0

/-- **`mu[0]`'s limbs** in ghosts `49`, `50` and `48`. -/
def Mu0 (c : Call) (g : Nat → BitVec 64) : Prop :=
  (g 49).toNat = (mu0 c).c0.lane.toNat ∧ (g 50).toNat = (mu0 c).c1.lane.toNat ∧
    (g 48).toNat = (mu0 c).c2.lane.toNat

/-- **After the copy of `mu[1..]`** (`c218`): `P207`'s facts, `mu[0]`'s limbs, `mu[1..]` in the
frame at code offset `576`. -/
structure P218 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pg : PG c g
  w1600 : c.output.weights.length = 1600
  al43 : g 43 ≠ 0 ∧ (g 43).toNat % 8 = 0
  ne : g 47 ≠ 0
  pv : PV c ((g 47, 384) :: clBl c g) (vs170 c g ++ [((g 47).toNat, muM c)]) g d
  mu0 : Mu0 c g
  rest : FVal c 576 ((muM c).drop 1) d

/-- **After the table's `free`** (`c220`). -/
structure P220 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pg : PG c g
  w1600 : c.output.weights.length = 1600
  al43 : g 43 ≠ 0 ∧ (g 43).toNat % 8 = 0
  pv : PV c (clBl c g) (vs170 c g) g d
  mu0 : Mu0 c g
  rest : FVal c 576 ((muM c).drop 1) d

/-- **After the second copy** (`c227`): `mu[1..]` in the first claim, from code offset `1584`. -/
structure P227 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pg : PG c g
  w1600 : c.output.weights.length = 1600
  al43 : g 43 ≠ 0 ∧ (g 43).toNat % 8 = 0
  pv : PV c (clBl c g) (vs170 c g) g d
  mu0 : Mu0 c g
  rest : FVal c 1584 ((muM c).drop 1) d

end

/-! ## The frame -/

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
theorem ofNat_fr (o : Nat) : BitVec.ofNat 64 (fr c o) = c.base + BitVec.ofNat 64 (o + 16) := by
  unfold fr
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem fr_toNat (he : Entry c) {o : Nat} (ho : o + 16 < 2016) : fr c o = c.base.toNat + (o + 16) := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  unfold fr
  exact toNat_add_ofNat _ _ (by omega)

/-- Two frame byte ranges, as offsets. -/
theorem inRange_frame (he : Entry c) {o n t : Nat} (hn : 0 < n) (hon : o + n ≤ 2016)
    (ht : t < 2016) :
    InRange (c.base + BitVec.ofNat 64 o) n (c.base + BitVec.ofNat 64 t) ↔ o ≤ t ∧ t < o + n := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

omit [Kraken.Labels] in
/-- A byte of a frame range is a frame byte. -/
theorem frame_of_inRange {o n : Nat} {p : BitVec 64}
    (hp : InRange (c.base + BitVec.ofNat 64 o) n p) :
    ∃ t, o ≤ t ∧ t < o + n ∧ p = c.base + BitVec.ofNat 64 t := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  exact ⟨o + j, by omega, by omega, add_add_ofNat _ _ _⟩

omit [Kraken.Labels] in
/-- **Frame elements kept** where their bytes are. -/
theorem FVal.keep {o : Nat} {xs : List LeanVM.Parameters.E} {d d' : MachineData}
    (h : FVal c o xs d)
    (hag : ∀ i < 24 * xs.length, d'.dmem.get? (c.base + BitVec.ofNat 64 (o + 16 + i)) =
      d.dmem.get? (c.base + BitVec.ofNat 64 (o + 16 + i))) : FVal c o xs d' :=
  elemsE_copy h h.1 fun i hi ↦ by
    rw [ofNat_fr, add_add_ofNat]
    exact hag i hi

omit [Kraken.Labels] in
/-- **Frame elements kept** by a change of memory outside `W`, which misses their bytes. -/
theorem FVal.keepOut {o : Nat} {xs : List LeanVM.Parameters.E} {d d' : MachineData}
    (h : FVal c o xs d) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ t, o + 16 ≤ t → t < o + 16 + 24 * xs.length → ¬W (c.base + BitVec.ofNat 64 t)) :
    FVal c o xs d' :=
  h.keep fun i hi ↦ hs _ (hW _ (by omega) (by omega))

/-- A frame byte at region `0`'s offset `t` misses ranges of region `0` apart from `t`. -/
theorem not_inLim_frame (he : Entry c) {env : Env} (h0 : env.regions[0]? = some (c.base, 2016))
    {l : List (Nat × Nat × Nat)} {t : Nat} (ht : t < 2016)
    (hl : ∀ q ∈ l, q.1 = 0 ∧ (t < q.2.1 ∨ q.2.2 ≤ t)) :
    ¬InLim env l (c.base + BitVec.ofNat 64 t) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨hq0, hq1⟩ := hl q hq
  rw [hq0, h0] at hb
  cases hb
  obtain ⟨-, h2', -, h4, -, -⟩ := he.rsp_toNat
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

/-- **A frame byte above a callee's stack**, region `0`'s `t` (`8 ≤ t < 2016`), along the run from
a state at RSP `2000` below the entry's: not the runtime's, data memory, none of the callee's
stack's, the dispatch's shared bytes or the run's blocks'. -/
theorem frameByte (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge}
    {σc : RtState} {d : MachineData} (h : RunAt c lines bl sp σc d)
    (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {t : Nat} (ht8 : 8 ≤ t) (ht : t < 2016) :
    ¬σc.own (c.base + BitVec.ofNat 64 t) ∧ (d.dmem.get? (c.base + BitVec.ofNat 64 t)).isSome ∧
      ¬scratch d c.S (c.base + BitVec.ofNat 64 t) ∧
      ¬c.X.Shared lines d.dmem (c.base + BitVec.ofNat 64 t) ∧
      ∀ b ∈ bl, ¬InRange b.1 b.2 (c.base + BitVec.ofNat 64 t) := by
  have hst : scratchRet c.m0 c.n (c.base + BitVec.ofNat 64 t) := he.frame_stack ht
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  refine ⟨Frame.not_own he.rt h.frame (fun _ hp ↦ (he.oldLine_off hp).1) hst,
    h.stackMapped he hst, fun hs ↦ ?_, h.stackX _ (.inl hst),
    fun b hb hin ↦ he.block_not_stack h hb hin hst⟩
  have hd : (rspOf d).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hs
  omega

/-- A callee's return address, from the frame, is no byte of a frame range from offset `16` on. -/
theorem ret_not_frame (he : Entry c) {d : MachineData}
    (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {o n : Nat} (ho : 16 ≤ o) (hn : 0 < n)
    (hon : o + n ≤ 2016) {i : Nat} (hi : i < 8) :
    ¬InRange (c.base + BitVec.ofNat 64 o) n (rspOf d + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hd : (rspOf d).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

end

/-! ## The `mu` table's region -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **The regions of a cut with the `mu` table**: the entry's, then the table. -/
theorem regions_mu {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hrs : A.rs = rs0 ++ [(47, 384)])
    (hlab : A.labels = entryC.labels) :
    (A.envAt k g st.data).regions = entryC.regions (gE c) ++ [(g 47, 384)] := by
  have hl : ∀ l r, entryC.labels.lookup l = some r →
      (A.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec := fun l r h ↦
    hA.m.labels l r (by show A.labels.lookup l = _; rw [hlab]; exact h)
  have hreg : (A.envAt k g st.data).regions = A.regions g := rfl
  have hb : ∀ r j n, (rs0 ++ [(47, 384)])[r]? = some (j, n) →
      (A.envAt k g st.data).base r = g j := fun r j n h ↦ by
    rw [Env.base_eq (b := g j) (n := n)]
    rw [hreg, Cut.regions_get, hrs, h]
    rfl
  have h18 := (hb 5 18 8 rfl).symm.trans (hl (gotLabel "malloc") 5 (by rw [entryLabels_eq]; rfl))
  have h19 := (hb 6 19 8 rfl).symm.trans (hl (gotLabel "memcpy") 6 (by rw [entryLabels_eq]; rfl))
  have h20 := (hb 7 20 8 rfl).symm.trans (hl (gotLabel "free") 7 (by rw [entryLabels_eq]; rfl))
  rw [hreg]
  show (A.rs.map fun p ↦ (g p.1, p.2)) = entryC.rs.map (fun p ↦ (gE c p.1, p.2)) ++ [(g 47, 384)]
  rw [hrs, List.map_append, show entryC.rs = rs0 from rfl, rs0_eq]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
    Prod.mk.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA.fixed.base_eq]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [h18]; rfl
  · rw [h19]; rfl
  · rw [h20]; rfl

/-- **A byte of a region of a cut with the `mu` table**: an entry region's, no outer memory and
data memory at the entry, or the table's. -/
theorem regByte_mu (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hrs : A.rs = rs0 ++ [(47, 384)])
    (hlab : A.labels = entryC.labels) {p : BitVec 64} (hp : InRegs (A.envAt k g st.data) p) :
    (¬Out c p ∧ (c.m0.dmem.get? p).isSome) ∨ InRange (g 47) 384 p := by
  obtain ⟨r, b, n, hr, hin⟩ := hp
  rw [regions_mu hA hrs hlab] at hr
  have hlen : (entryC.regions (gE c)).length = 8 := by
    simp [Cut.regions, show entryC.rs = rs0 from rfl, rs0_eq]
  by_cases h8 : r < 8
  · rw [List.getElem?_append_left (by omega)] at hr
    obtain ⟨-, hmap, hno⟩ := he.regions_clean hr
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
    exact .inl ⟨hno i hi, hmap i hi⟩
  · rw [List.getElem?_append_right (by omega), hlen] at hr
    have hr8 : r - 8 = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hr
      cases hr
    rw [hr8] at hr
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact .inr hin

/-- **Frame elements across a walk** whose writes, in region `0`, miss their bytes. -/
theorem FVal.walk (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) {l : List (Nat × Nat × Nat)}
    (hw : writesWithin S l = true) {o : Nat} {xs : List LeanVM.Parameters.E}
    (h : FVal c o xs st.data) (hb : o + 16 + 24 * xs.length ≤ 2016)
    (hl : ∀ q ∈ l, q.1 = 0 ∧ (o + 16 + 24 * xs.length ≤ q.2.1 ∨ q.2.2 ≤ o + 16)) :
    FVal c o xs st1.data :=
  h.keepOut (hm.sameOutside_within hA.wf hw) fun t ht1 ht2 ↦
    not_inLim_frame he (region0 hA hA0) (by omega) fun q hq ↦
      ⟨(hl q hq).1, (hl q hq).2.imp (fun h ↦ by omega) fun h ↦ by omega⟩

end

/-! ## `free` -/

public section

variable [Kraken.Labels] {c : Call}

/-- **The facts across `free` of the run's first block** `b0`, from the frame: the run's other
blocks, the values in them. -/
theorem PV.free (he : Entry c) {b0 : Region} {bl : List Region}
    {vs : List (Nat × List LeanVM.Parameters.E)} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : PV c (b0 :: bl) vs g d) {lines : Nat → BitVec 64 × Nat} {σc : RtState}
    (hr : RunAt c lines (b0 :: bl) (sp1 c) σc d) (hsg : ∀ b ∈ segBl c g, b ∈ bl)
    (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {σ2 : RtState}
    (hf : Frame c.rt σc σ2 (scratch d c.S) (InRange b0.1 b0.2) d d')
    (hl : σ2.live = σc.live.erase b0) (hdf : d'.df = false)
    (hin : ∀ p, ValByte vs p → ∃ b ∈ bl, InRange b.1 b.2 p) : PV c bl vs g d' := by
  have hpos0 : 0 < b0.2 := h.pos b0 List.mem_cons_self
  have hoff : ∀ b ∈ bl, ∀ p, InRange b0.1 b0.2 p → ¬InRange b.1 b.2 p := fun b hb p hp ↦
    hr.headApart h.pk.disj hb hp
  have hne : ∀ b ∈ bl, b ≠ b0 := fun b hb he' ↦ by
    subst he'
    exact hoff _ hb _ (inRange_first hpos0) (inRange_first hpos0)
  have hlive : ∀ b ∈ σc.live, b ∈ σ2.live ∨ (b.2 ≠ 0 ∧ ∀ p, InRange b.1 b.2 p →
      InRange b0.1 b0.2 p ∧ (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p)) := fun b hb ↦ by
    by_cases hb0 : b = b0
    · subst hb0
      exact .inr ⟨by omega, fun p hp ↦ ⟨hp, (hr.blocks _ List.mem_cons_self).2 p hp⟩⟩
    · exact .inl (by rw [hl]; exact (List.mem_erase_of_ne hb0).mpr hb)
  refine ⟨h.pk.call he hr (fun b hb ↦ List.mem_cons_of_mem _ (hsg b hb)) hr1 hf
      (fun p hp ↦ ⟨(hr.blocks _ List.mem_cons_self).2 p hp, hr.blOff _ List.mem_cons_self p hp⟩)
      (fun b hb p hp h0 ↦ hoff b (hsg b hb) p h0 hp) hlive
      (fun b hb ↦ .inl (by rw [hl] at hb; exact List.mem_of_mem_erase hb))
      (fun b hb ↦ ⟨by
          rw [hl]
          exact (List.mem_erase_of_ne (hne b hb)).mpr (hr.blocks b (List.mem_cons_of_mem _ hb)).1,
        fun p hp ↦ ⟨(hr.blocks b (List.mem_cons_of_mem _ hb)).2 p hp,
          hr.blOff b (List.mem_cons_of_mem _ hb) p hp⟩⟩)
      (List.pairwise_cons.mp h.pk.disj).2 hdf,
    fun b hb ↦ h.pos b (List.mem_cons_of_mem _ hb),
    vals_agree h.vals fun p hv ↦ ?_, hin⟩
  obtain ⟨b, hb, hbin⟩ := hin p hv
  have hb' := List.mem_cons_of_mem b0 hb
  obtain ⟨hno, hmap⟩ := hr.block_off hb' hbin
  refine hf.2.2.2.1 p fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · exact hno hx
  · exact he.block_not_stack hr hb' hbin (he.scratch_call hr1 hx)
  · exact hoff b hb p hx hbin
  · exact not_isNone_of_isSome hmap hx

omit [Kraken.Labels] in
theorem clBl_regh {g g' : Nat → BitVec 64} (hk : ∀ i ∈ [35, 36, 38, 43], g' i = g i) :
    clBl c g' = clBl c g := by
  unfold clBl wBl
  rw [ptBl_regh fun i hi ↦ hk i (by simp at hi ⊢; omega), hk 43 (by simp)]

omit [Kraken.Labels] in
theorem vs170_regh {g g' : Nat → BitVec 64} (hk : ∀ i ∈ [38, 43], g' i = g i) :
    vs170 c g' = vs170 c g := by
  unfold vs170
  rw [hk 38 (by simp), hk 43 (by simp)]

theorem muM_getElem (he : Entry c) : mu0 c = (muM c)[0]'(by rw [muM_length he]; decide) := by
  unfold mu0
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [muM_length he]; decide)]
  rfl

/-- `PV` with fewer values. -/
theorem PV.restrict {bl : List Region} {vs vs' : List (Nat × List LeanVM.Parameters.E)}
    {g : Nat → BitVec 64} {d : MachineData} (h : PV c bl vs g d) (hs : ∀ v ∈ vs', v ∈ vs) :
    PV c bl vs' g d :=
  ⟨h.pk, h.pos, fun v hv ↦ h.vals v (hs v hv),
    fun p ⟨v, hv, i, hi, hp⟩ ↦ h.inBl p ⟨v, hs v hv, i, hi, hp⟩⟩

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **From `c207`**: `mu[1..]` copied into the frame at code offset `576`, `mu[0]`'s limbs in
ghosts, at `c218`. -/
theorem c207_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c207 (P207 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c218 (P218 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨hG, hw, h43, hne, hV⟩ := hA.p
  obtain ⟨r0, rdi, rsi, rdx, cW⟩ := w207_ok
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hmuL := muM_length he
  set bl := (g 47, 384) :: clBl c g with hbl
  have hsg : ∀ b ∈ segBl c g, b ∈ bl := fun b hb ↦
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
  have hmb : (g 47, 384) ∈ bl := List.mem_cons_self
  refine At2.walk hp hA w207 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c207.envAt k g st.data
  have hb0 := region0 hA (A := c207) rfl
  have hr8 : env.regions[8]? = some (g 47, 384) := by
    show (c207.toCut.regions g)[8]? = _
    rw [Cut.regions_get]; rfl
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r0]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hV1 : PV c bl (vs170 c g ++ [((g 47).toNat, muM c)]) g st1.data :=
    hV.write he hsg (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf cW)
      (fun p hp ↦ lim0_stack he hb0 hp) hm.df
  obtain ⟨lines, σc, hrun1⟩ := hV1.pk.run
  have hnwM : (g 47).toNat + 384 ≤ 2 ^ 64 := hrun1.blockNw hmb
  have hrdi : reg st1.data .rdi = c.base + BitVec.ofNat 64 592 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi]
    show env.base 0 + BitVec.ofInt 64 592 = _
    rw [Env.base_eq hb0]; rfl
  have hrsi : reg st1.data .rsi = g 47 + BitVec.ofNat 64 24 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi]
    show env.base 8 + BitVec.ofInt 64 24 = _
    rw [Env.base_eq hr8]; rfl
  have hrdx : (reg st1.data .rdx).toNat = 360 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx]; rfl
  -- The table's values at the walk's start, and at the call.
  have hmu := hV.vals _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hmu1 := hV1.vals _ (List.mem_append_right _ (List.mem_singleton_self _))
  -- The destination: frame bytes `592` to `952`.
  have hdst : ∀ p, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
      ∃ t, 592 ≤ t ∧ t < 952 ∧ p = c.base + BitVec.ofNat 64 t := fun p hp ↦ by
    rw [hrdi, hrdx] at hp
    exact frame_of_inRange hp
  -- A byte of the table.
  have hmuB : ∀ i < 360, InRange (g 47) 384 (g 47 + BitVec.ofNat 64 24 + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)
  have hmemb : ∀ {p}, InRange (g 47) 384 p → ∀ t, 8 ≤ t → t < 2016 → p ≠ c.base + BitVec.ofNat 64 t :=
    fun hp t ht8 ht he' ↦ (frameByte he hrun1 hr1 ht8 ht).2.2.2.2 _ hmb (he' ▸ hp)
  have hkeep : ∀ i ∈ [17, 30, 31, 35, 36, 37], ∀ q ∈ σ218, q.1 ≠ i := by decide
  refine (memcpy_stepG (B := c218) he hmc hA rfl hV hsg hm hpc cW r0 (List.mem_cons_self)
    (fun p hp ↦ (regByte_mu he hA rfl rfl hp).imp id fun h ↦ ⟨⟨_, hmb, h⟩, fun hd ↦ by
      obtain ⟨t, ht1, ht2, rfl⟩ := hdst p hd
      exact absurd rfl (hmemb h t (by omega) (by omega))⟩)
    e218 e218_cov hkeep rfl (by decide) rfl rfl ?_ (fun p hp ↦ .inl ?_)
    fun d hVd hcopy _ ↦ ?_).mono fun _ h ↦ ⟨_, h⟩
  · -- `memcpy`'s precondition
    refine memcpyPre_mk (hrun1.rtPre he hr1).1 (fun i hi ↦ ?_) (fun i hi ↦ ?_) ?_ ?_
      (by rw [hrdx]; decide) (fun i hi hin ↦ ?_) (fun i hi hin ↦ ?_)
    · rw [hrdi, add_add_ofNat]
      rw [hrdx] at hi
      exact (frameByte he hrun1 hr1 (t := 592 + i) (by omega) (by omega)).2.1
    · rw [hrsi]
      rw [hrdx] at hi
      exact (hrun1.block_off hmb (hmuB i hi)).2
    · rw [hrdi, hrdx]; unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hrsi, hrdx]; unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hrdx] at hi
      obtain ⟨t, ht1, ht2, he'⟩ := hdst _ hin
      rw [hrsi] at he'
      exact hmemb (hmuB i hi) t (by omega) (by omega) he'
    · rw [hrdi, hrdx] at hin
      exact ret_not_frame he hr1 (by decide) (by decide) (by decide) hi hin
  · -- the destination in `clim` and the frame
    obtain ⟨t, ht1, ht2, rfl⟩ := hdst p hp
    refine ⟨⟨(0, 592, 952), by simp, c.base, 2016, hb0, ?_, ?_⟩,
      (inRange_frame he (by decide) (by decide) (by omega)).mpr ⟨by omega, by omega⟩⟩
    · show c.base.toNat + 592 ≤ _
      rw [toNat_add_ofNat _ _ (by omega)]; omega
    · show _ < c.base.toNat + 952
      rw [toNat_add_ofNat _ _ (by omega)]; omega
  · -- `P218`
    set g' := gC σ218 [] [] env d
    have hk : ∀ i, i ≠ 48 → i ≠ 49 → i ≠ 50 → g' i = g i := fun i a b c' ↦
      gC_keep (fun q hq ↦ by
        simp only [σ218, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp <;> omega)
        (fun _ h ↦ by cases h) fun _ h ↦ by cases h
    have h47 : g' 47 = g 47 := hk 47 (by decide) (by decide) (by decide)
    have hcl : clBl c g' = clBl c g := clBl_regh fun i hi ↦ hk i (by simp at hi; omega)
      (by simp at hi; omega) (by simp at hi; omega)
    have hvs : vs170 c g' = vs170 c g := vs170_regh fun i hi ↦ hk i (by simp at hi; omega)
      (by simp at hi; omega) (by simp at hi; omega)
    -- `mu[0]`'s limbs, loaded at the walk's start.
    have h0 := hmu.2 0 (by rw [hmuL]; decide)
    rw [Nat.mul_zero, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h0
    have hl : ∀ (o : Nat) (j : Nat) (v : Nat), v < 2 ^ 64 →
        ProverAsm.Statement.NatAt (fun _ ↦ True) st.data.dmem (g 47 + BitVec.ofNat 64 o) 8 v →
        σ218.lookup j = some (.load 8 o 8) → (g' j).toNat = v := fun o j v hv hnat hj ↦ by
      have : g' j = (Sym.load 8 o 8).eval env := by
        show (sv σ218 j).eval env = _
        simp only [sv, hj, Option.getD_some]
      rw [this, load_of_wordAt (env := env) (by rw [Env.base_eq hr8]) (wordAt_of_natAt hnat),
        toNat_ofNat_lt hv]
    have h00 : ProverAsm.Statement.NatAt (fun _ ↦ True) st.data.dmem (g 47 + BitVec.ofNat 64 0) 8
        (muM c)[0].c0.lane.toNat := by
      rw [show g 47 + BitVec.ofNat 64 0 = g 47 from BitVec.add_zero _]; exact h0.1
    have hm0 : Mu0 c g' := by
      rw [Mu0, muM_getElem he]
      exact ⟨hl 0 49 _ (UInt64.toNat_lt _) h00 rfl, hl 8 50 _ (UInt64.toNat_lt _) h0.2.1 rfl,
        hl 16 48 _ (UInt64.toNat_lt _) h0.2.2 rfl⟩
    have hV' : PV c ((g' 47, 384) :: clBl c g') (vs170 c g' ++ [((g' 47).toNat, muM c)]) g' d := by
      rw [h47, hcl, hvs]; exact hVd
    refine ⟨hG.regh fun i hi ↦ hk i (by simp at hi; omega) (by simp at hi; omega)
        (by simp at hi; omega), hw, by rw [hk 43 (by decide) (by decide) (by decide)]; exact h43,
      by rw [h47]; exact hne, hV', hm0, ?_⟩
    -- `mu[1..]` copied.
    have hsl := elemsAt_drop hmu1 (k := 1) (by rw [hmuL]; decide)
    refine elemsE_copy hsl (by rw [fr_toNat he (by decide), List.length_drop, hmuL]; omega)
      fun i hi ↦ ?_
    rw [List.length_drop, hmuL] at hi
    have := hcopy i (by rw [hrdx]; omega)
    rw [hrdi, hrsi] at this
    have e1 : BitVec.ofNat 64 ((g 47).toNat + 24 * 1) = g 47 + BitVec.ofNat 64 24 := by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e2 : BitVec.ofNat 64 (fr c 576) = c.base + BitVec.ofNat 64 592 := ofNat_fr 576
    rw [e1, e2]
    exact this

/-- **The table leaves the cut** (`c218` to `c218F`, the machine unchanged): `free` takes its bytes, so they
are no region of the call's cut. -/
theorem c218F_step (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c218 (P218 c) g st (rtRel (RelC c))) :
    At2 k c.m0 2008 (Out c) NoH c218F (P218 c) g st (rtRel (RelC c)) := by
  let env := c218.envAt k g st.data
  have hr8 : env.regions[8]? = some (g 47, 384) := by
    show (c218.toCut.regions g)[8]? = _
    rw [Cut.regions_get]; rfl
  have hg : gOf σ218F env = g := funext fun i ↦ by
    by_cases h : i = 47
    · subst h
      show env.base 8 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hr8]; exact BitVec.add_zero _
    · exact gOf_keep fun q hq ↦ by
        simp only [σ218F, List.mem_singleton] at hq
        subst hq
        exact Ne.symm h
  have h := At2.nextFO (B := c218F) (P' := P218 c) (H' := NoH) hA hA.m hA.pc e218F (fresh2_none (by decide))
    (fun q hq ↦ by cases hq) (fun q hq ↦ ?_) (fun a h ↦ ?_) (by rw [hg]; exact hA.p)
  · rw [hg] at h; exact h
  · simp only [c218F, base, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c218F.regions (gOf σ218F env))[0]? = _
    rw [hg, Cut.regions_get]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  · rcases h with ⟨q, hq, b, sz, hb, hlo, hhi⟩ | h
    · rw [List.append_nil, c218_dirty] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      -- The entry's regions are the same in both cuts.
      have hsame : ∀ n < 8, env.regions[n]? = (c218F.envAt k (gOf σ218F env) st.data).regions[n]? := fun n hn ↦ by
        show (c218.toCut.regions g)[n]? = (c218F.toCut.regions (gOf σ218F env))[n]?
        rw [hg, Cut.regions_get, Cut.regions_get]
        interval_cases n <;> rfl
      rcases hq with rfl | rfl | rfl
      · exact .inl ⟨(0, 0, 2008), by simp [c218F, base], b, sz, (hsame 0 (by decide)) ▸ hb, hlo, hhi⟩
      · exact .inl ⟨(3, 0, 288), by simp [c218F, base], b, sz, (hsame 3 (by decide)) ▸ hb, hlo, hhi⟩
      · rw [hr8] at hb
        cases hb
        obtain ⟨j, hj, rfl⟩ := addr_of_range (by simpa using hlo) hhi
        rcases hA.born 8 (by decide) (g 47) 384 hr8 j hj with h | h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (Option.isNone_iff_eq_none.mpr h)))
    · exact h.elim

/-- **From `c218`**: the `mu` table freed, at `c220`. -/
theorem c218_step (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c218 (P218 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c220 (P220 c) g st' (rtRel (RelC c))) st := by
  replace hA := c218F_step he hA
  obtain ⟨hG, hw, h43, -, hV, hmu, hfv⟩ := hA.p
  obtain ⟨r0, rdi, cW, cW16⟩ := w218_ok
  have hmuL := muM_length he
  set bl := (g 47, 384) :: clBl c g with hbl
  have hsg' : ∀ b ∈ segBl c g, b ∈ clBl c g := fun b hb ↦
    List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  have hsg : ∀ b ∈ segBl c g, b ∈ bl := fun b hb ↦ List.mem_cons_of_mem _ (hsg' b hb)
  have hmb : (g 47, 384) ∈ bl := List.mem_cons_self
  refine At2.walk hp hA w218 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c218F.envAt k g st.data
  have hb0 := region0 hA (A := c218F) rfl
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r0]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hV1 := hV.write he hsg (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf cW)
    (fun p hp ↦ lim0_stack he hb0 hp) hm.df
  have hfv1 : FVal c 576 ((muM c).drop 1) st1.data :=
    hfv.walk he hA rfl hm cW16 (by rw [List.length_drop, hmuL]; decide) fun q hq ↦ by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨rfl, .inr (by decide)⟩
  obtain ⟨lines, σc, hrun1⟩ := hV1.pk.run
  have hpre := hrun1.rtPre he hr1
  have hrd : reg st1.data .rdi = g 47 := hm.regs .rdi _ rdi
  have hlive : (reg st1.data .rdi, 384) ∈ σc.live := by rw [hrd]; exact (hrun1.blocks _ hmb).1
  obtain ⟨hbm, hbw, hb0', -⟩ := hpre.2.2.1.2.2 _ hlive
  refine At2.call hA hm hpc (hfree σc 384) ⟨⟨hpre, .inr ⟨hlive, hbm, hbw, by
      show ∀ i < _, ¬scratchRet st1.data c.S (st1.data.regs.get64 .rdi + BitVec.ofNat 64 i)
      rw [show st1.data.regs.get64 .rdi = _ from hrd]
      exact free_off he hr1 (b := (g 47, 384)) fun p hp ↦ he.block_not_stack hrun1 hmb hp⟩⟩, hV1.pk.df⟩ rfl
    (σ := []) (res := []) (resM := []) (p := 8) (lim := lim0) (clim := [cstk])
    (cp := []) (Rc := RcOf c env) e220 fun st2 hq ↦ ?_
  obtain ⟨⟨σ2, hcase⟩, hdf2⟩ := hq
  rcases hcase with ⟨h0, -⟩ | ⟨-, hpost, hl⟩
  · exact absurd h0 hb0'
  rw [hrd] at hpost hl
  have hg : gC [] [] [] env st2.data = g := funext fun _ ↦ rfl
  refine ⟨callEff_rt he hA rfl hrun1 hr1 List.mem_cons_self (Wx := InRange (g 47) 384)
      (fun p hp ↦ .inr (.inl ⟨_, hmb, hp⟩)) (fun p hp ↦ .inl (regByte he hA ⟨rfl, rfl⟩ hp))
      hpost.1.2 hpost.2.2.2.1 hpost.1.1 _ _ fun q hq ↦ ⟨(hrun1.blocks _ hmb).2 q hq, fun hin ↦ ?_⟩,
    fun q hq ↦ (by cases hq), fresh2_none (by decide), fun q hq ↦ (by cases hq),
    fun q hq ↦ ?_,
    fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) e220_cov (H' := NoH _) (fun a h ↦ h) a h).elim .inl
      fun h ↦ .inr (.inl h), ?_⟩
  · -- a byte of an entry region is mapped at the entry and not the run's to give
    obtain ⟨hno, hmap⟩ := regByte he hA ⟨rfl, rfl⟩ hin
    exact (born_out ((hrun1.blocks _ hmb).2 q hq)).elim hno (not_unm_of_isSome hmap)
  · simp only [c220, base, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c220.regions (gC [] [] [] env st2.data))[0]? = _
    rw [hg, Cut.regions_get]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  · rw [hg]
    refine ⟨hG, hw, h43, PV.free he (hV1.restrict fun v hv ↦ List.mem_append_left _ hv) hrun1 hsg' hr1
      (Frame.of_postRel hpost fun _ h ↦ h) hl hdf2 fun p hv ↦ ?_,
      hmu, hfv1.keepOut hpost.2.2.2.1 fun t ht1 ht2 hx ↦ ?_⟩
    · rcases vs170_bytes he hv with h | h
      · exact ⟨_, List.mem_append_right _ List.mem_cons_self, h⟩
      · refine ⟨(g 43, 24 * c.output.weights.length), ?_, h⟩
        unfold clBl wBl
        simp [hw]
    · rw [List.length_drop, hmuL] at ht2
      obtain ⟨hno, -, hns, -, hnb⟩ := frameByte he hrun1 hr1 (t := t) (by omega) (by omega)
      rcases hx with hx | hx | hx | hx
      · exact hno hx
      · exact hns hx
      · exact hnb _ hmb hx
      · exact not_isNone_of_isSome (frameByte he hrun1 hr1 (t := t) (by omega) (by omega)).2.1 hx

/-- **From `c220`**: `mu[1..]` copied into the first claim, from code offset `1584`, at `c227`. -/
theorem c220_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c220 (P220 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c227 (P227 c) g st' (rtRel (RelC c))) st := by
  obtain ⟨hG, hw, h43, hV, hmu, hfv⟩ := hA.p
  obtain ⟨r0, rdi, rsi, rdx, cW, cW2⟩ := w220_ok
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hmuL := muM_length he
  have hsg : ∀ b ∈ segBl c g, b ∈ clBl c g := fun b hb ↦
    List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  refine At2.walk hp hA w220 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c220.envAt k g st.data
  have hb0 := region0 hA (A := c220) rfl
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r0]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hV1 := hV.write he hsg (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf cW)
    (fun p hp ↦ lim0_stack he hb0 hp) hm.df
  have hfv1 : FVal c 576 ((muM c).drop 1) st1.data :=
    hfv.walk he hA rfl hm cW2 (by rw [List.length_drop, hmuL]; decide) fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨rfl, .inr (by decide)⟩
      · exact ⟨rfl, .inl (by rw [List.length_drop, hmuL]; decide)⟩
  obtain ⟨lines, σc, hrun1⟩ := hV1.pk.run
  have hrdi : reg st1.data .rdi = c.base + BitVec.ofNat 64 1600 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi]
    show env.base 0 + BitVec.ofInt 64 1600 = _
    rw [Env.base_eq hb0]; rfl
  have hrsi : reg st1.data .rsi = c.base + BitVec.ofNat 64 592 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi]
    show env.base 0 + BitVec.ofInt 64 592 = _
    rw [Env.base_eq hb0]; rfl
  have hrdx : (reg st1.data .rdx).toNat = 360 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx]; rfl
  have hdst : ∀ p, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
      ∃ t, 1600 ≤ t ∧ t < 1960 ∧ p = c.base + BitVec.ofNat 64 t := fun p hp ↦ by
    rw [hrdi, hrdx] at hp
    exact frame_of_inRange hp
  refine memcpy_step (B := c227) he hmc hA rfl hV hsg hm hpc cW r0 (List.mem_cons_self)
    (fun p hp ↦ .inl (regByte he hA ⟨rfl, rfl⟩ hp)) e227 e227_cov rfl (by decide) rfl rfl ?_
    (fun p hp ↦ .inl ?_) fun d hVd hcopy _ ↦ ⟨hG, hw, h43, hVd, hmu, ?_⟩
  · refine memcpyPre_mk (hrun1.rtPre he hr1).1 (fun i hi ↦ ?_) (fun i hi ↦ ?_) ?_ ?_
      (by rw [hrdx]; decide) (fun i hi hin ↦ ?_) (fun i hi hin ↦ ?_)
    · rw [hrdi, add_add_ofNat]
      rw [hrdx] at hi
      exact (frameByte he hrun1 hr1 (t := 1600 + i) (by omega) (by omega)).2.1
    · rw [hrsi, add_add_ofNat]
      rw [hrdx] at hi
      exact (frameByte he hrun1 hr1 (t := 592 + i) (by omega) (by omega)).2.1
    · rw [hrdi, hrdx]; unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hrsi, hrdx]; unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hrdx] at hi
      rw [hrdi, hrdx, hrsi, add_add_ofNat, inRange_frame he (by decide) (by decide) (by omega)] at hin
      omega
    · rw [hrdi, hrdx] at hin
      exact ret_not_frame he hr1 (by decide) (by decide) (by decide) hi hin
  · obtain ⟨t, ht1, ht2, rfl⟩ := hdst p hp
    refine ⟨⟨(0, 1600, 1960), by simp, c.base, 2016, hb0, ?_, ?_⟩,
      (inRange_frame he (by decide) (by decide) (by omega)).mpr ⟨by omega, by omega⟩⟩
    · show c.base.toNat + 1600 ≤ _
      rw [toNat_add_ofNat _ _ (by omega)]; omega
    · show _ < c.base.toNat + 1960
      rw [toNat_add_ofNat _ _ (by omega)]; omega
  · refine elemsE_copy hfv1 (by rw [fr_toNat he (by decide), List.length_drop, hmuL]; omega)
      fun i hi ↦ ?_
    rw [List.length_drop, hmuL] at hi
    have := hcopy i (by rw [hrdx]; omega)
    rw [hrdi, hrsi] at this
    have e1 : BitVec.ofNat 64 (fr c 1584) = c.base + BitVec.ofNat 64 1600 := ofNat_fr 1584
    have e2 : BitVec.ofNat 64 (fr c 576) = c.base + BitVec.ofNat 64 592 := ofNat_fr 576
    rw [e1, e2]
    exact this

end

end ProverX64V3Clmul.KeccakGkr.Prove
