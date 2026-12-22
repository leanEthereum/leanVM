module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mu
public import ProverX64V3Clmul.Mle.EqTab.Contract

/-!
# `Witness::prove`'s `eq` of the instance (x86-64)

From `c227` to `eq_table`'s return (`c244`): `eq_table(&mut eq, instance, n_log)` through the
dispatch (`EqTab.EqTableSpec`). `EqTabPre` at the call from the run (`eqTabPre_of_run`); after it,
the run across the dispatch (`RunAt.dispatch`) with `eq`'s buffer a new block of the run holding
`eqM`, its `Vec` in ghosts `51` to `53`.

- `rdArea`, `frameArea`: read bytes and frame bytes as `FillTab.Area`s at a call from the frame;
- `w_out`: a byte the dispatch may write is outer memory or was unmapped at the entry;
- `blockByte_dispatch`, `frameByte_dispatch`: the run's blocks and the frame above a callee's stack
  keep their bytes across a dispatch;
- `RunAt.dispatchNew`: the run across a dispatch that hands out one new block;
- `c227_step`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (ElemsAt SliceAt F192At)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)

@[expose] public section

variable [Kraken.Labels]

/-- **After `eq_table`** (`c244`): `eq`'s buffer (ghost `52`, capacity `51`, length `53`) a block
of the run holding `eq` of the instance, nonzero and `8`-aligned. -/
structure P244 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pg : PG c g
  w1600 : c.output.weights.length = 1600
  al43 : g 43 ≠ 0 ∧ (g 43).toNat % 8 = 0
  pv : PV c ((g 52, 24 * (g 51).toNat) :: clBl c g)
    (vs170 c g ++ [((g 52).toNat, (eqM c).toList)]) g d
  eqLen : g 53 = BitVec.ofNat 64 (eqM c).size ∧ (eqM c).size ≤ (g 51).toNat ∧
    (g 51).toNat < 2 ^ 63
  eqNe : g 52 ≠ 0 ∧ (g 52).toNat % 8 = 0
  mu0 : Mu0 c g
  rest : FVal c 1584 ((muM c).drop 1) d

end

/-! ## Ranges at a call from the frame -/

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {sp : Sponge} {σc : RtState} {d : MachineData}

/-- A callee's stack and return address, from the frame, are on the call's stack. -/
theorem scratchRet_call (he : Entry c) (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000)
    {p : BitVec 64} (hp : scratchRet d c.S p) : scratchRet c.m0 c.n p := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hd : (rspOf d).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) (by omega)] at hp
  rw [he.stack_iff]
  omega

/-- A byte the runtime owns now was the runtime's, unmapped or an old line's at the entry, so no
read byte. -/
theorem RunAt.rd_notOwn (he : Entry c) (h : RunAt c lines bl sp σc d) {p : BitVec 64}
    (hp : c.Rd p) (hm : (c.m0.dmem.get? p).isSome) : ¬σc.own p := fun ho ↦ by
  rcases h.frame.2.2.2.2.1 p ho with h' | h' | h'
  · exact (he.rd p hp).1 h'
  · exact not_unm_of_isSome hm h'
  · exact (he.oldLine_off h').2.2.1 hp

/-- A read byte is none of the dispatch's shared bytes along the run. -/
theorem RunAt.rd_notShared (he : Entry c) (h : RunAt c lines bl sp σc d) {p : BitVec 64}
    (hp : c.Rd p) (hm : (c.m0.dmem.get? p).isSome) : ¬c.X.Shared lines d.dmem p := fun hs ↦ by
  rcases Disp.shared_iff.mp hs with hf | ⟨i, hi, hin⟩
  · exact (he.rdX p hp).1 (Disp.shared_iff.mpr (.inl ((Disp.fixed_congr h.arr p).mp hf)))
  · rcases h.linesFrom i hi p hin with h' | h' | h'
    · exact (he.rd p hp).1 h'
    · exact not_unm_of_isSome hm h'
    · exact (he.oldLine_off h').2.2.1 hp

/-- **Read bytes as a `FillTab.Area`** at a call from the frame. -/
theorem rdArea (he : Entry c) (h : RunAt c lines bl sp σc d)
    (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hnw : NoWrap a n)
    (hrd : ∀ i < n, c.Rd (a + BitVec.ofNat 64 i) ∧ (c.m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome) :
    Mle.FillTab.Area c.S σc c.X lines d a n := by
  refine ⟨fun i hi ↦ (h.rdByte he (hrd i hi).1 (hrd i hi).2).1, hnw,
    Apart.symm' (apart_of_bytes hn (by omega) fun i hi hin ↦ ?_), fun l hl i hi hin ↦ ?_,
    fun i hi ↦ ⟨h.rd_notOwn he (hrd i hi).1 (hrd i hi).2, h.rd_notShared he (hrd i hi).1 (hrd i hi).2⟩⟩
  · obtain ⟨j, hj, he'⟩ := eq_add_of_inRange hin
    have hs : scratchRet c.m0 c.n (rspOf d - BitVec.ofNat 64 c.S + BitVec.ofNat 64 i) :=
      scratchRet_call he hr1 (by
        unfold scratchRet
        exact inRange_of_lt _ hi)
    rw [he'] at hs
    exact (he.rd _ (hrd j hj).1).2.1 hs
  · obtain ⟨j, hj, he'⟩ := eq_add_of_inRange hin
    have := (he.rdX _ (hrd j hj).1).2 l hl i hi
    rw [← he'] at this
    exact this (Mle.FillTab.inRange_self _)

/-- **Frame bytes as a `FillTab.Area`** at a call from the frame: region `0`'s bytes from `o`. -/
theorem frameArea (he : Entry c) (h : RunAt c lines bl sp σc d)
    (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {o n : Nat} (ho : 16 ≤ o) (hn : 0 < n)
    (hon : o + n ≤ 2016) : Mle.FillTab.Area c.S σc c.X lines d (c.base + BitVec.ofNat 64 o) n := by
  obtain ⟨h1, h2, h3, h4, hn', hS⟩ := he.rsp_toNat
  have hb := toNat_add_ofNat c.base o (by omega)
  refine ⟨fun i hi ↦ by rw [add_add_ofNat]; exact (frameByte he h hr1 (by omega) (by omega)).2.1,
    by unfold NoWrap; omega, ?_, fun l hl i hi hin ↦ ?_,
    fun i hi ↦ by
      rw [add_add_ofNat]
      exact ⟨(frameByte he h hr1 (by omega) (by omega)).1,
        (frameByte he h hr1 (by omega) (by omega)).2.2.2.1⟩⟩
  · have hd : (rspOf d).toNat = (rspOf c.m0).toNat - 2000 := by
      rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
        BitVec.toNat_ofNat]
    unfold Apart
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, hb]
    omega
  · obtain ⟨j, hj, he'⟩ := eq_add_of_inRange hin
    rw [add_add_ofNat] at he'
    exact he.rt.2.2.2.2.2 l hl i hi (by rw [he']; exact he.frame_stack (by omega))

/-- **A byte the dispatch may write** is outer memory or was unmapped at the entry. -/
theorem w_out (h : RunAt c lines bl sp σc d) {p : BitVec 64}
    (hp : c.X.W lines d.dmem p) : Out c p ∨ Unm c.m0 p := by
  rcases (Disp.W_congr h.arr p).mp hp with hq | hq | ⟨i, hi, hin⟩
  · exact .inl (.inr (.inr (.inl hq)))
  · exact .inl (.inr (.inr (.inr (.inl hq))))
  · rcases h.linesFrom i hi p hin with h' | h' | h'
    · exact .inl (.inl h')
    · exact .inr h'
    · exact .inl (.inr (.inr (.inr (.inr h'))))

/-- **A byte of a block of the run keeps its value** across a dispatch from `d`, which writes the
stack and the bytes it may write and gives back the scratch lines. -/
theorem blockByte_dispatch (he : Entry c) (h : RunAt c lines bl sp σc d) {σ2 : RtState}
    {W' : BitVec 64 → Prop} {d' : MachineData}
    (hf : Frame c.rt σc σ2 W'
      (fun p ↦ ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) d d')
    (hW' : ∀ p, W' p → scratchRet c.m0 c.n p ∨ c.X.W lines d.dmem p) {b : Region} (hb : b ∈ bl)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) : d'.dmem.get? p = d.dmem.get? p :=
  hf.2.2.2.1 p fun hx ↦ by
    obtain ⟨hno, hmap⟩ := h.block_off hb hp
    rcases hx with hx | hx | hx | hx
    · exact hno hx
    · rcases hW' p hx with hs | hs
      · exact he.block_not_stack h hb hp hs
      · exact (h.blOff b hb p hp).1 (.inl hs)
    · exact (h.blOff b hb p hp).1 (.inl (.inr (.inr hx)))
    · exact not_isNone_of_isSome hmap hx

/-- **A frame byte above a callee's stack keeps its value** across a dispatch from the frame that
writes the callee's stack, `W` and the bytes it may write, and gives back the scratch lines. -/
theorem frameByte_dispatch (he : Entry c) (h : RunAt c lines bl sp σc d)
    (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {σ2 : RtState} {d' : MachineData}
    {W : BitVec 64 → Prop}
    (hf : Frame c.rt σc σ2 (fun p ↦ scratch d c.S p ∨ W p ∨ c.X.W lines d.dmem p)
      (fun p ↦ ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) d d')
    {t : Nat} (ht8 : 8 ≤ t) (ht : t < 2016) (hW : ¬W (c.base + BitVec.ofNat 64 t)) :
    d'.dmem.get? (c.base + BitVec.ofNat 64 t) = d.dmem.get? (c.base + BitVec.ofNat 64 t) :=
  hf.2.2.2.1 _ fun hx ↦ by
    obtain ⟨hno, hmap, hns, hsh, -⟩ := frameByte he h hr1 ht8 ht
    rcases hx with hx | hx | hx | hx
    · exact hno hx
    · rcases hx with hx | hx | hx
      · exact hns hx
      · exact hW hx
      · exact hsh (.inl hx)
    · exact hsh (.inl (.inr (.inr hx)))
    · exact not_isNone_of_isSome hmap hx

end

/-! ## The run across a dispatch that hands out a block -/

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat}
  {σc : RtState} {d : MachineData}

/-- **`PV` across a dispatch from the frame** that writes the callee's stack, `W` (none of the
run's blocks) and the bytes it may write, gives back the scratch lines, and hands out the block
`nb`, holding the values `nv`. -/
theorem PV.dispatch (he : Entry c) {bl : List Region} {vs : List (Nat × List LeanVM.Parameters.E)}
    {g : Nat → BitVec 64} (h : PV c bl vs g d) (hr : RunAt c lines bl (sp1 c) σc d)
    (hsg : ∀ b ∈ segBl c g, b ∈ bl) (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000)
    {σ2 : RtState} {d' : MachineData} {W : BitVec 64 → Prop}
    (hf : Frame c.rt σc σ2 (fun p ↦ scratch d c.S p ∨ W p ∨ c.X.W lines d.dmem p)
      (fun p ↦ ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) d d')
    (hW : ∀ p, W p → scratchRet c.m0 c.n p)
    (hkeep : ∀ b ∈ σc.live, 0 < b.2 → (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∈ σ2.live)
    {lines' : Nat → BitVec 64 × Nat} (hdisp : DispAt c.X σ2 lines' d'.dmem)
    (hnew : ∀ i < c.X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      σc.own p ∨ (d.dmem.get? p).isNone ∨ c.X.W lines d.dmem p)
    (harr : 2 ≤ c.X.T → ∀ q, InRange c.X.wp (workerBytes * c.X.T) q →
      d'.dmem.get? q = d.dmem.get? q)
    {nb : Region} (hnb0 : 0 < nb.2) (hnbl : nb ∈ σ2.live)
    (hnbB : ∀ p, InRange nb.1 nb.2 p → σc.own p ∨ (d.dmem.get? p).isNone ∨
      ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p)
    (hnbL : ∀ i < c.X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      ¬InRange nb.1 nb.2 p)
    (hdf : d'.df = false) {nv : List LeanVM.Parameters.E}
    (hnv : ElemsAt 24 (F192At fun _ ↦ True) d'.dmem nb.1.toNat nv) (hnvB : 24 * nv.length ≤ nb.2) :
    PV c (nb :: bl) (vs ++ [(nb.1.toNat, nv)]) g d' := by
  have hW' : ∀ p, (scratch d c.S p ∨ W p ∨ c.X.W lines d.dmem p) →
      scratchRet c.m0 c.n p ∨ c.X.W lines d.dmem p := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact .inl (he.scratch_call hr1 hp)
    · exact .inl (hW p hp)
    · exact .inr hp
  have hR := hr.dispatch he hf hW' hkeep hdisp hnew harr h.pos (nb := [nb]) fun b hb ↦ by
    rw [List.mem_singleton] at hb
    subst hb
    exact ⟨hnbl, fun p hp ↦ ⟨hnbB p hp, fun i hi hl ↦ hnbL i hi p hl hp⟩⟩
  have hkb : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → d'.dmem.get? p = d.dmem.get? p :=
    fun b hb p hp ↦ blockByte_dispatch he hr hf hW' hb hp
  have hnwN : nb.1.toNat + nb.2 ≤ 2 ^ 64 := hR.blockNw List.mem_cons_self
  refine ⟨⟨hdf, h.pk.g30, h.pk.g31, ⟨lines', σ2, hR⟩, sliceE_agree h.pk.seg fun i hi ↦ ?_,
      h.pk.len, h.pk.cap, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, h.pk.disj⟩, h.pk.segCap0⟩,
    fun b hb ↦ (List.mem_cons.mp hb).elim (fun he' ↦ he' ▸ hnb0) (h.pos b),
    fun v hv ↦ ?_, fun p hv ↦ ?_⟩
  · obtain ⟨b, hb, hin⟩ := seg_bytes h.pk hi
    exact hkb b (hsg b hb) _ hin
  · -- the new block is apart from the run's: its bytes were the runtime's or unmapped
    refine apart_of_bytes hnb0 (h.pos b hb) fun i hi hin ↦ ?_
    obtain ⟨hno, hmap⟩ := hr.block_off hb (inRange_of_lt _ hi)
    rcases hnbB _ hin with h' | h' | h'
    · exact hno h'
    · exact not_isNone_of_isSome hmap h'
    · exact (hr.blOff b hb _ (inRange_of_lt _ hi)).1 (.inl (.inr (.inr h')))
  · rcases List.mem_append.mp hv with hv | hv
    · exact vals_agree h.vals (fun p hp ↦ by
        obtain ⟨b, hb, hin⟩ := h.inBl p hp
        exact hkb b hb p hin) v hv
    · rw [List.mem_singleton] at hv
      subst hv
      exact hnv
  · rcases valByte_append hv with hv | hv
    · obtain ⟨b, hb, hin⟩ := h.inBl p hv
      exact ⟨b, List.mem_cons_of_mem _ hb, hin⟩
    · obtain ⟨v, hv1, i, hi, hpe⟩ := hv
      rw [List.mem_singleton] at hv1
      subst hv1
      refine ⟨nb, List.mem_cons_self, ?_⟩
      rw [hpe, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact inRange_of_lt _ (by simp only at hi; omega)

end

/-! ## `eq_table`'s call -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **From `c227`**: `eq_table` on the instance, its buffer a new block of the run holding `eqM`,
at `c244`, or a stop. -/
theorem c227_step (hp : Placed WitnessProve.code k) (he : Entry c)
    (heq : Mle.EqTab.EqTableSpec c.rt c.Sc c.X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c227 (P227 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c244 (P244 c) g' st') st := by
  obtain ⟨hG, hw, h43, hV, hmu, hfv⟩ := hA.p
  obtain ⟨r0, rdi, rsi, rdx, cW, cW1576⟩ := w227_ok
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hmuL := muM_length he
  have hil := inst_len he
  have h59 := he.nLog59
  have h9 := he.shape.nLog_ge
  have hsg : ∀ b ∈ segBl c g, b ∈ clBl c g := fun b hb ↦
    List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  refine At2.walk hp hA w227 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c227.envAt k g st.data
  have hb0 := region0 hA (A := c227) rfl
  have hk01 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r0]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hV1 := hV.write he hsg (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf cW)
    (fun p hp ↦ lim0_stack he hb0 hp) hm.df
  have hfv1 : FVal c 1584 ((muM c).drop 1) st1.data :=
    hfv.walk he hA rfl hm cW1576 (by rw [List.length_drop, hmuL]; decide) fun q hq ↦ by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨rfl, .inr (by decide)⟩
  obtain ⟨lines, σc, hrun1⟩ := hV1.pk.run
  have hrdi : reg st1.data .rdi = c.base + BitVec.ofNat 64 512 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi]
    show env.base 0 + BitVec.ofInt 64 512 = _
    rw [Env.base_eq hb0]; rfl
  have hrsi : reg st1.data .rsi = g 41 := hm.regs .rsi _ rsi
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 c.output.instance.length := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx, hil]; exact hV.pk.g31
  -- The instance at the call: read bytes, kept.
  have hinst : SliceAt 24 8 (F192At c.Rd) st1.data.dmem (g 41).toNat c.output.instance :=
    sliceE_agree hG.inst fun i hi ↦ by
      have hb := sliceE_byte hG.inst hi
      exact hrun1.rd_get he hb.2 hb.1
  have hirb : ∀ i < 24 * c.output.instance.length, c.Rd (g 41 + BitVec.ofNat 64 i) ∧
      (c.m0.dmem.get? (g 41 + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by
    have hb := sliceE_byte hG.inst hi
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb
    exact ⟨hb.2, hb.1⟩
  have hnwI : NoWrap (g 41) (24 * c.output.instance.length) := hinst.2.2.1
  set D := c.X.W lines st1.data.dmem with hD
  have hpre : Mle.EqTab.EqTabPre c.rt c.S c.Sc σc c.X lines D c.output.instance st1.data := by
    have hrt := hrun1.rtPre he hr1
    refine ⟨hrt, hV1.pk.df, ?_, ?_, he.hSc, by rw [hil]; exact h59, hrdx, ?_, ?_, ?_, ?_,
      constAt_run he hrun1 he.one, rdArea he hrun1 hr1 (by decide) he.one.2.1
        (constAt_rd he.one), constAt_run he hrun1 he.s32.1, he.s32.2,
      rdArea he hrun1 hr1 (by decide) he.s32.1.2.1 (constAt_rd he.s32.1),
      constAt_run he hrun1 he.s16.1, he.s16.2,
      rdArea he hrun1 hr1 (by decide) he.s16.1.2.1 (constAt_rd he.s16.1), hrun1.disp,
      fun q hq ↦ hrun1.stackX q (.inl (scratchRet_call he hr1 hq)), fun q hq ↦ hq⟩
    · have := he.rsp16
      rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
        BitVec.toNat_ofNat]
      omega
    · have := he.eqStack
      rw [hil]
      unfold SlotWeights.frameBytes at this
      omega
    · -- the instance's elements
      intro i hi
      rw [hrsi]
      have := eAt_of_f192At (hinst.2.2.2 i hi)
      rwa [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · rw [hrsi]
      exact rdArea he hrun1 hr1 (by rw [hil]; omega) hnwI hirb
    · rw [hrdi]
      exact frameArea he hrun1 hr1 (by decide) (by decide) (by decide)
    · left
      rw [hrdi, hrsi]
      refine apart_of_bytes (by decide) (by rw [hil]; omega) fun i hi hin ↦ ?_
      obtain ⟨t, ht1, ht2, he'⟩ := frame_of_inRange hin
      exact (he.rd _ (hirb i hi).1).2.1 (by rw [he']; exact he.frame_stack (by omega))
  refine (At2.callS (Stp := AtStop) hA hm hpc (heq c.S σc lines D c.output.instance) hpre rfl
    (σ := []) (res := []) (resM := eqRes) (p := 8) (lim := lim0) (clim := [cstk, (0, 512, 536)])
    (cp := []) (Rc := RcOf c env) e244 fun st2 hq ↦ ?_).mono
    fun _ h ↦ h.elim (fun h ↦ .inr ⟨_, h⟩) .inl
  obtain ⟨hsv, hdf2, σ2, buf, hf2, hw0, hw8, hw16, hval, hbne, hbal, hlive, hown, hkeep, l', hdisp,
    hnew, hnb, harr⟩ := hq
  rw [hrdi] at hw0 hw8 hw16 hf2
  set N := 2 ^ c.output.instance.length with hN
  have hN59 : N < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) (by rw [hil]; exact h59)
  -- The ghosts after the call: `eq`'s `Vec`.
  have hg : ∀ j, j ≠ 51 → j ≠ 52 → j ≠ 53 → gC [] [] eqRes env st2.data j = g j :=
    fun j a b c' ↦ gC_keep (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) fun q hq ↦ by
      simp only [eqRes, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> intro h <;> simp at h <;> omega
  have hgw : ∀ (j o : Nat), (0, o, j) ∈ eqRes →
      gC [] [] eqRes env st2.data j = word st2.data.dmem (c.base + BitVec.ofNat 64 o) := by
    intro j o hj
    simp only [eqRes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
    have hb0' : env.base 0 = c.base := Env.base_eq hb0
    rcases hj with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 512) = _; rw [hb0']
    · show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 520) = _; rw [hb0']
    · show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 528) = _; rw [hb0']
  have ha8 : c.base + BitVec.ofNat 64 512 + 8#64 = c.base + BitVec.ofNat 64 520 :=
    add_add_ofNat _ _ _
  have ha16 : c.base + BitVec.ofNat 64 512 + 16#64 = c.base + BitVec.ofNat 64 528 :=
    add_add_ofNat _ _ _
  rw [ha8] at hw8
  rw [ha16] at hw16
  have g51 := (hgw 51 512 (by simp [eqRes])).trans (word_of_wordAt hw0)
  have g52 : gC [] [] eqRes env st2.data 52 = buf :=
    (hgw 52 520 (by simp [eqRes])).trans ((word_of_wordAt hw8).trans (by simp))
  have g53 := (hgw 53 528 (by simp [eqRes])).trans (word_of_wordAt hw16)
  set g' := gC [] [] eqRes env st2.data
  have hN51 : (g' 51).toNat = N := by rw [g51, toNat_ofNat_lt (by omega)]
  -- The dispatch's writes and gifts: outer memory, the frame's `Vec` or unmapped at the entry.
  have hWx : ∀ p, (InRange (c.base + BitVec.ofNat 64 512) 24 p ∨ D p ∨
      ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) →
      InLim env [cstk, (0, 512, 536)] p ∨ (∃ b ∈ clBl c g, InRange b.1 b.2 p) ∨ Out c p ∨
        Unm c.m0 p := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · left
      obtain ⟨t, ht1, ht2, rfl⟩ := frame_of_inRange hp
      refine ⟨(0, 512, 536), by simp, c.base, 2016, hb0, ?_, ?_⟩
      · show c.base.toNat + 512 ≤ _
        rw [toNat_add_ofNat _ _ (by omega)]; omega
      · show _ < c.base.toNat + 536
        rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact .inr (.inr (w_out hrun1 hp))
    · exact .inr (.inr (w_out hrun1 (.inr (.inr hp))))
  refine ⟨callEff_rt he hA rfl hk01 hrun1 hr1 List.mem_cons_self
      (Wx := fun p ↦ InRange (c.base + BitVec.ofNat 64 512) 24 p ∨ D p ∨
        ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) hWx
      (fun p hp ↦ .inl (regByte he hA ⟨rfl, rfl⟩ hp)) hf2.1
      (hf2.2.2.2.1.mono fun p hp ↦ by
        rcases hp with hp | (hp | hp | hp) | hp | hp
        · exact .inl hp
        · exact .inr (.inl hp)
        · exact .inr (.inr (.inl (.inl hp)))
        · exact .inr (.inr (.inl (.inr (.inl hp))))
        · exact .inr (.inr (.inl (.inr (.inr hp))))
        · exact .inr (.inr (.inr hp)))
      hsv.1 _ _,
    fun q hq ↦ (by cases hq), fresh2_none (by decide), fun q hq ↦ (by cases hq),
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok [] [] eqRes env st2.data) e244_cov
      (H' := NoH g') (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h), ?_⟩
  · simp only [c244, base, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c244.regions g')[0]? = _
    rw [Cut.regions_get]
    show some (g' 17, 2016) = _
    rw [hg 17 (by decide) (by decide) (by decide), hA.fixed.base_eq]
  -- `P244`
  have hk : ∀ j, j ≠ 51 → j ≠ 52 → j ≠ 53 → g' j = g j := hg
  have hcl : clBl c g' = clBl c g := clBl_regh fun i hi ↦ hk i (by simp at hi; omega)
    (by simp at hi; omega) (by simp at hi; omega)
  have hvs : vs170 c g' = vs170 c g := vs170_regh fun i hi ↦ hk i (by simp at hi; omega)
    (by simp at hi; omega) (by simp at hi; omega)
  have hsz : (eqM c).size = N := ProverAsm.Mle.eqTable_size _
  have hmL : (eqM c).toList.length = N := by rw [Array.length_toList, hsz]
  -- the frame range from code offset `1584`, kept
  have hfrW : ∀ t, 1600 ≤ t → t < 1960 → st2.data.dmem.get? (c.base + BitVec.ofNat 64 t) =
      st1.data.dmem.get? (c.base + BitVec.ofNat 64 t) := fun t ht1 ht2 ↦
    frameByte_dispatch he hrun1 hr1 (W := InRange (c.base + BitVec.ofNat 64 512) 24) hf2
      (by omega) (by omega) fun hin ↦ by
        rw [inRange_frame he (by decide) (by decide) (by omega)] at hin; omega
  have hPV := PV.dispatch he hV1 hrun1 hsg hr1 hf2
    (fun p hp ↦ by
      obtain ⟨t, ht1, ht2, rfl⟩ := frame_of_inRange hp
      exact he.frame_stack (by omega))
    hkeep hdisp hnew harr (nb := (buf, 24 * N)) (by positivity) hlive
    (fun p hp ↦ by
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      exact (hown j hj).imp_right .inl)
    hnb hdf2 (nv := (eqM c).toList) ?_ (by rw [hmL])
  · refine ⟨hG.regh fun i hi ↦ hk i (by simp at hi; omega) (by simp at hi; omega)
        (by simp at hi; omega), hw, by rw [hk 43 (by decide) (by decide) (by decide)]; exact h43,
      ?_, ⟨?_, by rw [hsz, hN51], by rw [hN51]; omega⟩,
      ⟨by rw [g52]; exact hbne, by rw [g52]; exact hbal⟩,
      by rw [Mu0, hk 49 (by decide) (by decide) (by decide), hk 50 (by decide) (by decide)
        (by decide), hk 48 (by decide) (by decide) (by decide)]; exact hmu,
      hfv1.keepOut (W := fun p ↦ ¬st2.data.dmem.get? p = st1.data.dmem.get? p)
        (fun p hp ↦ by_contra fun h ↦ hp h) fun t ht1 ht2 hx ↦ by
          rw [List.length_drop, hmuL] at ht2
          exact hx (hfrW t (by omega) (by omega))⟩
    · rw [hcl, hvs, g52, hN51]
      exact hPV.congr fun i hi ↦ hk i (by simp at hi; omega) (by simp at hi; omega)
        (by simp at hi; omega)
    · simp only [g53, hsz]
  · -- `eq`'s entries
    have hnw : buf.toNat + 24 * N ≤ 2 ^ 64 :=
      (hf2.2.2.1.2.2 _ hlive).2.1
    refine ⟨by rw [hmL]; exact hnw, fun x hx ↦ ?_⟩
    rw [hmL] at hx
    have hv := hval x hx
    have hx' : (eqM c).toList[x] = ProverAsm.Mle.eqWeight c.output.instance x := by
      have := ProverAsm.Mle.eqTable_getD c.output.instance (i := x) hx
      rw [← this]
      have hs : x < (eqM c).size := by rw [hsz]; exact hx
      have hs' : x < (LeanVM.Prover.eqTable c.output.instance).size := hs
      simp [eqM, Array.getD]
      intro h
      omega
    rw [hx', BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact f192At_of_eAt hv

end

end ProverX64V3Clmul.KeccakGkr.Prove
