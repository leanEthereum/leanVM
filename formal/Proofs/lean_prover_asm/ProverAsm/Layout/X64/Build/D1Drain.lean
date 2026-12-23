module

public import ProverAsm.Layout.X64.Build.D1Wake

/-!
# `g_powers`' dispatch (D1): `drain`'s call

At `drain`'s call (`cS`, 268) the job is published (`wPub`): the environment at the frame's `328`, its word the
frame's `2200`, the chunk view at the frame's `1352` (`g_powers`' buffer, `4096`, its length). `gPowers_site`
gives `drain`'s return (`GPowersPost`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut's 8-byte word** holds its value at the cut. -/
theorem cut_word8 (hA : At2 k m0 fsz Out H A P g st) {r o : Nat} {v : Sym} (hw : ⟨r, o, 8, v⟩ ∈ A.words) :
    WordAt st.data.dmem ((A.envAt k g st.data).base r + BitVec.ofNat 64 o) 8 (v.eval (A.envAt k g st.data)).toNat :=
  wordAt_of_digits (v.eval _).isLt fun i hi => by
    rw [add_ofNat_add, ← ProverAsm.Commit.X64.Keep.byteOf_digit]
    exact hA.m.known _ hw i hi

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **A word the dispatch keeps** (`KeptBytes` but the pool's memory it writes): as at the start along the
dispatch. -/
theorem RunW.word {σ : RtState} {d : MachineData} (hr : RunW rt σs T pool wp cell sc m0 σ d) {b : BitVec 64}
    {n v : Nat} (hw : WordAt m0.dmem b n v) (hk : ∀ i < n, KeptBytes pool wp T cell sc m0.dmem (b + BitVec.ofNat 64 i))
    (hp : ∀ i < n, ¬ PoolW pool wp T m0.dmem (b + BitVec.ofNat 64 i)) : WordAt d.dmem b n v :=
  hw.of_agree fun i hi => hr.2.2 _ (hk i hi) (hp i hi) (hw.1 i hi)

/-- **`TOPOLOGY` along the dispatch**: its bytes are none of the pool's memory (`SharedApart`). -/
theorem RunW.topology (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState}
    {d : MachineData} (hr : RunW rt σs T pool wp cell sc m0 σ d) : TopologyAt T d.dmem := by
  obtain ⟨perf, eff, h0, h8, h16, hT, hT1⟩ := h.2.2.2.2.1.1
  have hk : ∀ o n, o + n ≤ topoBytes → ∀ i < n,
      KeptBytes pool wp T cell sc m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
        ¬ PoolW pool wp T m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o n hon i hi =>
      have hin := inR2 (addrOf topologyLabel) (show o + i < topoBytes by omega)
      ⟨.inl (.inl (.inr (.inl hin))), fun hp => h.frame.sharedApart.1 _ hp.mem (.inl hin)⟩
  have w : ∀ o n v, o + n ≤ topoBytes → WordAt m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) n v →
      WordAt d.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) n v := fun o n v hon hw =>
    hr.word hw (fun i hi => (hk o n hon i hi).1) fun i hi => (hk o n hon i hi).2
  refine ⟨perf, eff, ?_, w 8 8 eff (by decide) h8, w 16 4 0 (by decide) h16, hT, hT1⟩
  have h0' : WordAt m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf := by
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have := w 0 8 perf (by decide) h0'
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- **The dispatcher's `WORKER_ID` along the dispatch**: some worker `w0 < T` (`PoolReady`). -/
theorem RunW.workerId (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState}
    {d : MachineData} (hr : RunW rt σs T pool wp cell sc m0 σ d) : ∃ w0, WordAt d.dmem cell 8 w0 ∧ w0 < T := by
  obtain ⟨w0, hw, hlt⟩ := h.2.2.2.2.1.2.2.1
  have hpp := h.2.2.2.2.1.2.1
  exact ⟨w0, hr.word hw (fun i hi => .inl (.inl (.inr (.inr (.inr (.inl (inR _ hi)))))))
    (fun i hi hp => hpp.cellApart i hi hp.mem), hlt⟩

/-- **The workers' scratches along the dispatch**: their cells kept (`KeptBytes`, none of the pool's memory), their
lines' blocks still live and mapped, none of the runtime's. -/
theorem RunW.tls (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState} {d : MachineData}
    (hr : RunW rt σs T pool wp cell sc m0 σ d) (hk : Kept m0.dmem d.dmem) :
    TlsScratch σ T sc.tbs sc.off sc.lines d.dmem := by
  have hpp := h.2.2.2.2.1.2.1
  intro i hi
  obtain ⟨hsa, hlive, hdisj, hnown⟩ := h.2.2.2.2.1.2.2.2 i hi
  have hcell : ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → (m0.dmem.get? q).isSome →
      d.dmem.get? q = m0.dmem.get? q := fun q hq hm =>
    hr.2.2 q (.inl (.inr ⟨i, hi, hq⟩)) (fun hp => (h.frame.sharedApart.2.2.2 q (.inl hp.mem)).2.2.2
      ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩), hq⟩) hm
  refine ⟨hsa.of_sameOutside hk (R := fun q => d.dmem.get? q ≠ m0.dmem.get? q) (fun q hq => not_not.mp hq)
      fun j hj hm hR => hR (hcell _ (inR _ hj) hm),
    fun h0 => ?_, hdisj, fun q hq => ⟨fun ho => ?_, (hnown q hq).2⟩⟩
  · rcases hr.2.1 _ (hlive h0) with hl | ⟨j, -, he, h0j⟩
    · exact hl
    · have := congrArg Prod.snd he
      simp only [lineBlock, lineBytes] at this
      omega
  rcases hr.1.2.2.2.1 q ho with ho | hu
  · exact (hnown q hq).1 ho
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    have := hsa.2.2.2.2.2.2.2.2.1 j hj
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

/-- **`BuildPre`'s scratches are apart from its regions** (`ScratchPre`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPre.scratchPre (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) :
    ScratchPre T sc (buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **A byte the dispatch keeps is in no scratch's line** at the start. -/
theorem kept_offLines (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : KeptBytes pool wp T cell sc m0.dmem q) {i : Nat} (hi : i < T) :
    ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q := by
  intro hl
  have hreg : InRegions (sc.regions T) q :=
    ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩
  have hts := h.2.2.2.2.1.2.2.2
  rcases hq with (hq | ⟨j, hj, hq⟩) | hq | ⟨r, hr, hq⟩
  · obtain ⟨r, hr, hin⟩ := hreg
    exact (h.frame.sharedApart.2.2.2 q hq).2.2.2 ⟨r, List.mem_append_left _ hr, hin⟩
  · by_cases hij : j = i
    · subst hij
      exact ((hts j hj).2.2.2 q hq).2 hl
    · exact (hts j hj).2.2.1 i hi hij q (.inl hq) (.inr hl)
  · exact h.scratchPre q hreg ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
      List.mem_cons_self)), hq⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact h.scratchPre q hreg ⟨r, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hr)), hq⟩
    · exact h.scratchPre q hreg ⟨r, List.mem_append_right _ (List.mem_append_right _ hr), hq⟩

/-- **A scratch's line is none of S1's regions** at the start: apart from the frame, from `BuildPre`'s regions
(`ScratchPre`), from the statics a dispatch reads, and, a live block when nonempty, from the GOT's slots. -/
theorem line_notB (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {i : Nat} (hi : i < T)
    {q : BitVec 64} (hq : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) :
    ¬ InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) q := by
  have hreg : InRegions (sc.regions T) q :=
    ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩
  have rs : ∀ {r}, r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) →
      InRange r.1 r.2 q → False := fun hr hin => h.scratchPre q hreg ⟨_, hr, hin⟩
  have rd : ∀ {r}, r ∈ buildReads proveBuildLoc m0 → InRange r.1 r.2 q → False := fun hr hin =>
    rs (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))) hin
  have hpos : 0 < (sc.lines i).2 := by
    obtain ⟨j, hj, -⟩ := inRange_eq hq
    simp only [lineBlock, lineBytes] at hj
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at hj; omega
  have hlive := (h.2.2.2.2.1.2.2.2 i hi).2.1 hpos
  have got : ∀ l ∈ runtimeSyms, InRange (gotAddr l) 8 q → False := fun l hl hin => by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    exact h.rtPre.2.2.2.2.1.2.1 _ hlive l hl j hj hq
  rintro ⟨r, hr, hin⟩
  simp only [buildRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with (((((rfl | rfl | rfl) | (rfl | rfl)) | ⟨l, hl, rfl⟩) | ⟨x, hx, rfl⟩) | rfl)
  · exact (h.frame.byte (show Fragment.InFrag m0 2888 q from hin)).2 hreg
  · exact rd (by simp [buildReads]) hin
  · exact rd (by simp [buildReads]) hin
  · exact got "malloc" (by simp [runtimeSyms]) hin
  · exact rs (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self)))) hin
  · exact got l ((by decide : ∀ l ∈ gotS1, l ∈ runtimeSyms) l hl) hin
  · rcases lab_in hx hin with hs | ⟨r, hr, hin⟩
    · obtain ⟨r, hr, hq'⟩ := hreg
      exact (h.frame.sharedApart.2.2.2 q (.inr (hs.imp_right fun hs => hs.imp_right .inr))).2.2.2
        ⟨r, List.mem_append_left _ hr, hq'⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact rs (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hr))) hin
      · exact rs (List.mem_append_right _ (List.mem_append_right _ hr)) hin
  · exact rd (by simp [buildReads]) hin

omit [Kraken.Labels] in
/-- **`drain`'s counter is the `Pool`'s.** -/
theorem counter_pool {q : BitVec 64} (hq : InRange (pool + BitVec.ofNat 64 poolCounter) 8 q) :
    InRange pool poolBytes q := by
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  exact inR2 pool (show poolCounter + j < poolBytes by unfold poolCounter poolBytes; omega)

/-- **`RunW` across a `drain`** entered at the frame's base (`Sd + drainFrame + 8 ≤ S` bytes) on the `Pool`: it changes
only `DrainFrame` and the job's bytes `J` (the runtime's at the start or not data memory then), and gives the runtime's
next state (`RtStep`). The scratches' cells are none of those, so their lines stay `sc.lines`, which the runtime
never takes: the runtime after it owns only what it owned. -/
theorem RunW.drain (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {Sd : Nat}
    (hSd : Sd + drainFrame + 8 ≤ S) {σ σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {d1 d2 : MachineData}
    {J : BitVec 64 → Prop} (hr : RunW rt σs T pool wp cell sc m0 σ d1) (hk : Kept m0.dmem d1.dmem)
    (hrsp : rspOf d1 = Fragment.fragBase m0) (hrdi : reg d1 .rdi = pool)
    (hso : ∀ p, ¬ DrainFrame Sd σ T sc.lines d1 p → ¬ J p → d2.dmem.get? p = d1.dmem.get? p)
    (hJ : ∀ p, J p → σs.own p ∨ Unm m0 p)
    (hst : RtStep rt T sc.tbs sc.off σ sc.lines σ' lines' d1 d2) : RunW rt σs T pool wp cell sc m0 σ' d2 := by
  have hts0 := h.2.2.2.2.1.2.2.2
  have hts := hr.tls h hk
  have hstk := h.rtPre.1
  have unm : ∀ {q}, Unm m0 q → (m0.dmem.get? q).isSome → False := fun hu hs => by
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at hs
    cases hs
  -- the scratches' cells: kept, so the lines are `sc.lines`
  have hcell : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q →
      d2.dmem.get? q = d1.dmem.get? q := fun i hi q hq => by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    have hm0 := (hts0 i hi).1.2.2.2.2.2.2.2.2.1 j hj
    have hm1 := (hts i hi).1.2.2.2.2.2.2.2.2.1 j hj
    have hKb : KeptBytes pool wp T cell sc m0.dmem (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 j) :=
      .inl (.inr ⟨i, hi, hq⟩)
    refine hso _ (fun hd => ?_) fun hj' => (hJ _ hj').elim ((hts0 i hi).2.2.2 _ hq).1 fun hu => unm hu hm0
    rcases hd with hs | hc | ho | hn | ⟨l, hl, hin⟩
    · exact (ready_off h hS8 hKb).2.1
        (Fragment.callee_scratchRet hstk (by omega) hrsp (scratchRet_of_scratch hs))
    · rw [hrdi] at hc
      exact (h.frame.sharedApart.2.2.2 _ (.inl (.inl (counter_pool hc)))).2.2.2
        ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩), hq⟩
    · exact ((hts i hi).2.2.2 _ hq).1 ho
    · rw [Option.isNone_iff_eq_none.mp hn] at hm1
      cases hm1
    · by_cases hli : l = i
      · subst hli
        exact ((hts l hl).2.2.2 _ hq).2 hin
      · exact (hts i hi).2.2.1 l hl (Ne.symm hli) _ (.inl hq) (.inr hin)
  have hlines : ∀ i < T, lines' i = sc.lines i := fun i hi => by
    have h1 := (hts i hi).1
    have h2 := (hst.2.1 i hi).1
    have e : ∀ o, o + 8 ≤ scratchCellBytes →
        wordOf d2.dmem (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o) 8 =
          wordOf d1.dmem (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o) 8 := fun o ho =>
      wordOf_congr fun j hj => hcell i hi _ (inR2 _ (by omega))
    have hc : (lines' i).2 = (sc.lines i).2 := h2.2.1.2.symm.trans ((e 8 (by decide)).trans h1.2.1.2)
    have hb : (lines' i).1.toNat = (sc.lines i).1.toNat :=
      h2.2.2.1.2.symm.trans ((e 16 (by decide)).trans h1.2.2.1.2)
    exact Prod.ext (BitVec.eq_of_toNat_eq hb) hc
  -- a line's bytes, nonempty, are none of the runtime's after it
  have hlo : ∀ i < T, ∀ p, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 p → ¬ σ'.own p :=
    fun i hi p hp ho => by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hp
      have h0 : 0 < (sc.lines i).2 := by
        simp only [lineBlock, lineBytes] at hj
        exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at hj; omega
      have hl := (hst.2.1 i hi).2.1 (by rw [hlines i hi]; exact h0)
      rw [hlines i hi] at hl
      exact hst.1.2.1.1 _ hl j hj ho
  -- the bytes the dispatch keeps: none of `DrainFrame`'s or the job's
  have hkb : ∀ q, KeptBytes pool wp T cell sc m0.dmem q → ¬ PoolW pool wp T m0.dmem q →
      (m0.dmem.get? q).isSome → d2.dmem.get? q = d1.dmem.get? q := fun q hq hnp hs => by
    have hro := ready_off h hS8 hq
    refine hso q (fun hd => ?_) fun hj => (hJ q hj).elim hro.1 fun hu => unm hu hs
    rcases hd with hsc | hc | ho | hn | ⟨l, hl, hin⟩
    · exact hro.2.1 (Fragment.callee_scratchRet hstk (by omega) hrsp (scratchRet_of_scratch hsc))
    · rw [hrdi] at hc
      exact hnp (.inl (counter_pool hc))
    · exact (hr.1.2.2.2.1 q ho).elim hro.1 fun hu => unm hu hs
    · have e := hr.2.2 q hq hnp hs
      rw [Option.isNone_iff_eq_none.mp hn] at e
      rw [← e] at hs
      cases hs
    · exact kept_offLines h hq hl hin
  refine ⟨⟨hst.1.1, hst.1.2.1, hst.1.2.2, fun p ho => ?_, fun b hb hn => ?_⟩, fun b hb => ?_,
    fun q hq hnp hs => (hkb q hq hnp hs).trans (hr.2.2 q hq hnp hs)⟩
  · rcases hst.2.2.2.2.1 p ho with ho' | hn | ⟨i, hi, hp⟩
    · exact hr.1.2.2.2.1 p ho'
    · exact .inr (ProverAsm.Commit.X64.Keep.unm_of_kept hk hn)
    · exact (hlo i hi p hp ho).elim
  · exact hst.2.2.2.1 b (hr.1.2.2.2.2 b hb hn) fun i hi he =>
      hn (he ▸ List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · rcases hr.2.1 b hb with hl | hz
    · by_cases hlb : ∃ i < T, b = lineBlock (sc.lines i)
      · obtain ⟨i, hi, rfl⟩ := hlb
        rcases Nat.eq_zero_or_pos (sc.lines i).2 with h0 | h0
        · exact .inr ⟨i, hi, rfl, h0⟩
        · have := (hst.2.1 i hi).2.1 (by rw [hlines i hi]; exact h0)
          rw [hlines i hi] at this
          exact .inl this
      · exact .inl (hst.2.2.2.1 b hl fun i hi he => hlb ⟨i, hi, he⟩)
    · exact .inr hz

end


/-! ## `drain`'s call -/

section
variable [Host]

/-- **`g_powers`' buffer holds the trampoline's words** (`gWord`): its `n` words (ghost 26) at ghost 22. -/
def GBuf (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ j < (g 26).toNat, WordAt d.dmem (g 22 + BitVec.ofNat 64 (8 * j)) 8 (ProverX64V3Clmul.Pool.GPowers.gWord j).toNat

/-- The facts after `drain`: `PW`'s and the buffer's words. -/
def PJ (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (k : Nat) (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PW rt σs T pool wp cell sc k tb it m0 g d ∧ GBuf g d

end

section
variable {σs : RtState} {m0 : MachineData}

/-- **A block handed out along the fragment holds no byte that was data memory at the start and not the
runtime's.** -/
theorem FreshK_byte {σ : RtState} {b : BitVec 64 × Nat} {d : MachineData}
    (hf : ProverAsm.Commit.X64.Keep.FreshK σs σ m0 b d) {q : BitVec 64} (hq : InRange b.1 b.2 q)
    (hs : (m0.dmem.get? q).isSome) (ho : ¬ σs.own q) : False := by
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  rcases hf.2.2.2.2 j hj with h | h
  · exact ho h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hs
    cases hs

/-- **Two distinct live blocks share no byte.** -/
theorem live_disjoint {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b b' : BitVec 64 × Nat}
    (hb : b ∈ σ.live) (hb' : b' ∈ σ.live) (hne : b ≠ b') {q : BitVec 64} (h1 : InRange b.1 b.2 q)
    (h2 : InRange b'.1 b'.2 q) : False :=
  Fragment.not_apart (h.2.2 b hb).2.1 (h.2.2 b' hb').2.1 h1 h2
    (@List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ h.2.1 _ hb _ hb' hne)

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

omit [Kraken.Labels] in
/-- A byte of one byte from `q` is `q`. -/
theorem inRange_one {q x : BitVec 64} (h : InRange q 1 x) : x = q := by
  obtain ⟨j, hj, rfl⟩ := inRange_eq h
  rw [show j = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **A byte data memory at the start, none of the runtime's then, of no scratch and apart from the GOT's slots
is off the runtime along the dispatch** (`OffRt`). -/
theorem RunW.offRt {σ : RtState} {d : MachineData} (hr : RunW rt σs T pool wp cell sc m0 σ d) {q : BitVec 64}
    (hs : (m0.dmem.get? q).isSome) (ho : ¬ σs.own q) (hreg : ¬ InRegions (sc.regions T) q) (hg : GotApart q 1) :
    OffRt σ T sc.tbs sc.off sc.lines q := by
  refine ⟨fun h' => (hr.1.2.2.2.1 q h').elim ho fun hu => ?_, hg, fun i hi hin => hreg ?_⟩
  · unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at hs
    cases hs
  · rcases hin with h1 | h1
    · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h1⟩
    · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩

/-- **A byte of a block handed out along the fragment, live at `σ`**, is none of the runtime's memory there
(`RtMem`: the runtime's, unmapped, a scratch's line) and off the runtime (`OffRt`). -/
theorem RunW.fresh (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState} {d : MachineData}
    (hr : RunW rt σs T pool wp cell sc m0 σ d) (hk : Kept m0.dmem d.dmem) {b : BitVec 64 × Nat}
    (hf : ProverAsm.Commit.X64.Keep.FreshK σs σ m0 b d) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬ RtMem σ T sc.lines d.dmem q ∧ OffRt σ T sc.tbs sc.off sc.lines q := by
  have hla := hr.1.2.1
  have hts0 := h.2.2.2.2.1.2.2.2
  have hts := hr.tls h hk
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  have hno : ¬ σ.own (b.1 + BitVec.ofNat 64 j) := hla.1 b hf.1 j hj
  have line : ∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 (b.1 + BitVec.ofNat 64 j) :=
    fun i hi hin => by
      have hpos : 0 < (sc.lines i).2 := by
        obtain ⟨l, hl, -⟩ := inRange_eq hin
        simp only [lineBlock, lineBytes] at hl
        exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at hl; omega
      exact live_disjoint hla hf.1 ((hts i hi).2.1 hpos)
        (fun he => hf.2.1 (he ▸ (hts0 i hi).2.1 hpos)) hq hin
  refine ⟨fun hm => ?_, hno, ProverAsm.Commit.X64.Keep.GotApart.sub (hr.1.2.2.1.2.1 b hf.1)
    fun x hx => inRange_one hx ▸ hq, fun i hi hin => ?_⟩
  · rcases hm with ho | hn | ⟨i, hi, hin⟩
    · exact hno ho
    · have := hf.2.2.1 j hj
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
    · exact line i hi hin
  · rcases hin with hin | hin
    · obtain ⟨l, hl, he⟩ := inRange_eq hin
      have hm := (hts0 i hi).1.2.2.2.2.2.2.2.2.1 l hl
      rw [← he] at hm
      exact FreshK_byte hf hq hm ((hts0 i hi).2.2.2 _ hin).1
    · exact line i hi hin

/-- **A byte of the vtables and tables the fragment reads** is kept along the dispatch (`KeptBytes`, none of the
pool's memory), data memory at the start and none of the runtime's then. -/
theorem rod_facts (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {r : BitVec 64 × Nat}
    (hr : r ∈ vtableRegions buildVtables ++ buildRod) {i : Nat} (hi : i < r.2) :
    KeptBytes pool wp T cell sc m0.dmem (r.1 + BitVec.ofNat 64 i) ∧
      ¬ PoolW pool wp T m0.dmem (r.1 + BitVec.ofNat 64 i) ∧ (m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome ∧
      ¬ σs.own (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hro⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (rod_ro hr)
  exact ⟨.inr (.inr ⟨r, hr, inR _ hi⟩), fun hp => (hro i hi).2 hp.mem, hmap i hi, (hro i hi).1⟩

/-- **A word of the vtables and tables the fragment reads** holds along the dispatch. -/
theorem RunW.rod (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState} {d : MachineData}
    (hr : RunW rt σs T pool wp cell sc m0 σ d) {r : BitVec 64 × Nat}
    (hrr : r ∈ vtableRegions buildVtables ++ buildRod) {o n v : Nat} (hon : o + n ≤ r.2)
    (hw : WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n v) : WordAt d.dmem (r.1 + BitVec.ofNat 64 o) n v :=
  hr.word hw (fun i hi => add_ofNat_add r.1 o i ▸ (rod_facts h hrr (by omega)).1)
    fun i hi => add_ofNat_add r.1 o i ▸ (rod_facts h hrr (by omega)).2.1

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **`drain`'s call** (`cS`): `gPowers_site` (`DrainSpecRaceFree`, `g_powers`' trampoline's `JobSpec`, `Sj` bytes of
stack below `drain`'s frame) to `cJ`, the buffer holding the trampoline's words, the runtime after it (`RunW.drain`).
`hEnd5` is the strict end bound of a block handed out along the fragment, pending user decision 5 (`Handed` would
give `p.toNat + n < 2 ^ 64`). -/
theorem cS_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {Sj : Nat} (hSj : Sj + drainFrame + 8 ≤ S) (hd : DrainSpecRaceFree rt Sj cell sc.off)
    (hgj : GPowersJobSpec rt Sj sc.off cell)
    (hEnd5 : ∀ σ d (b : BitVec 64 × Nat), ProverAsm.Commit.X64.Keep.FreshK σs σ m0 b d → b.1.toNat + b.2 < 2 ^ 64)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cS
      (PW rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cJ
        (PJ rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ AtStop st2) st := by
  obtain ⟨⟨⟨hB, σ, hrw, hbuf⟩, h23⟩, h83, h86, hT, h87⟩ := id hA.p
  have hit : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hrs : cS.rs[0]? = some (17, 2888 + 8) := rfl
  refine At2.walk (cuts := cutsD) (jt := jt) hp hA wS ⟨rfl, trivial⟩ ⟨fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc, hret⟩ := hl
  obtain ⟨rdi, rsp⟩ := wS_drain_regs
  obtain ⟨hok, hcov⟩ := wS_drain_ok
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs hm rsp
  have hrw1 : RunW rt σs T pool wp cell sc m0 σ st1.data :=
    RunW.walk h hS8 hA hrw hm (writes_of_callOk2 hok) fun q hq => dirtyD_in h hA (rest := []) rfl hit h83 hq
  have hpre := Fragment.callee_rtPre h.rtPre (Sr := Sj + drainFrame) (by omega) hrsp hk1 hrw1.1.1 hrw1.1.2.1
    hrw1.1.2.2.1 hrw1.1.2.2.2.1
  -- the cut's words, as `drain` reads them
  have hF : g 17 = Fragment.fragBase m0 := Fragment.base17 hA
  have hfnw : NoWrap (g 17) (2888 + 8) := hF ▸ h.frame.noWrap
  have hb0 : (cS.envAt k g st.data).base 0 = g 17 := rfl
  have hbP : (cS.envAt k g st.data).base rPool = g 83 := rfl
  -- the call pushes only the return address, the frame's first 8 bytes
  have hag : ∀ q, ¬ InRange (g 17) 8 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hm.get?_mem0_ro hA.wf fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      have hw0 := List.all_eq_true.mp wS_mem w hw
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw0
      rw [hw0.1, show (cS.envAt k g st.data).regions[0]? = some (g 17, 2896) from rfl] at hb
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
      apply hq
      rw [inRange_iff (by unfold NoWrap at hfnw; omega)]
      omega
  have fr : ∀ o, o < 2896 → (g 17 + BitVec.ofNat 64 o).toNat = (g 17).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by unfold NoWrap at hfnw; omega)
  have n0 : ∀ o, 8 ≤ o → o + 8 ≤ 2896 → ∀ i < 8, ¬ InRange (g 17) 8 ((cS.envAt k g st.data).base 0 +
      BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho ho' i hi hin => by
    rw [hb0, add_ofNat_add, inRange_iff (by unfold NoWrap at hfnw; omega), fr _ (by omega)] at hin
    omega
  have nP : ∀ o, o + 8 ≤ 640 → ∀ i < 8, ¬ InRange (g 17) 8 ((cS.envAt k g st.data).base rPool +
      BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi hin => by
    rw [hbP, h83, add_ofNat_add] at hin
    have hpm : PoolMem pool wp T m0.dmem (pool + BitVec.ofNat 64 (o + i)) := .inl (inR _ (by unfold poolBytes; omega))
    exact (h.frame.sharedApart.2.2.2 _ (.inl hpm)).2.2.2
      ⟨_, List.mem_append_right _ List.mem_cons_self, show InRange (Fragment.fragBase m0) (2888 + 8) _ by
        rw [← hF]; unfold InRange at hin ⊢; omega⟩
  have wd : ∀ {r o : Nat} {v : Sym}, (⟨r, o, 8, v⟩ : Write) ∈ cS.words →
      (∀ i < 8, ¬ InRange (g 17) 8 ((cS.envAt k g st.data).base r + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) →
      WordAt st1.data.dmem ((cS.envAt k g st.data).base r + BitVec.ofNat 64 o) 8
        (v.eval (cS.envAt k g st.data)).toNat := fun hw hn =>
    (cut_word8 hA hw).of_agree fun i hi => hag _ (hn i hi)
  have pe : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval (cS.envAt k g st.data) = g 17 + BitVec.ofNat 64 o := fun o => by
    show g 17 + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast]
  have h328 : WordAt st1.data.dmem (g 17 + BitVec.ofNat 64 328) 8 (g 17 + BitVec.ofNat 64 2200).toNat := by
    have := wd (r := 0) (o := 328) (v := .ptr 0 2200) (by decide) (n0 328 (by decide) (by decide))
    rw [hb0] at this
    convert this using 3
    exact (pe 2200).symm
  have h2208 : WordAt st1.data.dmem (g 17 + BitVec.ofNat 64 2200 + 8#64) 8 (g 17 + BitVec.ofNat 64 1352).toNat := by
    have := wd (r := 0) (o := 2208) (v := .ptr 0 1352) (by decide) (n0 2208 (by decide) (by decide))
    rw [hb0, show BitVec.ofNat 64 2208 = BitVec.ofNat 64 2200 + 8#64 from rfl, ← BitVec.add_assoc] at this
    convert this using 3
    exact (pe 1352).symm
  have h1352 : WordAt st1.data.dmem (g 17 + BitVec.ofNat 64 1352) 8 (g 22).toNat := by
    have := wd (r := 0) (o := 1352) (v := .var 22) (by decide) (n0 1352 (by decide) (by decide))
    rwa [hb0] at this
  have h1360 : WordAt st1.data.dmem (g 17 + BitVec.ofNat 64 1352 + 8#64) 8 4096 := by
    have := wd (r := 0) (o := 1360) (v := .lit 4096) (by decide) (n0 1360 (by decide) (by decide))
    rwa [hb0, show BitVec.ofNat 64 1360 = BitVec.ofNat 64 1352 + 8#64 from rfl, ← BitVec.add_assoc] at this
  have h1368 : WordAt st1.data.dmem (g 17 + BitVec.ofNat 64 1352 + 16#64) 8 (g 26).toNat := by
    have := wd (r := 0) (o := 1368) (v := .var 26) (by decide) (n0 1368 (by decide) (by decide))
    rwa [hb0, show BitVec.ofNat 64 1368 = BitVec.ofNat 64 1352 + 16#64 from rfl, ← BitVec.add_assoc] at this
  have hctr : WordAt st1.data.dmem (pool + BitVec.ofNat 64 poolCounter) 8 0 := by
    have := wd (r := rPool) (o := 128) (v := .lit 0) (by decide) (nP 128 (by decide))
    rwa [hbP, h83] at this
  have hjd : WordAt st1.data.dmem (pool + BitVec.ofNat 64 poolJob) 8 (g 17 + BitVec.ofNat 64 328).toNat := by
    have := wd (r := rPool) (o := 512) (v := .ptr 0 328) (by decide) (nP 512 (by decide))
    rw [hbP, h83] at this
    show WordAt _ (pool + BitVec.ofNat 64 512) _ _
    convert this using 3
    exact (pe 328).symm
  have hjv : WordAt st1.data.dmem (pool + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf gPowersVtableLabel).toNat := by
    have := wd (r := rPool) (o := 520) (v := .label gPowersVtableLabel) (by decide) (nP 520 (by decide))
    rwa [hbP, h83] at this
  have h61 : (g 26).toNat < 2 ^ 61 := hB.2.2.2.2.2
  have hjt : WordAt st1.data.dmem (pool + BitVec.ofNat 64 (poolJob + 16)) 8 (((g 26).toNat + 4096 - 1) / 4096) := by
    have := wd (r := rPool) (o := 528) (v := tasksS) (by decide) (nP 528 (by decide))
    rw [hbP, h83] at this
    show WordAt _ (pool + BitVec.ofNat 64 528) _ _
    convert this using 1
    show _ = (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 4095)) (BitVec.ofNat 64 12)).toNat
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 12) = 12 from rfl]
    show _ = ((g 26 + BitVec.ofNat 64 4095) >>> 12).toNat
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4095 < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right h61 4095) (by decide)), Nat.shiftRight_eq_div_pow,
      Nat.add_sub_assoc (by decide)]
  -- the buffer: a block handed out along the fragment, or empty
  have hrdi : reg st1.data .rdi = pool := (hm.regs _ _ rdi).trans h83
  have bufB : ∀ q, InRange (g 22) (8 * (g 26).toNat) q →
      (¬ RtMem σ T sc.lines st1.data.dmem q ∧ OffRt σ T sc.tbs sc.off sc.lines q) ∧ (σs.own q ∨ Unm m0 q) := by
    intro q hq
    rcases hbuf with h0 | hf
    · obtain ⟨j, hj, -⟩ := inRange_eq hq
      rw [h0] at hj
      simp at hj
    · have hf1 := hf.keep (d' := st1.data) hf.1 (hm.kept_ro hA.wf)
      refine ⟨RunW.fresh h hrw1 hk1 hf1 hq, ?_⟩
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      exact hf.2.2.2.2 j hj
  have nb : ∀ q, (m0.dmem.get? q).isSome → ¬ σs.own q → ¬ InRange (g 22) (8 * (g 26).toNat) q :=
    fun q hs ho hq => ((bufB q hq).2).elim ho fun hu => by
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hs
      cases hs
  have hb : (g 22).toNat + 8 * (g 26).toNat < 2 ^ 64 := by
    rcases hbuf with h0 | hf
    · rw [h0]
      simpa using (g 22).isLt
    · exact hEnd5 σ _ _ hf
  -- the frame's bytes and the constant's
  have fb : ∀ o, o < 2896 → Fragment.InFrag m0 2888 (g 17 + BitVec.ofNat 64 o) := fun o ho => hF ▸ inR _ ho
  have fbs : ∀ o, o < 2896 → (m0.dmem.get? (g 17 + BitVec.ofNat 64 o)).isSome ∧
      ¬ σs.own (g 17 + BitVec.ofNat 64 o) ∧ ¬ InRegions (sc.regions T) (g 17 + BitVec.ofNat 64 o) :=
    fun o ho => ⟨h.frame.isSome h.rtPre.1 hS8 (fb o ho), h.frame.byte (fb o ho)⟩
  have wf : ∀ o, o + 8 ≤ 2896 → (g 17 + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64 ∧
      ∀ i < 8, ¬ InRange (g 22) (8 * (g 26).toNat) (g 17 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho =>
    ⟨by rw [fr o (by omega)]; unfold NoWrap at hfnw; omega, fun i hi => by
      rw [add_ofNat_add]
      exact nb _ (fbs _ (by omega)).1 (fbs _ (by omega)).2.1⟩
  have hcR : (addrOf gPowersConst, 16) ∈ vtableRegions buildVtables ++ buildRod :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hc0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x => BitVec.add_zero x
  have hconst : WordAt st1.data.dmem (addrOf gPowersConst) 16 gPowersConstWord := by
    have h0 : WordAt m0.dmem (addrOf gPowersConst + BitVec.ofNat 64 0) 16 gPowersConstWord := by
      rw [hc0]
      exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := hrw1.rod h hcR (o := 0) (Nat.le_refl 16) h0
    rwa [hc0] at this
  -- `drain`'s job
  have hvR : (addrOf gPowersVtableLabel, vtableCall + 8) ∈ vtableRegions buildVtables ++ buildRod :=
    List.mem_append_left _ (List.mem_map_of_mem (f := fun v : Label × Nat => (addrOf v.1, v.2))
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
        (f := fun v : Label × Label => (v.1, vtableCall + 8)) (List.mem_append_left _ List.mem_cons_self)))))
  have hv0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ List.mem_cons_self
  have hjob : JobAt pool (gPowersJob (g 17 + BitVec.ofNat 64 328) (addrOf gPowersVtableLabel) (g 26).toNat)
      st1.data.dmem := by
    refine ⟨fun h0 => ?_, hjd, hjv, hjt, hrw1.rod h hvR (le_refl _) hv0.1, hv0.2⟩
    have := congrArg BitVec.toNat h0
    rw [show (gPowersJob (g 17 + BitVec.ofNat 64 328) (addrOf gPowersVtableLabel) (g 26).toNat).data =
      g 17 + BitVec.ofNat 64 328 from rfl, fr 328 (by decide)] at this
    simp at this
  obtain ⟨w0, hw0, hw0T⟩ := hrw1.workerId h
  have hpc' : DrainPre Sj T (gPowersJob (g 17 + BitVec.ofNat 64 328) (addrOf gPowersVtableLabel) (g 26).toNat)
      cell 0 w0 st1.data := by
    refine ⟨hpre.1, ?_, hrw1.topology h, ?_, ?_, ?_, hw0, hw0T, hm.df.trans hB.1⟩
    · rw [hrsp, Fragment.fragBase_toNat h.frame.1]
      have := h.2.1
      have := h.frame.1
      omega
    · rw [hrdi]
      exact h.2.2.2.2.1.2.1.pool.2.2.2.1
    · rw [hrdi]
      exact hctr
    · rw [hrdi]
      exact hjob
  -- the callee's stack
  have hstk0 := h.rtPre.1
  have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap
    rw [Fragment.sub_toNat hstk0.1]
    have := hstk0.1
    have := hstk0.2.1
    omega
  have sr : ∀ p, scratchRet st1.data (Sj + drainFrame) p → scratchRet m0 S p ∧ p.toNat < (g 17).toNat + 16 :=
    fun p hp => by
      have s0 := Fragment.callee_scratchRet hstk0 (Sr := Sj + drainFrame) (by omega) hrsp hp
      refine ⟨s0, ?_⟩
      have h1 := ((inRange_iff hnwS).mp s0).2
      rw [Fragment.sub_toNat hstk0.1] at h1
      rw [hF, Fragment.fragBase_toNat h.frame.1]
      have := hstk0.1
      omega
  have srm : ∀ p, scratchRet m0 S p → (m0.dmem.get? p).isSome := fun p hp => by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hp
    exact hstk0.2.2 j hj
  -- the job's bytes
  have hconstR : (addrOf gPowersConst, 16) ∈ buildRod :=
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcRs : (addrOf gPowersConst, 16) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++
      a.taken ++ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) :=
    List.mem_append_right _ (List.mem_append_right _ hconstR)
  have wb : ∀ x ∈ gPowersWords (g 17 + BitVec.ofNat 64 328) (g 17 + BitVec.ofNat 64 2200) (g 17 + BitVec.ofNat 64 1352),
      ∃ o, o + 8 ≤ 2896 ∧ 328 ≤ o ∧ x = g 17 + BitVec.ofNat 64 o := by
    intro x hx
    simp only [gPowersWords, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨328, by decide, by decide, rfl⟩
    · exact ⟨2208, by decide, by decide, by rw [BitVec.add_assoc]; rfl⟩
    · exact ⟨1352, by decide, by decide, rfl⟩
    · exact ⟨1360, by decide, by decide, by rw [BitVec.add_assoc]; rfl⟩
    · exact ⟨1368, by decide, by decide, by rw [BitVec.add_assoc]; rfl⟩
  have wbyte : ∀ p, (∃ x ∈ gPowersWords (g 17 + BitVec.ofNat 64 328) (g 17 + BitVec.ofNat 64 2200)
      (g 17 + BitVec.ofNat 64 1352), InRange x 8 p) → ∃ t, 328 ≤ t ∧ t < 2896 ∧ p = g 17 + BitVec.ofNat 64 t := by
    rintro p ⟨x, hx, hp⟩
    obtain ⟨o, ho, ho', rfl⟩ := wb x hx
    obtain ⟨j, hj, rfl⟩ := inRange_eq hp
    exact ⟨o + j, by omega, by omega, add_ofNat_add _ _ _⟩
  have hinv : GPowersInv (g 17 + BitVec.ofNat 64 328) (g 17 + BitVec.ofNat 64 2200) (g 17 + BitVec.ofNat 64 1352)
      (g 22) (g 26).toNat st1.data.dmem := by
    refine ⟨h328, h2208, h1352, h1360, h1368, by rw [fr 1352 (by decide)]; unfold NoWrap at hfnw; omega, ?_, hb,
      hconst, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun x hx => ?_, fun i hi => ?_⟩
    · rcases hbuf with h0 | hf
      · intro i hi
        rw [h0] at hi
        simp at hi
      · exact (hf.keep (d' := st1.data) hf.1 (hm.kept_ro hA.wf)).2.2.1
    · obtain ⟨o, ho, -, rfl⟩ := wb x hx
      exact wf o ho
    · exact nb _ (rod_facts h hcR hi).2.2.1 (rod_facts h hcR hi).2.2.2
  have hoff : ∀ p, GPowersJ (g 17 + BitVec.ofNat 64 328) (g 17 + BitVec.ofNat 64 2200)
      (g 17 + BitVec.ofNat 64 1352) (g 22) (g 26).toNat p ∨ scratchRet st1.data (Sj + drainFrame) p →
      OffRt σ T sc.tbs sc.off sc.lines p := by
    rintro p ((hp | hp | hp) | hp)
    · exact (bufB p hp).1.2
    · obtain ⟨t, -, ht, rfl⟩ := wbyte p hp
      exact hrw1.offRt (fbs t ht).1 (fbs t ht).2.1 (fbs t ht).2.2
        (ProverAsm.Commit.X64.Keep.GotApart.sub h.frame.gotApart fun x hx => inRange_one hx ▸ hF ▸ inR _ ht)
    · obtain ⟨i, hi, rfl⟩ := inRange_eq hp
      obtain ⟨-, -, hm0, hno⟩ := rod_facts h hcR hi
      exact hrw1.offRt hm0 hno (fun hreg => h.scratchPre _ hreg ⟨_, hcRs, inR _ hi⟩)
        (ProverAsm.Commit.X64.Keep.GotApart.sub (h.regions.1 _ hcRs).2.2 fun x hx => inRange_one hx ▸ inR _ hi)
    · have s0 := (sr p hp).1
      exact hrw1.offRt (srm p s0) (h.rtPre.2.2.2.1 p s0)
        (fun ⟨r, hr, hin⟩ => Fragment.not_scratchRet_of_offStack hstk0 (h.frame.2.2.2.2.2.2 r hr) hin s0)
        fun l hl i hi hin => h.rtPre.2.2.2.2.2 l hl i hi (inRange_one hin ▸ s0)
  have hap : ∀ p, scratchRet st1.data (Sj + drainFrame) p → ¬ GPowersJ (g 17 + BitVec.ofNat 64 328)
      (g 17 + BitVec.ofNat 64 2200) (g 17 + BitVec.ofNat 64 1352) (g 22) (g 26).toNat p := by
    rintro p hp (hj | hj | hj)
    · exact nb p (srm p (sr p hp).1) (h.rtPre.2.2.2.1 p (sr p hp).1) hj
    · obtain ⟨t, ht, ht', rfl⟩ := wbyte p hj
      have := (sr _ hp).2
      rw [fr t ht'] at this
      omega
    · obtain ⟨i, hi, rfl⟩ := inRange_eq hj
      exact ((lab_rod h hS8 (List.mem_append_right _ hconstR) fun j hj => (rod_facts h hcR hj).2.2.1).2.2.2 i hi).2
        (sr _ hp).1
  have hsite := gPowers_site (rt := rt) (S := Sj) (off := sc.off) (cell := cell) hd (σ := σ) (tbs := sc.tbs)
    (lines := sc.lines) (T := T) (w0 := w0) (n := (g 26).toNat) (data := g 17 + BitVec.ofNat 64 328)
    (vt := addrOf gPowersVtableLabel) (e := g 17 + BitVec.ofNat 64 2200) (v := g 17 + BitVec.ofNat 64 1352)
    (base := g 22) ProverX64V3Clmul.Pool.GPowers.gWord hb
    (fun i hi => nb _ (h.2.2.2.2.1.2.2.1.choose_spec.1.1 i hi)
      (h.frame.sharedApart.2.2.2 _ (.inr (.inr (.inr (.inl (inR _ hi)))))).2.1)
    (hgj T sc.tbs _ _ _ _ _ _ _)
  let Rc : BitVec 64 → Prop := fun q => scratch st1.data (Sj + drainFrame) q ∨
    RtMem σ T sc.lines st1.data.dmem q ∨ InRange (g 22) (8 * (g 26).toNat) q
  refine (At2.callS (Stp := AtStop) (B := cJ) (σ := []) (res := []) (resM := []) (p := rD) (lim := dirtyD)
    (clim := [(rPool, 0, 256)]) (cp := []) (Rc := Rc) (H' := fun _ _ => False)
    (P' := PJ rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0)
    hA hm ⟨hpc, hret⟩ hsite ⟨hpc', hinv, ⟨hrw1.1.1, hrw1.1.2.1, hrw1.1.2.2.1⟩, hrw1.tls h hk1, hoff, hap⟩ rfl hok
    fun st2 hq => ?_).mono fun _ h => h.imp (fun h => ⟨_, h⟩) id
  obtain ⟨hmem, hsv, hdf2, σ', lines', hst⟩ := hq
  have hgc : ∀ j, gC [] [] [] (cS.envAt k g st.data) st2.data j = g j := fun j =>
    gC_gok [] [] [] _ st2.data j (by simp [exOf])
  have h87' := (hgc 87).trans h87
  have hpp := h.2.2.2.2.1.2.1
  have hpnw : NoWrap pool poolBytes := hpp.pool.2.2.2.1
  -- the pool's bytes: data memory, none of the runtime's, of the stack, a scratch or the buffer
  have poolB : ∀ q, InRange pool poolBytes q → (m0.dmem.get? q).isSome ∧ ¬ σs.own q ∧ ¬ scratchRet m0 S q ∧
      ¬ InRegions (sc.regions T) q := fun q hq => by
    have hpm : PoolMem pool wp T m0.dmem q := .inl hq
    obtain ⟨hret, -, -, hreg⟩ := h.frame.sharedApart.2.2.2 q (.inl hpm)
    exact ⟨hpp.pool.2.2.2.2.2.2.2.2.2.2.2.1 q hpm, hpp.own q hpm, hret,
      fun ⟨r, hr, hin⟩ => hreg ⟨r, List.mem_append_left _ hr, hin⟩⟩
  have hctrIn : ∀ q, InRange (reg st1.data .rdi + BitVec.ofNat 64 poolCounter) 8 q →
      InLim (cS.envAt k g st.data) [(rPool, 0, 256)] q := fun q hq => by
    rw [hrdi] at hq
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    have hl : pool.toNat + (poolCounter + j) < 2 ^ 64 := by unfold NoWrap poolBytes at hpnw; unfold poolCounter; omega
    refine ⟨_, List.mem_singleton_self _, pool, 640, by rw [show (cS.envAt k g st.data).regions[rPool]? =
      some (g 83, 640) from rfl, h83], ?_, ?_⟩ <;>
      rw [add_ofNat_add, toNat_add_ofNat _ _ hl] <;> dsimp only <;> simp only [poolCounter] at hl ⊢ <;> omega
  have rc : ∀ q, Rc q → OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q ∨ Unm m0 q := by
    rintro q (hs | (ho | hn | ⟨i, hi, hin⟩) | hb)
    · exact .inl (outB_below h hS8 (Fragment.callee_scratch hstk0 (Sr := Sj + drainFrame) (by omega) hrsp hs).1)
    · exact (hrw1.1.2.2.2.1 q ho).imp (outB_own h hS8) id
    · exact .inr (ProverAsm.Commit.X64.Keep.unm_of_kept hk1 hn)
    · exact .inl ⟨.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hin⟩)))), line_notB h hi hin⟩
    · exact (bufB q hb).2.imp (outB_own h hS8) id
  have notRc : ∀ q, ¬ OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q → (m0.dmem.get? q).isSome →
      ¬ Rc q := fun q hno hs hrc => (rc q hrc).elim hno fun hu => by
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at hs
    cases hs
  have hapart : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cS.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬ Rc (b + BitVec.ofNat 64 i) := by
    intro r b n hr i hi
    have hr' : (cS.regions g)[r]? = some (b, n) := hr
    rcases (show r < 19 ∨ r = 19 ∨ r = 20 ∨ 21 ≤ r by omega) with hr19 | rfl | rfl | hr21
    · have hin := s1_regionOf hA (rest := [(83, 640), (87, 16)]) rfl rfl ⟨hB.2.1, hB.2.2.1, hit⟩ hr19 hr hi
      exact notRc _ (fun ho => ho.2 hin) (b_off h hS8 hin).2.1
    · rw [show (cS.regions g)[19]? = some (g 83, 640) from rfl, h83] at hr'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
      obtain ⟨hs, hno, hret, hreg⟩ := poolB _ (inR _ hi)
      rintro (hsc | (ho | hn | ⟨l, hl, hin⟩) | hb)
      · exact hret (Fragment.callee_scratchRet hstk0 (Sr := Sj + drainFrame) (by omega) hrsp
          (scratchRet_of_scratch hsc))
      · exact (hrw1.1.2.2.2.1 _ ho).elim hno fun hu => by
          unfold Unm at hu
          rw [Option.isNone_iff_eq_none.mp hu] at hs
          cases hs
      · have := hk1 _ hs
        rw [Option.isNone_iff_eq_none.mp hn] at this
        cases this
      · exact hreg ⟨_, List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, List.mem_cons_of_mem _ List.mem_cons_self⟩,
          hin⟩
      · exact nb _ hs hno hb
    · rw [show (cS.regions g)[20]? = some (g 87, 16) from rfl, h87] at hr'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
      exact notRc _ (lcpi_notOut h hS8 hi) ((lcpi0_ok (σ := σs) h hS8).2.1 i hi)
    · rw [Cut.regions_get, List.getElem?_eq_none (by simp [cS, rsD, rs1, labR]; omega)] at hr'
      cases hr'
  have hk2 : Kept st.data.dmem st2.data.dmem := (hm.kept_ro hA.wf).trans hsv.2
  have hrw2 : RunW rt σs T pool wp cell sc m0 σ' st2.data :=
    RunW.drain h hS8 hSj hrw1 hk1 hrsp hrdi (J := InRange (g 22) (8 * (g 26).toNat))
      (fun p hnd hnj => by rw [hmem p hnd, ite_eq_right hnj]) (fun p hp => (bufB p hp).2) hst
  have hnd : ∀ q, InRange (g 22) (8 * (g 26).toNat) q → ¬ DrainFrame Sj σ T sc.lines st1.data q := by
    rintro q hq (hs | hc | hr)
    · have s0 := Fragment.callee_scratchRet hstk0 (Sr := Sj + drainFrame) (by omega) hrsp (scratchRet_of_scratch hs)
      exact nb q (srm q s0) (h.rtPre.2.2.2.1 q s0) hq
    · rw [hrdi] at hc
      obtain ⟨hs, hno, -, -⟩ := poolB q (counter_pool hc)
      exact nb q hs hno hq
    · exact (bufB q hq).1.1 hr
  refine ⟨⟨fun q hq => ?_, rc, hapart, hsv.2, hsv.1⟩, fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide),
    fun q hq => aliasD_at hA (rest := []) rfl rfl (B := cJ) (rest' := []) rfl (fun j _ => hgc j) h87' _ q hq,
    boundsD_at h hA (B := cJ) rfl rfl rfl (hgc 17) h87' _,
    fun q hq => hq.elim (fun hq => .inl (covered_all (gC_gok [] [] [] _ st2.data) hcov hq)) False.elim,
    ⟨hA.p.move (fun j _ => hgc j) (hdf2.trans hB.1.symm) hrw2 ?_, fun j hj => ?_⟩⟩
  · have hnd' : ¬ DrainFrame Sj σ T sc.lines st1.data q := fun hd => hq (by
      rcases hd with hs | hc | hr
      · exact .inr (.inl (.inl hs))
      · exact .inl (hctrIn q hc)
      · exact .inr (.inl (.inr (.inl hr))))
    rw [hmem q hnd', ite_eq_right fun hb => hq (.inr (.inl (.inr (.inr hb))))]
  · rcases hbuf with h0 | hf
    · exact .inl h0
    by_cases hz : g 26 = 0
    · exact .inl hz
    refine .inr (hf.keep (hst.2.2.2.1 _ hf.1 fun i hi he => ?_) hk2)
    have hn : (g 26).toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by simpa using h0))
    have h2 := congrArg Prod.snd he
    simp only [lineBlock, lineBytes] at h2
    exact hf.2.1 (he ▸ (h.2.2.2.2.1.2.2.2 i hi).2.1 (by omega))
  · rw [hgc 26] at hj
    rw [hgc 22]
    exact GPowersPost.word hb ⟨hmem, hsv, hdf2, σ', lines', hst⟩ hj fun i hi =>
      hnd _ (inR _ (by omega))

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The buffer's words across a walk** that writes only frame bytes, `IN_TASK`, the `Pool` and parker words: the
buffer, handed out along the fragment, is none of them. -/
theorem GBuf.walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {σ : RtState}
    {g : Nat → BitVec 64} {d d' : MachineData}
    (hbuf : g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d) (hG : GBuf g d)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
      PoolW pool wp T m0.dmem q) : GBuf g d' := by
  intro j hj
  refine (hG j hj).of_agree fun i hi => hs _ fun hw => ?_
  rcases hbuf with h0 | hf
  · rw [h0] at hj
    simp at hj
  have hin : InRange (g 22) (8 * (g 26).toNat) (g 22 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) := by
    rw [add_ofNat_add]
    exact inR _ (by omega)
  have hIt : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] :=
    List.mem_append_right _ List.mem_cons_self
  have hpp := h.2.2.2.2.1.2.1
  rcases hW _ hw with hf' | hi' | hp
  · exact FreshK_byte hf hin (h.frame.isSome h.rtPre.1 hS hf') (h.frame.byte hf').1
  · obtain ⟨l, hl, he⟩ := inRange_eq hi'
    rw [he] at hin
    exact FreshK_byte hf hin (h.read_mapped hIt l hl) ((h.read hIt).2.1 l hl)
  · exact FreshK_byte hf hin (hpp.pool.2.2.2.2.2.2.2.2.2.2.2.1 _ hp.mem) (hpp.own _ hp.mem)

/-- **The join** (`cJ` to `split_stack`'s start `c339`): it writes the frame and the `Pool`. -/
theorem cJ_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cJ
      (PJ rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
      (fun _ _ => False) c339 (PJ rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) st := by
  obtain ⟨hP, hG⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, -, hbuf⟩, -⟩, h83, -, -, h87⟩ := id hP
  have hit : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  obtain ⟨hok, hcov⟩ := wJ_ok
  refine At2.walk (cuts := cutsD) (jt := jt) hp hA wJ1 ⟨trivial, trivial⟩ ⟨fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hw := writes_of_edgeOk2 hok
  have hW : ∀ q, InLim (cJ.envAt k g st.data) dirtyD q → Fragment.InFrag m0 2888 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ PoolW pool wp T m0.dmem q := fun q hq =>
    dirtyD_in h hA (rest := []) rfl hit h83 hq
  exact .done _ ⟨_, At2.next (B := c339) (σ := []) (p := rD) (lim := dirtyD) (H' := fun _ _ => False)
    (P' := PJ rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) hA hm hpc hok (fresh2_none (by decide))
    (fun q hq => aliasD_at hA (rest := []) rfl rfl (B := c339) (rest' := []) rfl (fun _ _ => rfl) h87 _ q hq)
    (boundsD_at h hA (B := c339) rfl rfl rfl rfl h87 _)
    (fun q hq => .inl (hq.elim (fun hq => covered_all (fun _ _ => rfl) hcov hq) False.elim))
    ⟨PR.step hP (fun _ _ => rfl) hm.df (hm.kept_ro hA.wf) fun σ hr => RunW.walk h hS8 hA hr hm hw hW,
      GBuf.walk h hS8 hbuf hG (hm.sameOutside_within hA.wf hw) hW⟩⟩

end

end

end ProverAsm.Layout.X64.Build
