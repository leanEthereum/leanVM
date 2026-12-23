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
    fun h0 => hr.2.1 _ (hlive h0), hdisj, fun q hq ho => ?_⟩
  rcases hr.1.2.2.2.1 q ho with ho | hu
  · exact hnown q hq ho
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    have := hsa.2.2.2.2.2.2.2.2 j hj
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

end

end

end ProverAsm.Layout.X64.Build
