module

public import ProverAsm.Layout.X64.Build.RunD
public import ProverAsm.Layout.X64.Build.D1Drain
public import ProverX64V3Clmul.Runtime.Join

/-!
# `g_powers`' dispatch (D1): the hand-off at `split_stack`'s start

Both ways D1 reaches `c339`, after `drain`'s join and on the inline path (`pj_of_inline`), end with the dispatch's
facts `PJ`: the runtime along the dispatch (`RunW`). At `c339` the pool is between two dispatches again: its words
are the cut's (`wPool`: both locks free, no payload, the workers' array and its length), the statics and the
`Pool`'s mapped bytes kept (`pool_c339`). So the runtime is the one a dispatch leaves (`RunD` with no block given
back, `RunW.toD`), the facts S2 starts from (`c339_runD`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **`RunW` at a pool between two dispatches is `RunD`**, with no block given back: the scratches' lines those of
the start, the pool ready again, the read-only data kept, `TABLES` and its buffers the start's (`KeptBytes`). -/
theorem RunW.toD (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState} {d : MachineData}
    (hr : RunW rt σs T pool wp cell sc m0 σ d) (hk : Kept m0.dmem d.dmem) (hpool : PoolAt pool wp T d.dmem) :
    RunD rt σs T pool wp cell sc m0 [] σ d := by
  have hpp := h.2.2.2.2.1.2.1
  have harr : ∀ q, InRange wp (workerBytes * T) q → d.dmem.get? q = m0.dmem.get? q := fun q hq =>
    array_kept h hr hq
  have hpm := ProverX64V3Clmul.Runtime.poolMem_congr (p := pool) harr
  have hmap : ∀ {q}, PoolMem pool wp T m0.dmem q → (m0.dmem.get? q).isSome := fun hq =>
    hpp.pool.2.2.2.2.2.2.2.2.2.2.2.1 _ hq
  have hpown : ∀ q, PoolMem pool wp T m0.dmem q → ¬ σ.own q := fun q hq ho => by
    rcases hr.1.2.2.2.1 q ho with hs | hu
    · exact hpp.own q hq hs
    · have := hmap hq
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
  have hready : PoolReady σ T pool wp cell sc d.dmem := by
    refine ⟨hr.topology h, hpp.of_pool hpool harr hpown, hr.workerId h, hr.tls h hk, fun q hq b hb hin => ?_⟩
    have hq0 := (hpm q).mp hq
    by_cases hbs : b ∈ σs.live
    · exact h.2.2.2.2.1.2.2.2.2 q hq0 b hbs hin
    · rcases hr.2.1.2 b hb hbs q hin with ho | hn | ⟨i, hi, hl⟩
      · exact hpp.own q hq0 ho
      · have := hmap hq0
        rw [Option.isNone_iff_eq_none.mp hn] at this
        cases this
      · exact (h.frame.sharedApart.2.2.2 q (.inl hq0)).2.2.2 ⟨_, List.mem_append_left _
          (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩), hl⟩
  have hgp := h.gpow
  have hla0 := h.rtPre.2.2.1
  -- `TABLES` and its buffers, kept since the start
  have hT : ∀ p, ProverAsm.Contract.Layout.T56 p ∨ InRegions (gPowBlocks m0.dmem) p →
      d.dmem.get? p = m0.dmem.get? p := fun p hp => by
    have hm : (m0.dmem.get? p).isSome := by
      rcases hp with hp | ⟨b, hb, hin⟩
      · obtain ⟨j, hj, rfl⟩ := inRange_eq hp
        exact hgp.2.1 j hj
      · obtain ⟨j, hj, rfl⟩ := inRange_eq hin
        exact (hla0.2.2 b (gPowBlocks_live hgp.2 b hb)).1 j hj
    refine hr.2.2 p (.inr (.inr (.inr hp))) (fun hw => ?_) hm
    rcases hp with hp | ⟨b, hb, hin⟩
    · exact (h.frame.sharedApart.2.2.2 p (.inl hw.mem)).2.2.2 ⟨_, List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)), hp⟩
    · exact h.2.2.2.2.1.2.2.2.2 p hw.mem b (gPowBlocks_live hgp.2 b hb) hin
  have hgb : gPowBlocks d.dmem = gPowBlocks m0.dmem := gPowBlocks_agree fun p hp => hT p (.inl hp)
  refine ⟨⟨sc.lines, ⟨hr.1.1, hr.1.2.1, hr.1.2.2.1⟩, fun b hb _ _ => hr.2.1.1 b hb, hready,
    fun q hq => (hpm q).mp hq, fun i hi p hp => .inl (.inr (.inr ⟨i, hi, hp⟩)),
    fun b hb hn p hp => .inl (hr.2.1.2 b hb hn p hp), fun p ho => ?_⟩, fun q hq hm => ?_,
    hgp.transfer (fun i hi ho => ?_) (fun b hb => hr.2.1.1 b (gPowBlocks_live hgp.2 b hb)) hT,
    fun b hb => .inl (hgb ▸ hb)⟩
  · rcases hr.1.2.2.2.1 p ho with hs | hu
    · exact .inl hs
    · exact .inr (.inl hu)
  · obtain ⟨r, hr', hin⟩ := hq
    obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    obtain ⟨-, hro⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (rodD_ro hr')
    have hK : KeptBytes pool wp T cell sc m0.dmem (r.1 + BitVec.ofNat 64 j) := by
      simp only [rodD, List.mem_append] at hr'
      rcases hr' with (hv | ht) | hb
      · exact .inr (.inr (.inl ⟨r, List.mem_append_left _ hv, hin⟩))
      · simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_singleton] at ht
        subst ht
        exact .inr (.inl hin)
      · exact .inr (.inr (.inl ⟨r, List.mem_append_right _ hb, hin⟩))
    exact hr.2.2 _ hK (fun hp => (hro j hj).2 hp.mem) hm
  · rcases hr.1.2.2.2.1 _ ho with hs | hu
    · exact hgp.1 i hi hs
    · have := hgp.2.1 i hi
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this

section
variable {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut's zero word** holds `0` at the cut. -/
theorem cut_zero (hA : At2 k m0 fsz Out H A P g st) {r o n : Nat} (hw : ⟨r, o, n, .lit 0⟩ ∈ A.words) :
    WordAt st.data.dmem ((A.envAt k g st.data).base r + BitVec.ofNat 64 o) n 0 :=
  ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun i hi => by
    rw [add_ofNat_add]
    refine (hA.m.known _ hw i hi).trans ?_
    rw [ProverAsm.Commit.X64.Keep.byteOf_digit]
    simp [Sym.eval]

end

/-- **The pool between two dispatches at `c339`**: the cut's `Pool` words, the statics and the mapped bytes kept. -/
theorem pool_c339 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 8 Out H c339 P g st) {σ : RtState}
    (hr : RunW rt σs T pool wp cell sc m0 σ st.data) (h83 : g 83 = pool) (h86 : g 86 = wp)
    (hT : (g 84).toNat + (g 85).toNat = T) : PoolAt pool wp T st.data.dmem := by
  have hpp := h.2.2.2.2.1.2.1
  have hk : Kept m0.dmem st.data.dmem := hA.kept
  obtain ⟨p1, p2, p3, p4, -, -, -, -, p9, p10, p11, p12, p13⟩ := hpp.pool
  have harr : ∀ q, InRange wp (workerBytes * T) q → st.data.dmem.get? q = m0.dmem.get? q := fun q hq =>
    array_kept h hr hq
  have hpm := ProverX64V3Clmul.Runtime.poolMem_congr (p := pool) harr
  have hbP : (c339.envAt k g st.data).base rPool = pool := h83
  -- the statics, kept
  have st8 : ∀ i < 12, KeptBytes pool wp T cell sc m0.dmem (addrOf poolLabel + BitVec.ofNat 64 i) ∧
      ¬ PoolW pool wp T m0.dmem (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi =>
    have hin := inR (addrOf poolLabel) (show i < poolStaticBytes by unfold poolStaticBytes; omega)
    ⟨.inl (.inl (.inr (.inr (.inl hin)))), fun hp => h.frame.sharedApart.1 _ hp.mem (.inr (.inl hin))⟩
  have w1 : WordAt st.data.dmem (addrOf poolLabel) 8 pool.toNat :=
    hr.word p1 (fun i hi => (st8 i (by omega)).1) fun i hi => (st8 i (by omega)).2
  have e8 : ∀ i, addrOf poolLabel + 8#64 + BitVec.ofNat 64 i = addrOf poolLabel + BitVec.ofNat 64 (8 + i) :=
    fun i => add_ofNat_add _ 8 i
  have w2 : WordAt st.data.dmem (addrOf poolLabel + 8#64) 4 0 :=
    hr.word p2 (fun i hi => by rw [e8 i]; exact (st8 _ (by omega)).1) fun i hi => by
      rw [e8 i]
      exact (st8 _ (by omega)).2
  have gpc : NoPanic st.data.dmem :=
    hr.word p13 (fun i hi => .inl (.inl (.inr (.inr (.inr (.inr (inR _ hi)))))))
      (fun i hi hp => h.frame.sharedApart.1 _ hp.mem (.inr (.inr (.inr (inR _ hi)))))
  -- the cut's words
  have z : ∀ {o n : Nat}, ⟨rPool, o, n, .lit 0⟩ ∈ c339.words →
      WordAt st.data.dmem (pool + BitVec.ofNat 64 o) n 0 := fun hw => hbP ▸ cut_zero hA hw
  have lock : ∀ {o : Nat}, ⟨rPool, o, 4, .lit 0⟩ ∈ c339.words → ⟨rPool, o + 4, 1, .lit 0⟩ ∈ c339.words →
      WordAt st.data.dmem (pool + BitVec.ofNat 64 o) 5 0 := fun h4 h1 =>
    ProverX64V3Clmul.Runtime.WordAt.zero_append (z h4) (by rw [ProverX64V3Clmul.Runtime.add_off]; exact z h1)
  have hwk : WordAt st.data.dmem (pool + BitVec.ofNat 64 poolWorkers) 8 wp.toNat := by
    have := cut_word8 hA (r := rPool) (o := 576) (v := .var 86) (by simp [c339, wPool])
    rw [hbP] at this
    exact h86 ▸ this
  have hTl : T < 2 ^ 64 := p9.2 ▸ wordOf_lt _ _ 8
  have hwl : WordAt st.data.dmem (pool + BitVec.ofNat 64 poolWorkersLen) 8 T := by
    have := cut_word8 hA (r := rPool) (o := 584) (v := nThreads) (by simp [c339, wPool])
    rw [hbP] at this
    have e : (nThreads.eval (c339.envAt k g st.data)).toNat = T := by
      show (BinOp.apply .add .W64 (g 84) (g 85)).toNat = T
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hT
    exact e ▸ this
  exact ⟨w1, w2, fun i hi => hk _ (p3 i hi), p4,
    lock (by simp [c339, wPool, poolDispatchLock]) (by simp [c339, wPool, poolDispatchLock]),
    lock (by simp [c339, wPool, poolPanicLock]) (by simp [c339, wPool, poolPanicLock]),
    z (by simp [c339, wPool, poolPanicPayload]), hwk, hwl,
    fun i hi => hk _ (p10 i hi), p11, fun q hq => hk _ (p12 q ((hpm q).mp hq)), gpc⟩

/-- **D1's hand-off at `split_stack`'s start** (`c339`): the dispatch's facts after `drain` (`PJ`), on either path,
give `PR` with the runtime a dispatch leaves (`RunD`, no block given back), the facts S2 starts from. -/
theorem c339_runD (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H c339 (PJ rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    At2 k m0 8 Out H c339
      (PR (RunD rt σs T pool wp cell sc m0 []) σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st := by
  obtain ⟨⟨⟨⟨hB, σ, hr, hb⟩, h23⟩, h83, h86, hT, h87⟩, -⟩ := hA.p
  exact { hA with p := ⟨⟨⟨hB, σ, hr.toD h hA.kept (pool_c339 h hA hr h83 h86 hT), hb⟩, h23⟩, h83, h86, hT, h87⟩ }

end

end

end ProverAsm.Layout.X64.Build
