module

public import ProverAsm.Layout.X64.Build.Call
public import ProverAsm.Runtime.FirstDispatch

/-!
# The pool along the build fragment

The fragment's first dispatch (D1) needs the pool ready (`PoolReady`) after S1's calls of `malloc` and
`__tls_get_addr`. What `PoolReady` reads (`ReadyBytes`: the pool's memory and the statics a dispatch reads,
`DispatchShared`, the workers' scratch cells and `GLOBAL_PANIC_COUNT`) the fragment's cuts carry as kept since the
start (`ReadyKept`); with the start's live blocks still live the pool is ready again (`poolReady_at`).

- `PoolReady.transfer`: `PoolReady` across memory that agrees on `ReadyBytes`, the live blocks kept and the
  runtime owning nothing new of the old data memory;
- `ready_off`: a byte of `KeptBytes` (`ReadyBytes` and the `tls_index`) that was data memory at the start is none of the runtime's, not on the
  callees' stack and not the frame's, given `GLOBAL_PANIC_COUNT` apart from the frame (`hpf`, a hypothesis until
  `BuildPre`'s `SharedApart` covers it);
- `readyKept_step`: a step whose writes are the runtime's, unmapped, the callees' stack or the frame keeps them;
- `RunB`: the runtime along the fragment (`RtK`), the start's live blocks live, `KeptBytes` kept; `RunB.walk` across
  a walk that writes the frame, `RunB.call` across a call into the runtime that gives it nothing.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.TranscriptTier (panicCountAddr)
open ProverAsm.Commit.X64.Keep (RtK)

@[expose] public section

section
variable [Kraken.Labels]

/-- The bytes `PoolReady` reads in `d`: the pool's memory and the dispatch's statics (`DispatchShared`), the `T`
workers' scratch cells, `GLOBAL_PANIC_COUNT`. -/
def ReadyBytes (pool wp : BitVec 64) (T : Nat) (cell : BitVec 64) (sc : Scratches) (d : DataMem)
    (q : BitVec 64) : Prop :=
  DispatchShared pool wp T cell d q ∨ (∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) ∨
    InRange panicCountAddr 8 q

/-- The bytes the fragment reads of what its start set up: `ReadyBytes`, and the `tls_index` at `tlsIndex` that
`__tls_get_addr` reads. -/
def KeptBytes (pool wp : BitVec 64) (T : Nat) (cell : BitVec 64) (sc : Scratches) (tlsIndex : BitVec 64)
    (d : DataMem) (q : BitVec 64) : Prop :=
  ReadyBytes pool wp T cell sc d q ∨ InRange tlsIndex 16 q

/-- **The bytes of `KeptBytes` kept since the start `m0`**: each that was data memory then holds its byte in
`d`. -/
def ReadyKept (pool wp : BitVec 64) (T : Nat) (cell : BitVec 64) (sc : Scratches) (tlsIndex : BitVec 64)
    (m0 d : MachineData) : Prop :=
  ∀ q, KeptBytes pool wp T cell sc tlsIndex m0.dmem q → (m0.dmem.get? q).isSome → d.dmem.get? q = m0.dmem.get? q

end

/-! ## Offsets -/

theorem inR (a : BitVec 64) {j n : Nat} (h : j < n) : InRange a n (a + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

theorem inR2 (a : BitVec 64) {k j n : Nat} (h : k + j < n) :
    InRange a n (a + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
  rw [add_ofNat_add]
  exact inR a h

/-- A byte of a range is its base plus an offset below its size. -/
theorem inRange_eq {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ j < n, q = a + BitVec.ofNat 64 j :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-! ## `PoolReady` across memory -/

section
variable [Kraken.Labels] {σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {d d' : DataMem}

/-- **`PoolReady` across memory that agrees on its bytes**, data memory kept, the live blocks kept and the runtime
owning nothing new of the old data memory. -/
theorem PoolReady.transfer (h : PoolReady σ T pool wp cell sc d) (hk : Kept d d')
    (hs : ∀ q, ReadyBytes pool wp T cell sc d q → (d.get? q).isSome → d'.get? q = d.get? q)
    (hkl : KeepsLive σ σ') (hown : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone) :
    PoolReady σ' T pool wp cell sc d' := by
  obtain ⟨⟨perf, eff, ht0, ht8, ht16, hT, hT1⟩, hpool, ⟨w0, hcell⟩, hts⟩ := h
  obtain ⟨hp0, hp8, hmp, hnwp, hl1, hl2, hpay, hwk, hwl, hmw, hnww, hiso, hnp⟩ := hpool
  have w : ∀ {a : BitVec 64} {n v : Nat}, WordAt d a n v →
      (∀ i < n, ReadyBytes pool wp T cell sc d (a + BitVec.ofNat 64 i)) → WordAt d' a n v :=
    fun hw hr => hw.of_agree fun i hi => hs _ (hr i hi) (hw.1 i hi)
  have topo : ∀ k n, k + n ≤ 24 → ∀ i < n,
      ReadyBytes pool wp T cell sc d (addrOf topologyLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun k n hkn i hi => .inl (.inr (.inl (inR2 _ (by omega))))
  have pl : ∀ k n, k + n ≤ 16 → ∀ i < n,
      ReadyBytes pool wp T cell sc d (addrOf poolLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun k n hkn i hi => .inl (.inr (.inr (.inl (inR2 _ (by omega)))))
  have pm : ∀ k n, k + n ≤ poolBytes → ∀ i < n,
      ReadyBytes pool wp T cell sc d (pool + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun k n hkn i hi => .inl (.inl (.inl (inR2 _ (by omega))))
  -- a worker's word, its bytes in the workers' array
  have wkb : ∀ i < T, ∀ k n, k + n ≤ workerBytes → ∀ j < n,
      ReadyBytes pool wp T cell sc d (wp + BitVec.ofNat 64 (workerBytes * i + k) + BitVec.ofNat 64 j) :=
    fun i hi k n hkn j hj => .inl (.inl (.inr (.inl (inR2 _ (by
      have : workerBytes * i + workerBytes ≤ workerBytes * T := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
      omega)))))
  have wkd : ∀ i < T, ∀ k n, k + n ≤ workerBytes → Mapped d (wp + BitVec.ofNat 64 (workerBytes * i + k)) n :=
    fun i hi k n hkn j hj => by
      rw [add_ofNat_add]
      exact hmw _ (by
        have : workerBytes * i + workerBytes ≤ workerBytes * T := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
        omega)
  -- the same words in `d'` as in `d`
  have back : ∀ i < T, ∀ k n, k + n ≤ workerBytes → ∀ v,
      WordAt d' (wp + BitVec.ofNat 64 (workerBytes * i + k)) n v →
        WordAt d (wp + BitVec.ofNat 64 (workerBytes * i + k)) n v :=
    fun i hi k n hkn v hw => hw.of_agree fun j hj => (hs _ (wkb i hi k n hkn j hj) (wkd i hi k n hkn j hj)).symm
  have hpm : ∀ q, PoolMem pool wp T d' q → PoolMem pool wp T d q := by
    rintro q (hq | hq | ⟨i, hi, hw, hq⟩)
    · exact .inl hq
    · exact .inr (.inl hq)
    · refine .inr (.inr ⟨i, hi, back i hi workerOnce 4 (by decide) 0 hw, ?_⟩)
      have h0 : WordAt d (wp + BitVec.ofNat 64 (workerBytes * i + 0)) 8
          (wordOf d (wp + BitVec.ofNat 64 (workerBytes * i + 0)) 8) :=
        ⟨wkd i hi 0 8 (by decide), rfl⟩
      have h0' := (w h0 (wkb i hi 0 8 (by decide))).2
      rw [Nat.add_zero] at h0'
      rwa [h0'] at hq
  refine ⟨⟨perf, eff, w ht0 fun i hi => ?_, w ht8 (topo 8 8 (by decide)), w ht16 (topo 16 4 (by decide)), hT, hT1⟩,
    ⟨w hp0 fun i hi => ?_, w hp8 (pl 8 4 (by decide)), fun i hi => hk _ (hmp i hi), hnwp,
      w hl1 (pm _ 5 (by decide)), w hl2 (pm _ 5 (by decide)), w hpay (pm _ 8 (by decide)),
      w hwk (pm _ 8 (by decide)), w hwl (pm _ 8 (by decide)), fun i hi => hk _ (hmw i hi), hnww,
      fun q hq => hk _ (hiso q (hpm q hq)), w hnp fun i hi => .inr (.inr (inR _ hi))⟩,
    ⟨w0, w hcell fun i hi => .inl (.inr (.inr (.inr (inR _ hi))))⟩, fun i hi => ?_⟩
  · exact .inl (.inr (.inl (inR _ (by omega))))
  · exact .inl (.inr (.inr (.inl (inR _ (by omega)))))
  · obtain ⟨hsa, hlive, hdisj, hnown⟩ := hts i hi
    refine ⟨hsa.of_sameOutside hk (R := fun q => d'.get? q ≠ d.get? q) (fun q hq => not_not.mp hq)
        fun j hj hm hR => hR (hs _ (.inr (.inl ⟨i, hi, inR _ hj⟩)) hm),
      fun h => hkl _ (hlive h), hdisj, fun q hq ho => ?_⟩
    rcases hown q ho with ho | hn
    · exact hnown q hq ho
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      have := hsa.2.2.2.2.2.2.2.2 j hj
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this

end

/-! ## Along the fragment -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **A byte `PoolReady` reads that was data memory at the start** is none of the runtime's then, not on the
callees' stack and not the frame's. -/
theorem ready_off (h : BuildPre rt S σs T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (hpf : RegionsApart [(panicCountAddr, 8)] [(Fragment.fragBase m0, 2888 + 8)]) {q : BitVec 64}
    (hq : KeptBytes pool wp T cell sc tlsIndex m0.dmem q) :
    ¬ σs.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q := by
  have hF := h.frame
  have hstk := h.rtPre.1
  have hS0 := hstk.1
  have hsub := Fragment.sub_toNat hS0
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  rcases hq with (hq | ⟨i, hi, hq⟩ | hq) | hq
  · obtain ⟨hret, hown, -, hreg⟩ := hF.sharedApart.2 q hq
    exact ⟨hown, hret, fun hfr => hreg ⟨_, List.mem_append_right _ List.mem_cons_self, hfr⟩⟩
  · have hreg : InRegions (sc.regions T) q :=
      ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
    exact ⟨((h.2.2.2.2.1).2.2.2 i hi).2.2.2 q hq, fun hs => hF.stackScratch hs hreg,
      fun hfr => (hF.byte hfr).2 hreg⟩
  · obtain ⟨⟨hnw, hap⟩, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    have hro := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (panicCountAddr, 8) (by simp) j hj
    refine ⟨hro.1, fun hs => ?_, fun hfr => hpf _ ⟨_, List.mem_singleton_self _, hq⟩
      ⟨_, List.mem_singleton_self _, hfr⟩⟩
    exact Fragment.not_apart hnw (by unfold NoWrap; rw [hsub]; omega) hq hs hap
  · -- the `tls_index`, one of `BuildPre`'s regions
    have hr : (tlsIndex, 16) ∈ buildReads proveBuildLoc m0 ++ [(tb + dtpoff, 1)] ++ a.taken ++
        traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
        ((ProverAsm.Statement.vtableRegions buildVtables ++ ProverAsm.Statement.tlsIndexRegions [tlsIndex]) ++
        buildRod) :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    obtain ⟨⟨hnw, hap⟩, hno, -⟩ := h.regions.1 _ hr
    have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by unfold NoWrap; rw [hsub]; omega
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    refine ⟨hno j hj, fun hs => Fragment.not_apart hnw hnwS hq hs hap, fun hfr => ?_⟩
    rw [hF.inFrag_iff] at hfr
    by_cases hlt : (rspOf m0).toNat ≤ (tlsIndex + BitVec.ofNat 64 j).toNat
    · exact h.apartFrame _ ⟨_, List.mem_singleton_self _, (inRange_iff hnwF).mpr ⟨hlt, hfr.2⟩⟩ ⟨_, hr, hq⟩
    · refine Fragment.not_apart hnw hnwS hq ?_ hap
      rw [inRange_iff hnwS, hsub]
      omega

/-- **A step keeps `PoolReady`'s bytes** when it writes only the runtime's memory (at a state owning only what the
start's owned or what was not data memory then), unmapped bytes, the callees' stack or the frame. -/
theorem readyKept_step (h : BuildPre rt S σs T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (hpf : RegionsApart [(panicCountAddr, 8)] [(Fragment.fragBase m0, 2888 + 8)]) {σ : RtState}
    (hσ : ∀ q, σ.own q → σs.own q ∨ Unm m0 q) {d1 d2 : MachineData}
    (hK : ReadyKept pool wp T cell sc tlsIndex m0 d1) (hk : Kept m0.dmem d1.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d1.dmem d2.dmem W)
    (hW : ∀ q, W q → σ.own q ∨ (d1.dmem.get? q).isNone ∨ scratchRet m0 S q ∨ Fragment.InFrag m0 2888 q) :
    ReadyKept pool wp T cell sc tlsIndex m0 d2 := by
  intro q hq hsm
  rw [hs q fun hw => ?_, hK q hq hsm]
  obtain ⟨hno, hret, hfr⟩ := ready_off h hS hpf hq
  rcases hW q hw with ho | hn | hr | hf
  · rcases hσ q ho with ho | hu
    · exact hno ho
    · unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hsm
      cases hsm
  · have := hk q hsm
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this
  · exact hret hr
  · exact hfr hf

/-- **The pool ready along the fragment**: at a state whose runtime keeps the start's live blocks, owns only what
the start's owned or what was not data memory then, and keeps `PoolReady`'s bytes. -/
theorem poolReady_at (h : BuildPre rt S σs T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) {σ : RtState}
    {d : MachineData} (hk : Kept m0.dmem d.dmem) (hK : ReadyKept pool wp T cell sc tlsIndex m0 d)
    (hkl : KeepsLive σs σ) (hσ : ∀ q, σ.own q → σs.own q ∨ Unm m0 q) : PoolReady σ T pool wp cell sc d.dmem :=
  PoolReady.transfer h.2.2.2.2.1 hk (fun q hq => hK q (.inl hq)) hkl hσ

/-- **The runtime along the fragment and what it set up**: `RtK` at `σ`, the start's live blocks live, `KeptBytes`
kept. -/
def RunB (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (tlsIndex : BitVec 64)
    (m0 : MachineData) (σ : RtState) (d : MachineData) : Prop :=
  RtK rt σs T sc m0 σ d ∧ KeepsLive σs σ ∧ ReadyKept pool wp T cell sc tlsIndex m0 d

/-- **The start's `RunB`.** -/
theorem runB_start (h : BuildPre rt S σs T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) :
    RunB rt σs T pool wp cell sc tlsIndex m0 σs m0 :=
  ⟨rtK_start h, fun _ hb => hb, fun _ _ _ => rfl⟩

omit [Kraken.Labels] in
theorem scratchRet_of_scratch {d : MachineData} {Sr : Nat} {q : BitVec 64} (hs : scratch d Sr q) :
    scratchRet d Sr q :=
  Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)

/-- **`RunB` across a call into the runtime** from the frame's base (`Sr + 8 ≤ S` bytes) that gives it nothing
and keeps the live blocks. -/
theorem RunB.call (h : BuildPre rt S σs T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0)
    (hpf : RegionsApart [(panicCountAddr, 8)] [(Fragment.fragBase m0, 2888 + 8)]) {Sr : Nat} (hSr : Sr + 8 ≤ S)
    {σ σ' : RtState} {d1 d2 : MachineData} (hr : RunB rt σs T pool wp cell sc tlsIndex m0 σ d1)
    (hk : Kept m0.dmem d1.dmem) (hrsp : rspOf d1 = Fragment.fragBase m0)
    (hpost : RtPost rt Sr σ σ' (fun _ => False) d1 d2) (hkl : KeepsLive σ σ') :
    RunB rt σs T pool wp cell sc tlsIndex m0 σ' d2 :=
  ⟨hr.1.post hk hpost (fun q hq => (hpost.2.2.2.2.1 q hq).elim .inl fun h => h.elim .inr False.elim) hkl,
    fun b hb => hkl b (hr.2.1 b hb),
    readyKept_step h (by omega) hpf hr.1.2.2.2.1 hr.2.2 hk hpost.2.2.2.1 fun q hw => hw.elim .inl fun hw => hw.elim
      (fun hs => .inr (.inr (.inl (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp (scratchRet_of_scratch hs)))))
      fun hw => hw.elim False.elim fun hn => .inr (.inl hn)⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- **`RunB` across a walk that writes only frame bytes.** -/
theorem RunB.walk (h : BuildPre rt S σs T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (hpf : RegionsApart [(panicCountAddr, 8)] [(Fragment.fragBase m0, 2888 + 8)])
    (hA : At2 k m0 8 Out H A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8)) {σ : RtState}
    (hr : RunB rt σs T pool wp cell sc tlsIndex m0 σ st.data) (hm : Match (A.envAt k g st.data) S' st1.data)
    {lim : List (Nat × Nat × Nat)} (hlim : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2888 + 8)) = true)
    (hw : writesWithin S' lim = true) : RunB rt σs T pool wp cell sc tlsIndex m0 σ st1.data :=
  ⟨RtK.walkB h hS hA hrs hr.1 hm hlim hw, hr.2.1,
    readyKept_step h hS hpf hr.1.2.2.2.1 hr.2.2 hA.kept (hm.sameOutside_within hA.wf hw) fun _ hq =>
      .inr (.inr (.inr (Fragment.inFrag_of_inLim (Fragment.region0 hA hrs st.data) h.frame.noWrap hlim hq)))⟩

end

end

end ProverAsm.Layout.X64.Build
