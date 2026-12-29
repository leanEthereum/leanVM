module

public import ProverX64V3Clmul.Runtime.HoleRt
public import Bridge.ProverAsm.Statement.Runtime
import ProverAsm.Heavy

/-!
# The hole, as memory the runtime owns: the other contracts

`HoleRt` gives `malloc`'s, `posix_memalign`'s and `free`'s contracts at `holeRt rt d0`, the runtime that also owns the
hole's bytes that are unmapped in `d0`. Here are the others of `Contracts` that name the runtime, but `drain`'s: `calloc`, `realloc`,
`__tls_get_addr`, `__cxa_thread_atexit_impl`, `Once::call` and the setups of `TOPOLOGY` and `POOL`; and the
trampolines' contracts (`JobSpec`, `JobSpecIn`), whose post states `HoleKept`. Each theorem takes the contract at `rt` as a hypothesis and gives it at
`holeRt rt d0`. None proves a contract of the library's code.

`contracts_hole` puts them together. It takes `drain`'s contract at `holeRt rt d0` as a hypothesis of its own: the one at `rt` does not give it here. A
claim's library call starts from the machine's own ghost state (`Runtime.at`), and `holeRt`'s invariant gives a state of `rt` only up to the hole's bytes.

`rtStep_hole` is the step of a dispatch at `holeRt rt d0`, from the step at `rt` and its `HoleKept`.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

variable {rt : Runtime} {σ σ0 σ1 : RtState} {d d0 : DataMem} {S : Nat} {m m' : MachineData}
  {G : BitVec 64 → Prop} {p : BitVec 64} {n : Nat}

/-- A byte of a mapped range is data memory. -/
theorem mapped_byte {a q : BitVec 64} (h : Mapped d a n) (hq : InRange a n q) : (d.get? q).isSome := by
  have := h _ hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- What `withHole σ` does not own, `σ` does not own. -/
theorem not_own_of_withHole (h : ¬ (withHole σ d0).own p) : ¬ σ.own p := fun ho ↦ h (.inl ho)

/-- The blocks a call adds come from the runtime, with the hole owned. -/
theorem newFromRt_hole (h : NewFromRt σ0 σ1 m) : NewFromRt (withHole σ0 d0) (withHole σ1 d0) m :=
  fun b hb hn q hq ↦ (h b hb hn q hq).imp_left .inl

variable [Kraken.Labels]

/-- `Allocated` with the hole owned. -/
theorem allocated_hole {al : BitVec 64 → Prop} (h : Allocated rt S σ0 σ1 m m' p n al)
    (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) :
    Allocated (holeRt rt d0) S (withHole σ0 d0) (withHole σ1 d0) m m' p n al := by
  obtain ⟨hrt, hres, hk⟩ := h
  refine ⟨rtPost_hole hrt hn hk, ?_, hk⟩
  rcases hres with h | ⟨h0, hh, ha, hl⟩
  · exact .inl h
  · exact .inr ⟨h0, handed_hole hh fun q hq ↦ hk q hq.1 (hn q hq), ha, hl⟩

/-- **What a call leaves at `rt`**, from what it leaves with the hole owned: the hole's bytes are still unmapped. A
function whose contract is proved for every runtime and states an `RtPost` so leaves the hole alone
(`holeKept_of_rtPost`). -/
theorem rtPost_unhole {Rel : BitVec 64 → Prop} (h : RtPostRel (holeRt rt d0) S (withHole σ0 d0) σ1 G Rel m m')
    (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) :
    ∃ σ', σ1 = withHole σ' d0 ∧ RtPostRel rt S σ0 σ' G Rel m m' ∧ ∀ q, HoleFree d0 q → (m'.dmem.get? q).isNone := by
  obtain ⟨⟨hr, hk⟩, ⟨σ', rfl, hi, hn'⟩, hl, hso, ho, hg, ht⟩ := h
  have hlg := live_got_unhole hl hg
  refine ⟨σ', rfl, ⟨⟨hr, fun q hq hm ↦ hk q (fun hx ↦ ?_) hm⟩, hi, hlg.1, fun q hq ↦ hso q fun hx ↦ hq ?_,
    fun q hq ↦ ?_, hlg.2, ht⟩, hn'⟩
  · exact hx.elim (fun hx ↦ hx.elim (fun hx ↦ hq (.inl hx)) (not_holeFree hn hm)) fun hx ↦ hq (.inr hx)
  · exact hx.elim (fun hx ↦ hx.elim .inl fun hx ↦ .inr (.inr (.inr (hn q hx)))) .inr
  · exact (ho q (.inl hq)).elim (fun hx ↦ hx.elim .inl fun hx ↦ .inr (.inl (hn q hx))) .inr

/-- **A call leaves the hole alone** if it meets its `RtPost` at the runtime that owns the hole. -/
theorem holeKept_of_rtPost {Rel : BitVec 64 → Prop}
    (h : RtPostRel (holeRt rt m.dmem) S (withHole σ0 m.dmem) σ1 G Rel m m') : HoleKept m m' := fun q hq hu ↦
  let ⟨_, _, _, hn⟩ := rtPost_unhole h fun _ h ↦ h.2
  hn q ⟨hq, hu⟩

end

@[expose] public section

variable [Host] {rt : Runtime} {d0 : DataMem} {S : Nat}

/-- **`calloc`'s contract with the hole owned.** -/
theorem calloc_hole (h : CallocSpec rt S) : CallocSpec (holeRt rt d0) S := by
  intro σ m ⟨hpre, hpos, hdf⟩
  obtain ⟨σ0, rfl, hpre0, hn⟩ := rtPre_hole hpre
  exact (h σ0 m ⟨hpre0, hpos, hdf⟩).mono fun st ⟨hpc, hrsp, ⟨σ1, ha, hz⟩, hdf'⟩ ↦
    ⟨hpc, hrsp, ⟨withHole σ1 d0, allocated_hole ha hn, hz⟩, hdf'⟩

/-- **`realloc`'s contract with the hole owned.** -/
theorem realloc_hole (h : ReallocSpec rt S) : ReallocSpec (holeRt rt d0) S := by
  intro σ n0 m ⟨hpre, hrest⟩
  obtain ⟨σ0, rfl, hpre0, hn⟩ := rtPre_hole hpre
  refine (h σ0 n0 m ⟨hpre0, hrest⟩).mono fun st ⟨hpc, hrsp, ⟨σ1, hres, hk⟩, hdf'⟩ ↦
    ⟨hpc, hrsp, ⟨withHole σ1 d0, ?_, hk⟩, hdf'⟩
  rcases hres with ⟨h0, hrt, hl⟩ | ⟨h0, hrt, hh, ha, hb, hl⟩
  · exact .inl ⟨h0, rtPost_hole hrt hn hk, hl⟩
  · exact .inr ⟨h0, rtPost_hole hrt hn hk, handed_hole hh fun q hq ↦ hk q hq.1 (hn q hq), ha, hb, hl⟩

/-- **`__tls_get_addr`'s contract with the hole owned.** -/
theorem tls_get_addr_hole {tb : BitVec 64} (h : TlsGetAddrSpec rt S tb) : TlsGetAddrSpec (holeRt rt d0) S tb := by
  intro σ m ⟨hpre, hrest⟩
  obtain ⟨σ0, rfl, hpre0, hn⟩ := rtPre_hole hpre
  exact (h σ0 m ⟨hpre0, hrest⟩).mono fun st ⟨hpc, hrsp, ⟨σ1, hrt, hl, ha, hk⟩, hdf'⟩ ↦
    ⟨hpc, hrsp, ⟨withHole σ1 d0, rtPost_hole hrt hn hk, hl, ha, hk⟩, hdf'⟩

/-- **`__cxa_thread_atexit_impl`'s contract with the hole owned.** -/
theorem cxa_thread_atexit_hole (h : CxaThreadAtexitSpec rt S) : CxaThreadAtexitSpec (holeRt rt d0) S := by
  intro σ m ⟨hpre, hrest⟩
  obtain ⟨σ0, rfl, hpre0, hn⟩ := rtPre_hole hpre
  exact (h σ0 m ⟨hpre0, hrest⟩).mono fun st ⟨hpc, hrsp, ⟨σ1, hrt, hl, hk⟩, hdf'⟩ ↦
    ⟨hpc, hrsp, ⟨withHole σ1 d0, rtPost_hole hrt hn hk, hl, hk⟩, hdf'⟩

end

/-! ## `Once::call` -/

@[expose] public section

variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {d0 : DataMem} {S : Nat} {m m1 m2 m' : MachineData}

omit [Kraken.Labels] in
/-- `Once::call`'s frame is data memory. -/
theorem onceFrame_mapped {q : BitVec 64} (hs : StackOk m (S + onceFrame)) (hq : onceFrameAt m q) :
    (m.dmem.get? q).isSome := by
  refine mapped_of_scratchRet hs (?_ : (q - (rspOf m - BitVec.ofNat 64 (S + onceFrame))).toNat < S + onceFrame + 8)
  have h1 : S + onceFrame ≤ (rspOf m).toNat := hs.1
  have := (rspOf m).isLt
  unfold onceFrameAt InRange at hq
  unfold onceFrame at *
  bv_omega

/-- **The closure's entry with the hole owned**, from the one at `rt`. -/
theorem onceCallback_hole (hs : StackOk m (S + onceFrame)) (hw : Mapped m.dmem (reg m .rdi) 4)
    (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) (h : OnceCallback rt S σ m m1) :
    OnceCallback (holeRt rt d0) S (withHole σ d0) m m1 ∧ ∀ q, HoleFree d0 q → (m1.dmem.get? q).isNone := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hn1 : ∀ q, HoleFree d0 q → (m1.dmem.get? q).isNone := fun q hq ↦ by
    rw [h6 q fun hx ↦ ?_]
    · exact hn q hq
    · have hm : (m.dmem.get? q).isSome := hx.elim (onceFrame_mapped hs) (mapped_byte hw)
      rw [Option.isNone_iff_eq_none.mp (hn q hq)] at hm
      cases hm
  obtain ⟨a, b, c, e, f, g⟩ := h7
  have hlg := live_got_hole c f hn1
  exact ⟨⟨h1, h2, h3, h4, h5, h6, a, ⟨σ, rfl, b, hn1⟩, hlg.1,
    fun q hq ↦ not_own_withHole hn1 (mapped_of_scratchRet a hq) (e q hq), hlg.2, g⟩, hn1⟩

omit [Kraken.Labels] in
/-- The closure's return at `rt`, from the one with the hole owned: a byte of the hole is not data memory at the
closure's entry. -/
theorem onceReturn_unhole (hn1 : ∀ q, HoleFree d0 q → (m1.dmem.get? q).isNone)
    (h : OnceReturn (withHole σ d0) m m1 m2) : OnceReturn σ m m1 m2 :=
  ⟨⟨h.1.1, fun q hq hm ↦ h.1.2 q (not_own_withHole hn1 hm hq) hm⟩, h.2⟩

omit [Kraken.Labels] in
/-- The closure's return with the hole owned. -/
theorem onceReturn_hole (h : OnceReturn σ m m1 m2) : OnceReturn (withHole σ d0) m m1 m2 :=
  ⟨⟨h.1.1, fun q hq ↦ h.1.2 q (not_own_of_withHole hq)⟩, h.2⟩

end

@[expose] public section

variable [Host] {rt : Runtime} {d0 : DataMem} {S : Nat}

/-- **`Once::call`'s contract with the hole owned**: `OnceReturn` states `HoleKept`. -/
theorem once_call_hole (h : OnceCallSpec rt S) : OnceCallSpec (holeRt rt d0) S := by
  intro Stp σ f P Q hcl m ⟨hP, hpre, hrest⟩
  obtain ⟨σ0, rfl, hpre0, hn⟩ := rtPre_hole hpre
  have hword : Mapped m.dmem (reg m .rdi) 4 := hrest.2.2.1.elim (·.1) (·.1)
  have key := h Stp σ0 f (fun x ↦ x = m) Q (fun x hx m1 hcb ↦ by
    subst hx
    obtain ⟨hcb', hn1⟩ := onceCallback_hole (d0 := d0) hpre0.1 hword hn hcb
    exact (hcl _ hP m1 hcb').mono fun st hst ↦ hst.imp_left fun ⟨a, b, c, e⟩ ↦ ⟨a, b, onceReturn_unhole hn1 c, e⟩)
    m ⟨rfl, hpre0, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1,
      fun q hq ↦ ⟨not_own_of_withHole (hrest.2.2.2.2.1 q hq).1, (hrest.2.2.2.2.1 q hq).2⟩, hrest.2.2.2.2.2⟩
  refine key.mono fun st hst ↦ hst.imp_left fun ⟨a, b, c, e, f1, f2, f3⟩ ↦
    ⟨a, b, ⟨c.1, fun q hq ↦ c.2 q (not_own_of_withHole hq)⟩, e, fun h3 ↦ ?_, f2, f3⟩
  obtain ⟨m1, m2, g1, g2, g3⟩ := f1 h3
  exact ⟨m1, m2, (onceCallback_hole hpre0.1 hword hn g1).1, onceReturn_hole g2, g3⟩

end

/-! ## A dispatch's runtime state -/

@[expose] public section

variable [Kraken.Labels] {rt : Runtime} {σ σ0 σ1 : RtState} {d d0 : DataMem} {S T off : Nat} {tbs : Nat → BitVec 64}
  {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}

/-- The runtime's state in memory with the hole owned. -/
theorem rtAt_withHole (h : RtAt rt σ d) (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) :
    RtAt (holeRt rt d0) (withHole σ d0) d :=
  let hlg := live_got_hole h.2.1 h.2.2 hn
  ⟨⟨σ, rfl, h.1, hn⟩, hlg.1, hlg.2⟩

/-- Back, with the state it comes from. -/
theorem rtAt_hole (h : RtAt (holeRt rt d0) σ d) :
    ∃ σ0, σ = withHole σ0 d0 ∧ RtAt rt σ0 d ∧ ∀ q, HoleFree d0 q → (d.get? q).isNone := by
  obtain ⟨⟨σ0, rfl, hi, hn⟩, hl, hg⟩ := h
  have hlg := live_got_unhole hl hg
  exact ⟨σ0, rfl, ⟨hi, hlg.1, hlg.2⟩, hn⟩

/-- The workers' scratches with the hole owned: their cells and words are data memory. -/
theorem tlsScratch_hole (h : TlsScratch σ T tbs off lines d) (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) :
    TlsScratch (withHole σ d0) T tbs off lines d := fun i hi ↦ by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h i hi
  have hc := h1.2.2.2.2.2.2.2.2.1
  exact ⟨h1, h2, h3, fun q hq ↦ ⟨not_own_withHole hn (mapped_byte hc hq) (h4 q hq).1, (h4 q hq).2⟩, h5,
    fun q hq ↦ ⟨(h6 q hq).1, not_own_withHole hn (h6 q hq).1 (h6 q hq).2.1, (h6 q hq).2.2⟩, h7⟩

theorem tlsScratch_unhole (h : TlsScratch (withHole σ d0) T tbs off lines d) :
    TlsScratch σ T tbs off lines d := fun i hi ↦ by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h i hi
  exact ⟨h1, h2, h3, fun q hq ↦ ⟨not_own_of_withHole (h4 q hq).1, (h4 q hq).2⟩, h5,
    fun q hq ↦ ⟨(h6 q hq).1, not_own_of_withHole (h6 q hq).2.1, (h6 q hq).2.2⟩, h7⟩

omit [Kraken.Labels] in
/-- The memory the runtime may change is the same with the hole owned: a byte of the hole is unmapped. -/
theorem rtMem_hole (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) {q : BitVec 64} :
    RtMem (withHole σ d0) T lines d q ↔ RtMem σ T lines d q :=
  ⟨fun h ↦ h.elim (fun h ↦ h.elim .inl fun h ↦ .inr (.inl (hn q h))) .inr, fun h ↦ h.imp_left .inl⟩

/-- **The runtime's state after a dispatch, with the hole owned**, from the one at `rt` and the dispatch's `HoleKept`
(`DrainPost`, `ClaimPost`). -/
theorem rtStep_hole (h : RtStep rt T tbs off σ0 lines σ1 lines' m m')
    (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) (hk : HoleKept m m') :
    RtStep (holeRt rt d0) T tbs off (withHole σ0 d0) lines (withHole σ1 d0) lines' m m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hn' : ∀ q, HoleFree d0 q → (m'.dmem.get? q).isNone := fun q h ↦ hk q h.1 (hn q h)
  exact ⟨rtAt_withHole h1 hn', tlsScratch_hole h2 hn', fun i hi q hq ↦ (rtMem_hole hn).mpr (h3 i hi q hq), h4,
    fun q hq ↦ hq.elim (fun hq ↦ (h5 q hq).imp_left .inl) fun hq ↦ .inl (.inr hq),
    fun b hb hb' q hq ↦ (rtMem_hole hn).mpr (h6 b hb hb' q hq), h7⟩

/-- `OffRt` with the hole owned, of a mapped byte. -/
theorem offRt_hole (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) {q : BitVec 64} (hm : (d.get? q).isSome)
    (h : OffRt σ T tbs off lines q) : OffRt (withHole σ d0) T tbs off lines q :=
  ⟨not_own_withHole hn hm h.1, h.2⟩

theorem offRt_unhole {q : BitVec 64} (h : OffRt (withHole σ d0) T tbs off lines q) : OffRt σ T tbs off lines q :=
  ⟨not_own_of_withHole h.1, h.2⟩

/-- The job's heap with the hole owned: its blocks are live, so data memory. -/
theorem jobHeap_hole {H : DataMem → List (BitVec 64 × Nat)} (hr : RtAt rt σ d)
    (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) (h : JobHeap σ T tbs off lines H d) :
    JobHeap (withHole σ d0) T tbs off lines H d := fun b hb ↦
  ⟨(h b hb).1, fun q hq ↦ offRt_hole hn (mapped_byte (hr.2.1.2.2 b (h b hb).1).1 hq) ((h b hb).2 q hq)⟩

omit [Kraken.Labels] in
/-- **A claim's post with the hole owned.** -/
theorem claimPost_hole {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop} {c : Claim}
    (h : ClaimPost S eff Same σ0 σ1 T lines lines' c m m') :
    ClaimPost S eff Same (withHole σ0 d0) (withHole σ1 d0) T lines lines' c m m' := by
  obtain ⟨⟨e, he, hs⟩, ⟨hr, hk⟩, hdf, hh⟩ := h
  exact ⟨⟨e, he, fun q hq ↦ hs q fun hx ↦ hq (hx.imp_right fun hx ↦ ⟨hx.1.imp_left .inl, hx.2⟩)⟩,
    ⟨hr, fun q hq ↦ hk q fun hx ↦ hq (hx.imp_left .inl)⟩, hdf, hh⟩

/-- **The trampoline's entry at `rt`**, from the one with the hole owned. -/
theorem jobPre_unhole {job : Job} {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {Ready : Claim → DataMem → Prop} {H : DataMem → List (BitVec 64 × Nat)} {c : Claim}
    (h : JobPre (holeRt rt d0) S T tbs off job cell Inv J Ready H c σ lines m) :
    ∃ σ0, σ = withHole σ0 d0 ∧ JobPre rt S T tbs off job cell Inv J Ready H c σ0 lines m ∧
      ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩ := h
  obtain ⟨σ0, rfl, hr, hn⟩ := rtAt_hole h4
  exact ⟨σ0, rfl, ⟨h1, ⟨fun b hb ↦ ⟨(h2 b hb).1, fun q hq ↦ offRt_unhole ((h2 b hb).2 q hq)⟩, h3⟩, hr,
    tlsScratch_unhole h5, fun q hq ↦ offRt_unhole (h6 q hq)⟩, hn⟩

end

@[expose] public section

variable [Host] {rt : Runtime} {d0 : DataMem} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64}
  {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop} {eff : Claim → DataMem → DataMem}
  {Same : DataMem → DataMem → Prop} {H : DataMem → List (BitVec 64 × Nat)}

/-- **A trampoline's contract with the hole owned.** -/
theorem jobSpec_hole (h : JobSpec rt S T tbs off job cell Inv J Ready eff Same H) :
    JobSpec (holeRt rt d0) S T tbs off job cell Inv J Ready eff Same H := by
  intro hg c hc σ lines m hpre
  obtain ⟨σ0, rfl, hpre0, hn⟩ := jobPre_unhole hpre
  refine (h hg c hc σ0 lines m hpre0).mono fun st hst ↦ hst.imp_left fun ⟨a, b, σ1, lines', hp, hr, hh⟩ ↦ ?_
  have hk := hp.2.2.2
  exact ⟨a, b, withHole σ1 d0, lines', claimPost_hole hp, rtStep_hole hr hn hk,
    jobHeap_hole hr.1 (fun q hq ↦ hk q hq.1 (hn q hq)) hh⟩

/-- **A trampoline's contract on claims that are handed only `Fresh`, with the hole owned.** -/
theorem jobSpecIn_hole {Fresh : BitVec 64 → Prop} (h : JobSpecIn rt S T tbs off job cell Inv J Ready eff Same H Fresh) :
    JobSpecIn (holeRt rt d0) S T tbs off job cell Inv J Ready eff Same H Fresh := by
  intro hg c hc σ lines m ⟨hpre, hf⟩
  obtain ⟨σ0, rfl, hpre0, hn⟩ := jobPre_unhole hpre
  refine (h hg c hc σ0 lines m ⟨hpre0, fun q hq ↦ hf q ((rtMem_hole hn).mpr hq)⟩).mono
    fun st hst ↦ hst.imp_left fun ⟨a, b, σ1, lines', hp, hr, hh, ho⟩ ↦ ?_
  have hk := hp.2.2.2
  exact ⟨a, b, withHole σ1 d0, lines', claimPost_hole hp, rtStep_hole hr hn hk,
    jobHeap_hole hr.1 (fun q hq ↦ hk q hq.1 (hn q hq)) hh, ho⟩

end

/-! ## The setups of `TOPOLOGY` and `POOL` -/

@[expose] public section

variable [Host] {rt : Runtime} {d0 : DataMem} {S off : Nat} {tb : BitVec 64}

/-- `StaticsReady` without the hole. -/
theorem staticsReady_unhole {σ : RtState} {rs : List (BitVec 64 × Nat)} {R : BitVec 64 → Prop} {m : MachineData}
    (h : StaticsReady S (withHole σ d0) rs R m) : StaticsReady S σ rs R m :=
  ⟨h.1, h.2.1, fun r hr p hp ↦ let ⟨a, b, c⟩ := h.2.2 r hr p hp; ⟨a, not_own_of_withHole b, c⟩⟩

/-- `OnceVtable` without the hole. -/
theorem onceVtable_unhole {σ : RtState} {vt cl : Label} {word : BitVec 64} {m : MachineData}
    (h : OnceVtable S (withHole σ d0) vt cl word m) : OnceVtable S σ vt cl word m :=
  ⟨h.1, h.2.1, fun p hp ↦ let ⟨a, b, c⟩ := h.2.2 p hp; ⟨a, not_own_of_withHole b, c⟩⟩

/-- **`TOPOLOGY`'s setup with the hole owned.** -/
theorem topology_init_hole (h : TopologyInitSpec rt S tb) : TopologyInitSpec (holeRt rt d0) S tb := by
  intro σ m ⟨hpre, tl, mp, nw, ns, ga, w, sr, sk, u, ov, ri, ti, hrest⟩
  obtain ⟨σ0, rfl, hpre0, hn⟩ := rtPre_hole hpre
  obtain ⟨a, b, c, d, e, f, g, i⟩ := ri
  refine (h σ0 m ⟨hpre0, tl, mp, nw, fun p hp ↦ let ⟨x, y, z⟩ := ns p hp; ⟨x, not_own_of_withHole y, z⟩, ga, w,
    staticsReady_unhole sr, staticsReady_unhole sk, u, onceVtable_unhole ov,
    ⟨a, b, c, d, e, f, fun r hr ↦ ⟨(g r hr).1, fun j hj ↦ ⟨((g r hr).2 j hj).1,
        not_own_of_withHole ((g r hr).2 j hj).2⟩⟩, i⟩,
    ⟨fun r hr ↦ let ⟨x, y, z⟩ := ti.1 r hr
      ⟨x, y, fun p hp ↦ let ⟨x, y, z⟩ := z p hp; ⟨x, not_own_of_withHole y, z⟩⟩, ti.2⟩, hrest⟩).mono fun st hst ↦ ?_
  exact hst.imp_left fun ⟨hpc, hrsp, σ1, T, hrt, hng, hkl, ht, hT, hk, hnew, hr⟩ ↦
    ⟨hpc, hrsp, withHole σ1 d0, T, rtPost_hole hrt hn hk, noGift_hole hng, hkl, ht, hT, hk, newFromRt_hole hnew, hr⟩

/-- **`POOL`'s setup with the hole owned**: the pool, the threads' records, words and scratches it makes are data
memory at its return. -/
theorem pool_init_hole (h : PoolInitSpec rt S tb off) : PoolInitSpec (holeRt rt d0) S tb off := by
  intro σ T m ⟨hpre, tl, tz, wi, t, lt, u, np, sp, ov, mp, nw, ns, ga, st, hrest⟩
  obtain ⟨σ0, rfl, hpre0, hn⟩ := rtPre_hole hpre
  have un : ∀ {q} {A B : Prop}, A ∧ ¬ (withHole σ0 d0).own q ∧ B → A ∧ ¬ σ0.own q ∧ B :=
    fun ⟨x, y, z⟩ ↦ ⟨x, not_own_of_withHole y, z⟩
  refine (h σ0 T m ⟨hpre0, tl, tz, fun q hq ↦ un (wi q hq), t, lt, u, np,
    ⟨sp.1, fun q hq ↦ un (sp.2.1 q hq), fun q hq ↦ not_own_of_withHole (sp.2.2.1 q hq), fun q hq ↦ un (sp.2.2.2 q hq)⟩,
    onceVtable_unhole ov, mp, nw, fun p hp ↦ ⟨(ns p hp).1, not_own_of_withHole (ns p hp).2⟩, ga, fun h2 ↦ ?_,
    hrest⟩).mono fun st' hst ↦ ?_
  · obtain ⟨a, b, c, sr, si, sl, im, wi⟩ := st h2
    exact ⟨a, b, c, staticsReady_unhole sr, ⟨si.1, si.2.1, si.2.2.1, fun q hq ↦ un (si.2.2.2 q hq)⟩,
      fun l hl ↦ ⟨(sl l hl).1, (sl l hl).2.1, fun q hq ↦ un ((sl l hl).2.2 q hq)⟩,
      ⟨fun r hr ↦ ⟨(im.1 r hr).1, (im.1 r hr).2.1, fun q hq ↦ un ((im.1 r hr).2.2 q hq)⟩, im.2⟩,
      ⟨fun r hr ↦ ⟨(wi.1 r hr).1, (wi.1 r hr).2.1, fun q hq ↦ un ((wi.1 r hr).2.2 q hq)⟩, wi.2⟩⟩
  refine hst.imp_left fun ⟨hpc, hrsp, σ1, p, wp, hrt, tl', hng, hkl, hp, al, cl, su, hmem, hl, hw, hs, hk, hnew⟩ ↦ ?_
  have hn' : ∀ q, HoleFree d0 q → (st'.data.dmem.get? q).isNone := fun q hq ↦ hk q hq.1 (hn q hq)
  have hlm : LiveMapped σ1 st'.data.dmem := hrt.2.2.1.2.2
  refine ⟨hpc, hrsp, withHole σ1 d0, p, wp,
    rtPost_hole (σ0 := { σ0 with tls := σ1.tls, thr := σ1.thr }) hrt hn hk, tl', noGift_hole hng, hkl, hp, al, cl, su,
    fun q hq ↦ ?_, hl, fun i h0 hi ↦ ?_, hs, hk, newFromRt_hole hnew⟩
  · obtain ⟨x, y, z⟩ := hmem q hq
    refine ⟨x.imp_left .inl, not_own_withHole hn' ?_ y, z⟩
    rcases hq with hq | ⟨i, h0, hi, hq⟩
    · exact hp.2.2.2.2.2.2.2.2.2.2.2.1 q hq
    · exact mapped_byte (hlm _ (hl.2.2.2 i h0 hi).1).1 hq
  · obtain ⟨h1, h2, h3, h4⟩ := hw i h0 hi
    exact ⟨h1, fun q hq ↦ let ⟨x, y, z⟩ := h2 q hq
        ⟨x.imp_left .inl, not_own_withHole hn' (mapped_byte h1.2.2.2.2.2.2.2.2.1 hq) y, z⟩,
      fun q hq ↦ let ⟨x, xm, y, z⟩ := h3 q hq; ⟨x.imp_left .inl, xm, not_own_withHole hn' xm y, z⟩, h4⟩

/-- **All the runtime's contracts with the hole owned**, from the ones at `rt` and `drain`'s at `holeRt rt d0`. -/
theorem contracts_hole {cell : BitVec 64} (h : Contracts rt S tb cell off) (hd : DrainSpec (holeRt rt d0) S cell off) :
    Contracts (holeRt rt d0) S tb cell off := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, malloc_hole h7, calloc_hole h8, realloc_hole h9, posix_memalign_hole h10,
      free_hole h11,
    h12, tls_get_addr_hole h13, h14, h15, cxa_thread_atexit_hole h16, topology_init_hole h17, pool_init_hole h18, hd,
    once_call_hole h20⟩

end

#guard_axioms contracts_hole
#guard_axioms rtPost_unhole
#guard_axioms holeKept_of_rtPost
#guard_axioms calloc_hole
#guard_axioms realloc_hole
#guard_axioms tls_get_addr_hole
#guard_axioms cxa_thread_atexit_hole
#guard_axioms once_call_hole
#guard_axioms rtStep_hole
#guard_axioms jobSpec_hole
#guard_axioms jobSpecIn_hole

end ProverX64V3Clmul.Runtime
