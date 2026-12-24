module

public import ProverAsm.Commit.X64.Ood.Start
public import ProverAsm.Runtime.FragmentCall

/-!
# What `ood_sample`'s cut proofs carry

The fragment runs from `m0` (`OodPre`) as a function entered with `fsz = 8` (`Ood.Start`); its cuts' one region up
to the append is the frame (`oodRegions`). Its outer memory (`OutO`) is what `OodPost` lets it write outside the
frame: what code that dispatches may write from `m0` (`DispatchMem`), and the proof's old block `(buf, cap0)`, which
`do_reserve_and_handle` may move and free; never the frame. The runtime along the fragment is `Fragment.RtF`, a
block handed out `Fragment.FreshF` (`Runtime.FragmentCall`).

- `regionsOff_start`: the frame is off the callees' footprint at the start (`Fragment.RegionsOff`);
- `outO_not`: the outer memory holds no byte of the cuts' region;
- `CallEff.outO`: a call into the runtime from the fragment, its gift in the callee's ranges, is a `CallEff` with
  the outer memory `OutO` (`Fragment.call_eff`, whose outer memory `OutF` is in `OutO`).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

@[expose] public section

section
variable [Kraken.Labels]

/-- **The fragment's outer memory**: what code that dispatches may write from `m0`, or the proof's old block, but
the frame. -/
def OutO (S : Nat) (σ0 : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (buf : BitVec 64) (cap0 : Nat)
    (m0 : MachineData) (a : BitVec 64) : Prop :=
  (DispatchMem S σ0 pool wp T sc m0 a ∨ InRange buf cap0 a) ∧ ¬ InRegions (oodRegions m0) a

omit [Kraken.Labels] in
theorem outO_of_outF {S : Nat} {σ0 : RtState} {pool wp : BitVec 64} {T : Nat} {sc : Scratches} {buf : BitVec 64}
    {cap0 : Nat} {m0 : MachineData} {a : BitVec 64} (h : Fragment.OutF S σ0 pool wp T sc m0 (oodRegions m0) a) :
    OutO S σ0 pool wp T sc buf cap0 m0 a :=
  ⟨.inl h.1, h.2⟩

omit [Kraken.Labels] in
/-- **The outer memory of a call effect grows**: a `CallEff` with an outer memory `Out` is one with any larger. -/
theorem _root_.NativeRustcX64.Sym.Cfg.CallEff.out_mono {E : Env} {Out Out' : BitVec 64 → Prop}
    {m0 : MachineData} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    {Rc : BitVec 64 → Prop} {d1 d2 : MachineData} (h : CallEff E Out m0 B g' p clim Rc d1 d2)
    (hO : ∀ a, Out a → Out' a) : CallEff E Out' m0 B g' p clim Rc d1 d2 :=
  ⟨h.frame, fun a ha => (h.rc a ha).imp_left (hO a), h.apart, h.kept, h.saved⟩

variable {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m0 : MachineData}

/-- **The frame is off the callees' footprint at the start.** -/
theorem regionsOff_start (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS : 8 ≤ S) : Fragment.RegionsOff σ0 S m0 (oodRegions m0) :=
  Fragment.regionsOff_frame h.2.2.1 h.2.2.2.1.1 hS

omit [Kraken.Labels] in
/-- The outer memory holds no byte of the frame. -/
theorem outO_not {a : BitVec 64} (h : OutO S σ0 pool wp T sc buf cap0 m0 a) : ¬ InRegions (oodRegions m0) a := h.2

/-! ## The arguments' regions and the frame's slots -/

/-- The round constants' region. -/
abbrev rcR : BitVec 64 × Nat := (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)

/-- The vtables' regions. -/
abbrev vtR : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (mleEvalVtables ++ fillEqVtables))

/-- `OodPre`'s regions: the arguments (`OodLoc.regions`), the tables, the vtables, the round constants, `IN_TASK`'s
byte at `it`, the `tls_index` at `tls`. -/
abbrev argRegions (m0 : MachineData) (buf : BitVec 64) (cap0 n : Nat) (it tls : BitVec 64) : List (BitVec 64 × Nat) :=
  proveOodLoc.regions m0 buf cap0 n ++ ProverAsm.Statement.tableRegions oodTables ++ vtR ++ [rcR] ++ [(it, 1)] ++
    ProverAsm.Statement.tlsIndexRegions [tls, addrOf workerIdTlsIndexLabel]

/-- `OodPre`'s regions but the `ProverState`: the proof's block, the stack, the claim, the tables, the vtables, the
round constants, `IN_TASK`'s byte, the `tls_index`. -/
abbrev restRegions (m0 : MachineData) (buf : BitVec 64) (cap0 n : Nat) (it tls : BitVec 64) :
    List (BitVec 64 × Nat) :=
  [(buf, cap0), (proveOodLoc.stack m0, 8 * n), (proveOodLoc.claim m0, stackClaimBytes)] ++
    ProverAsm.Statement.tableRegions oodTables ++ vtR ++ [rcR] ++ [(it, 1)] ++ ProverAsm.Statement.tlsIndexRegions [tls, addrOf workerIdTlsIndexLabel]

theorem argRegions_eq (m0 : MachineData) (buf : BitVec 64) (cap0 n : Nat) (it tls : BitVec 64) :
    argRegions m0 buf cap0 n it tls = (proveOodLoc.ps m0, 288) :: restRegions m0 buf cap0 n it tls := rfl

/-- The round constants are a region of the arguments. -/
theorem rcR_mem (m0 : MachineData) (buf : BitVec 64) (cap0 n : Nat) (it tls : BitVec 64) :
    rcR ∈ argRegions m0 buf cap0 n it tls :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))

/-- **A region of the arguments holds no byte of the callees' return slot**: it is off the stack. -/
theorem retSlot_not (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS8 : 8 ≤ S) {r : BitVec 64 × Nat} (hr : r ∈ argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel)) {a : BitVec 64}
    (ha : InRange r.1 r.2 a) : ¬ InRange (Fragment.fragBase m0) 8 a := fun hb => by
  have hoff := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 r hr).1
  have hstk := h.2.2.2.1.1
  have hsub := Fragment.sub_toNat hstk.1
  have hfb := Fragment.fragBase_toNat h.2.2.1.1
  have hl := (rspOf m0).isLt
  have hS := hstk.1
  have h8 := h.2.2.1.1
  rw [inRange_iff (by rw [hfb]; omega), hfb] at hb
  rw [inRange_iff hoff.1] at ha
  have hap := hoff.2
  unfold Apart at hap
  rw [hsub] at hap
  omega

/-- The frame's slots the fragment writes, `(offset from RSP, bytes)`: `proveOodLoc`'s `frame`, the
`ProverState` and the claim. -/
def slotsO : List (Nat × Nat) :=
  [(320, 24), (480, 40), (1344, 24), (2192, 168), (2416, 16), (960, 288), (2360, 56)]

omit [Kraken.Labels] in
theorem slots_eq (m : MachineData) : proveOodLoc.frame m ++
    [(proveOodLoc.ps m, 288), (proveOodLoc.claim m, stackClaimBytes)] = slotsO.map fun s => (frameAt m s.1, s.2) :=
  rfl

/-- Every byte of `lim`'s ranges is region 0's (the frame, `fsz = 8`) and in the callees' return slot or one of
`slotsO`. -/
def InSlots (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && (List.range' q.2.1 (q.2.2 - q.2.1)).all fun j =>
    decide (j < 8) || slotsO.any fun s => decide (s.1 + 8 ≤ j) && decide (j < s.1 + 8 + s.2)

/-- What the fragment may write of the frame: the callees' return slot and `slotsO`. -/
def SlotW (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (Fragment.fragBase m0) 8 a ∨ InRegions (slotsO.map fun s => (frameAt m0 s.1, s.2)) a

omit [Kraken.Labels] in
/-- **A byte of ranges `InSlots` checks** is one the fragment may write. -/
theorem slotW_of_inLim (h8 : 8 ≤ (rspOf m0).toNat) (hnw : NoWrap (rspOf m0) 2888) {env : Env}
    (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2896)) {lim : List (Nat × Nat × Nat)}
    (hl : InSlots lim = true) {a : BitVec 64} (h : InLim env lim a) : SlotW m0 a := by
  simp only [InSlots, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true] at hl
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hq0, hq'⟩ := hl q hq
  rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hfb := Fragment.fragBase_toNat h8
  unfold NoWrap at hnw
  rw [hfb] at h1 h2
  rcases hq' (a.toNat - ((rspOf m0).toNat - 8)) (List.mem_range'_1.mpr (by omega)) with hlo | ⟨s, hs, hs1, hs2⟩
  · left
    rw [inRange_iff (by rw [hfb]; omega), hfb]
    omega
  · right
    have hall : ∀ s ∈ slotsO, s.1 + s.2 ≤ 2888 := by decide
    have hsl := hall s hs
    have hfa : (frameAt m0 s.1).toNat = (rspOf m0).toNat + s.1 := toNat_add_ofNat _ _ (by omega)
    refine ⟨(frameAt m0 s.1, s.2), List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
    show InRange (frameAt m0 s.1) s.2 a
    rw [inRange_iff (by rw [hfa]; omega), hfa]
    omega

/-! ## The runtime's memory along the fragment -/

/-- **What the runtime may own along the fragment**, as a runtime state: the start's memory and the `T` workers'
scratches' lines, which a dispatch may hand it (`DispatchRt`); the start's live blocks. -/
def rtL (σ0 : RtState) (T : Nat) (sc : Scratches) : RtState :=
  ⟨fun a => σ0.own a ∨ InRegions (sc.blocks T) a, σ0.live⟩

omit [Kraken.Labels] in
/-- A byte of a scratch's line is one of the scratches' regions. -/
theorem blocks_regions {T : Nat} {sc : Scratches} {a : BitVec 64} (h : InRegions (sc.blocks T) a) :
    InRegions (sc.regions T) a := by
  obtain ⟨r, hr, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩

omit [Kraken.Labels] in
/-- A byte of a scratch's line is memory the runtime may change (`RtMem`). -/
theorem rtMem_of_blocks {σ : RtState} {T : Nat} {sc : Scratches} {d : DataMem} {a : BitVec 64}
    (h : InRegions (sc.blocks T) a) : RtMem σ T sc.lines d a := by
  obtain ⟨r, hr, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact .inr (.inr ⟨i, List.mem_range.mp hi, hin⟩)

omit [Kraken.Labels] in
/-- A byte of a scratch's line is one code that dispatches may write (`ScratchFree`). -/
theorem scratchFree_of_blocks {σ : RtState} {T : Nat} {sc : Scratches} {d : DataMem} {a : BitVec 64}
    (h : InRegions (sc.blocks T) a) : ScratchFree σ T sc.tbs sc.off sc.lines d a := by
  obtain ⟨r, hr, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact .inl ⟨i, List.mem_range.mp hi, .inr hin⟩

omit [Kraken.Labels] in
/-- **What the runtime may own along the fragment is outer memory**, but the frame. -/
theorem outO_of_rtL {a : BitVec 64} (h : (rtL σ0 T sc).own a) (hn : ¬ InRegions (oodRegions m0) a) :
    OutO S σ0 pool wp T sc buf cap0 m0 a :=
  ⟨.inl (h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr (.inr (scratchFree_of_blocks h))))), hn⟩

omit [Kraken.Labels] in
/-- **The outer memory along the fragment** (`Fragment.OutF` at `rtL`) is the fragment's. -/
theorem outO_of_outFL {a : BitVec 64} (h : Fragment.OutF S (rtL σ0 T sc) pool wp T sc m0 (oodRegions m0) a) :
    OutO S σ0 pool wp T sc buf cap0 m0 a := by
  obtain ⟨hd, hn⟩ := h
  refine ⟨.inl ?_, hn⟩
  rcases hd with h | h | h | h | h | h | h
  · exact .inl h
  · exact h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr (.inr (scratchFree_of_blocks h))))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr (.inr (scratchFree_of_blocks h))))
  · exact .inr (.inr (.inl h))

/-- **The frame is off the callees' footprint along the fragment**: none of what the runtime may own along it. -/
theorem regionsOffL (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS : 8 ≤ S) : Fragment.RegionsOff (rtL σ0 T sc) S m0 (oodRegions m0) := fun p hp => by
  obtain ⟨hno, hs, hb⟩ := regionsOff_start h hS p hp
  refine ⟨fun ho => ho.elim hno fun hl => ?_, hs, hb⟩
  obtain ⟨r, hr, hin⟩ := hp
  rw [oodRegions, List.mem_singleton] at hr
  subst hr
  exact (h.2.2.1.byte hin).2 (blocks_regions hl)

/-- **A callee's runtime precondition along the fragment**, entered at the frame's base with `Sr + 8 ≤ S` bytes of
stack, the start's memory kept, at a runtime state `σ` that owns only what it may along the fragment (`rtL`). -/
theorem callee_rtPreL (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    {Sr : Nat} (hSr : Sr + 8 ≤ S) {σ : RtState} {d : MachineData} (hd : rspOf d = Fragment.fragBase m0)
    (hk : Kept m0.dmem d.dmem) (hrt : Fragment.RtF rt (rtL σ0 T sc) T sc m0 σ d) : RtPre rt Sr σ d := by
  have hRt := h.2.2.2.1
  have hF := h.2.2.1
  have hstk := hRt.1
  have hS0 := hstk.1
  have hl := (rspOf m0).isLt
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat hS0
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  have hmap : ∀ a, scratchRet d Sr a → (m0.dmem.get? a).isSome := fun a ha => by
    have hs := Fragment.callee_scratchRet hstk hSr hd ha
    unfold scratchRet at hs
    rw [inRange_iff (by rw [hsub]; have := hstk.2.1; omega), hsub] at hs
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
      (by rw [hsub]; omega) (by rw [hsub]; omega)
    exact hstk.2.2 i hi
  refine ⟨⟨by rw [hd, hb]; omega, by rw [hd, hb]; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1, fun a ha ho => ?_,
    hrt.2.2.1, fun l hl i hi hs => hRt.2.2.2.2.2 l hl i hi (Fragment.callee_scratchRet hstk hSr hd hs)⟩
  · have ha : scratchRet d Sr (rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i) := by
      unfold scratchRet InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi
    exact hk _ (hmap _ ha)
  · have hs := Fragment.callee_scratchRet hstk hSr hd ha
    rcases hrt.2.2.2.1 a ho with (h1 | h1) | h1
    · exact hRt.2.2.2.1 a hs h1
    · exact hF.stackScratch hstk hs (blocks_regions h1)
    · have := hmap a ha
      unfold Unm at h1
      rw [Option.isNone_iff_eq_none.mp h1] at this
      cases this

/-- The runtime along the fragment from the start's: what it owns is what it may own along it. -/
theorem _root_.ProverAsm.Runtime.Fragment.RtF.toL {σ : RtState} {d : MachineData}
    (hrt : Fragment.RtF rt σ0 T sc m0 σ d) : Fragment.RtF rt (rtL σ0 T sc) T sc m0 σ d :=
  ⟨hrt.1, hrt.2.1, hrt.2.2.1, fun a ha => (hrt.2.2.2.1 a ha).imp_left Or.inl, hrt.2.2.2.2⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {buf : BitVec 64} {cap0 : Nat} {m0 : MachineData}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- **A call into the runtime from the fragment** entered at the frame's base with `Sr + 8 ≤ S` bytes, the runtime
at `σ` owning only what the start's owned or what was not data memory then, the cut's regions in the frame, its gift
`G` in the callee's ranges `clim`: its `RtPost` is a `CallEff` with the outer memory `OutO`. -/
theorem CallEff.outO (hoff : Fragment.RegionsOff σ0 S m0 (oodRegions m0)) (hstk : StackOk m0 S) (hSr : Sr + 8 ≤ S)
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) H A P g st)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      InRegions (oodRegions m0) (b + BitVec.ofNat 64 i))
    (hm : Match (A.envAt k g st.data) S' st1.data) (hrsp : rspOf st1.data = Fragment.fragBase m0)
    {σ σ' : RtState} (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a) {G : BitVec 64 → Prop}
    {clim : List (Nat × Nat × Nat)} (hG : ∀ a, G a → InLim (A.envAt k g st.data) clim a) {d2 : MachineData}
    (hpost : RtPost rt Sr σ σ' G st1.data d2) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (OutO S σ0 pool wp T sc buf cap0 m0) m0 B g' p clim
      (fun a => σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone) st1.data d2 :=
  (CallEff.of_rtpost_in hpost (hA.kept.trans (hm.kept_ro hA.wf))
    (fun a ha => (hσ a ha).imp_left (Fragment.outF_own hoff))
    (fun a ha => .inl (Fragment.outF_below hoff (Fragment.callee_scratch hstk hSr hrsp ha).1)) hG
    (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
    fun r b n hr i hi => by
      have hk := Fragment.callee_off hoff hstk hSr hσ hrsp (hreg r b n hr i hi)
      exact fun hh => hh.elim hk.1 hk.2).out_mono fun _ => outO_of_outF

end

end

end ProverAsm.Commit.X64.Ood
