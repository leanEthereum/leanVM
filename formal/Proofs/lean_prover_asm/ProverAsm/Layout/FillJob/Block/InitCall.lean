module

public import ProverAsm.Layout.FillJob.Block.Base
public import ProverAsm.Layout.FillJob.GAtCall
public import Elf.X64.Sym.Cfg.Rt

/-!
# The fills' block closures: `TABLES`' initializer called from a cut

A block closure's `FillCtx::g_at` that finds `TABLES` unbuilt calls `OnceLock::initialize`
(`GPowInit.GPowInitSpec`). Its cut proofs (`Block.Base`: the fragment entered from `m0` with `fsz = 8`, outer
memory `OutB`) take the call through `At2.callS`; this module gives what that asks of the runtime:

- `offs_of_pre`: the bytes the block's start keeps off the runtime (`FillBlockPre`): the stack below the frame
  with the return slot, the frame region, `TABLES`' 56 bytes;
- `scratch_outB`: the initializer's stack, entered at the frame's base, is outer memory;
- `scratchRet_below`: the initializer's stack with its return slot is the start's;
- `inLim_t56`: `TABLES`' 56 bytes, a region of the cut, are in the call's ranges when those hold the region;
- `initCall_eff`: the call's effect (`CallEff`), its footprint the runtime's memory, its stack and the unmapped
  bytes, `TABLES` in the call's ranges; the runtime after it (`BlockRtAt`), the direction flag clear and `TABLES`
  built;
- `initPre_of`: the initializer's precondition at the call, from `BlockRtAt` and the start's facts.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel TablesBuilt)
open ProverAsm.Contract.Layout.GPowInit (GPowInitPost)
open ProverAsm.Witness.X64.Tramp (inRange_one)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S frameSize : Nat} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {σ0 : RtState} {lines0 : Nat → BitVec 64 × Nat} {m0 : MachineData}

/-- **The bytes the block's start keeps off the runtime**: the stack below the frame with the return slot, the
frame region (`InFrameB`, from the callees' return slot) and `TABLES`' 56 bytes; the frame region is data
memory. -/
theorem offs_of_pre {bufOff : Nat} {kind : ProverAsm.Model.Witness.Tables.TableKind}
    {FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop} {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {dd : DataMem}
    {t : Nat} (h : FillBlockPre rt S frameSize bufOff kind FrameAt T tbs off y a Fresh dd σ0 lines0 t m0)
    (hS : 8 ≤ S) :
    (∀ p, scratchRet m0 S p → OffRt σ0 T tbs off lines0 p) ∧ (∀ p, T56 p → OffRt σ0 T tbs off lines0 p) ∧
      ∀ p, InFrameB m0 frameSize p → OffRt σ0 T tbs off lines0 p ∧ (m0.dmem.get? p).isSome := by
  obtain ⟨-, -, -, -, hstk, -, -, -, -, hoff, -, hmap, hnw, -⟩ := h
  refine ⟨fun p hp ↦ hoff p (.inr (.inl hp)), fun p hp ↦ hoff p (.inl (.inr (.inr (.inr hp)))), fun p hp ↦ ?_⟩
  obtain ⟨hS0, hS1, hmapS⟩ := hstk
  unfold NoWrap at hnw
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat (x := rspOf m0) hS0
  unfold InFrameB at hp
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hfb]; omega), hfb] at hp
  by_cases hlo : p.toNat < (rspOf m0).toNat
  · have hr : scratchRet m0 S p := by
      unfold scratchRet
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsub]; omega), hsub]
      omega
    refine ⟨hoff p (.inr (.inl hr)), ?_⟩
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (by unfold NoWrap; rw [hsub]; omega) hr
    exact hmapS i hi
  · have hr : InRange (rspOf m0) frameSize p := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      omega
    refine ⟨hoff p (.inr (.inr hr)), ?_⟩
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (by unfold NoWrap; omega) hr
    exact hmap i hi

omit [Kraken.Labels] in
/-- **The initializer's stack is below the frame region**: entered at the frame's base (the callees' return
slot) with `Sc + 8 ≤ S` bytes of stack, its `Sc` bytes are among the `S` below RSP and no frame byte. -/
theorem scratch_below {Sc : Nat} {d1 : MachineData} (hrsp : rspOf d1 = Fragment.fragBase m0) (hSc : Sc + 8 ≤ S)
    (hS : S ≤ (rspOf m0).toNat) (hnw : NoWrap (rspOf m0) frameSize) {p : BitVec 64} (h : scratch d1 Sc p) :
    scratch m0 S p ∧ ¬ InFrameB m0 frameSize p := by
  unfold NoWrap at hnw
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat (x := rspOf m0) hS
  have hsub1 : (rspOf d1 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 8 - Sc := by
    rw [Fragment.sub_toNat (by rw [hrsp, hfb]; omega), hrsp, hfb]
  unfold scratch at h
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsub1]; omega), hsub1] at h
  refine ⟨?_, fun hf ↦ ?_⟩
  · unfold scratch
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsub]; omega), hsub]
    omega
  · unfold InFrameB at hf
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hfb]; omega), hfb] at hf
    omega

/-- **The initializer's stack is outer memory.** -/
theorem scratch_outB {Sc : Nat} {d1 : MachineData} (hrsp : rspOf d1 = Fragment.fragBase m0) (hSc : Sc + 8 ≤ S)
    (hS : S ≤ (rspOf m0).toNat) (hnw : NoWrap (rspOf m0) frameSize) {p : BitVec 64} (h : scratch d1 Sc p) :
    OutB S frameSize σ0 T lines0 m0 p :=
  have h' := scratch_below hrsp hSc hS hnw h
  ⟨.inl h'.1, h'.2⟩

omit [Kraken.Labels] in
/-- **The initializer's stack with its return slot is the block's**: among the `S` bytes below RSP and the
return slot at the start. -/
theorem scratchRet_below {Sc : Nat} {d1 : MachineData} (hrsp : rspOf d1 = Fragment.fragBase m0) (hSc : Sc + 8 ≤ S)
    (hstk : StackOk m0 S) {p : BitVec 64} (h : scratchRet d1 Sc p) : scratchRet m0 S p := by
  obtain ⟨hS0, hS1, -⟩ := hstk
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat (x := rspOf m0) hS0
  have hsub1 : (rspOf d1 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 8 - Sc := by
    rw [Fragment.sub_toNat (by rw [hrsp, hfb]; omega), hrsp, hfb]
  unfold scratchRet at h ⊢
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsub1]; omega), hsub1] at h
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsub]; omega), hsub]
  omega

/-- **`TABLES`' 56 bytes are in the call's ranges** when the cut's region `r` is `TABLES` and the ranges hold
it whole. -/
theorem inLim_t56 {E : Env} {r : Nat} (hr : E.regions[r]? = some (addrOf gPowTablesLabel, 56))
    (hnw : NoWrap (addrOf gPowTablesLabel) 56) {clim : List (Nat × Nat × Nat)} (hc : (r, 0, 56) ∈ clim)
    {p : BitVec 64} (hp : T56 p) : InLim E clim p := by
  unfold NoWrap at hnw
  have hp' : InRange (addrOf gPowTablesLabel) 56 p := hp
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw] at hp'
  exact ⟨(r, 0, 56), hc, _, _, hr, by simp only; omega, hp'.2⟩

end

section
variable [Host] {rt : Runtime} {S frameSize Sc : Nat} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {σ0 σ : RtState} {lines0 : Nat → BitVec 64 × Nat} {m0 : MachineData} {k : Nat}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g g' : Nat → BitVec 64} {st : MachineState} {d1 d2 : MachineData} {p : Nat} {clim : List (Nat × Nat × Nat)}

/-- **`TABLES`' initializer called from a cut** `A` (with no born region) at the leaf state `d1`, entered at the
frame's base with `Sc + 8 ≤ S` bytes of stack, `TABLES` unbuilt and its 56 bytes in the call's ranges `clim`: the
call's effect, its footprint the runtime's memory, its stack and the unmapped bytes; the runtime after it, the
direction flag clear and `TABLES`' `Once` word `0`. -/
theorem initCall_eff (hA : At2 k m0 8 (OutB S frameSize σ0 T lines0 m0) H A P g st)
    (hk1 : Kept st.data.dmem d1.dmem) (hborn : A.born = [])
    (hrt : BlockRtAt rt T tbs off σ0 lines0 m0.dmem σ d1.dmem)
    (hstkOff : ∀ p, scratchRet m0 S p → OffRt σ0 T tbs off lines0 p)
    (hTOff : ∀ p, T56 p → OffRt σ0 T tbs off lines0 p)
    (hfrOff : ∀ p, InFrameB m0 frameSize p → OffRt σ0 T tbs off lines0 p ∧ (m0.dmem.get? p).isSome)
    (hrsp : rspOf d1 = Fragment.fragBase m0) (hSc : Sc + 8 ≤ S) (hS : S ≤ (rspOf m0).toNat)
    (hnw : NoWrap (rspOf m0) frameSize)
    (hT : ∀ p, T56 p → InLim (A.envAt k g st.data) clim p)
    (hun : ¬ TablesBuilt d1.dmem) (hpost : GPowInitPost rt Sc σ d1 d2) :
    ∃ σ', CallEff (A.envAt k g st.data) (OutB S frameSize σ0 T lines0 m0) m0 B g' p clim
        (fun a ↦ σ.own a ∨ scratch d1 Sc a ∨ (d1.dmem.get? a).isNone) d1 d2 ∧
      BlockRtAt rt T tbs off σ0 lines0 m0.dmem σ' d2.dmem ∧ d2.df = false ∧
      WordAt d2.dmem (addrOf gPowTablesLabel + 48#64) 4 0 := by
  obtain ⟨σ', hdf, hrp, hkl, hnew, htab, hw, hhk⟩ := hpost
  have hk0 : Kept m0.dmem d1.dmem := hA.kept.trans hk1
  -- a byte the runtime owns at the call is outer memory, never a frame byte
  have hown : ∀ a, σ.own a → OutB S frameSize σ0 T lines0 m0 a := fun a ho ↦ by
    refine ⟨.inr (.inl (hrt.own a ho)), fun hf ↦ ?_⟩
    have hof := hfrOff a hf
    exact (hrt.offRt hof.1 hof.2).1 ho
  have hscr : ∀ a, scratch d1 Sc a → scratchRet m0 S a := fun a h ↦ by
    have := (scratch_below hrsp hSc hS hnw h).1
    unfold scratch at this
    unfold scratchRet
    exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)
  refine ⟨σ', CallEff.of_rtpost_in hrp hk0 (fun a h ↦ .inl (hown a h))
      (fun a h ↦ .inl (scratch_outB hrsp hSc hS hnw h)) hT
      (fun r b n hr i hi ↦ hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h ↦ ?_),
    hrt.init hk0 hun hrp hkl htab hhk hnew
      (fun i hi q hq hs ↦ (hstkOff q (hscr q hs)).2.2 i hi (.inl hq))
      (fun i hi q hq ↦ (hTOff q hq).2.2 i hi), hdf, hw⟩
  have hout := hA.outer r b n hr (by rw [hborn]; exact List.not_mem_nil) i hi
  rcases h with h | h
  · exact hout (hown _ h)
  · exact hout (scratch_outB hrsp hSc hS hnw h)


omit [Host] in
/-- **`TABLES`' initializer's precondition at a call from the block**, entered at the frame's base with
`Sc + 8 ≤ S` bytes of stack: the runtime's (from `BlockRtAt` and the start's stack, off the runtime), the
alignment (RSP 16-aligned at the start), `TABLES` in place and off the stack and the GOT slots (its bytes off the
runtime at the start and off the start's stack), given the vtable (its last word off the start's stack) and `clmul`'s
tables at the call, apart from `TABLES` and off the runtime at the start. -/
theorem initPre_of [Kraken.Labels] (hrt : BlockRtAt rt T tbs off σ0 lines0 m0.dmem σ d1.dmem)
    (hk0 : Kept m0.dmem d1.dmem) (hstk : StackOk m0 S)
    (hstkOff : ∀ p, scratchRet m0 S p → OffRt σ0 T tbs off lines0 p)
    (hTOff : ∀ p, T56 p → OffRt σ0 T tbs off lines0 p) (hTstk : ∀ p, T56 p → ¬ scratchRet m0 S p)
    (hrsp : rspOf d1 = Fragment.fragBase m0) (hSc : Sc + 8 ≤ S) (hal : (rspOf m0).toNat % 16 = 0)
    (hdf : d1.df = false) (hvt : ProverAsm.Statement.Build.X64.GPowInitVtableAt d1.dmem)
    (hvnw : NoWrap (addrOf ProverAsm.Statement.Build.X64.gPowInitVtableLabel + 32#64) 8)
    (hvstk : ∀ p, InRange (addrOf ProverAsm.Statement.Build.X64.gPowInitVtableLabel + 32#64) 8 p →
      ¬ scratchRet m0 S p)
    (htabs : ProverAsm.Statement.TablesAt d1 Sc ProverAsm.Statement.Bus.clmulRodata)
    (hcOff : ∀ t ∈ ProverAsm.Statement.Bus.clmulRodata, ∀ i < t.2.length,
      OffRt σ0 T tbs off lines0 (ProverAsm.Statement.Commit.off (Kraken.label! t.1).toBitVec i) ∧
        (m0.dmem.get? (ProverAsm.Statement.Commit.off (Kraken.label! t.1).toBitVec i)).isSome)
    (htap : RegionsApart [(addrOf gPowTablesLabel, 56)] (ProverAsm.Statement.tableRegions ProverAsm.Statement.Bus.clmulRodata)) :
    ProverAsm.Contract.Layout.GPowInit.GPowInitPre rt Sc σ d1 := by
  have hstk0 := hstk
  obtain ⟨hS0, hS1, hmapS⟩ := hstk
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat (x := rspOf m0) hS0
  have hsub1 : (rspOf d1 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 8 - Sc := by
    rw [Fragment.sub_toNat (by rw [hrsp, hfb]; omega), hrsp, hfb]
  have hr1 : (rspOf d1).toNat = (rspOf m0).toNat - 8 := by rw [hrsp, hfb]
  -- a byte of the call's stack is a mapped byte of the start's, off the runtime
  have hret : ∀ p, scratchRet d1 Sc p → scratchRet m0 S p := fun p h ↦ scratchRet_below hrsp hSc hstk0 h
  have hmap0 : ∀ p, scratchRet m0 S p → (m0.dmem.get? p).isSome := fun p h ↦ by
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (by unfold NoWrap; rw [hsub]; omega) h
    exact hmapS i hi
  have hown : ∀ p, scratchRet d1 Sc p → ¬ σ.own p := fun p h ↦
    (hrt.offRt (hstkOff p (hret p h)) (hmap0 p (hret p h))).1
  refine ⟨⟨⟨by omega, by omega, fun i hi ↦ ?_⟩, hrt.rtAt.1, hrt.rtAt.2.1, hown, hrt.rtAt.2.2,
    fun l hl i hi h ↦ (hstkOff _ (hret _ h)).2.1 l hl i hi (inRange_one.mpr rfl)⟩, hdf, by omega, hrt.tables,
    ⟨hrt.tables.2.2.1, ?_⟩, fun l hl i hi h ↦ ?_, hvt, ⟨hvnw, ?_⟩, htabs, htap,
    fun t ht i hi ↦ (hrt.offRt (hcOff t ht i hi).1 (hcOff t ht i hi).2).1⟩
  · have hin : scratchRet d1 Sc (rspOf d1 - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i) := by
      unfold scratchRet
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsub1]; omega), hsub1,
        toNat_add_ofNat _ _ (by rw [hsub1]; omega), hsub1]
      omega
    exact hk0 _ (hmap0 _ (hret _ hin))
  · refine Fragment.apart_of_disjoint (by decide) (by omega) hrt.tables.2.2.1
      (by unfold NoWrap; rw [hsub1]; omega) fun p hT hs ↦ hTstk p hT (hret p hs)
  · exact (hTOff _ h).2.1 l hl i hi (inRange_one.mpr rfl)
  · refine Fragment.apart_of_disjoint (by decide) (by omega) hvnw
      (by unfold NoWrap; rw [hsub1]; omega) fun p hv hs ↦ hvstk p hv (hret p hs)

end

end

end ProverAsm.Layout.FillJob.Block
