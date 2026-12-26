module

public import ProverX64V3Clmul.Mle.PackedEq.Contract
public import ProverX64V3Clmul.Mle.FillTab.There
public import ProverX64V3Clmul.Mle.FillTab.Bridge
public import ProverX64V3Clmul.Mle.MleEval.Pre
import ProverAsm.Heavy

/-!
# A call of `packed_eq` from a caller's frame (x86-64)

`mle_eval` and `mle_eval_par` call `packed_eq` on the point's first coordinates, with the result's
`Vec` in their own frame. `CallAt m0 m S0 S Fr`: the call's state `m` (at `packed_eq`'s entry, the
return address pushed) is the caller's entry `m0` with `Fr` bytes of frame below `m0`'s RSP written
(the pushes, the locals and the call's return slot), RSP their base, and `S` bytes of stack left to
the callee out of the caller's `S0`. `pre_of_call` gives `packed_eq`'s precondition (`PackedEqPre`)
at the call from the caller's: its runtime (`RtPre`), its dispatch's shared memory (`DispAt`) off
its stack, and the point's and the constants' areas (`Area`) at its entry; the result's 24 bytes at
`o` in the frame.
-/

namespace ProverX64V3Clmul.Mle.PackedEq

open NativeRustcX64 LeanVM.Parameters ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area AreaRo stackFor DispParts mleDisp vtLabel)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Mle.EqEval (EsAt spillWord)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)

@[expose] public section

/-! ## The call's state -/

/-- **A call from a caller's frame**: the call's state `m` is the caller's entry `m0` with the `Fr`
bytes below `m0`'s RSP written, RSP their base, and `S` bytes of stack below it within `m0`'s `S0`. -/
structure CallAt (m0 m : MachineData) (S0 S Fr : Nat) : Prop where
  hS : S + Fr ≤ S0
  hFr : 8 ≤ Fr
  rsp : rspOf m = rspOf m0 - BitVec.ofNat 64 Fr
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (InRange (rspOf m0 - BitVec.ofNat 64 Fr) Fr)

end

public section
variable {m0 m : MachineData} {S0 S Fr : Nat}

theorem scratchRet_toNat_iff (hst : StackOk m0 S0) {q : BitVec 64} :
    scratchRet m0 S0 q ↔ (rspOf m0).toNat - S0 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 := by
  have h1 := hst.1
  have h2 := hst.2.1
  have hb : (rspOf m0 - BitVec.ofNat 64 S0).toNat = (rspOf m0).toNat - S0 := EqTabSer.toNat_sub_of h1
  unfold scratchRet
  rw [inRange_iff (by rw [hb]; omega), hb]
  omega

theorem CallAt.rsp_toNat (hc : CallAt m0 m S0 S Fr) (hst : StackOk m0 S0) :
    (rspOf m).toNat = (rspOf m0).toNat - Fr := by
  rw [hc.rsp]
  exact EqTabSer.toNat_sub_of (by have := hst.1; have := hc.hS; omega)

theorem CallAt.stack_iff (hc : CallAt m0 m S0 S Fr) (hst : StackOk m0 S0) {q : BitVec 64} :
    scratchRet m S q ↔ (rspOf m0).toNat - Fr - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - Fr + 8 := by
  have h1 := hst.1
  have h2 := hst.2.1
  have hS := hc.hS
  have hr := hc.rsp_toNat hst
  have hb : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := EqTabSer.toNat_sub_of (by omega)
  unfold scratchRet
  rw [inRange_iff (by rw [hb]; omega), hb, hr]
  omega

/-- The callee's stack is the caller's. -/
theorem CallAt.inStack (hc : CallAt m0 m S0 S Fr) (hst : StackOk m0 S0) {q : BitVec 64}
    (h : scratchRet m S q) : scratchRet m0 S0 q := by
  rw [hc.stack_iff hst] at h
  rw [scratchRet_toNat_iff hst]
  have := hc.hS
  have := hc.hFr
  omega

/-- The frame is the caller's stack. -/
theorem CallAt.frame (hc : CallAt m0 m S0 S Fr) (hst : StackOk m0 S0) {q : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 Fr) Fr q) : scratchRet m0 S0 q := by
  have h1 := hst.1
  have h2 := hst.2.1
  have hS := hc.hS
  have hb : (rspOf m0 - BitVec.ofNat 64 Fr).toNat = (rspOf m0).toNat - Fr :=
    EqTabSer.toNat_sub_of (by omega)
  rw [inRange_iff (by rw [hb]; omega), hb] at h
  rw [scratchRet_toNat_iff hst]
  omega

/-- Off the caller's stack, the call's memory is the caller's. -/
theorem CallAt.agree (hc : CallAt m0 m S0 S Fr) (hst : StackOk m0 S0) {q : BitVec 64}
    (h : ¬ scratchRet m0 S0 q) : m.dmem.get? q = m0.dmem.get? q :=
  hc.same q fun hf ↦ h (hc.frame hst hf)

/-- **The runtime's precondition at the call.** -/
theorem CallAt.rtPre [Kraken.Labels] {rt : Runtime} {σ : RtState} (hc : CallAt m0 m S0 S Fr)
    (hrt : RtPre rt S0 σ m0) : RtPre rt S σ m := by
  obtain ⟨hst, hinv, hla, hno, hgot, hgoff⟩ := hrt
  have h1 := hst.1
  have h2 := hst.2.1
  have hS := hc.hS
  have hFr := hc.hFr
  have hr := hc.rsp_toNat hst
  have hb0 : (rspOf m0 - BitVec.ofNat 64 S0).toNat = (rspOf m0).toNat - S0 := EqTabSer.toNat_sub_of h1
  have hb : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := EqTabSer.toNat_sub_of (by omega)
  have hag : ∀ p, ¬ scratchRet m0 S0 p → m.dmem.get? p = m0.dmem.get? p := fun p h ↦ hc.agree ⟨h1, h2, hst.2.2⟩ h
  refine ⟨⟨by omega, by omega, EqTabSer.Mapped.of_kept (EqTabSer.Mapped.sub hst.2.2 (by rw [hb0, hb]; omega)
      (by rw [hb0, hb]; omega) (by rw [hb0]; omega)) hc.kept⟩,
    rt.inv_frame σ _ _ hinv fun p ho ↦ hag p fun hs ↦ hno p hs ho, LiveApart.of_kept hla hc.kept,
    fun p hp ↦ hno p (hc.inStack hst hp),
    GotSlots.of_sameOutside hgot hc.same fun l hl i hi hf ↦ hgoff l hl i hi (hc.frame hst hf),
    fun l hl i hi hs ↦ hgoff l hl i hi (hc.inStack hst hs)⟩

variable [Kraken.Labels] {σ : RtState} {X : Disp} {lines : Nat → BitVec 64 × Nat}

/-- The dispatch's shared bytes at the call are the caller's, when they are off its stack. -/
theorem CallAt.shared_iff (hc : CallAt m0 m S0 S Fr) (hst : StackOk m0 S0)
    (hsh : ∀ q, scratchRet m0 S0 q → ¬ X.Shared lines m0.dmem q) (q : BitVec 64) :
    X.Shared lines m.dmem q ↔ X.Shared lines m0.dmem q :=
  Disp.shared_congr (fun hT p hp ↦ hc.agree hst fun hs ↦ hsh p hs (Disp.shared_of_array hT hp)) q

/-- **An area of the caller's is an area of the call's.** -/
theorem CallAt.area (hc : CallAt m0 m S0 S Fr) (hst : StackOk m0 S0)
    (hsh : ∀ q, scratchRet m0 S0 q → ¬ X.Shared lines m0.dmem q) {a : BitVec 64} {n : Nat}
    (ha : Area S0 σ X lines m0 a n) : Area S σ X lines m a n :=
  ⟨EqTabSer.Mapped.of_kept ha.1 hc.kept, ha.2.1, fun i hi hs ↦ ha.2.2.1 i hi (hc.inStack hst hs), ha.2.2.2.1,
    fun i hi ↦ ⟨(ha.2.2.2.2 i hi).1, fun h ↦ (ha.2.2.2.2 i hi).2 ((hc.shared_iff hst hsh _).mp h)⟩⟩

/-- `W` reads only the workers' array, the caller's at the call. -/
theorem CallAt.W_iff (hc : CallAt m0 m S0 S Fr) (hst : StackOk m0 S0)
    (hsh : ∀ q, scratchRet m0 S0 q → ¬ X.Shared lines m0.dmem q) (q : BitVec 64) :
    X.W lines m.dmem q ↔ X.W lines m0.dmem q :=
  Disp.W_congr (fun hT p hp ↦ hc.agree hst fun hs ↦ hsh p hs (Disp.shared_of_array hT hp)) q

/-- **A read-only area of the caller's is one of the call's.** -/
theorem CallAt.areaRo (hc : CallAt m0 m S0 S Fr) (hst : StackOk m0 S0)
    (hsh : ∀ q, scratchRet m0 S0 q → ¬ X.Shared lines m0.dmem q) {a : BitVec 64} {n : Nat}
    (ha : AreaRo S0 σ X lines m0 a n) : AreaRo S σ X lines m a n :=
  ⟨EqTabSer.Mapped.of_kept ha.1 hc.kept, ha.2.1, fun i hi hs ↦ ha.2.2.1 i hi (hc.inStack hst hs), ha.2.2.2.1,
    fun i hi ↦ ⟨(ha.2.2.2.2 i hi).1, fun h ↦ (ha.2.2.2.2 i hi).2 ((hc.W_iff hst hsh _).mp h)⟩⟩

/-- A word of a read-only area is the caller's at the call. -/
theorem CallAt.wordAtRo (hc : CallAt m0 m S0 S Fr) (hst : StackOk m0 S0) {a : BitVec 64} {n v : Nat}
    (ha : AreaRo S0 σ X lines m0 a n) (hw : WordAt m0.dmem a n v) : WordAt m.dmem a n v :=
  hw.of_agree fun i hi ↦ hc.agree hst (ha.2.2.1 i hi)

/-- A word of an area is the caller's at the call. -/
theorem CallAt.wordAt (hc : CallAt m0 m S0 S Fr) (hst : StackOk m0 S0) {a : BitVec 64} {n v : Nat}
    (ha : Area S0 σ X lines m0 a n) (hw : WordAt m0.dmem a n v) : WordAt m.dmem a n v :=
  hw.of_agree fun i hi ↦ hc.agree hst (ha.2.2.1 i hi)

/-- **`DispAt` at the call**, its shared bytes off the caller's stack. -/
theorem CallAt.dispAt (hc : CallAt m0 m S0 S Fr) (hst : StackOk m0 S0) (hd : DispAt X σ lines m0.dmem)
    (hsh : ∀ q, scratchRet m0 S0 q → ¬ X.Shared lines m0.dmem q) : DispAt X σ lines m.dmem :=
  hd.of_kept hc.kept fun q hq ↦ hc.agree hst fun hs ↦ hsh q hs hq

/-- **An area in the frame**: the `n` bytes at offset `o` of the frame, above the call's return
slot. -/
theorem CallAt.frameArea {rt : Runtime} (hc : CallAt m0 m S0 S Fr) (hrt : RtPre rt S0 σ m0)
    (hsh : ∀ q, scratchRet m0 S0 q → ¬ X.Shared lines m0.dmem q) {o n : Nat} (ho : 8 ≤ o)
    (hon : o + n ≤ Fr) :
    Area S σ X lines m (rspOf m0 - BitVec.ofNat 64 Fr + BitVec.ofNat 64 o) n := by
  obtain ⟨hst, -, -, hno, -, hgoff⟩ := hrt
  have h1 := hst.1
  have h2 := hst.2.1
  have hS := hc.hS
  have hbF : (rspOf m0 - BitVec.ofNat 64 Fr).toNat = (rspOf m0).toNat - Fr := EqTabSer.toNat_sub_of (by omega)
  have hb0 : (rspOf m0 - BitVec.ofNat 64 S0).toNat = (rspOf m0).toNat - S0 := EqTabSer.toNat_sub_of h1
  set a := rspOf m0 - BitVec.ofNat 64 Fr + BitVec.ofNat 64 o with ha
  have haN : a.toNat = (rspOf m0).toNat - Fr + o := by rw [ha, EqTabSer.toNat_add (by omega), hbF]
  have hbyte : ∀ i < n, (a + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - Fr + o + i := fun i hi ↦ by
    rw [EqTabSer.toNat_add (by omega), haN]
  have hin : ∀ i < n, scratchRet m0 S0 (a + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [scratchRet_toNat_iff hst, hbyte i hi]
    omega
  have hinS : ∀ q, InRange a n q → scratchRet m0 S0 q := fun q hq ↦ by
    rw [inRange_iff (by rw [haN]; omega), haN] at hq
    rw [scratchRet_toNat_iff hst]
    omega
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [haN]; omega, fun i hi hs ↦ ?_, fun l hl i hi hq ↦
    hgoff l hl i hi (hinS _ hq), fun i hi ↦ ⟨hno _ (hin i hi), fun h ↦ hsh _ (hin i hi)
      ((hc.shared_iff hst hsh _).mp h)⟩⟩
  · have := hst.2.2 ((rspOf m0).toNat - Fr + o + i - ((rspOf m0).toNat - S0)) (by omega)
    refine hc.kept _ ?_
    rwa [EqTabSer.addr_eq (a := rspOf m0 - BitVec.ofNat 64 S0) (b := a) (i := _) (j := i)
      (by rw [hb0, haN]; omega) (by rw [hb0]; omega) (by rw [haN]; omega)] at this
  · rw [hc.stack_iff hst, hbyte i hi] at hs
    omega

/-- **`packed_eq`'s precondition at a call from a caller's frame**: its runtime, its dispatch's shared
memory off its stack, the point's area and the constants' at its entry, with the `Vec`'s 24 bytes at
offset `o` of the frame and the dispatch's own writes as `D`. -/
theorem pre_of_call {rt : Runtime} {Sc : Nat} {r : List E} {o : Nat} (hc : CallAt m0 m S0 S Fr)
    (hrt : RtPre rt S0 σ m0) (hd : DispAt X σ lines m0.dmem)
    (hsh : ∀ q, scratchRet m0 S0 q → ¬ X.Shared lines m0.dmem q) (hth : 2 ≤ X.T → X.There σ lines m0.dmem) (hdf : m.df = false)
    (hrsp16 : (rspOf m).toNat % 16 = 8) (hS : EqTab.frameSize + stackFor r.length Sc ≤ S)
    (hSc : 160 ≤ Sc) (hlen : r.length < 59) (hrdx : reg m .rdx = BitVec.ofNat 64 r.length)
    (hrAt : EsAt m.dmem (reg m .rsi) r) (hrA : Area S0 σ X lines m0 (reg m .rsi) (24 * r.length))
    (hout : reg m .rdi = rspOf m0 - BitVec.ofNat 64 Fr + BitVec.ofNat 64 o) (ho : 8 ≤ o)
    (ho' : o + 24 ≤ Fr)
    (hone : WordAt m0.dmem (addrOf oneConst) 16 1) (honeA : AreaRo S0 σ X lines m0 (addrOf oneConst) 16)
    (hs32 : WordAt m0.dmem (addrOf spill32) 32 spill32Word) (hs32Al : (addrOf spill32).toNat % 32 = 0)
    (hs32A : AreaRo S0 σ X lines m0 (addrOf spill32) 32)
    (hs16 : WordAt m0.dmem (addrOf spill16) 16 spillWord) (hs16Al : (addrOf spill16).toNat % 16 = 0)
    (hs16A : AreaRo S0 σ X lines m0 (addrOf spill16) 16) :
    PackedEqPre rt S Sc σ X lines (X.W lines m.dmem) r m := by
  have hst := hrt.1
  have hout' : Area S σ X lines m (reg m .rdi) 24 := by rw [hout]; exact hc.frameArea hrt hsh ho ho'
  -- The point's bytes are off the caller's stack, the `Vec`'s on it.
  have hap : Apart (reg m .rdi) 24 (reg m .rsi) (24 * r.length) ∨ r.length = 0 := by
    by_cases h0 : r.length = 0
    · exact .inr h0
    refine .inl (EqTabSer.apart_of_out (by decide) (by omega) hout'.2.1 fun j hj hin ↦ hrA.2.2.1 j hj ?_)
    have h1 := hst.1
    have h2 := hst.2.1
    have hS := hc.hS
    have hbF : (rspOf m0 - BitVec.ofNat 64 Fr).toNat = (rspOf m0).toNat - Fr :=
      EqTabSer.toNat_sub_of (by omega)
    have haN : (reg m .rdi).toNat = (rspOf m0).toNat - Fr + o := by
      rw [hout, EqTabSer.toNat_add (by omega), hbF]
    have hnw := hout'.2.1
    unfold NoWrap at hnw
    rw [inRange_iff hnw, haN] at hin
    rw [scratchRet_toNat_iff hst]
    omega
  exact {
    rt := hc.rtPre hrt
    df := hdf
    rsp16 := hrsp16
    hS := hS
    hSc := hSc
    len := hlen
    rdx := hrdx
    rAt := hrAt
    rA := hc.area hst hsh hrA
    out := hout'
    apOut := hap
    one := hc.wordAtRo hst honeA hone
    oneA := hc.areaRo hst hsh honeA
    s32 := hc.wordAtRo hst hs32A hs32
    s32Al := hs32Al
    s32A := hc.areaRo hst hsh hs32A
    s16 := hc.wordAtRo hst hs16A hs16
    s16Al := hs16Al
    s16A := hc.areaRo hst hsh hs16A
    disp := hc.dispAt hst hd hsh
    stack := fun q hq h ↦ hsh q (hc.inStack hst hq) ((hc.shared_iff hst hsh q).mp h)
    there := fun hT ↦ by
      have hag : ∀ q, X.Shared lines m0.dmem q → m.dmem.get? q = m0.dmem.get? q := fun q hq ↦ hc.agree hst fun hs ↦ hsh q hs hq
      exact (hth hT).next ((hth hT).entryOk hrt hd hsh (hd.vtOk hsh)) hT (hd.since_write hT hc.kept hag) (hc.dispAt hst hd hsh) (fun _ hb _ _ ↦ hb)
        fun q hq ↦ hag q (Disp.shared_of_ro hT hq)
    dW := fun _ h ↦ h }

/-! ## `fill_eq_doubling`'s constants from the caller's tables -/

omit [Kraken.Labels] in
theorem ne_of_apart {x y : BitVec 64 × Nat} (h : Apart x.1 x.2 y.1 y.2) (hx : 0 < x.2) : x ≠ y := by
  rintro rfl
  unfold Apart at h
  omega

theorem oneMem : (addrOf oneConst, 24) ∈ tableRegions oodTables :=
  List.mem_map.mpr ⟨(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51",
    LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0), by simp [oodTables], by
    simp [oneConst, addrOf, LeanVM.Protocol.KeccakHash.wordBytes]⟩

theorem spill32Mem : (addrOf spill32, 32) ∈ tableRegions oodTables :=
  List.mem_map.mpr ⟨(".LCPI758_0", layersShuffleBytes), by simp [oodTables], by
    simp [spill32, addrOf, layersShuffleBytes, reduceShuffleBytes]⟩

theorem spill16Mem : (addrOf spill16, 16) ∈ tableRegions oodTables :=
  List.mem_map.mpr ⟨(".LCPI758_1", reduceShuffleBytes), by simp [oodTables], by
    simp [spill16, addrOf, reduceShuffleBytes]⟩

omit [Kraken.Labels] in
theorem one_bytes : ∀ i (h : i < 16),
    (LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0)[i]'(by
      simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega) = UInt8.ofNat (1 / 256 ^ i) := by
  decide

/-- **`fill_eq_doubling`'s constants under `packed_eq`**, from the caller's tables `oodTables`, in its `ts`: their
values, alignments and read-only areas. `.LCPI758_0` (`spill32`) is one object with `.LCPI759_0`, the
trampoline's constant, in the linked prover, so the constants are only `AreaRo`. -/
theorem consts_of_parts {rt : Runtime} {S0 : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {A ts ro : List (BitVec 64 × Nat)} {m0 : MachineData}
    (h : DispParts rt S0 σ T pool wp cell sc A ts ro m0) (hts : ∀ t ∈ tableRegions oodTables, t ∈ ts)
    (ht : TablesAt m0 S0 oodTables) :
    WordAt m0.dmem (addrOf oneConst) 16 1 ∧
      AreaRo S0 σ (mleDisp T pool wp cell sc σ.thr) sc.lines m0 (addrOf oneConst) 16 ∧
      WordAt m0.dmem (addrOf spill32) 32 spill32Word ∧ (addrOf spill32).toNat % 32 = 0 ∧
      AreaRo S0 σ (mleDisp T pool wp cell sc σ.thr) sc.lines m0 (addrOf spill32) 32 ∧
      WordAt m0.dmem (addrOf spill16) 16 spillWord ∧ (addrOf spill16).toNat % 16 = 0 ∧
      AreaRo S0 σ (mleDisp T pool wp cell sc σ.thr) sc.lines m0 (addrOf spill16) 16 := by
  have hT1 := ht _ (show (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51",
    LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0) ∈ oodTables by simp [oodTables])
  have hT32 := ht _ (show (".LCPI758_0", layersShuffleBytes) ∈ oodTables by simp [oodTables])
  have hT16 := ht _ (show (".LCPI758_1", reduceShuffleBytes) ∈ oodTables by simp [oodTables])
  have hw32 := MleEval.tableWord ht (show (".LCPI758_0", layersShuffleBytes) ∈ oodTables by simp [oodTables])
  have hw16 := MleEval.tableWord ht (show (".LCPI758_1", reduceShuffleBytes) ∈ oodTables by simp [oodTables])
  rw [MleEval.bytesVal_layers] at hw32
  rw [MleEval.bytesVal_spill16] at hw16
  have hl32 : layersShuffleBytes.length = 32 := by decide
  have hl16 : reduceShuffleBytes.length = 16 := by decide
  rw [hl32] at hw32
  rw [hl16] at hw16
  refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_,
    h.areaRo (hts _ oneMem) (by simp) fun i hi ↦ hT1.2.1 i (by simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega),
    hw32.1, by have := hw32.2.1; rwa [show tableAlign ".LCPI758_0" = 32 by decide] at this,
    h.areaRo (hts _ spill32Mem) le_rfl fun i hi ↦ hT32.2.1 i (by rw [hl32]; exact hi),
    hw16.1, by have := hw16.2.1; rwa [show tableAlign ".LCPI758_1" = 16 by decide] at this,
    h.areaRo (hts _ spill16Mem) le_rfl fun i hi ↦ hT16.2.1 i (by rw [hl16]; exact hi)⟩
  rw [show addrOf oneConst = (Kraken.label! ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51").toBitVec from rfl,
    hT1.1.1 i (by simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega), one_bytes i hi]

/-- **An argument's region is an area**: a region of the caller's `rs` before `IN_TASK`'s byte, its first `n` bytes
mapped. -/
theorem area_of_arg {rt : Runtime} {S0 : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {A ts ro : List (BitVec 64 × Nat)} {m0 : MachineData}
    (h : DispParts rt S0 σ T pool wp cell sc (A ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) ts ro m0)
    {r : BitVec 64 × Nat} (hr : r ∈ A) (hpos : 0 < r.2) {n : Nat}
    (hn : n ≤ r.2) (hm : Mapped m0.dmem r.1 n) :
    Area S0 σ (mleDisp T pool wp cell sc σ.thr) sc.lines m0 r.1 n :=
  h.area (List.mem_append_left _ hr)
    (ne_of_apart ((List.pairwise_append.mp h.regions.1.2).2.2 r hr _ (List.mem_singleton_self _)) hpos) hn hm

end

#guard_axioms ProverX64V3Clmul.Mle.PackedEq.pre_of_call
#guard_axioms ProverX64V3Clmul.Mle.PackedEq.consts_of_parts

end ProverX64V3Clmul.Mle.PackedEq
