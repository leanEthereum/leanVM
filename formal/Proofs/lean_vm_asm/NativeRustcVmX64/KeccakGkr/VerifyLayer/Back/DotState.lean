module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.Plain

/-! Read-only state across the lane dot-product loop. The comparison uses the three
spilled limbs of the claim and the three accumulators left by the loop. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm (EWAt EWsAt WordAt)

@[expose] public section

abbrev sliceAddr (m : MachineData) : BitVec 64 := off (sA m) 161280

structure CheckLive (m : MachineData) (c : KeccakClaimW) (ch : EW) (pt lp t : Array EW)
    (v : EW) (d : DataMem) : Prop where
  back : BackLive m c ch pt d
  values : EWsAt d (backLoc m 216) t.toList
  tsz : t.size = 3
  lanes : EWsAt d (backLoc m 576) (laneEq lp).toList
  slices : EWsAt d (sliceAddr m) (sliceEq lp).toList
  slicePtr : WordAt d (backLoc m 64) (UInt64.ofBitVec (sliceAddr m))
  v0 : WordAt d (backLoc m 56) v.c0
  v1 : WordAt d (backLoc m 40) v.c1
  v2 : WordAt d (backLoc m 96) v.c2

structure DotDone (m : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW) (ch : EW)
    (pt lp t : Array EW) (v : EW) (s : TState) (d : MachineData) : Prop where
  body : Body m (wFront m) 8 d
  tape : TStateAt d.dmem (tA m) a s
  live : CheckLive m c ch pt lp t v d.dmem
  lsz : lp.size = 11
  acc0 : reg d .r12 = (keccakLocalDot (laneEq lp) (sliceEq lp) c.weights).c0.toBitVec
  acc1 : reg d .r14 = (keccakLocalDot (laneEq lp) (sliceEq lp) c.weights).c1.toBitVec
  acc2 : reg d .r13 = (keccakLocalDot (laneEq lp) (sliceEq lp) c.weights).c2.toBitVec

end

public section

/-- The dot-result and product temporaries are below, between, or outside these two ranges. -/
theorem CheckLive.keep {m : MachineData} {c : KeccakClaimW} {pt lp t : Array EW} {ch v : EW}
    {d d' : DataMem} (h : CheckLive m c ch pt lp t v d)
    (hlo : FrSame m d d' 40 32) (hhi : FrSame m d d' 96 2648)
    (hs : EWsAt d' (sliceAddr m) (sliceEq lp).toList) (hl : (laneEq lp).size = 32) :
    CheckLive m c ch pt lp t v d' := by
  have low {o : Nat} {w : UInt64} (h1 : 40 ≤ o) (h2 : o + 8 ≤ 72)
      (hw : WordAt d (backLoc m o) w) : WordAt d' (backLoc m o) w :=
    (hlo.sub (n' := 8) h1 h2).word hw (by native_decide)
  have high {o : Nat} {w : UInt64} (h1 : 96 ≤ o) (h2 : o + 8 ≤ 2744)
      (hw : WordAt d (backLoc m o) w) : WordAt d' (backLoc m o) w :=
    (hhi.sub (n' := 8) h1 h2).word hw (by native_decide)
  refine ⟨⟨⟨low (by native_decide) (by native_decide) h.back.args.oldWeights,
      high (by native_decide) (by native_decide) h.back.args.tape, high (by native_decide) (by native_decide) h.back.args.scratch,
      high (by native_decide) (by native_decide) h.back.args.claim, high (by native_decide) (by native_decide) h.back.args.weights,
      high (by native_decide) (by native_decide) h.back.args.point, high (by native_decide) (by native_decide) h.back.args.mu⟩,
      (hhi.sub (o' := 2352) (n' := 392) (by native_decide) (by native_decide)).buf h.back.mu,
      (hhi.sub (o' := 288) (n' := 24) (by native_decide) (by native_decide)).ew h.back.kappa,
      (hhi.sub (o' := 1368) (n' := 720) (by native_decide) (by native_decide)).ews h.back.point
        (by simpa using Nat.mul_le_mul_left 24 h.back.cap), h.back.psz, h.back.cap,
      high (by native_decide) (by native_decide) h.back.pointCount⟩,
    (hhi.sub (o' := 216) (n' := 72) (by native_decide) (by native_decide)).ews h.values (by simp [h.tsz]), h.tsz,
    (hhi.sub (o' := 576) (n' := 768) (by native_decide) (by native_decide)).ews h.lanes (by simp [hl]), hs,
    low (by native_decide) (by native_decide) h.slicePtr, low (by native_decide) (by native_decide) h.v0,
    low (by native_decide) (by native_decide) h.v1, high (by native_decide) (by native_decide) h.v2⟩

end

end NativeRustcVmX64.KeccakGkr.VerifyLayer
