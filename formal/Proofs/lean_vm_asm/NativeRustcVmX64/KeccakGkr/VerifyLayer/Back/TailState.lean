module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.TailAreas

/-! Data live from the last weight through installation of the next claim. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript (off TStateAt)
open NativeRustcVm (Region WordAt EWAt EWsAt BufEWAt)

public section

/-- The loops have built the factored weights, and the frame still holds the data from both
sumchecks and the last squeeze. -/
structure TailInput (m : MachineData) (a : Region) (c : KeccakClaimW) (ch : EW)
    (pt lp t : Array EW) (beta : EW) (s : TState) (d : MachineData) : Prop where
  body : Body m (outs m) 8 d
  tape : TStateAt d.dmem (tA m) a s
  chi : EWsAt d.dmem (off (sA m) 76800) (layerWeights lp beta).toList
  chiPtr : WordAt d.dmem (localAddr m 136) (UInt64.ofBitVec (off (sA m) 76800))
  scratch : WordAt d.dmem (localAddr m 112) (UInt64.ofBitVec (sA m))
  claim : WordAt d.dmem (localAddr m 128) (UInt64.ofBitVec (cA m))
  weights : WordAt d.dmem (localAddr m 192) (UInt64.ofBitVec (lA m))
  point : WordAt d.dmem (localAddr m 200) (UInt64.ofBitVec (off (cA m) 416))
  muPtr : WordAt d.dmem (localAddr m 208) (UInt64.ofBitVec (off (cA m) 24))
  pointCount : WordAt d.dmem (localAddr m 120) (UInt64.ofBitVec (BitVec.ofNat 64 pt.size))
  mu : BufEWAt d.dmem (localAddr m 2352) 16 (keccakInstanceWeights ch).toList
  pt : EWsAt d.dmem (localAddr m 1368) pt.toList
  beta : EWAt d.dmem (localAddr m 552) beta
  t0Lo : WordAt d.dmem (localAddr m 184) (t.getD 0 0).c0
  t0Mid : WordAt d.dmem (localAddr m 176) (t.getD 0 0).c1
  t0Hi : WordAt d.dmem (localAddr m 168) (t.getD 0 0).c2
  t1Lo : WordAt d.dmem (localAddr m 160) (t.getD 1 0).c0
  t1Mid : WordAt d.dmem (localAddr m 152) (t.getD 1 0).c1
  t1Hi : WordAt d.dmem (localAddr m 144) (t.getD 1 0).c2
  t2 : EWAt d.dmem (localAddr m 264) (t.getD 2 0)

/-- Once the weights have been transposed, the rest of the tail preserves them and the tape. -/
structure TailOutputs (m : MachineData) (a : Region) (ch : EW) (pt lp t : Array EW)
    (beta : EW) (s : TState) (d : MachineData) : Prop where
  body : Body m (outs m) 8 d
  tape : TStateAt d.dmem (tA m) a s
  weights : NativeRustcVm.KeccakGkr.WeightsAt d.dmem (lA m) (newClaim ch pt lp t beta)

variable [Labels] {a : Region} {s : TState} {c : KeccakClaimW} {m : MachineData}
  {d d' : MachineData}

/-- For writes known to lie in the claim or the stack, the running weight output is invariant. -/
theorem keepTailWeights (h : VerifyLayerPre a s c m) (cx : KeccakClaimW)
    (hw : NativeRustcVm.KeccakGkr.WeightsAt d.dmem (lA m) cx)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hr : ∀ q, R q → InRange (stackBelow m verifyLayerStack) verifyLayerStack q ∨ InRange (cA m) 1144 q) :
    NativeRustcVm.KeccakGkr.WeightsAt d'.dmem (lA m) cx := by
  have g := geo_of h
  have hl := g.lN; have hsc := g.hcsc; have hs' := g.hs; have hss := g.hss
  have hN := g.hN; have htop := g.top
  have hlen : (cx.weights.toList.flatMap NativeRustcVm.ewBytes).length = 38400 := by
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hw.1]; native_decide
  refine ⟨hw.1, fun i hi ↦ (hs _ ?_).trans (hw.2 i hi)⟩
  have hi' : i < 38400 := hlen ▸ hi
  have hwAddr : (off (lA m) i).toNat = (sA m).toNat + (38400 + i) := by
    change (off (off (sA m) 38400) i).toNat = _
    rw [NativeRustcVm.Transcript.off_off]
    exact g.sa (by omega)
  intro hp
  rcases hr _ hp with hh | hh
  · rw [Sym.inRange_iff (by rw [g.sbN, stack_eq]; omega), g.sbN, stack_eq, hwAddr] at hh
    omega
  · rw [Sym.inRange_iff g.hc, hwAddr] at hh
    omega

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
