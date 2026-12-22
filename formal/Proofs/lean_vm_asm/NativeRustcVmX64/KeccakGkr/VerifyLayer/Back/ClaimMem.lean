module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.ClaimValue
public import NativeRustcVm.Layout.RepLemmas

/-! Geometry and framing for the final writes to the running claim. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript (off)
open NativeRustcVm (Region)

public section

variable [Host] {a : Region} {s s6 : TState} {c : KeccakClaimW} {m : MachineData}
  {d d' : MachineData} {ch beta : EW} {pt lp t : Array EW}

/-- The claim is disjoint from the complete local frame. -/
theorem claimFrameApart (h : VerifyLayerPre a s c m) :
    Apart (stackBelow m frameBytes) 3928 (cA m) 1144 :=
  (apart_frame (areas_stack (pre_areas h) (w := ⟨cA m, NativeRustcVm.KeccakGkr.claimBytes⟩) (by simp)) h.1.1
    (by decide : frameBytes ≤ verifyLayerStack)).symm

omit [Host] in
/-- A subrange of the claim is disjoint from a local slice. -/
theorem claimLocalApart (g : Geo m) {o n l j : Nat} (ho : o < 1144) (hn : o + n ≤ 1144)
    (hl : l + j ≤ 3920) : Apart (off (cA m) o) n (localAddr m l) j := by
  have hN := g.hN; have hs := g.hcs
  unfold Apart
  rw [g.ca ho, g.fa (o := l) (by omega)]
  omega

omit [Host] in
/-- A block's external stores are inside the indicated claim subrange. The certificate checks the
region and constant offsets before using the symbolic executor's write footprint. -/
theorem claimHex (g : Geo m) {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    {o n : Nat} (ho : o < 1144) (hn : o + n ≤ 1144)
    (hcert : S.mem.all (fun w ↦ w.r == 0 || (w.r == 1 && decide (o ≤ w.off) && decide (w.off + w.n ≤ o + n))) = true)
    {w : Write} (hw : w ∈ S.mem) (hw₀ : w.r ≠ 0) {b : BitVec 64} {sz : Nat}
    (hb : (envB m d ((cA m, 1144) :: rest) (fun _ ↦ 0) ret).regions[w.r]? = some (b, sz))
    {q : BitVec 64} (h1 : b.toNat + w.off ≤ q.toNat) (h2 : q.toNat < b.toNat + w.off + w.n) :
    InRange (off (cA m) o) n q := by
  have hW := List.all_eq_true.mp hcert w hw
  simp only [beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hW
  obtain ⟨⟨hW, hlo⟩, hhi⟩ := hW.resolve_left hw₀
  rw [hW] at hb
  change some (cA m, 1144) = some (b, sz) at hb
  cases hb
  have hs := g.hc
  have hj := g.ca ho
  rw [Sym.inRange_iff (by rw [hj]; omega), hj]
  omega

/-- A call that writes only a subrange of the claim preserves the transcript, the transposed
weights and every local above the outgoing return slot. -/
theorem claimCall (h : VerifyLayerPre a s c m)
    {call : MachineData} (hb : Body m (outs m) 0 call)
    (ht : NativeRustcVm.Transcript.TStateAt call.dmem (tA m) a s6)
    (hw : NativeRustcVm.KeccakGkr.WeightsAt call.dmem (lA m) (newClaim ch pt lp t beta))
    {o n sk : Nat} (hn : o + n ≤ 1144) (hk : 3920 + sk ≤ verifyLayerStack)
    (hsv : Saved call d') (hsp : rspOf d' = rspOf call + 8#64)
    (hs : SameOutside call.dmem d'.dmem (fun q ↦
      InRange (off (cA m) o) n q ∨ InRange (stackBelow call sk) sk q)) :
    TailOutputs m a ch pt lp t beta s6 d' ∧ FrSame m call.dmem d'.dmem 8 3912 := by
  have g := geo_of h
  have cx := ctx h (F := 3920) (by native_decide)
  have ha := hb.at_ h (fun _ h ↦ h) (by native_decide)
  have hk' : 3920 - 0 + sk ≤ 5240 := stack_eq ▸ hk
  have hs' : SameOutside call.dmem d'.dmem (fun q ↦
      InRange (stackBelow call sk) sk q ∨ InRange (off (cA m) o) n q) :=
    NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.symm
  have hP : ∀ q, InRange (off (cA m) o) n q ∨ InRange (stackBelow call sk) sk q →
      InRange (stackBelow m verifyLayerStack) verifyLayerStack q ∨ InRange (cA m) 1144 q :=
    fun q hq ↦ hq.elim (fun hq ↦ .inr (claim_range g hn hq)) (fun hq ↦ .inl (cx.inRange_callee ha hk hq).1)
  refine ⟨⟨Body.call g (W := outs m) (fun _ h ↦ h) hb (by native_decide) hsv hsp hk' hs'
    (fun q hq ↦ .inl (.inr (.inl (claim_range g hn hq)))),
    tailTape h ht hsv.2 hs (fun q hq ↦ (hP q hq).elim .inl (fun h ↦ .inr (.inl h))),
    keepTailWeights h _ hw hs hP⟩, ?_⟩
  refine frSame_call g hb hk' hs' (by native_decide) (by native_decide) ?_
  intro q hq hq'
  have hQ := claim_range g hn hq
  have hA := claimLocalApart g (o := 0) (n := 1144) (l := 8) (j := 3912) (by native_decide) (by native_decide) (by native_decide)
  rw [NativeRustcVm.Transcript.off_zero] at hA
  exact NativeRustcVm.Transcript.not_inRange_of_apart hA g.hc (by
    change (localAddr m 8).toNat + 3912 ≤ 2 ^ 64
    rw [g.fa (o := 8) (by native_decide)]; have := g.top; omega) hQ hq'

omit [Host] in
/-- A claim write does not affect a disjoint part of the same claim. -/
theorem claimSame (g : Geo m) {o n p l : Nat} (ho : o < 1144) (hn : o + n ≤ 1144)
    (hp : p < 1144) (hl : p + l ≤ 1144) (hap : o + n ≤ p ∨ p + l ≤ o)
    (hs : SameOutside d.dmem d'.dmem (fun q ↦
      InRange (stackBelow m verifyLayerStack) verifyLayerStack q ∨ InRange (off (cA m) o) n q)) :
    NativeRustcVm.Layout.Same d.dmem d'.dmem (off (cA m) p) l := by
  intro i hi
  rw [NativeRustcVm.Transcript.off_add]
  have hC := g.hc; have hN := g.hN; have hTop := g.top; have hCS := g.hcs
  have hO := g.ca ho
  have hAddr : (off (cA m) (p + i)).toNat = (cA m).toNat + (p + i) := g.ca (by omega)
  apply hs
  rintro (hst | hc)
  · rw [Sym.inRange_iff (by rw [g.sbN, stack_eq]; omega), g.sbN, stack_eq, hAddr] at hst; omega
  · rw [Sym.inRange_iff (by rw [hO]; omega), hO, hAddr] at hc; omega

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
