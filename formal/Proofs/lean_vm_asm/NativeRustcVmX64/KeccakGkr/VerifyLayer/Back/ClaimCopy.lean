module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.ClaimMem
public import NativeRustcVmX64.KeccakGkr.Common
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names

/-! Commit the Horner value and copy the instance weights into the claim. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off off_off)
open NativeRustcVm (EWAt BufEWAt)

public section

variable [Host] {a : NativeRustcVm.Region} {s s6 : TState} {c : KeccakClaimW}
  {m : MachineData} {k : Nat} {pt lp t : Array EW} {ch beta : EW} {d : MachineData}

/-- b75 writes the complete cubic result and copies the new fixed-capacity RMFE buffer. -/
theorem claim_copy (hp : Placed code k) (h : VerifyLayerPre a s c m)
    (hmemcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {d₀ : MachineData} (hi : TailInput m a c ch pt lp t beta s6 d₀)
    (live : TailOutputs m a ch pt lp t beta s6 d)
    (hv : EWAt d.dmem (localAddr m 16) (beta * (t.getD 1 0 + beta * t.getD 2 0)))
    (hkeep : FrSame m d₀.dmem d.dmem 112 3808) {R : MachineState → Prop}
    (cont : ∀ d', TailOutputs m a ch pt lp t beta s6 d' → reg d' .rbx = cA m →
      EWAt d'.dmem (cA m) (newClaim ch pt lp t beta).value →
      BufEWAt d'.dmem (off (cA m) 24) 16 (keccakInstanceWeights ch).toList →
      FrSame m d₀.dmem d'.dmem 112 3808 →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b76Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b75Offset)⟩ := by
  have g := geo_of h
  let E := envB m d [(cA m, 1144), (gotAddr "memcpy", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + b75Offset + b75.length)).toBitVec
  have hgot := pre_got h
  have hg := hgot.1 "memcpy" (by simp)
  have hap := areas_ok (pre_areas h) (r := ⟨cA m, NativeRustcVm.KeccakGkr.claimBytes⟩) (.inl (by simp))
  have hwf : E.WF := frame_wf (frame_ok h.1 live.body.fr.kept)
    (rest2_ok ⟨hap.1, hap.2⟩ ⟨hgot.mapped (by simp), hg.2.1⟩ live.body.fr.kept)
    (pairwise3 (claimFrameApart h) (apart_frame hg.2.2.1 h.1.1 (by decide : frameBytes ≤ verifyLayerStack)).symm
      (hg.2.2.2 (cA m, NativeRustcVm.KeccakGkr.claimBytes) (by simp)).symm)
  have hW {o : Nat} {x : UInt64} (ho : 112 ≤ o) (hf : o + 8 ≤ 3920)
      (hw : NativeRustcVm.WordAt d₀.dmem (localAddr m o) x) : E.load 0 o 8 = x.toBitVec :=
    load_ofMachine (n := 3928) rfl ((hkeep.sub (n' := 8) ho (by omega)).word hw (by native_decide))
  have hC : E.load 0 128 8 = cA m := hW (by native_decide) (by native_decide) hi.claim
  have hm : Match E claimCopyS d := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨live.body.rsp, trivial⟩ trivial trivial
        ⟨by change E.load 0 128 8 = cA m + BitVec.ofInt 64 0; rw [hC]; simp,
          by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi'
      have hB := ((live.body.got_bytes h (fun _ h ↦ h) "memcpy" (by simp) i hi').trans
        (hgot.byte (by simp) hi'))
      simpa [E, Sym.eval, Env.base, frameEnv] using hB
  have hex : ∀ w ∈ (after b75 claimCopyS).mem, w.r ≠ 0 → ∀ b sz, E.regions[w.r]? = some (b, sz) →
      ∀ q, b.toNat + w.off ≤ q.toNat → q.toNat < b.toNat + w.off + w.n → InRange (off (cA m) 0) 24 q := by
    intro w hw hr b sz hb q h1 h2
    exact claimHex g (by native_decide) (by native_decide) (by native_decide) hw hr hb h1 h2
  refine Body.blk (o' := 0) g live.body hwf (blk hp b75_in_code (by native_decide)) e75 (fun _ _ ↦ rfl)
    hm (by native_decide) (fun w hw hr b sz hb q h1 h2 ↦ .inr (.inl (claim_range g (by native_decide)
      (hex w hw hr b sz hb q h1 h2)))) fun st hm₀ hpc hf hs ↦ ?_
  have hhq : ∀ q, Written E (after b75 claimCopyS) q →
      InRange (stackBelow m verifyLayerStack) verifyLayerStack q ∨ InRange (cA m) 1144 q := fun q hq ↦
    (written_chg g (by native_decide) hex hq).elim .inl (fun hq ↦ .inr (claim_range g (by native_decide) hq))
  have ht := tailTape h live.tape (hm₀.kept hwf) hs fun q hq ↦ (hhq q hq).elim .inl (fun hq ↦ .inr (.inl hq))
  have hw := keepTailWeights h _ live.weights hs hhq
  have hfR := frSame_blk hwf hm₀ (by native_decide) (o := 112) (n := 3808) (by native_decide) (by native_decide)
  have hbx : reg st.data .rbx = cA m := (hm₀.regs .rbx _ rfl).trans hC
  have hdi : reg st.data .rdi = off (cA m) 24 :=
    (hm₀.regs .rdi _ rfl).trans (hW (by native_decide) (by native_decide) hi.muPtr)
  have hsi : reg st.data .rsi = localAddr m 2352 := (hm₀.regs .rsi _ rfl).trans (eval_ptr0 2352)
  have hdx : (reg st.data .rdx).toNat = 392 := congrArg BitVec.toNat (hm₀.regs .rdx _ rfl)
  have hVal : EWAt st.data.dmem (cA m) (newClaim ch pt lp t beta).value := by
    obtain ⟨h0, h1, h2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp hv
    rw [off_off] at h1 h2
    have hl0 : E.load 0 16 8 = _ := load_ofMachine (n := 3928) rfl h0
    have hl1 : E.load 0 24 8 = _ := load_ofMachine (n := 3928) rfl h1
    have hl2 : E.load 0 32 8 = _ := load_ofMachine (n := 3928) rfl h2
    have ht0 : E.load 0 184 8 = _ := hW (by native_decide) (by native_decide) hi.t0Lo
    have ht1 : E.load 0 176 8 = _ := hW (by native_decide) (by native_decide) hi.t0Mid
    have ht2 : E.load 0 168 8 = _ := hW (by native_decide) (by native_decide) hi.t0Hi
    rw [← NativeRustcVm.Transcript.off_zero (b := cA m)]
    apply NativeRustcVmX64.Sumcheck.ewAt_written (r := 1) (o := 0) (sz := 1144)
      (v0 := .bin .xor .W64 (.load 0 184 8) (.load 0 16 8))
      (v1 := .bin .xor .W64 (.load 0 176 8) (.load 0 24 8))
      (v2 := .bin .xor .W64 (.load 0 168 8) (.load 0 32 8))
      hm₀ rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    · change E.load 0 184 8 ^^^ E.load 0 16 8 = _
      rw [ht0, hl0]; exact (UInt64.toBitVec_xor _ _).symm
    · change E.load 0 176 8 ^^^ E.load 0 24 8 = _
      rw [ht1, hl1]; exact (UInt64.toBitVec_xor _ _).symm
    · change E.load 0 168 8 ^^^ E.load 0 32 8 = _
      rw [ht2, hl2]; exact (UInt64.toBitVec_xor _ _).symm
  have hpre : MemcpyPre st.data := by
    rw [MemcpyPre, hdi, hsi, hdx]
    have hDst := claimSlice h (fun _ h ↦ h) hf (Sk := 0) (by native_decide)
      (o := 24) (n := 392) (by native_decide) (by native_decide)
    have cx := ctx h (F := 3920) (by native_decide)
    have hSrc := cx.outOk_frame (hf.at_ h (fun _ h ↦ h) (by native_decide)) (Nc := 0) (by native_decide)
      (o := 2352) (n := 392) (by native_decide) (by native_decide)
    refine ⟨cx.stackOk (hf.at_ h (fun _ h ↦ h) (by native_decide)) (by native_decide),
      hDst.1, hSrc.1, hDst.2.1, hSrc.2.1, claimLocalApart g (by native_decide) (by native_decide) (by native_decide), ?_⟩
    simpa [stackBelow, Apart, NativeRustcVm.Apart] using hDst.2.2
  refine call_then hpc hmemcpy hpre fun st₁ hpc₁ hsp₁ hpost ↦ ?_
  obtain ⟨_, hCopy, hSo, hsv⟩ := hpost
  simp only [hdi, hsi, hdx] at hCopy hSo
  have hW₁ : SameOutside st.data.dmem st₁.data.dmem (fun q ↦
      InRange (off (cA m) 24) 392 q ∨ InRange (stackBelow st.data 0) 0 q) :=
    NativeRustcVm.SameOutside.mono hSo fun _ hq ↦ .inl hq
  obtain ⟨l₁, hk₁⟩ := claimCall h hf ht hw (by native_decide) (by native_decide) hsv hsp₁ hW₁
  have hmu := keptMu ((hkeep.trans hfR).sub (o' := 2352) (n' := 392) (by native_decide) (by native_decide)) hi.mu
  have hVal' : EWAt st₁.data.dmem (cA m) (newClaim ch pt lp t beta).value := by
    apply NativeRustcVm.Layout.EWAt.of_same hVal (n := 24) _ (by native_decide)
    rw [← NativeRustcVm.Transcript.off_zero (b := cA m)]
    exact claimSame g (o := 24) (n := 392) (p := 0) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
      (NativeRustcVm.SameOutside.mono hSo fun _ hq ↦ .inr hq)
  refine startAt (hpc₁.trans (by rw [Nat.add_assoc]; rfl)) (cont _ l₁ ((hsv.1 .rbx rfl).trans hbx) hVal'
    (NativeRustcVmX64.KeccakGkr.BufEWAt.copy hmu hCopy) ((hkeep.trans hfR).trans (hk₁.sub (by native_decide) (by native_decide))))

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
