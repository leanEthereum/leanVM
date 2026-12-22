module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.TailState
public import Bridge.NativeRustcVmX64.Code.Vm.LinearTranspose.Names

/-! Transpose the factored weights into the running claim's scratch region. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off)

public section

variable [Host] {a : NativeRustcVm.Region} {s s6 : TState} {c : KeccakClaimW}
  {m : MachineData} {k : Nat} {pt lp t : Array EW} {ch beta : EW} {d : MachineData}

private theorem transposePost (h : VerifyLayerPre a s c m) {d' : MachineData}
    (hf : Body m (outs m) 0 d) (ht : NativeRustcVm.Transcript.TStateAt d.dmem (tA m) a s6)
    (hO : NativeRustcVm.EWsAt d'.dmem (lA m) (keccakLinearTranspose (layerWeights lp beta)).toList)
    (hso : Writes d d' linearTransposeStack
      [⟨off (sA m) 115200, 38400⟩, ⟨off (sA m) 153600, 7680⟩, ⟨lA m, 38400⟩])
    (hsv : Saved d d') (hsp : rspOf d' = rspOf d + 8#64) :
    TailOutputs m a ch pt lp t beta s6 d' ∧ FrSame m d.dmem d'.dmem 8 3912 := by
  have g := geo_of h
  have hso₁ : SameOutside d.dmem d'.dmem (fun q ↦
      InRange (stackBelow d linearTransposeStack) linearTransposeStack q ∨ (layerRegion (sA m)).Holds q) := by
    intro q hq
    apply hso q
    rintro ⟨r, hr, hR⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hq (.inl hR)
    · exact hq (.inr (transpose_in_layer g (.inl hR)))
    · exact hq (.inr (transpose_in_layer g (.inr (.inl hR))))
    · exact hq (.inr (transpose_in_layer g (.inr (.inr hR))))
  have hf₁ := Body.call g (W := outs m) (fun _ h ↦ h) hf (by native_decide) hsv hsp (by native_decide) hso₁
    (fun q hq ↦ .inl (.inr (.inr hq)))
  have ht₁ := tailTape h ht hsv.2 hso₁ (fun q hq ↦ hq.elim
    (fun hq ↦ .inl (((ctx h (F := 3920) (by native_decide)).inRange_callee
      (hf.at_ h (fun _ h ↦ h) (by native_decide)) (by native_decide) hq).1)) (fun hq ↦ .inr (.inr hq)))
  refine ⟨⟨hf₁, ht₁, NativeVm.Math.Keccak.linearTranspose_size _, hO⟩, ?_⟩
  refine frSame_call g hf (by native_decide) hso₁ (by native_decide) (by native_decide) fun q hs hq ↦ ?_
  have hf0 := g.fbN; have hN := g.hN; have ht := g.top; have hS := g.hs; have hl := g.lN
  have hsS := g.hss
  have h8 := g.fa (o := 8) (by native_decide)
  change InRange (lA m) 124416 q at hs
  rw [Sym.inRange_iff (by omega), hl] at hs
  rw [Sym.inRange_iff (by rw [h8]; omega), h8] at hq
  omega

omit [Host] in
private theorem rho_length : rhoBytes.length ≤ 100 := by native_decide

omit [Host] in
private theorem chiSize (lp : Array EW) (beta : EW) :
    (layerWeights lp beta).size = LeanVM.Protocol.Verifier.keccakBits := by
  simp only [layerWeights, keccakChiWeights, Array.size_map, Array.size_range]

omit [Host] in
private theorem keepChi {d' : MachineData} {xs : List EW} (g : Geo m)
    (hlen : xs.length = 1600) (hchi : NativeRustcVm.EWsAt d.dmem (off (sA m) 76800) xs)
    (hs : SameOutside d.dmem d'.dmem (InRange (stackBelow m verifyLayerStack) verifyLayerStack)) :
    NativeRustcVm.EWsAt d'.dmem (off (sA m) 76800) xs := by
  intro i hi
  refine (hs _ ?_).trans (hchi i hi)
  have hl : (xs.flatMap NativeRustcVm.ewBytes).length = 38400 := by
    rw [NativeRustcVm.length_ewsBytes, hlen]
  have hiN : i < 38400 := hl ▸ hi
  have hn := g.hN; have ht := g.top; have hs := g.hs; have hss := g.hss
  have haddr : (off (off (sA m) 76800) i).toNat = (sA m).toNat + (76800 + i) := by
    rw [NativeRustcVm.Transcript.off_off]; exact g.sa (by omega)
  rw [Sym.inRange_iff (by rw [g.sbN, stack_eq]; omega), g.sbN, stack_eq, haddr]
  omega

private theorem transposePre (h : VerifyLayerPre a s c m)
    (hf : Body m (outs m) 0 d)
    (hdi : reg d .rdi = off (sA m) 76800) (hsi : reg d .rsi = off (sA m) 115200)
    (hdx : reg d .rdx = off (sA m) 153600) (hcx : reg d .rcx = lA m)
    (hchi : NativeRustcVm.EWsAt d.dmem (off (sA m) 76800) (layerWeights lp beta).toList) :
    LinearTransposePre (layerWeights lp beta) d := by
  rw [LinearTransposePre, hdi, hsi, hdx, hcx]
  exact ⟨(ctx h (F := 3920) (by native_decide)).stackOk (hf.at_ h (fun _ h ↦ h) (by native_decide)) (by native_decide),
    hf.keep_ro h (fun _ h ↦ h) (r := rhoRegion) (by simp) (pre_rho h) rho_length,
    chiSize lp beta, hchi, transpose_areas h hf⟩

/-- b72 applies the pinned Keccak transpose with the second scratch region as output. -/
theorem transpose (hp : Placed code k) (h : VerifyLayerPre a s c m)
    (hlt : ∀ ws, Spec (Labels.label NativeRustcVmX64.Vm.LinearTranspose.entryLabel)
      (LinearTransposePre ws) (LinearTransposePost ws))
    (hi : TailInput m a c ch pt lp t beta s6 d) {R : MachineState → Prop}
    (cont : ∀ d', TailOutputs m a ch pt lp t beta s6 d' → FrSame m d.dmem d'.dmem 8 3912 →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b73Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b72Offset)⟩ := by
  have g := geo_of h
  let E := envB m d [] (fun _ ↦ 0) (Host.addrOf (k + b72Offset + b72.length)).toBitVec
  have hwf : E.WF := wf0 h.1 hi.body
  have hm : Match E bodyS d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hi.body.rsp, trivial⟩ trivial trivial trivial
  refine Body.blk (o' := 0) g hi.body hwf (blk hp b72_in_code (by native_decide)) e72 (fun _ _ ↦ rfl)
    hm (by native_decide) (hex0 (by native_decide)) fun st hm₀ hpc hf hw ↦ ?_
  have hdi : reg st.data .rdi = off (sA m) 76800 :=
    (hm₀.regs .rdi _ rfl).trans (load_ofMachine (n := 3928) rfl hi.chiPtr)
  have hscratch : E.load 0 112 8 = sA m := load_ofMachine (n := 3928) rfl hi.scratch
  have hsi : reg st.data .rsi = off (sA m) 115200 := by
    refine (hm₀.regs .rsi (.bin .add .W64 (.load 0 112 8) (.lit 115200)) rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (envB m d [] (fun _ ↦ 0) _).load 0 112 8 = sA m from hscratch]
  have hdx : reg st.data .rdx = off (sA m) 153600 := by
    refine (hm₀.regs .rdx (.bin .add .W64 (.lit 153600) (.load 0 112 8)) rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (envB m d [] (fun _ ↦ 0) _).load 0 112 8 = sA m from hscratch, BitVec.add_comm]
  have hcx : reg st.data .rcx = lA m := (hm₀.regs .rcx _ rfl).trans (load_ofMachine (n := 3928) rfl hi.weights)
  have hkeep₀ := frSame_blk hwf hm₀ (by native_decide) (o := 8) (n := 3912) (by native_decide) (by native_decide)
  have hwSt : ∀ q, Written E (after b72 bodyS) q → InRange (stackBelow m verifyLayerStack) verifyLayerStack q :=
    fun q hq ↦ (written_chg (W := fun _ ↦ False) g (by native_decide) (hex0 (by native_decide)) hq).elim id False.elim
  have ht := tailTape h hi.tape (hm₀.kept hwf) hw (fun q hq ↦ .inl (hwSt q hq))
  have hlen : (layerWeights lp beta).toList.length = 1600 := by
    rw [Array.length_toList, chiSize]; rfl
  have hchi := keepChi g hlen hi.chi (NativeRustcVm.SameOutside.mono hw hwSt)
  refine call_then hpc (hlt (layerWeights lp beta)) (transposePre h hf hdi hsi hdx hcx hchi)
    fun st₁ hpc₁ hsp₁ hpost ↦ ?_
  obtain ⟨hO, hso, hsv⟩ := hpost
  simp only [hsi, hdx, hcx] at hO hso
  obtain ⟨live, hk₁⟩ := transposePost h hf ht hO hso hsv hsp₁
  exact startAt (hpc₁.trans (by rw [Nat.add_assoc]; rfl)) (cont _ live (hkeep₀.trans hk₁))

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
