module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.WeightsState
public import NativeRustcVmX64.Field.PtrFrame

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Arrays (callStackOk ewArgOk_local ewArgOk_offStack written_region0)
open NativeRustcVm (EWAt WordAt ewOf)
open NativeRustcVm.Transcript (off)

@[expose] public section

abbrev wEnv (m d : MachineData) (ret : BitVec 64 := 0) := envB m d [] (fun _ ↦ 0) ret

def wOperand (m : MachineData) (p : BitVec 64) : Prop :=
  (∃ o, 8 ≤ o ∧ o + 24 ≤ 3920 ∧ p = off (wBase m) o) ∨
    (Readable m p 24 ∧ OffStack m p 24 verifyLayerStack)

end

public section

variable {m : MachineData}

theorem local_operand {o : Nat} (h₁ : 8 ≤ o) (h₂ : o + 24 ≤ 3920) :
    wOperand m (off (wBase m) o) := .inl ⟨o, h₁, h₂, rfl⟩

variable [Labels] in
theorem wRead {d : MachineData} {ret : BitVec 64} {o : Nat} {w : UInt64}
    (h : WordAt d.dmem (off (wBase m) o) w) : (wLoad o).eval (wEnv m d ret) = w.toBitVec :=
  NativeRustcVmX64.Field.loadWord h

variable [Labels] in
theorem wReadEW {d : MachineData} {ret : BitVec 64} {o : Nat} {x : EW}
    (h : EWAt d.dmem (off (wBase m) o) x) :
    (wLoad o).eval (wEnv m d ret) = x.c0.toBitVec ∧
    (wLoad (o + 8)).eval (wEnv m d ret) = x.c1.toBitVec ∧
    (wLoad (o + 16)).eval (wEnv m d ret) = x.c2.toBitVec := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp h
  change WordAt d.dmem (wBase m + BitVec.ofNat 64 o + BitVec.ofNat 64 8) x.c1 at h1
  change WordAt d.dmem (wBase m + BitVec.ofNat 64 o + BitVec.ofNat 64 16) x.c2 at h2
  rw [NativeRustcVm.addr_add_add] at h1 h2
  exact ⟨wRead h0, wRead h1, wRead h2⟩

variable [Labels] in
theorem wStore {d d' : MachineData} {ret : BitVec 64} {S : SState} {o : Nat} {v : Sym} {w : UInt64}
    (hm : Match (wEnv m d ret) S d') (h : wWrite S 0 o v) (ho : o + 8 ≤ 3928)
    (hv : v.eval (wEnv m d ret) = w.toBitVec) : WordAt d'.dmem (off (wBase m) o) w :=
  NativeRustcVmX64.Field.storeWord hm rfl ho h hv

variable [Host]

theorem weights_local_block (g : Geo m) (hS : StackOk m verifyLayerStack) {d : MachineData}
    (hb : Body m (wWeights m) 8 d) {ds : List Directive} {k : Nat} {A S : SState} {x : Exit}
    {ret : BitVec 64} {o : Nat} {R : MachineState → Prop}
    (hk : ds.IsInfixAt Host.prog k) (hr : exec ds A = some (S,x))
    (hrt : ∀ l, x = .call l → ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hm : Match (wEnv m d ret) A d) (hmid : MidOk frameBytes o slots S = true)
    (hw : wLocalWrites S)
    (cont : ∀ st, Match (wEnv m d ret) S st.data →
      PcOk (wEnv m d ret) x (Host.addrOf (k + ds.length)) st → Body m (wWeights m) o st.data →
      SameOutside d.dmem st.data.dmem (wLocal m) → Kept d.dmem st.data.dmem →
      (∀ a n, a + n ≤ 3928 → missB a n S = true → FrSame m d.dmem st.data.dmem a n) →
      Eventually (step1 Host.exe) R st) : Eventually (step1 Host.exe) R ⟨d, Host.addrOf k⟩ := by
  have hwf := wf0 hS hb (vars := fun _ ↦ 0) (ret := ret)
  have h0 : S.mem.all (fun w ↦ w.r == 0) = true := List.all_eq_true.mpr
    fun w hw' ↦ beq_iff_eq.mpr (hw w hw').1
  refine Body.blk g hb hwf hk hr hrt hm hmid (hex0 h0) fun st hs hpc hb' hsame ↦ ?_
  refine cont st hs hpc hb' (NativeRustcVm.SameOutside.mono hsame ?_) (hs.kept hwf) ?_
  · intro p hp
    have hh := written_region0 (b := wBase m) (n := 3928) (k := 112) rfl hwf (by native_decide) hw hp
    have hf : (wBase m).toNat = (rspOf m).toNat - 3920 := g.fbN
    have hb := g.sbN
    have hn := g.hN
    have ht := g.top
    have hwrap : (wBase m).toNat + 112 ≤ 2 ^ 64 := by rw [hf]; omega
    rw [Sym.inRange_iff hwrap] at hh
    exact ⟨Nat.le_trans (by rw [hb, hf]; omega) hh.1, hh.2⟩
  · intro a n hbound hmiss
    have hin : writesIn S = true := by
      simp only [MidOk, Bool.and_eq_true] at hmid
      exact hmid.1.1.2
    exact frSame_blk hwf hs hin hbound hmiss

/-- Call the cubic multiplier into one of the two scratch triples used by the loops. -/
theorem weights_call_mul (g : Geo m) (hS : StackOk m verifyLayerStack)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} {E : Env} {next : Int64} {R : MachineState → Prop} {o : Nat}
    (hb : Body m (wWeights m) 0 st.data) (hpc : PcOk E (.call NativeRustcVmX64.Vm.EWMul.entryLabel) next st)
    (hd : reg st.data .rdi = off (wBase m) o) (ho : o = 16 ∨ o = 72)
    (hx : wOperand m (reg st.data .rsi)) (hy : wOperand m (reg st.data .rdx))
    (cont : ∀ st', st'.pc = next → Body m (wWeights m) 8 st'.data →
      EWAt st'.data.dmem (off (wBase m) o)
        ((ewOf st.data.dmem (reg st.data .rsi)).mul (ewOf st.data.dmem (reg st.data .rdx))) →
      Saved st.data st'.data → SameOutside st.data.dmem st'.data.dmem (wLocal m) →
      (∀ a n, 8 ≤ a → a + n ≤ 3928 → a + n ≤ o ∨ o + 24 ≤ a → FrSame m st.data.dmem st'.data.dmem a n) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hsp : rspOf st.data = wBase m := by rw [hb.fr.sp]; simp [off]
  have hstack : 3920 + ewMulStack ≤ verifyLayerStack := by native_decide
  have hc := callStackOk hS hstack (by native_decide) hsp hb.fr.kept
  have arg : ∀ p, wOperand m p → EWArgOk st.data p ewMulStack := by
    intro p hp
    rcases hp with ⟨j, hj, hj', rfl⟩ | ⟨hread, hoff⟩
    · exact ewArgOk_local hS hstack hj hj' hsp hb.fr.kept
    · exact ewArgOk_offStack hS hstack (by native_decide) hsp hb.fr.kept hread hoff
  refine call_then hpc hmul ⟨hc, arg _ (hd ▸ local_operand (m := m) (o := o) (by omega) (by omega)),
    arg _ hx, arg _ hy⟩ fun st' hh hsp' ⟨hv, hs, hsv⟩ ↦ ?_
  rw [hd] at hv hs
  have hswap : SameOutside st.data.dmem st'.data.dmem (fun p ↦
      InRange (stackBelow st.data ewMulStack) ewMulStack p ∨ InRange (off (wBase m) o) 24 p) :=
    fun p hp ↦ hs p (fun h ↦ hp h.symm)
  have hN := g.hN
  have htop := g.top
  have hbase : (wBase m).toNat = (rspOf m).toNat - 3920 := g.fbN
  have hsb := g.sbN
  have ha : (off (wBase m) o).toNat = (wBase m).toNat + o := (g.fa (o := o) (by omega)).trans
    (congrArg (· + o) hbase.symm)
  have hc' : ewMulStack ≤ (wBase m).toNat := by simpa only [hsp] using hc.1
  have hstack' : 3920 + ewMulStack ≤ 5240 := by simpa only [stack_eq] using hstack
  have hdeep : (stackBelow st.data ewMulStack).toNat = (wBase m).toNat - ewMulStack := by
    rw [stackBelow_toNat hc.1, hsp]
  have hD : ∀ p, InRange (off (wBase m) o) 24 p →
      (wBase m).toNat + o ≤ p.toNat ∧ p.toNat < (wBase m).toNat + o + 24 := by
    intro p h
    rwa [Sym.inRange_iff (by rw [ha]; omega), ha] at h
  have hbl := hb.call g -- frame reconstruction uses the callee's return and output confinement
    (weights_outs g) (by native_decide) hsv hsp' (Sk := ewMulStack) (by simpa [stack_eq] using hstack) hswap
    (fun p hp ↦ Or.inr (by
      have hd' := hD p hp
      have h8 : (off (wBase m) 8).toNat = (wBase m).toNat + 8 := (g.fa (o := 8) (by native_decide)).trans
        (congrArg (· + 8) hbase.symm)
      change InRange (off (wBase m) 8) 3864 p
      rw [Sym.inRange_iff (by rw [h8]; omega), h8]
      omega))
  refine cont st' hh hbl hv hsv (fun p hp ↦ hswap _ (fun h ↦ hp ?_)) ?_
  · unfold wLocal
    rw [hsb]
    rcases h with h | h
    · rw [Sym.inRange_iff (by rw [hdeep]; omega), hdeep] at h
      omega
    · have := hD p h
      omega
  · intro a n hlo hhi hmiss
    by_cases hn : n = 0
    · subst n
      intro i hi
      omega
    refine frSame_call g hb (Sk := ewMulStack) (by simpa [stack_eq] using hstack) hswap hlo hhi ?_
    intro p hp hp'
    have h := hD p hp
    have hfa : (off (wBase m) a).toNat = (wBase m).toNat + a := (g.fa (o := a) (by omega)).trans
      (congrArg (· + a) hbase.symm)
    rw [Sym.inRange_iff (by rw [hfa]; omega), hfa] at hp'
    omega

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
