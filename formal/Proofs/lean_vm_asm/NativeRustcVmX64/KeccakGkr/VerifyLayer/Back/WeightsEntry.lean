module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.WeightsMul

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm (WordAt)
open NativeRustcVm.Transcript (off)

public section

variable [Host] {m : MachineData} {k : Nat}

omit [Host] in
private theorem entryWrites (g : Geo m) {d : MachineData} {p : BitVec 64}
    (h : Written (wEnv m d) (NativeRustcVmX64.Arrays.after b65 bodyS) p) : wPhase m p := by
  have hfa : (off (wBase m) 136).toNat = (wBase m).toNat + 136 := (g.fa (by decide : 136 < 3928)).trans
    (congrArg (· + 136) g.fbN.symm)
  have hfb : (wBase m).toNat = (rspOf m).toNat - 3920 := g.fbN
  have ht := g.top
  rw [NativeRustcVmX64.Arrays.after_eq e65] at h
  obtain ⟨w, hw, q, n, hq, h1, h2⟩ := h
  have he : w = ⟨0, 136, 8, .bin .add .W64 (.load 0 112 8) (.lit 76800)⟩ :=
    List.mem_singleton.mp hw
  subst w
  change some (wBase m, 3928) = some (q, n) at hq
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hq)
  apply Or.inr
  rw [Sym.inRange_iff (by rw [hfa]; omega), hfa]
  exact ⟨h1, by simpa only [Nat.add_assoc] using h2⟩

set_option maxRecDepth 32768 in
theorem weights_entry (hp : Placed code k) (g : Geo m) (hS : StackOk m verifyLayerStack)
    {d : MachineData} {lp : Array EW} {b : EW} (hb : Body m (wFront m) 8 d)
    (hIn : WInputs m lp b d.dmem)
    (hsc : WordAt d.dmem (off (wBase m) 112) (.ofBitVec (sA m))) {R : MachineState → Prop}
    (cont : ∀ d', WRun m d.dmem lp b 0 d' → LaneHead m d' 0 →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b66Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b65Offset)⟩ := by
  have hwf := wf0 hS hb (vars := fun _ ↦ 0) (ret := 0)
  have hm : Match (wEnv m d) bodyS d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb.rsp, trivial⟩ trivial trivial trivial
  refine Body.blk (o' := 8) g (weight_body hb) hwf (blk hp b65_in_code (by simp [b65])) e65
    (by intro l h; cases h) hm (by native_decide) (hex0 (by native_decide))
    fun st hst hpc hb' hsame ↦ ?_
  have hbase : WordAt st.data.dmem (off (wBase m) 136) (.ofBitVec (wScratch m)) := by
    refine wStore hst (v := wAdd (wLoad 112) (.lit 76800)) (by native_decide) (by native_decide) ?_
    have he := wRead (ret := 0) hsc
    change (wLoad 112).eval (wEnv m d) + 76800#64 = _
    rw [he]
  have h64 := frSame_blk (m0 := m) hwf hst (by native_decide) (o := 64) (n := 8) (by native_decide) (by native_decide)
  have hr13 : reg st.data .r13 = wScratch m := by
    have hh := hst.regs .r13 (wAdd (wLoad 112) (.lit 76800)) rfl
    have he := wRead (ret := 0) hsc
    change reg st.data .r13 = (wLoad 112).eval (wEnv m d) + 76800#64 at hh
    rw [he] at hh
    exact hh
  have hpc' : st.pc = Host.addrOf (k + b66Offset) := by
    simpa only [PcOk, Nat.add_assoc, show b65Offset + b65.length = b66Offset from rfl] using hpc
  have hc := cont st.data
    ⟨hb', hst.kept hwf,
      NativeRustcVm.SameOutside.mono hsame (fun _ hw ↦ entryWrites g (by rwa [NativeRustcVmX64.Arrays.after_eq e65])),
      hbase, h64.word hIn.zptr (by native_decide), by intro j hj; omega⟩
    ⟨hst.regs .rsi (.lit 0) rfl, hst.regs .rax (.lit 1600) rfl,
      by change reg st.data .r13 = wScratch m + 0#64; rwa [BitVec.add_zero],
      hst.regs .r14 (.ptr 0 16) rfl⟩
  simpa only [← hpc'] using hc

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
