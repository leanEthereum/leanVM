module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.WeightsMul

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off)

public section

variable [Host] {m : MachineData} {k : Nat} {lp : Array EW} {b : EW} {before : DataMem}

omit [Host] in
private theorem decrement {i : Nat} (hi : i < 25) :
    18446744073709551552#64 + BitVec.ofNat 64 (1600 - 64 * i) =
      BitVec.ofNat 64 (1600 - 64 * (i + 1)) := by
  have h : 64 + (1600 - 64 * (i + 1)) = 1600 - 64 * i := by omega
  nth_rw 1 [← h]
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  change 0#64 + _ = _
  exact BitVec.zero_add _

theorem weights_next_lane (hp : Placed code k) (g : Geo m) (hS : StackOk m verifyLayerStack)
    {d : MachineData} {i : Nat} (hi : i < 25)
    (h : WRun m before lp b (64 * (i + 1)) d) (hHd : SliceHead m d i 64 (laneFactor lp b i))
    {R : MachineState → Prop}
    (more : ∀ d', i + 1 < 25 → WRun m before lp b (64 * (i + 1)) d' →
      LaneHead m d' (i + 1) → Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b66Offset)⟩)
    (done : ∀ d', WRun m before lp b 1600 d' → Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b72Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b71Offset)⟩ := by
  have hm : Match (wEnv m d) bodyS d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.body.rsp, trivial⟩ trivial trivial trivial
  refine weights_local_block g hS h.body (o := 8) (blk hp b71_in_code (by simp [b71])) e71 (by intro l h; cases h)
    hm (by native_decide) (by native_decide) fun st hs hpc hb hloc hmap hfr ↦ ?_
  have he := h.localStep g hb hloc hmap (hfr 64 8 (by native_decide) (by native_decide)) (by omega)
  have hcount : (wEnv m d).load 0 56 8 = BitVec.ofNat 64 (1600 - 64 * i) := wRead hHd.count
  have hidx : (wEnv m d).load 0 48 8 = BitVec.ofNat 64 i := wRead hHd.laneIdx
  have hdec : 18446744073709551552#64 + (wEnv m d).load 0 56 8 =
      BitVec.ofNat 64 (1600 - 64 * (i + 1)) := hcount ▸ decrement hi
  have hcmp : (18446744073709551552#64 + (wEnv m d).load 0 56 8 == 0#64) = decide (i + 1 = 25) := by
    rw [hdec, NativeRustcX64.Sym.ofNat_beq (X := 1600 - 64 * (i + 1)) (k := 0) (by omega) (by native_decide)]
    have hh : 1600 - 64 * (i + 1) = 0 ↔ i + 1 = 25 := by omega
    simp only [hh]
  have hHw : LaneHead m st.data (i + 1) := by
    refine ⟨?_, (hs.regs .rax (wAdd (.lit 18446744073709551552) (wLoad 56)) rfl).trans hdec,
      ?_, hs.regs .r14 (.ptr 0 16) rfl⟩
    · have h' := hs.regs .rsi (wAdd (wLoad 48) (.lit 1)) rfl
      change reg st.data .rsi = (wEnv m d).load 0 48 8 + 1#64 at h'
      rw [hidx, ← BitVec.ofNat_add] at h'
      exact h'
    · have h' := hs.regs .r13 (wAdd (.lit 1536) (.reg .r13)) rfl
      change reg st.data .r13 = 1536#64 + reg d .r13 at h'
      rw [hHd.dst, BitVec.add_comm 1536#64] at h'
      change reg st.data .r13 = wScratch m + BitVec.ofNat 64 (1536 * i) + BitVec.ofNat 64 1536 at h'
      rw [NativeRustcVm.addr_add_add, show 1536 * i + 1536 = 1536 * (i + 1) by omega] at h'
      exact h'
  change st.pc = (if !(18446744073709551552#64 + (wEnv m d).load 0 56 8 == 0#64)
    then Labels.label label_34 else Host.addrOf (k + b72Offset)) at hpc
  rw [hcmp] at hpc
  by_cases hn : i + 1 = 25
  · have hs : st.pc = Host.addrOf (k + b72Offset) := by simpa [hn] using hpc
    have hh := done st.data (by simpa only [hn] using he)
    simpa only [← hs] using hh
  · have hs : st.pc = Host.addrOf (k + b66Offset) := by
      simpa [hn, hp.label label_34_at, show label_34Offset = b66Offset from rfl] using hpc
    have hh := more st.data (by omega) he hHw
    simpa only [← hs] using hh

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
