module

public import NativeRustcVmX64.Bus.VerifyBusBalance.ClaimsA
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names
public import NativeRustcVm.Sumcheck.RoundPoly

/-! Read the three memory limbs and set up both point-prefix lengths. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt)

set_option linter.concreteInstances false

public section

abbrev ReadMemorySpec [Host] (a : NativeRustcVm.Region) :=
  ∀ s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s) (ReadScalarsPost a s)

private abbrev scalIv : List (Nat × Nat) := coreIv ++ [(96, 104)]

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

omit [Host] in
private theorem scalKeep {d d' : Mem 64} {pt tv w sp : Array EW} {beta : EW}
    (sm : ScalMem m0 L w sp pt tv beta d) (hk : KeepIv scalIv m0 d d') :
    ClaimCore m0 L w sp pt tv beta d' ∧ WordAt d' (loc m0 96) (UInt64.ofBitVec (reg m0 .rcx)) :=
  ⟨(⟨sm.wordBus, sm.wordT, sm.push, sm.pull, sm.count, sm.weights, sm.wsz, sm.slot, sm.ssz, sm.betaAt, sm.gkr⟩ : ClaimCore m0 L w sp pt tv beta d).keep
    (fun j ⟨p, hp, hl, hh⟩ ↦ hk j ⟨p, List.mem_append_left _ hp, hl, hh⟩),
    NativeRustcVm.Layout.WordAt.of_same sm.wordCl (hk.sameIn (lo := 96) (hi := 104) (by simp) (by native_decide) (by native_decide)) le_rfl⟩

private abbrev safeLen : Sym := .ite (.cmp .ult .W64 (.load 0 2160 8) (.lit 64)) (.load 0 2160 8) (.lit 0)
private abbrev safePoint : Sym := .ite (.cmp .ult .W64 (.load 0 2160 8) (.lit 64)) (.reg .r13) (.lit 8)
private abbrev minB : Sym := .ite (.cmp .ult .W64 (.reg .rbp) safeLen) (.reg .rbp) safeLen
private abbrev minM : Sym := .ite (.not (.cmp .ult .W64 (.reg .r15) safeLen)) safeLen (.reg .r15)

omit [Host] in
private theorem clMin {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 n.toUInt64.toBitVec m.toUInt64.toBitVec then n.toUInt64.toBitVec else m.toUInt64.toBitVec) =
      (min n m).toUInt64.toBitVec := by
  change (if decide (n.toUInt64.toBitVec.toNat < m.toUInt64.toBitVec.toNat) then _ else _) = _
  rw [toNat_u64 hn, toNat_u64 hm]
  by_cases hh : n < m
  · simp [hh, Nat.min_eq_left (Nat.le_of_lt hh)]
  · simp [hh, Nat.min_eq_right (Nat.le_of_not_gt hh)]

/-! `b20` calls `read_scalars` on the exact three elements. `b21` follows the success flag,
keeping the actual transcript state and the 72-byte limb array at offset 336. -/
theorem scal_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hrss : ReadMemorySpec a) (hrs : ReadOneSpec a) (hpc : PushClaimSpec)
    (hext67 : ByteExtend) (next : FpCont a s0 L m0 k)
    {d : MachineData} {pt tv w sp : Array EW} {s : TState} {beta : EW}
    (A : AtScal a s0 L m0 w sp pt tv beta s d) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b20Offset)⟩ := by
  have hS := pre_stack h
  have C : ClaimCore m0 L w sp pt tv beta d.dmem :=
    ⟨A.sm.wordBus, A.sm.wordT, A.sm.push, A.sm.pull, A.sm.count, A.sm.weights, A.sm.wsz, A.sm.slot, A.sm.ssz, A.sm.betaAt, A.sm.gkr⟩
  have psz := C.psz
  have lm := (pre_lay h).log_memory_le
  have lb := (pre_lay h).log_bytecode_le
  have hw : W0 80 408 (after b20 (fS 88)) := by native_decide
  have hm : Mid 80 (after b20 (fS 88)) := by native_decide
  refine claimBlock h (infix_of b20_in_code (by simp [b20]) hp) run_b20 (after_eq run_b20 ▸ hm)
    (after_eq run_b20 ▸ hw) (by native_decide) A.fr fun t hf ht hs htpc ↦ ?_
  let env := frameEnv m0 d 7088 [] (fun _ ↦ 0) (Host.addrOf (k + b20Offset + b20.length)).toBitVec
  have wf : env.WF := wf0 h A.fr.frame.kept
  have k₁ : KeepIv scalIv m0 d.dmem t.data.dmem := keepIv_block' wf ht
    (writesIn_of_mid (after_eq run_b20 ▸ hm)) (by native_decide) (by native_decide)
  have hts := ts_keep h (ht.kept wf) hs (fun _ hx ↦ .inl (frame_stack hS hx)) A.ts
  have eL : env.load 0 2160 8 = pt.size.toUInt64.toBitVec := load_loc C.ptn
  have eSmall : CmpOp.apply .ult .W64 (env.load 0 2160 8) 64#64 = true := by
    change decide ((env.load 0 2160 8).toNat < (64#64).toNat) = true
    rw [eL, toNat_u64 (by omega)]
    exact decide_eq_true (by exact Nat.lt_succ_of_le psz)
  have eLen : safeLen.eval env = pt.size.toUInt64.toBitVec := by
    change (if CmpOp.apply .ult .W64 (env.load 0 2160 8) 64#64 then env.load 0 2160 8 else 0#64) = _
    rw [eSmall, eL]
    rfl
  have ePoint : safePoint.eval env = loc m0 2168 := by
    change (if CmpOp.apply .ult .W64 (env.load 0 2160 8) 64#64 then reg d .r13 else 8#64) = _
    rw [eSmall, A.x13]
    rfl
  have eB : minB.eval env = (min L.logBytecode pt.size).toUInt64.toBitVec := by
    change (if CmpOp.apply .ult .W64 (reg d .rbp) (safeLen.eval env) then reg d .rbp else safeLen.eval env) = _
    rw [A.xbp, eLen]
    exact clMin (by omega) (by omega)
  have eM : minM.eval env = (min L.logMemory pt.size).toUInt64.toBitVec := by
    change (if !CmpOp.apply .ult .W64 (reg d .r15) (safeLen.eval env) then safeLen.eval env else reg d .r15) = _
    rw [A.x15, eLen]
    have h := clMin (n := L.logMemory) (m := pt.size) (by omega) (by omega)
    cases hc : CmpOp.apply .ult .W64 L.logMemory.toUInt64.toBitVec pt.size.toUInt64.toBitVec <;>
      rw [hc] at h <;> exact h
  have pointLen : WordAt t.data.dmem (loc m0 112) pt.size.toUInt64 := by
    have hw := wordAt_write ht (r := 0) (o := 112) (v := safeLen) rfl (by native_decide) (by native_decide)
    change WordAt t.data.dmem (loc m0 112) (UInt64.ofBitVec (safeLen.eval env)) at hw
    rwa [eLen, UInt64.ofBitVec_toBitVec] at hw
  have trArg : (Sym.load 0 128 8).eval env = reg m0 .rdi := by
    rw [NativeRustcVmX64.Arrays.eval_load, load_loc C.wordT, UInt64.toBitVec_ofBitVec]
  have et : reg t.data .rdi = reg m0 .rdi := (ht.regs .rdi (.load 0 128 8) rfl).trans trArg
  have regs : CounterRegs m0 L pt t.data :=
    ⟨(ht.regs _ minB rfl).trans eB, (ht.regs _ (.reg .rbp) rfl).trans A.xbp,
      (ht.regs _ safePoint rfl).trans ePoint,
      (ht.regs .r13 (.load 0 128 8) rfl).trans trArg,
      (ht.regs _ (.reg .r14) rfl).trans A.x14, (ht.regs _ minM rfl).trans eM⟩
  have eo : reg t.data .rsi = loc m0 336 := (ht.regs _ _ rfl).trans (eval_ptr0 336)
  have en : (reg t.data .rdx).toNat = 3 := by rw [show reg t.data .rdx = _ from ht.regs _ (.lit 3) rfl]; rfl
  have hle : 7088 - 80 + readScalarsStack ≤ NN := le_rss
  refine callF h (c := 80) (Nc := readScalarsStack) (lo := 336) (len := 72) (by native_decide) hle (by native_decide)
    (X := LocalT m0 336 72) (fun _ hx ↦ hx.elim .inr (fun ht ↦ .inl (.inl ht)))
    (hrss s) hf htpc ?_ ?_ fun u hu hq hsame hsv ↦ ?_
  · unfold ReadScalarsPre
    rw [et, eo, en]
    exact ⟨cal_stack h hf (by native_decide) hle, cal_rc h hf (by native_decide) hle, hts,
      cal_tok h hf (by native_decide) hle, cal_local h hf (by native_decide) hle (by native_decide) (by native_decide), scalarGot h hf hle (by native_decide)⟩
  · intro u hq
    refine ⟨NativeRustcVm.SameOutside.mono hq.2.2.2.1 fun _ hx ↦ ?_, hq.2.2.2.2⟩
    rw [et, eo, en] at hx
    exact hx.elim (fun h ↦ .inr (.inl h)) (fun h ↦ h.elim (fun h ↦ .inr (.inr h)) .inl)
  · obtain ⟨hAl, hMem, hTs, -, -⟩ := hq
    rw [en] at hAl
    rw [en, eo] at hMem
    rw [en, et] at hTs
    have k₂ : KeepIv (scalIv ++ [(112, 120)]) m0 t.data.dmem u.dmem :=
      keepLocalT h hf.frame.sp (by native_decide) hle hsame (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    have ⟨Cu, clu⟩ := scalKeep A.sm (k₁.trans fun j ⟨p, hp, hl, hh⟩ ↦ k₂ j ⟨p, List.mem_append_left _ hp, hl, hh⟩)
    have pointLenu := NativeRustcVm.Layout.WordAt.of_same pointLen
      (k₂.sameIn (lo := 112) (hi := 120) (by simp) (by native_decide) (by native_decide)) le_rfl
    have ru := regs.keep (fun r hr ↦ hsv r (claimRegs_saved r hr).1)
    rw [Nat.add_assoc, b20_next]
    cases hread : (readScalars 3).run s with
    | none =>
      have hal : boolRet u = 0 := by rw [hread] at hAl; exact hAl
      refine phaseTest hp h b21_in_code (by simp [b21]) b21_next run_b21 (by native_decide) hu
        (fun _ ↦ by rw [A.run, tailRun, hread]; rfl) fun _ _ _ _ he ↦ ?_
      change alZ.eval _ = false at he
      rw [alZ_true hal] at he
      cases he
    | some res =>
      obtain ⟨mem, s1⟩ := res
      have hal : boolRet u = 1 := by rw [hread] at hAl; exact hAl
      have msz := NativeRustcVm.Sumcheck.readScalars_size hread
      have C₁ : BeforeCounters m0 L w sp pt tv mem beta u.dmem := ⟨Cu, clu, pointLenu, hMem _ _ hread, msz⟩
      have ts₁ : TStateAt u.dmem (reg m0 .rdi) a s1 := hTs _ _ hread
      refine testAlPhase hp h b21_in_code (by simp [b21]) b21_next run_b21 (by native_decide) hu hal fun z hz hd hk ↦ ?_
      exact counters_spec hp h hrs hpc hext67 next hz (hd ▸ C₁)
        (ru.keep (fun r hr ↦ hk r (claimRegs_saved r hr).2.2)) (hd ▸ ts₁)
        (by rw [CounterRun, A.run, tailRun, hread]; rfl)

end
end NativeRustcVmX64.Bus.VerifyBusBalance
