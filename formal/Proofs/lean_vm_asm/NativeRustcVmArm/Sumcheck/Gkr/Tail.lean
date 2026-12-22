module

public import Bridge.NativeRustcVmArm.Code.Vm.PolyEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import NativeRustcVmArm.Sumcheck.Gkr.Head

/-! Squeeze the challenge, store it, update the claim, then decrement the byte countdown. -/

namespace NativeRustcVmArm.Sumcheck.Gkr

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SumcheckOfGkrStep
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Sumcheck

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {claim : EW} {pt : Array EW}
  {n : Nat} {m0 : MachineData} {k : Nat}

/-- One successful round consumes one slot; the countdown selects the loop or success exit. -/
theorem tail_spec (hp : Placed code k)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpe : Spec (Labels.label NativeRustcVmArm.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hpre : GPre a s claim pt n m0) {i : Nat} {xs msg : Array EW} {s1 : TState}
    {m : MachineData} (hi : Mid a s claim pt n m0 i xs msg s1 m) :
    Eventually (step1 Host.exe)
      (fun st ↦ Goal a s claim pt n m0 k st ∨
        (st.pc = Host.addrOf (k + b3Offset) ∧ Inv a s claim pt n m0 (i + 1) st.data))
      ⟨m, Host.addrOf (k + b8Offset)⟩ := by
  have g := geo hpre
  have hS := g.ok.1
  have hlt := hi.lt
  have hm120 : (msg.toList.flatMap NativeRustcVm.ewBytes).length ≤ 120 := by
    have hc := g.ok.2.2.2.2.2.1
    unfold maxCount at hc
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hi.msz]
    omega
  have hxslen : xs.toList.length ≤ n := by simp [hi.xsz]; omega
  have hk8 : b8.IsInfixAt Host.prog (k + b8Offset) := b8_in_code.trans hp.1 (by simp [b8])
  have hk9 : b9.IsInfixAt Host.prog (k + b9Offset) := b9_in_code.trans hp.1 (by simp [b9])
  have hk10 : b10.IsInfixAt Host.prog (k + b10Offset) := b10_in_code.trans hp.1 (by simp [b10])
  have hl2 := hp.label (j := b3Offset) label_2_at
  -- Squeeze into the local option, which no longer holds the equality coordinate.
  have hwf := Bus.wf_frame (F := 256) hS (by native_decide) hi.fr.kept
  have hm : Match (Env.ofMachine m [(base m0 256, 256)]) frS m :=
    Bus.match_frame hS (by native_decide) (by native_decide) hi.fr.sp
  refine exec_then hk8 run_b8 hwf hm fun st5 hm5 hpc5 ↦ ?_
  obtain ⟨hfr5, hd5⟩ := frBlock hi.fr hS (by native_decide) (by native_decide) hm5 rfl rfl (by native_decide) (by native_decide)
  have hts5 : TStateAt st5.data.dmem (tG m0) a s1 := by rw [hd5]; exact hi.ts
  have hx0 : st5.data.regs.X0.toBitVec = base m0 256 + BitVec.ofNat 64 128 := hm5.regs .X0 _ rfl
  have hx1 : st5.data.regs.X1.toBitVec = tG m0 :=
    (hm5.regs .X1 _ rfl).trans (congrArg UInt64.toBitVec hi.regs.x24)
  have hr5 : Regs pt n m0 i st5.data := hi.regs.transfer (keepRegs hm hm5 (by native_decide))
  have hnext5 : (st5.data.regs.getXReg .X29).toBitVec = slG m0 + BitVec.ofNat 64 (24 * (i + 1)) := by
    rw [hm5.regs .X29 _ rfl]
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    change (m.regs.getXReg .X25).toBitVec + 24#64 = _
    rw [hi.regs.x25, Geo.add24_off]
  refine call_then hpc5 (hsq s1.sponge) (g.squeezePre hfr5 hts5 hx0 hx1) fun st6 hpc6 hpost6 ↦ ?_
  have hsv6 := hpost6.2.2.2
  obtain ⟨hfr6, hch6, hts6, hsl6, hloc6⟩ := g.afterSqueeze hfr5 hts5 hpost6 hx0 hx1 keepG_saved
  have hr6 : Regs pt n m0 i st6.data := hr5.transfer (fun r hr ↦ hsv6.1 r (loopRegs_saved hr))
  have hnext6 : (st6.data.regs.getXReg .X29).toBitVec = slG m0 + BitVec.ofNat 64 (24 * (i + 1)) :=
    (congrArg UInt64.toBitVec (hsv6.1 .X29 rfl)).trans hnext5
  have hxs6 := hsl6 xs.toList hxslen (by rw [hd5]; exact hi.xs)
  have hmsg6 := hloc6 (msg.toList.flatMap NativeRustcVm.ewBytes) hm120 (by rw [hd5]; exact hi.msg)
  -- The three challenge limbs go into slot `i`, before the call that updates the claim.
  let slot := slG m0 + BitVec.ofNat 64 (24 * i)
  let e := Env.ofMachine st6.data [(base m0 256, 256), (slot, 24)]
  have hwf6 : e.WF := Bus.wf_frame2 hS (by native_decide) hfr6.kept (g.slot_ok hlt).1 (g.slot_ok hlt).2
  have hm6 : Match e slotS st6.data := by
    have hm' := Bus.match_frame2 (r := .X25) (n := 24) hS (by native_decide) (by native_decide) hfr6.sp
    rwa [hr6.x25] at hm'
  refine exec_at hk9 run_b9 hwf6 hpc6 hm6 fun st7 hm7 hpc7 ↦ ?_
  have hnws := (g.slot_ok hlt).1.2
  have hWs : ∀ q, Written e (after b9 slotS) q → InRange slot 24 q := fun q hq ↦
    Written.inRange (r := 1) rfl hnws (by rw [after_eq run_b9]; native_decide) hq
  have hslot : ∀ q, InRange slot 24 q → InRange (slG m0) (24 * n) q := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := NativeRustcVm.InRange.exists hq
    exact g.slot_in hlt hj
  have hs7 := hm7.sameOutside hwf6
  have hk7 := hm7.kept hwf6
  have hfr7 : FrG m0 n st7.data := by
    refine Fr.ofBlockW hfr6 hm6 hm7 hwf6 rfl rfl ?_ rfl (by native_decide) g.hN slotsG8 ?_
    · intro r hr; exact nomatch hr
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      refine .inr ⟨by rcases hw with rfl | rfl | rfl <;> native_decide, fun b sz hb ↦ ?_⟩
      have hr1 : w.r = 1 := by rcases hw with rfl | rfl | rfl <;> rfl
      rw [hr1] at hb
      simp only [e, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine ⟨by rcases hw with rfl | rfl | rfl <;> native_decide, fun j hj ↦ .inl (g.slot_in hlt hj)⟩
  have hts7 := g.t_keep hs7 hk7 (fun q hq ↦ .inr (.inl (hslot q (hWs q hq)))) hts6
  have hmsg7 : NativeRustcVm.EWsAt st7.data.dmem (base m0 256 + BitVec.ofNat 64 8) msg.toList :=
    g.local_keep hfr6 (N' := 0) (by native_decide) (R := InRange (slG m0) (24 * n))
      (fun q hq ↦ .inl hq)
      (NativeRustcVm.SameOutside.mono hs7 fun q hq ↦ .inl (hslot q (hWs q hq))) (by omega) hmsg6
  have hch7 : NativeRustcVm.EWAt st7.data.dmem (base m0 256 + BitVec.ofNat 64 128) s1.sponge.squeeze.1 :=
    g.local_keep hfr6 (N' := 0) (by native_decide) (R := InRange (slG m0) (24 * n))
      (fun q hq ↦ .inl hq)
      (NativeRustcVm.SameOutside.mono hs7 fun q hq ↦ .inl (hslot q (hWs q hq)))
      (by rw [NativeRustcVm.length_ewBytes]; native_decide) hch6
  have hxs7 : NativeRustcVm.EWsAt st7.data.dmem (slG m0) (xs.push s1.sponge.squeeze.1).toList := by
    refine ewsAt_push (g.prefix_keep hlt (NativeRustcVm.SameOutside.mono hs7 hWs)
      (by simp [hi.xsz]) hxs6) ?_
    obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.1 hch6
    have w0 := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm7 (r := 1) (o := 0) rfl
      (by native_decide) (v := .load 0 128 8) (by native_decide)
    have w8 := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm7 (r := 1) (o := 8) rfl
      (by native_decide) (v := .load 0 136 8) (by native_decide)
    have w16 := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm7 (r := 1) (o := 16) rfl
      (by native_decide) (v := .load 0 144 8) (by native_decide)
    rw [NativeRustcVm.addr_add_zero] at w0
    rw [hi.xsz, NativeRustcVm.ewAt_iff]
    refine ⟨?_, ?_, ?_⟩
    · convert w0 using 1
      show s1.sponge.squeeze.1.c0 = UInt64.ofBitVec (Env.load _ 0 128 8)
      rw [NativeRustcVmArm.Sumcheck.load_word h0]
    · convert w8 using 1
      show s1.sponge.squeeze.1.c1 = UInt64.ofBitVec (Env.load _ 0 136 8)
      rw [NativeRustcVmArm.Sumcheck.load_word (by
        change NativeRustcVm.WordAt st6.data.dmem (base m0 256 + BitVec.ofNat 64 (128 + 8)) _
        simpa only [NativeRustcVm.addr_add_add] using h1)]
    · convert w16 using 1
      show s1.sponge.squeeze.1.c2 = UInt64.ofBitVec (Env.load _ 0 144 8)
      rw [NativeRustcVmArm.Sumcheck.load_word (by
        change NativeRustcVm.WordAt st6.data.dmem (base m0 256 + BitVec.ofNat 64 (128 + 16)) _
        simpa only [NativeRustcVm.addr_add_add] using h2)]
  have h0 : st7.data.regs.X0.toBitVec = cpG m0 :=
    (hm7.regs .X0 _ rfl).trans (congrArg UInt64.toBitVec hr6.x20)
  have h1 : st7.data.regs.X1.toBitVec = base m0 256 + BitVec.ofNat 64 8 := hm7.regs .X1 _ rfl
  have h2 : st7.data.regs.X2.toNat = cntG m0 := by
    exact congrArg BitVec.toNat ((hm7.regs .X2 _ rfl).trans (congrArg UInt64.toBitVec hr6.x23))
  have h3 : st7.data.regs.X3.toBitVec = base m0 256 + BitVec.ofNat 64 128 := hm7.regs .X3 _ rfl
  have hr7 : Regs pt n m0 i st7.data := hr6.transfer (keepRegs hm6 hm7 (by native_decide))
  have hnext7 : (st7.data.regs.getXReg .X29).toBitVec = slG m0 + BitVec.ofNat 64 (24 * (i + 1)) :=
    (hm7.regs .X29 (.reg .X29) rfl).trans hnext6
  refine call_then hpc7 hpe (g.polyEvalPre hfr7 h0 h1 h2 h3) fun st8 hpc8 hpost8 ↦ ?_
  have hsv8 := hpost8.2.2
  obtain ⟨hfr8, hc8, hsl8, hts8⟩ := g.afterPolyEval hfr7 hpost8 h0 keepG_saved
  have hr8 : Regs pt n m0 i st8.data := hr7.transfer (fun r hr ↦ hsv8.1 r (loopRegs_saved hr))
  have hnext8 : (st8.data.regs.getXReg .X29).toBitVec = slG m0 + BitVec.ofNat 64 (24 * (i + 1)) :=
    (congrArg UInt64.toBitVec (hsv8.1 .X29 rfl)).trans hnext7
  have hev : NativeRustcVm.EWAt st8.data.dmem (cpG m0) (polyEval msg s1.sponge.squeeze.1) := by
    unfold slice at hc8
    rw [h1, h2, h3, ← hi.msz, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hmsg7,
      NativeRustcVm.ewOf_of_ewAt hch7, Array.toArray_toList] at hc8
    exact hc8
  have hwf8 := Bus.wf_frame (F := 256) hS (by native_decide) hfr8.kept
  have hm8 : Match (Env.ofMachine st8.data [(base m0 256, 256)]) frS st8.data :=
    Bus.match_frame hS (by native_decide) (by native_decide) hfr8.sp
  refine exec_at hk10 run_b10 hwf8 hpc8 hm8 fun st9 hm9 hpc9 ↦ ?_
  obtain ⟨hfr9, hd9⟩ := frBlock hfr8 hS (by native_decide) (by native_decide) hm9 rfl rfl (by native_decide) (by native_decide)
  have hrun9 : RoundsG a s claim pt m0 st9.data.dmem (i + 1) := by
    rw [hd9]
    exact ⟨_, ⟨_, _, hi.run, by simp [hi.xsz], hsl8 _ (by simp [hi.xsz]; omega) hxs7, hts8 _ hts7⟩, hev⟩
  have hx19 : st9.data.regs.getXReg .X19 = m0.regs.X0 :=
    (UInt64.toBitVec_inj.mp (hm9.regs .X19 (.reg .X19) rfl)).trans hr8.x19
  have hx20 : st9.data.regs.getXReg .X20 = m0.regs.X2 :=
    (UInt64.toBitVec_inj.mp (hm9.regs .X20 (.reg .X20) rfl)).trans hr8.x20
  have hdec : (st8.data.regs.getXReg .X26).toBitVec - 24#64 = BitVec.ofNat 64 (24 * (n - (i + 1))) :=
    by rw [hr8.x26]; exact countdown_sub hlt
  have hb : ((st8.data.regs.getXReg .X26).toBitVec == 24#64) = (i + 1 == n) := by
    rw [← g.remaining_zero (show i + 1 ≤ n by omega), ← hdec]
    apply Bool.eq_iff_iff.2
    simp only [beq_iff_eq]
    constructor
    · intro he; rw [he, BitVec.sub_self]
    · intro he
      have h := BitVec.sub_add_cancel (st8.data.regs.getXReg .X26).toBitVec 24#64
      rw [he, BitVec.zero_add] at h
      exact h.symm
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, Sym.low_W64] at hpc9
  change st9.pc = (if !((st8.data.regs.getXReg .X26).toBitVec == 24#64) then _ else _) at hpc9
  rw [hb] at hpc9
  by_cases hlast : i + 1 = n
  · simp only [hlast, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc9
    exact Eventually.done _ (.inl (.inr ⟨hpc9, hfr9, hx19, hx20, hlast ▸ hrun9⟩))
  · have hb' : (i + 1 == n) = false := by simpa using hlast
    simp only [hb', Bool.not_false, ↓reduceIte] at hpc9
    refine Eventually.done _ (.inr ⟨hpc9.trans hl2, hfr9, by omega, ?_, hrun9⟩)
    refine ⟨hx19, hx20, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (UInt64.toBitVec_inj.mp (hm9.regs .X21 _ rfl)).trans hr8.x21
    · rw [hm9.regs .X22 _ rfl]
      simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
      change (st8.data.regs.getXReg .X22).toBitVec + 24#64 = _
      rw [hr8.x22, Geo.add24_off]
    · exact (UInt64.toBitVec_inj.mp (hm9.regs .X23 _ rfl)).trans hr8.x23
    · exact (UInt64.toBitVec_inj.mp (hm9.regs .X24 _ rfl)).trans hr8.x24
    · exact (hm9.regs .X25 _ rfl).trans hnext8
    · rw [hm9.regs .X26 _ rfl]
      simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
      exact hdec
    · have hn := m0.regs.X7.toNat_lt
      rw [← hpre.2] at hn
      change (st9.data.regs.getXReg .X27).toNat = _
      rw [← UInt64.toNat_toBitVec, hm9.regs .X27 _ rfl]
      simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
      change ((st8.data.regs.getXReg .X27).toBitVec + 1#64).toNat = _
      rw [BitVec.toNat_add, UInt64.toNat_toBitVec, hr8.x27]
      simp only [BitVec.toNat_ofNat]
      omega
    · exact (hm9.regs .X28 _ rfl).trans hr8.x28

end

end NativeRustcVmArm.Sumcheck.Gkr
