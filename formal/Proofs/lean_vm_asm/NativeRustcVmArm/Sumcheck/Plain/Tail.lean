module

public import Bridge.NativeRustcVmArm.Code.Vm.PolyEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import NativeRustcVmArm.Sumcheck.Plain.Head

/-! Squeeze the challenge, publish it, and update the mutable claim. -/
namespace NativeRustcVmArm.Sumcheck.Plain

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Sumcheck

set_option linter.concreteInstances false

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : EW} {m0 : MachineData} {k : Nat}

/-- `b5` squeezes to the former option slot, `b6` publishes all three limbs and evaluates the
polynomial into the claim, and `b7` advances the slot and decrements the byte count. -/
theorem tail_spec (hp : Placed code k)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpe : Spec (Labels.label NativeRustcVmArm.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hpre : SumcheckPlainPre a s c m0) {i : Nat} {xs msg : Array EW} {s1 : TState}
    {m : MachineData} (hi : Mid a s c m0 i xs msg s1 m) :
    Eventually (step1 Host.exe)
      (fun st ↦ Goal a s c m0 k st ∨ (st.pc = Host.addrOf (k + b3Offset) ∧ Inv a s c m0 (i + 1) st.data))
      ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have g := geo hpre
  have hS := g.ok.1
  have hlt := hi.lt
  have hm120 : (msg.toList.flatMap NativeRustcVm.ewBytes).length ≤ 120 := by
    have hc := g.ok.2.2.2.2.2.1
    unfold maxCount at hc
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hi.msz]
    omega
  have hxslen : xs.toList.length ≤ nP m0 := by simp [hi.xsz]; omega
  have hk5 := b5_in_code.trans hp.1 (by simp [b5])
  have hk6 := b6_in_code.trans hp.1 (by simp [b6])
  have hk7 := b7_in_code.trans hp.1 (by simp [b7])
  have hwf := Bus.wf_frame (F := 224) hS (by native_decide) hi.fr.kept
  have hm : Match (Env.ofMachine m [(fb m0, 224)]) frS m :=
    Bus.match_frame hS (by native_decide) (by native_decide) hi.fr.sp
  refine exec_then hk5 run_b5 hwf hm fun st5 hm5 hpc5 ↦ ?_
  obtain ⟨hfr5, hd5⟩ := frBlock hi.fr hS (by native_decide) (by native_decide) hm5 rfl rfl (by native_decide) (by native_decide)
  have hts5 : TStateAt st5.data.dmem (tP m0) a s1 := by rw [hd5]; exact hi.ts
  have hx0 : st5.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 128 := hm5.regs .X0 _ rfl
  have hx1 : st5.data.regs.X1.toBitVec = tP m0 :=
    (hm5.regs .X1 _ rfl).trans (congrArg UInt64.toBitVec hi.fixed.x22)
  have fixed5 := hi.fixed.of_match hm5 (by native_decide)
  have hnext5 : (st5.data.regs.getXReg .X25).toBitVec = slP m0 + BitVec.ofNat 64 (24 * (i + 1)) := by
    rw [hm5.regs .X25 _ rfl]
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    change (m.regs.getXReg .X23).toBitVec + 24#64 = _
    rw [hi.x23, Geo.add24_off]
  refine call_then hpc5 (hsq s1.sponge) (g.squeezePre hfr5 hts5 hx0 hx1) fun st6 hpc6 hpost6 ↦ ?_
  have hsv6 := hpost6.2.2.2
  obtain ⟨hfr6, hch6, hts6, hsl6, hloc6⟩ := g.afterSqueeze hfr5 hts5 hpost6 hx0 hx1 keepP_saved
  have fixed6 := fixed5.saved hsv6
  have hx23 : (st6.data.regs.getXReg .X23).toBitVec = slP m0 + BitVec.ofNat 64 (24 * i) := by
    rw [hsv6.1 .X23 rfl, regKeep hm5 rfl]; exact hi.x23
  have hx24 : (st6.data.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 (24 * (nP m0 - i)) := by
    rw [hsv6.1 .X24 rfl, regKeep hm5 rfl]; exact hi.x24
  have hnext6 := (congrArg UInt64.toBitVec (hsv6.1 .X25 rfl)).trans hnext5
  have hxs6 := hsl6 xs.toList hxslen (by rw [hd5]; exact hi.xs)
  have hmsg6 := hloc6 (msg.toList.flatMap NativeRustcVm.ewBytes) hm120 (by rw [hd5]; exact hi.msg)
  let slot := slP m0 + BitVec.ofNat 64 (24 * i)
  let env := Env.ofMachine st6.data [(fb m0, 224), (slot, 24)]
  have hwf6 : env.WF := Bus.wf_frame2 hS (by native_decide) hfr6.kept (g.slot_ok hlt).1 (g.slot_ok hlt).2
  have hm6 : Match env slotS st6.data := by
    have he := Bus.match_frame2 (r := .X23) (n := 24) hS (by native_decide) (by native_decide) hfr6.sp
    rwa [hx23] at he
  refine exec_at hk6 run_b6 hwf6 hpc6 hm6 fun st7 hm7 hpc7 ↦ ?_
  have hm7A : Match env (after b6 slotS) st7.data := by rw [after_eq run_b6]; exact hm7
  have hw6 : ∀ w ∈ (after b6 slotS).mem, w.r = 1 ∧ w.off + w.n ≤ 24 := by
    rw [after_eq run_b6]; native_decide
  have hslot : ∀ q, InRange slot 24 q → InRange (slP m0) (24 * nP m0) q := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := NativeRustcVm.InRange.exists hq
    exact g.slot_in hlt hj
  have hw7 : ∀ q, Written env (after b6 slotS) q → InRange slot 24 q := fun q hq ↦
    Written.inRange (r := 1) rfl (g.slot_ok hlt).1.2 hw6 hq
  have hfr7 : FrP m0 st7.data := by
    refine Fr.ofBlockW hfr6 hm6 hm7A hwf6 rfl (by rw [after_eq run_b6]; rfl) ?_ rfl
      (by native_decide) g.hN slotsP8 ?_
    · intro r hr
      simp only [keepP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [after_eq run_b6]
      rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩
    · intro w hw
      have ⟨hr, hle⟩ := hw6 w hw
      refine .inr ⟨by omega, fun b sz hb ↦ ?_⟩
      rw [hr] at hb
      change some (slot, 24) = some (b, sz) at hb
      cases hb
      exact ⟨hle, fun j hj ↦ .inl (g.slot_in hlt hj)⟩
  have hs7 : SameOutside st6.data.dmem st7.data.dmem (InRange slot 24) :=
    NativeRustcVm.SameOutside.mono (hm7A.sameOutside hwf6) hw7
  have hs7' : SameOutside st6.data.dmem st7.data.dmem (fun q ↦
      InRange (slP m0) (24 * nP m0) q ∨ InRange (stackBelow st6.data 0) 0 q) :=
    NativeRustcVm.SameOutside.mono hs7 (fun _ hq ↦ .inl (hslot _ hq))
  have hts7 := g.t_keep hs7 (hm7.kept hwf6) (fun q hq ↦ .inr (.inl (hslot q hq))) hts6
  have hmsg7 : NativeRustcVm.EWsAt st7.data.dmem (fb m0 + BitVec.ofNat 64 8) msg.toList :=
    g.local_keep hfr6 (by native_decide) (fun _ hq ↦ .inl hq) hs7' (by omega) hmsg6
  have hch7 : NativeRustcVm.EWAt st7.data.dmem (fb m0 + BitVec.ofNat 64 128) s1.sponge.squeeze.1 :=
    g.local_keep hfr6 (by native_decide) (fun _ hq ↦ .inl hq) hs7'
      (by rw [NativeRustcVm.length_ewBytes]; native_decide) hch6
  have hxs7 : NativeRustcVm.EWsAt st7.data.dmem (slP m0) (xs.push s1.sponge.squeeze.1).toList := by
    refine ewsAt_push (g.prefix_keep hlt hs7 (by simp [hi.xsz]) hxs6) ?_
    obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp hch6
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
      rw [NativeRustcVmArm.Sumcheck.load_word (v := s1.sponge.squeeze.1.c1) (by
        change NativeRustcVm.WordAt st6.data.dmem (fb m0 + BitVec.ofNat 64 (128 + 8)) _
        rw [← NativeRustcVm.addr_add_add]; exact h1)]
    · convert w16 using 1
      show s1.sponge.squeeze.1.c2 = UInt64.ofBitVec (Env.load _ 0 144 8)
      rw [NativeRustcVmArm.Sumcheck.load_word (v := s1.sponge.squeeze.1.c2) (by
        change NativeRustcVm.WordAt st6.data.dmem (fb m0 + BitVec.ofNat 64 (128 + 16)) _
        rw [← NativeRustcVm.addr_add_add]; exact h2)]
  have h0 : st7.data.regs.X0.toBitVec = cpP m0 :=
    (hm7.regs .X0 _ rfl).trans (congrArg UInt64.toBitVec fixed6.x20)
  have h1 : st7.data.regs.X1.toBitVec = fb m0 + BitVec.ofNat 64 8 := hm7.regs .X1 _ rfl
  have h2 : st7.data.regs.X2.toNat = cntP m0 :=
    congrArg BitVec.toNat ((hm7.regs .X2 _ rfl).trans (congrArg UInt64.toBitVec fixed6.x21))
  have h3 : st7.data.regs.X3.toBitVec = fb m0 + BitVec.ofNat 64 128 := hm7.regs .X3 _ rfl
  have fixed7 := fixed6.of_match hm7 (by native_decide)
  have hx247 := (hm7.regs .X24 (.reg .X24) rfl).trans hx24
  have hnext7 := (hm7.regs .X25 (.reg .X25) rfl).trans hnext6
  refine call_then hpc7 hpe (g.polyEvalPre hfr7 h0 h1 h2 h3) fun st8 hpc8 hpost8 ↦ ?_
  have hsv8 := hpost8.2.2
  obtain ⟨hfr8, hc8, hsl8, hts8⟩ := g.afterPolyEval hfr7 hpost8 h0 keepP_saved
  have fixed8 := fixed7.saved hsv8
  have hnext8 := (congrArg UInt64.toBitVec (hsv8.1 .X25 rfl)).trans hnext7
  have hx248 := (congrArg UInt64.toBitVec (hsv8.1 .X24 rfl)).trans hx247
  have hev : NativeRustcVm.EWAt st8.data.dmem (cpP m0) (polyEval msg s1.sponge.squeeze.1) := by
    unfold slice at hc8
    rw [h1, h2, h3, ← hi.msz, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hmsg7,
      NativeRustcVm.ewOf_of_ewAt hch7, Array.toArray_toList] at hc8
    exact hc8
  have hwf8 := Bus.wf_frame (F := 224) hS (by native_decide) hfr8.kept
  have hm8 : Match (Env.ofMachine st8.data [(fb m0, 224)]) frS st8.data :=
    Bus.match_frame hS (by native_decide) (by native_decide) hfr8.sp
  refine exec_at hk7 run_b7 hwf8 hpc8 hm8 fun st9 hm9 hpc9 ↦ ?_
  obtain ⟨hfr9, hd9⟩ := frBlock hfr8 hS (by native_decide) (by native_decide) hm9 rfl rfl (by native_decide) (by native_decide)
  have hrun9 : RoundsP a s c m0 st9.data.dmem (i + 1) := by
    rw [hd9]
    exact ⟨_, ⟨_, _, hi.run, by simp [hi.xsz], hsl8 _ (by simp [hi.xsz]; omega) hxs7, hts8 _ hts7⟩, hev⟩
  have fixed9 := fixed8.of_match hm9 (by native_decide)
  have hdec : (st8.data.regs.getXReg .X24).toBitVec - 24#64 = BitVec.ofNat 64 (24 * (nP m0 - (i + 1))) := by
    rw [hx248]; exact countdown_sub hlt
  have hb : ((st8.data.regs.getXReg .X24).toBitVec == 24#64) = (i + 1 == nP m0) := by
    rw [← g.remaining_zero (show i + 1 ≤ nP m0 by omega), ← hdec]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro he; rw [he, BitVec.sub_self]
    · intro he
      simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using congrArg (· + 24#64) he
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, Sym.low_W64] at hpc9
  change st9.pc = (if !((st8.data.regs.getXReg .X24).toBitVec == 24#64) then _ else _) at hpc9
  rw [hb] at hpc9
  by_cases hlast : i + 1 = nP m0
  · simp only [hlast, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc9
    exact .done _ (.inl (.inr ⟨hpc9, hfr9, fixed9, hlast ▸ hrun9⟩))
  · have hb' : (i + 1 == nP m0) = false := by simpa using hlast
    simp only [hb', Bool.not_false, ↓reduceIte] at hpc9
    refine .done _ (.inr ⟨hpc9.trans (hp.label (j := b3Offset) label_2_at), hfr9, by omega, fixed9,
      (hm9.regs .X23 _ rfl).trans hnext8, ?_, hrun9⟩)
    rw [hm9.regs .X24 _ rfl]
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    exact hdec

end

end NativeRustcVmArm.Sumcheck.Plain
