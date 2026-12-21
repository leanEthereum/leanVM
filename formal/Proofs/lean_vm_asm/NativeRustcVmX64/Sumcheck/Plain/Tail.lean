module

public import NativeRustcVmX64.Sumcheck.Plain.Head
public import Bridge.NativeRustcVmX64.Code.Vm.PolyEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain.Names

/-!
# `sumcheck` with `sumcheck_plain`'s closure: a round's challenge and claim (x86-64)

From `b4` (`Mid`): `squeeze` the challenge, `b5` stores it in slot `i` and calls `poly_eval` for
the next claim, `b6` goes back to the loop's head, or on to `.L5` after the last round
(`tail_spec`).
-/

namespace NativeRustcVmX64.Sumcheck.Plain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Sumcheck

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {x : EW} {m0 : MachineData} {k : Nat}

/-- Between the squeeze and the slot store, the two moved registers carry count and message. -/
private structure Squeezed (m0 : MachineData) (i : Nat) (xs msg : Array EW) (s1 : TState)
    (a : NativeRustcVm.Region) (m : MachineData) : Prop where
  fr : FrP m0 8 m
  spills : Spills m0 m
  rbx : reg m .rbx = off (slP m0) (24 * i)
  rbp : reg m .rbp = reg m0 .rcx
  r12 : reg m .r12 = off (fP m0) 72
  r13 : reg m .r13 = tP m0
  r14 : reg m .r14 = off (fP m0) 40
  r15 : reg m .r15 = BitVec.ofNat 64 (24 * i)
  challenge : NativeRustcVm.EWAt m.dmem (off (fP m0) 40) s1.sponge.squeeze.1
  xs : NativeRustcVm.EWsAt m.dmem (slP m0) xs.toList
  msg : NativeRustcVm.EWsAt m.dmem (off (fP m0) 72) msg.toList
  ts : TStateAt m.dmem (tP m0) a { s1 with sponge := s1.sponge.squeeze.2 }

private theorem squeezeRound (hp : Placed code k)
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel)
      (SqueezePre sp) (SqueezePost sp))
    (hpre : SumcheckPlainPre a s x m0) {i : Nat} {xs msg : Array EW} {s1 : TState}
    {m : MachineData} (hi : Mid a s x m0 i xs msg s1 m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b5Offset) ∧
      Squeezed m0 i xs msg s1 a st.data) ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  have g := geo hpre
  have hlt := hi.lt
  have hc5 := g.cnt5
  have hmsg : (msg.toList.flatMap NativeRustcVm.ewBytes).length ≤ 120 := by
    rw [NativeRustcVm.length_ewsBytes]; simp [hi.msz]; omega
  let env := envB m0 m (Host.addrOf (k + b4Offset + b4.length)).toBitVec
  have hwf := wf_envB hpre hi.fr (Host.addrOf (k + b4Offset + b4.length)).toBitVec
  refine exec_then (infix_of b4_in_code (by simp [b4]) hp) exit_b4 hwf (fun _ _ ↦ rfl)
    (match_bodyS hi.fr _) fun st5 hm5 hpc5 ↦ ?_
  obtain ⟨hmid5, hw5, hdi, hsi, hbx, h14, hbp, h12, hk5⟩ := ok_b4
  have hin5 := writesIn_of_mid hmid5
  have hs5 : NativeRustcVm.SameOutside m.dmem st5.data.dmem (NativeRustcVm.InRange (fP m0) 240) :=
    sameOutside_low hwf hm5 (r := 0) rfl (hi := 240) (by omega) fun w hw ↦
      ⟨(hw5 w hw).1, by have := (hw5 w hw).2; omega⟩
  have hf5 : FrP m0 0 st5.data :=
    g.block hi.fr hwf hm5 hmid5 hs5 fun _ hq ↦ .inl (g.ctx.inRange_frame hq)
  have ts5 := g.t_keep hs5 (hm5.kept hwf) (fun _ hq ↦ .inl (g.ctx.inRange_frame hq)) hi.ts
  have xs5 := g.sl_keep hs5 (fun _ hq ↦ g.not_sl_stack (g.ctx.inRange_frame hq))
    (by simp [hi.xsz]; omega) hi.xs
  have msg5 := keep_frame hwf hm5 hin5 (o := 72) (by omega)
    (fun w hw _ ↦ .inl (by have := (hw5 w hw).2; omega)) hi.msg
  have spills5 := hi.spills.keep fun o w hlo hhi hw ↦ keepW hwf hm5 hin5 (o := o) (by omega)
    (fun z hz _ ↦ .inl (by have := (hw5 z hz).2; omega)) hw
  have rdi : reg st5.data .rdi = off (fP m0) 40 := (hm5.regs .rdi _ hdi).trans (eval_ptr0 40)
  have rsi : reg st5.data .rsi = tP m0 := (hm5.regs .rsi _ hsi).trans hi.regs.r13
  have rbx : reg st5.data .rbx = off (slP m0) (24 * i) := by
    have hload : env.load 0 32 8 = slP m0 := load_ofMachine (o := 32) rfl hi.spills.slots
    rw [show reg st5.data .rbx = slotPtr.eval env from hm5.regs .rbx _ hbx]
    simp only [slotPtr, Sym.eval, hload, BinOp.apply, low_W64, ext_W64]
    change slP m0 + reg m .r15 = _
    rw [hi.regs.r15]
  refine call_then hpc5 (hsq s1.sponge) (g.squeezePre hf5 (So := 40) (by omega) (by omega) ts5 rdi rsi)
    fun st6 hpc6 hrsp6 hpost6 ↦ ?_
  obtain ⟨hf6, hw6, ts6, hsl6, hloc6⟩ := g.afterSqueeze hf5 (So := 40) (by omega) ts5 hpost6 hrsp6 rdi rsi
  have hsv := hpost6.2.2.2
  have spills6 := spills5.keep fun o w hlo hhi hw ↦ hloc6 o (NativeRustcVm.wordBytes w) hlo
    (by rw [NativeRustcVm.length_wordBytes]; omega) (.inl (by rwa [NativeRustcVm.length_wordBytes])) hw
  have msg6 := hloc6 72 _ (by omega) (by omega) (.inr (by omega)) msg5
  have xs6 := hsl6 xs.toList (by simp [hi.xsz]; omega) xs5
  refine .done _ ⟨hpc6.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b4_next),
    hf6, spills6, (hsv.1 .rbx rfl).trans rbx, (hsv.1 .rbp rfl).trans ((hm5.regs .rbp _ hbp).trans hi.regs.r12),
    (hsv.1 .r12 rfl).trans ((hm5.regs .r12 _ h12).trans hi.regs.rbx),
    (hsv.1 .r13 rfl).trans ((hm5.regs .r13 _ (Keeps.reg hk5 (by simp))).trans hi.regs.r13),
    (hsv.1 .r14 rfl).trans ((hm5.regs .r14 _ h14).trans (eval_ptr0 40)),
    (hsv.1 .r15 rfl).trans ((hm5.regs .r15 _ (Keeps.reg hk5 (by simp))).trans hi.regs.r15),
    hw6, xs6, msg6, ts6⟩

private theorem evaluateRound (hp : Placed code k)
    (hpe : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hpre : SumcheckPlainPre a s x m0) {i : Nat} {xs msg : Array EW} {s1 : TState} {m m' : MachineData}
    (hi : Mid a s x m0 i xs msg s1 m) (hs : Squeezed m0 i xs msg s1 a m') :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b6Offset) ∧ FrP m0 8 st.data ∧
      Spills m0 st.data ∧ Regs m0 i st.data ∧ RoundsP a s x m0 st.data.dmem (i + 1))
      ⟨m', Host.addrOf (k + b5Offset)⟩ := by
  have g := geo hpre
  have hlt := hi.lt
  have hc5 := g.cnt5
  have hmsg : (msg.toList.flatMap NativeRustcVm.ewBytes).length ≤ 120 := by
    rw [NativeRustcVm.length_ewsBytes]; simp [hi.msz]; omega
  obtain ⟨⟨hslm, hslnw⟩, hslA⟩ := g.slot_ok hlt hs.fr.frame.kept
  let env := frameEnv m0 m' 240 [(off (slP m0) (24 * i), 24)] (fun _ ↦ 0)
    (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  have hwf : env.WF :=
    frame_wf ⟨g.ctx.mapped_frame hs.fr.frame.kept, g.ctx.noWrap_frame⟩
      (fun z hz ↦ by rw [List.mem_singleton] at hz; subst hz; exact ⟨hslm, hslnw⟩)
      (List.pairwise_pair.mpr hslA)
  have hm : Match env slotS m' :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hs.fr.frame.rsp_eval, known_ptr rfl hs.rbx, trivial⟩
      trivial trivial trivial
  refine exec_then (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hwf (fun _ _ ↦ rfl) hm
    fun st7 hm7 hpc7 ↦ ?_
  obtain ⟨hmid7, hw7, hW0, hW8, hW16, hdi, hsi, hdx, hcx, hbx, hbp, h12, hk7⟩ := ok_b5
  have hin7 := writesIn_of_mid hmid7
  have hso7 : NativeRustcVm.SameOutside m'.dmem st7.data.dmem (fun q ↦
      NativeRustcVm.InRange (fP m0) 240 q ∨ NativeRustcVm.InRange (off (slP m0) (24 * i)) 24 q) :=
    fun q hq ↦ hm7.get?_mem0 hwf fun hw ↦ hq (written_frame_hi hslnw le_rfl g.ctx.noWrap_frame
      (fun w hw' ↦ (hw7 w hw').imp (fun h ↦ ⟨h.1, by omega⟩) id) hw)
  have hf7 : FrP m0 0 st7.data :=
    g.block hs.fr hwf hm7 hmid7 hso7 fun _ hq ↦ hq.elim (.inl ∘ g.ctx.inRange_frame)
      (fun h ↦ .inr (.inr (.inl (g.slot_in hlt h))))
  have hmiss : ∀ o, 8 ≤ o → ∀ w ∈ (after b5 slotS).mem, w.r = 0 → w.off + w.n ≤ o := by
    intro o ho w hw hreg
    rcases hw7 w hw with h | h <;> omega
  have ts7 := g.t_keep hso7 (hm7.kept hwf)
    (fun _ hq ↦ hq.elim (.inl ∘ g.ctx.inRange_frame) (.inr ∘ g.slot_in hlt)) hs.ts
  have msg7 := keep_frame hwf hm7 hin7 (o := 72) (by omega)
    (fun w hw hr ↦ .inl (hmiss 72 (by omega) w hw hr)) hs.msg
  have challenge7 := keep_frame hwf hm7 hin7 (o := 40) (by simp [NativeRustcVm.length_ewBytes])
    (fun w hw hr ↦ .inl (hmiss 40 (by omega) w hw hr)) hs.challenge
  have spills7 := hs.spills.keep fun o w hlo hhi hw ↦ keepW hwf hm7 hin7 (o := o) (by omega)
    (fun z hz hr ↦ .inl (hmiss o hlo z hz hr)) hw
  have xs7 : NativeRustcVm.EWsAt st7.data.dmem (slP m0) (xs.push s1.sponge.squeeze.1).toList := by
    refine ewsAt_push (g.prefix_keep hlt hso7 (fun _ hq ↦ hq.elim
      (fun h ↦ .inr (g.not_sl_stack (g.ctx.inRange_frame h))) .inl) (by simp [hi.xsz]) hs.xs) ?_
    rw [hi.xsz, ← off_zero (b := off (slP m0) (24 * i))]
    obtain ⟨hw0, hw1, hw2⟩ := ewAt_iff.mp hs.challenge
    refine ewAt_written hm7 (r := 1) (o := 0) rfl (by omega) hW0 hW8 hW16 ?_ ?_ ?_
    · exact load_ofMachine (o := 40) rfl hw0
    · exact load_ofMachine (o := 48) rfl (by rwa [off_off] at hw1)
    · exact load_ofMachine (o := 56) rfl (by rwa [off_off] at hw2)
  have hload : env.load 0 16 8 = cp m0 := load_ofMachine (o := 16) rfl hs.spills.claim
  have rdi : reg st7.data .rdi = cp m0 := (hm7.regs .rdi _ hdi).trans hload
  have rsi : reg st7.data .rsi = off (fP m0) 72 := (hm7.regs .rsi _ hsi).trans hs.r12
  have rdx : (reg st7.data .rdx).toNat = cntP m0 := by
    rw [show reg st7.data .rdx = reg m0 .rcx from (hm7.regs .rdx _ hdx).trans hs.rbp]
  have rcx : reg st7.data .rcx = off (fP m0) 40 := (hm7.regs .rcx _ hcx).trans hs.r14
  have regs7 : Regs m0 i st7.data := ⟨(hm7.regs .rbx _ hbx).trans hs.r12,
    (hm7.regs .rbp _ hbp).trans hload, (hm7.regs .r12 _ h12).trans hs.rbp,
    (hm7.regs .r13 _ (Keeps.reg hk7 (by simp))).trans hs.r13,
    (hm7.regs .r15 _ (Keeps.reg hk7 (by simp))).trans hs.r15⟩
  refine call_then hpc7 hpe (g.polyEvalPre hf7 (Mo := 72) (So := 40) (by omega) (by omega)
    (by omega) (by omega) rdi rsi rdx rcx) fun st8 hpc8 hrsp8 hpost8 ↦ ?_
  obtain ⟨hf8, hew, hsl8, hts8, hloc8⟩ := g.afterPolyEval hf7 hpost8 hrsp8 rdi
  have spills8 := spills7.keep fun o w hlo hhi hw ↦ hloc8 o (NativeRustcVm.wordBytes w) hlo
    (by rw [NativeRustcVm.length_wordBytes]; omega) hw
  have regs8 := regs7.keep fun r hr ↦ hpost8.2.2.1 r
    (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
  rw [rcx, NativeRustcVm.ewOf_of_ewAt challenge7] at hew
  unfold slice at hew
  rw [rsi, rdx, show cntP m0 = msg.toList.length by simp [hi.msz], NativeRustcVm.ewsOf_of_ewsAt msg7] at hew
  refine .done _ ⟨hpc8.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b5_next),
    hf8, spills8, regs8, _, hew, xs.push s1.sponge.squeeze.1, _, hi.run, by simp [hi.xsz],
    hsl8 _ (by simp [hi.xsz]; omega) xs7, hts8 _ ts7⟩

/-- The round's challenge and claim, followed by either the next iteration or the exit. -/
theorem tail_spec (hp : Placed code k)
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpe : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hpre : SumcheckPlainPre a s x m0) {i : Nat} {xs msg : Array EW} {s1 : TState}
    {m : MachineData} (hi : Mid a s x m0 i xs msg s1 m) :
    Eventually (step1 Host.exe) (fun st ↦ Goal a s x m0 k st ∨
      (st.pc = Host.addrOf (k + b2Offset) ∧ Inv a s x m0 (i + 1) st.data))
      ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  refine (squeezeRound hp hsq hpre hi).bind fun st6 ⟨hpc6, hs⟩ ↦ ?_
  obtain ⟨d6, pc6⟩ := st6
  simp only at hpc6
  subst hpc6
  refine (evaluateRound hp hpe hpre hi hs).bind fun st8 ⟨hpc8, hf8, hs8, hr8, hrun8⟩ ↦ ?_
  obtain ⟨d8, pc8⟩ := st8
  simp only at hpc8 hf8 hs8 hr8 hrun8
  subst hpc8
  have g := geo hpre
  have hlt := hi.lt
  have hwf := wf_envB hpre hf8 0
  refine exec_then (infix_of b6_in_code (by simp [b6]) hp) exit_b6 hwf nofun (match_bodyS hf8 _)
    fun st9 hm9 hpc9 ↦ ?_
  obtain ⟨hmid9, hmem9, h15, hk9⟩ := ok_b6
  have hd9 : st9.data.dmem = d8.dmem := hm9.dmem_eq hwf hmem9
  have hf9 : FrP m0 8 st9.data := g.block hf8 hwf hm9 hmid9 (R := fun _ ↦ False)
    (fun _ _ ↦ by rw [hd9]) (fun _ h ↦ h.elim)
  have hstep : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg d8 .r15) = BitVec.ofNat 64 (24 * (i + 1)) := by
    rw [hr8.r15]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_comm (BitVec.ofNat 64 24),
      ← BitVec.ofNat_add, Nat.mul_succ]
  have hload : (envB m0 d8 0).load 0 24 8 = BitVec.ofNat 64 (24 * nP m0) :=
    load_ofMachine (o := 24) rfl hs8.stop
  have hc : c6.eval (envB m0 d8 0) = !(i + 1 == nP m0) := by
    simp only [c6, SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs, hload, hstep]
    rw [BEq.comm, g.slotIndex_eq_end hlt]
  simp only [PcOk, hc] at hpc9
  have hrun9 : RoundsP a s x m0 st9.data.dmem (i + 1) := by rwa [hd9]
  have hrbp := (hm9.regs .rbp _ (Keeps.reg hk9 (by simp))).trans hr8.rbp
  by_cases hlast : i + 1 = nP m0
  · simp only [hlast, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc9
    have hnext : Host.addrOf (k + (b6Offset + b6.length)) = Host.addrOf (k + b7Offset) :=
      congrArg (fun j ↦ Host.addrOf (k + j)) b6_next
    refine .done _ (.inl (.inr ⟨hpc9.trans (by rw [Nat.add_assoc]; exact hnext), hf9,
      by rw [hd9]; exact hs8.out, hrbp, ?_⟩))
    rwa [hlast] at hrun9
  · have hb : (i + 1 == nP m0) = false := by simpa using hlast
    simp only [hb, Bool.not_false, ↓reduceIte] at hpc9
    refine .done _ (.inr ⟨hpc9.trans (hp.label label_2_at), hf9, by omega, ?_, ?_, hrun9⟩)
    · exact ⟨by rw [hd9]; exact hs8.out, by rw [hd9]; exact hs8.claim,
        by rw [hd9]; exact hs8.stop, by rw [hd9]; exact hs8.slots⟩
    · exact ⟨(hm9.regs .rbx _ (Keeps.reg hk9 (by simp))).trans hr8.rbx, hrbp,
        (hm9.regs .r12 _ (Keeps.reg hk9 (by simp))).trans hr8.r12,
        (hm9.regs .r13 _ (Keeps.reg hk9 (by simp))).trans hr8.r13, (hm9.regs .r15 _ h15).trans hstep⟩

end

end NativeRustcVmX64.Sumcheck.Plain
