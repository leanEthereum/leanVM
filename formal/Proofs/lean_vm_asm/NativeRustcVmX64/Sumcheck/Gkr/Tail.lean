module

public import NativeRustcVmX64.Sumcheck.Gkr.Head

/-! Squeeze the challenge, write it to the slot, and update the caller's claim. -/

namespace NativeRustcVmX64.Sumcheck.Point

open NativeRustcX64 hiding Mapped Apart NoWrap InRange SameOutside
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Sumcheck
open NativeRustcVm (EWAt EWsAt WordAt Mapped Apart NoWrap InRange SameOutside)

public section

variable [Host] {v : Variant} {k : Nat} {a : NativeRustcVm.Region} {s : TState} {x : EW}
  {pt : Array EW} {n i : Nat} {m0 m : MachineData} {xs msg : Array EW} {s1 : TState}

abbrev afterS (v : Variant) : Reg64 := v.choose .r14 .rbp

omit [Host] in
private lemma afterS_cs (v : Variant) : calleeSaved (afterS v) = true := by cases v <;> native_decide

/-- The challenge is still in the frame and R13 is the current destination slot. -/
structure Challenged (v : Variant) (a : NativeRustcVm.Region) (n i : Nat) (m0 : MachineData)
    (xs msg : Array EW) (s1 : TState) (m : MachineData) : Prop where
  fr : Fr v m0 n 8 m
  words : Words v m0 n m.dmem
  opt : reg m .rbx = off (f m0) 56
  msgReg : reg m (afterS v) = off (f m0) 88
  claim : reg m (claimR v) = cp m0
  index : reg m (indexR v) = BitVec.ofNat 64 i
  offset : reg m (offsetR v) = BitVec.ofNat 64 (24 * i)
  slot : reg m .r13 = off (sl v m0) (24 * i)
  challenge : EWAt m.dmem (off (f m0) 56) s1.sponge.squeeze.1
  xs : EWsAt m.dmem (sl v m0) xs.toList
  msg : EWsAt m.dmem (off (f m0) 88) msg.toList
  ts : TStateAt m.dmem (t m0) a { s1 with sponge := s1.sponge.squeeze.2 }

private theorem squeeze_spec (hp : Pinned v k) (h : Input v a s x pt n m0)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hi : Mid v a s x pt n m0 i xs msg s1 m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = pc v k 9 ∧ Challenged v a n i m0 xs msg s1 st.data)
      ⟨m, pc v k 8⟩ := by
  have g := h.g
  have hni := hi.lt
  have hwf := wfB (ret := callRet v k 8) h hi.fr.frame.kept
  refine exec_then (block_at hp 8) (exit_b8 v) hwf (fun _ _ ↦ rfl) (matchB hi.fr) fun st hm hpc ↦ ?_
  obtain ⟨hok, hmem, hdi, hsi, hsl, hmreg, hk⟩ := ok_b8 v
  have hlen : 88 + (msg.toList.flatMap NativeRustcVm.ewBytes).length ≤ F := by
    rw [NativeRustcVm.length_ewsBytes]; simp only [Array.length_toList, hi.msgSize]
    change 88 + 24 * count v m0 ≤ 256
    have := g.cnt5; omega
  obtain ⟨hf, hs⟩ := local_block h hi.fr hwf hm hok (fun w hw ↦
    ⟨(hmem w hw).1, (hmem w hw).2.trans (by native_decide)⟩)
  have t' := g.t_keep hs (hm.kept hwf) (fun _ hq ↦ .inl (g.ctx.inRange_frame hq)) hi.ts
  have xs' := g.sl_keep hs (fun _ hq ↦ g.not_sl_stack (g.ctx.inRange_frame hq)) (by simp [hi.xsSize]; omega) hi.xs
  have hw := hi.words.block hwf hm (writesIn_of_mid hok) (fun w hw _ ↦ Or.inl (hmem w hw).2)
  have msg' := keep_frame hwf hm (writesIn_of_mid hok) (o := 88) (by omega)
    (fun w hw _ ↦ Or.inl ((hmem w hw).2.trans (by native_decide))) hi.msg
  have hdi' := (hm.regs .rdi _ hdi).trans hi.regs.opt
  have hsi' := (hm.regs .rsi _ hsi).trans hi.tReg
  have hm' := (hm.regs _ _ hmreg).trans hi.regs.msg
  have hsl' : reg st.data .r13 = off (sl v m0) (24 * i) := by
    refine (hm.regs .r13 _ hsl).trans ?_
    change BinOp.apply .add .W64 ((slotsSym v).eval (envB v m0 m (callRet v k 8))) (reg m (offsetR v)) = _
    rw [slots_eval h hi.fr hi.words, hi.regs.offset]
    rfl
  have hre : ∀ r ∈ [.rbx, claimR v, indexR v, offsetR v], reg st.data r = reg m r :=
    fun r hr ↦ hm.regs r _ (Keeps.reg hk hr)
  refine call_then hpc (hsq s1.sponge) (g.squeezePre hf (by native_decide) (by native_decide) t' hdi' hsi')
    fun st' hpc' hsp hp' ↦ ?_
  obtain ⟨hf', hr, ht', hxs', hloc⟩ := g.afterSqueeze hf (by native_decide) t' hp' hsp hdi' hsi'
  have hreg : ∀ r ∈ [.rbx, claimR v, indexR v, offsetR v], reg st'.data r = reg m r := by
    intro r hr
    have hcs : calleeSaved r = true := by
      cases v <;> exact (by decide : ∀ r ∈ [.rbx, claimR _, indexR _, offsetR _], calleeSaved r = true) r hr
    exact (hp'.2.2.2.1 r hcs).trans (hre r hr)
  refine .done _ ⟨hpc'.trans (next_pc v k 8), hf', ?_, (hreg .rbx (by simp)).trans hi.regs.opt,
    (hp'.2.2.2.1 _ (afterS_cs v)).trans hm', (hreg _ (by simp)).trans hi.regs.claim,
    (hreg _ (by simp)).trans hi.regs.index, (hreg _ (by simp)).trans hi.regs.offset,
    (hp'.2.2.2.1 .r13 rfl).trans hsl', hr, hxs' xs.toList (by simp [hi.xsSize]; omega) xs',
    hloc 88 _ (by native_decide) hlen (Or.inr (by native_decide)) msg', ht'⟩
  exact hw.keep (fun o w ho hon hb ↦ hloc o (NativeRustcVm.wordBytes w) ho
    (by rw [NativeRustcVm.length_wordBytes]; change o + 8 ≤ 256; omega)
    (Or.inl (by rw [NativeRustcVm.length_wordBytes]; omega)) hb)

/-- The writes of `poly_eval` complete the round. The loop counters still describe the old index. -/
structure Evaluated (v : Variant) (a : NativeRustcVm.Region) (s : TState) (x : EW) (pt : Array EW)
    (n i : Nat) (m0 m : MachineData) : Prop where
  fr : Fr v m0 n 8 m
  words : Words v m0 n m.dmem
  regs : Regs v m0 i m
  run : ∃ c, EWAt m.dmem (cp m0) c ∧ Run v a s x pt m0 m.dmem (i + 1) c

private theorem eval_spec (hp : Pinned v k) (h : Input v a s x pt n m0)
    (hpe : Spec (Labels.label NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hi : Mid v a s x pt n m0 i xs msg s1 m) {d : MachineData}
    (hc : Challenged v a n i m0 xs msg s1 d) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = pc v k 10 ∧ Evaluated v a s x pt n i m0 st.data)
      ⟨d, pc v k 9⟩ := by
  have g := h.g
  have hni := hi.lt
  obtain ⟨hmapped, hapart⟩ := g.slot_ok hi.lt hc.fr.frame.kept
  let ds := off (sl v m0) (24 * i)
  let env := envX m0 d ds 24 (callRet v k 9)
  have hwf : env.WF := frame_wf ⟨g.ctx.mapped_frame hc.fr.frame.kept, g.ctx.noWrap_frame⟩
    (fun u hu ↦ by rw [List.mem_singleton] at hu; subst u; exact hmapped) (List.pairwise_pair.mpr hapart)
  have hinit : Match env slotS d := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hc.fr.frame.rsp_eval, known_ptr rfl hc.slot, trivial⟩ trivial trivial trivial
  refine exec_then (block_at hp 9) (exit_b9 v) hwf (fun _ _ ↦ rfl) hinit fun st hm hpc ↦ ?_
  obtain ⟨hok, hmem, hw0, hw1, hw2, hdi, hsi, hdx, hcx, hmsg, hk⟩ := ok_b9 v
  have hs : SameOutside d.dmem st.data.dmem (fun q ↦ InRange (f m0) F q ∨ InRange ds 24 q) :=
    fun q hn ↦ hm.get?_mem0 hwf fun hw ↦ hn (written_frame_hi hmapped.2 le_rfl g.ctx.noWrap_frame
      (fun w hw' ↦ (hmem w hw').imp (fun h ↦ ⟨h.1, h.2.trans (by native_decide)⟩) id) hw)
  have hf := g.block hc.fr hwf hm hok hs (fun q hq ↦ hq.elim (fun h ↦ .inl (g.ctx.inRange_frame h))
    fun h ↦ .inr (.inr (.inl (g.slot_in hi.lt h))))
  have hmiss : ∀ w ∈ (after (b v 9) slotS).mem, w.r = 0 → w.off + w.n ≤ 8 := by
    intro w hw hr
    rcases hmem w hw with hh | hh
    · exact hh.2
    · omega
  have hlen : 88 + (msg.toList.flatMap NativeRustcVm.ewBytes).length ≤ F := by
    rw [NativeRustcVm.length_ewsBytes]; simp only [Array.length_toList, hi.msgSize]
    change 88 + 24 * count v m0 ≤ 256
    have := g.cnt5; omega
  have hc' : EWAt st.data.dmem (off (f m0) 56) s1.sponge.squeeze.1 :=
    keep_frame hwf hm (writesIn_of_mid hok) (o := 56) (bs := NativeRustcVm.ewBytes s1.sponge.squeeze.1)
      (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (fun w hw hr ↦ .inl ((hmiss w hw hr).trans (by native_decide))) hc.challenge
  have hm' := keep_frame hwf hm (writesIn_of_mid hok) (o := 88) (by omega)
    (fun w hw hr ↦ Or.inl (by have := hmiss w hw hr; omega)) hc.msg
  have hw := hc.words.block hwf hm (writesIn_of_mid hok) (fun w hw hr ↦ Or.inl (hmiss w hw hr))
  have ht := g.t_keep hs (hm.kept hwf) (fun q hq ↦ hq.imp g.ctx.inRange_frame (g.slot_in hi.lt)) hc.ts
  have hx : EWsAt st.data.dmem (sl v m0) (xs.push s1.sponge.squeeze.1).toList := by
    refine ewsAt_push (g.prefix_keep hi.lt hs (fun q hq ↦ ?_) (by simp [hi.xsSize]) hc.xs) ?_
    · rcases hq with hq | hq
      · exact Or.inr (g.not_sl_stack (g.ctx.inRange_frame hq))
      · exact Or.inl hq
    · obtain ⟨w0, w1, w2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp hc.challenge
      rw [hi.xsSize, NativeRustcVm.Transcript.ewAt_iff]
      have hz := wordAt_written hm (r := 1) rfl (by native_decide) hw0 (load_ofMachine (o := 56) rfl w0)
      rw [off_zero] at hz
      exact ⟨hz, wordAt_written hm (r := 1) rfl (by native_decide) hw1 (load_ofMachine (o := 64) rfl (by rwa [off_off] at w1)),
        wordAt_written hm (r := 1) rfl (by native_decide) hw2 (load_ofMachine (o := 72) rfl (by rwa [off_off] at w2))⟩
  have hdi' : reg st.data .rdi = cp m0 := (hm.regs .rdi _ hdi).trans hc.claim
  have hsi' : reg st.data .rsi = off (f m0) 88 := (hm.regs .rsi _ hsi).trans hc.msgReg
  have hdx' : (reg st.data .rdx).toNat = count v m0 :=
    (congrArg BitVec.toNat (hm.regs .rdx _ hdx)).trans (count_eval hc.words)
  have hcx' : reg st.data .rcx = off (f m0) 56 := (hm.regs .rcx _ hcx).trans hc.opt
  refine call_then hpc hpe (g.polyEvalPre hf (by native_decide) (by native_decide) (by native_decide) (by native_decide) hdi' hsi' hdx' hcx')
    fun st' hpc' hsp hp' ↦ ?_
  obtain ⟨hf', hclaim, hxs, hts, hloc⟩ := g.afterPolyEval hf hp' hsp hdi'
  have hkeep : ∀ r ∈ [.rbx, claimR v, indexR v, offsetR v], reg st'.data r = reg d r := by
    intro r hr
    have hcs : calleeSaved r = true := by
      cases v <;> exact (by decide : ∀ r ∈ [.rbx, claimR _, indexR _, offsetR _], calleeSaved r = true) r hr
    exact (hp'.2.2.1 r hcs).trans (hm.regs r _ (Keeps.reg hk hr))
  have hmsgCS : calleeSaved (msgR v) = true := by cases v <;> native_decide
  have hr : Regs v m0 i st'.data :=
    ⟨(hkeep .rbx (by simp)).trans hc.opt, (hp'.2.2.1 _ hmsgCS).trans ((hm.regs _ _ hmsg).trans hc.msgReg),
      (hkeep _ (by simp)).trans hc.claim, (hkeep _ (by simp)).trans hc.index, (hkeep _ (by simp)).trans hc.offset⟩
  have hev : EWAt st'.data.dmem (cp m0) (polyEval msg s1.sponge.squeeze.1) := by
    unfold slice at hclaim
    rw [hsi', hdx', hcx', NativeRustcVm.ewOf_of_ewAt hc', show count v m0 = msg.toList.length by simp [hi.msgSize],
      NativeRustcVm.ewsOf_of_ewsAt hm'] at hclaim
    exact hclaim
  refine .done _ ⟨hpc'.trans (next_pc v k 9), hf', ?_, hr, _, hev, _, _, hi.run,
    by simp [hi.xsSize], hxs _ (by simp [hi.xsSize]; omega) hx, hts _ ht⟩
  exact hw.keep (fun o w ho hon hb ↦ hloc o (NativeRustcVm.wordBytes w) ho
    (by rw [NativeRustcVm.length_wordBytes]; change o + 8 ≤ 256; omega) hb)

private lemma stride_eval (hr : Regs v m0 i m) : (stride v).eval (envB v m0 m 0) = BitVec.ofNat 64 (24 * (i + 1)) := by
  simp only [stride, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
  rw [show m.regs.get64 (offsetR v) = _ from hr.offset, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

/-- The tail keeps the newly computed claim, advancing the cursor or going to the success exit. -/
theorem tail_spec (hp : Pinned v k) (h : Input v a s x pt n m0)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpe : Spec (Labels.label NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hi : Mid v a s x pt n m0 i xs msg s1 m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = pc v k 11 ∧ Done v a s x pt n m0 st.data) ∨
      (st.pc = pc v k 2 ∧ Inv v a s x pt n m0 (i + 1) st.data)) ⟨m, pc v k 8⟩ := by
  refine (squeeze_spec hp h hsq hi).bind fun st ⟨hpc, hc⟩ ↦ ?_
  obtain ⟨d, z⟩ := st
  change z = _ at hpc
  subst z
  refine (eval_spec hp h hpe hi hc).bind fun st ⟨hpc, he⟩ ↦ ?_
  have hwf := wfB (ret := 0) h he.fr.frame.kept
  refine exec_at (block_at hp 10) (exit_b10 v) hwf nofun hpc (matchB he.fr) fun st' hm hp' ↦ ?_
  obtain ⟨hok, hmem, hoff, hidx, hk⟩ := ok_b10 v
  have hf := quiet h he.fr hwf hm hok hmem
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq hwf hmem
  have hc := (hm.regs _ _ (Keeps.reg hk (by simp : claimR v ∈ [.rbx, claimR v, msgR v]))).trans he.regs.claim
  have hni := hi.lt
  have hb : (c10 v).eval (envB v m0 st.data 0) = decide (i + 1 ≠ n) := by
    change (!(CmpOp.apply .eq .W64 ((envB v m0 st.data 0).load 0 (endO v) 8)
      ((stride v).eval (envB v m0 st.data 0)))) = _
    rw [stride_eval he.regs]
    have hl : (envB v m0 st.data 0).load 0 (endO v) 8 = (UInt64.ofNat (24 * n)).toBitVec :=
      load_ofMachine (o := endO v) rfl he.words.limit
    rw [hl]
    change (!(BitVec.ofNat 64 (24*n) == BitVec.ofNat 64 (24*(i+1)))) = _
    have hswap (p q : BitVec 64) : (p == q) = (q == p) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
    rw [hswap]
    rw [h.g.slotIndex_eq_end hi.lt]
    by_cases hz : i + 1 = n <;> simp [hz]
  simp only [PcOk, hb] at hp'
  by_cases hz : i + 1 = n
  · simp [hz] at hp'
    exact .done _ (.inl ⟨hp'.trans (next_pc v k 10), hf, hd ▸ he.words.out, hc, by rw [← hz, hd]; exact he.run⟩)
  · simp [hz] at hp'
    have hinc : (.bin .add .W64 (.reg (indexR v)) (.lit 1) : Sym).eval (envB v m0 st.data 0) =
        BitVec.ofNat 64 (i + 1) := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      rw [show st.data.regs.get64 (indexR v) = _ from he.regs.index, BitVec.ofNat_add]
    exact .done _ (.inr ⟨hp'.trans (loopLabel_at hp), hf, by omega, hd ▸ he.words,
      ⟨(hm.regs .rbx _ (Keeps.reg hk (by simp))).trans he.regs.opt,
       (hm.regs _ _ (Keeps.reg hk (by simp))).trans he.regs.msg, hc,
       (hm.regs _ _ hidx).trans hinc, (hm.regs _ _ hoff).trans (stride_eval he.regs)⟩, hd ▸ he.run⟩)

end
end NativeRustcVmX64.Sumcheck.Point
