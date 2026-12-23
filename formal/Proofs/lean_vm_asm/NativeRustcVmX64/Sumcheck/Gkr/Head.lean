module

public import NativeRustcVmX64.Sumcheck.Gkr.Frame

/-! Read the optional point coordinate and call the checked round polynomial. -/

namespace NativeRustcVmX64.Sumcheck.Point

open NativeRustcX64 hiding Mapped Apart NoWrap InRange SameOutside
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Sumcheck
open NativeRustcVm (EWAt EWsAt WordAt Mapped Apart NoWrap InRange SameOutside)

public section

variable [Host] {v : Variant} {k : Nat} {a : NativeRustcVm.Region} {s : TState} {x : EW}
  {pt : Array EW} {n i : Nat} {m0 m : MachineData}

abbrev pc (v : Variant) (k : Nat) (j : Fin 14) := Host.addrOf (k + offB v j)
abbrev callRet (v : Variant) (k : Nat) (j : Fin 14) := (Host.addrOf (k + offB v j + (b v j).length)).toBitVec

lemma next_pc (v : Variant) (k : Nat) (j : Fin 13) :
    Host.addrOf (k + offB v j.castSucc + (b v j.castSucc).length) = pc v k j.succ := by
  rw [Nat.add_assoc, fall_next v j]

/-- The state after reading the optional equality, immediately before setting its tag. -/
structure Equality (v : Variant) (pt : Array EW) (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  tag : reg m .rax = if i < pt.size then 1#64 else 0#64
  payload : ∀ hi : i < pt.size, EWAt m.dmem (off (f m0) 64) pt[i]

/-- The checked round is waiting for its challenge and polynomial evaluation. -/
structure Mid (v : Variant) (a : NativeRustcVm.Region) (s : TState) (x : EW) (pt : Array EW)
    (n : Nat) (m0 : MachineData) (i : Nat) (xs msg : Array EW) (s1 : TState) (m : MachineData) : Prop where
  fr : Fr v m0 n 8 m
  lt : i < n
  words : Words v m0 n m.dmem
  regs : Regs v m0 i m
  tReg : reg m (tR v) = t m0
  run : (sumcheckFn x (count v m0) (pt[·]?) (i + 1)).run s =
    some ((xs.push s1.sponge.squeeze.1, polyEval msg s1.sponge.squeeze.1),
      { s1 with sponge := s1.sponge.squeeze.2 })
  xsSize : xs.size = i
  msgSize : msg.size = count v m0
  xs : EWsAt m.dmem (sl v m0) xs.toList
  msg : EWsAt m.dmem (off (f m0) 88) msg.toList
  ts : TStateAt m.dmem (t m0) a s1

private theorem present (hp : Pinned v k) (h : Input v a s x pt n m0)
    (hi : Inv v a s x pt n m0 i m) (hj : i < pt.size) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = pc v k 6 ∧ Inv v a s x pt n m0 i st.data ∧
      Equality v pt m0 i st.data) ⟨m, pc v k 3⟩ := by
  let pa := off (p v m0) (24 * i)
  have hew : EWAt m.dmem pa pt[i] := by
    have hl : i < pt.toList.length := by simpa using hj
    simpa only [Array.getElem_toList] using NativeRustcVm.ewsAt_getElem (pt_keep h hi.fr) hl
  have hpn : (p v m0).toNat + 24 * pt.size ≤ 2 ^ 64 := h.pNoWrap
  have hpa : NoWrap pa 24 := by
    change pa.toNat + 24 ≤ 2 ^ 64
    rw [show pa.toNat = (p v m0).toNat + 24 * i from toNat_off (by omega)]
    omega
  have hpA : Apart pa 24 (stackBelow m0 N) (N + 8) := by
    have hpS := h.pStack
    unfold Apart at hpS ⊢
    rw [show pa.toNat = (p v m0).toNat + 24 * i from toNat_off (by omega)]
    omega
  have hmap : Mapped m.dmem pa 24 := by
    simpa only [NativeRustcVm.length_ewBytes] using NativeRustcVm.BytesAt.mapped hew
  have hwf : (envX m0 m pa 24 0).WF := wfX h hi.fr.frame.kept hmap hpa hpA
  have hv : (pointAddr v).eval (envX m0 m pa 24 0) = pa := by
    simp only [pointAddr, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [load_ofMachine (o := pointO v) rfl hi.words.point, show m.regs.get64 (offsetR v) = _ from hi.regs.offset]
  have ha (j : Nat) : (.bin .add .W64 (pointAddr v) (.lit j) : Sym).eval (envX m0 m pa 24 0) =
      pa + BitVec.ofNat 64 j := by
    change BinOp.apply .add .W64 ((pointAddr v).eval (envX m0 m pa 24 0)) (BitVec.ofNat 64 j) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hv]
  have hm : Match (envX m0 m pa 24 0) (ptS v) m := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hi.fr.frame.rsp_eval, trivial⟩ trivial trivial ?_
    exact ⟨by change _ = pa + BitVec.ofInt 64 0; rw [ofInt_zero64, BitVec.add_zero]; exact hv,
      ha 8, ha 16, trivial⟩
  refine exec_then (block_at hp 3) (exit_b3 v) hwf nofun hm fun st hm hpc ↦ ?_
  obtain ⟨hok, hmem, h0, h1, h2, htag, hregs⟩ := ok_b3 v
  obtain ⟨hf, hs⟩ := local_block h hi.fr hwf hm hok (fun w hw ↦ ⟨(hmem w hw).1, by change w.off + w.n ≤ 256; have := (hmem w hw).2.2; omega⟩)
  have hw' := hi.words.block hwf hm (writesIn_of_mid hok) (fun w hw _ ↦ Or.inr (by have := (hmem w hw).2.1; omega))
  obtain ⟨c, hc, hrun⟩ := hi.run
  have hr' := keepRegs hi.regs (fun r hr ↦ hm.regs r _ (Keeps.reg hregs hr))
  have hb' := h.g.rounds_keep hs (hm.kept hwf) (fun q hq ↦ h.g.ctx.inRange_frame hq) (Nat.le_of_lt hi.lt) hrun
  refine .done _ ⟨hpc.trans (polyLabel_at hp), ⟨hf, hi.lt, hw', hr', c, frameClaim h hs hc, hb'⟩, ?_, ?_⟩
  · simp only [hj, ite_true]; exact hm.regs .rax _ htag
  intro _
  obtain ⟨w0, w1, w2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp hew
  rw [NativeRustcVm.Transcript.ewAt_iff]
  exact ⟨wordAt_written hm (r := 0) rfl (by native_decide) h0 (load_ofMachine (r := 1) rfl (by rwa [off_zero])),
    by rw [off_off]; exact wordAt_written hm (r := 0) rfl (by native_decide) h1 (load_ofMachine (r := 1) rfl w1),
    by rw [off_off]; exact wordAt_written hm (r := 0) rfl (by native_decide) h2 (load_ofMachine (r := 1) rfl w2)⟩

/-- Choose `Some pt[i]` when the unsigned coordinate index is in range. -/
theorem equality_spec (hp : Pinned v k) (h : Input v a s x pt n m0) (hi : Inv v a s x pt n m0 i m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = pc v k 6 ∧ Inv v a s x pt n m0 i st.data ∧
      Equality v pt m0 i st.data) ⟨m, pc v k 2⟩ := by
  have hwf := wfB (ret := 0) h hi.fr.frame.kept
  refine exec_then (block_at hp 2) (exit_b2 v) hwf nofun (matchB hi.fr) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hmem, hk⟩ := ok_b2 v
  have hd : st.data.dmem = m.dmem := hm.dmem_eq hwf hmem
  have hi' : Inv v a s x pt n m0 i st.data :=
    ⟨quiet h hi.fr hwf hm hmid hmem, hi.lt, hd ▸ hi.words,
      keepRegs hi.regs (fun r hr ↦ hm.regs r _ (Keeps.reg hk hr)), hd ▸ hi.run⟩
  have hn := h.g.slotsBytes_lt
  have hni := hi.lt
  have hc : (c2 v).eval (envB v m0 m 0) = decide (¬ i < pt.size) := by
    simp only [c2, SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, low_W64]
    rw [show m.regs.get64 (indexR v) = _ from hi.regs.index,
      load_ofMachine (o := 48) rfl hi.words.len]
    change (!decide ((BitVec.ofNat 64 i).toNat < (reg m0 (lenR v)).toNat)) = _
    rw [h.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), decide_not]
  simp only [PcOk, hc] at hpc
  by_cases hj : i < pt.size
  · simp only [hj, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
    obtain ⟨d, z⟩ := st
    have hz : z = pc v k 3 := hpc.trans (next_pc v k 2)
    subst z
    exact present hp h hi' hj
  · simp only [hj, not_false_eq_true, decide_true, ↓reduceIte] at hpc
    have hwf' := wfB (ret := 0) h hi'.fr.frame.kept
    refine exec_at (block_at hp 5) (exit_b5 v) hwf' nofun (hpc.trans (missing_at hp)) (matchB hi'.fr)
      fun st' hm' hs' ↦ ?_
    obtain ⟨hmid', hmem', htag, hk'⟩ := ok_b5 v
    have hd' : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf' hmem'
    exact .done _ ⟨hs'.trans (next_pc v k 5), ⟨quiet h hi'.fr hwf' hm' hmid' hmem', hi.lt,
      hd' ▸ hi'.words, keepRegs hi'.regs (fun r hr ↦ hm'.regs r _ (Keeps.reg hk' hr)), hd' ▸ hi'.run⟩,
      by simp only [hj, ite_false]; exact hm'.regs .rax _ htag, fun h ↦ False.elim (hj h)⟩

abbrev Reject (v : Variant) (s : TState) (x : EW) (pt : Array EW)
    (n : Nat) (m0 : MachineData) (k : Nat) (st : MachineState) :=
  st.pc = pc v k 12 ∧ Fr v m0 n 8 st.data ∧
    WordAt st.data.dmem (off (f m0) 8) (UInt64.ofBitVec (out m0)) ∧ Result v s x pt n m0 = none

/-- The round polynomial either rejects or leaves `msg` and the transcript for the tail. -/
theorem round_spec (hp : Pinned v k) (h : Input v a s x pt n m0)
    (hrp : ∀ a s c e, Spec (Labels.label NativeRustcVmX64.Vm.TStateSumcheckRoundPoly.entryLabel)
      (RoundPolyPre a s c e) (RoundPolyPost a s c e))
    (hi : Inv v a s x pt n m0 i m) (he : Equality v pt m0 i m) :
    Eventually (step1 Host.exe) (fun st ↦ Reject v s x pt n m0 k st ∨
      st.pc = pc v k 8 ∧ ∃ xs msg s1, Mid v a s x pt n m0 i xs msg s1 st.data) ⟨m, pc v k 6⟩ := by
  have g := h.g
  obtain ⟨c, hc, xs, si, hrun, hsz, hxs, hts⟩ := hi.run
  have hwf := wfB (ret := callRet v k 6) h hi.fr.frame.kept
  refine exec_then (block_at hp 6) (exit_b6 v) hwf (fun _ _ ↦ rfl) (matchB hi.fr) fun st hm hpc ↦ ?_
  obtain ⟨hok, hmem, ht, hdi, hsi, hdx, hcx, h8, htR, hregs⟩ := ok_b6 v
  have hmiss : ∀ w ∈ (after (b v 6) (bodyS v)).mem, w.r = 0 → w.off + w.n ≤ 8 ∨ 56 ≤ w.off := by
    intro w hw _
    rcases (hmem w hw).2 with hh | hh
    · left; omega
    · right; omega
  obtain ⟨hf, hs⟩ := local_block h hi.fr hwf hm hok (fun w hw ↦ ⟨(hmem w hw).1, by change w.off + w.n ≤ 256; rcases (hmem w hw).2 with hh | hh <;> omega⟩)
  have hw := hi.words.block hwf hm (writesIn_of_mid hok) hmiss
  have hr := keepRegs hi.regs (fun r hr ↦ hm.regs r _ (Keeps.reg hregs hr))
  have hni := hi.lt
  have ts' := g.t_keep hs (hm.kept hwf) (fun _ hq ↦ Or.inl (g.ctx.inRange_frame hq)) hts
  have xs' := g.sl_keep hs (fun _ hq ↦ g.not_sl_stack (g.ctx.inRange_frame hq)) (by simp [hsz]; omega) hxs
  have ht' : WordAt st.data.dmem (off (f m0) 56) (if i < pt.size then 1 else 0) :=
    wordAt_written hm (r := 0) rfl (by native_decide) ht (by change reg m .rax = _; rw [he.tag]; split <;> rfl)
  have he' : OptEWAt st.data.dmem (off (f m0) 56) pt[i]? := by
    by_cases hj : i < pt.size
    · rw [Array.getElem?_eq_getElem hj]
      refine ⟨by simpa only [hj, ite_true] using ht', ?_⟩
      rw [off_off]
      exact keep_frame hwf hm (writesIn_of_mid hok) (o := 64) (bs := NativeRustcVm.ewBytes pt[i])
        (by rw [NativeRustcVm.length_ewBytes]; native_decide)
        (fun w hwl _ ↦ Or.inl (by rcases (hmem w hwl).2 with hh | hh <;> omega)) (he.payload hj)
    · rw [Array.getElem?_eq_none (by omega)]
      simpa only [OptEWAt, hj, ite_false] using ht'
  have hdi' : reg st.data .rdi = t m0 := (hm.regs .rdi _ hdi).trans (load_ofMachine (o := 16) rfl hi.words.t)
  have hsi' : (reg st.data .rsi).toNat = count v m0 :=
    (congrArg BitVec.toNat (hm.regs .rsi _ hsi)).trans (count_eval hi.words)
  have hx' : reg st.data .rdx = cp m0 := (hm.regs .rdx _ hdx).trans hi.regs.claim
  have he'' : reg st.data .rcx = off (f m0) 56 := (hm.regs .rcx _ hcx).trans hi.regs.opt
  have hm' : reg st.data .r8 = off (f m0) 88 := (hm.regs .r8 _ h8).trans hi.regs.msg
  have htR' : reg st.data (tR v) = t m0 := (hm.regs _ _ htR).trans (load_ofMachine (o := 16) rfl hi.words.t)
  refine call_then hpc (hrp a si c pt[i]?)
    (g.roundPolyPre hf (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) ts' (frameClaim h hs hc)
      he' hdi' hsi' hx' he'' hm') fun st' hpc' hsp hp' ↦ ?_
  obtain ⟨hf', hpmsg, hsl', hloc⟩ := g.afterRoundPoly hf (by native_decide) hp' hsp hdi' hm'
  have hw' := hw.keep (fun o w ho hon hb ↦ hloc o (NativeRustcVm.wordBytes w) ho
    (by rw [NativeRustcVm.length_wordBytes]; change o + 8 ≤ 256; omega)
    (Or.inl (by rw [NativeRustcVm.length_wordBytes]; omega)) hb)
  have hregs' := keepRegs hr (fun r hr ↦ hp'.2.2.2.2.1 r (stable_cs hr))
  have htCS : calleeSaved (tR v) = true := by cases v <;> native_decide
  have htR'' := (hp'.2.2.2.2.1 _ htCS).trans htR'
  have hwf' := wfB (ret := 0) h hf'.frame.kept
  refine exec_at (block_at hp 7) (exit_b7 v) hwf' nofun (hpc'.trans (next_pc v k 6)) (matchB hf')
    fun st'' hm'' hpc'' ↦ ?_
  obtain ⟨hok', hmem', hk'⟩ := ok_b7 v
  have hf'' := quiet h hf' hwf' hm'' hok' hmem'
  have hd : st''.data.dmem = st'.data.dmem := hm''.dmem_eq hwf' hmem'
  have hal := hp'.1
  rw [hsi'] at hal hpmsg
  simp only [PcOk, show cAl.eval (envB v m0 st'.data 0) = decide ((reg st'.data .rax).toNat % 256 = 0) from testAl_eq _] at hpc''
  cases hrp' : (sumcheckRoundPoly (count v m0) c pt[i]?).run si with
  | none =>
    have hz : (reg st'.data .rax).toNat % 256 = 0 := by rw [hrp'] at hal; exact hal
    refine .done _ (.inl ⟨?_, hf'', hd ▸ hw'.out, ?_⟩)
    · rw [hpc'', hz]; exact failLabel_at hp
    · exact sumcheckFn_run_none_le (sumcheckFn_run_succ_none hrun hrp') (by omega)
  | some z =>
    obtain ⟨msg, s1⟩ := z
    have hz : (reg st'.data .rax).toNat % 256 = 1 := by rw [hrp'] at hal; exact hal
    obtain ⟨hmq, htsq⟩ := hpmsg msg s1 hrp'
    refine .done _ (.inr ⟨?_, xs, msg, s1, hf'', hi.lt, hd ▸ hw', ?_, ?_, ?_, hsz,
      roundPoly_size g.cnt2 hrp', hd ▸ hsl' xs.toList (by simp [hsz]; omega) xs', hd ▸ hmq, hd ▸ htsq⟩)
    · rw [hpc'', hz]; exact next_pc v k 7
    · exact keepRegs hregs' (fun r hr ↦ hm''.regs r _ (Keeps.reg hk' (.tail _ hr)))
    · exact (hm''.regs _ _ (Keeps.reg hk' (.head _))).trans htR''
    · exact sumcheckFn_run_succ_some hrun hrp'

end
end NativeRustcVmX64.Sumcheck.Point
