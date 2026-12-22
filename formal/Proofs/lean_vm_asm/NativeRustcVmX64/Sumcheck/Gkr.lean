module

public import NativeRustcVmX64.Sumcheck.Gkr.Tail

/-! x86-64 GKR sumcheck and the shared entry and exits of the two point-fed variants. -/

namespace NativeRustcVmX64.Sumcheck.Point

open NativeRustcX64 hiding Mapped Apart NoWrap InRange SameOutside
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Sumcheck
open NativeRustcVm (EWAt EWsAt WordAt Mapped Apart NoWrap InRange SameOutside)

public section

variable [Host] {v : Variant} {k : Nat} {a : NativeRustcVm.Region} {s : TState} {x : EW}
  {pt : Array EW} {n i : Nat} {m0 m : MachineData}

private lemma proFrame (h : Input v a s x pt n m0) {A : SState} (hwf : (envB v m0 m0 0).WF)
    (hm : Match (envB v m0 m0 0) A m) (hok : ProOk F 8 slots A = true) (hmem : ∀ w ∈ A.mem, w.r = 0) :
    Fr v m0 n 8 m ∧ SameOutside m0.dmem m.dmem (InRange (f m0) F) := by
  have hs := sameOutside_low hwf hm (r := 0) rfl (hi := F) (by omega)
    (fun w hw ↦ ⟨hmem w hw, belowRet_spec (belowRet_of_pro hok) w hw (hmem w hw)⟩)
  exact ⟨⟨Frame.of_prologue Frame.entry hwf hm hok slots_le slots_cs,
    hs.mono (fun _ hw ↦ .inl (h.g.ctx.inRange_frame hw))⟩, hs⟩

private lemma argLast_eval (h : Input v a s x pt n m0) :
    (argLast v).eval (envB v m0 m0 0) = BitVec.ofNat 64 n := by
  have ha := stackArg_wordAt h.args (roundsArg_lt v)
  have he : stackArg m0 (roundsArg v) = BitVec.ofNat 64 n := by
    rw [← h.nEq, BitVec.ofNat_toNat]
    rfl
  cases v
  · exact (load_ofMachine (r := 1) (o := 8) rfl ha).trans he
  · exact (load_ofMachine (r := 1) (o := 0) rfl ha).trans he

private theorem entry_spec (hp : Pinned v k) (h : Input v a s x pt n m0) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = pc v k 11 ∧ Done v a s x pt n m0 st.data) ∨
      (st.pc = pc v k 2 ∧ Inv v a s x pt n m0 0 st.data)) ⟨m0, pc v k 0⟩ := by
  have g := h.g
  have hwf := wfB (m := m0) (ret := 0) h (fun _ hb ↦ hb)
  refine exec_then (block_at hp 0) (exit_b0 v) hwf nofun matchEntry fun st hm hpc ↦ ?_
  obtain ⟨hok, hmem, hout, ht, hpt, hlen, he, hc, hr⟩ := ok_b0 v
  obtain ⟨hf, hs⟩ := proFrame h hwf hm hok hmem
  have hc' : reg st.data (claimR v) = cp m0 := hm.regs _ _ hc
  have hout' := wordAt_written hm (r := 0) rfl (by native_decide) hout rfl
  have ht' := wordAt_written hm (r := 0) rfl (by native_decide) ht rfl
  have hpt' := wordAt_written hm (r := 0) rfl (by cases v <;> native_decide) hpt rfl
  have hlen' := wordAt_written hm (r := 0) rfl (by native_decide) hlen rfl
  have he' := wordAt_written hm (r := 0) rfl (by cases v <;> native_decide) he rfl
  have hcAt := frameClaim h hs g.claimOk.1
  have ts := g.t_keep hs (hm.kept hwf) (fun _ hq ↦ .inl (g.ctx.inRange_frame hq)) g.ok.2.2.1
  have ha := argLast_eval h
  have hnb := g.slotsBytes_lt
  have test : (c0 v).eval (envB v m0 m0 0) = decide (n = 0) := by
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((argLast v).eval (envB v m0 m0 0))
      ((argLast v).eval (envB v m0 m0 0))) 0#64 = _
    rw [ha]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    rfl
  simp only [PcOk, test] at hpc
  by_cases hn : n = 0
  · simp [hn] at hpc
    refine .done _ (.inl ⟨hpc.trans (doneLabel_at hp), hf, hout', hc', x, hcAt, ?_⟩)
    rw [hn]
    exact rounds_zero ts
  · simp [hn] at hpc
    have hwf' := wfB (ret := 0) h hf.frame.kept
    refine exec_at (block_at hp 1) (exit_b1 v) hwf' nofun (hpc.trans (next_pc v k 0)) (matchB hf) fun st' hm' hpc' ↦ ?_
    obtain ⟨hok', hmem', hW, ho, hM, hidx, hoff, hkeep⟩ := ok_b1 v
    obtain ⟨hf', hs'⟩ := local_block h hf hwf' hm' hok' (fun w hw ↦ ⟨(hmem' w hw).1, by
      change w.off + w.n ≤ 256
      have hwlen := (hmem' w hw).2.2
      have hend : endO v ≤ 40 := by cases v <;> native_decide
      omega⟩)
    have heval := span_eval (m0 := m0) (rs := [(ap m0, 8 * argN v)]) (ret := 0)
      ((hm.regs .rax _ hr).trans ha)
    have hW' := wordAt_written hm' (r := 0) rfl (by cases v <;> native_decide) hW (w := UInt64.ofNat (24 * n)) (by
      rw [heval]; rfl)
    have keep (o : Nat) (w : UInt64) (hmiss : o + 8 ≤ endO v ∨ endO v + 8 ≤ o)
        (hF : o + 8 ≤ F + 8) : WordAt st.data.dmem (off (f m0) o) w → WordAt st'.data.dmem (off (f m0) o) w :=
      keepW hwf' hm' (writesIn_of_mid hok') hF fun w hw _ ↦ by
        have := (hmem' w hw).2
        rcases hmiss with hh | hh
        · right; omega
        · left; omega
    have hw : Words v m0 n st'.data.dmem :=
      ⟨keep _ _ (by cases v <;> native_decide) (by native_decide) hout', keep _ _ (by cases v <;> native_decide) (by native_decide) ht',
       keep _ _ (by cases v <;> native_decide) (by cases v <;> native_decide) hpt',
       keep _ _ (by cases v <;> native_decide) (by native_decide) hlen',
       keep _ _ (by cases v <;> native_decide) (by cases v <;> native_decide) he', hW'⟩
    have hr' : Regs v m0 0 st'.data :=
      ⟨(hm'.regs .rbx _ ho).trans (eval_ptr0 56), (hm'.regs _ _ hM).trans (eval_ptr0 88),
       (hm'.regs _ _ (Keeps.reg hkeep (.head _))).trans hc', hm'.regs _ _ hidx, hm'.regs _ _ hoff⟩
    refine .done _ (.inr ⟨hpc'.trans (next_pc v k 1), hf', Nat.pos_of_ne_zero hn, hw, hr', x, frameClaim h hs' hcAt, ?_⟩)
    exact rounds_zero (g.t_keep hs' (hm'.kept hwf') (fun _ hq ↦ .inl (g.ctx.inRange_frame hq)) ts)

private lemma exit_post (h : Input v a s x pt n m0) (hf : Fr v m0 n 8 m)
    {rest : List (BitVec 64 × Nat)} {A : SState} {st : MachineState}
    (hwf : (frameEnv m0 m F rest (fun _ ↦ 0) 0).WF)
    (hm : Match (frameEnv m0 m F rest (fun _ ↦ 0) 0) A st.data)
    (hout : (frameEnv m0 m F rest (fun _ ↦ 0) 0).regions[1]? = some (out m0, 32))
    (he : EpiOk F slots A = true) (hw : ∀ w ∈ A.mem, w.r = 1 ∧ w.off + w.n ≤ 32)
    (hpc : PcOk (frameEnv m0 m F rest (fun _ ↦ 0) 0) (.ret (.load 0 256 8)) 0 st)
    {r : Option ((Array EW × EW) × TState)} (hr : Result v s x pt n m0 = r)
    (hxs : ∀ xs c s', r = some ((xs, c), s') → xs.size ≤ n ∧ EWsAt m.dmem (sl v m0) xs.toList)
    (hts : NextAt m.dmem (t m0) a r)
    (ho : OptEWAt st.data.dmem (out m0) (r.map (·.1.2))) : Goal v a s x pt n m0 st := by
  have g := h.g
  obtain ⟨hsv, hsp⟩ := Frame.epilogue hf.frame hwf hm he
  have hs : SameOutside m.dmem st.data.dmem (InRange (out m0) 32) :=
    sameOutside_region hwf hm (r := 1) hout fun w hm ↦ ⟨(hw w hm).1, Nat.zero_le _, (hw w hm).2⟩
  refine ⟨hpc.trans (hf.frame.load_ret g.ok.1 g.ctx.le), hsp, ?_⟩
  change SumcheckOut st.data.dmem (t m0) a (out m0) (sl v m0) (Result v s x pt n m0) ∧ _
  rw [hr]
  exact ⟨⟨ho, fun xs c s' hr' ↦ g.sl_keep hs (fun q hq ↦
    not_inRange_of_apart g.ok.2.2.2.2.2.2.2.2.1 g.outOk.2.1 g.slOk.2.1 hq)
    (by simpa using (hxs xs c s' hr').1) (hxs xs c s' hr').2,
    fun x s' hr' ↦ (hts x s' hr').frame (hm.kept hwf) (fun _ hq ↦ g.ctx.out_not_t g.outOk hq) hs⟩,
    (hf.same.trans hs).mono (fun q hq ↦ by
      rcases hq with (hq | hq | hq | hq) | hq
      · exact .inr (.inr (.inr (.inr hq)))
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inl hq), hsv⟩

private theorem exit_done (hp : Pinned v k) (h : Input v a s x pt n m0) (hd : Done v a s x pt n m0 m) :
    Eventually (step1 Host.exe) (Goal v a s x pt n m0) ⟨m, pc v k 11⟩ := by
  have g := h.g
  have hwf : (envOut m0 m).WF := by
    refine frame_wf ⟨g.ctx.mapped_frame hd.fr.frame.kept, g.ctx.noWrap_frame⟩ (fun u hu ↦ ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨Mapped.keeps g.outOk.1 hd.fr.frame.kept, g.outOk.2.1⟩
      · exact ⟨Mapped.keeps g.cpOk.1 hd.fr.frame.kept, g.cpOk.2.1⟩
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_pair.mpr g.claimOk.2.2.1.symm⟩
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact (apart_frame g.outOk.2.2.2.2.1 g.ctx.spN g.ctx.le).symm
      · exact (apart_frame g.cpOk.2.2.2.2.1 g.ctx.spN g.ctx.le).symm
  have hal : (Sym.load 0 8 8).eval (envOut m0 m) = (envOut m0 m).base 1 + BitVec.ofInt 64 0 := by
    rw [ofInt_zero64, BitVec.add_zero]
    exact load_ofMachine (o := 8) rfl hd.out
  have hinit : Match (envOut m0 m) (outS v) m := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hd.fr.frame.rsp_eval, known_ptr rfl hd.claim, trivial⟩ trivial trivial ⟨hal, trivial⟩
  refine exec_then (block_at hp 11) (exit_b11 v) hwf nofun hinit fun st hm hpc ↦ ?_
  refine exec_at (block_at hp 13) (exit_b13a v) hwf nofun (hpc.trans (retLabel_at hp)) hm fun st' hm' hpc' ↦ ?_
  obtain ⟨c, hc, xs, si, hrun, hsz, hxs, hts⟩ := hd.run
  obtain ⟨he, hmem, hw0, hw1, hw2, hw3⟩ := ok_b13a v
  refine .done _ (exit_post h hd.fr hwf hm' rfl he hmem hpc' hrun
    (fun xs' c' s' h' ↦ by cases h'; exact ⟨by omega, hxs⟩) (fun x s' h' ↦ by cases h'; exact hts) ?_)
  obtain ⟨w0, w1, w2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp hc
  have ht := wordAt_written hm' (r := 1) rfl (by native_decide) hw0 (w := 1) rfl
  rw [off_zero] at ht
  refine ⟨ht, NativeRustcVm.Transcript.ewAt_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · exact wordAt_written hm' (r := 1) rfl (by native_decide) hw1 (load_ofMachine (r := 2) rfl (by rwa [off_zero]))
  · rw [off_off]; exact wordAt_written hm' (r := 1) rfl (by native_decide) hw2 (load_ofMachine (r := 2) rfl w1)
  · rw [off_off]; exact wordAt_written hm' (r := 1) rfl (by native_decide) hw3 (load_ofMachine (r := 2) rfl w2)

private theorem exit_fail (hp : Pinned v k) (h : Input v a s x pt n m0) {st : MachineState}
    (hj : Reject v s x pt n m0 k st) : Eventually (step1 Host.exe) (Goal v a s x pt n m0) st := by
  obtain ⟨hpc, hf, ho, hn⟩ := hj
  have g := h.g
  have hwf := wfX (ret := 0) h hf.frame.kept (Mapped.keeps g.outOk.1 hf.frame.kept) g.outOk.2.1 g.outOk.2.2.2.2.1
  have hal : (Sym.load 0 8 8).eval (envX m0 st.data (out m0) 32 0) = out m0 + BitVec.ofInt 64 0 := by
    rw [ofInt_zero64, BitVec.add_zero]
    exact load_ofMachine (o := 8) rfl ho
  have hinit : Match (envX m0 st.data (out m0) 32 0) failS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.frame.rsp_eval, trivial⟩ trivial trivial ⟨hal, trivial⟩
  refine exec_at (block_at hp 12) (exit_b12 v) hwf nofun hpc hinit fun st' hm hpc' ↦ ?_
  refine exec_at (block_at hp 13) (exit_b13b v) hwf nofun (hpc'.trans (next_pc v k 12)) hm fun st'' hm' hpc'' ↦ ?_
  obtain ⟨he, hmem, hw⟩ := ok_b13b v
  refine .done _ (exit_post h hf hwf hm' rfl he hmem hpc'' hn (fun _ _ _ h' ↦ nomatch h') (fun _ _ h' ↦ nomatch h') ?_)
  have ht := wordAt_written hm' (r := 1) rfl (by native_decide) hw (w := 0) rfl
  rwa [off_zero] at ht

/-- The semantics of either pinned point-fed sumcheck entry. -/
theorem point_spec (hp : Pinned v k)
    (hrp : ∀ a s c e, Spec (Labels.label NativeRustcVmX64.Vm.TStateSumcheckRoundPoly.entryLabel)
      (RoundPolyPre a s c e) (RoundPolyPost a s c e))
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpe : Spec (Labels.label NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (h : Input v a s x pt n m0) :
    Eventually (step1 Host.exe) (Goal v a s x pt n m0) ⟨m0, Labels.label (entry v)⟩ := by
  have finish : ∀ st, st.pc = pc v k 11 ∧ Done v a s x pt n m0 st.data →
      Eventually (step1 Host.exe) (Goal v a s x pt n m0) st := by
    rintro ⟨d, z⟩ ⟨hz, hd⟩
    change z = _ at hz
    subst z
    exact exit_done hp h hd
  have loop : ∀ (st : MachineState) (j : Nat), st.pc = pc v k 2 → Inv v a s x pt n m0 j st.data →
      Eventually (step1 Host.exe) (Goal v a s x pt n m0) st := by
    intro st j hpc hi
    refine Sym.loop (fun c q ↦ q.pc = pc v k 2 ∧ ∃ j, n - j = c ∧ Inv v a s x pt n m0 j q.data)
      (fun c q ⟨hz, i, hi, hq⟩ ↦ ?_) ⟨hpc, j, rfl, hi⟩
    obtain ⟨d, z⟩ := q
    change z = _ at hz
    subst z
    refine (equality_spec hp h hq).bind fun q' ⟨hz', hinv, heq⟩ ↦ ?_
    obtain ⟨d', z'⟩ := q'
    change z' = _ at hz'
    subst z'
    refine (round_spec hp h hrp hinv heq).bind fun q'' hr ↦ ?_
    rcases hr with reject | ⟨hz'', xs, msg, s1, hmid⟩
    · exact (exit_fail hp h reject).mono (fun _ hr ↦ .inl hr)
    · obtain ⟨d'', z''⟩ := q''
      change z'' = _ at hz''
      subst z''
      refine (tail_spec hp h hsq hpe hmid).bind fun q₃ hr ↦ ?_
      rcases hr with hd | ⟨hz, hinv'⟩
      · exact (finish q₃ hd).mono (fun _ h ↦ .inl h)
      · have hb := hq.lt
        exact .done _ (.inr ⟨n - (i + 1), by omega, hz, i + 1, rfl, hinv'⟩)
  rw [entry_at hp]
  exact (entry_spec hp h).bind fun st hs ↦ hs.elim (finish st) (fun ⟨hz, hi⟩ ↦ loop st 0 hz hi)

end
end NativeRustcVmX64.Sumcheck.Point

namespace NativeRustcVmX64.Sumcheck.Gkr

open NativeRustcX64 NativeRustcVmX64.Vm.SumcheckOfGkrStep
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVmX64.Sumcheck

public section

/-- GKR's sumcheck, with its ABI's point slice and stack-passed slots and round count. -/
theorem sumcheckGkr_spec [Host] {k : Nat} (hp : Placed code k)
    (hrp : ∀ a s c e, Spec (Labels.label NativeRustcVmX64.Vm.TStateSumcheckRoundPoly.entryLabel)
      (RoundPolyPre a s c e) (RoundPolyPost a s c e))
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpe : Spec (Labels.label NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (a : NativeRustcVm.Region) (s : TState) (x : EW) (pt : Array EW) (n : Nat) :
    Spec (Labels.label entryLabel) (SumcheckGkrPre a s x pt n) (SumcheckGkrPost a s x pt n) := by
  intro m0 h
  obtain ⟨ha, hg, hc, hlen, hpt, hnw, hpS, hpT, hpSl, hn, ht, hsl, hpC, hcA⟩ := h
  exact Point.point_spec (v := .gkr) hp hrp hsq hpe
    ⟨⟨hg, le_rfl, by native_decide, Point.slots_shape, hc⟩,
      ha, hn, hlen.symm, hpt, hnw, hpS, hpT, hpSl, hpC, hcA, fun _ ↦ ⟨ht, hsl⟩⟩

end
end NativeRustcVmX64.Sumcheck.Gkr
