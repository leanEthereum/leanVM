module

public import NativeRustcVmX64.Whir.FinalLevel.Rotate
public import Bridge.NativeRustcVmX64.Code.Vm.GluedEval.Names
public import NativeRustcVm.Whir.Buf

/-! One fused native glued evaluation and its three-limb accumulator update. -/

namespace NativeRustcVmX64.Whir.Levels.FL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.FinalLevel
open NativeRustcVmX64.Arrays (calleeRegs mem_calleeRegs)
open NativeRustcVm (WordAt EWAt EWsAt)
open NativeRustcVm.Layout (Same)

@[expose] public section

abbrev glueOff (i : Nat) : Nat := gluedOff + 8 + gluedBytes * i
abbrev glueAddr (m : MachineData) (i : Nat) : BitVec 64 := off (pA m) (glueOff i)
abbrev termPoint (w : WhirStateW) (tail : Array EW) : Array EW := w.alphas ++ tail
abbrev glueValue (w : WhirStateW) (tail : Array EW) (g : GluedClaimW) : EW :=
  g.eval ((termPoint w tail).extract g.foldStart (termPoint w tail).size)

/-- The basis weight plus the prefix of glued claims the loop has consumed. -/
def gluedWeight (m : MachineData) (b : BasisW) (w : WhirStateW) (tail : Array EW) (i : Nat) : EW :=
  (w.glued.toList.take i).foldl (fun x g ↦ x + glueValue w tail g) (b.eval (rotated m (termPoint w tail)))

structure TermClaim (m d : MachineData) (w : WhirStateW) (claim : EW) : Prop where
  c0 : WordAt d.dmem (loc m 32) claim.c0
  c1 : WordAt d.dmem (loc m 120) claim.c1
  c2 : WordAt d.dmem (loc m 112) claim.c2
  tailPtr : WordAt d.dmem (loc m 40) (UInt64.ofBitVec (off (pA m) (32 + 24 * w.alphas.size)))

structure GluedInv (a : NativeRustcVm.Region) (m base d : MachineData) (w : WhirStateW)
    (folded tail : Array EW) (claim weight : EW) (t : TState) (i : Nat) : Prop where
  live : TerminalLive a m base d folded (termPoint w tail).size t
  claimAt : TermClaim m d w claim
  ptr : reg d .r15 = glueAddr m i
  count : reg d .r12 = BitVec.ofNat 64 (gluedBytes * (w.glued.size - i))
  acc0 : WordAt d.dmem (loc m 24) weight.c0
  acc1 : reg d .r14 = weight.c1.toBitVec
  acc2 : reg d .r13 = weight.c2.toBitVec

end

public section

theorem gluedWeight_succ (m : MachineData) (b : BasisW) (w : WhirStateW) (tail : Array EW)
    {i : Nat} (hi : i < w.glued.size) :
    gluedWeight m b w tail (i + 1) = gluedWeight m b w tail i + glueValue w tail w.glued[i] := by
  have h' : i < w.glued.toList.length := by simpa using hi
  simp only [gluedWeight, List.take_succ_eq_append_getElem h', List.foldl_append,
    List.foldl_cons, List.foldl_nil, Array.getElem_toList]

theorem gluedWeight_full (m : MachineData) (b : BasisW) (w : WhirStateW) (tail : Array EW) :
    gluedWeight m b w tail w.glued.size = finalWeight (laneFolds m) b w tail := by
  simp only [gluedWeight, ← Array.length_toList, List.take_length, Array.foldl_toList, finalWeight]
  rfl

/-- No scratch write changes a glued record in the work area. -/
theorem glued_same {d d' : Mem 64} {p : BitVec 64} {g : GluedClaimW}
    (hs : Same d d' p gluedBytes) (h : GluedAt d p g) : GluedAt d' p g := by
  refine ⟨NativeRustcVm.Layout.EWAt.of_same h.1 hs (by native_decide), h.2.1,
    NativeRustcVm.Layout.WordAt.of_same h.2.2.1 (hs.sub (o := 24) (k := 8) (by native_decide)) le_rfl,
    NativeRustcVm.Layout.BufEWAt.of_same h.2.2.2.1 (hs.sub (o := 32) (k := 728) (by native_decide)) (by native_decide), ?_⟩
  obtain ⟨hc, hw, hq⟩ := h.2.2.2.2
  refine ⟨hc, NativeRustcVm.Layout.WordAt.of_same hw (hs.sub (o := 760) (k := 8) (by native_decide)) le_rfl, ?_⟩
  have he : off (off p 760) 8 = off p 768 := off_off ..
  change NativeRustcVm.WordsAt d (off (off p 760) 8) g.queries.toList at hq
  change NativeRustcVm.WordsAt d' (off (off p 760) 8) g.queries.toList
  rw [he] at hq ⊢
  exact NativeRustcVm.Layout.BytesAt.of_same hq (hs.sub (o := 768) (k := 1808) (by native_decide))
    (by rw [NativeRustcVm.length_wordsBytes]; unfold queryCap at hc; omega)

theorem TermClaim.congr {m d d' : MachineData} {w : WhirStateW} {claim : EW}
    (I : TermClaim m d w claim) (h : d'.dmem = d.dmem) : TermClaim m d' w claim :=
  ⟨h ▸ I.c0, h ▸ I.c1, h ▸ I.c2, h ▸ I.tailPtr⟩

theorem TermClaim.call {m d d' : MachineData} {w : WhirStateW} {claim : EW} {lo n : Nat}
    (I : TermClaim m d w claim) (hk : KeepF m d.dmem d'.dmem lo n) (hlo : 48 ≤ lo ∧ lo + n ≤ 112) :
    TermClaim m d' w claim :=
  ⟨hk.word (by native_decide) (by native_decide) (by omega) I.c0, hk.word (by native_decide) (by native_decide) (by omega) I.c1,
    hk.word (by native_decide) (by native_decide) (by omega) I.c2, hk.word (by native_decide) (by native_decide) (by omega) I.tailPtr⟩

theorem TermClaim.block [Labels] {m d d' : MachineData} {w : WhirStateW} {claim : EW}
    (I : TermClaim m d w claim) {S : SState} {ret : BitVec 64} {rs : List (BitVec 64 × Nat)}
    (wf : (argEnv m d 2256 24 rs (fun _ ↦ 0) ret).WF)
    (hm : Match (argEnv m d 2256 24 rs (fun _ ↦ 0) ret) S d')
    (hin : writesIn S = true) {ranges : List (Nat × Nat)} (hW : Wr ranges S)
    (hmiss : ∀ o ∈ [32, 40, 112, 120], ∀ p ∈ ranges, p.2 ≤ o ∨ o + 8 ≤ p.1) :
    TermClaim m d' w claim := by
  have keep {o : Nat} {v : UInt64} (ho : o ∈ [32, 40, 112, 120])
      (hw : WordAt d.dmem (loc m o) v) : WordAt d'.dmem (loc m o) v := by
    have hb : o + 8 ≤ 2288 := by simp at ho; omega
    exact bytes_blk wf hm hin hW (by rw [NativeRustcVm.length_wordBytes]; exact hb)
      (by simp only [NativeRustcVm.length_wordBytes]; exact hmiss o ho) hw
  exact ⟨keep (by simp) I.c0, keep (by simp) I.c1, keep (by simp) I.c2, keep (by simp) I.tailPtr⟩

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {rounds : Array EW} {m : MachineData} {k : Nat}

private theorem gotWork (c : Ctx a s level ba b w rounds m) {j n : Nat} (hs : j < whirBytes)
    (hn : j + n ≤ whirBytes) :
    ∃ b ∈ (stackBelow m finalLevelStack, finalLevelStack + 8) ::
      ([(tA m, tstateBytes), (a.addr, a.size), (pA m, whirBytes), (rspOf m + 8#64, 24)] ++ rodataAreas),
      b.1.toNat ≤ (off (pA m) j).toNat ∧ (off (pA m) j).toNat + n ≤ b.1.toNat + b.2 := by
  refine ⟨(pA m, whirBytes), by simp, ?_⟩
  have hp := c.geo.pW
  have he := NativeRustcVm.toNat_add_ofNat (a := pA m) (i := j) (by unfold whirBytes at hs; omega)
  change (pA m).toNat ≤ (off (pA m) j).toNat ∧ (off (pA m) j).toNat + n ≤ (pA m).toNat + whirBytes
  rw [show (off (pA m) j).toNat = _ from he]
  omega

/-- The fused glued evaluator consumes the corresponding suffix of the unrotated point. -/
private theorem glueCall (hp : Placed code k) (c : Ctx a s level ba b w rounds m)
    (hge : ∀ g, Spec (Labels.label NativeRustcVmX64.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g))
    {base : MachineData} {st : MachineState} {folded tail : Array EW} {claim weight : EW} {t : TState}
    (T : TailDone a m base w folded tail claim t) {i : Nat} (hi : i < w.glued.size)
    (pc31 : st.pc = Host.addrOf (k + b31Offset)) (I : GluedInv a m base st.data w folded tail claim weight t i)
    {R : MachineState → Prop}
    (cont : ∀ v, v.pc = Host.addrOf (k + b34Offset) → GluedInv a m base v.data w folded tail claim weight t i →
      EWAt v.data.dmem (loc m 56) (glueValue w tail w.glued[i]) → Eventually (step1 Host.exe) R v) :
    Eventually (step1 Host.exe) R st := by
  let g := w.glued[i]
  let P := termPoint w tail
  let z := P.extract g.foldStart P.size
  let low := 32 + 24 * g.foldStart
  have foldCap : folded.size ≤ 32 := by rw [T.foldSize]; exact c.folded
  have psize : P.size = w.alphas.size + mu m := by simp [P, T.tailSize]
  have maxP : P.size ≤ 30 := psize.symm ▸ c.alphas
  have maxG : g.foldStart ≤ w.alphas.size := c.glued g (Array.getElem_mem hi)
  have hgP : g.foldStart ≤ P.size := by omega
  have zlen : z.toList.length = P.size - g.foldStart := by simp [z]
  have dbound : glueOff i + gluedBytes ≤ whirBytes := by
    have hm := T.gluedLe
    change w.glued.size ≤ 5 at hm
    change 760 + 2576 * i + 2576 ≤ 35344
    omega
  have dstart : glueOff i < whirBytes := by have : gluedBytes = 2576 := rfl; omega
  have zbound : low + 24 * z.toList.length ≤ whirBytes := by rw [zlen]; unfold low whirBytes; omega
  have zstart : low < whirBytes := by unfold low whirBytes; omega
  have hpw := c.geo.pW
  have hpS := c.geo.pS
  have haddr := NativeRustcVm.toNat_add_ofNat (a := pA m) (i := glueOff i) (by unfold whirBytes at dstart; omega)
  let E31 := argEnv m st.data 2256 24 [(glueAddr m i, gluedBytes)] (fun _ ↦ 0) 0
  have wf31 : E31.WF := c.wf1 I.live.fr.frame.kept
    (Mapped.keeps (NativeRustcVm.Mapped.sub c.pout.1.1 dbound) I.live.fr.frame.kept)
    (NativeRustcVm.NoWrap.sub c.pout.1.2.1 dbound) (by
      rw [show (glueAddr m i).toNat = _ from haddr]
      unfold whirBytes at dbound
      rcases hpS with h | h <;> have := c.geo.hN <;> omega)
  have hm31 : Match E31 glueS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨Frame.rsp_evalA I.live.fr.frame, known_ptr rfl I.ptr, trivial⟩
      trivial trivial trivial
  have ga := glued_same (I.live.work.sub (o := glueOff i) (k := gluedBytes) dbound) (T.glued i hi)
  have loadStart : E31.load 1 24 8 = BitVec.ofNat 64 g.foldStart := load_ofMachine rfl ga.2.2.1
  refine exec_at (infix_of b31_in_code (by simp [b31]) hp) run_b31 wf31 nofun pc31 hm31 fun u hu pcu ↦ ?_
  have hlt : g.foldStart < 2 ^ 64 := by omega
  have nfold : (BitVec.ofNat 64 g.foldStart).toNat = g.foldStart := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have guard : SBool.eval E31 (.cmp .ult .W64 (.reg .rbp) (.load 1 24 8)) = false := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, loadStart, BitVec.ult, nfold,
      show (E31.regs .rbp).toNat = P.size from I.live.pointLen, decide_eq_false (Nat.not_lt_of_ge hgP)]
  simp only [PcOk, guard, Bool.false_eq_true, ite_false] at pcu
  have pc32 : u.pc = Host.addrOf (k + b32Offset) := pcu.trans (by rw [Nat.add_assoc]; rfl)
  have du : u.data.dmem = st.data.dmem := hu.dmem_eq wf31 rfl
  have fru := (c.blk I.live.fr wf31 hu (o' := 8) (by native_decide) (hi := 0) (by native_decide) (by native_decide)).1
  have ur15 : reg u.data .r15 = glueAddr m i := (hu.regs .r15 _ rfl).trans (by
      change E31.base 1 + 0#64 = _
      rw [BitVec.add_zero]
      exact Env.base_ofMachine _ _ _ _ (by rfl))
  have urax : reg u.data .rax = BitVec.ofNat 64 g.foldStart := (hu.regs .rax _ rfl).trans loadStart
  have urcx : (reg u.data .rcx).toNat = z.toList.length := by
    change (u.data.regs.get64 .rcx).toNat = _
    rw [hu.regs .rcx _ rfl]
    change (reg st.data .rbp - E31.load 1 24 8).toNat = _
    rw [loadStart, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, nfold, I.live.pointLen]; exact hgP),
      I.live.pointLen, nfold, zlen]
  let E32 := argEnv m u.data 2256 24 [] (fun _ ↦ 0) (Host.addrOf (k + b32Offset + b32.length)).toBitVec
  have wf32 : E32.WF := c.wf0 fru.frame.kept
  refine exec_at (infix_of b32_in_code (by simp [b32]) hp) run_b32 wf32 (fun _ _ ↦ rfl) pc32 (match_body fru)
    fun v hv pcv ↦ ?_
  have ubx : reg u.data .rbx = reg st.data .rbx := hu.regs .rbx _ rfl
  have ubp : reg u.data .rbp = reg st.data .rbp := hu.regs .rbp _ rfl
  have J : TerminalLive a m base u.data folded P.size t :=
    ⟨fru, du ▸ I.live.work, du ▸ I.live.len, du ▸ I.live.basePtr, du ▸ I.live.foldAt, du ▸ I.live.ts,
      ubx.trans I.live.residual, (congrArg BitVec.toNat ubp).trans I.live.pointLen⟩
  obtain ⟨fr, work, hl, hbase, hfa, hts⟩ := J.block c wf32 hv (o := 0) (by native_decide) (by native_decide) foldCap
  have e0 : reg v.data .rdi = loc m 48 := (hv.regs .rdi _ rfl).trans (eval_ptr0A 48)
  have e1 : reg v.data .rsi = glueAddr m i := (hv.regs .rsi _ rfl).trans ur15
  have e2 : reg v.data .rdx = off (pA m) low := by
    change v.data.regs.get64 .rdx = _
    rw [hv.regs .rdx _ rfl]
    change E32.load 0 128 8 + ((reg u.data .rax + reg u.data .rax * 2#64) * 8#64) = _
    have he : E32.load 0 128 8 = off (pA m) 32 := load_ofMachine rfl J.basePtr
    rw [he, NativeRustcVmX64.Arrays.ewBytesIndex, urax, nfold]
    exact off_off (pA m) 32 (24 * g.foldStart)
  have e3 : (reg v.data .rcx).toNat = z.toList.length := (congrArg BitVec.toNat (hv.regs .rcx _ rfl)).trans urcx
  have win := glued_same (work.sub (o := glueOff i) (k := gluedBytes) dbound) (T.glued i hi)
  have pbuf := NativeRustcVm.Layout.BufEWAt.of_same T.point (work.sub (o := 24) (k := 728) (by native_decide)) (by native_decide)
  have pwords : EWsAt v.data.dmem (off (pA m) 32) P.toList := by
    have hp := pbuf.2.2
    change EWsAt _ (off (off (pA m) 24) 8) P.toList at hp
    rw [off_off] at hp
    exact hp
  have zin : EWsAt v.data.dmem (off (pA m) low) z.toList := terminalSlice (m := m) (xs := P) pwords g.foldStart P.size
  have hle : 2256 + gluedEvalStack ≤ finalLevelStack := by native_decide
  have hpre : GluedEvalPre g v.data := by
    rw [GluedEvalPre, e0, e1, e2]
    refine ⟨(c.sctx (by native_decide)).stackOk (c.at_call (by native_decide) fr) hle, win, c.workSlice fr hle dstart dbound,
      ?_, c.inLoc (by native_decide) fr hle (by native_decide) (by native_decide), ?_⟩
    · show WhirIn _ _ (24 * (reg v.data .rcx).toNat) _
      rw [e3]; exact c.workSlice fr hle zstart zbound
    · rw [e3]
      refine c.got_call fr (by native_decide) hle (by native_decide) fun ar har ↦ ?_
      simp only [List.cons_append, List.mem_cons] at har
      rcases har with rfl | rfl | har
      · exact gotWork c dstart dbound
      · exact c.got_loc (j := 48) (n := 32) (by native_decide) (by native_decide)
      · split at har
        · rw [List.nil_append, List.mem_singleton] at har; subst ar; exact gotWork c zstart zbound
        · simp at har
  have claimCall := (I.claimAt.congr du).block wf32 hv (by native_decide)
    (ranges := [(0, 8)]) (by native_decide) (by native_decide)
  have w24u : WordAt u.data.dmem (loc m 24) weight.c0 := du ▸ I.acc0
  have w24 := bytes_blk wf32 hv (by native_decide) (rs := [(0, 8)]) (by native_decide)
    (j := 24) (by rw [NativeRustcVm.length_wordBytes]; native_decide) (by simp [NativeRustcVm.length_wordBytes]) w24u
  refine call_then pcv (hge g) hpre fun v' pc' sp' ⟨out, hc, hsv⟩ ↦ ?_
  rw [e0, e2, slice_eq e3 zin, Array.toArray_toList] at out
  rw [e0] at hc
  have ch := terminal_change hc
  obtain ⟨fr', keep⟩ := c.call (by native_decide) fr hle hsv sp' (lo := 48) (n := 32)
    (by native_decide) (by native_decide) (fun _ h ↦ .inr h) ch
  have live := terminal_after_call fr' work hl hbase hfa foldCap keep (c.workCall fr hle (by native_decide) ch)
    ((hsv.1 .rbx rfl).trans ((hv.regs .rbx _ rfl).trans J.residual))
    ((congrArg BitVec.toNat ((hsv.1 .rbp rfl).trans (hv.regs .rbp _ rfl))).trans J.pointLen)
    (c.ts_call (by native_decide) fr hle hsv (fun _ h ↦ c.loc_not_t (by native_decide) h) ch hts)
    (by decide : 48 + 32 ≤ 80 ∨ 136 ≤ 48 ∧ 48 + 32 ≤ 936)
  refine (terminal_tag hp c b33_in_code rfl (run_b33.trans (by rw [after_eq run_b33]))
    (by native_decide) fr' (pc'.trans (by rw [Nat.add_assoc]; rfl)) out.1).bind fun y ⟨kr, hd, pc⟩ ↦ ?_
  have keepR (r : Reg64) (hr : calleeSaved r = true) : reg y.data r = reg st.data r := by
    have h1 := NativeRustcVmX64.Arrays.regs_eq_of hm31 hu (rs := [.r12, .r13, .r14, .rbx, .rbp]) (by native_decide)
    have h2 := NativeRustcVmX64.Arrays.regs_eq_of (match_body fru) hv (rs := calleeRegs) (by native_decide)
    rw [kr r]
    have hreg : reg v'.data r = reg v.data r := hsv.1 r hr
    rw [hreg, h2 r (mem_calleeRegs hr)]
    by_cases h : r = .r15
    · subst r; exact ur15.trans I.ptr.symm
    · exact h1 r (by cases r <;> simp_all [calleeSaved])
  refine cont y (pc.trans (by rw [Nat.add_assoc]; rfl)) ⟨?_, ?_, (keepR .r15 rfl).trans I.ptr,
    (keepR .r12 rfl).trans I.count, hd ▸ KeepF.word keep (by native_decide) (by native_decide) (by native_decide) w24,
    (keepR .r14 rfl).trans I.acc1, (keepR .r13 rfl).trans I.acc2⟩ ?_
  · exact ⟨fr'.congr kr hd, hd ▸ live.work, hd ▸ live.len, hd ▸ live.basePtr, hd ▸ live.foldAt,
      hd ▸ live.ts, (kr .rbx).trans live.residual, (congrArg BitVec.toNat (kr .rbp)).trans live.pointLen⟩
  · exact (claimCall.call keep (by native_decide)).congr hd
  · have hval := out.2; rw [off_off] at hval; exact hd ▸ hval

omit [Host] in
private theorem count_nonzero {n i : Nat} (hs : n ≤ 5) (hi : i + 1 < n)
    (hz : 2576 * (n - (i + 1)) % (2 ^ 64) = 0) : False := by
  have hb : n - (i + 1) ≤ 5 := (Nat.sub_le ..).trans hs
  have cap : 2576 * (n - (i + 1)) < 18446744073709551616 :=
    (Nat.mul_le_mul_left 2576 hb).trans_lt (by native_decide)
  change 2576 * (n - (i + 1)) % 18446744073709551616 = 0 at hz
  rw [Nat.mod_eq_of_lt cap] at hz
  exact (Nat.ne_of_gt (Nat.mul_pos (by native_decide) (Nat.sub_pos_of_lt hi))) hz

/-- Add the returned cubic weight and walk to the next record, or finish the scan. -/
theorem gstep (hp : Placed code k) (c : Ctx a s level ba b w rounds m)
    (hge : ∀ g, Spec (Labels.label NativeRustcVmX64.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g))
    {base : MachineData} {st : MachineState} {folded tail : Array EW} {claim weight : EW} {t : TState}
    (T : TailDone a m base w folded tail claim t) {i : Nat} (hi : i < w.glued.size)
    (pc31 : st.pc = Host.addrOf (k + b31Offset)) (I : GluedInv a m base st.data w folded tail claim weight t i)
    {R : MachineState → Prop}
    (next : ∀ v, v.pc = Host.addrOf (k + b31Offset) → i + 1 < w.glued.size →
      GluedInv a m base v.data w folded tail claim (weight + glueValue w tail w.glued[i]) t (i + 1) →
      Eventually (step1 Host.exe) R v)
    (done : ∀ v, v.pc = Host.addrOf (k + b35Offset) → i + 1 = w.glued.size →
      GluedInv a m base v.data w folded tail claim (weight + glueValue w tail w.glued[i]) t (i + 1) →
      Eventually (step1 Host.exe) R v) : Eventually (step1 Host.exe) R st := by
  refine glueCall hp c hge T hi pc31 I fun u pc34 J valueAt ↦ ?_
  let value := glueValue w tail w.glued[i]
  let E := argEnv m u.data 2256 24 [] (fun _ ↦ 0) 0
  have wf : E.WF := c.wf0 J.live.fr.frame.kept
  refine exec_at (infix_of b34_in_code (by simp [b34]) hp) run_b34 wf nofun pc34 (match_body J.live.fr)
    fun v hv pcv ↦ ?_
  have cap : folded.size ≤ 32 := by rw [T.foldSize]; exact c.folded
  obtain ⟨fr, work, hl, hbase, hfold, hts⟩ := J.live.block c wf hv (o := 8) (by native_decide) (by native_decide) cap
  obtain ⟨w0, w1, w2⟩ := NativeRustcVm.ewAt_iff.mp valueAt
  rw [off_add] at w1 w2
  have e0 : E.load 0 56 8 = value.c0.toBitVec := load_ofMachine rfl w0
  have e1 : E.load 0 64 8 = value.c1.toBitVec := load_ofMachine rfl w1
  have e2 : E.load 0 72 8 = value.c2.toBitVec := load_ofMachine rfl w2
  have old0 : E.load 0 24 8 = weight.c0.toBitVec := load_ofMachine rfl J.acc0
  have accum : WordAt v.data.dmem (loc m 24) (weight + value).c0 := by
    have hw := wordAt_write hv (r := 0) (o := 24) (sz := 2288)
      (v := .bin .xor .W64 (.load 0 24 8) (.load 0 56 8)) rfl (by native_decide) (by native_decide)
    have he : (Sym.bin .xor .W64 (.load 0 24 8) (.load 0 56 8)).eval E = (weight + value).c0.toBitVec := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, old0, e0]
      rfl
    rw [he, UInt64.ofBitVec_toBitVec] at hw
    exact hw
  have accum1 : reg v.data .r14 = (weight + value).c1.toBitVec := by
    change v.data.regs.get64 .r14 = _
    rw [hv.regs .r14 _ rfl]
    change reg u.data .r14 ^^^ E.load 0 64 8 = _
    rw [J.acc1, e1]; rfl
  have accum2 : reg v.data .r13 = (weight + value).c2.toBitVec := by
    change v.data.regs.get64 .r13 = _
    rw [hv.regs .r13 _ rfl]
    change reg u.data .r13 ^^^ E.load 0 72 8 = _
    rw [J.acc2, e2]; rfl
  have ptr : reg v.data .r15 = glueAddr m (i + 1) := by
    change v.data.regs.get64 .r15 = _
    rw [hv.regs .r15 _ rfl]
    change 2576#64 + reg u.data .r15 = _
    rw [J.ptr, BitVec.add_comm 2576#64]
    change off (off (pA m) (glueOff i)) 2576 = _
    rw [off_off]
    apply congrArg (off (pA m))
    change 760 + 2576 * i + 2576 = 760 + 2576 * (i + 1)
    rw [Nat.mul_succ, Nat.add_assoc]
  have sz : w.glued.size ≤ 5 := T.gluedLe
  have reduce : (18446744073709549040#64 : BitVec 64) + reg u.data .r12 =
      BitVec.ofNat 64 (gluedBytes * (w.glued.size - (i + 1))) := by
    rw [J.count, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    change (18446744073709549040 + 2576 * (w.glued.size - i)) % (2 ^ 64) =
      2576 * (w.glued.size - (i + 1)) % (2 ^ 64)
    omega
  have count : reg v.data .r12 = BitVec.ofNat 64 (gluedBytes * (w.glued.size - (i + 1))) :=
    (hv.regs .r12 _ rfl).trans reduce
  have test : SBool.eval E (.not (.cmp .eq .W64
      (.bin .add .W64 (.lit 18446744073709549040) (.reg .r12)) (.lit 0))) = decide (i + 1 < w.glued.size) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    rw [show (18446744073709549040#64 : BitVec 64) + E.regs .r12 = _ from reduce]
    by_cases h : i + 1 < w.glued.size
    · rw [decide_eq_true h]
      have hn : (BitVec.ofNat 64 (gluedBytes * (w.glued.size - (i + 1)))) ≠ 0#64 := by
        intro he
        have hn := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat] at hn
        change (2576 * (w.glued.size - (i + 1))) % (2 ^ 64) = 0 at hn
        exact count_nonzero sz h hn
      simp only [beq_eq_false_iff_ne.mpr hn, Bool.not_false]
    · rw [decide_eq_false h, show w.glued.size - (i + 1) = 0 by omega]
      rfl
  have C' := J.claimAt.block wf hv (by native_decide) (ranges := [(24, 32)]) (by native_decide) (by native_decide)
  have state : GluedInv a m base v.data w folded tail claim (weight + value) t (i + 1) :=
    ⟨⟨fr, work, hl, hbase, hfold, hts, (hv.regs .rbx _ rfl).trans J.live.residual,
      (congrArg BitVec.toNat (hv.regs .rbp _ rfl)).trans J.live.pointLen⟩,
      C', ptr, count, accum, accum1, accum2⟩
  simp only [PcOk, test] at pcv
  by_cases hn : i + 1 < w.glued.size
  · simp only [decide_eq_true hn, ite_true] at pcv
    exact next v (pcv.trans (label_of_infix hp b31_in_code (by native_decide))) hn state
  · simp only [decide_eq_false hn, Bool.false_eq_true, ite_false] at pcv
    exact done v (pcv.trans (by rw [Nat.add_assoc]; rfl)) (Nat.le_antisymm (Nat.succ_le_of_lt hi) (Nat.le_of_not_gt hn)) state

end

end NativeRustcVmX64.Whir.Levels.FL
