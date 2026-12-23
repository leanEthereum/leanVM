module

public import NativeRustcVmX64.Whir.FinalLevel.Steps
public import NativeRustcVmX64.Whir.RowsMove
public import NativeRustcVmX64.Whir.State
public import Bridge.NativeRustcVmX64.Code.Vm.TStateQueryOpenings.Names

namespace NativeRustcVmX64.Whir.Levels.FL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.FinalLevel
open NativeRustcVmX64.Whir (WhirStateAt.agree)

open NativeRustcVm (WordAt BufWordsAt EWsAt)

@[expose] public section

abbrev posA (m : MachineData) := off (pA m) 13648
abbrev plainA (m : MachineData) := off (pA m) 32

/-- At the subspace-table call the authenticated rows have moved out of its result
slot, and the original alpha slice's checked bounds are recorded in R13/R14. -/
structure Opened (a : NativeRustcVm.Region) (m d : MachineData) (w : WhirStateW)
    (folded : Array EW) (qs : Array UInt64) (rows : RowsW) (t : TState) : Prop where
  fr : Fr m 8 d
  whir : WhirAt d.dmem (pA m) w
  ts : TStateAt d.dmem (tA m) a t
  foldSize : folded.size = 2 ^ mu m
  foldAt : EWsAt d.dmem (loc m 936) folded.toList
  queries : BufWordsAt d.dmem (qA m) queryCap qs.toList
  rows : RowsAt d.dmem (loc m 160) a (mA m) rows
  index : WordAt d.dmem (loc m 32) (UInt64.ofBitVec (reg m .rsi))
  pos : WordAt d.dmem (loc m 24) (UInt64.ofBitVec (posA m))
  qlen : WordAt d.dmem (loc m 40) qs.size.toUInt64
  flen : WordAt d.dmem (loc m 80) (2 ^ mu m).toUInt64
  transcriptReg : reg d .r12 = tA m
  residual : reg d .rbx = reg m .r9
  start : reg d .rbp = reg m .r8
  base : reg d .rax = plainA m
  alphaBase : reg d .r13 = plainA m
  rest : reg d .r14 = BitVec.ofNat 64 (w.alphas.size - alphaStart m)

end

public section

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {alphas : Array EW} {m : MachineData}

namespace Ctx

variable (c : Ctx a s level ba b w alphas m)
include c

theorem work_sub {j n : Nat} (hj : j < whirBytes) (h : j + n ≤ whirBytes) :
    ∃ b ∈ (stackBelow m finalLevelStack, finalLevelStack + 8) ::
      ([(tA m, tstateBytes), (a.addr, a.size), (pA m, whirBytes), (rspOf m + 8#64, 24)] ++ rodataAreas),
      b.1.toNat ≤ (off (pA m) j).toNat ∧ (off (pA m) j).toNat + n ≤ b.1.toNat + b.2 := by
  have hn := c.geo.pW
  have hx : (off (pA m) j).toNat = (pA m).toNat + j := toNat_off (by unfold whirBytes at hj; omega)
  refine ⟨(pA m, whirBytes), by simp, ?_, ?_⟩
  · change (pA m).toNat ≤ (off (pA m) j).toNat
    rw [hx]; omega
  · change (off (pA m) j).toNat + n ≤ (pA m).toNat + whirBytes
    rw [hx]; omega

theorem work_frame_same {d d' : Mem 64} {hi : Nat} (hhi : hi ≤ 2256)
    (hs : NativeRustcVm.SameOutside d d' (NativeRustcVm.InRange (fa m) hi)) :
    NativeRustcVm.Layout.Same d d' (pA m) whirBytes := by
  have g := c.geo
  apply c.same_frame (hhi.trans (by native_decide)) hs g.pW
  rcases g.pS with hp | hp
  · exact .inl (hp.trans (Nat.sub_le_sub_left (by decide : 2256 ≤ 5232) _))
  · have hN := g.hN
    exact .inr ((show (rspOf m).toNat - 2256 + hi ≤ (rspOf m).toNat + 32 by omega).trans hp)

theorem area_frame {d d' : Mem 64} {hi : Nat} (hhi : hi ≤ 2256)
    (hs : NativeRustcVm.SameOutside d d' (NativeRustcVm.InRange (fa m) hi)) :
    NativeRustcVm.Layout.Same d d' a.addr a.size := by
  have g := c.geo
  apply c.same_frame (hhi.trans (by native_decide)) hs g.aW
  rcases g.aS with ha | ha
  · exact .inl (ha.trans (Nat.sub_le_sub_left (by decide : 2256 ≤ 5232) _))
  · have hN := g.hN
    exact .inr ((show (rspOf m).toNat - 2256 + hi ≤ (rspOf m).toNat + 8 by omega).trans ha)

theorem workIn : WhirIn m (pA m) whirBytes finalLevelStack := by
  have hp := c.pout.1
  exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2.2.2.1⟩

theorem areaIn : WhirIn m a.addr a.size finalLevelStack :=
  ⟨c.ts.footprint.2.1, c.wt.2.2.2.1.2.1⟩

theorem frameWorkApart {j n o l : Nat} (hj : j < 2288) (hjn : j + n ≤ 2288)
    (ho : o < whirBytes) (hol : o + l ≤ whirBytes) : NativeRustcVm.Apart (loc m j) n (off (pA m) o) l := by
  have g := c.geo
  have hn := g.pW
  have hx : (off (pA m) o).toNat = (pA m).toNat + o := toNat_off (by unfold whirBytes at ho; omega)
  unfold NativeRustcVm.Apart
  rw [c.loc_toNat hj, hx]
  have := g.pS; have := g.hN
  unfold whirBytes at hol
  omega

set_option maxRecDepth 2048 in
theorem openWorkKeep {d d' : MachineData} (hf : Fr m 0 d)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦
      (NativeRustcVm.InRange (loc m 208) rowsBytes q ∨ NativeRustcVm.InRange (tA m) tstateBytes q ∨
        NativeRustcVm.InRange (mA m) merkleBytes q) ∨
      NativeRustcVm.InRange (stackBelow d queryOpeningsStack) queryOpeningsStack q)) :
    NativeRustcVm.Layout.Same d.dmem d'.dmem (pA m) merkleOff := by
  have g := c.geo
  have hPN := g.pW
  have hPS := g.pS
  have hma : (mA m).toNat = (pA m).toNat + merkleOff := toNat_off (by unfold merkleOff; omega)
  refine c.same_call (o := 0) (N' := queryOpeningsStack) (x := pA m) (n := merkleOff)
    (by native_decide) hf (by native_decide) hs (by unfold merkleOff; omega) ?_ ?_
  · have := g.pS; have := g.hN; unfold merkleOff; omega
  · intro j hj hq
    have hj' : j < 15456 := hj
    have hx : (pA m + BitVec.ofNat 64 j).toNat = (pA m).toNat + j :=
      NativeRustcVm.toNat_add_ofNat (by omega)
    rcases hq with hq | hq | hq
    · exact c.loc_not_work (by native_decide) hq
        (NativeRustcVm.inRange_add (by unfold whirBytes; omega) (by decide : whirBytes ≤ 2 ^ 64))
    · rw [c.inT, hx] at hq
      have := g.pT; omega
    · have hmb : merkleBytes = 19888 := rfl
      rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; rw [hma, hmb]; unfold merkleOff; omega), hma, hx] at hq
      have : merkleOff = 15456 := rfl
      omega

end Ctx
end

private abbrev s9 := after b9 work
private abbrev s10 := after b10 body
private abbrev s11 := after b11 workDx
private abbrev clampQ : SBool := .cmp .ult .W64 (.load 1 13640 8) (.lit 227)
private abbrev queryLen : Sym := .ite clampQ (.load 1 13640 8) (.lit 0)
private abbrev queryPtr : Sym := .ite clampQ.not (.lit 8) (.bin .add .W64 (.load 0 2280 8) (.lit 13648))
private abbrev clampA : SBool := .cmp .ult .W64 (.load 1 24 8) (.lit 31)
private abbrev alphaLen : Sym := .ite clampA.not (.lit 0) (.load 1 24 8)

private theorem blockWrites {S : SState} {n : Nat}
    (h : S.mem.all (fun e ↦ e.r == 0 && decide (e.off + e.n ≤ n)) = true) :
    ∀ e ∈ S.mem, e.r = 0 ∧ e.off + e.n ≤ n := by
  simpa only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using h

private theorem blockWord [Labels] {e : Env} {S : SState} {d : MachineData} {i : Nat} {v : Sym}
    (hm : Match e S d) {p : BitVec 64} (h : e.regions[0]? = some (p, 2288)) (hi : i + 8 ≤ 2288)
    (hw : (List.range 8).all (fun t ↦ findWrite 0 (i + t) S.mem == some (v, t)) = true)
    {u : UInt64} (hv : v.eval e = u.toBitVec) : WordAt d.dmem (off p i) u := by
  have hi' : ∀ t < 8, findWrite 0 (i + t) S.mem = some (v, t) := by
    simpa only [List.all_eq_true, List.mem_range, beq_iff_eq] using hw
  have hh := wordAt_write hm h hi hi'
  rwa [hv, UInt64.ofBitVec_toBitVec] at hh

private theorem wordLT {n k : Nat} (hn : n < k) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 k) = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
  omega

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {alphas : Array EW} {m : MachineData} {k : Nat}

private theorem openedRows (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    {st : MachineState} {folded : Array EW} {qs : Array UInt64} {rows : RowsW} {t : TState}
    (hpc : st.pc = Host.addrOf (k + b11Offset)) (hf : Fr m 8 st.data)
    (hwork : reg st.data .rdx = pA m) (hwhir : WhirAt st.data.dmem (pA m) w)
    (hfoldSize : folded.size = 2 ^ mu m) (hfold : EWsAt st.data.dmem (loc m 936) folded.toList)
    (hqs : BufWordsAt st.data.dmem (qA m) queryCap qs.toList) (hts : TStateAt st.data.dmem (tA m) a t)
    (hrows : RowsAt st.data.dmem (loc m 208) a (mA m) rows)
    (hidx : WordAt st.data.dmem (loc m 32) (UInt64.ofBitVec (reg m .rsi)))
    (hpos : WordAt st.data.dmem (loc m 24) (UInt64.ofBitVec (posA m)))
    (ht : reg st.data .r12 = tA m) (hr : reg st.data .rbx = reg m .r9)
    (hp0 : reg st.data .rbp = reg m .r8) (hql : reg st.data .r14 = BitVec.ofNat 64 qs.size)
    (hfl : reg st.data .r15 = BitVec.ofNat 64 (2 ^ mu m)) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b12Offset) ∧
      Opened a m d.data w folded qs rows t) st := by
  let env := argEnv m st.data 2256 24 [(pA m, 35344)]
  have g := c.geo
  have hwf : env.WF := c.wf1 hf.frame.kept (Mapped.keeps c.pout.1.1 hf.frame.kept) g.pW
    (g.pS.imp_left fun h ↦ Nat.le_trans h (Nat.sub_le_sub_left (by native_decide) _))
  have hm : Match env workDx st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨Frame.rsp_evalA hf.frame, known_ptr rfl hwork, trivial⟩ trivial trivial trivial
  have hlen : env.load 1 24 8 = BitVec.ofNat 64 w.alphas.size := by
    have h := load_ofMachine (r := 1) (o := 24) (m := st.data)
      (rs := [(fa m, 2288), (pA m, 35344)]) (vs := fun _ ↦ 0) (ret := 0) rfl hwhir.alphas.2.1
    rwa [Array.length_toList] at h
  have hsz : w.alphas.size ≤ stackCap := by simpa only [Array.length_toList] using hwhir.alphas.1
  have hb : clampA.eval env = true := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hlen]
    exact wordLT (by unfold stackCap at hsz; omega : w.alphas.size < 31) (by native_decide)
  have ha : alphaLen.eval env = BitVec.ofNat 64 w.alphas.size := by
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hlen] at hb ⊢
    rw [hb]; rfl
  have hstart : alphaStart m ≤ w.alphas.size := by have := c.alpha_size; omega
  have hsb : reg st.data .rbp = BitVec.ofNat 64 (alphaStart m) := by rw [hp0]; simp [alphaStart]
  refine exec_at (infix_of b11_in_code (by native_decide) hp) run_b11 hwf nofun hpc hm fun d hm' pc ↦ .done _ ?_
  rw [← after_eq run_b11] at hm'
  have hw : ∀ e ∈ s11.mem, e.r = 0 ∧ e.off + e.n ≤ 208 := blockWrites (by native_decide)
  have hmid : MidOk 2256 8 slots s11 = true := by native_decide
  obtain ⟨hf', hs⟩ := c.blk hf hwf hm' hmid (by native_decide) hw
  have hsame := c.work_frame_same (by native_decide) hs
  have hwh' : WhirAt d.data.dmem (pA m) w := WhirStateAt.agree hwhir fun i hi _ ↦
    hsame i (by unfold stateBytes at hi; unfold whirBytes; omega)
  have hqs' : BufWordsAt d.data.dmem (qA m) queryCap qs.toList :=
    NativeRustcVmX64.Whir.bufWordsAt_of_agree (fun i hi _ ↦ by
      rw [off_off]; exact hsame _ (by unfold queriesOff queryBufBytes queryCap whirBytes at *; omega))
      (by decide : 8 + 8 * queryCap ≤ queryBufBytes) hqs
  have writeIn : writesIn s11 = true := writesIn_of_mid hmid
  have hfkeep : EWsAt d.data.dmem (loc m 936) folded.toList := by
    apply bytes_blk hwf hm' writeIn (rs := [(0, 208)]) (by native_decide) _ _ hfold
    · rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hfoldSize]
      have := c.folded; unfold foldedCap at this; omega
    · intro p hp; simp only [List.mem_singleton] at hp; subst p; left; native_decide
  have copy : ∀ i < 6, ∀ u : UInt64, WordAt st.data.dmem (off (loc m 208) (8 * i)) u →
      WordAt d.data.dmem (off (loc m 160) (8 * i)) u := by
    intro i hi u h
    rw [off_off] at h ⊢
    have hv : (.load 0 (208 + 8 * i) 8 : Sym).eval env = u.toBitVec := load_ofMachine (r := 0) rfl h
    interval_cases i <;> exact blockWord hm' rfl (by native_decide) (by native_decide) hv
  have hmerkle : NativeRustcVm.Layout.Same st.data.dmem d.data.dmem (mA m) (8 * queryCap) :=
    hsame.sub (o := merkleOff) (k := 8 * queryCap) (by native_decide)
  have hrw := rowsAt_move hrows copy (c.area_frame (by native_decide) hs) hmerkle
  have testFalse : (BitVec.ofNat 64 w.alphas.size).ult (BitVec.ofNat 64 (alphaStart m)) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    unfold stackCap at hsz
    omega
  have hpc' : d.pc = Host.addrOf (k + b12Offset) := by
    change d.pc = (if (alphaLen.eval env).ult (reg st.data .rbp) then Labels.label label_26
      else Host.addrOf (k + b11Offset + b11.length)) at pc
    rw [ha, hsb, testFalse, Nat.add_assoc, b11_next] at pc
    exact pc
  have hk : ∀ r ∈ [Reg64.r12, .rbx, .rbp], reg d.data r = reg st.data r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hm'.regs .r12 (.reg .r12) (by native_decide)
    · exact hm'.regs .rbx (.reg .rbx) (by native_decide)
    · exact hm'.regs .rbp (.reg .rbp) (by native_decide)
  have hbase : reg d.data .rax = plainA m := hm'.regs .rax (.ptr 1 32) (by native_decide)
  have haBase : reg d.data .r13 = plainA m := by
    have hv := hm'.regs .r13 (.ite clampA (.ptr 1 32) (.reg .r13)) (by native_decide)
    simp only [Sym.eval, hb, ite_true] at hv
    exact hv
  have hrest : reg d.data .r14 = BitVec.ofNat 64 (w.alphas.size - alphaStart m) := by
    have hv := hm'.regs .r14 (.bin .sub .W64 alphaLen (.reg .rbp)) (by native_decide)
    change reg d.data .r14 = alphaLen.eval env - reg st.data .rbp at hv
    rw [hv, ha, hsb, show BitVec.ofNat 64 w.alphas.size =
      BitVec.ofNat 64 (w.alphas.size - alphaStart m) + BitVec.ofNat 64 (alphaStart m) by
        rw [← BitVec.ofNat_add, Nat.sub_add_cancel hstart]]
    bv_omega
  have keepWord {o : Nat} {v : UInt64} (ho : o + 8 ≤ 2288)
      (hmiss : o + 8 ≤ 40) (hw : WordAt st.data.dmem (loc m o) v) : WordAt d.data.dmem (loc m o) v := by
    apply bytes_blk hwf hm' writeIn (rs := [(40, 208)]) (by native_decide) _ _ hw
    · exact ho
    · intro p hp; simp only [List.mem_singleton] at hp; subst p; exact .inr hmiss
  exact ⟨hpc', ⟨hf', hwh', c.ts_frame (by native_decide) (hm'.kept hwf) hs hts, hfoldSize, hfkeep,
    hqs', hrw, keepWord (by native_decide) (by native_decide) hidx, keepWord (by native_decide) (by native_decide) hpos,
    blockWord (v := .reg .r14) hm' rfl (by native_decide) (by native_decide) hql,
    blockWord (v := .reg .r15) hm' rfl (by native_decide) (by native_decide) hfl,
    (hk .r12 (by simp)).trans ht, (hk .rbx (by simp)).trans hr, (hk .rbp (by simp)).trans hp0,
    hbase, haBase, hrest⟩⟩

set_option maxRecDepth 2048 in
/-- Open the exact sampled positions, test the returned option, and move the authenticated
rows before the table may reuse the option's storage. -/
theorem openRows (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    (hqo : ∀ a s qs, Spec (Labels.label NativeRustcVmX64.Vm.TStateQueryOpenings.entryLabel)
      (QueryOpeningsPre a s qs) (QueryOpeningsPost a s qs))
    {st : MachineState} {folded : Array EW} {qs : Array UInt64} {t : TState}
    (hpc : st.pc = Host.addrOf (k + b9Offset)) (hq : Queried a m st.data w folded qs t)
    (hrun : runF level b w alphas m s = (C3 (reg m .rsi).toNat (mu m) (laneFolds m) b w alphas folded qs).run t)
    (cont : ∀ d rows t', d.pc = Host.addrOf (k + b12Offset) → Opened a m d.data w folded qs rows t' →
      runF level b w alphas m s = (C4 (reg m .rsi).toNat (mu m) (laneFolds m) b w alphas folded qs rows).run t' →
      Eventually (step1 Host.exe) (Goal a s level b w alphas m) d) :
    Eventually (step1 Host.exe) (Goal a s level b w alphas m) st := by
  let ret := (Host.addrOf (k + b9Offset + b9.length)).toBitVec
  let env := argEnv m st.data 2256 24 [(pA m, 35344)] (fun _ ↦ 0) ret
  have g := c.geo
  have hwf : env.WF := c.wf1 hq.fr.frame.kept (Mapped.keeps c.pout.1.1 hq.fr.frame.kept) g.pW
    (g.pS.imp_left fun h ↦ Nat.le_trans h (Nat.sub_le_sub_left (by native_decide) _))
  have hpw := c.arg_keep hq.fr.same (i := 2) (by native_decide)
  have hpLoad : env.load 0 2280 8 = pA m := load_ofMachine (r := 0) rfl hpw
  have hm : Match env work st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨Frame.rsp_evalA hq.fr.frame, trivial⟩ trivial trivial ⟨hpLoad.trans (eval_ptr (i := 1) rfl).symm, trivial⟩
  have hn : qs.size ≤ queryCap := by simpa only [Array.length_toList] using hq.queries.1
  have hx : env.load 1 13640 8 = BitVec.ofNat 64 qs.size := by
    have h := load_ofMachine (r := 1) (o := 13640) (m := st.data)
      (rs := [(fa m, 2288), (pA m, 35344)]) (vs := fun _ ↦ 0) (ret := ret) rfl hq.queries.2.1
    rwa [Array.length_toList] at h
  have hc : clampQ.eval env = true := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hx]
    exact wordLT (by unfold queryCap at hn; omega : qs.size < 227) (by native_decide)
  have hL : queryLen.eval env = BitVec.ofNat 64 qs.size := by
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hx] at hc ⊢
    rw [hc]; rfl
  have hP : queryPtr.eval env = posA m := by
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hx, hpLoad] at hc ⊢
    rw [hc]; rfl
  refine exec_at (infix_of b9_in_code (by native_decide) hp) run_b9 hwf (fun _ _ ↦ rfl) hpc hm fun d hm' pc ↦ ?_
  rw [← after_eq run_b9] at hm'
  have hmid : MidOk 2256 0 slots s9 = true := by native_decide
  have hw : ∀ e ∈ s9.mem, e.r = 0 ∧ e.off + e.n ≤ 32 := blockWrites (by native_decide)
  obtain ⟨hf, hs⟩ := c.blk hq.fr hwf hm' hmid (by native_decide) hw
  have hOut : reg d.data .rdi = loc m 208 := hm'.regs .rdi (.ptr 0 208) (by native_decide)
  have hT : reg d.data .rsi = tA m := (hm'.regs .rsi (.reg .r12) (by native_decide)).trans hq.transcriptReg
  have hI : reg d.data .rdx = reg m .rsi := (hm'.regs .rdx (.load 0 32 8) (by native_decide)).trans
    (load_ofMachine (r := 0) rfl hq.index)
  have hQ : reg d.data .rcx = posA m := (hm'.regs .rcx queryPtr (by native_decide)).trans hP
  have hMx : reg d.data .r9 = mA m := by
    have he := hm'.regs .r9 (.bin .add .W64 (.load 0 2280 8) (.lit 15456)) (by native_decide)
    change reg d.data .r9 = env.load 0 2280 8 + 15456#64 at he
    rw [he, hpLoad]; rfl
  have h8 : reg d.data .r8 = BitVec.ofNat 64 qs.size := (hm'.regs .r8 queryLen (by native_decide)).trans hL
  have h8n : (reg d.data .r8).toNat = qs.size := by rw [h8, BitVec.toNat_ofNat]; unfold queryCap at hn; omega
  have ha := c.at_call (o := 0) (by native_decide) hf
  have hle : 2256 - 0 + queryOpeningsStack ≤ finalLevelStack := by native_decide
  have hwt := c.whirT ha hf.same hle
  have hj : 13648 + 8 * qs.size ≤ whirBytes := by unfold queryCap at hn; unfold whirBytes; omega
  have hmo : merkleOff + merkleBytes ≤ whirBytes := le_of_eq whirBytes_eq.symm
  have hpo := c.whirOut ha hle (WL.whirOut_sub c.pout hj)
  have hmw := c.whirOut ha hle (WL.whirOut_sub c.pout hmo)
  have ht := c.ts_frame (by native_decide) (hm'.kept hwf) hs hq.ts
  have hsW := c.work_frame_same (by native_decide) hs
  have ho : OutOk d.data (tA m) a (loc m 208) rowsBytes queryOpeningsStack :=
    c.outLoc (o := 0) (by native_decide) hf hle (j := 208) (n := rowsBytes) (by native_decide) (by native_decide)
  have hpre : QueryOpeningsPre a t qs d.data := by
    simp only [QueryOpeningsPre, hOut, hT, hI, hQ, h8n, hMx]
    refine ⟨hwt.1, hwt.2.1, ht, hwt.2.2.2.1, fun root hr ↦ hq.oo.1 root (Array.mem_of_getElem? hr),
      trivial, hn, ?_, hpo.1.2.1, hpo.1.2.2.2.2.1, ?_, ho,
      hmw.1, c.frameWorkApart (by native_decide) (by native_decide) (by native_decide) hmo, ?_⟩
    · have hsub : NativeRustcVm.Layout.Same st.data.dmem d.data.dmem (posA m) (8 * qs.size) :=
        hsW.sub hj
      have hpos : qA m + 8#64 = posA m := by
        change off (off (pA m) queriesOff) 8 = posA m
        rw [off_off]
        rfl
      have hq0 : NativeRustcVm.WordsAt st.data.dmem (posA m) qs.toList := hpos ▸ hq.queries.2.2
      exact NativeRustcVm.Tables.WordsAt.of_same hq0 hsub (by rw [Array.length_toList])
    · apply Or.inl
      have hPN := g.pW
      have hpos : (posA m).toNat = (pA m).toNat + 13648 := toNat_off (by omega)
      have hma : (mA m).toNat = (pA m).toNat + 15456 := toNat_off (by
        change (pA m).toNat + 15456 < 2 ^ 64; omega)
      rw [hpos, hma]; unfold queryCap at hn; omega
    · apply c.got_call hf (by native_decide) hle (by native_decide)
      intro ar har
      simp only [List.mem_cons, List.not_mem_nil, or_false] at har
      rcases har with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(tA m, tstateBytes), by simp, le_rfl, le_rfl⟩
      · exact ⟨(a.addr, a.size), by simp, le_rfl, le_rfl⟩
      · exact c.got_loc (j := 208) (n := rowsBytes) (by native_decide) (by native_decide)
      · exact c.work_sub (by native_decide) hmo
      · exact c.got_rc
  refine call_then pc (hqo a t qs) hpre fun d2 hp2 hsp2 post ↦ ?_
  obtain ⟨hopt, hnext, hmem, hsv⟩ := post
  rw [hOut, hI, hMx] at hopt
  rw [hT, hI] at hnext
  rw [hOut, hT, hMx] at hmem
  have hs2 : NativeRustcVm.SameOutside d.data.dmem d2.data.dmem (fun q ↦
      (NativeRustcVm.InRange (loc m 208) rowsBytes q ∨ NativeRustcVm.InRange (tA m) tstateBytes q ∨
        NativeRustcVm.InRange (mA m) merkleBytes q) ∨
      NativeRustcVm.InRange (stackBelow d.data queryOpeningsStack) queryOpeningsStack q) := by
    apply NativeRustcVm.SameOutside.mono hmem
    intro q hq; rcases hq with hq | hq | hq | hq
    · exact .inl (.inl hq)
    · exact .inl (.inr (.inl hq))
    · exact .inl (.inr (.inr hq))
    · exact .inr hq
  obtain ⟨hf2, hkeep⟩ := c.call (o := 0) (by native_decide) hf hle hsv hsp2
    (lo := 208) (n := rowsBytes) (by native_decide) (by native_decide) (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inr hq
      · exact .inl (.inr hq)
      · exact .inl (c.m_outs hq)) hs2
  have hw2 := c.openWorkKeep hf hs2
  have hww : WhirAt d2.data.dmem (pA m) w := WhirStateAt.agree hq.whir fun i hi _ ↦
    (hw2 i (by unfold stateBytes at hi; unfold merkleOff; omega)).trans
      (hsW i (by unfold stateBytes at hi; unfold whirBytes; omega))
  have hq2 : BufWordsAt d2.data.dmem (qA m) queryCap qs.toList :=
    NativeRustcVmX64.Whir.bufWordsAt_of_agree (n := queryBufBytes) (fun i hi _ ↦ by
      rw [off_off]
      exact (hw2 _ (by unfold queriesOff queryBufBytes queryCap merkleOff at *; omega)).trans
        (hsW _ (by unfold queriesOff queryBufBytes queryCap whirBytes at *; omega))) (by native_decide) hq.queries
  have keepFold : EWsAt d2.data.dmem (loc m 936) folded.toList := by
    have hF : 936 + (folded.toList.flatMap NativeRustcVm.ewBytes).length ≤ 2288 := by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hq.foldSize]
      have := c.folded; unfold foldedCap at this; omega
    exact bytes_call hkeep (by native_decide) hF (by right; native_decide)
      (bytes_blk hwf hm' (writesIn_of_mid hmid) (rs := [(0,32)]) (by native_decide) hF
        (by intro x hx; simp only [List.mem_singleton] at hx; subst x; left; native_decide) hq.foldAt)
  have idx2 : WordAt d2.data.dmem (loc m 32) (UInt64.ofBitVec (reg m .rsi)) :=
    bytes_call hkeep (by native_decide) (by rw [NativeRustcVm.length_wordBytes]; native_decide)
      (by left; rw [NativeRustcVm.length_wordBytes]; native_decide)
      (bytes_blk hwf hm' (writesIn_of_mid hmid) (rs := [(0,32)]) (by native_decide)
        (by rw [NativeRustcVm.length_wordBytes]; native_decide)
        (by intro x hx; simp only [List.mem_singleton] at hx; subst x; left; native_decide) hq.index)
  have pos2 : WordAt d2.data.dmem (loc m 24) (UInt64.ofBitVec (posA m)) :=
    bytes_call hkeep (by native_decide) (by rw [NativeRustcVm.length_wordBytes]; native_decide)
      (by left; rw [NativeRustcVm.length_wordBytes]; native_decide)
      (blockWord (v := queryPtr) hm' rfl (by native_decide) (by native_decide) hP)
  have keepR : ∀ r ∈ [Reg64.r12, .rbx, .rbp, .r15], reg d2.data r = reg st.data r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (hsv.1 .r12 rfl).trans (hm'.regs .r12 (.reg .r12) (by native_decide))
    · exact (hsv.1 .rbx rfl).trans (hm'.regs .rbx (.reg .rbx) (by native_decide))
    · exact (hsv.1 .rbp rfl).trans (hm'.regs .rbp (.reg .rbp) (by native_decide))
    · exact (hsv.1 .r15 rfl).trans (hm'.regs .r15 (.reg .r15) (by native_decide))
  have r14 : reg d2.data .r14 = BitVec.ofNat 64 qs.size := (hsv.1 .r14 rfl).trans
    ((hm'.regs .r14 queryLen (by native_decide)).trans hL)
  have hp10 : d2.pc = Host.addrOf (k + b10Offset) := hp2.trans (by rw [Nat.add_assoc, b9_next])
  have hwf2 := c.wf0 hf2.frame.kept (ret := 0)
  have hm2 := match_body hf2 (ret := 0)
  refine exec_at (infix_of b10_in_code (by native_decide) hp) run_b10 hwf2 nofun hp10 hm2 fun d3 hm3 pc3 ↦ ?_
  rw [← after_eq run_b10] at hm3
  have hd : d3.data.dmem = d2.data.dmem := hm3.dmem_eq hwf2 (by native_decide)
  have hf3 : Fr m 8 d3.data := ⟨Frame.of_blockA hf2.frame hwf2 hm3 (by native_decide) slots_le, by rw [Sm, hd]; exact hf2.same⟩
  have hptr : reg d3.data .rdx = pA m := (hm3.regs .rdx (.load 0 2280 8) (by native_decide)).trans
    (load_ofMachine (r := 0) rfl (c.arg_keep hf2.same (i := 2) (by native_decide)))
  have keep3 : ∀ r ∈ [Reg64.r12, .rbx, .rbp, .r14, .r15], reg d3.data r = reg d2.data r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hm3.regs .r12 (.reg .r12) (by native_decide)
    · exact hm3.regs .rbx (.reg .rbx) (by native_decide)
    · exact hm3.regs .rbp (.reg .rbp) (by native_decide)
    · exact hm3.regs .r14 (.reg .r14) (by native_decide)
    · exact hm3.regs .r15 (.reg .r15) (by native_decide)
  change d3.pc = (if ((argEnv m d2.data 2256 24 []).load 0 208 8 == 0#64) then
    Labels.label label_25 else Host.addrOf (k + b10Offset + b10.length)) at pc3
  rcases hres : (queryOpenings (reg m .rsi).toNat qs).run t with _ | ⟨rows, t'⟩
  · rw [hres] at hopt
    have hz : (argEnv m d2.data 2256 24 []).load 0 208 8 = 0#64 := load_ofMachine (r := 0) rfl hopt
    rw [hz] at pc3
    exact none41 hp c hf3 (pc3.trans (l25 hp)) (by rw [hrun, C3]; exact run_bind_none hres)
  · rw [hres] at hopt
    obtain ⟨pointer, hnon, hpte, _⟩ := (show RowsAt d2.data.dmem (loc m 208) a (mA m) rows from hopt).bytes
    have hl : (argEnv m d2.data 2256 24 []).load 0 208 8 = pointer := load_ofMachine (r := 0) rfl hpte
    have hp11 : d3.pc = Host.addrOf (k + b11Offset) := by
      rw [hl, Nat.add_assoc, b10_next] at pc3
      have hne : pointer ≠ 0#64 := hnon
      simpa only [beq_iff_eq, hne, ite_false] using pc3
    have ht3 : TStateAt d3.data.dmem (tA m) a t' := hd.symm ▸ hnext rows t' hres
    refine (openedRows hp c hp11 hf3 hptr (hd.symm ▸ hww) hq.foldSize (hd.symm ▸ keepFold)
      (hd.symm ▸ hq2) ht3 (hd.symm ▸ hopt) (hd.symm ▸ idx2) (hd.symm ▸ pos2)
      ((keep3 .r12 (by simp)).trans ((keepR .r12 (by simp)).trans hq.transcriptReg))
      ((keep3 .rbx (by simp)).trans ((keepR .rbx (by simp)).trans hq.residual))
      ((keep3 .rbp (by simp)).trans ((keepR .rbp (by simp)).trans hq.start))
      ((keep3 .r14 (by simp)).trans r14) ?_).bind fun d4 ⟨hp4, ho⟩ ↦ cont d4 rows t' hp4 ho ?_
    · rw [keep3 .r15 (by simp), keepR .r15 (by simp), ← hq.len]; simp
    · rw [hrun, C3]; exact run_bind_some hres

end
end NativeRustcVmX64.Whir.Levels.FL
