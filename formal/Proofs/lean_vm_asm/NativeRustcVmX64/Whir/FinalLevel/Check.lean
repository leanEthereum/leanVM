module

public import NativeRustcVmX64.Whir.FinalLevel.Open
public import NativeRustcVm.Arrays.ReadLemmas
public import Bridge.NativeRustcVmX64.Code.Vm.EachRowOfFinalLevel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SubspaceTable.Names

namespace NativeRustcVmX64.Whir.Levels.FL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.FinalLevel
open NativeRustcVm (WordAt EWsAt BufWordsAt)

private abbrev Safe (i : Nat) := (16 ≤ i ∧ i < 128) ∨ (136 ≤ i ∧ i < 208) ∨ (720 ≤ i ∧ i < 1704)

/-- The nonoverlapping live slots and all off-stack inputs persist while the table and closure are made. -/
private structure Keep (m d d' : MachineData) : Prop where
  localEq : ∀ i, Safe i → d'.dmem.get? (loc m i) = d.dmem.get? (loc m i)
  outside : NativeRustcVm.SameOutside d.dmem d'.dmem
    (NativeRustcVm.InRange (stackBelow m finalLevelStack) finalLevelStack)
  mapped : Keeps d.dmem d'.dmem

private theorem Keep.trans {m d e f : MachineData} (h : Keep m d e) (h' : Keep m e f) : Keep m d f :=
  ⟨fun i hi ↦ (h'.localEq i hi).trans (h.localEq i hi),
    (fun q hq ↦ (h'.outside q hq).trans (h.outside q hq)), kept_trans h.mapped h'.mapped⟩

private theorem Keep.bytes {m d e : MachineData} (h : Keep m d e) {o : Nat} {bs : List UInt8}
    (hb : NativeRustcVm.BytesAt d.dmem (loc m o) bs) (hs : ∀ i < bs.length, Safe (o + i)) :
    NativeRustcVm.BytesAt e.dmem (loc m o) bs := by
  intro i hi
  have hh := hb i hi
  rw [off_add] at hh ⊢
  exact (h.localEq _ (hs i hi)).trans hh

private theorem Keep.word {m d e : MachineData} (h : Keep m d e) {o : Nat} {v : UInt64}
    (hb : WordAt d.dmem (loc m o) v) (hs : ∀ i < 8, Safe (o + i)) : WordAt e.dmem (loc m o) v :=
  h.bytes hb (by rw [NativeRustcVm.length_wordBytes]; exact hs)

private theorem Keep.quiet {m d e : MachineData} (h : e.dmem = d.dmem) : Keep m d e :=
  ⟨fun _ _ ↦ by rw [h], fun _ _ ↦ by rw [h], fun _ hh ↦ by rw [h]; exact hh⟩

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {alphas : Array EW} {m : MachineData}

private theorem blockKeep (c : Ctx a s level ba b w alphas m)
    {d d' : MachineData} {S : SState} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hf : (argEnv m d 2256 24 rs (fun _ ↦ 0) ret).WF)
    (hm : Match (argEnv m d 2256 24 rs (fun _ ↦ 0) ret) S d') (hW : writesIn S = true)
    {hi : Nat} (hhi : hi ≤ 2256) (hw : ∀ e ∈ S.mem, e.r = 0 ∧ e.off + e.n ≤ hi)
    (hmiss : ∀ j, Safe j → ∀ e ∈ S.mem, e.off + e.n ≤ j ∨ j < e.off) : Keep m d d' := by
  refine ⟨fun j hj ↦ hm.get?_mem0 hf (not_written0A hf hm hW (by unfold Safe at hj; omega)
    fun e he _ ↦ hmiss j hj e he), ?_, hm.kept hf⟩
  apply NativeRustcVm.SameOutside.mono (sameOutside_low hf hm (r := 0) rfl (by omega) hw)
  intro q hq
  obtain ⟨j, hj, rfl⟩ := NativeRustcVm.InRange.exists hq
  exact c.loc_stk (by omega)

private theorem callKeep (c : Ctx a s level ba b w alphas m) {d e : MachineData} {N lo n : Nat}
    (hf : Fr m 0 d) (hle : 2256 - 0 + N ≤ finalLevelStack) (hlo : 8 ≤ lo) (hn : lo + n ≤ 2208)
    (hsv : Saved d e) (hsp : rspOf e = rspOf d + 8#64)
    (hs : NativeRustcVm.SameOutside d.dmem e.dmem (fun q ↦ NativeRustcVm.InRange (loc m lo) n q ∨
      NativeRustcVm.InRange (stackBelow d N) N q))
    (hmiss : ∀ i, Safe i → i < lo ∨ lo + n ≤ i) : Fr m 8 e ∧ Keep m d e := by
  obtain ⟨hf', hkeep⟩ := c.call (o := 0) (by native_decide) hf hle hsv hsp hlo hn (fun _ h ↦ .inr h) hs
  refine ⟨hf', ⟨fun i hi ↦ hkeep i (by unfold Safe at hi; omega) (by unfold Safe at hi; omega) (hmiss i hi), ?_, hsv.2⟩⟩
  apply NativeRustcVm.SameOutside.mono hs
  rintro q (hq | hq)
  · obtain ⟨j, hj, rfl⟩ := NativeRustcVm.InRange.exists hq
    rw [off_add]
    exact c.loc_stk (by omega)
  · have hc := c.sctx (F := 2256) (by native_decide)
    exact (hc.inRange_callee (c.at_call (by native_decide) hf) hle hq).1

private theorem Keep.work (c : Ctx a s level ba b w alphas m) {d e : MachineData} (h : Keep m d e) :
    NativeRustcVm.Layout.Same d.dmem e.dmem (pA m) whirBytes := by
  apply NativeRustcVm.Layout.Same.of_sameOutside h.outside
  intro j hj hq
  have gn := c.geo
  have hPN := gn.pW
  have hPS := gn.pS
  have hx : (pA m + BitVec.ofNat 64 j).toNat = (pA m).toNat + j := NativeRustcVm.toNat_add_ofNat
    (by unfold whirBytes at hj; omega)
  have hs := c.stk_nat hq
  rw [hx] at hs
  unfold whirBytes at hj
  omega

private theorem Keep.area (c : Ctx a s level ba b w alphas m) {d e : MachineData} (h : Keep m d e) :
    NativeRustcVm.Layout.Same d.dmem e.dmem a.addr a.size := by
  apply NativeRustcVm.Layout.Same.of_sameOutside h.outside
  intro j hj hq
  have gn := c.geo
  have hAN := gn.aW
  have hAS := gn.aS
  have hx : (a.addr + BitVec.ofNat 64 j).toNat = a.addr.toNat + j := NativeRustcVm.toNat_add_ofNat (by omega)
  have hs := c.stk_nat hq
  rw [hx] at hs
  omega

private theorem Keep.ts (c : Ctx a s level ba b w alphas m) {d e : MachineData} (h : Keep m d e)
    {t : TState} (ht : TStateAt d.dmem (tA m) a t) :
    TStateAt e.dmem (tA m) a t :=
  ht.frame h.mapped (fun _ hq ↦ (c.sctx (F := 0) (by native_decide)).stack_not_t hq) h.outside

private theorem Keep.fold (c : Ctx a s level ba b w alphas m) {d e : MachineData}
    (h : Keep m d e) {x : Array EW} (hsize : x.size = 2 ^ mu m)
    (hx : EWsAt d.dmem (loc m 936) x.toList) : EWsAt e.dmem (loc m 936) x.toList := by
  apply h.bytes hx
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsize]
  have hn := c.folded
  unfold foldedCap at hn
  intro i hi
  unfold Safe
  omega

private theorem frameApart (c : Ctx a s level ba b w alphas m) {o p n l : Nat}
    (ho : o < 2288) (hp : p < 2288) (h : o + n ≤ p ∨ p + l ≤ o) :
    NativeRustcVm.Apart (loc m o) n (loc m p) l := by
  unfold NativeRustcVm.Apart
  rw [c.loc_toNat ho, c.loc_toNat hp]
  omega

private theorem localSame [Host] {d e : MachineData} {ret : BitVec 64} {rest : List (BitVec 64 × Nat)}
    {S : SState} (hwf : (argEnv m d 2256 24 rest (fun _ ↦ 0) ret).WF)
    (hm : Match (argEnv m d 2256 24 rest (fun _ ↦ 0) ret) S e) (hw : writesIn S = true)
    {o n : Nat} (hlim : o + n ≤ 2288)
    (hmiss : ∀ p ∈ S.mem, p.r = 0 → p.off + p.n ≤ o ∨ o + n ≤ p.off) :
    NativeRustcVm.Layout.Same d.dmem e.dmem (loc m o) n := by
  intro j hj
  rw [off_add]
  exact hm.get?_mem0 hwf (not_written0A hwf hm hw (by omega) fun p hp hr ↦ by
    specialize hmiss p hp hr; omega)

end

private abbrev suffix (m : MachineData) := off (pA m) (32 + 24 * alphaStart m)
private abbrev tableA (m : MachineData) := loc m 1704
private abbrev tableSrc (m : MachineData) := loc m 216

section
variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {alphas : Array EW} {m : MachineData} {k : Nat}

private structure Ready (m d e : MachineData) : Prop where
  fr : Fr m 8 e
  keep : Keep m d e
  table : BufPairsAt e.dmem (tableA m) rootCap (subspaceTable (mu m)).toList
  base : WordAt e.dmem (loc m 128) (UInt64.ofBitVec (plainA m))
  suffixReg : reg e .r13 = suffix m
  tableReg : reg e .rbp = tableA m
  envReg : reg e .r15 = loc m 208
  residual : reg e .rbx = reg m .r9
  transcriptReg : reg e .r12 = tA m
  roundsReg : reg e .r14 = BitVec.ofNat 64 level.fold

omit [Host] in
private theorem copyTable {d e : DataMem} {p q : BitVec 64} {ps : List (UInt64 × UInt64)}
    (hb : BufPairsAt d p rootCap ps) (hc : NativeRustcVm.BytesAt e q (bytesOf d p tableBytes)) :
    BufPairsAt e q rootCap ps := by
  have bl : NativeRustcVm.BytesAt d p (NativeRustcVm.wordBytes ps.length.toUInt64 ++
      (pairWords ps).flatMap NativeRustcVm.wordBytes) := hb.2.1.append hb.2.2
  have hlen : (NativeRustcVm.wordBytes ps.length.toUInt64 ++
      (pairWords ps).flatMap NativeRustcVm.wordBytes).length ≤ tableBytes := by
    rw [List.length_append, NativeRustcVm.length_wordBytes, NativeRustcVm.length_wordsBytes]
    have hp : (pairWords ps).length = 2 * ps.length := by
      induction ps with
      | nil => rfl
      | cons x xs ih => simp [pairWords] at ih ⊢; omega
    rw [hp, tableBytes]
    have := hb.1; omega
  have ht := hc.take (NativeRustcVm.wordBytes ps.length.toUInt64 ++
      (pairWords ps).flatMap NativeRustcVm.wordBytes).length
  have hcop : ∀ {i}, i < (NativeRustcVm.wordBytes ps.length.toUInt64 ++
      (pairWords ps).flatMap NativeRustcVm.wordBytes).length →
      (bytesOf d p tableBytes)[i]? = (NativeRustcVm.wordBytes ps.length.toUInt64 ++
      (pairWords ps).flatMap NativeRustcVm.wordBytes)[i]? := by
    intro i hi
    rw [List.getElem?_eq_getElem (by rw [length_bytesOf]; omega), List.getElem?_eq_getElem hi]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, bl i hi, Option.getD_some]
  have he : (bytesOf d p tableBytes).take (NativeRustcVm.wordBytes ps.length.toUInt64 ++
      (pairWords ps).flatMap NativeRustcVm.wordBytes).length =
      NativeRustcVm.wordBytes ps.length.toUInt64 ++ (pairWords ps).flatMap NativeRustcVm.wordBytes := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take]
    split
    · exact hcop ‹_›
    · symm; exact List.getElem?_eq_none (by omega)
  rw [he] at ht
  refine ⟨hb.1, ht.left, ?_⟩
  have hr := ht.right
  rw [NativeRustcVm.length_wordBytes] at hr
  exact hr

omit [Host] in
private theorem gotFrameBounds {sp slot : Nat} (hsp : 5232 ≤ sp)
    (hstack : slot + 8 ≤ sp - 5232 ∨ sp - 5232 + (5232 + 8) ≤ slot)
    (hargs : slot + 8 ≤ sp + 8 ∨ sp + 8 + 24 ≤ slot) :
    slot + 8 ≤ sp - 2256 ∨ sp + 32 ≤ slot := by
  rcases hstack with hstack | hstack
  · exact .inl (hstack.trans (Nat.sub_le_sub_left (by decide : 2256 ≤ 5232) _))
  · rcases hargs with hargs | hargs
    · rw [← Nat.add_assoc, Nat.sub_add_cancel hsp] at hstack
      exact False.elim ((Nat.not_lt_of_ge hstack) ((Nat.lt_add_of_pos_right (by decide : 0 < 8)).trans_le hargs))
    · exact .inr hargs

private theorem prepareTable (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    (htab : Spec (Labels.label NativeRustcVmX64.Vm.SubspaceTable.entryLabel)
      (fun d ↦ SubspaceTablePre d ∧ (reg d .rsi).toNat ≤ stackCap) SubspaceTablePost)
    (hmemcpy : Spec (Labels.label "memcpy") MemcpyPre MemcpyPost)
    {st : MachineState} {folded : Array EW} {qs : Array UInt64} {rows : RowsW} {t : TState}
    (hpc : st.pc = Host.addrOf (k + b12Offset)) (h : Opened a m st.data w folded qs rows t) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b15Offset) ∧ Ready (level := level) m st.data d.data) st := by
  let ret := (Host.addrOf (k + b12Offset + b12.length)).toBitVec
  let env := argEnv m st.data 2256 24 [] (fun _ ↦ 0) ret
  have wf : env.WF := c.wf0 h.fr.frame.kept
  refine exec_at (infix_of b12_in_code (by native_decide) hp) run_b12 wf (fun _ _ ↦ rfl) hpc
    (match_body h.fr) fun d hm pc ↦ ?_
  rw [← after_eq run_b12] at hm
  have hmid : MidOk 2256 0 slots (after b12 body) = true := by native_decide
  have hw : ∀ z ∈ (after b12 body).mem, z.r = 0 ∧ z.off + z.n ≤ 136 := by native_decide
  obtain ⟨hf, hs⟩ := c.blk h.fr wf hm hmid (by native_decide) hw
  have keep := blockKeep c wf hm (writesIn_of_mid hmid) (by native_decide) hw
    (by intro j hj z hz; unfold Safe at hj; simp [after, run_b12] at hz; rcases hz with rfl | rfl <;> simp <;> omega)
  have hdi : reg d.data .rdi = loc m 208 := hm.regs .rdi (.ptr 0 208) (by native_decide)
  have hsi : reg d.data .rsi = reg m .r9 := (hm.regs .rsi (.reg .rbx) (by native_decide)).trans h.residual
  have hmub : mu m ≤ stackCap := c.mu_le.trans (by native_decide)
  have base : WordAt d.data.dmem (loc m 128) (UInt64.ofBitVec (plainA m)) :=
    wordAt_written hm (r := 0) (o := 128) (v := .reg .rax) rfl (by native_decide) (by native_decide) h.base
  have hle : 2256 - 0 + subspaceTableStack ≤ finalLevelStack := by native_decide
  have htab' : SubspaceTablePre d.data ∧ (reg d.data .rsi).toNat ≤ stackCap := by
    rw [hsi]
    refine ⟨?_, hmub⟩
    simp only [SubspaceTablePre, hdi]
    refine ⟨(c.sctx (by native_decide)).stackOk (c.at_call (by native_decide) hf) hle,
      c.inLoc (by native_decide) hf hle (by native_decide) (by native_decide), ?_⟩
    apply c.got_call hf (by native_decide) hle (by native_decide)
    intro ar har
    simp only [List.mem_singleton] at har
    subst ar
    exact c.got_loc (j := 208) (n := 8 + tableBytes) (by native_decide) (by native_decide)
  refine call_then pc htab htab' fun d1 hp1 sp1 post ↦ ?_
  obtain ⟨htab1, hs1, hsv1⟩ := post
  rw [hsi, show (reg m .r9).toNat = mu m from rfl, ite_eq_left hmub, hdi] at htab1
  have hso : NativeRustcVm.SameOutside d.data.dmem d1.data.dmem (fun q ↦
      NativeRustcVm.InRange (loc m 208) (8 + tableBytes) q ∨
      NativeRustcVm.InRange (stackBelow d.data subspaceTableStack) subspaceTableStack q) := by
    apply NativeRustcVm.SameOutside.mono hs1
    rintro q (⟨ar, har, hr⟩ | hr)
    · simp only [List.mem_singleton] at har; subst ar; exact .inl (by rwa [hdi] at hr)
    · exact .inr hr
  obtain ⟨hf1, keep1⟩ := callKeep c hf hle (lo := 208) (n := 8 + tableBytes) (by native_decide) (by native_decide) hsv1 sp1 hso
    (by intro i hi; unfold Safe at hi; change i < 208 ∨ 720 ≤ i; omega)
  have base1 := bytes_call (c.call (o := 0) (by native_decide) hf hle hsv1 sp1 (lo := 208) (n := 8 + tableBytes)
    (by native_decide) (by native_decide) (fun _ hq ↦ .inr hq) hso).2 (by native_decide) (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    (by left; rw [NativeRustcVm.length_wordBytes]; native_decide) base
  have hp13 : d1.pc = Host.addrOf (k + b13Offset) := hp1.trans (by rw [Nat.add_assoc, b12_next])
  have wf13 := c.wf0 hf1.frame.kept (ret := 0)
  refine exec_at (infix_of b13_in_code (by native_decide) hp) run_b13 wf13 nofun hp13 (match_body hf1)
    fun d2 hm2 pc2 ↦ ?_
  rw [← after_eq run_b13] at hm2
  have hd2 : d2.data.dmem = d1.data.dmem := hm2.dmem_eq wf13 (by native_decide)
  have hf2 : Fr m 8 d2.data := ⟨Frame.of_blockA hf1.frame wf13 hm2 (by native_decide) slots_le,
    by rw [Sm, hd2]; exact hf1.same⟩
  have hload : (argEnv m d1.data 2256 24 []).load 0 208 4 = 1#64 :=
    load4_of_tag (w := 1) (.inr rfl) htab1.1
  have hp14 : d2.pc = Host.addrOf (k + b14Offset) := by
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, hload, Nat.add_assoc, b13_next] at pc2
    exact pc2
  let ret14 := (Host.addrOf (k + b14Offset + b14.length)).toBitVec
  let ev := argEnv m d2.data 2256 24 [(gotAddr "memcpy", 8)] (fun _ ↦ 0) ret14
  have hg := c.got.1 "memcpy" (by simp)
  have g := c.geo
  have hsep : NativeRustcVm.Apart (gotAddr "memcpy") 8 (stackBelow m finalLevelStack) (finalLevelStack + 8) := hg.2.2.1
  have hs' : (gotAddr "memcpy").toNat + 8 ≤ (rspOf m).toNat - 2256 ∨
      (rspOf m).toNat + 32 ≤ (gotAddr "memcpy").toNat := by
    have hh := hg.2.2.2 (rspOf m + 8#64, 24) (by simp)
    unfold NativeRustcVm.Apart at hsep hh
    rw [c.stk_toNat, stack_eq] at hsep
    change (gotAddr "memcpy").toNat + 8 ≤ (rspOf m + 8#64).toNat ∨
      (rspOf m + 8#64).toNat + 24 ≤ (gotAddr "memcpy").toNat at hh
    rw [c.arg_toNat] at hh
    exact gotFrameBounds g.hN hsep hh
  have wfg : ev.WF := c.wf1 hf2.frame.kept (Mapped.keeps (c.got.mapped (by simp)) hf2.frame.kept)
    hg.2.1 hs'
  have hmatch : Match ev copyS d2.data := by
    have hinit := match_ofMachine (m := d2.data) (regions := [(fa m, 2288), (gotAddr "memcpy", 8)])
      (vars := fun _ ↦ 0) (ret := ret14) (sregions := [2288, 8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := [(.gotSlot "memcpy", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨Frame.rsp_evalA (A := 24) (rest := [(gotAddr "memcpy", 8)])
        (vars := fun _ ↦ 0) (ret := ret14) hf2.frame, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hinit.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memcpy")
    intro i hi
    simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
    rw [c.got_bytes hf2 "memcpy" (by simp) i hi]
    exact c.got.byte (by simp) hi
  have saved2 (r : Reg64) (cr : calleeSaved r = true)
      (h0 : (after b12 body).reg r = some (.reg r))
      (h2 : (after b13 body).reg r = some (.reg r)) : reg d2.data r = reg st.data r :=
    (hm2.regs _ _ h2).trans ((hsv1.1 _ cr).trans (hm.regs _ _ h0))
  refine exec_at (infix_of b14_in_code (by native_decide) hp) run_b14 wfg (fun _ _ ↦ rfl) hp14 hmatch fun d3 hm3 pc3 ↦ ?_
  rw [← after_eq run_b14] at hm3
  have hmid3 : MidOk 2256 0 slots (after b14 copyS) = true := by native_decide
  have hW3 : ∀ wr ∈ (after b14 copyS).mem, wr.r = 0 ∧ wr.off + wr.n ≤ 8 := by native_decide
  obtain ⟨hf3, hs3⟩ := c.blk hf2 wfg hm3 hmid3 (by native_decide) hW3
  have keep3 := blockKeep c wfg hm3 (writesIn_of_mid hmid3) (by native_decide) hW3
    (fun j hj z hz ↦ .inl (by have := (hW3 z hz).2; unfold Safe at hj; omega))
  have dst : reg d3.data .rdi = tableA m := hm3.regs .rdi (.ptr 0 1704) (by native_decide)
  have src : reg d3.data .rsi = tableSrc m := hm3.regs .rsi (.ptr 0 216) (by native_decide)
  have ncp : (reg d3.data .rdx).toNat = tableBytes := congrArg BitVec.toNat (hm3.regs .rdx (.lit 504) (by native_decide))
  have hat := c.at_call (o := 0) (by native_decide) hf3
  have hle3 : 2256 - 0 + 0 ≤ finalLevelStack := by native_decide
  have hds := c.inLoc (o := 0) (N' := 0) (by native_decide) hf3 hle3 (j := 1704) (n := tableBytes) (by native_decide) (by native_decide)
  have hss := c.inLoc (o := 0) (N' := 0) (by native_decide) hf3 hle3 (j := 216) (n := tableBytes) (by native_decide) (by native_decide)
  have hcp : MemcpyPre d3.data := by
    simp only [MemcpyPre, dst, src, ncp, hf3.frame.sp]
    exact ⟨(c.sctx (by native_decide)).stackOk hat hle3, hds.1.1, hss.1.1, hds.1.2, hss.1.2,
      frameApart c (by native_decide) (by native_decide) (.inr (by native_decide)), frameApart c (by native_decide) (by native_decide) (.inr (by native_decide))⟩
  have htab3 : BufPairsAt d3.data.dmem (tableSrc m) rootCap (subspaceTable (mu m)).toList := by
    obtain ⟨hl, hw, hd⟩ := htab1.2
    have hSrc : off (loc m 208) 8 = tableSrc m := off_off _ _ _
    rw [hSrc] at hw hd
    have hh := localSame wfg hm3 (writesIn_of_mid hmid3) (o := 216) (n := tableBytes) (by native_decide)
      (fun wr hw _ ↦ .inl ((hW3 wr hw).2.trans (by native_decide)))
    refine ⟨hl, NativeRustcVm.Layout.WordAt.of_same (hd2.symm ▸ hw) hh (by native_decide), ?_⟩
    have hsub := hh.sub (o := 8) (k := tableBytes - 8) (by native_decide)
    have hsize : (pairWords (subspaceTable (mu m)).toList).length ≤ 2 * rootCap := by
      have hp : ∀ (ps : List (UInt64 × UInt64)), (pairWords ps).length = 2 * ps.length := by
        intro ps; induction ps with
        | nil => rfl
        | cons p ps ih => simp [pairWords] at ih ⊢; omega
      rw [hp]; omega
    exact NativeRustcVm.Tables.WordsAt.of_same (hd2.symm ▸ hd) hsub (by unfold tableBytes; omega)
  refine call_then pc3 hmemcpy hcp fun e he hsp hcopy ↦ .done _ ?_
  obtain ⟨_, hcop, hso3, hsv3⟩ := hcopy
  rw [dst, src, ncp] at hcop
  rw [dst, ncp] at hso3
  have hs4 : NativeRustcVm.SameOutside d3.data.dmem e.data.dmem (fun q ↦
      NativeRustcVm.InRange (loc m 1704) tableBytes q ∨ NativeRustcVm.InRange (stackBelow d3.data 0) 0 q) :=
    NativeRustcVm.SameOutside.mono hso3 fun _ ↦ Or.inl
  obtain ⟨hfe, keep4⟩ := callKeep c hf3 hle3 (lo := 1704) (n := tableBytes) (by native_decide) (by native_decide) hsv3 hsp hs4
    (by intro i hi; unfold Safe at hi; omega)
  have bs3 : WordAt d3.data.dmem (loc m 128) (UInt64.ofBitVec (plainA m)) :=
    NativeRustcVm.Layout.WordAt.of_same (hd2.symm ▸ base1)
      (localSame wfg hm3 (writesIn_of_mid hmid3) (o := 128) (n := 8) (by native_decide)
        (fun wr hw _ ↦ .inl ((hW3 wr hw).2.trans (by native_decide)))) le_rfl
  have bs4 := bytes_call (c.call (o := 0) (by native_decide) hf3 hle3 hsv3 hsp (lo := 1704) (n := tableBytes)
    (by native_decide) (by native_decide) (fun _ hq ↦ .inr hq) hs4).2 (by native_decide) (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    (by left; rw [NativeRustcVm.length_wordBytes]; native_decide) bs3
  let newAlpha := Sym.bin .add .W64 (.reg .r13) (.bin .mul .W64
    (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2))) (.lit 8))
  have finalAlpha : reg e.data .r13 = suffix m := by
    have hxa := (hsv3.1 .r13 rfl).trans (hm3.regs .r13 newAlpha (by native_decide))
    change reg e.data .r13 = reg d2.data .r13 + (reg d2.data .rbp + reg d2.data .rbp * 2#64) * 8#64 at hxa
    rw [hxa, saved2 .r13 rfl (by native_decide) (by native_decide), saved2 .rbp rfl (by native_decide) (by native_decide), h.alphaBase, h.start]
    simp only [suffix, plainA, off, BitVec.ofNat_add, BitVec.ofNat_mul, alphaStart, BitVec.ofNat_toNat]
    bv_omega
  have henv : reg e.data .r15 = loc m 208 :=
    (hsv3.1 .r15 rfl).trans ((hm3.regs .r15 (.reg .r15) (by native_decide)).trans
      ((hm2.regs .r15 (.reg .r15) (by native_decide)).trans ((hsv1.1 .r15 rfl).trans (hm.regs .r15 (.ptr 0 208) (by native_decide)))))
  have preserve (r : Reg64) (cr : calleeSaved r = true) (h0 : (after b12 body).reg r = some (.reg r))
      (h2 : (after b13 body).reg r = some (.reg r)) (h3 : (after b14 copyS).reg r = some (.reg r)) :
      reg e.data r = reg st.data r := (hsv3.1 r cr).trans ((hm3.regs _ _ h3).trans (saved2 r cr h0 h2))
  exact ⟨he.trans (by rw [Nat.add_assoc, b14_next]), ⟨hfe,
    (((keep.trans keep1).trans (Keep.quiet hd2)).trans keep3).trans keep4, copyTable htab3 hcop, bs4,
    finalAlpha, (hsv3.1 .rbp rfl).trans (hm3.regs .rbp (.ptr 0 1704) (by native_decide)), henv,
    (preserve .rbx rfl (by native_decide) (by native_decide) (by native_decide)).trans h.residual,
    (preserve .r12 rfl (by native_decide) (by native_decide) (by native_decide)).trans h.transcriptReg,
    (preserve .r14 rfl (by native_decide) (by native_decide) (by native_decide)).trans (by have he := c.alpha_size; rw [h.rest, ← he, Nat.add_sub_cancel_left])⟩⟩

omit [Host] in
private theorem suffixAt {d : DataMem} (h : WhirAt d (pA m) w)
    (he : alphas = w.alphas.extract (alphaStart m) w.alphas.size) :
    EWsAt d (suffix m) alphas.toList := by
  rw [he, Array.toList_extract, List.extract, ← Array.length_toList, ← List.length_drop, List.take_length]
  have hs := h.alphas.2.2.drop (alphaStart m)
  change EWsAt d (off (off (off (pA m) 24) 8) (24 * alphaStart m)) _ at hs
  simpa only [suffix, off_off, ← Nat.add_assoc] using hs

omit [Host] in
private theorem modelCheck (index mu lf : Nat) (b : BasisW) (w : WhirStateW)
    (alphas folded : Array EW) (qs : Array UInt64) (rows : RowsW) (t : TState) :
    (C4 index mu lf b w alphas folded qs rows).run t =
      if eachRowFinal index mu alphas folded qs rows then (C5 mu lf b w folded).run t else none := by
  cases he : qs.mapM rows.leaf with
  | none =>
    have hn : (liftOpt (qs.mapM rows.leaf) : VM (Array (Array UInt64))).run t = none := by rw [he]; rfl
    rw [C4, run_bind_none hn, eachRowFinal, he]
    rfl
  | some words =>
    have hrun : (liftOpt (qs.mapM rows.leaf) : VM (Array (Array UInt64))).run t = some (words, t) := by
      rw [he]; rfl
    rw [C4, run_bind_some hrun, eachRowFinal, he, run_require_bind]

set_option maxHeartbeats 400000 in
private theorem checkRows (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    (hrow : ∀ a q rows mu, Spec (Labels.label NativeRustcVmX64.Vm.EachRowOfFinalLevel.entryLabel)
      (EachRowFinalPre a q rows mu) (EachRowFinalPost rows mu))
    {st e : MachineState} {folded : Array EW} {qs : Array UInt64} {rows : RowsW} {t : TState}
    (hpc : e.pc = Host.addrOf (k + b15Offset)) (h : Opened a m st.data w folded qs rows t)
    (hr : Ready (level := level) m st.data e.data)
    (hrun : runF level b w alphas m s = (C4 (reg m .rsi).toNat (mu m) (laneFolds m) b w alphas folded qs rows).run t)
    (cont : ∀ d, d.pc = Host.addrOf (k + b17Offset) → RowsChecked a m d.data w folded t →
      runF level b w alphas m s = (C5 (mu m) (laneFolds m) b w folded).run t →
      Eventually (step1 Host.exe) (Goal a s level b w alphas m) d) :
    Eventually (step1 Host.exe) (Goal a s level b w alphas m) e := by
  let e15 := argEnv m e.data 2256 24 [] (fun _ ↦ 0) (Host.addrOf (k + b15Offset + b15.length)).toBitVec
  have wf : e15.WF := c.wf0 hr.fr.frame.kept
  have w32 := hr.keep.word (o := 32) h.index (by intro i hi; unfold Safe; omega)
  have w24 := hr.keep.word (o := 24) h.pos (by intro i hi; unfold Safe; omega)
  have w40 := hr.keep.word (o := 40) h.qlen (by intro i hi; unfold Safe; omega)
  have w80 := hr.keep.word (o := 80) h.flen (by intro i hi; unfold Safe; omega)
  refine exec_at (infix_of b15_in_code (by native_decide) hp) run_b15 wf (fun _ _ ↦ rfl) hpc
    (match_body hr.fr) fun d hm hpcd ↦ ?_
  rw [← after_eq run_b15] at hm
  have hmid : MidOk 2256 0 slots (after b15 body) = true := by native_decide
  have hW : ∀ z ∈ (after b15 body).mem, z.r = 0 ∧ z.off + z.n ≤ 232 := by native_decide
  obtain ⟨hf, hs⟩ := c.blk hr.fr wf hm hmid (by native_decide) hW
  have hmiss : ∀ z ∈ (after b15 body).mem, z.off + z.n ≤ 16 ∨ 208 ≤ z.off := by native_decide
  have k15 := blockKeep c wf hm (writesIn_of_mid hmid) (by native_decide) hW
    (fun j hj z hz ↦ by have := hmiss z hz; have := (hW z hz).2; unfold Safe at hj; omega)
  have keep := hr.keep.trans k15
  have hsp : rspOf d.data = loc m 0 := hf.frame.sp
  have hrowB : reg d.data .rcx = loc m 160 := hm.regs .rcx (.ptr 0 160) (by native_decide)
  have hidx : reg d.data .rdi = reg m .rsi := (hm.regs .rdi (.load 0 32 8) (by native_decide)).trans
    (load_ofMachine (r := 0) rfl w32)
  have hqA : reg d.data .rsi = posA m := (hm.regs .rsi (.load 0 24 8) (by native_decide)).trans
    (load_ofMachine (r := 0) rfl w24)
  have hqN : (reg d.data .rdx).toNat = qs.size := by
    have he := (hm.regs .rdx (.load 0 40 8) (by native_decide)).trans
      (load_ofMachine (r := 0) rfl w40)
    have hqn : qs.size ≤ queryCap := by simpa only [Array.length_toList] using h.queries.1
    change reg d.data .rdx = BitVec.ofNat 64 qs.size at he
    rw [he, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold queryCap at hqn; omega)
  have halpha : reg d.data .r8 = suffix m := (hm.regs .r8 (.reg .r13) (by native_decide)).trans hr.suffixReg
  have hnAlpha : (reg d.data .r9).toNat = level.fold := by
    have he : reg d.data .r9 = BitVec.ofNat 64 level.fold :=
      (hm.regs .r9 (.reg .r14) (by native_decide)).trans hr.roundsReg
    rw [he, BitVec.toNat_ofNat]
    have := c.fold
    exact Nat.mod_eq_of_lt (by unfold roundCap at this; omega)
  have mkEnv {j : Nat} {v : Sym} {u : UInt64} (hlim : j + 8 ≤ 2288)
      (hw : WordW 0 j v (after b15 body)) (hv : v.eval e15 = u.toBitVec) :
      WordAt d.data.dmem (loc m j) u := wordAt_written hm rfl hlim hw hv
  have ha0 : stackArg d.data 0 = loc m 208 := by
    have hw := mkEnv (j := 8) (v := .reg .r15) (by native_decide) (by native_decide) hr.envReg
    unfold stackArg
    rw [hsp, off_add]
    exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt hw)
  have he0 : rowEnv d.data 0 = tableA m := by
    have hw := mkEnv (j := 208) (v := .reg .rbp) (by native_decide) (by native_decide) hr.tableReg
    rw [rowEnv, ha0, show 8 * 0 = 0 by native_decide, off_zero, NativeRustcVm.wordOf_of_wordAt hw]
  have he1 : rowEnv d.data 1 = loc m 936 := by
    have hw := mkEnv (j := 216) (v := .ptr 0 936) (u := UInt64.ofBitVec (loc m 936))
      (by native_decide) (by native_decide) rfl
    rw [rowEnv, ha0, off_off, NativeRustcVm.wordOf_of_wordAt hw]
  have he2 : rowEnv d.data 2 = BitVec.ofNat 64 (2 ^ mu m) := by
    have hw := mkEnv (j := 224) (v := .load 0 80 8) (by native_decide) (by native_decide)
      (load_ofMachine (r := 0) rfl w80)
    rw [rowEnv, ha0, off_off, NativeRustcVm.wordOf_of_wordAt hw]
    rfl
  have he2n : (rowEnv d.data 2).toNat = 2 ^ mu m := by
    rw [he2, BitVec.toNat_ofNat]
    have := c.folded
    unfold foldedCap at this
    exact Nat.mod_eq_of_lt (by omega)
  have hle : 2256 - 0 + eachRowFinalStack ≤ finalLevelStack := by native_decide
  have hat := c.at_call (o := 0) (by native_decide) hf
  have stackD := (c.sctx (by native_decide)).stackOk hat hle
  have argsD : ArgsOk d.data 1 := by
    have hr := c.region_ok hf.frame.kept
    rw [ArgsOk, hsp]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have haddr : fa m + 8#64 + BitVec.ofNat 64 i = fa m + BitVec.ofNat 64 (8 + i) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
      rw [show loc m 0 = fa m from off_zero _, haddr]
      exact hr.1 (8 + i) (by omega)
    · have hFN := hr.2
      have hframe : loc m 0 = fa m := off_zero _
      rw [hframe]; unfold NativeRustcVm.NoWrap at hFN; omega
  have hav : 32 + 24 * alphaStart m + 24 * level.fold ≤ whirBytes := by
    have h := c.alpha_size
    have := c.alphas
    unfold stackCap at this; unfold whirBytes; omega
  have hav' : 32 + 24 * alphaStart m < whirBytes := by
    have h := c.alpha_size
    have := c.alphas
    unfold stackCap at this; unfold whirBytes; omega
  have hql : qs.size ≤ queryCap := by simpa only [Array.length_toList] using h.queries.1
  have hqEnd : 13648 + 8 * qs.size ≤ whirBytes := by unfold queryCap at hql; unfold whirBytes; omega
  have haEnd : merkleOff + 8 * queryCap ≤ whirBytes := by native_decide
  have hwork := keep.work c
  have hrows : RowsAt d.data.dmem (loc m 160) a (mA m) rows := by
    refine rowsAt_move h.rows (fun i hi u hu ↦ ?_) (keep.area c) (hwork.sub haEnd)
    rw [off_off] at hu ⊢
    exact keep.word hu (by intro j hj; unfold Safe; omega)
  have tsD := keep.ts c h.ts
  have whirD : WhirAt d.data.dmem (pA m) w := WhirStateAt.of_same h.whir (by
    simpa only [off_zero] using hwork.sub (o := 0) (k := stateBytes) (by native_decide))
  have foldD := keep.fold c h.foldSize h.foldAt
  have tableD : BufPairsAt d.data.dmem (tableA m) rootCap (subspaceTable (mu m)).toList := by
    obtain ⟨hl, hw, hp⟩ := hr.table
    have H := localSame wf hm (writesIn_of_mid hmid) (o := 1704) (n := tableBytes) (by native_decide)
      (fun z hz _ ↦ .inl ((hW z hz).2.trans (by native_decide)))
    have hsub := H.sub (o := 8) (k := tableBytes - 8) (by native_decide)
    have hsize : ∀ (ps : List (UInt64 × UInt64)), (pairWords ps).length = 2 * ps.length := by
      intro ps; induction ps with
      | nil => rfl
      | cons p ps ih => simp [pairWords] at ih ⊢; omega
    refine ⟨hl, NativeRustcVm.Layout.WordAt.of_same hw H (by native_decide),
      NativeRustcVm.Tables.WordsAt.of_same hp hsub ?_⟩
    rw [hsize]; unfold tableBytes; omega
  have hargs : eachRowArgs d.data = (qs, alphas) := by
    unfold eachRowArgs
    rw [hqA, hqN, halpha]
    congr 1
    · unfold wordSlice
      have hw : NativeRustcVm.WordsAt st.data.dmem (posA m) qs.toList := by
        have hh : off (qA m) 8 = posA m := off_off _ _ _
        exact hh ▸ h.queries.2.2
      have hw' := NativeRustcVm.Tables.WordsAt.of_same hw (hwork.sub hqEnd) (by rw [Array.length_toList])
      have hrd := NativeRustcVm.wordsOf_of_wordsAt hw'
      rw [Array.length_toList] at hrd
      rw [hrd, Array.toArray_toList]
    · unfold slice
      rw [hnAlpha]
      have hrd := NativeRustcVm.ewsOf_of_ewsAt (suffixAt whirD c.alpha_extract)
      have hsz : alphas.size = level.fold := by
        rw [c.alpha_extract, Array.size_extract, Nat.min_self]
        have he := c.alpha_size; omega
      rw [Array.length_toList, hsz] at hrd
      rw [hrd, Array.toArray_toList]
  have hfoldArgs : slice d.data (rowEnv d.data 1) (rowEnv d.data 2) = folded := by
    unfold slice
    rw [he1, he2n, ← h.foldSize]
    have hh := NativeRustcVm.ewsOf_of_ewsAt foldD
    rw [Array.length_toList] at hh
    rw [hh, Array.toArray_toList]
  have hdArg : rspOf d.data + 8#64 = loc m 8 := by rw [hsp, show loc m 0 = fa m from off_zero _]
  have hpre : EachRowFinalPre a (mA m) rows (mu m) d.data := by
    unfold EachRowFinalPre EachRowIn eachRowInputs
    rw [hrowB, hqA, hqN, hnAlpha, halpha, ha0, he0, he1, he2n, hdArg]
    have hfoldBound := c.folded
    have hfg : 936 + 24 * 2 ^ mu m ≤ 2256 := by unfold foldedCap at hfoldBound; omega
    refine ⟨⟨stackD, argsD, hrows, c.inLoc (by native_decide) hf hle (by native_decide) (by native_decide),
      c.whirIn hat hle c.areaIn, c.whirIn hat hle (WL.whirIn_sub c.workIn haEnd),
      c.whirIn hat hle (WL.whirIn_sub c.workIn hqEnd), c.fold,
      (by unfold SliceOk; rw [hnAlpha]; exact c.whirIn hat hle (WL.whirIn_sub c.workIn hav)),
      c.inLoc (by native_decide) hf hle (by native_decide) (by native_decide)⟩,
      c.mu_le.trans (by native_decide), tableD, c.inLoc (by native_decide) hf hle (by native_decide) (by native_decide), hfoldBound,
      ?_, ?_⟩
    · unfold SliceOk
      rw [he2n]
      exact c.inLoc (j := 936) (n := 24 * 2 ^ mu m) (by native_decide) hf hle (by native_decide) hfg
    · apply c.got_call hf (by native_decide) hle (by native_decide)
      intro ar har
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at har
      rcases har with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact c.got_loc (j := 160) (n := rowsBytes) (by native_decide) (by native_decide)
      · exact ⟨(a.addr, a.size), by simp, le_rfl, le_rfl⟩
      · exact c.work_sub (by native_decide) haEnd
      · exact c.work_sub (by native_decide) hqEnd
      · exact c.work_sub hav' hav
      · exact c.got_loc (j := 8) (n := 8) (by native_decide) (by native_decide)
      · exact c.got_loc (j := 208) (n := 24) (by native_decide) (by native_decide)
      · exact c.got_loc (j := 1704) (n := tableBytes) (by native_decide) (by native_decide)
      · exact c.got_loc (j := 936) (n := 24 * 2 ^ mu m) (by native_decide) (hfg.trans (by native_decide))
  refine call_then hpcd (hrow a (mA m) rows (mu m)) hpre fun d1 hp1 hsp1 ⟨hok, hso, hsv⟩ ↦ ?_
  let checkVal := eachRowFinal (reg m .rsi).toNat (mu m) alphas folded qs rows
  have hV : OkAl d1.data checkVal := by
    simpa only [checkVal, hidx, hargs, hfoldArgs] using hok
  have hso' : NativeRustcVm.SameOutside d.data.dmem d1.data.dmem
      (fun q ↦ NativeRustcVm.InRange (loc m 8) 0 q ∨ NativeRustcVm.InRange (stackBelow d.data eachRowFinalStack) eachRowFinalStack q) := by
    apply NativeRustcVm.SameOutside.mono hso
    rintro q (⟨ar, har, _⟩ | hq)
    · cases har
    · exact .inr hq
  obtain ⟨hf1, keep1⟩ := callKeep c hf hle (lo := 8) (n := 0) (by native_decide) (by native_decide) hsv hsp1 hso'
    (by intro i hi; unfold Safe at hi; omega)
  have hbaseD : WordAt d.data.dmem (loc m 128) (UInt64.ofBitVec (plainA m)) :=
    NativeRustcVm.Layout.WordAt.of_same hr.base (localSame wf hm (writesIn_of_mid hmid) (o := 128) (n := 8)
      (by native_decide) (fun z hz _ ↦ by have := hmiss z hz; omega)) le_rfl
  have hbase1 : WordAt d1.data.dmem (loc m 128) (UInt64.ofBitVec (plainA m)) :=
    bytes_call (c.call (o := 0) (by native_decide) hf hle hsv hsp1 (lo := 8) (n := 0) (by native_decide) (by native_decide)
      (fun _ hq ↦ .inr hq) hso').2 (by native_decide) (by rw [NativeRustcVm.length_wordBytes]; native_decide)
      (by right; native_decide) hbaseD
  have hp16 : d1.pc = Host.addrOf (k + b16Offset) := hp1.trans (by rw [Nat.add_assoc, b15_next])
  have wf16 := c.wf0 hf1.frame.kept (ret := 0)
  refine exec_at (infix_of b16_in_code (by native_decide) hp) run_b16 wf16 nofun hp16 (match_body hf1) fun d2 hm2 pc2 ↦ ?_
  rw [← after_eq run_b16] at hm2
  have hd2 : d2.data.dmem = d1.data.dmem := hm2.dmem_eq wf16 (by native_decide)
  have hf2 : Fr m 8 d2.data := ⟨Frame.of_blockA hf1.frame wf16 hm2 (by native_decide) slots_le, by rw [Sm, hd2]; exact hf1.same⟩
  have hwork2 : reg d2.data .rsi = pA m := (hm2.regs .rsi (.load 0 2280 8) (by native_decide)).trans
    (load_ofMachine (r := 0) rfl (c.arg_keep hf1.same (i := 2) (by native_decide)))
  have hbb : cAl.eval (argEnv m d1.data 2256 24 []) = !checkVal := by
    rw [cAl_eval]
    change decide ((reg d1.data .rax).toNat % 256 = 0) = !checkVal
    change (reg d1.data .rax).toNat % 256 = (okWord checkVal).toNat at hV
    rw [hV]
    cases checkVal <;> rfl
  change d2.pc = (if cAl.eval (argEnv m d1.data 2256 24 []) then Labels.label label_25
    else Host.addrOf (k + b16Offset + b16.length)) at pc2
  rw [hbb] at pc2
  by_cases hv : checkVal = true
  · have hh : (runF level b w alphas m s) = (C5 (mu m) (laneFolds m) b w folded).run t := by
      rw [hrun, modelCheck]; simp only [checkVal] at hv; rw [hv]; rfl
    have hp17 : d2.pc = Host.addrOf (k + b17Offset) := by
      simpa only [hv, Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_assoc, b16_next] using pc2
    have keep2 := (keep.trans keep1).trans (Keep.quiet hd2)
    have hfl := keep2.word (o := 80) h.flen (by intro j hj; unfold Safe; omega)
    have hw2 := keep2.work c
    refine cont d2 hp17 ⟨hf2, WhirStateAt.of_same h.whir (by
      simpa only [off_zero] using hw2.sub (o := 0) (k := stateBytes) (by native_decide)), hwork2, ?_, ?_,
      hfl, hd2.symm ▸ hbase1, h.foldSize, keep2.fold c h.foldSize h.foldAt, ?_⟩ hh
    · exact (hm2.regs .r12 (.reg .r12) (by native_decide)).trans
        ((hsv.1 .r12 rfl).trans ((hm.regs .r12 (.reg .r12) (by native_decide)).trans hr.transcriptReg))
    · exact (hm2.regs .rbx (.reg .rbx) (by native_decide)).trans
        ((hsv.1 .rbx rfl).trans ((hm.regs .rbx (.reg .rbx) (by native_decide)).trans hr.residual))
    · exact hd2.symm ▸ keep1.ts c tsD
  · have hh : runF level b w alphas m s = none := by
      rw [hrun, modelCheck]
      have hv' : eachRowFinal (reg m .rsi).toNat (mu m) alphas folded qs rows = false := Bool.eq_false_of_not_eq_true hv
      rw [hv']; rfl
    have hfalse : checkVal = false := Bool.eq_false_of_not_eq_true hv
    have hpcF : d2.pc = Labels.label label_25 := by
      simpa only [hfalse, Bool.not_false, ite_true] using pc2
    exact none41 hp c hf2 (hpcF.trans (l25 hp)) hh

/-- Authenticate the sampled rows, compute the residual table, and check the rows using
the precise closure, α suffix and folded scalar slice from the native call. -/
public theorem openAndCheck (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    (hqo : ∀ a s qs, Spec (Labels.label NativeRustcVmX64.Vm.TStateQueryOpenings.entryLabel)
      (QueryOpeningsPre a s qs) (QueryOpeningsPost a s qs))
    (htab : Spec (Labels.label NativeRustcVmX64.Vm.SubspaceTable.entryLabel)
      (fun d ↦ SubspaceTablePre d ∧ (reg d .rsi).toNat ≤ stackCap) SubspaceTablePost)
    (hmemcpy : Spec (Labels.label "memcpy") MemcpyPre MemcpyPost)
    (hrow : ∀ a q rows mu, Spec (Labels.label NativeRustcVmX64.Vm.EachRowOfFinalLevel.entryLabel)
      (EachRowFinalPre a q rows mu) (EachRowFinalPost rows mu))
    {st : MachineState} {folded : Array EW} {qs : Array UInt64} {t : TState}
    (hpc : st.pc = Host.addrOf (k + b9Offset)) (hq : Queried a m st.data w folded qs t)
    (hrun : runF level b w alphas m s = (C3 (reg m .rsi).toNat (mu m) (laneFolds m) b w alphas folded qs).run t)
    (cont : ∀ d t', d.pc = Host.addrOf (k + b17Offset) → RowsChecked a m d.data w folded t' →
      runF level b w alphas m s = (C5 (mu m) (laneFolds m) b w folded).run t' →
      Eventually (step1 Host.exe) (Goal a s level b w alphas m) d) :
    Eventually (step1 Host.exe) (Goal a s level b w alphas m) st :=
  openRows hp c hqo hpc hq hrun fun _ _ t' hp12 hd hr' ↦
    (prepareTable hp c htab hmemcpy hp12 hd).bind fun _ ⟨hp15, he⟩ ↦
      checkRows hp c hrow hp15 hd he hr' fun f hf hc hr' ↦ cont f t' hf hc hr'

end
end NativeRustcVmX64.Whir.Levels.FL
