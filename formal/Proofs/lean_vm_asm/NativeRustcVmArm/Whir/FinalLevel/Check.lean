module

public import Bridge.NativeRustcVmArm.Code.Vm.EachRowOfFinalLevel.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SubspaceTable.Names
public import NativeRustcVmArm.Whir.FinalLevel.Keep
public import NativeRustcVmArm.Whir.RowsMove

/-! Keep the authenticated rows, build the local subspace table, and check the rows. -/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.FinalLevel
open NativeRustcVmArm.Transcript (load_ofMachine wordAt_write eval_ptr)
open NativeRustcVm (WordAt WordsAt EWsAt)

public section

abbrev qWords (m0 : MachineData) := off (pA m0) 13648
abbrev merkle (m0 : MachineData) := off (pA m0) merkleOff
abbrev pointPtr (m0 : MachineData) := UInt64.ofBitVec (off (pA m0) 32)

structure RowState [Labels] (a : NativeRustcVm.Region) (m0 : MachineData) (w : WhirStateW)
    (folded : Array EW) (qs : Array UInt64) (rws : RowsW) (s : TState) (r : Nat) (m : MachineData) : Prop where
  live : Live m0 m folded
  x26 : m.regs.X26.toNat = qs.size
  x27 : m.regs.X27.toBitVec = qWords m0
  x29 : (m.regs.getXReg .X29).toBitVec = pA m0
  qle : qs.size ≤ queryCap
  qAt : WordsAt m.dmem (qWords m0) qs.toList
  rowsAt : RowsAt m.dmem (loc m0 r) a (merkle m0) rws
  alphas : Ctx.AlphaAt m0 m.dmem w
  ts : TStateAt m.dmem (tA m0) a s

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {level : Whir.Level} {ba : BasisAddrs} {b : BasisW}
  {w : WhirStateW} {m0 : MachineData} {k : Nat}

@[expose] def rowRegs : List XReg := baseRegs ++ [.X26, .X27, .X29]

omit [Host] in
theorem row_cs {m m' : MachineData} (h : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) :
    ∀ r ∈ rowRegs, m'.regs.getXReg r = m.regs.getXReg r :=
  fun r hr ↦ h r ((by decide : ∀ r ∈ rowRegs, calleeSaved r = true) r hr)

omit [Host] in
theorem query_bounds {qs : Array UInt64} (h : qs.size ≤ queryCap) : 13648 + 8 * qs.size ≤ whirBytes :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 h) _) (by native_decide)

variable {folded : Array EW} {qs : Array UInt64} {rws : RowsW} {s4 : TState}

omit [Host] in
private theorem keep_word {d d' : Mem 64} {p : BitVec 64} {x : UInt64}
    (h : WordAt d p x) (hs : NativeRustcVm.Layout.Same d d' p 8) : WordAt d' p x :=
  NativeRustcVm.Layout.WordAt.of_same h hs le_rfl

/-- Carry the rows through a frame-only write, possibly moving the six-word header. -/
private theorem RowState.move (c : Ctx a s0 level ba b w m0) {m m' : MachineData} {r r' : Nat}
    (h : RowState a m0 w folded qs rws s4 r m) (hf : FFr m0 m')
    (hreg : ∀ x ∈ rowRegs, m'.regs.getXReg x = m.regs.getXReg x)
    (hk : Keeps m.dmem m'.dmem) (hstk : SameOutside m.dmem m'.dmem (Ctx.Stk m0))
    (hfold : NativeRustcVm.Layout.Same m.dmem m'.dmem (loc m0 32) 768)
    (hrows : ∀ i < 6, ∀ u : UInt64, WordAt m.dmem (off (loc m0 r) (8 * i)) u →
      WordAt m'.dmem (off (loc m0 r') (8 * i)) u) : RowState a m0 w folded qs rws s4 r' m' := by
  have hw := WhirLevels.whirIn_sub c.pIn (query_bounds h.qle) (o := 13648)
  have hm := WhirLevels.whirIn_sub c.pIn (by decide : merkleOff + 8 * queryCap ≤ whirBytes)
  refine ⟨h.live.saved hf (fun x hx ↦ hreg x (List.mem_append_left _ hx)) hfold c.foldedCap,
    (congrArg UInt64.toNat (hreg .X26 (by simp [rowRegs]))).trans h.x26,
    (congrArg UInt64.toBitVec (hreg .X27 (by simp [rowRegs]))).trans h.x27,
    (congrArg UInt64.toBitVec (hreg .X29 (by simp [rowRegs]))).trans h.x29, h.qle, ?_,
    Levels.rowsAt_move h.rowsAt hrows (c.same_in hstk c.decIn) (c.same_in hstk hm),
    c.alpha_keep (NativeRustcVm.SameOutside.mono hstk fun _ hz ↦ .inl hz) h.alphas,
    c.ts_stk hk hstk h.ts⟩
  exact NativeRustcVm.Layout.BytesAt.of_same h.qAt (c.same_in hstk hw)
    (by rw [NativeRustcVm.length_wordsBytes, Array.length_toList])

private theorem RowState.quiet (c : Ctx a s0 level ba b w m0) {m m' : MachineData} {r : Nat}
    (h : RowState a m0 w folded qs rws s4 r m) (hf : FFr m0 m')
    (hreg : ∀ x ∈ rowRegs, m'.regs.getXReg x = m.regs.getXReg x) (hd : m'.dmem = m.dmem) :
    RowState a m0 w folded qs rws s4 r m' :=
  h.move c hf hreg (fun _ hp ↦ hd.symm ▸ hp) (fun _ _ ↦ by rw [hd]) (fun _ _ ↦ by rw [hd])
    (fun _ _ _ hu ↦ hd.symm ▸ hu)

private theorem RowState.stay (c : Ctx a s0 level ba b w m0) {m m' : MachineData}
    (h : RowState a m0 w folded qs rws s4 800 m) (hf : FFr m0 m')
    (hreg : ∀ x ∈ rowRegs, m'.regs.getXReg x = m.regs.getXReg x)
    (hk : Keeps m.dmem m'.dmem) (hstk : SameOutside m.dmem m'.dmem (Ctx.Stk m0))
    (hfold : NativeRustcVm.Layout.Same m.dmem m'.dmem (loc m0 32) 768)
    (hs : NativeRustcVm.Layout.Same m.dmem m'.dmem (loc m0 800) 48) :
    RowState a m0 w folded qs rws s4 800 m' :=
  h.move c hf hreg hk hstk hfold fun i hi _ hu ↦ keep_word hu (hs.sub (o := 8 * i) (k := 8) (by omega))

private theorem copy_call (c : Ctx a s0 level ba b w m0)
    (hcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {st : MachineState} {next : Int64} {src dst n : Nat} {R : MachineState → Prop}
    (hf : FFr m0 st.data) (hs : src + n ≤ frameBytes) (hd : dst + n ≤ savedOff)
    (hap : dst + n ≤ src ∨ src + n ≤ dst)
    (e0 : st.data.regs.X0.toBitVec = loc m0 dst) (e1 : st.data.regs.X1.toBitVec = loc m0 src)
    (e2 : st.data.regs.X2.toNat = n)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel ∧ retOf st.data = next)
    (cont : ∀ m', FFr m0 m' →
      NativeRustcVm.BytesAt m'.dmem (loc m0 dst) (NativeRustcArm.bytesOf st.data.dmem (loc m0 src) n) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Keeps st.data.dmem m'.dmem → SameOutside st.data.dmem m'.dmem (Ctx.Stk m0) →
      (∀ o len, o + len ≤ frameBytes → (o + len ≤ dst ∨ dst + n ≤ o) →
        NativeRustcVm.Layout.Same st.data.dmem m'.dmem (loc m0 o) len) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st := by
  have hle : frameBytes + 0 ≤ finalLevelStack := by native_decide
  have hd' : dst + n ≤ frameBytes := hd.trans (by native_decide)
  have hnorm : ∀ m', MemcpyPost st.data m' → SameOutside st.data.dmem m'.dmem (InRange (loc m0 dst) n) := by
    intro m' hq
    have hh := hq.2.2.1
    rwa [e0, e2] at hh
  refine c.call hf (N' := 0) hle hd hcpy hpc ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono (hnorm m' hq) (fun _ ↦ .inr ∘ .inl), hq.2.2.2⟩)
    fun m' hf' hq hcs ↦ ?_
  · have hin := (c.locIn hf hle hs).1
    have hout := (c.locIn hf hle hd').1
    unfold MemcpyPre
    rw [e0, e1, e2]
    refine ⟨hout.1, hin.1, hout.2, hin.2, ?_⟩
    unfold Apart
    rw [c.loc_nat (Nat.le_trans (Nat.le_add_right _ _) hd'), c.loc_nat (Nat.le_trans (Nat.le_add_right _ _) hs)]
    omega
  · have hcpy' := hq.2.1
    rw [e0, e1, e2] at hcpy'
    have he := hnorm m' hq
    exact cont m' hf' hcpy' hcs hq.2.2.2.2.2
      (NativeRustcVm.SameOutside.mono he fun _ hz ↦ c.in_stack hf hle hd' (.inr hz))
      (fun o len h1 h2 ↦ c.same_call hf hle (NativeRustcVm.SameOutside.mono he fun _ ↦ .inr ∘ .inl) h1 h2 hd')

omit [Host] in
/-- Copy the materialized table, including its length word. -/
private theorem copy_table {d d' : Mem 64} {src dst : BitVec 64} {xs : List (UInt64 × UInt64)}
    (hc : NativeRustcVm.BytesAt d' dst (NativeRustcArm.bytesOf d src tableBytes))
    (h : BufPairsAt d src rootCap xs) : BufPairsAt d' dst rootCap xs := by
  obtain ⟨hle, hlen, hps⟩ := h
  have hpl : (pairWords xs).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [pairWords] at ih ⊢; omega
  refine ⟨hle, ?_, ?_⟩
  · have h0 := Levels.copy_bytes hc (o := 0) (by rwa [NativeRustcVm.addr_add_zero])
      (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    rwa [NativeRustcVm.addr_add_zero] at h0
  · apply Levels.copy_bytes hc hps
    unfold PairsAt WordsAt at hps
    rw [NativeRustcVm.length_wordsBytes, hpl]
    unfold tableBytes
    omega

abbrev RowCont (a : NativeRustcVm.Region) (s0 : TState) (level : Whir.Level) (b : BasisW)
    (w : WhirStateW) (m0 : MachineData) (k : Nat) (folded : Array EW) (s4 : TState) :=
  ∀ st' : MachineState, st'.pc = Host.addrOf (k + b18Offset) → Live m0 st'.data folded →
    (st'.data.regs.getXReg .X29).toBitVec = pA m0 → Ctx.AlphaAt m0 st'.data.dmem w →
    WordAt st'.data.dmem (loc m0 16) (pointPtr m0) → TStateAt st'.data.dmem (tA m0) a s4 →
    runF s0 level b w m0 = (C5 (mu m0) m0.regs.X6.toNat b w folded).run s4 →
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st'

private abbrev ModelRows (s0 : TState) (level : Whir.Level) (b : BasisW) (w : WhirStateW)
    (m0 : MachineData) (folded : Array EW) (qs : Array UInt64) (rws : RowsW) (s4 : TState) :=
  runF s0 level b w m0 =
    (C4 m0.regs.X1.toNat (mu m0) m0.regs.X6.toNat b w (rounds m0 w) folded qs rws).run s4

abbrev EachSpec :=
  ∀ a q rows mu, Spec (Labels.label NativeRustcVmArm.Vm.EachRowOfFinalLevel.entryLabel)
    (EachRowFinalPre a q rows mu) (EachRowFinalPost rows mu)

abbrev SubSpec :=
  Spec (Labels.label NativeRustcVmArm.Vm.SubspaceTable.entryLabel) SubspaceTablePre SubspaceTablePost

private abbrev alphaSuffix (m0 : MachineData) :=
  off (pA m0) (32 + 24 * m0.regs.X4.toNat)

omit [Host] in
private theorem rounds_size : (rounds m0 w).size = w.alphas.size - m0.regs.X4.toNat := by
  simp only [rounds, Array.size_extract, Nat.min_self]

omit [Host] in
private theorem alphas_suffix {m : MachineData} (h : Ctx.AlphaAt m0 m.dmem w) :
    EWsAt m.dmem (alphaSuffix m0) (rounds m0 w).toList := by
  have hw := h.2.2.drop m0.regs.X4.toNat
  have hd : (rounds m0 w).toList = w.alphas.toList.drop m0.regs.X4.toNat := by
    rw [rounds, Array.toList_extract, ← Array.length_toList (xs := w.alphas)]
    unfold List.extract
    exact List.take_of_length_le (by rw [List.length_drop])
  rw [hd]
  simpa only [alphaArea, alphaSuffix, alphasOff, off, NativeRustcVm.addr_add_add, ← Nat.add_assoc]
    using hw

omit [Host] in
private theorem table_same {d d' : Mem 64} {p : BitVec 64} {xs : List (UInt64 × UInt64)}
    (h : BufPairsAt d p rootCap xs) (hs : NativeRustcVm.Layout.Same d d' p tableBytes) :
    BufPairsAt d' p rootCap xs := by
  obtain ⟨hl, hw, hp⟩ := h
  have hpl : (pairWords xs).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [pairWords] at ih ⊢; omega
  refine ⟨hl, NativeRustcVm.Layout.WordAt.of_same hw hs (by native_decide), ?_⟩
  refine NativeRustcVm.Layout.BytesAt.of_same hp (hs.sub (o := 8) (k := 16 * rootCap) le_rfl) ?_
  unfold PairsAt WordsAt at hp
  rw [NativeRustcVm.length_wordsBytes, hpl]
  omega

private theorem each (hp : Placed code k) (c : Ctx a s0 level ba b w m0) (hrow : EachSpec)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b16Offset))
    (hr : RowState a m0 w folded qs rws s4 800 st.data)
    (h25 : st.data.regs.X25.toBitVec = alphaSuffix m0)
    (h28 : (st.data.regs.getXReg .X28).toBitVec = loc m0 848)
    (htab : BufPairsAt st.data.dmem (loc m0 848) rootCap (subspaceTable (mu m0)).toList)
    (hlen : WordAt st.data.dmem (loc m0 24) (rounds m0 w).size.toUInt64)
    (hptr : WordAt st.data.dmem (loc m0 16) (pointPtr m0))
    (hrun : ModelRows s0 level b w m0 folded qs rws s4) (cont : RowCont a s0 level b w m0 k folded s4) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  have hf := hr.live.fr
  have hwf := c.fwf hf
  have hm := c.fmatch hf
  refine exec_at (inf hp b16_in_code (by native_decide)) run_b16 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hw : ∀ wr ∈ (after b16 fS).mem, wr.r = 0 ∧ wr.off + wr.n ≤ savedOff := by
    rw [after_eq run_b16]; native_decide
  have hf1 := c.fr_block hf hm hm1 hwf rfl hw
  have hsk := c.blk_stk hm1 hwf (fun wr hwr ↦ ⟨(hw wr hwr).1, (hw wr hwr).2.trans (by native_decide)⟩)
  have keepR : ∀ x ∈ rowRegs, st1.data.regs.getXReg x = st.data.regs.getXReg x :=
    fun x hx ↦ reg_of hm1 (kept_of (by native_decide) x hx) rfl
  have hR := hr.stay c hf1 keepR (hm1.kept hwf) hsk
    (Ctx.same_block hm1 hwf (by native_decide) (by native_decide)) (Ctx.same_block hm1 hwf (by native_decide) (by native_decide))
  have tab := table_same htab (Ctx.same_block hm1 hwf (by native_decide) (by native_decide))
  have pptr := keep_word hptr (Ctx.same_block hm1 hwf (by native_decide) (by native_decide))
  have x0 : st1.data.regs.X0 = m0.regs.X1 := (reg_of hm1 (r := .X0) (v := .reg .X23) rfl rfl).trans hr.live.x23
  have x1 : st1.data.regs.X1.toBitVec = qWords m0 := (reg_val hm1 (r := .X1) rfl).trans hr.x27
  have x2 : st1.data.regs.X2.toNat = qs.size :=
    (congrArg UInt64.toNat (reg_of hm1 (r := .X2) (v := .reg .X26) rfl rfl)).trans hr.x26
  have x3 : st1.data.regs.X3.toBitVec = loc m0 800 := reg_val hm1 (r := .X3) (v := .ptr 0 800) rfl
  have x4 : st1.data.regs.X4.toBitVec = alphaSuffix m0 := (reg_val hm1 (r := .X4) rfl).trans h25
  have x5 : st1.data.regs.X5 = (rounds m0 w).size.toUInt64 := UInt64.toBitVec_inj.mp
    ((reg_val hm1 (r := .X5) (v := .load 0 24 8) rfl).trans (load_ofMachine rfl hlen))
  have x6 : st1.data.regs.X6.toBitVec = loc m0 1352 := reg_val hm1 (r := .X6) (v := .ptr 0 1352) rfl
  have x5n : st1.data.regs.X5.toNat = (rounds m0 w).size := by
    rw [x5, rounds_size]
    have h := c.alphas
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    unfold stackCap at h
    omega
  have w0 := wordAt_write hm1 (r := 0) (o := 1352) rfl (by native_decide) (v := .reg .X28) (by native_decide)
  have w1 := wordAt_write hm1 (r := 0) (o := 1360) rfl (by native_decide) (v := .ptr 0 32) (by native_decide)
  have w2 := wordAt_write hm1 (r := 0) (o := 1368) rfl (by native_decide) (v := .reg .X20) (by native_decide)
  have e0 : (eachRowEnv st1.data 0).toBitVec = loc m0 848 := by
    unfold eachRowEnv
    rw [x6, loc_off, NativeRustcVm.wordOf_of_wordAt w0]
    exact h28
  have e1 : eachRowEnv st1.data 1 = UInt64.ofBitVec (loc m0 32) := by
    unfold eachRowEnv
    rw [x6, loc_off, NativeRustcVm.wordOf_of_wordAt w1]
    rfl
  have e2 : (eachRowEnv st1.data 2).toNat = folded.size := by
    unfold eachRowEnv
    rw [x6, loc_off, NativeRustcVm.wordOf_of_wordAt w2, hr.live.size]
    exact hr.live.x20
  have hle : frameBytes + eachRowFinalStack ≤ finalLevelStack := by native_decide
  have halphaEnd : 32 + 24 * m0.regs.X4.toNat + 24 * (rounds m0 w).size ≤ whirBytes := by
    rw [rounds_size]
    have h1 := c.alphas
    have h2 := c.foldStart
    unfold stackCap whirBytes at *
    omega
  have hrowPre : EachRowFinalPre a (merkle m0) rws (mu m0) st1.data := by
    refine ⟨⟨c.stackOk' hf1 hle, ?_, ?_, c.whirIn' hf1 hle c.decIn, ?_, ?_, ?_, ?_⟩,
      c.residual.trans (by native_decide), ?_, ?_, ?_, ?_⟩
    · rw [x3]; exact hR.rowsAt
    · rw [x3]; exact c.locIn hf1 hle (by native_decide)
    · exact c.whirIn' hf1 hle (WhirLevels.whirIn_sub c.pIn
        (by decide : merkleOff + 8 * queryCap ≤ whirBytes))
    · rw [x1, x2]; exact c.whirIn' hf1 hle (WhirLevels.whirIn_sub c.pIn (query_bounds hr.qle))
    · unfold SliceOk
      rw [x4, x5n]
      exact c.whirIn' hf1 hle (WhirLevels.whirIn_sub c.pIn halphaEnd)
    · rw [x6]; exact c.locIn hf1 hle (by native_decide)
    · rw [e0]; exact tab
    · rw [e0]; exact c.locIn hf1 hle (by native_decide)
    · rw [e2, hr.live.size]; exact c.foldedCap
    · rw [e1]
      exact c.locSlice hf1 hle (by
        rw [e2, hr.live.size]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 24 c.foldedCap) 32) (by native_decide))
  have hnone : ∀ m', EachRowFinalPost rws (mu m0) st1.data m' →
      SameOutside st1.data.dmem m'.dmem (InRange (stackBelow st1.data eachRowFinalStack) eachRowFinalStack) :=
    fun _ hq ↦ NativeRustcVm.SameOutside.mono hq.2.1 fun _ h ↦
      h.elim (fun h' ↦ (NativeRustcVm.inAny_nil _ h').elim) id
  rw [Nat.add_assoc, b16_next] at hpc1
  refine c.call hf1 (lo := 0) (n := 0) hle (by native_decide) (hrow a (merkle m0) rws (mu m0)) hpc1 hrowPre
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono (hnone m' hq) (fun _ ↦ .inl), hq.2.2⟩)
    fun m2 hf2 hq hcs ↦ ?_
  have hs2 := hnone m2 hq
  have hlocal (o len : Nat) (hol : o + len ≤ frameBytes) :=
    c.same_call hf1 hle (lo := 0) (n := 0) (NativeRustcVm.SameOutside.mono hs2 fun _ ↦ .inl)
      hol (.inr (Nat.zero_le _)) (by native_decide)
  have hR2 := hR.stay c hf2 (row_cs hcs) hq.2.2.2.2
    (c.call_stk hf1 hle (lo := 0) (n := 0) (by native_decide) (NativeRustcVm.SameOutside.mono hs2 fun _ ↦ .inl))
    (hlocal 32 768 (by native_decide)) (hlocal 800 48 (by native_decide))
  have hP2 := keep_word pptr (hlocal 16 8 (by native_decide))
  have qeq : wordSlice st1.data st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat = qs := by
    unfold wordSlice
    rw [x1, x2, ← Array.length_toList, NativeRustcVm.wordsOf_of_wordsAt hR.qAt, Array.toArray_toList]
  have aeq : slice st1.data st1.data.regs.X4 st1.data.regs.X5 = rounds m0 w := by
    unfold slice
    rw [x4, x5n, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt (alphas_suffix hR.alphas),
      Array.toArray_toList]
  have feq : slice st1.data (eachRowEnv st1.data 1) (eachRowEnv st1.data 2) = folded := by
    unfold slice
    rw [e1, e2, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hR.live.fold, Array.toArray_toList]
  have hv := hq.1
  rw [qeq, aeq, feq, x0] at hv
  let ok := match qs.mapM rws.leaf with
    | some words => finalOk m0.regs.X1.toNat (mu m0) (rounds m0 w) folded qs words
    | none => false
  have hv : m2.regs.X0 = okWord ok := hv
  refine c.fblock hp b17_in_code (by native_decide) run_b17 rfl rfl rfl hf2
    fun st3 hm3 hpc3 hf3 hd3 hk3 ↦ ?_
  simp only [PcOk] at hpc3
  rw [tbz_ok (show (fenv m0 m2 []).regs .X0 = _ from congrArg UInt64.toBitVec hv)] at hpc3
  have hrun' : runF s0 level b w m0 =
      (if ok then (C5 (mu m0) m0.regs.X6.toNat b w folded).run s4 else none) := by
    rw [hrun, run_C4]
    rfl
  cases he : ok with
  | false =>
    simp only [he, Bool.not_false, ↓reduceIte] at hpc3
    exact exit2 hp c (hpc3.trans (hp.label (j := b42Offset) label_25_at)) hf3 (by rw [hrun', he]; rfl)
  | true =>
    simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b17_next] at hpc3
    have hR3 := hR2.quiet c hf3 (fun r h ↦ hk3 r (kept_of (by native_decide) r h)) hd3
    exact cont st3 hpc3 hR3.live hR3.x29 hR3.alphas (hd3.symm ▸ hP2) hR3.ts (by rw [hrun', he]; rfl)

omit [Host] in
private theorem size_bits (n : Nat) : n.toUInt64.toBitVec = BitVec.ofNat 64 n := rfl

private theorem table_ready (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hrow : EachSpec) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b14Offset))
    (hr : RowState a m0 w folded qs rws s4 800 st.data)
    (h25 : st.data.regs.X25 = m0.regs.X4) (h28 : (st.data.regs.getXReg .X28).toBitVec = off (pA m0) 32)
    (htag : WordAt st.data.dmem (loc m0 1352) 1)
    (htab : BufPairsAt st.data.dmem (loc m0 1360) rootCap (subspaceTable (mu m0)).toList)
    (hlen : WordAt st.data.dmem (loc m0 24) (rounds m0 w).size.toUInt64)
    (hptr : WordAt st.data.dmem (loc m0 16) (pointPtr m0))
    (hrun : ModelRows s0 level b w m0 folded qs rws s4) (cont : RowCont a s0 level b w m0 k folded s4) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  refine c.fblock hp b14_in_code (by native_decide) run_b14 rfl rfl hpc hr.live.fr
    fun st1 _ hpc1 hf1 hd1 keep1 ↦ ?_
  have hl : (fenv m0 st.data []).load 0 1352 8 = (1 : UInt64).toBitVec := load_ofMachine rfl htag
  simp only [PcOk] at hpc1
  rw [cbz_load hl] at hpc1
  simp only [show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Nat.add_assoc, b14_next] at hpc1
  have r1 := hr.quiet c hf1 (fun r h ↦ keep1 r (kept_of (by native_decide) r h)) hd1
  have a1 : st1.data.regs.X25 = m0.regs.X4 := (keep1 .X25 rfl).trans h25
  have b1 : (st1.data.regs.getXReg .X28).toBitVec = off (pA m0) 32 := by rw [keep1 .X28 rfl, h28]
  refine c.fblock hp b15_in_code (by native_decide) run_b15 rfl rfl hpc1 hf1
    fun st2 hm2 hpc2 hf2 hd2 keep2 ↦ ?_
  have r2 := r1.quiet c hf2 (fun r h ↦ keep2 r (kept_of (by native_decide) r h)) hd2
  have e0 : st2.data.regs.X0.toBitVec = loc m0 848 := reg_val hm2 (r := .X0) (v := .ptr 0 848) rfl
  have e1 : st2.data.regs.X1.toBitVec = loc m0 1360 := reg_val hm2 (r := .X1) (v := .ptr 0 1360) rfl
  have e2 : st2.data.regs.X2.toNat = tableBytes := by
    show (st2.data.regs.getXReg .X2).toBitVec.toNat = tableBytes
    rw [reg_val hm2 (r := .X2) (v := .lit 504) rfl]
    rfl
  have e25 : st2.data.regs.X25.toBitVec = alphaSuffix m0 := by
    rw [show st2.data.regs.X25.toBitVec = _ from reg_val hm2 (r := .X25) rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show st1.data.regs.getXReg .X25 = _ from a1, b1, BitVec.add_comm]
    have em : m0.regs.X4.toBitVec * BitVec.ofNat 64 24 = BitVec.ofNat 64 (24 * m0.regs.X4.toNat) := by
      rw [← UInt64.toNat_toBitVec, Nat.mul_comm, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [em]
    exact off_off _ _ _
  have e28 : (st2.data.regs.getXReg .X28).toBitVec = loc m0 848 :=
    reg_val hm2 (r := .X28) (v := .ptr 0 848) rfl
  rw [Nat.add_assoc, b15_next] at hpc2
  refine copy_call c hcpy hf2 (by native_decide) (by native_decide) (.inl (by native_decide)) e0 e1 e2 hpc2
    fun m3 hf3 hcp hcs hk hs hs' ↦ ?_
  have r3 := r2.stay c hf3 (row_cs hcs) hk hs (hs' 32 768 (by native_decide) (.inl (by native_decide)))
    (hs' 800 48 (by native_decide) (.inl (by native_decide)))
  exact each hp c hrow rfl r3
    (by show (m3.regs.getXReg .X25).toBitVec = _; rw [hcs .X25 rfl]; exact e25)
    (by rw [hcs .X28 rfl]; exact e28)
    (copy_table hcp (by rw [hd2, hd1]; exact htab))
    (keep_word (by rw [hd2, hd1]; exact hlen) (hs' 24 8 (by native_decide) (.inl (by native_decide))))
    (keep_word (by rw [hd2, hd1]; exact hptr) (hs' 16 8 (by native_decide) (.inl (by native_decide)))) hrun cont

private theorem table_call (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hsub : SubSpec) (hrow : EachSpec) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b13Offset))
    (hr : RowState a m0 w folded qs rws s4 800 st.data)
    (h25 : st.data.regs.X25 = m0.regs.X4) (h28 : (st.data.regs.getXReg .X28).toBitVec = off (pA m0) 32)
    (h8 : (st.data.regs.getXReg .X8).toBitVec = (rounds m0 w).size.toUInt64.toBitVec)
    (hrun : ModelRows s0 level b w m0 folded qs rws s4) (cont : RowCont a s0 level b w m0 k folded s4) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  have hf := hr.live.fr
  have hwf := c.fwf hf
  have hm := c.fmatch hf
  refine exec_at (inf hp b13_in_code (by native_decide)) run_b13 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hw : ∀ wr ∈ (after b13 fS).mem, wr.r = 0 ∧ wr.off + wr.n ≤ savedOff := by
    rw [after_eq run_b13]; native_decide
  have hf1 := c.fr_block hf hm hm1 hwf rfl hw
  have hsk := c.blk_stk hm1 hwf (fun wr hwr ↦ ⟨(hw wr hwr).1, (hw wr hwr).2.trans (by native_decide)⟩)
  have keepR : ∀ x ∈ rowRegs, st1.data.regs.getXReg x = st.data.regs.getXReg x :=
    fun x hx ↦ reg_of hm1 (kept_of (by native_decide) x hx) rfl
  have hR := hr.stay c hf1 keepR (hm1.kept hwf) hsk
    (Ctx.same_block hm1 hwf (by native_decide) (by native_decide)) (Ctx.same_block hm1 hwf (by native_decide) (by native_decide))
  have pptr := wordAt_write hm1 (r := 0) (o := 16) rfl (by native_decide)
    (v := .bin .add .W64 (.reg .X29) (.lit 32)) (by native_decide)
  rw [ev_add, hr.x29] at pptr
  have llen := wordAt_write hm1 (r := 0) (o := 24) rfl (by native_decide) (v := .reg .X8) (by native_decide)
  rw [show (Sym.reg .X8).eval (fenv m0 st.data []) = _ from h8, UInt64.ofBitVec_toBitVec] at llen
  have a1 : st1.data.regs.X25 = m0.regs.X4 := (reg_of hm1 (r := .X25) rfl rfl).trans h25
  have b1 : (st1.data.regs.getXReg .X28).toBitVec = off (pA m0) 32 := by
    exact (congrArg UInt64.toBitVec (reg_of hm1 (r := .X28) (v := .reg .X28) rfl rfl)).trans h28
  have e0 : st1.data.regs.X0.toBitVec = loc m0 1352 := reg_val hm1 (r := .X0) (v := .ptr 0 1352) rfl
  have e1 : st1.data.regs.X1 = m0.regs.X5 := (reg_of hm1 (r := .X1) (v := .reg .X19) rfl rfl).trans hr.live.x19
  have hle : frameBytes + subspaceTableStack ≤ finalLevelStack := by native_decide
  have hpre : SubspaceTablePre st1.data := by
    refine ⟨c.stackOk' hf1 hle, ?_, ?_⟩
    · rw [e0]; exact c.locIn hf1 hle (by native_decide)
    · rw [e1]; exact c.mu5.trans (by native_decide)
  have hscope : ∀ m', SubspaceTablePost st1.data m' →
      SameOutside st1.data.dmem m'.dmem fun q ↦
        InRange (stackBelow st1.data subspaceTableStack) subspaceTableStack q ∨
        InRange (loc m0 1352) (8 + tableBytes) q := by
    intro m' hq
    refine NativeRustcVm.SameOutside.mono hq.2.1 fun q hz ↦ ?_
    rcases hz with ⟨u, hu, hi⟩ | hz
    · simp only [List.mem_singleton] at hu
      subst u
      rw [e0] at hi
      exact .inr hi
    · exact .inl hz
  rw [Nat.add_assoc, b13_next] at hpc1
  refine c.call hf1 (lo := 1352) (n := 8 + tableBytes) hle (by native_decide) hsub hpc1 hpre
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono (hscope m' hq) (fun _ hz ↦ hz.elim .inl (.inr ∘ .inl)),
      hq.2.2⟩) fun m2 hf2 hq hsv ↦ ?_
  have kept (o len : Nat) (hol : o + len ≤ 1352) : NativeRustcVm.Layout.Same st1.data.dmem m2.dmem (loc m0 o) len :=
    c.same_call hf1 hle (NativeRustcVm.SameOutside.mono (hscope m2 hq) (fun _ hz ↦ hz.elim .inl (.inr ∘ .inl)))
      (hol.trans (by native_decide)) (.inl hol) (by native_decide)
  have hR2 := hR.stay c hf2 (row_cs hsv) hq.2.2.2.2 (c.call_stk hf1 hle (by native_decide) (hscope m2 hq))
    (kept 32 768 (by native_decide)) (kept 800 48 (by native_decide))
  have htab := hq.1.2
  rw [e0, e1, loc_off] at htab
  exact table_ready hp c hcpy hrow rfl hR2 ((hsv .X25 rfl).trans a1) (by rw [hsv .X28 rfl, b1])
    (e0 ▸ hq.1.1) htab (keep_word llen (kept 24 8 (by native_decide))) (keep_word pptr (kept 16 8 (by native_decide))) hrun cont

private theorem cut_alphas (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hsub : SubSpec) (hrow : EachSpec) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b12Offset))
    (hr : RowState a m0 w folded qs rws s4 800 st.data) (h25 : st.data.regs.X25 = m0.regs.X4)
    (hrun : ModelRows s0 level b w m0 folded qs rws s4) (cont : RowCont a s0 level b w m0 k folded s4) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  have hf := hr.live.fr
  have hwf := c.wf1 hf (whirIn_pre c.pIn (by decide : 32 ≤ whirBytes))
  have hm := c.match1 (n := 32) hf hr.x29
  refine exec_at (inf hp b12_in_code (by native_decide)) run_b12 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hf1 : FFr m0 st1.data := Fr.ofBlock hf hm hm1 hwf rfl rfl rfl (fun _ h ↦ by cases h)
  have hd := hm1.dmem_eq hwf rfl
  have eq29 : st1.data.regs.X29 = st.data.regs.X29 := UInt64.toBitVec_inj.mp
    ((reg_val hm1 (r := .X29) (v := .ptr 1 0) rfl).trans ((eval_ptr rfl).trans hr.x29.symm))
  have hkeep : keptRegs (after b12 (wS 32)) (baseRegs ++ [.X26, .X27]) = true := by
    rw [after_eq run_b12]
    native_decide
  have hR := hr.quiet c hf1 (fun x hx ↦ by
    have hmem : x ∈ (baseRegs ++ [.X26, .X27]) ++ [.X29] := by
      rw [List.append_assoc]
      change x ∈ rowRegs
      exact hx
    rcases List.mem_append.mp hmem with hmem | hmem
    · have hreg := kept_of hkeep x hmem
      rw [after_eq run_b12] at hreg
      exact reg_of hm1 hreg rfl
    · rw [List.mem_singleton] at hmem
      subst x
      exact eq29) hd
  let env := fenv m0 st.data [(pA m0, 32)]
  let n : Sym := .load 1 24 8
  let valid : SBool := .cmp .ult .W64 n (.lit 31)
  let len : Sym := .ite valid n (.lit 0)
  have hn : n.eval env = BitVec.ofNat 64 w.alphas.size := by
    rw [← size_bits]
    exact load_ofMachine rfl (by rw [← Array.length_toList]; exact hr.alphas.2.1)
  have hb : w.alphas.size ≤ 30 := by have h := c.alphas; unfold stackCap at h; omega
  have hv : (n.eval env).toNat < 31 := by
    rw [hn, NativeRustcVm.toNat_ofNat_of_lt (by omega)]
    omega
  have hlen : len.eval env = BitVec.ofNat 64 w.alphas.size :=
    (ite_ult hv (by native_decide)).trans hn
  have h28 : (st1.data.regs.getXReg .X28).toBitVec = off (pA m0) 32 := by
    rw [reg_val hm1 (r := .X28) rfl, ite_ult hv (by native_decide)]
    rfl
  have h25w : (st.data.regs.getXReg .X25).toBitVec = BitVec.ofNat 64 m0.regs.X4.toNat := by
    rw [show st.data.regs.getXReg .X25 = _ from h25, ← UInt64.toNat_toBitVec,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hle := c.foldStart
  have h8 : (st1.data.regs.getXReg .X8).toBitVec = (rounds m0 w).size.toUInt64.toBitVec := by
    rw [reg_val hm1 (r := .X8) rfl]
    show BinOp.apply .sub .W64 (len.eval env) (st.data.regs.getXReg .X25).toBitVec = _
    rw [hlen, h25w, size_bits, rounds_size]
    have hadd := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel hle)
    rw [BitVec.ofNat_add] at hadd
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← hadd, BitVec.add_sub_cancel]
  have hbranch : (SBool.cmp .ult .W64 len (.reg .X25)).eval env = false := by
    show CmpOp.ult.apply .W64 (len.eval env) (st.data.regs.getXReg .X25).toBitVec = false
    rw [hlen, h25w]
    simp only [CmpOp.apply, low_W64, bv_ult_toNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show w.alphas.size < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show m0.regs.X4.toNat < 2 ^ 64 by omega)]
    exact decide_eq_false (by omega)
  change st1.pc = (if (SBool.cmp .ult .W64 len (.reg .X25)).eval env
    then Labels.label label_25 else Host.addrOf (k + b12Offset + b12.length)) at hpc1
  simp only [hbranch, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b12_next] at hpc1
  exact table_call hp c hcpy hsub hrow hpc1 hR ((reg_of hm1 (r := .X25) rfl rfl).trans h25) h28 h8 hrun cont

/-- Copy the authenticated header out of the scratch reused to materialize the subspace table. -/
theorem check (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hsub : SubSpec) (hrow : EachSpec) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b11Offset))
    (hr : RowState a m0 w folded qs rws s4 1352 st.data) (h25 : st.data.regs.X25 = m0.regs.X4)
    (hrun : runF s0 level b w m0 =
      (C4 m0.regs.X1.toNat (mu m0) m0.regs.X6.toNat b w (rounds m0 w) folded qs rws).run s4)
    (cont : RowCont a s0 level b w m0 k folded s4) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  refine c.fblock hp b11_in_code (by native_decide) run_b11 rfl rfl hpc hr.live.fr
    fun st1 hm1 hpc1 hf1 hd1 keep1 ↦ ?_
  have hr1 := hr.quiet c hf1 (fun r h ↦ keep1 r (kept_of (by native_decide) r h)) hd1
  have e0 : st1.data.regs.X0.toBitVec = loc m0 800 := reg_val hm1 (r := .X0) (v := .ptr 0 800) rfl
  have e1 : st1.data.regs.X1.toBitVec = loc m0 1352 := reg_val hm1 (r := .X1) (v := .ptr 0 1352) rfl
  have e2 : st1.data.regs.X2.toNat = 48 := by
    show (st1.data.regs.getXReg .X2).toBitVec.toNat = 48
    rw [reg_val hm1 (r := .X2) (v := .lit 48) rfl]
    rfl
  rw [Nat.add_assoc, b11_next] at hpc1
  refine copy_call c hcpy hf1 (by native_decide) (by native_decide) (.inl (by native_decide)) e0 e1 e2 hpc1
    fun m2 hf2 hc hcs hk hs hs' ↦ ?_
  have hr2 := hr1.move c hf2 (row_cs hcs) hk hs (hs' 32 768 (by native_decide) (.inl (by native_decide)))
    (r' := 800) fun i hi _ hu ↦ Levels.copy_bytes hc hu (by rw [NativeRustcVm.length_wordBytes]; omega)
  exact cut_alphas hp c hcpy hsub hrow rfl hr2 ((hcs .X25 rfl).trans ((keep1 .X25 rfl).trans h25)) hrun cont

end
end NativeRustcVmArm.Whir.FinalLevel
