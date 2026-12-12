module

public import NativeRustcVmArm.Code.Vm.EachRowOfNextLevel.Names
public import NativeRustcVmArm.Code.Vm.Memcpy.Names
public import NativeRustcVmArm.Whir.NextLevel.RowsBase

/-!
# `next_level`: the rows batched

From `b22` (`H22`), `memcpy` copies the rows' header to `8048`. The closure at `4368` holds
`&μ`, the high part, `&batched` at `8096` (zeroed), and the query weights. `each_row` (`b23`)
batches the leaves if every query has one; its `Option<()>` (`b24`) selects the exit or `H25`.
-/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.NextLevel
open NativeRustcVmArm.Transcript (load_ofMachine eval_ptr)

public section

section
variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {rounds : Array FoldRoundW} {m0 : MachineData} {k : Nat}

private theorem each (hp : Placed code k) (h : NextLevelPre a s level w rounds m0)
    (her : ∀ a q rows, Spec (Labels.label NativeRustcVmArm.Vm.EachRowOfNextLevel.entryLabel)
      (EachRowNextPre a q rows) (EachRowNextPost rows))
    {st : MachineState} {xs ood : Array EW} {v lam : EW} {qs : Array UInt64}
    {rws : RowsW} {s9 : TState}
    (hpc : st.pc = Host.addrOf (k + b23Offset)) (hI : H22 a level m0 xs ood v lam qs rws s9 8048 st.data)
    (hrun : runN level w rounds m0 s =
      tail9 m0.regs.X1.toNat m0.regs.X5.toNat w rounds xs ood v qs lam rws s9)
    (cont : ∀ (st' : MachineState) (bt : EW), st'.pc = Host.addrOf (k + b25Offset) →
      H25 a level m0 xs ood v lam qs bt s9 st'.data →
      runN level w rounds m0 s =
        some (glueLevel w lam m0.regs.X5.toNat ood v qs (powers lam qs.size) bt, s9) →
      Eventually (step1 Host.exe) (Goal a s level w rounds m0) st') :
    Eventually (step1 Host.exe) (Goal a s level w rounds m0) st := by
  have c := ctx h
  have g := geo h
  have hf := hI.fr
  have hmu30 : m0.regs.X5.toNat ≤ 30 := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hf6 : level.fold ≤ 6 := h.2.2.2.2.2.2.1
  have hqn : qs.size ≤ 230 := hI.qsz
  have hmw : WhirIn m0 (mA m0) (8 * queryCap) nextLevelStack :=
    whirIn_sub (pIn h) (o := 63200) (by decide)
  have hW19 := within19 (m0 := m0) (xs := xs) (ood := ood) (v := v) (lam := lam) (n := qs.size)
    (by rw [hI.size]; exact hf6) (by rw [hI.osize]; exact hmu30)
  have hwf := wfW h hf
  have hm := mR h hf hI.x19 hI.x25
  have hro := (whir_keep h hf).2
  have hrl : rounds.size ≤ 6 := by have := hro.1; rwa [Array.length_toList] at this
  have l61152 : (envW m0 st.data).load 1 61152 8 = rounds.toList.length.toUInt64.toBitVec :=
    load_ofMachine (r := 1) (o := 61152) rfl hro.2.1
  have hlt7 : ((Sym.load 1 61152 8).eval (envW m0 st.data)).toNat < 7 := by
    show ((envW m0 st.data).load 1 61152 8).toNat < 7
    rw [l61152, Array.length_toList, toNat_toUInt64' (by omega)]
    omega
  have l680 : (envW m0 st.data).load 0 680 8 = qs.size.toUInt64.toBitVec :=
    load_ofMachine (r := 0) (o := 680) rfl (hI.facts.get List.mem_cons_self)
  have hlt231 : ((Sym.load 0 680 8).eval (envW m0 st.data)).toNat < 231 := by
    show ((envW m0 st.data).load 0 680 8).toNat < 231
    rw [l680, toNat_toUInt64' (by omega)]
    omega
  have eq : qs.size.toUInt64.toNat = qs.size := toNat_toUInt64 (by omega)
  have ef : level.fold.toUInt64.toNat = level.fold := toNat_toUInt64 (by omega)
  -- The closure is built over the old header after the copy.
  refine blk hp h b23_in_code (by simp [b23]) run_b23 hwf hm (by decide) rfl hf hpc
    fun st1 hm1 hpc1 hf1 hs1 ↦ ?_
  simp only [PcOk] at hpc1
  rw [show k + b23Offset + b23.length = k + b24Offset from by
    rw [Nat.add_assoc, NativeRustcVmArm.Vm.NextLevel.b23_next]] at hpc1
  have e1 := sameRegs_ok hm hm1 (rs := [.X24, .X26, .X27, .X29]) (by decide)
  have x0 : st1.data.regs.X0 = m0.regs.X1 :=
    (reg_of hm1 (r := .X0) (v := .reg .X21) rfl rfl).trans hI.x21
  have x1 : st1.data.regs.X1.toBitVec = pA m0 + BitVec.ofNat 64 61360 :=
    (reg_val hm1 (r := .X1) (v := .reg .X29) rfl).trans hI.x29
  have x2 : st1.data.regs.X2 = qs.size.toUInt64 :=
    (reg_of hm1 (r := .X2) (v := .reg .X27) rfl rfl).trans hI.x27
  have x3 : st1.data.regs.X3.toBitVec = loc m0 8048 :=
    reg_val hm1 (r := .X3) (v := .ptr 0 8048) rfl
  have x4 : st1.data.regs.X4 = m0.regs.X5 :=
    (reg_of hm1 (r := .X4) (v := .reg .X20) rfl rfl).trans hI.x20
  have x5 : st1.data.regs.X5.toBitVec = pA m0 + BitVec.ofNat 64 61160 := by
    show (st1.data.regs.getXReg .X5).toBitVec = _
    rw [reg_val hm1 (r := .X5) rfl, ite_ult hlt7 (by decide)]
    rfl
  have x6 : st1.data.regs.X6.toNat = rounds.size := by
    rw [← UInt64.toNat_toBitVec]
    show (st1.data.regs.getXReg .X6).toBitVec.toNat = _
    rw [reg_val hm1 (r := .X6) rfl, ite_ult hlt7 (by decide)]
    show ((envW m0 st.data).load 1 61152 8).toNat = _
    rw [l61152, Array.length_toList, toNat_toUInt64' (by omega)]
  have x7 : st1.data.regs.X7.toBitVec = loc m0 4368 :=
    reg_val hm1 (r := .X7) (v := .ptr 0 4368) rfl
  have x19 : st1.data.regs.X19 = m0.regs.X6 :=
    UInt64.toBitVec_inj.mp ((reg_val hm1 (r := .X19) (v := .ptr 1 0) rfl).trans (eval_ptr rfl))
  have x23 : st1.data.regs.X23 = qs.size.toUInt64 := by
    apply UInt64.toBitVec_inj.mp
    show (st1.data.regs.getXReg .X23).toBitVec = _
    rw [reg_val hm1 (r := .X23) rfl, ite_ult hlt231 (by decide)]
    exact l680
  have x22 : st1.data.regs.X22.toBitVec = loc m0 688 := by
    show (st1.data.regs.getXReg .X22).toBitVec = _
    rw [reg_val hm1 (r := .X22) rfl, ite_ult hlt231 (by decide)]
    exact hI.x28
  -- The frame's words the block wrote.
  have w4368 : NativeRustcVm.WordAt st1.data.dmem (loc m0 4368) (UInt64.ofBitVec (loc m0 88)) :=
    word_of hm1 (r := 0) (o := 4368) (sz := 8208) rfl (by decide) (s := .ptr 0 88) rfl
      (by decide)
  have w4376 : NativeRustcVm.WordAt st1.data.dmem (loc m0 4376) (UInt64.ofBitVec (loc m0 96)) :=
    word_of hm1 (r := 0) (o := 4376) (sz := 8208) rfl (by decide) (s := .ptr 0 96) rfl
      (by decide)
  have w4384 : NativeRustcVm.WordAt st1.data.dmem (loc m0 4384) level.fold.toUInt64 :=
    word_of hm1 (r := 0) (o := 4384) (sz := 8208) rfl (by decide) (s := .reg .X22)
      (congrArg UInt64.toBitVec hI.x22) (by decide)
  have w4392 : NativeRustcVm.WordAt st1.data.dmem (loc m0 4392) (UInt64.ofBitVec (loc m0 8096)) :=
    word_of hm1 (r := 0) (o := 4392) (sz := 8208) rfl (by decide) (s := .ptr 0 8096) rfl
      (by decide)
  have w4400 : NativeRustcVm.WordAt st1.data.dmem (loc m0 4400) (UInt64.ofBitVec (loc m0 688)) :=
    word_of hm1 (r := 0) (o := 4400) (sz := 8208) rfl (by decide)
      (s := .ite (.cmp .ult .W64 (.load 0 680 8) (.lit 231)) (.reg .X28) (.lit 8))
      (by rw [ite_ult hlt231 (by decide)]; exact hI.x28) (by decide)
  have w4408 : NativeRustcVm.WordAt st1.data.dmem (loc m0 4408) qs.size.toUInt64 :=
    word_of hm1 (r := 0) (o := 4408) (sz := 8208) rfl (by decide)
      (s := .ite (.cmp .ult .W64 (.load 0 680 8) (.lit 231)) (.load 0 680 8) (.lit 0))
      (by rw [ite_ult hlt231 (by decide)]; exact l680) (by decide)
  have w8096 : NativeRustcVm.WordAt st1.data.dmem (loc m0 8096) 0 :=
    word_of hm1 (r := 0) (o := 8096) (sz := 8208) rfl (by decide) (s := .lit 0) rfl (by decide)
  have w8104 : NativeRustcVm.WordAt st1.data.dmem (loc m0 8104) 0 :=
    word_of hm1 (r := 0) (o := 8104) (sz := 8208) rfl (by decide) (s := .lit 0) rfl (by decide)
  have n0 : nextEnv st1.data 0 = UInt64.ofBitVec (loc m0 88) := nextEnv_of x7 w4368
  have n1 : nextEnv st1.data 1 = UInt64.ofBitVec (loc m0 96) := nextEnv_of x7 w4376
  have n2 : nextEnv st1.data 2 = level.fold.toUInt64 := nextEnv_of x7 w4384
  have n3 : nextEnv st1.data 3 = UInt64.ofBitVec (loc m0 8096) := nextEnv_of x7 w4392
  have n4 : nextEnv st1.data 4 = UInt64.ofBitVec (loc m0 688) := nextEnv_of x7 w4400
  have n5 : nextEnv st1.data 5 = qs.size.toUInt64 := nextEnv_of x7 w4408
  have hrw1 : RowsAt st1.data.dmem (loc m0 8048) a (mA m0) rws :=
    Levels.rowsAt_move hI.rows (fun i hi u hu ↦ by
      rw [loc_off] at hu ⊢
      exact keepB hm1 hwf (o := 8048 + 8 * i) (n := 8)
        (missAt_mono (o := 8048) (n := 48) (by decide) (by omega) (by omega))
        (by omega) (NativeRustcVm.length_wordBytes _) hu)
      (sameAwayFrame h hs1 (decIn h)) (sameAwayFrame h hs1 hmw)
  -- What the block kept.
  have hF1 := Facts.block hm1 hwf (by decide) (by decide) hW19 hI.facts
  have hp1 : NativeRustcVm.EWsAt st1.data.dmem (loc m0 688) (powers lam qs.size).toList :=
    keepB hm1 hwf (o := 688) (n := 16 * qs.size) (missAt_mono (o := 688) (n := 3680) (by decide)
      le_rfl (by omega)) (by omega)
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, powers_size']) hI.pw
  have hts1 := tsB h (hm1.kept hwf) hs1 hI.ts
  have hqb1 := qbuf_keep h hs1 (fun q hq ↦ by have := frame_nat h hq; have := g.pS; omega)
    hI.qbuf
  have e8 : qA m0 + 8#64 = pA m0 + BitVec.ofNat 64 61360 := by
    show (pA m0 + BitVec.ofNat 64 61352) + 8#64 = _
    rw [BitVec.add_assoc]
    rfl
  have hqs1 : NativeRustcVm.WordsAt st1.data.dmem (pA m0 + BitVec.ofNat 64 61360) qs.toList := by
    rw [← e8]; exact hqb1.2.2
  have hqb : 61360 + 8 * qs.size ≤ whirBytes := by unfold whirBytes; omega
  have hpos := whirIn_sub (pIn h) (o := 61360) (k := 8 * qs.size) hqb
  have hrb : 61160 + roundBytes * rounds.size ≤ whirBytes := by
    unfold whirBytes roundBytes; omega
  have hle : 8208 + eachRowNextStack ≤ nextLevelStack := by decide
  refine ncall c hf1 (N' := eachRowNextStack) (o := 8096) (n := 16) hle (by decide)
    (her a (mA m0) rws)
    hpc1 ?_ (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun q hq' ↦ ?_, hq.2.2.2⟩)
    fun m2 hf2 hq hs2 hcs2 ↦ ?_
  · show EachRowNextPre a (mA m0) rws st1.data
    simp only [EachRowNextPre, EachRowIn, n0, n1, n2, n3, n4, n5, x1, x2, x3, x4, x5, x6, x7, ef,
      eq, tob]
    refine ⟨⟨c.stackOk hf1 hle, hrw1, locIn h hf1 hle (by decide), whirIn' h hf1 hle (decIn h),
      whirIn' h hf1 hle hmw, whirIn' h hf1 hle hpos, hmu30, hrl,
      whirIn' h hf1 hle (whirIn_sub (pIn h) (o := 61160) (k := roundBytes * rounds.size) hrb)⟩,
      locIn h hf1 hle (by decide), locIn h hf1 hle (by decide), ?_, by unfold laneCap; omega,
      locSlice h hf1 hle (by rw [ef]; omega), locSlice h hf1 hle (by rw [eq]; omega),
      locIn h hf1 hle (by decide),
      NativeRustcVm.ewAt_iff.mpr ⟨w8096, by rw [loc_add]; exact w8104⟩,
      apart_ll h (by decide) (by decide) (by decide),
      apart_ll h (by decide) (by decide) (by decide),
      apart_ll h (by decide) (by decide) (by decide), apart_lx h (decIn h).2 (by decide),
      apart_lp h (j := 63200) (by decide) (by decide) (by decide),
      apart_lp h (by decide) (by omega) (by decide),
      apart_lp h (by decide) (by unfold roundBytes; omega) (by decide),
      apart_ll h (by decide) (by omega) (by omega), apart_ll h (by decide) (by omega) (by omega)⟩
    exact NativeRustcVm.wordOf_of_wordAt (hF1.get (List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_self))
  · rcases hq' with ⟨r, hr, hq'⟩ | hq'
    · rw [List.mem_singleton] at hr
      subst hr
      have hq'' : InRange (nextEnv st1.data 3).toBitVec 16 q := hq'
      rw [n3] at hq''
      exact .inr (.inl hq'')
    · exact .inl hq'
  -- After `each_row`.
  obtain ⟨hx0, hbt, hso2, hsv2⟩ := hq
  have eR : (eachRowArgs st1.data).2 = rounds := by
    show (roundsOf st1.data.dmem st1.data.regs.X5.toBitVec st1.data.regs.X6.toNat).toArray = _
    have e61160 : pA m0 + BitVec.ofNat 64 61160 = off (off (pA m0) roundsOff) 8 := by
      show _ = pA m0 + BitVec.ofNat 64 61152 + BitVec.ofNat 64 8
      rw [BitVec.add_assoc]
      rfl
    rw [x5, x6, e61160, ← Array.length_toList,
      roundsOf_of_roundsAt (whir_keep h hf1).2.2.2, Array.toArray_toList]
  have eQ : (eachRowArgs st1.data).1 = qs := by
    show (NativeRustcVm.wordsOf st1.data.dmem st1.data.regs.X1.toBitVec
      st1.data.regs.X2.toNat).toArray = _
    rw [x1, x2, eq, ← Array.length_toList, NativeRustcVm.wordsOf_of_wordsAt hqs1,
      Array.toArray_toList]
  have eX : slice st1.data (nextEnv st1.data 1) (nextEnv st1.data 2) = xs := by
    show (NativeRustcVm.ewsOf st1.data.dmem (nextEnv st1.data 1).toBitVec
      (nextEnv st1.data 2).toNat).toArray = _
    have hx1 : NativeRustcVm.EWsAt st1.data.dmem (loc m0 96) xs.toList :=
      hF1.get (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
        List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
        List.mem_cons_self)
    have := NativeRustcVm.ewsOf_of_ewsAt hx1
    rw [Array.length_toList, hI.size] at this
    rw [n1, n2, tob, ef, this, Array.toArray_toList]
  have eP : slice st1.data (nextEnv st1.data 4) (nextEnv st1.data 5) = powers lam qs.size := by
    show (NativeRustcVm.ewsOf st1.data.dmem (nextEnv st1.data 4).toBitVec
      (nextEnv st1.data 5).toNat).toArray = _
    have := NativeRustcVm.ewsOf_of_ewsAt hp1
    rw [Array.length_toList, powers_size'] at this
    rw [n4, n5, tob, eq, this, Array.toArray_toList]
  rw [show (eachRowArgs st1.data).1.mapM rws.leaf = qs.mapM rws.leaf from congrArg
    (·.mapM rws.leaf) eQ] at hx0
  simp only [n3, tob, x0, x4, eR, eQ, eX, eP] at hbt
  have hF2 := Facts.call c hf1 hle (by decide) hs2 hW19 (by decide) (by omega) hF1
  have hp2 := keepC c hf1 hle (o' := 8096) (n' := 16) (by decide) hs2
    (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, powers_size']; omega)
    (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, powers_size']; omega) hp1
  have hR2 : ∀ q, (NativeRustcVm.InAny [⟨(nextEnv st1.data 3).toBitVec, 16⟩] q ∨
      InRange (stackBelow st1.data eachRowNextStack) eachRowNextStack q) →
      (m0.regs.SP.toNat - 11952 ≤ q.toNat ∧ q.toNat < m0.regs.SP.toNat) := fun q hq ↦ by
    rcases hq with ⟨r, hr, hq⟩ | hq
    · rw [List.mem_singleton] at hr
      subst hr
      have hq' : InRange (nextEnv st1.data 3).toBitVec 16 q := hq
      rw [n3, tob] at hq'
      have := loc_nat h (by decide) hq'
      have := g.hN
      omega
    · have := stack_nat h hf1 hle hq
      have := g.hN
      omega
  have hts2 := ts_keep h hsv2.2.2 hso2 (fun q hq ↦ by
    have := hR2 q hq; have := g.tS; have := g.aS; have := g.hN; omega) hts1
  have hqb2 := qbuf_keep h hso2 (fun q hq ↦ by
    have := hR2 q hq; have := g.pS; have := g.hN; omega) hqb1
  -- `None` rejects in the model and in the machine; `Some` carries the batched value.
  refine chk13 hp h b24_in (st := ⟨m2, Host.addrOf (k + b24Offset)⟩) hf2 rfl
    hx0 (fun hno ↦ ?_) (fun _ h ↦ h) fun hyes st' hpc' hf' hd' hr' ↦ ?_
  · rw [hrun]
    cases he : qs.mapM rws.leaf with
    | none => unfold tail9; rw [he]; rfl
    | some words => simp [he] at hno
  cases he : qs.mapM rws.leaf with
  | none => simp [he] at hyes
  | some words =>
    have k2 : ∀ r, calleeSaved r = true → st'.data.regs.getXReg r = st1.data.regs.getXReg r :=
      fun r hc ↦ (hr' r).trans (hcs2 r hc)
    refine cont st' _ (hpc'.trans (congrArg Host.addrOf (by
      simpa only [Nat.add_assoc, b24_length, b24Length] using congrArg (k + ·) b24_next)))
      ⟨hf', (k2 .X19 rfl).trans x19, (k2 .X23 rfl).trans x23, ?_, ?_,
      (k2 .X26 rfl).trans ((e1 .X26 (by simp)).trans hI.x26),
      (k2 .X27 rfl).trans ((e1 .X27 (by simp)).trans hI.x27), ?_,
      by rw [hd']; exact hF2, by rw [hd']; exact hp2, by rw [hd']; exact hbt words he, hI.size, hI.osize,
      hI.qsz, by rw [hd']; exact hqb2, by rw [hd']; exact hts2⟩ ?_
    · rw [show st'.data.regs.X22 = st1.data.regs.X22 from k2 .X22 rfl]; exact x22
    · rw [show st'.data.regs.X24 = st.data.regs.X24 from (k2 .X24 rfl).trans (e1 .X24 (by simp))]
      exact hI.x24
    · rw [show st'.data.regs.X29 = st.data.regs.X29 from (k2 .X29 rfl).trans (e1 .X29 (by simp))]
      exact hI.x29
    · rw [hrun]; unfold tail9; rw [he]; rfl

/-- **The rows copied and batched**, to `b25` if every query has a leaf. -/
theorem rows (hp : Placed code k) (h : NextLevelPre a s level w rounds m0)
    (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (her : ∀ a q rows, Spec (Labels.label NativeRustcVmArm.Vm.EachRowOfNextLevel.entryLabel)
      (EachRowNextPre a q rows) (EachRowNextPost rows))
    {st : MachineState} {xs ood : Array EW} {v lam : EW} {qs : Array UInt64}
    {rws : RowsW} {s9 : TState}
    (hpc : st.pc = Host.addrOf (k + b22Offset)) (hI : H22 a level m0 xs ood v lam qs rws s9 4368 st.data)
    (hrun : runN level w rounds m0 s =
      tail9 m0.regs.X1.toNat m0.regs.X5.toNat w rounds xs ood v qs lam rws s9)
    (cont : ∀ (st' : MachineState) (bt : EW), st'.pc = Host.addrOf (k + b25Offset) →
      H25 a level m0 xs ood v lam qs bt s9 st'.data →
      runN level w rounds m0 s =
        some (glueLevel w lam m0.regs.X5.toNat ood v qs (powers lam qs.size) bt, s9) →
      Eventually (step1 Host.exe) (Goal a s level w rounds m0) st') :
    Eventually (step1 Host.exe) (Goal a s level w rounds m0) st := by
  have c := ctx h
  have g := geo h
  have hf := hI.fr
  have hwf := wfF h hf
  have hm : Match (envF m0 st.data) fS st.data := mF h hf
  refine blk hp h b22_in_code (by simp [b22]) run_b22 hwf hm (by decide) rfl hf hpc
    fun st1 hm1 hpc1 hf1 _ ↦ ?_
  simp only [PcOk] at hpc1
  rw [show k + b22Offset + b22.length = k + b23Offset from by rw [Nat.add_assoc, b22_next]] at hpc1
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf rfl
  have x0 : st1.data.regs.X0.toBitVec = loc m0 8048 := reg_val hm1 (r := .X0) (v := .ptr 0 8048) rfl
  have x1 : st1.data.regs.X1.toBitVec = loc m0 4368 := reg_val hm1 (r := .X1) (v := .ptr 0 4368) rfl
  have x2 : st1.data.regs.X2.toNat = 48 := by
    rw [← UInt64.toNat_toBitVec]
    change (st1.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [reg_val hm1 (r := .X2) (v := .lit 48) rfl]
    rfl
  have hle0 : 8208 + 0 ≤ nextLevelStack := by decide
  refine ncall c hf1 (N' := 0) (o := 8048) (n := 48) hle0 (by decide) hmc hpc1 ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ by
      rw [x0, x2] at hq'; exact .inr (.inl hq'), hq.2.2.2⟩)
    fun m2 hf2 hq hs2 hcs2 ↦ ?_
  · change Mapped _ st1.data.regs.X0.toBitVec st1.data.regs.X2.toNat ∧
      Mapped _ st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat ∧
      NoWrap st1.data.regs.X0.toBitVec st1.data.regs.X2.toNat ∧
      NoWrap st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat ∧
      Apart st1.data.regs.X0.toBitVec st1.data.regs.X2.toNat st1.data.regs.X1.toBitVec
        st1.data.regs.X2.toNat
    rw [x0, x1, x2]
    have dst := (locIn h hf1 hle0 (o := 8048) (n := 48) (by decide)).1
    have src := (locIn h hf1 hle0 (o := 4368) (n := 48) (by decide)).1
    exact ⟨dst.1, src.1, dst.2, src.2, apart_ll h (by decide) (by decide) (by decide)⟩
  obtain ⟨-, hcp, hch, hsv⟩ := hq
  have hbytes : NativeRustcVm.BytesAt m2.dmem (loc m0 8048)
      (bytesOf st.data.dmem (loc m0 4368) 48) := by
    change NativeRustcVm.BytesAt m2.dmem st1.data.regs.X0.toBitVec
      (bytesOf st1.data.dmem st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat) at hcp
    rwa [x0, x1, x2, hd1] at hcp
  have hsf : SameOutside st.data.dmem m2.dmem (InRange (base m0 8208) 8208) := by
    rw [← hd1]
    refine NativeRustcVm.SameOutside.mono hch fun q hq ↦ ?_
    rw [x0, x2] at hq
    exact NativeRustcVm.InRange.of_sub hq (frNoWrap h) (by decide)
  have hmw : WhirIn m0 (mA m0) (8 * queryCap) nextLevelStack :=
    whirIn_sub (pIn h) (o := 63200) (by decide)
  have hrows2 : RowsAt m2.dmem (loc m0 8048) a (mA m0) rws :=
    Levels.rowsAt_move hI.rows (fun i hi _ hu ↦ Levels.copy_bytes hbytes hu (by
      rw [NativeRustcVm.length_wordBytes]; omega))
      (sameAwayFrame h hsf (decIn h)) (sameAwayFrame h hsf hmw)
  have hts2 := ts_keep h (hd1 ▸ hsv.2.2) hsf (fun q hq ↦ by
    have := frame_nat h hq; have := g.tS; have := g.aS; have := g.hN; omega) hI.ts
  have hqb2 := qbuf_keep h hsf (fun q hq ↦ by
    have := frame_nat h hq; have := g.pS; omega) hI.qbuf
  have hW19 := within19 (m0 := m0) (xs := xs) (ood := ood) (v := v) (lam := lam) (n := qs.size)
    (by rw [hI.size]; exact h.2.2.2.2.2.2.1)
    (by rw [hI.osize]; exact h.2.2.2.2.2.2.2.2.2.2.2.1)
  have hF2 := Facts.call c hf1 hle0 (by decide) hs2 hW19 (by decide) (by omega)
    (by rw [hd1]; exact hI.facts)
  have hqn : qs.size ≤ 230 := hI.qsz
  have hpw2 := keepC c hf1 hle0 (o' := 8048) (n' := 48) (by decide) hs2
    (o := 688) (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, powers_size']; omega)
    (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, powers_size']; omega)
    (show NativeRustcVm.EWsAt st1.data.dmem (loc m0 688) (powers lam qs.size).toList from
      hd1.symm ▸ hI.pw)
  have e1 := sameRegs_ok hm hm1 (rs := [.X19, .X21, .X22, .X24, .X25, .X26, .X20, .X27, .X28, .X29])
    (by decide)
  have e2 : ∀ r, calleeSaved r = true → r ∈ [XReg.X19, .X21, .X22, .X24, .X25, .X26, .X20, .X27, .X28, .X29] →
      m2.regs.getXReg r = st.data.regs.getXReg r := fun r hc hr ↦ (hcs2 r hc).trans (e1 r hr)
  refine each hp h her rfl ⟨hf2, (e2 .X19 rfl (by simp)).trans hI.x19,
    (e2 .X21 rfl (by simp)).trans hI.x21, (e2 .X22 rfl (by simp)).trans hI.x22, ?_, ?_,
    (e2 .X26 rfl (by simp)).trans hI.x26, (e2 .X20 rfl (by simp)).trans hI.x20,
    (e2 .X27 rfl (by simp)).trans hI.x27, ?_, ?_, hF2, hpw2, hrows2, hI.size, hI.osize, hI.qsz,
    hqb2, hts2⟩ hrun cont
  · rw [show m2.regs.X24 = st.data.regs.X24 from e2 .X24 rfl (by simp)]; exact hI.x24
  · rw [show m2.regs.X25 = st.data.regs.X25 from e2 .X25 rfl (by simp)]; exact hI.x25
  · rw [show m2.regs.X28 = st.data.regs.X28 from e2 .X28 rfl (by simp)]; exact hI.x28
  · rw [show m2.regs.X29 = st.data.regs.X29 from e2 .X29 rfl (by simp)]; exact hI.x29

end

end

end NativeRustcVmArm.Whir.NextLevel
