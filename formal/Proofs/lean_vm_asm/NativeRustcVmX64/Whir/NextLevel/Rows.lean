module

public import NativeRustcVmX64.Whir.NextLevel.Steps
public import NativeRustcVm.Arrays.ReadLemmas
public import NativeRustcVmX64.Sumcheck.Common

/-! `next_level` moves the authenticated rows, then folds exactly the suffix of αs
starting at the first stack argument. The closure updates only its cubic batch and power. -/

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Transcript NativeRustcVmX64.Whir NativeRustcVmX64.Vm.NextLevel LeanVM.Parameters
open NativeRustcVmX64.Sumcheck (WordW wordAt_written ewAt_written)
open NativeRustcVm (WordAt EWAt EWsAt WordsAt wordOf_of_wordAt
  wordsOf_of_wordsAt ewsOf_of_ewsAt ewOf_of_ewAt)
open NativeRustcVm.Layout (Same)

set_option linter.concreteInstances false

private abbrev alphaOff (m : MachineData) := 32 + 24 * start m
private abbrev queryDataOff (w : WhirStateW) := gluedOff + 8 + gluedBytes * w.glued.size + 768
private abbrev localBatch (m : MachineData) (q : BitVec 64) :=
  InRange (atF m 64) 24 q ∨ InRange (atF m 112) 24 q

section
variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m d d' : MachineData}

private theorem keepLocal (c : PrefixInput a s level w m) {env : Env} {S : SState}
    (hwf : env.WF) (hm : Match env S d') (hmem : env.mem0 = d.dmem)
    (hbase : env.regions[0]? = some (prefixFrame m, 288)) {o n : Nat} (hon : o + n ≤ 288)
    (hmiss : ∀ wr ∈ S.mem, wr.r = 0 ∧ wr.off + wr.n ≤ 288 ∧
      (wr.off + wr.n ≤ o ∨ o + n ≤ wr.off)) : Same d.dmem d'.dmem (atF m o) n := by
  intro i hi
  change d'.dmem.get? (off (atF m o) i) = d.dmem.get? (off (atF m o) i)
  rw [← hmem, off_off]
  apply hm.get?_mem0 hwf
  intro hW
  obtain ⟨wr, hr, b, sz, hb, j, hj, hj', eq⟩ := written_off hwf hW
  obtain ⟨h0, hn, hsep⟩ := hmiss wr hr
  rw [h0, hbase] at hb
  obtain ⟨rfl, rfl⟩ := Option.some.inj hb
  have he : (atF m (o + i)).toNat = (atF m j).toNat := congrArg BitVec.toNat eq
  rw [c.frameOff (by omega), c.frameOff (by omega)] at he
  omega

omit [Host] in
private theorem keepAway {b : BitVec 64} {n : Nat}
    (hs : SameOutside d.dmem d'.dmem (InRange (prefixFrame m) 256))
    (hn : NativeRustcVm.NoWrap b n) (ha : NativeRustcVm.Apart b n (prefixFrame m) 264)
    (hf : NativeRustcVm.NoWrap (prefixFrame m) 264) : Same d.dmem d'.dmem b n :=
  Same.of_sameOutside hs fun i hi hq ↦ not_inRange_of_apart ha hn hf
    (inRange_off_self hi (by unfold NativeRustcVm.NoWrap at hn; omega)) (inRange_mono hq (by native_decide))

private theorem localIn (c : PrefixInput a s level w m) (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = prefixFrame m) {o n : Nat} (ho : 8 ≤ o) (hn : o + n ≤ 256) :
    WhirIn d (atF m o) n eachRowNextStack := by
  have h := c.tailCtx.localOk hk hsp (by decide : 256 + eachRowNextStack ≤ nextLevelStack) ho hn
  exact ⟨⟨h.1, h.2.1⟩, h.2.2.2.2.1⟩

private theorem localApart (c : PrefixInput a s level w m) {o n p l : Nat}
    (ho : o < 288) (hp : p < 288) (h : o + n ≤ p ∨ p + l ≤ o) :
    NativeRustcVm.Apart (atF m o) n (atF m p) l := by
  unfold NativeRustcVm.Apart
  rw [c.frameOff ho, c.frameOff hp]
  omega

private theorem localApartExt (c : PrefixInput a s level w m) {p : BitVec 64} {n o k : Nat}
    (ha : NativeRustcVm.Apart p n (prefixFrame m) 264) (ho : o < 288) (hok : o + k ≤ 264) :
    NativeRustcVm.Apart (atF m o) k p n := by
  unfold NativeRustcVm.Apart at ha ⊢
  rw [c.frameOff ho]
  omega

omit [Host] in
private theorem suffixAt {alphas : Array EW} (h : WhirAt d.dmem (workPtr m) w)
    (he : alphas = w.alphas.extract (start m) w.alphas.size) :
    EWsAt d.dmem (off (workPtr m) (alphaOff m)) alphas.toList := by
  have hl := List.length_drop (i := start m) (l := w.alphas.toList)
  have he' : alphas.toList = w.alphas.toList.drop (start m) := by
    rw [he, Array.toList_extract, List.extract, ← Array.length_toList, ← hl, List.take_length]
  rw [he']
  have hb : EWsAt d.dmem (off (off (workPtr m) 24) 8) w.alphas.toList := h.alphas.2.2
  rw [off_off] at hb
  rw [show off (workPtr m) (alphaOff m) = off (off (workPtr m) 32) (24 * start m) from
    (off_off ..).symm]
  exact NativeRustcVm.EWsAt.drop hb (start m)

end

public section
variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s t : TState} {level : Whir.Level} {w : WhirStateW}
  {alphas ood : Array EW} {qs : Array UInt64} {v lam : EW} {rws : RowsW}
  {m : MachineData} {st : MachineState}

set_option maxHeartbeats 1500000 in
/-- Copy the authenticated rows and call `each_row` with the exact query and α slices. -/
theorem rows (hp : Placed code k) (c : PrefixInput a s level w m)
    (her : ∀ a q rws, Spec (Labels.label NativeRustcVmX64.Vm.EachRowOfNextLevel.entryLabel)
      (EachRowNextPre a q rws) (EachRowNextPost rws))
    (hstart : start m + level.fold = w.alphas.size)
    (halphas : alphas = w.alphas.extract (start m) w.alphas.size) (hfold : level.fold ≤ roundCap)
    (pc : st.pc = Host.addrOf (k + b14Offset)) (h : Opened a m w ood v qs lam t rws st.data)
    (hmodel : prefixRun m s level w alphas = (qs.mapM rws.leaf).map (fun words ↦
      (glueLevel w lam ood v qs (batchedOf (reg m .rsi).toNat alphas words lam), t)))
    (cont : ∀ st' bt, st'.pc = Host.addrOf (k + b17Offset) → Batched a m w ood v qs lam bt t st'.data →
      prefixRun m s level w alphas = some (glueLevel w lam ood v qs bt, t) →
      Eventually (step1 Host.exe) (PrefixGoal a s level w alphas m) st') :
    Eventually (step1 Host.exe) (PrefixGoal a s level w alphas m) st := by
  have ctx := c.tailCtx
  have hk := h.body.fr.kept
  have hle : 256 + eachRowNextStack ≤ nextLevelStack := by native_decide
  have haCap : w.alphas.size ≤ 30 := by simpa [stackCap] using h.staged.work.alphas.1
  have hqCap : qs.size ≤ queryCap := by simpa using h.staged.queries.1
  have hnQ : (BitVec.ofNat 64 qs.size).toNat = qs.size := by
    change qs.size ≤ 226 at hqCap
    rw [BitVec.toNat_ofNat]; omega
  have hnF : (BitVec.ofNat 64 level.fold).toNat = level.fold := by rw [BitVec.toNat_ofNat]; omega
  have haSize : alphas.size = level.fold := by
    rw [halphas, Array.size_extract, Nat.min_self]; omega
  have hqAddr : queriesPtr m w = off (workPtr m) (queryDataOff w) := by
    simp only [queriesPtr, queryRegion, pendingAddr, off_off, queryDataOff]
  have hqEnd : queryDataOff w + 8 * qs.size ≤ whirBytes := by
    have he := c.pendingEnd
    change 760 + 2576 * w.glued.size + 2576 ≤ 15456 at he
    change qs.size ≤ 226 at hqCap
    change 760 + 2576 * w.glued.size + 768 + 8 * qs.size ≤ 35344
    omega
  have haEnd : alphaOff m + 24 * level.fold ≤ whirBytes := by
    change 32 + 24 * start m + 24 * level.fold ≤ 35344; omega
  have hmEnd : merkleOff + 8 * queryCap ≤ whirBytes := by native_decide
  have haApart := apart_frame ctx.tok.2.1 ctx.hN ctx.hF
  have hpApart := apart_frame c.workOut.2.2.2.2.1 ctx.hN ctx.hF
  let e14 := envNL m st.data [(workPtr m, 32)] 0
  have wf14 : e14.WF := by simpa only [off_zero] using c.wfWork (o := 0) hk (n := 32) (by native_decide) (by native_decide)
  have mat14 : Match e14 t14 st.data :=
    match_ofMachine (known := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]) ⟨rfl, rfl, trivial⟩
      ⟨Frame.rsp_evalA h.body.fr, by
        change reg st.data .r14 = workPtr m + 0#64
        rw [h.workReg, BitVec.add_zero], trivial⟩ trivial trivial trivial
  have loadStart : e14.load 0 264 8 = stackArg m 0 := by
    have hs := c.tailArg (i := 0) (by native_decide) h.body.same
    simpa only [UInt64.toBitVec_ofBitVec] using load_of_wordAt (env := e14) (r := 0) (o := 264) hs
  have loadLen : e14.load 1 24 8 = BitVec.ofNat 64 w.alphas.size := by
    have hw := h.staged.work.alphas.2.1
    have hh := load_of_wordAt (env := e14) (r := 1) (o := 24) hw
    rw [hh, Array.length_toList]; rfl
  have lenCmp : (SBool.cmp .ult .W64 (.load 1 24 8) (.lit 31)).eval e14 = true := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, loadLen, bv_ult_toNat, BitVec.toNat_ofNat]
    exact decide_eq_true (by omega)
  have lenSub : BitVec.ofNat 64 w.alphas.size - stackArg m 0 = BitVec.ofNat 64 level.fold := by
    have e : BitVec.ofNat 64 w.alphas.size = stackArg m 0 + BitVec.ofNat 64 level.fold := by
      rw [← hstart, BitVec.ofNat_add, start, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [e]; bv_omega
  refine exec_at (infix_of b14_in_code (by native_decide) hp) run_b14 wf14 nofun pc mat14 fun st1 mat1 pc1 ↦ ?_
  simp only [PcOk, Nat.add_assoc, b14_next] at pc1
  have pc15 : st1.pc = Host.addrOf (k + b15Offset) := by
    have htest : (SBool.cmp .ult .W64 (Sym.ite (.cmp .ult .W64 (.load 1 24 8) (.lit 31))
        (.load 1 24 8) (.lit 0)) (.load 0 264 8)).eval e14 = false := by
      have hlt : decide (w.alphas.size % 2^64 < 31) = true := decide_eq_true (by omega)
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, loadLen, loadStart, bv_ult_toNat,
        BitVec.toNat_ofNat, hlt, ite_true]
      exact decide_eq_false (by change ¬ (w.alphas.size % 2^64 < start m); omega)
    simpa only [htest, Bool.false_eq_true, ite_false] using pc1
  have fr1 := Frame.of_blockA h.body.fr wf14 mat1 (o' := 8) (by native_decide) nlSlots
  have wr14 : ∀ wr ∈ (after b14 t14).mem, wr.r = 0 ∧ wr.off + wr.n ≤ 256 := by native_decide
  have so14 : SameOutside st.data.dmem st1.data.dmem (InRange (prefixFrame m) 256) :=
    sameOutside_low wf14 mat1 (r := 0) rfl (by native_decide) (after_eq run_b14 ▸ wr14)
  have body1 : TailBody m st1.data := ⟨fr1, fun p hp' ↦ by
    rw [so14 p fun hq ↦ hp' (.inr (ctx.frame_stack hq))]; exact h.body.same p hp'⟩
  have keep14 {o n : Nat} (ho : o + n ≤ 288) (hm : ∀ wr ∈ (after b14 t14).mem,
      wr.r = 0 ∧ wr.off + wr.n ≤ 288 ∧ (wr.off + wr.n ≤ o ∨ o + n ≤ wr.off)) :=
    keepLocal c wf14 mat1 rfl rfl ho (after_eq run_b14 ▸ hm)
  have w14 := keepAway so14 c.workOut.2.1 hpApart ctx.fnw
  have a14 := keepAway so14 ctx.fp.2.1.2 haApart ctx.fnw
  have hwk14 : Same st.data.dmem st1.data.dmem (workPtr m) merkleOff := by
    simpa only [off_zero, Nat.zero_add] using w14.sub (o := 0) (k := merkleOff) (by native_decide)
  have staged1 := h.staged.keep c hwk14
    (keep14 (o := 88) (n := 24) (by native_decide) (by native_decide))
    (keep14 (o := 184) (n := 24) (by native_decide) (by native_decide))
  have ts1 := ctx.ts_frame (mat1.kept wf14) (by native_decide) so14 h.ts
  have rws1 : RowsAt st1.data.dmem (atF m 136) a (merklePtr m) rws := by
    refine rowsAt_move h.rows (fun i hi u hu ↦ ?_) a14 (w14.sub hmEnd)
    have hw : WordW 0 (136 + 8 * i) (.load 0 (16 + 8 * i) 8) (after b14 t14) := by
      have all : ∀ j : Fin 6, WordW 0 (136 + 8 * j.val) (.load 0 (16 + 8 * j.val) 8) (after b14 t14) := by native_decide
      exact all ⟨i, hi⟩
    rw [off_off] at hu ⊢
    exact wordAt_written mat1 (r := 0) (o := 136 + 8 * i) (v := .load 0 (16 + 8 * i) 8)
      rfl (by omega : 136 + 8 * i + 8 ≤ 288) (after_eq run_b14 ▸ hw)
      (load_of_wordAt (env := e14) (r := 0) (o := 16 + 8 * i) hu)
  have r14 (r : Reg64) (hr : (after b14 t14).reg r = some (.reg r)) : reg st1.data r = reg st.data r :=
    mat1.regs _ _ (after_eq run_b14 ▸ hr)
  have rax1 : reg st1.data .rax = stackArg m 0 := (mat1.regs .rax (.load 0 264 8) rfl).trans loadStart
  have rcx1 : reg st1.data .rcx = BitVec.ofNat 64 w.alphas.size := (mat1.regs .rcx (.load 1 24 8) rfl).trans loadLen
  have rr141 : reg st1.data .r14 = workPtr m := by
    have hr := mat1.regs .r14 (.ptr 1 0) rfl
    change reg st1.data .r14 = workPtr m + 0#64 at hr
    simpa only [BitVec.add_zero] using hr
  have r91 : reg st1.data .r9 = BitVec.ofNat 64 level.fold := by
    trans (Sym.bin .sub .W64 (.ite (.cmp .ult .W64 (.load 1 24 8) (.lit 31))
      (.load 1 24 8) (.lit 0)) (.load 0 264 8)).eval e14
    · exact mat1.regs .r9 _ rfl
    · simp only [Sym.eval, lenCmp, loadLen, loadStart, ite_true, BinOp.apply, low_W64]
      exact lenSub
  let e15 := envNL m st1.data [] (Host.addrOf (k + b16Offset)).toBitVec
  have wf15 : e15.WF := c.wf fr1.kept
  refine exec_at (infix_of b15_in_code (by native_decide) hp) run_b15 wf15 (fun _ _ ↦ rfl) pc15
    (tailMatch body1) fun st2 mat2 pc2 ↦ ?_
  simp only [PcOk, Nat.add_assoc, b15_next] at pc2
  have fr2 := Frame.of_blockA fr1 wf15 mat2 (o' := 0) (by native_decide) nlSlots
  have hsp2 : rspOf st2.data = prefixFrame m := by rw [fr2.sp, off_zero]
  have wr15 : ∀ wr ∈ (after b15 body).mem, wr.r = 0 ∧ wr.off + wr.n ≤ 256 := by native_decide
  have so15 : SameOutside st1.data.dmem st2.data.dmem (InRange (prefixFrame m) 256) :=
    sameOutside_low wf15 mat2 (r := 0) rfl (by native_decide) (after_eq run_b15 ▸ wr15)
  have same2 : tailSame m st2.data := fun p hp' ↦ by
    rw [so15 p fun hq ↦ hp' (.inr (ctx.frame_stack hq))]; exact body1.same p hp'
  have keep15 {o n : Nat} (ho : o + n ≤ 288) (hm : ∀ wr ∈ (after b15 body).mem,
      wr.r = 0 ∧ wr.off + wr.n ≤ 288 ∧ (wr.off + wr.n ≤ o ∨ o + n ≤ wr.off)) :=
    keepLocal c wf15 mat2 rfl rfl ho (after_eq run_b15 ▸ hm)
  have w15 := keepAway so15 c.workOut.2.1 hpApart ctx.fnw
  have a15 := keepAway so15 ctx.fp.2.1.2 haApart ctx.fnw
  have hwk15 : Same st1.data.dmem st2.data.dmem (workPtr m) merkleOff := by
    simpa only [off_zero, Nat.zero_add] using w15.sub (o := 0) (k := merkleOff) (by native_decide)
  have staged2 := staged1.keep c hwk15 (keep15 (o := 88) (n := 24) (by native_decide) (by native_decide))
    (keep15 (o := 184) (n := 24) (by native_decide) (by native_decide))
  have ts2 := ctx.ts_frame (mat2.kept wf15) (by native_decide) so15 ts1
  have rs2 : RowsAt st2.data.dmem (atF m 136) a (merklePtr m) rws := by
    refine rowsAt_move rws1 (fun i hi u hu ↦ ?_) a15 (w15.sub hmEnd)
    rw [off_off] at hu ⊢
    have hs := keep15 (o := 136) (n := 48) (by native_decide) (by native_decide)
    have hsub := hs.sub (o := 8 * i) (k := 8) (by omega)
    rw [off_add] at hsub
    exact NativeRustcVm.Layout.WordAt.of_same hu hsub le_rfl
  have rdi : reg st2.data .rdi = reg m .rsi := (mat2.regs .rdi (.reg .rbx) rfl).trans ((r14 .rbx rfl).trans h.index)
  have rsi : reg st2.data .rsi = queriesPtr m w := (mat2.regs .rsi (.reg .rbp) rfl).trans ((r14 .rbp rfl).trans h.queriesReg)
  have rdx : (reg st2.data .rdx).toNat = qs.size := by
    exact (congrArg BitVec.toNat ((mat2.regs .rdx (.reg .r13) rfl).trans
      ((r14 .r13 rfl).trans h.queryCount))).trans hnQ
  have rcx : reg st2.data .rcx = atF m 136 := mat2.regs .rcx (.ptr 0 136) rfl
  have r9 : (reg st2.data .r9).toNat = level.fold := by
    exact (congrArg BitVec.toNat ((mat2.regs .r9 (.reg .r9) rfl).trans r91)).trans hnF
  have r8 : reg st2.data .r8 = off (workPtr m) (alphaOff m) := by
    trans (Sym.bin .add .W64 (.ite (.cmp .ult .W64 (.reg .rcx) (.lit 31))
      (.bin .add .W64 (.reg .r14) (.lit 32)) (.lit 8))
      (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))).eval e15
    · exact mat2.regs .r8 _ rfl
    · have hlt : decide (w.alphas.size % 2^64 < 31) = true := decide_eq_true (by omega)
      have er (r : Reg64) : e15.regs r = reg st1.data r := rfl
      simp only [Sym.eval, er, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
        rcx1, rr141, rax1, bv_ult_toNat, BitVec.toNat_ofNat, hlt, ite_true]
      change workPtr m + 32#64 + (stackArg m 0 + stackArg m 0 * 2#64) * 8#64 =
        off (workPtr m) (alphaOff m)
      unfold alphaOff start off
      simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
  have saveWork : reg st2.data .r14 = workPtr m := (mat2.regs .r14 (.reg .r14) rfl).trans rr141
  have hwrd {o : Nat} {x : Sym} (hw : WordW 0 o x (after b15 body)) (ho : o + 8 ≤ 288) :
      WordAt st2.data.dmem (atF m o) (UInt64.ofBitVec (x.eval e15)) :=
    wordAt_written mat2 rfl ho (after_eq run_b15 ▸ hw) (by simp)
  have arg : stackArg st2.data 0 = atF m 16 := by
    have hw := wordOf_of_wordAt (hwrd (o := 8) (x := .reg .r12) (by native_decide) (by native_decide))
    rw [stackArg, hsp2]
    change (NativeRustcVm.wordOf st2.data.dmem (atF m 8)).toBitVec = _
    rw [hw, UInt64.toBitVec_ofBitVec]
    exact (r14 .r12 rfl).trans h.envReg
  have env0 : rowEnv st2.data 0 = atF m 64 := by
    rw [rowEnv, arg, show 8 * 0 = 0 from rfl, off_zero,
      wordOf_of_wordAt (hwrd (o := 16) (x := .ptr 0 64) (by native_decide) (by native_decide))]
    rfl
  have env1 : rowEnv st2.data 1 = atF m 112 := by
    rw [rowEnv, arg, off_off,
      wordOf_of_wordAt (hwrd (o := 24) (x := .ptr 0 112) (by native_decide) (by native_decide))]
    rfl
  have env2 : rowEnv st2.data 2 = atF m 184 := by
    rw [rowEnv, arg, off_off,
      wordOf_of_wordAt (hwrd (o := 32) (x := .ptr 0 184) (by native_decide) (by native_decide))]
    rfl
  have zero : EWAt st2.data.dmem (atF m 64) 0 :=
    ewAt_written mat2 (r := 0) rfl (by decide : 64 + 24 ≤ 288)
      (v0 := .lit 0) (v1 := .lit 0) (v2 := .lit 0) (by native_decide) (by native_decide)
      (by native_decide) rfl rfl rfl
  have one : EWAt st2.data.dmem (atF m 112) 1 :=
    ewAt_written mat2 (r := 0) rfl (by decide : 112 + 24 ≤ 288)
      (v0 := .lit 1) (v1 := .lit 0) (v2 := .lit 0) (by native_decide) (by native_decide)
      (by native_decide) rfl rfl rfl
  have args2 : ArgsOk st2.data 1 := by
    have hi := c.region fr2.kept
    rw [ArgsOk, hsp2]
    refine ⟨?_, by have hn := hi.2; unfold NativeRustcVm.NoWrap at hn; omega⟩
    intro i hi'
    change (st2.data.dmem.get? (off (atF m 8) i)).isSome
    rw [off_off]
    exact hi.1 (8 + i) (by omega)
  have inLocal {o n : Nat} (ho : 8 ≤ o) (hn : o + n ≤ 256) := localIn c fr2.kept hsp2 ho hn
  have inA : WhirIn st2.data a.addr a.size eachRowNextStack :=
    ⟨⟨Mapped.keeps ctx.fp.2.1.1 fr2.kept, ctx.fp.2.1.2⟩,
      apart_callee ctx.tok.2.1 hsp2 ctx.hN hle⟩
  have inM := c.workIn fr2.kept hsp2 hle hmEnd
  have inQ := c.workIn fr2.kept hsp2 hle hqEnd
  have inAlpha := c.workIn fr2.kept hsp2 hle haEnd
  have callArgs : eachRowArgs st2.data = (qs, alphas) := by
    rw [eachRowArgs, rsi, rdx, r8]
    congr 1
    · unfold wordSlice
      have hh := wordsOf_of_wordsAt staged2.queries.2.2
      rw [Array.length_toList] at hh
      simp [hh]
    · unfold slice
      rw [r9, ← haSize]
      have hh := ewsOf_of_ewsAt (suffixAt staged2.work halphas)
      rw [Array.length_toList] at hh
      simp [hh]
  have auxArg : rspOf st2.data + 8#64 = atF m 8 := by rw [hsp2]
  have subApart {o n : Nat} (hn : o + n ≤ whirBytes) (ho : o < whirBytes) :
      NativeRustcVm.Apart (off (workPtr m) o) n (prefixFrame m) 264 := by
    change (workPtr m).toNat + whirBytes ≤ (prefixFrame m).toNat ∨
      (prefixFrame m).toNat + 264 ≤ (workPtr m).toNat at hpApart
    unfold NativeRustcVm.Apart
    rw [c.workOff ho]; omega
  have hAP : alphaOff m < whirBytes := by
    change 32 + 24 * start m < 35344; omega
  have hQP : queryDataOff w < whirBytes := by
    have he := c.pendingEnd
    change 760 + 2576 * w.glued.size + 2576 ≤ 15456 at he
    change 760 + 2576 * w.glued.size + 768 < 35344; omega
  have hpre : EachRowNextPre a (merklePtr m) rws st2.data := by
    unfold EachRowNextPre EachRowIn eachRowInputs SliceOk
    rw [env0, env1, env2, r9, r8, rdx, rsi, rcx, arg, auxArg, hqAddr]
    refine ⟨⟨ctx.stackOk fr2.kept hsp2 hle, args2, rs2, inLocal (by native_decide) (by native_decide), inA,
      inM, inQ, hfold, inAlpha, inLocal (by native_decide) (by native_decide)⟩,
      inLocal (by native_decide) (by native_decide), inLocal (by native_decide) (by native_decide), inLocal (by native_decide) (by native_decide),
      zero, one, localApart c (by native_decide) (by native_decide) (.inl (by native_decide)), ?_, ?_⟩
    · intro ar har
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at har
      rcases har with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨localApart c (by native_decide) (by native_decide) (.inl (by native_decide)),
          localApart c (by native_decide) (by native_decide) (.inl (by native_decide))⟩
      · exact ⟨localApartExt c haApart (by native_decide) (by native_decide), localApartExt c haApart (by native_decide) (by native_decide)⟩
      · exact ⟨localApartExt c (subApart hmEnd (by native_decide)) (by native_decide) (by native_decide),
          localApartExt c (subApart hmEnd (by native_decide)) (by native_decide) (by native_decide)⟩
      · exact ⟨localApartExt c (subApart hqEnd hQP) (by native_decide) (by native_decide),
          localApartExt c (subApart hqEnd hQP) (by native_decide) (by native_decide)⟩
      · exact ⟨localApartExt c (subApart haEnd hAP) (by native_decide) (by native_decide),
          localApartExt c (subApart haEnd hAP) (by native_decide) (by native_decide)⟩
      · exact ⟨localApart c (by native_decide) (by native_decide) (.inr (by change 8 + 8 ≤ 64; native_decide)),
          localApart c (by native_decide) (by native_decide) (.inr (by change 8 + 8 ≤ 112; native_decide))⟩
      · exact ⟨localApart c (by native_decide) (by native_decide) (.inr (by change 16 + 24 ≤ 64; native_decide)),
          localApart c (by native_decide) (by native_decide) (.inr (by change 16 + 24 ≤ 112; native_decide))⟩
      · exact ⟨localApart c (by native_decide) (by native_decide) (.inl (by native_decide)),
          localApart c (by native_decide) (by native_decide) (.inl (by native_decide))⟩
    · apply c.tailGot same2 hsp2 hle
      intro ar har
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at har
      rcases har with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact c.gotLocal (n := 48) (by native_decide) (by native_decide)
      · exact ⟨(a.addr, a.size), by simp, le_rfl, le_rfl⟩
      · exact c.gotWork (by simp) hmEnd (by native_decide)
      · exact c.gotWork (by simp) hqEnd hQP
      · exact c.gotWork (by simp) haEnd hAP
      · exact c.gotLocal (n := 8) (by native_decide) (by native_decide)
      · exact c.gotLocal (n := 24) (by native_decide) (by native_decide)
      · exact c.gotLocal (n := 24) (by native_decide) (by native_decide)
      · exact c.gotLocal (n := 24) (by native_decide) (by native_decide)
      · exact c.gotLocal (n := 24) (by native_decide) (by native_decide)
  refine call0 ctx fr2 same2 nlSlots hle (her a (merklePtr m) rws) (Lf := localBatch m)
    (fun d hd ↦ ⟨hd.2.2.2, ?_⟩) (fun p hh ↦ ?_) (fun p hp' i hi hh ↦ ?_) pc2 hpre
    fun st3 pc3 body3 hpost _ ↦ ?_
  · apply SameOutside.mono hd.2.2.1
    intro p hp'
    rw [env0, env1] at hp'
    rcases hp' with (⟨r, hr, hh⟩ | hstk)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact .inr (.inl (.inl hh))
      · exact .inr (.inl (.inr hh))
    · exact .inl hstk
  · rcases hh with hh | hh
    · exact inRange_of_off (ctx.fnw.mono (by native_decide)) (by native_decide) hh
    · exact inRange_of_off (ctx.fnw.mono (by native_decide)) (by native_decide) hh
  · have hs : p.1 + i ≥ 208 := by simp [slots] at hp'; rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have ht := nlSlots p hp'
    rcases hh with hh | hh
    · exact off_not_in (by exact ctx.fnw) (by omega) (by native_decide) (.inr (by omega)) hh
    · exact off_not_in (by exact ctx.fnw) (by omega) (by native_decide) (.inr (by omega)) hh
  obtain ⟨verdict, batch, mem, saved⟩ := hpost
  rw [callArgs] at verdict batch
  rw [rdi, env0, env2, ewOf_of_ewAt staged2.challenge] at batch
  rw [env0, env1] at mem
  have so23 : SameOutside st2.data.dmem st3.data.dmem (fun p ↦
      InRange (stackBelow st2.data eachRowNextStack) eachRowNextStack p ∨ localBatch m p) := by
    apply SameOutside.mono mem
    intro p hp'
    rcases hp' with (⟨r, hr, hh⟩ | hstk)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact .inr (.inl hh)
      · exact .inr (.inr hh)
    · exact .inl hstk
  have keep23 : ∀ p, ¬ localBatch m p → ¬ InRange (stackBelow st2.data eachRowNextStack) eachRowNextStack p →
      st3.data.dmem.get? p = st2.data.dmem.get? p := fun p hb hs ↦ so23 p (not_or_intro hs hb)
  have hcal p (hh : InRange (stackBelow st2.data eachRowNextStack) eachRowNextStack p) :=
    Transcript.inRange_callee hsp2 ctx.h8 ctx.hN hle hh
  have inBatch p (hh : localBatch m p) : InRange (prefixFrame m) 264 p := by
    rcases hh with hh | hh
    · exact inRange_of_off ctx.fnw (by native_decide) hh
    · exact inRange_of_off ctx.fnw (by native_decide) hh
  have keepFL {o : Nat} (ho : o = 88 ∨ o = 184) : Same st2.data.dmem st3.data.dmem (atF m o) 24 := by
    intro i hi
    rw [off_add]
    have hf : InRange (prefixFrame m) 264 (atF m (o + i)) := inRange_off_self (by omega) (by have := ctx.fnw; omega)
    refine keep23 _ (fun hb ↦ ?_) (fun hc ↦ (hcal _ hc).2 hf)
    rcases hb with hh | hh
    · exact off_not_in (by exact ctx.fnw) (by omega) (by native_decide) (.inr (by omega)) hh
    · exact off_not_in (by exact ctx.fnw) (by omega) (by native_decide) (by omega) hh
  have keepExt {p : BitVec 64} {n : Nat} (nw : NativeRustcVm.NoWrap p n)
      (ha : NativeRustcVm.Apart p n (prefixFrame m) 264)
      (hs : NativeRustcVm.Apart p n (stackBelow m nextLevelStack) (nextLevelStack + 8)) :
      Same st2.data.dmem st3.data.dmem p n := by
    intro i hi
    have hin : InRange p n (off p i) := inRange_off_self hi (by unfold NativeRustcVm.NoWrap at nw; omega)
    exact keep23 _ (fun hb ↦ not_inRange_of_apart ha nw ctx.fnw hin (inBatch _ hb))
      (fun hc ↦ not_inRange_of_apart hs nw (noWrap_stackBelow c.stack) hin (inRange_mono (hcal _ hc).1 (by omega)))
  have ws := keepExt c.workOut.2.1 hpApart c.workOut.2.2.2.2.1
  have staged3 := staged2.keep c (by simpa only [off_zero] using ws.sub (o := 0) (k := merkleOff) (by native_decide))
    (keepFL (.inl rfl)) (keepFL (.inr rfl))
  have ts3 : TStateAt st3.data.dmem (trPtr m) a t := by
    have hfT := apart_frame ctx.tok.1 ctx.hN ctx.hF
    refine ts2.frame (fun p hp' ↦ ?_) ?_ so23
    · apply body3.fr.kept
      by_cases hch : outputs m p ∨ InRange (stackBelow m nextLevelStack) nextLevelStack p
      have mappedAt {b : BitVec 64} {n : Nat} (hm : NativeRustcVm.Mapped m.dmem b n)
          (hi : InRange b n p) : (m.dmem.get? p).isSome := by
        let i := (p - b).toNat
        have he : b + BitVec.ofNat 64 i = p := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
        exact he ▸ hm i hi
      · rcases hch with (hw | ht) | hs
        · exact mappedAt c.workOut.1 hw
        · exact mappedAt ctx.fp.1.1 ht
        · exact mappedAt (fun i hi ↦ c.stack.2.2 i (by omega)) hs
      · rwa [same2 p hch] at hp'
    · intro p hp'
      refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
      · rcases hp' with hs | hb
        · exact (ctx.stack_not_t (hcal _ hs).1).1 hh
        · exact not_inRange_of_apart hfT ctx.fp.1.2 ctx.fnw hh (inBatch _ hb)
      · rcases hp' with hs | hb
        · exact (ctx.stack_not_t (hcal _ hs).1).2 hh
        · exact not_inRange_of_apart haApart ctx.fp.2.1.2 ctx.fnw hh (inBatch _ hb)
  have wf16 := c.wf (ret := 0) body3.fr.kept
  refine exec_at (infix_of b16_in_code (by native_decide) hp) run_b16 wf16 nofun pc3 (tailMatch body3) fun st4 mat4 pc4 ↦ ?_
  have hd4 : st4.data.dmem = st3.data.dmem := mat4.dmem_eq wf16 (by native_decide)
  have fr4 := Frame.of_blockA body3.fr wf16 mat4 (o' := 8) (by native_decide) nlSlots
  have body4 : TailBody m st4.data := ⟨fr4, fun p hp' ↦ by rw [hd4]; exact body3.same p hp'⟩
  have work4 : reg st4.data .r14 = workPtr m :=
    (mat4.regs .r14 (.reg .r14) rfl).trans ((saved.1 .r14 rfl).trans saveWork)
  simp only [PcOk, Nat.add_assoc, b16_next] at pc4
  have pc4' : st4.pc = (if (reg st3.data .rax).toNat % 256 = 0 then
      Labels.label label_12 else Host.addrOf (k + b17Offset)) := by
    have hlow : BitVec.setWidth 8 (st3.data.regs.get64 .rax) = 0#8 ↔
        (reg st3.data .rax).toNat % 256 = 0 := by
      rw [BitVec.toNat_eq, BitVec.toNat_setWidth]
      rfl
    simpa [SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, BinOp.apply,
      low, Width.bits, ext, hlow] using pc4
  rcases leaf : qs.mapM rws.leaf with _ | words
  · rw [leaf] at hmodel verdict
    have hAl : (reg st3.data .rax).toNat % 256 = 0 := by simpa [OkAl, boolRet, okWord] using verdict
    exact tailReject hp c (by simpa [hAl] using pc4') body4 hmodel
  · rw [leaf] at hmodel verdict batch
    let bt := batchedOf (reg m .rsi).toNat alphas words lam
    have hbt : EWAt st3.data.dmem (atF m 64) bt := batch words rfl
    have hAl : (reg st3.data .rax).toNat % 256 = 1 := by simpa [OkAl, boolRet, okWord] using verdict
    have hs4 : Staged m w ood qs v lam st4.data := by
      obtain ⟨hw, hp', hq, hv, hl⟩ := staged3
      exact ⟨hd4.symm ▸ hw, hd4.symm ▸ hp', hd4.symm ▸ hq, hd4.symm ▸ hv, hd4.symm ▸ hl⟩
    exact cont st4 bt (by simpa [hAl] using pc4')
      ⟨body4, hs4, hd4.symm ▸ ts3, hd4.symm ▸ hbt, work4⟩ hmodel

end
end NativeRustcVmX64.Whir.Levels.NL
