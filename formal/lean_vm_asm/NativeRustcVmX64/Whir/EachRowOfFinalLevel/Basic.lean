module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Exec
public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Frame
public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Model
public import NativeRustcVmX64.Code.Vm.EachRowOfFinalLevel.Names

/-!
# `each_row` with `final_level`'s closure: frame, invariant, exit (x86-64)

The 2416 bytes below the entry's RSP (`fb`, region 0's base; the body's `X(%rsp)` is region 0's
`X + 8`): `[8]` the queries' end, `[16]` the table's pairs' address, `[24]` the index, `[32]` the
rounds' address, `[40]` the `Rows`' address (`Low`); `novel_eval`'s result at 48, the table's
`Option` and then the lanes from 72, the `What`s at 1096, the table's count at 1352 and its pairs
from 1360 (`Low`), the leaf at 1856, the pushes from 2368 (`slots`), the return address at 2416,
the stack arguments at 2424, 2432, 2440. The calls change the frame's `[48, 1352)` and the leaf's
`[1856, 2368)`. The loop's invariant at `NativeRustcVmX64.Vm.EachRowOfFinalLevel.label_3`
(`Inv j`): queries `0 … j - 1` checked (`leafOk`), R15 query `j`'s address, R13 the table's
count, RBX the leaf. The exit (`exit_true`, `exit_false`) returns the outcome in AL.
-/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)

@[expose] public section

/-- The pushed registers' slots. -/
def slots : List (Nat × Reg64) :=
  [(2368, .rbx), (2376, .r12), (2384, .r13), (2392, .r14), (2400, .r15), (2408, .rbp)]

/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := stackBelow m0 2416

/-- Between the prologue and the epilogue, RSP at offset `o`. -/
abbrev FR (m0 : MachineData) (o : Nat) (m : MachineData) : Prop :=
  EachRow.Fr m0 2416 eachRowFinalStack slots (fun _ ↦ False) o m

/-- The queries. -/
abbrev qsOf (m0 : MachineData) : Array UInt64 := (eachRowArgs m0).1

/-- The folded scalars. -/
abbrev foldedOf (m0 : MachineData) : Array EW := slice m0 (stackArg m0 1) (stackArg m0 2)

/-- Query `q`'s check. -/
abbrev okOf (rows : RowsW) (m0 : MachineData) (q : UInt64) : Bool :=
  EachRow.leafOk (reg m0 .rdi).toNat (reg m0 .r8).toNat (eachRowArgs m0).2 (foldedOf m0) rows q

/-- The table `subspace_table` computes. -/
abbrev tableOf (m0 : MachineData) : Array (UInt64 × UInt64) := subspaceTable (reg m0 .r8).toNat

/-- The queries' end. -/
abbrev qEnd (m0 : MachineData) : BitVec 64 :=
  reg m0 .rsi + BitVec.ofNat 64 (8 * (reg m0 .rdx).toNat)

/-- **The frame's locals** kept by the loop. -/
structure Low (m0 : MachineData) (d : DataMem) : Prop where
  w8 : WordAt d (fb m0 + BitVec.ofNat 64 8) (UInt64.ofBitVec (qEnd m0))
  w16 : WordAt d (fb m0 + BitVec.ofNat 64 16) (UInt64.ofBitVec (fb m0 + BitVec.ofNat 64 1360))
  w24 : WordAt d (fb m0 + BitVec.ofNat 64 24) (UInt64.ofBitVec (reg m0 .rdi))
  w32 : WordAt d (fb m0 + BitVec.ofNat 64 32) (UInt64.ofBitVec (reg m0 .r9))
  w40 : WordAt d (fb m0 + BitVec.ofNat 64 40) (UInt64.ofBitVec (reg m0 .rcx))
  tab : BufPairsAt d (fb m0 + BitVec.ofNat 64 1352) rootCap (tableOf m0).toList

/-- **The loop's invariant** at `NativeRustcVmX64.Vm.EachRowOfFinalLevel.label_3`, before query
`j`. -/
structure Inv (rows : RowsW) (m0 : MachineData) (j : Nat) (m : MachineData) : Prop where
  fr : FR m0 8 m
  low : Low m0 m.dmem
  hj : j < (qsOf m0).size
  ok : ∀ i (h : i < (qsOf m0).size), i < j → okOf rows m0 (qsOf m0)[i] = true
  r15 : reg m .r15 = reg m0 .rsi + BitVec.ofNat 64 (8 * j)
  r13 : reg m .r13 = BitVec.ofNat 64 (tableOf m0).size
  rbx : reg m .rbx = fb m0 + BitVec.ofNat 64 1856

/-- The end: back at the caller with the contract's postcondition. -/
def Done (rows : RowsW) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ EachRowFinalPost rows m0 st.data

end

public section

theorem stack_eq : eachRowFinalStack = 3568 := rfl

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 2416 := by decide

theorem slots_cs : ∀ r, calleeSaved r = true → ∃ p ∈ slots, p.2 = r := by
  intro r hr
  cases r <;> simp_all [calleeSaved, slots]

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData}

section Pre

variable [Labels] (hpre : EachRowFinalPre a q rows m0)
include hpre

theorem pre_rows : RowsAt m0.dmem (reg m0 .rcx) a q rows := hpre.1.2.2.1
theorem pre_rin : WhirIn m0 (reg m0 .rcx) rowsBytes eachRowFinalStack := hpre.1.2.2.2.1
theorem pre_ain : WhirIn m0 a.addr a.size eachRowFinalStack := hpre.1.2.2.2.2.1
theorem pre_qin : WhirIn m0 q (8 * queryCap) eachRowFinalStack := hpre.1.2.2.2.2.2.1
theorem pre_sin : WhirIn m0 (reg m0 .rsi) (8 * (reg m0 .rdx).toNat) eachRowFinalStack :=
  hpre.1.2.2.2.2.2.2.1
theorem pre_mu : (reg m0 .r8).toNat ≤ stackCap := hpre.1.2.2.2.2.2.2.2.1
theorem pre_nr : (stackArg m0 0).toNat ≤ roundCap := hpre.1.2.2.2.2.2.2.2.2.1
theorem pre_r9 : WhirIn m0 (reg m0 .r9) (roundBytes * (stackArg m0 0).toNat) eachRowFinalStack :=
  hpre.1.2.2.2.2.2.2.2.2.2

/-- The layout. -/
theorem lay : EachRow.Lay m0 2416 24 eachRowFinalStack :=
  ⟨hpre.1.1, by decide, by decide, hpre.1.2.1.1, hpre.1.2.1.2⟩

/-- The loader's protected inputs do not wrap. -/
theorem got_nw :
    ∀ x ∈ [(reg m0 .rcx, rowsBytes), (a.addr, a.size), (q, 8 * queryCap),
      (reg m0 .rsi, 8 * (reg m0 .rdx).toNat),
      (reg m0 .r9, roundBytes * (stackArg m0 0).toNat),
      (stackArg m0 1, 16 * (stackArg m0 2).toNat), (rspOf m0 + 8#64, 24)],
      NoWrap x.1 x.2 := by
  have ht := (lay hpre).top
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pre_rin hpre).1.2
  · exact (pre_ain hpre).1.2
  · exact (pre_qin hpre).1.2
  · exact (pre_sin hpre).1.2
  · exact (pre_r9 hpre).1.2
  · exact hpre.2.2.1.1.2
  · unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

end Pre

/-- The frame alone, as an environment. -/
theorem frame_env [Labels] (hpre : EachRowFinalPre a q rows m0) {m : MachineData}
    (hfr : FR m0 8 m) (ret : BitVec 64) :
    (EachRow.envE m0 m 2416 24 [] (fun _ ↦ 0) ret).WF ∧
      Match (EachRow.envE m0 m 2416 24 [] (fun _ ↦ 0) ret) frameS m :=
  ⟨EachRow.envE_wf (lay hpre) le_rfl hfr.kept (fun _ h ↦ by cases h)
      (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ ⟨hfr.match_rsp, trivial⟩ trivial trivial trivial⟩

/-- A word of the frame from `8`, outside `[lo, hi)`, kept by a step changing memory in `Hit`. -/
theorem keepW {lo hi : Nat} (hl : EachRow.Lay m0 2416 24 eachRowFinalStack) (hlh : lo ≤ hi)
    (hhi : hi ≤ 2416) {d d' : DataMem}
    (hs : SameOutside d d' (EachRow.Hit m0 2416 eachRowFinalStack lo hi)) {o : Nat} {w : UInt64}
    (h8 : 8 ≤ o) (ho : o + 8 ≤ lo ∨ (hi ≤ o ∧ o + 8 ≤ 2448))
    (h : WordAt d (fb m0 + BitVec.ofNat 64 o) w) : WordAt d' (fb m0 + BitVec.ofNat 64 o) w :=
  EachRow.keep_frame hl hlh hhi hs h8 (by rw [NativeRustcVm.length_wordBytes]; omega) h

/-- A callee-saved register kept. -/
theorem sv {m m' : MachineData} (h : Saved m m') (r : Reg64) (hc : calleeSaved r = true) :
    reg m' r = reg m r :=
  h.1 r hc

/-- The table's pairs, kept by a step changing memory in `Hit … lo hi` outside them. -/
theorem tab_keep {lo hi : Nat} {d d' : DataMem} (hl : EachRow.Lay m0 2416 24 eachRowFinalStack)
    (hlh : lo ≤ hi) (hhi : hi ≤ 2416) (hd : hi ≤ 1352 ∨ 1856 ≤ lo)
    (h : BufPairsAt d (fb m0 + BitVec.ofNat 64 1352) rootCap (tableOf m0).toList)
    (hs : SameOutside d d' (EachRow.Hit m0 2416 eachRowFinalStack lo hi)) :
    BufPairsAt d' (fb m0 + BitVec.ofNat 64 1352) rootCap (tableOf m0).toList := by
  obtain ⟨hl', hw, hp⟩ := h
  refine ⟨hl', EachRow.keep_frame hl hlh hhi hs (by decide)
      (by rw [NativeRustcVm.length_wordBytes]; omega) hw, ?_⟩
  have e : off (fb m0 + BitVec.ofNat 64 1352) 8 = fb m0 + BitVec.ofNat 64 1360 :=
    NativeRustcVm.addr_add_add _ _ _
  rw [e] at hp ⊢
  refine EachRow.keep_frame hl hlh hhi hs (by decide) ?_ hp
  rw [NativeRustcVm.length_wordsBytes, EachRow.length_pairWords]
  have : (tableOf m0).toList.length ≤ 31 := hl'
  omega

/-- **The locals kept** by a step changing memory in `Hit … lo hi`, `48 ≤ lo`, apart from the
table. -/
theorem Low.keep {lo hi : Nat} {d d' : DataMem} (hl : EachRow.Lay m0 2416 24 eachRowFinalStack)
    (hlh : lo ≤ hi) (hhi : hi ≤ 2416) (hlo : 48 ≤ lo) (hd : hi ≤ 1352 ∨ 1856 ≤ lo)
    (h : Low m0 d) (hs : SameOutside d d' (EachRow.Hit m0 2416 eachRowFinalStack lo hi)) :
    Low m0 d' :=
  ⟨keepW hl hlh hhi hs (by decide) (by omega) h.w8, keepW hl hlh hhi hs (by decide) (by omega) h.w16,
    keepW hl hlh hhi hs (by decide) (by omega) h.w24, keepW hl hlh hhi hs (by decide) (by omega) h.w32,
    keepW hl hlh hhi hs (by decide) (by omega) h.w40, tab_keep hl hlh hhi hd h.tab hs⟩

/-- **A stack argument** loaded through region 0 in a body. -/
theorem argW [Labels] (hpre : EachRowFinalPre a q rows m0) {o : Nat} {m : MachineData}
    (hfr : FR m0 o m) {rest : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (i : Nat) (hi : i < 3) :
    (EachRow.envE m0 m 2416 24 rest vars ret).load 0 (2416 + 8 + 8 * i) 8 = stackArg m0 i :=
  EachRow.load_arg i fun j hj ↦ hfr.args_same (lay hpre) (fun _ _ h ↦ h) _ (by omega)

theorem rv [Labels] {env : Env} {S : SState} {m : MachineData} {r : Reg64} {v : Sym}
    (hm : Match env S m) (h : S.reg r = some v) : reg m r = v.eval env :=
  hm.regs r v h

variable [Host] {k : Nat}

/-- The epilogue's facts, from a body. -/
theorem done_of (hpre : EachRowFinalPre a q rows m0) {m : MachineData} (hfr : FR m0 8 m)
    {S : SState} {st : MachineState} {b : Bool}
    (hm : Match (EachRow.envE m0 m 2416 24 [] (fun _ ↦ 0) 0) S st.data)
    (hpc : PcOk (EachRow.envE m0 m 2416 24 [] (fun _ ↦ 0) 0) (.ret (.load 0 2416 8))
      (Host.addrOf (k + b20End)) st)
    (hmem : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 2416)
    (hrs : ∀ p ∈ slots, S.reg p.2 = some (.load 0 p.1 8))
    (hsp : S.reg .rsp = some (.ptr 0 ((2416 + 8 : Nat) : Int)))
    (hal : boolRet st.data = (okWord b).toNat)
    (hres : eachRowFinal (reg m0 .rdi).toNat (reg m0 .r8).toNat (eachRowArgs m0).2 (foldedOf m0)
      (qsOf m0) rows = b) :
    Done rows m0 st := by
  have hwf := (frame_env hpre hfr 0).1
  obtain ⟨hpc', hrsp, hsv, hso⟩ := EachRow.Fr.exit (lay hpre) hfr hwf hm hpc hmem hrs slots_cs hsp
    fun _ _ h ↦ h
  refine ⟨hpc', hrsp, ?_, fun q hq ↦ hso q fun h ↦ hq (h.elim .inr False.elim), hsv⟩
  show boolRet st.data = _
  rw [hal, hres]

/-- **The exit** at `NativeRustcVmX64.Vm.EachRowOfFinalLevel.label_12`, AL the outcome `b`. -/
theorem exit_at (hp : Placed code k) (hpre : EachRowFinalPre a q rows m0) {m : MachineData}
    (hfr : FR m0 8 m) {b : Bool} (hal : boolRet m = (okWord b).toNat)
    (hres : eachRowFinal (reg m0 .rdi).toNat (reg m0 .r8).toNat (eachRowArgs m0).2 (foldedOf m0)
      (qsOf m0) rows = b) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨m, Host.addrOf (k + b20Offset)⟩ := by
  obtain ⟨hwf, hm⟩ := frame_env hpre hfr 0
  have hk20 : b20.IsInfixAt Host.prog (k + b20Offset) :=
    b20_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk20 run_b20 hwf (fun _ h ↦ by cases h) hm fun st' hm' hpc' ↦
    .done _ (done_of hpre hfr hm' hpc' (fun _ h ↦ by cases h) (by decide) rfl ?_ hres)
  show (st'.data.regs.get64 .rax).toNat % 256 = _
  rw [hm'.regs .rax _ rfl]
  exact hal

/-- **The exit with outcome `true`**, from `b18`. -/
theorem exit_true (hp : Placed code k) (hpre : EachRowFinalPre a q rows m0) {m : MachineData}
    (hfr : FR m0 8 m)
    (hres : eachRowFinal (reg m0 .rdi).toNat (reg m0 .r8).toNat (eachRowArgs m0).2 (foldedOf m0)
      (qsOf m0) rows = true) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨m, Host.addrOf (k + b18Offset)⟩ := by
  obtain ⟨hwf, hm⟩ := frame_env hpre hfr 0
  have hk18 : b18.IsInfixAt Host.prog (k + b18Offset) :=
    b18_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk18 run_b18 hwf (fun _ h ↦ by cases h) hm fun st hm1 hpc1 ↦ ?_
  obtain ⟨d, pc⟩ := st
  simp only [PcOk] at hpc1
  subst hpc1
  rw [show Labels.label label_12 = Host.addrOf (k + b20Offset) from hp.label label_12_at]
  refine exit_at hp hpre (hfr.ofBlock hwf hm1 rfl (by decide)) ?_ hres
  show (d.regs.get64 .rax).toNat % 256 = 1
  rw [hm1.regs .rax _ rfl]
  exact NativeRustcVmX64.Arrays.merge_one_mod _

/-- **The exit with outcome `false`**, from `NativeRustcVmX64.Vm.EachRowOfFinalLevel.label_11`. -/
theorem exit_false (hp : Placed code k) (hpre : EachRowFinalPre a q rows m0) {m : MachineData}
    (hfr : FR m0 8 m)
    (hres : eachRowFinal (reg m0 .rdi).toNat (reg m0 .r8).toNat (eachRowArgs m0).2 (foldedOf m0)
      (qsOf m0) rows = false) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨m, Host.addrOf (k + b19Offset)⟩ := by
  obtain ⟨hwf, hm⟩ := frame_env hpre hfr 0
  have hk19 : b19.IsInfixAt Host.prog (k + b19Offset) :=
    b19_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk19 run_b19 hwf (fun _ h ↦ by cases h) hm fun st hm1 hpc1 ↦ ?_
  obtain ⟨d, pc⟩ := st
  simp only [PcOk] at hpc1
  subst hpc1
  refine exit_at hp hpre (hfr.ofBlock hwf hm1 rfl (by decide)) ?_ hres
  show (d.regs.get64 .rax).toNat % 256 = 0
  rw [hm1.regs .rax _ rfl]
  rfl

/-- **A failed query**: the outcome `false`, from `label_11`. -/
theorem exit_fail (hp : Placed code k) (hpre : EachRowFinalPre a q rows m0) {m : MachineData}
    (hfr : FR m0 8 m) {j : Nat} (hj : j < (qsOf m0).size)
    (hb : okOf rows m0 (qsOf m0)[j] = false) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨m, Host.addrOf (k + b19Offset)⟩ := by
  refine exit_false hp hpre hfr ?_
  rw [EachRow.eachRowFinal_eq]
  cases h : (qsOf m0).all (okOf rows m0)
  · rfl
  · rw [Array.all_eq_true] at h
    rw [h j hj] at hb
    cases hb

end

end NativeRustcVmX64.Whir.EachRowOfFinalLevel
