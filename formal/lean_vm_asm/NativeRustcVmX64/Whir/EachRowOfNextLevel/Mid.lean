module

public import NativeRustcVmX64.Whir.EachRowOfNextLevel.Clear
public import NativeRustcVmX64.Code.Vm.EachRowOfNextLevel.Names
public import NativeRustcVmX64.Code.Vm.Memset.Names
public import NativeRustcVmX64.Code.Vm.RowsLeaf.Names

/-!
# `each_row` with `next_level`'s closure: a query's leaf (x86-64)

`MidN rows m0 j d`: the memory of iteration `j`: the locals (`Low`), the batched value after `j`
rows, `j + 1` at 120; kept by a step changing memory in `Hit … lo hi` from 104, apart from 120 to
128 and from the locals at 1432 to 1936 (`MidN.keep`). The inputs read back: query `j`
(`query_word`), the rows (`rowsAt_of_fr`). The loop's head (`iter_a`): `b9` reads query `j` and
zeroes the leaf at 1936 with `memset`; `b10` calls `Rows::leaf` on it, `b11` checks its `Some`
(else the exit `exit_14`); `b12` counts the query; `b13` clears the lanes: at `b14` (`AtB14`).
-/

namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmX64.Vm.EachRowOfNextLevel
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)
open NativeRustcVm.Transcript (off rowsBytes queryCap maxLeafWords)

@[expose] public section

/-- **The memory of an iteration.** -/
structure MidN (rows : RowsW) (m0 : MachineData) (j : Nat) (d : DataMem) : Prop where
  low : Low m0 d
  bat : EWAt d (bOf m0) (parOf rows m0 j)
  w120 : WordAt d (fb m0 + BitVec.ofNat 64 120) (UInt64.ofBitVec (BitVec.ofNat 64 (j + 1)))

/-- Query `j`'s leaf. -/
abbrev leafJ (rows : RowsW) (m0 : MachineData) (j : Nat) (hj : j < (qsOf m0).size) :
    Array UInt64 :=
  (rows.leaf (qsOf m0)[j]).getD #[]

/-- **At `b14`**, in iteration `j`: query `j`'s leaf at 1936, its count in RDX. -/
structure AtB14 (rows : RowsW) (m0 : MachineData) (j : Nat) (m : MachineData) : Prop where
  fr : FR m0 8 m
  hjq : j < (qsOf m0).size
  ok : ∀ i (hi : i < (qsOf m0).size), i ≤ j → (rows.leaf (qsOf m0)[i]).isSome
  mm : MidN rows m0 j m.dmem
  leaf : WordsAt m.dmem (fb m0 + BitVec.ofNat 64 1936) (leafJ rows m0 j hjq).toList
  lsize : (leafJ rows m0 j hjq).size ≤ maxLeafWords
  rdx : (reg m .rdx).toNat = (leafJ rows m0 j hjq).size
  rbp : reg m .rbp = ((qsOf m0)[j]'hjq).toBitVec
  rbx : reg m .rbx = BitVec.ofNat 64 j
  r14 : reg m .r14 = reg m0 .rsi + BitVec.ofNat 64 (8 * (j + 1))
  r13 : reg m .r13 = fb m0 + BitVec.ofNat 64 1936
  r12 : reg m .r12 = fb m0 + BitVec.ofNat 64 1440
  r15 : reg m .r15 = BitVec.ofNat 64 (tableOf m0).size

end

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {j : Nat}

theorem MidN.keep [Labels] (c : Ctx a q rows m0) {lo hi : Nat} {d d' : DataMem} (hlh : lo ≤ hi)
    (hlo : 104 ≤ lo) (hhi : hi ≤ 1432 ∨ (1936 ≤ lo ∧ hi ≤ 2496)) (h120 : 128 ≤ lo ∨ hi ≤ 120)
    (h : MidN rows m0 j d)
    (hs : SameOutside d d' (EachRow.Hit m0 2496 eachRowNextStack lo hi)) : MidN rows m0 j d' :=
  ⟨h.low.keepR hs (hitR c hlh hlo hhi), bat_hit c hlh (by omega) hs h.bat,
    keepW (lay c) hlh (by omega) hs (by decide) (by omega) h.w120⟩

/-- Query `j`, as the entry's memory holds it. -/
theorem query_word [Labels] (c : Ctx a q rows m0) {o : Nat} {m : MachineData} (hfr : FR m0 o m)
    (hj : j < (qsOf m0).size) :
    NativeRustcVm.wordOf m.dmem (reg m0 .rsi + BitVec.ofNat 64 (8 * j)) = (qsOf m0)[j]'hj := by
  have hsz := qs_size (m0 := m0)
  have hs := hfr.input_same (lay c) c.qin (notB_in c c.qin c.bq)
  rw [NativeRustcVm.wordOf_congr (d := m0.dmem) fun i hi ↦ by
    rw [NativeRustcVm.addr_add_add]; exact hs _ (by omega)]
  simp [qsOf, eachRowArgs, wordSlice]

/-- **The rows**, unchanged in a body. -/
theorem rowsAt_of_fr [Labels] (c : Ctx a q rows m0) {o : Nat} {m : MachineData}
    (hfr : FR m0 o m) : NativeRustcVm.Transcript.RowsAt m.dmem (reg m0 .rcx) a q rows := by
  have hr := hfr.input_same (lay c) c.rin (notB_in c c.rin c.brows)
  have ha := hfr.input_same (lay c) c.ain (notB_in c c.ain c.barea)
  have hq := hfr.input_same (lay c) c.pin (notB_in c c.pin c.bpos)
  refine NativeRustcVmX64.Whir.Levels.rowsAt_move c.rowsAt (fun i hi u hu ↦ ?_) ha hq
  refine NativeRustcVm.Transcript.bytesAt_congr hu fun l hl ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at hl
  rw [off, NativeRustcVm.addr_add_add]
  exact hr _ (by show _ < 48; omega)

/-- The queries' bytes, as numbers. -/
theorem qs_bound [Labels] (c : Ctx a q rows m0) :
    (reg m0 .rsi).toNat + 8 * (qsOf m0).size ≤ 2 ^ 64 ∧
      ((reg m0 .rsi).toNat + 8 * (qsOf m0).size ≤ (rspOf m0).toNat - eachRowNextStack ∨
        (rspOf m0).toNat + 8 ≤ (reg m0 .rsi).toNat) := by
  have hq := c.qin
  have hl := lay c
  have hsb := hl.baseN
  have hN := hl.sp
  rw [qs_size]
  refine ⟨hq.1.2, ?_⟩
  have := hq.2
  unfold OffStack Apart at this
  rw [hsb] at this
  omega

/-- A frame range apart from an input. -/
theorem frame_apart [Labels] (c : Ctx a q rows m0) {x : BitVec 64} {n : Nat}
    (hin : WhirIn m0 x n eachRowNextStack) {o l : Nat} (ho : o + l ≤ 2504) :
    Apart (fb m0 + BitVec.ofNat 64 o) l x n := by
  have hl := lay c
  have := hin.2
  unfold OffStack Apart at this
  rw [hl.baseN, stack_eq] at this
  have hsp := hl.sp
  rw [stack_eq] at hsp
  unfold Apart
  rw [hl.addr (by omega)]
  omega

theorem toNat_qaddr [Labels] (c : Ctx a q rows m0) {i : Nat} (hi : i < (qsOf m0).size) :
    (reg m0 .rsi + BitVec.ofNat 64 (8 * i)).toNat = (reg m0 .rsi).toNat + 8 * i :=
  toNat_add_ofNat _ _ (by have := (qs_bound c).1; omega)

variable [Host] {k : Nat}

/-- **An iteration's head**: from the invariant before query `j`, the exit or `b14`. -/
theorem iter_a (hp : Placed code k)
    (hmemset : Spec (label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hleaf : Spec (label NativeRustcVmX64.Vm.RowsLeaf.entryLabel) (RowsLeafPre a q rows)
      (RowsLeafPost rows))
    (c : Ctx a q rows m0) {m : MachineData} (h : Inv rows m0 j m)
    (cont : ∀ m', AtB14 rows m0 j m' →
      Eventually (step1 Host.exe) (Done rows m0)
        ⟨m', Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b14Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0)
      ⟨m, Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b9Offset)⟩ := by
  have hl := lay c
  have hsp := hl.sp
  have htop := hl.ok.2.1
  have hstk : eachRowNextStack = 3648 := rfl
  have hqb := qs_bound c
  have hqin := c.qin
  have hsz := qs_size (m0 := m0)
  have hjq := h.hjq
  -- `b9`, its label and first instruction: query `j`
  have hqa := toNat_qaddr c (i := j) hjq
  have hqin8 : WhirIn m0 (reg m0 .rsi + BitVec.ofNat 64 (8 * j)) 8 eachRowNextStack :=
    ⟨⟨fun i hi ↦ by rw [addr_add]; exact hqin.1.1 _ (by rw [← hsz]; omega),
      show _ + 8 ≤ _ by rw [hqa]; omega⟩, by
      unfold OffStack Apart
      rw [hqa, hl.baseN]
      omega⟩
  let env6 := EachRow.envE m0 m 2496 0 [(reg m0 .rsi + BitVec.ofNat 64 (8 * j), 8)]
    (fun _ ↦ 0) 0
  have hwf6 : env6.WF := env1 c h.fr hqin8 0
  have hm6 : Match env6 headS m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨h.fr.match_rsp, by
        show reg m .r14 = reg m0 .rsi + BitVec.ofNat 64 (8 * j) + BitVec.ofInt 64 0
        rw [h.r14]
        exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hk9 : b9.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b9Offset) :=
    b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk9a : (b9.take 2).IsInfixAt Host.prog
      (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b9Offset) :=
    (NativeRustcVmX64.Transcript.infix_take b9 2).trans hk9 (by decide)
  have hk9b : (b9.drop 2).IsInfixAt Host.prog
      (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b9Offset + (b9.take 2).length) :=
    (NativeRustcVmX64.Transcript.infix_drop b9 2).trans hk9 (by decide)
  refine exec_then hk9a run_b9a hwf6 (fun _ h ↦ by cases h) hm6 fun st5 hm5 hpc5 ↦ ?_
  have hd5 : st5.data.dmem = m.dmem := hm5.dmem_eq hwf6 rfl
  have hfr5 : FR m0 8 st5.data := h.fr.ofBlock hwf6 hm5 rfl rfl
  have e5 : ∀ r, (after (b9.take 2) headS).reg r = some (.reg r) →
      reg st5.data r = reg m r := fun r hr ↦ rv hm5 (by rw [← after_eq run_b9a]; exact hr)
  have hq5 : env6.load 1 0 8 = ((qsOf m0)[j]'hjq).toBitVec := by
    rw [NativeRustcVmX64.Arrays.load8_eq]
    show (NativeRustcVm.wordOf m.dmem
      (reg m0 .rsi + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 0)).toBitVec = _
    rw [NativeRustcVm.addr_add_zero, query_word c h.fr hjq]
  have hrbp5 : reg st5.data .rbp = ((qsOf m0)[j]'hjq).toBitVec :=
    (rv hm5 (v := .load 1 0 8) rfl).trans hq5
  -- the rest of `b9`: `memset` of the leaf
  obtain ⟨hwf, hm⟩ := hfr5.got_env hl c.got c.got_nw
    (fun x h => ⟨(bOf m0, 16), by simp, h⟩) (by simp) (by simp : "memset" ∈ ["memcpy", "memset"])
    (Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b9Offset + (b9.take 2).length +
      (b9.drop 2).length)).toBitVec
  refine exec_at hk9b run_b9b hwf (fun _ _ ↦ rfl) hpc5 hm fun st7 hm7 hpc7 ↦ ?_
  have hs7 : SameOutside st5.data.dmem st7.data.dmem
      (EachRow.Hit m0 2496 eachRowNextStack 1432 1432) :=
    EachRow.hit_of_block hl le_rfl (by decide) hm7 hwf (by decide)
  have hfr7 : FR m0 0 st7.data :=
    hfr5.step hl le_rfl (by decide)
      ((rv hm7 (v := .ptr 0 0) rfl).trans (EachRow.eval_ptr0 0)) (hm7.kept hwf) hs7 (by decide)
  have e7 : ∀ r, (after (b9.drop 2) (EachRow.gotFrameS 2496 16 "memset")).reg r =
      some (.reg r) → reg st7.data r = reg st5.data r := fun r hr ↦
    rv hm7 (by rw [← after_eq run_b9b]; exact hr)
  have e7rdi : reg st7.data .rdi = fb m0 + BitVec.ofNat 64 1936 :=
    (rv hm7 (v := .reg .r13) rfl).trans ((e5 .r13 rfl).trans h.r13)
  have e7rdx : (reg st7.data .rdx).toNat = 512 := by rw [rv hm7 (v := .lit 512) rfl]; rfl
  have hleafIn := hfr7.whirIn_frame hl (o := 1936) (c := 512) (N' := rowsLeafStack) (by decide)
    (by decide) (by decide)
  have a1936 := hl.addr (o := 1936) (by decide)
  have a0 := hl.addr (o := 0) (by decide)
  have hPm : MemsetPre st7.data := by
    unfold MemsetPre
    simp only
    rw [e7rdi, e7rdx]
    refine ⟨hfr7.stackOk hl (by decide), hleafIn.1.1, hleafIn.1.2, ?_⟩
    unfold Apart
    rw [hfr7.rsp, a1936, a0]
    omega
  refine call_then hpc7 hmemset hPm fun st8 hpc8 hrsp8 hq8 ↦ ?_
  obtain ⟨-, -, hsame8, hsv8⟩ := hq8
  rw [e7rdi, e7rdx] at hsame8
  have hs8 : SameOutside st7.data.dmem st8.data.dmem
      (EachRow.Hit m0 2496 eachRowNextStack 1936 2448) :=
    EachRow.hit_of_call hl (by decide) (by decide) hfr7.rsp0 (N' := 0) (by decide) le_rfl
      (by decide) fun x hx ↦ hsame8 x fun h ↦ hx (.inl ⟨_, List.mem_singleton_self _, h⟩)
  have hfr8 : FR m0 8 st8.data :=
    EachRow.Fr.call hl (by decide) (by decide) hfr7 hrsp8 hsv8 hs8 (by decide)
  obtain ⟨d8, pc8⟩ := st8
  simp only at hpc8 hfr8 hs8 hsv8
  subst hpc8
  rw [show k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b9Offset + (b9.take 2).length +
    (b9.drop 2).length = k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b10Offset from by
      rw [Nat.add_assoc, Nat.add_assoc, ← List.length_append, List.take_append_drop,
        NativeRustcVmX64.Vm.EachRowOfNextLevel.b9_next]]
  have k8 : ∀ r, calleeSaved r = true → r ≠ .rbp → r ≠ .r14 → reg d8 r = reg m r :=
    fun r hc hr hr' ↦ by
      rw [sv hsv8 r hc, e7 r (by revert hc hr hr'; cases r <;> decide),
        e5 r (by revert hc hr hr'; cases r <;> decide)]
  have k8bp : reg d8 .rbp = ((qsOf m0)[j]'hjq).toBitVec := by
    rw [sv hsv8 .rbp rfl, e7 .rbp rfl]; exact hrbp5
  have k8r14 : reg d8 .r14 = reg m0 .rsi + BitVec.ofNat 64 (8 * j) := by
    rw [sv hsv8 .r14 rfl, e7 .r14 rfl, rv hm5 (v := .ptr 1 0) rfl]
    show reg m0 .rsi + BitVec.ofNat 64 (8 * j) + BitVec.ofInt 64 0 = _
    simp
  have hlow8 : Low m0 d8.dmem :=
    (((hd5 ▸ h.low).keepR hs7 (hitR c le_rfl (by decide) (.inl le_rfl))).keepR hs8
      (hitR c (by decide) (by decide) (.inr ⟨le_rfl, by decide⟩)))
  -- `b10`: `Rows::leaf`
  obtain ⟨hwf10, hm10⟩ := frame_env c hfr8
    (Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b10Offset + b10.length)).toBitVec
  have hk10 : b10.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b10Offset) :=
    b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk10 run_b10 hwf10 (fun _ _ ↦ rfl) hm10 fun st9 hm9 hpc9 ↦ ?_
  have hs9 : SameOutside d8.dmem st9.data.dmem (EachRow.Hit m0 2496 eachRowNextStack 1432 1432) :=
    EachRow.hit_of_block hl le_rfl (by decide) hm9 hwf10 (by decide)
  have hfr9 : FR m0 0 st9.data :=
    hfr8.step hl le_rfl (by decide)
      ((rv hm9 (v := .ptr 0 0) rfl).trans (EachRow.eval_ptr0 0)) (hm9.kept hwf10) hs9 (by decide)
  have e9rdi : reg st9.data .rdi = reg m0 .rcx :=
    (rv hm9 (v := .load 0 96 8) rfl).trans (NativeRustcVmX64.Arrays.load_word hlow8.w96)
  have e9rsi : reg st9.data .rsi = ((qsOf m0)[j]'hjq).toBitVec :=
    (rv hm9 (v := .reg .rbp) rfl).trans k8bp
  have e9rdx : reg st9.data .rdx = fb m0 + BitVec.ofNat 64 1936 :=
    (rv hm9 (v := .reg .r13) rfl).trans ((k8 .r13 rfl (by decide) (by decide)).trans h.r13)
  have hout := hfr9.whirIn_frame hl (o := 1936) (c := 512) (N' := rowsLeafStack) (by decide)
    (by decide) (by decide)
  have hPl : RowsLeafPre a q rows st9.data := by
    unfold RowsLeafPre
    simp only
    rw [e9rdi, e9rdx]
    have h40 : 2496 + rowsLeafStack ≤ eachRowNextStack := by decide
    exact ⟨hfr9.stackOk hl h40, rowsAt_of_fr c hfr9, c.rin.1.2, c.pin.1.2,
      NativeRustcVmX64.Transcript.apart_callee c.rin.2 hfr9.rsp0 hsp h40,
      NativeRustcVmX64.Transcript.apart_callee c.ain.2 hfr9.rsp0 hsp h40, c.ain.1.2,
      NativeRustcVmX64.Transcript.apart_callee c.pin.2 hfr9.rsp0 hsp h40,
      hout.1.1, hout.1.2, hout.2, frame_apart c c.rin (by decide), frame_apart c c.ain (by decide),
      frame_apart c c.pin (by decide)⟩
  refine call_then hpc9 hleaf hPl fun st10 hpc10 hrsp10 hq10 ↦ ?_
  obtain ⟨hrax10, hws10, hsame10, hsv10⟩ := hq10
  rw [e9rsi, UInt64.ofBitVec_toBitVec] at hrax10 hws10
  rw [e9rdx] at hws10 hsame10
  have hs10 : SameOutside st9.data.dmem st10.data.dmem
      (EachRow.Hit m0 2496 eachRowNextStack 1936 2448) :=
    EachRow.hit_of_call hl (by decide) (by decide) hfr9.rsp0 (N' := rowsLeafStack) (by decide)
      le_rfl (by decide) fun x hx ↦ hsame10 x fun h ↦ hx (h.elim
        (fun h ↦ .inl ⟨_, List.mem_singleton_self _, h⟩) .inr)
  have hfr10 : FR m0 8 st10.data :=
    EachRow.Fr.call hl (by decide) (by decide) hfr9 hrsp10 hsv10 hs10 (by decide)
  obtain ⟨d10, pc10⟩ := st10
  simp only at hpc10 hfr10 hs10 hsv10 hrax10 hws10
  subst hpc10
  rw [show k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b10Offset + b10.length =
    k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b11Offset from by
      rw [Nat.add_assoc, NativeRustcVmX64.Vm.EachRowOfNextLevel.b10_next]]
  have k10 : ∀ r, calleeSaved r = true → reg d10 r = reg d8 r := fun r hc ↦ by
    rw [sv hsv10 r hc]
    exact rv hm9 (v := .reg r) (by revert hc; cases r <;> decide)
  have hlow10 : Low m0 d10.dmem :=
    ((hlow8.keepR hs9 (hitR c le_rfl (by decide) (.inl le_rfl))).keepR hs10
      (hitR c (by decide) (by decide) (.inr ⟨le_rfl, by decide⟩)))
  have hbat10 : EWAt d10.dmem (bOf m0) (parOf rows m0 j) := by
    refine bat_hit c (by decide) (by decide) hs10 (bat_hit c le_rfl (by decide) hs9
      (bat_hit c (by decide) (by decide) hs8 (bat_hit c le_rfl (by decide) hs7 ?_)))
    rw [hd5]; exact h.bat
  -- `b11`: the leaf's `Some`
  obtain ⟨hwf11, hm11⟩ := frame_env c hfr10 0
  have hk11 : b11.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b11Offset) :=
    b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk11 run_b11 hwf11 (fun _ h ↦ by cases h) hm11 fun st11 hm11' hpc11 ↦ ?_
  have hd11 : st11.data.dmem = d10.dmem := hm11'.dmem_eq hwf11 rfl
  have hfr11 : FR m0 8 st11.data := hfr10.ofBlock hwf11 hm11' rfl (by decide)
  have hrax : (EachRow.envE m0 d10 2496 16 [] (fun _ ↦ 0) 0).regs .rax =
      (okWord (rows.leaf ((qsOf m0)[j]'hjq)).isSome).toBitVec := hrax10
  simp only [PcOk] at hpc11
  cases hlf : rows.leaf ((qsOf m0)[j]'hjq) with
  | none =>
    -- no leaf: the exit
    rw [hlf] at hrax
    split at hpc11
    · rw [show Labels.label NativeRustcVmX64.Vm.EachRowOfNextLevel.label_14 =
        Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b25Offset) from
        hp.label NativeRustcVmX64.Vm.EachRowOfNextLevel.label_14_at] at hpc11
      obtain ⟨d11, pc11⟩ := st11
      simp only at hpc11 hfr11
      subst hpc11
      exact exit_14 hp c hfr11 hjq hlf
    · rename_i hc
      exact absurd hc (by simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hrax, Option.isSome_none]; decide)
  | some ws =>
    rw [hlf] at hrax
    split at hpc11
    · rename_i hc
      exact absurd hc (by simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hrax, Option.isSome_some]; decide)
    obtain ⟨hwsz, hwsat⟩ := hws10 ws hlf
    have hwsle : ws.size ≤ maxLeafWords := leaf_size c.rowsAt hlf
    obtain ⟨d11, pc11⟩ := st11
    simp only at hpc11 hfr11 hd11 hm11'
    subst hpc11
    rw [show k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b11Offset + b11.length =
      k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b12Offset from by
        rw [Nat.add_assoc, NativeRustcVmX64.Vm.EachRowOfNextLevel.b11_next]]
    have e11 : ∀ r, calleeSaved r = true ∨ r = .rdx → reg d11 r = reg d10 r := fun r hr ↦
      rv hm11' (v := .reg r) (by rcases hr with hr | rfl <;> (try revert hr) <;> (try cases r) <;>
        decide)
    -- `b12`
    obtain ⟨hwf12, hm12⟩ := frame_env c hfr11 0
    have hk12 : b12.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b12Offset) :=
      b12_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine exec_then hk12 run_b12 hwf12 (fun _ h ↦ by cases h) hm12 fun st12 hm12' hpc12 ↦ ?_
    have hs12 : SameOutside d11.dmem st12.data.dmem
        (EachRow.Hit m0 2496 eachRowNextStack 120 128) :=
      EachRow.hit_of_block hl (by decide) (by decide) hm12' hwf12 (by decide)
    have hfr12 : FR m0 8 st12.data :=
      hfr11.step hl (by decide) (by decide)
        ((rv hm12' (v := .ptr 0 8) rfl).trans (EachRow.eval_ptr0 8)) (hm12'.kept hwf12) hs12
        (by decide)
    have hrbx11 : reg d11 .rbx = BitVec.ofNat 64 j := by
      rw [e11 .rbx (.inl rfl), k10 .rbx rfl, k8 .rbx rfl (by decide) (by decide)]; exact h.rbx
    have w120 : WordAt st12.data.dmem (fb m0 + BitVec.ofNat 64 120)
        (UInt64.ofBitVec (BitVec.ofNat 64 (j + 1))) := by
      have := NativeRustcVmX64.Transcript.wordAt_write hm12' (r := 0) (o := 120) rfl (by decide)
        (v := .bin .add .W64 (.reg .rbx) (.lit 1)) (by decide)
      rwa [show (Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval
          (EachRow.envE m0 d11 2496 16 [] (fun _ ↦ 0) 0) = BitVec.ofNat 64 (j + 1) by
        show reg d11 .rbx + BitVec.ofNat 64 1 = _
        rw [hrbx11, ← BitVec.ofNat_add]] at this
    have hmm12 : MidN rows m0 j st12.data.dmem :=
      ⟨(hd11 ▸ hlow10).keepR hs12 (hitR c (by decide) (by decide) (.inl (by decide))),
        bat_hit c (by decide) (by decide) hs12 (hd11 ▸ hbat10), w120⟩
    have e12 : ∀ r, (after b12 frameS).reg r = some (.reg r) → reg st12.data r = reg d11 r :=
      fun r hr ↦ rv hm12' (by rw [← after_eq run_b12]; exact hr)
    have hrax12 : reg st12.data .rax = BitVec.ofNat 64 (56 + 64 * 0) := rv hm12' (v := .lit 56) rfl
    have hleaf12 : WordsAt st12.data.dmem (fb m0 + BitVec.ofNat 64 1936) ws.toList := by
      refine EachRow.keep_frame hl (by decide) (by decide) hs12 (by decide) (.inr ⟨by decide, ?_⟩)
        (by rw [hd11]; exact hwsat)
      rw [NativeRustcVm.length_wordsBytes, Array.length_toList]
      have : maxLeafWords = 64 := rfl
      omega
    obtain ⟨d12, pc12⟩ := st12
    simp only [PcOk] at hpc12
    simp only at hfr12 hs12 e12 hrax12 hm12' hmm12 hleaf12
    subst hpc12
    rw [show k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b12Offset + b12.length =
      k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b13Offset from by
        rw [Nat.add_assoc, NativeRustcVmX64.Vm.EachRowOfNextLevel.b12_next]]
    -- `b13`
    refine clear_loop hp c (ms := d12) ?_ 15 0 d12 rfl (by decide) hfr12 hrax12 (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
    intro m14 hfr14 hs14 hk14
    have hlj : leafJ rows m0 j hjq = ws := by simp [leafJ, hlf]
    refine cont m14 ⟨hfr14, hjq, fun i hi hij ↦ ?_,
      hmm12.keep c (by decide) (by decide) (by decide) (by decide) hs14, ?_, by rw [hlj]; exact hwsle,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hij with hij | rfl
      · exact h.ok i hi hij
      · rw [hlf]; rfl
    · rw [hlj]
      refine EachRow.keep_frame hl (by decide) (by decide) hs14 (by decide) (.inr ⟨by decide, ?_⟩)
        hleaf12
      rw [NativeRustcVm.length_wordsBytes, Array.length_toList]
      have : maxLeafWords = 64 := rfl
      omega
    · rw [hlj, hk14 .rdx (by simp [keepL]), e12 .rdx rfl, e11 .rdx (.inr rfl)]
      exact hwsz
    · rw [hk14 .rbp (by simp [keepL]), e12 .rbp rfl, e11 .rbp (.inl rfl), k10 .rbp rfl]
      exact k8bp
    · rw [hk14 .rbx (by simp [keepL]), e12 .rbx rfl]; exact hrbx11
    · rw [hk14 .r14 (by simp [keepL]), rv hm12' (v := .bin .add .W64 (.lit 8) (.reg .r14)) rfl]
      show BitVec.ofNat 64 8 + reg d11 .r14 = _
      rw [e11 .r14 (.inl rfl), k10 .r14 rfl, k8r14, BitVec.add_comm,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    · rw [hk14 .r13 (by simp [keepL]), e12 .r13 rfl, e11 .r13 (.inl rfl), k10 .r13 rfl,
        k8 .r13 rfl (by decide) (by decide)]
      exact h.r13
    · rw [hk14 .r12 (by simp [keepL]), e12 .r12 rfl, e11 .r12 (.inl rfl), k10 .r12 rfl,
        k8 .r12 rfl (by decide) (by decide)]
      exact h.r12
    · rw [hk14 .r15 (by simp [keepL]), e12 .r15 rfl, e11 .r15 (.inl rfl), k10 .r15 rfl,
        k8 .r15 rfl (by decide) (by decide)]
      exact h.r15

end

end NativeRustcVmX64.Whir.EachRowOfNextLevel
