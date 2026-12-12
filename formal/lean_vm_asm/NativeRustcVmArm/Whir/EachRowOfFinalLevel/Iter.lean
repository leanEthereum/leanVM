module

public import NativeRustcVmArm.Code.Vm.EachRowOfFinalLevel.Names
public import NativeRustcVmArm.Code.Vm.FoldRow.Names
public import NativeRustcVmArm.Code.Vm.LanesOf.Names
public import NativeRustcVmArm.Code.Vm.Memset.Names
public import NativeRustcVmArm.Code.Vm.NovelEval.Names
public import NativeRustcVmArm.Code.Vm.RowsLeaf.Names
public import NativeRustcVmArm.Code.Vm.SubspaceAtTable.Names
public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.IterC

/-!
# `each_row` with `final_level`'s closure: an iteration

At `.LEachRowOfFinalLevel_3` (`Inv j`): `b5` reads query `j` and clears the leaf at 536
(`memset`); `b6` calls `Rows::leaf` on it; `b7` checks its `Some` (else the outcome `false`);
`b8` clears the lanes and calls `lanes_of` on the leaf into the lanes at 1048; then `iterB`,
`iterC` (`iter_step`).
-/

namespace NativeRustcVmArm.Whir.EachRowOfFinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.EachRowOfFinalLevel
open NativeRustcVmArm.Ring (Fr base)
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {j : Nat}

/-- Query `j`, as the entry's memory holds it. -/
theorem query_word (hpre : EachRowFinalPre a q rows m0) {m : MachineData} (hfr : FR m0 m)
    (hj : j < (qsOf m0).size) :
    NativeRustcVm.wordOf m.dmem (m0.regs.X1.toBitVec + BitVec.ofNat 64 (8 * j)) =
      (qsOf m0)[j]'hj := by
  have hsz : (qsOf m0).size = m0.regs.X2.toNat := qs_size
  have hs := input_same' hpre hfr (pre_sin hpre)
  rw [NativeRustcVm.wordOf_congr (d := m0.dmem) fun i hi ↦ by
    rw [NativeRustcVm.addr_add_add]; exact hs _ (by omega)]
  simp [qsOf, eachRowArgs, wordSlice]

/-- A change in `[x, x + n)` of the frame's `[536, 2352)`: in `HitF`. -/
theorem hit_of_range (hpre : EachRowFinalPre a q rows m0) {d d' : Mem 64} {o n : Nat}
    (ho : 536 ≤ o) (hon : o + n ≤ 2352)
    (hs : SameOutside d d' (InRange (fb m0 + BitVec.ofNat 64 o) n)) : SameOutside d d' (HitF m0) :=
  fun x hx ↦ hs x fun h ↦ hx (by
    show EachRow.Hit m0 2448 eachRowFinalStack 536 2352 x
    rw [(lay hpre).hit_iff]
    have := (lay hpre).frame_toNat (o := o) (by omega)
    have hlt := m0.regs.SP.toNat_lt
    have hS : 3680 ≤ m0.regs.SP.toNat := hpre.1.1.2.1
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact absurd h (Nat.not_lt_zero _)
    have h' : InRange (fb m0 + BitVec.ofNat 64 o) n x := h
    rw [Sym.inRange_iff (by rw [this]; omega), this] at h'
    omega)

variable [Host] {k : Nat}

/-- **An iteration**: from the invariant before query `j`, the exit or the invariant before query
`j + 1`. -/
theorem iter_step (hp : Placed code k)
    (hmemset : Spec (label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hleaf : Spec (label NativeRustcVmArm.Vm.RowsLeaf.entryLabel) (RowsLeafPre a q rows)
      (RowsLeafPost rows))
    (hlanes : Spec (label NativeRustcVmArm.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost)
    (hfold : Spec (label NativeRustcVmArm.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost)
    (hsat : Spec (label NativeRustcVmArm.Vm.SubspaceAtTable.entryLabel) SubspaceAtTablePre
      SubspaceAtTablePost)
    (hnov : Spec (label NativeRustcVmArm.Vm.NovelEval.entryLabel) NovelEvalPre NovelEvalPost)
    (hpre : EachRowFinalPre a q rows m0) {m : MachineData} (h : Inv rows m0 j m)
    (cont : ∀ m', Inv rows m0 (j + 1) m' →
      Eventually (step1 Host.exe) (Done rows m0)
        ⟨m', Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b5Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0)
      ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b5Offset)⟩ := by
  have hl := lay hpre
  have hstk := hpre.1.1
  have hS : 3680 ≤ m0.regs.SP.toNat := hstk.2.1
  have hqin := pre_sin hpre
  have hsz : (qsOf m0).size = m0.regs.X2.toNat := qs_size
  have hjq := h.hj
  have hbt : (fb m0).toNat = m0.regs.SP.toNat - 2448 := hl.base_F
  -- `b5`: query `j`, `memset`
  let qa := m0.regs.X1.toBitVec + BitVec.ofNat 64 (8 * j)
  have hqnw : m0.regs.X1.toBitVec.toNat + 8 * m0.regs.X2.toNat ≤ 2 ^ 64 := hqin.1.2
  have hqa : qa.toNat = m0.regs.X1.toBitVec.toNat + 8 * j :=
    NativeRustcVm.toNat_add_ofNat (by omega)
  have hfq : Apart (fb m0) 2448 qa 8 := by
    have := Ring.apart_frame (F := 2448) hstk.2.1 (by decide) hqin.2
    unfold Apart at this ⊢
    have hbt' : (base m0 2448).toNat = m0.regs.SP.toNat - 2448 := hl.base_F
    rw [hbt'] at this
    rw [hqa, hbt]
    omega
  let env5 := Env.ofMachine m [(fb m0, 2448), (qa, 8)]
  have hwf5 : env5.WF :=
    Env.wf_of ⟨⟨fun i hi ↦ h.fr.kept _ (Ring.frame_mapped hstk (by decide) i hi),
        Ring.base_noWrap (by omega)⟩,
      ⟨fun i hi ↦ by
        rw [NativeRustcVm.addr_add_add]
        exact h.fr.kept _ (hqin.1.1 _ (by omega)), show qa.toNat + 8 ≤ 2 ^ 64 by omega⟩, trivial⟩
      (List.pairwise_pair.mpr hfq)
  have hm5 : Match env5 headS m :=
    match_ofMachine ⟨rfl, fun _ ↦ Ring.frame_aligned hstk (by decide) rfl, rfl,
        fun h ↦ absurd h (by decide), trivial⟩
      (by rw [h.fr.sp]; simp [Sym.eval]) trivial trivial trivial
      ⟨by
        show (m.regs.getXReg .X23).toBitVec = qa + BitVec.ofInt 64 0
        rw [h.x23]
        simp [qa], trivial⟩
  have hk5 : b5.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b5Offset) :=
    b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk5 run_b5 hwf5 hm5 fun st5 hm5' hpc5 ↦ ?_
  have hs5 : SameOutside m.dmem st5.data.dmem (HitF m0) :=
    EachRow.hit_of_block hl hm5' hwf5 (by decide)
  have hd5 : st5.data.dmem = m.dmem := hm5'.dmem_eq hwf5 rfl
  have k5 : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X24, .X26, .X27],
      st5.data.regs.getXReg r = m.regs.getXReg r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (rv hm5' rfl).trans rfl
  have hq : st5.data.regs.getXReg .X28 = (qsOf m0)[j]'hjq := by
    refine (rv hm5' (r := .X28) rfl).trans ?_
    show UInt64.ofBitVec (env5.load 1 0 8) = _
    rw [Ring.load_eq_wordOf]
    show NativeRustcVm.wordOf m.dmem (qa + BitVec.ofNat 64 0) = _
    rw [NativeRustcVm.addr_add_zero]
    exact query_word hpre h.fr hjq
  have hx23 : (st5.data.regs.getXReg .X23).toBitVec =
      m0.regs.X1.toBitVec + BitVec.ofNat 64 (8 * (j + 1)) := by
    refine (hm5'.regs .X23 _ rfl).trans ?_
    sym_simp
    show (m.regs.getXReg .X23).toBitVec + _ = _
    rw [h.x23, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hmid5 : Mid rows m0 j st5.data :=
    ⟨EachRow.fr_hit hl h.fr (Match.sp_eq hm5 hm5' rfl) (hm5'.kept hwf5) hs5 slots_ok,
      hd5 ▸ h.low, hjq, h.ok,
      (k5 .X26 (by simp)).trans h.x26, hx23, (k5 .X27 (by simp)).trans h.x27,
      (k5 .X19 (by simp)).trans h.x19, (k5 .X20 (by simp)).trans h.x20,
      (k5 .X21 (by simp)).trans h.x21, (k5 .X22 (by simp)).trans h.x22,
      (k5 .X24 (by simp)).trans h.x24, hq⟩
  have e5x0 : st5.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 536 :=
    (hm5'.regs .X0 _ rfl).trans (EachRow.eval_ptr0 _ _ _ _ 536)
  have e5x2 : st5.data.regs.X2.toNat = 512 := by
    rw [← UInt64.toNat_toBitVec, show st5.data.regs.X2.toBitVec = _ from hm5'.regs .X2 _ rfl]; rfl
  have hP5 : MemsetPre st5.data := by
    unfold MemsetPre
    rw [e5x0, e5x2]
    exact (whirIn_frame hpre hmid5.fr (N' := 0) (by decide) (by decide) (by decide)).1
  refine call_then hpc5 hmemset hP5 fun ⟨d6, pc6⟩ hpc6 ⟨_, _, hsame6, hsv6⟩ ↦ ?_
  simp only at hpc6
  subst hpc6
  rw [e5x0, e5x2] at hsame6
  have hmid6 : Mid rows m0 j d6 :=
    hmid5.call hpre (hit_of_range hpre (by decide) (by decide) hsame6) hsv6
  -- `b6`: `Rows::leaf`
  obtain ⟨hwf6, hm6⟩ := frame_env hpre hmid6.fr
  have hk6 : b6.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b6Offset) :=
    b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  rw [show k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b5Offset + b5.length =
      k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b6Offset by
    rw [Nat.add_assoc, NativeRustcVmArm.Vm.EachRowOfFinalLevel.b5_next]]
  refine exec_then hk6 run_b6 hwf6 hm6 fun st7 hm7 hpc7 ↦ ?_
  have hmid7 : Mid rows m0 j st7.data := hmid6.block hm6 hm7 hwf6 rfl rfl (by decide)
  have e7x0 : st7.data.regs.X0 = m0.regs.X3 := (rv hm7 (r := .X0) rfl).trans hmid6.x22
  have e7x1 : st7.data.regs.X1 = (qsOf m0)[j]'hjq := (rv hm7 (r := .X1) rfl).trans hmid6.x28
  have e7x2 : st7.data.regs.X2.toBitVec = fb m0 + BitVec.ofNat 64 536 :=
    (hm7.regs .X2 _ rfl).trans (EachRow.eval_ptr0 _ _ _ _ 536)
  have hout := whirIn_frame hpre hmid7.fr (o := 536) (c := 8 * maxLeafWords) (N' := 0)
    (by decide) (by decide) (by decide)
  have hP7 : RowsLeafPre a q rows st7.data := by
    unfold RowsLeafPre
    rw [e7x0, e7x2]
    exact ⟨hmid7.fr.stackOk hstk (by decide) (by decide), rowsAt_of_fr hpre hmid7.fr,
      (pre_rin hpre).1.2, (pre_qin hpre).1.2, (pre_ain hpre).1.2, hout.1.1, hout.1.2,
      frame_apart hpre (pre_rin hpre) (by decide) (by decide),
      frame_apart hpre (pre_ain hpre) (by decide) (by decide),
      frame_apart hpre (pre_qin hpre) (by decide) (by decide)⟩
  refine call_then hpc7 hleaf hP7 fun ⟨d8, pc8⟩ hpc8 ⟨htag, hws, hsame8, hsv8⟩ ↦ ?_
  simp only at hpc8
  subst hpc8
  rw [e7x1] at htag hws
  rw [e7x2] at hws hsame8
  have hmid8 : Mid rows m0 j d8 :=
    hmid7.call hpre (hit_of_range hpre (by decide) (by decide) hsame8) hsv8
  -- `b7`: the leaf's `Some`
  obtain ⟨hwf8, hm8⟩ := frame_env hpre hmid8.fr
  have hk7 : b7.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b7Offset) :=
    b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
  rw [show k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b6Offset + b6.length =
      k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b7Offset by
    rw [Nat.add_assoc, NativeRustcVmArm.Vm.EachRowOfFinalLevel.b6_next]]
  refine exec_then hk7 run_b7 hwf8 hm8 fun st9 hm9 hpc9 ↦ ?_
  simp only [PcOk] at hpc9
  sym_simp at hpc9
  simp only [Env.ofMachine_regs] at hpc9
  have htag' : d8.regs.getXReg .X0 = okWord (rows.leaf ((qsOf m0)[j]'hjq)).isSome := htag
  simp only [htag'] at hpc9
  cases hlf : rows.leaf ((qsOf m0)[j]'hjq) with
  | none =>
    -- no leaf: the outcome `false`
    simp only [hlf, Option.isSome_none, okWord, Bool.false_eq_true, ↓reduceIte] at hpc9
    rw [show Labels.label NativeRustcVmArm.Vm.EachRowOfFinalLevel.label_9 =
        Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b17Offset) from
      hp.label (j := NativeRustcVmArm.Vm.EachRowOfFinalLevel.b17Offset)
        NativeRustcVmArm.Vm.EachRowOfFinalLevel.label_9_at] at hpc9
    have hfr9 : FR m0 st9.data := Ring.Fr.ofBlock hmid8.fr hm8 hm9 hwf8 rfl rfl rfl (by simp)
    obtain ⟨d, pc⟩ := st9
    simp only at hpc9
    have hpc9' : pc = Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b17Offset) := by
      rw [hpc9, ite_eq_left (by decide)]
    subst hpc9'
    exact exit_step hp hpre hfr9 false (EachRow.all_false hjq (by
      show (rows.leaf _).elim false _ = false
      rw [hlf]; rfl))
  | some ws =>
  simp only [hlf, Option.isSome_some, okWord, ↓reduceIte] at hpc9
  obtain ⟨hx1, hwsAt⟩ := hws ws hlf
  have hwsz : ws.size ≤ 64 := by
    rw [EachRow.leaf_size hlf]; exact (pre_rows hpre).width_le
  -- `b8`: `lanes_of`
  have hk8 : b8.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b8Offset) :=
    b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpc9' : st9.pc = Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b8Offset) := by
    rw [hpc9, ite_eq_right (by decide), Nat.add_assoc, NativeRustcVmArm.Vm.EachRowOfFinalLevel.b7_next]
  refine exec_at hk8 (exec_after run_b7 run_b8) hwf8 hpc9' hm9 fun st10 hm10 hpc10 ↦ ?_
  have hl10 : EachRow.Lay m0 2448 eachRowFinalStack 1048 2072 := ⟨by decide, by decide, by decide, hS⟩
  have hs10 : SameOutside d8.dmem st10.data.dmem (EachRow.Hit m0 2448 eachRowFinalStack 1048 2072) :=
    EachRow.hit_of_block hl10 hm10 hwf8 (by decide)
  have hs10' : SameOutside d8.dmem st10.data.dmem (HitF m0) := fun x hx ↦ hs10 x fun h' ↦ hx (by
    show EachRow.Hit m0 2448 eachRowFinalStack 536 2352 x
    rw [hl.hit_iff]; rw [hl10.hit_iff] at h'; omega)
  have hmid10 : Mid rows m0 j st10.data :=
    ⟨EachRow.fr_hit hl hmid8.fr (Match.sp_eq hm8 hm10 rfl) (hm10.kept hwf8) hs10' slots_ok,
      hmid8.low.keep hl hs10', hjq, hmid8.ok,
      by rw [(rv hm10 (r := .X26) rfl).trans rfl]; exact hmid8.x26,
      by rw [(rv hm10 (r := .X23) rfl).trans rfl]; exact hmid8.x23,
      by rw [(rv hm10 (r := .X27) rfl).trans rfl]; exact hmid8.x27,
      by rw [(rv hm10 (r := .X19) rfl).trans rfl]; exact hmid8.x19,
      by rw [(rv hm10 (r := .X20) rfl).trans rfl]; exact hmid8.x20,
      by rw [(rv hm10 (r := .X21) rfl).trans rfl]; exact hmid8.x21,
      by rw [(rv hm10 (r := .X22) rfl).trans rfl]; exact hmid8.x22,
      by rw [(rv hm10 (r := .X24) rfl).trans rfl]; exact hmid8.x24,
      by rw [(rv hm10 (r := .X28) rfl).trans rfl]; exact hmid8.x28⟩
  have hws10 : WordsAt st10.data.dmem (fb m0 + BitVec.ofNat 64 536) ws.toList := by
    refine EachRow.keep_frame hl10 hs10 (.inl ?_) hwsAt
    rw [NativeRustcVm.length_wordsBytes, Array.length_toList]
    omega
  have e10x0 : st10.data.regs.X0 = m0.regs.X0 := (rv hm10 (r := .X0) rfl).trans hmid8.x24
  have e10x1 : st10.data.regs.X1.toBitVec = fb m0 + BitVec.ofNat 64 536 :=
    (hm10.regs .X1 _ rfl).trans (EachRow.eval_ptr0 _ _ _ _ 536)
  have e10x2 : st10.data.regs.X2.toNat = ws.size := by
    rw [show st10.data.regs.X2 = d8.regs.X1 from (rv hm10 (r := .X2) rfl).trans rfl]
    exact hx1
  have e10x3 : st10.data.regs.X3.toBitVec = fb m0 + BitVec.ofNat 64 1048 :=
    (hm10.regs .X3 _ rfl).trans (EachRow.eval_ptr0 _ _ _ _ 1048)
  have hP10 : LanesOfPre st10.data := by
    unfold LanesOfPre
    rw [e10x1, e10x2, e10x3]
    refine ⟨hwsz, whirIn_frame hpre hmid10.fr (by omega) (by decide) (by decide),
      whirIn_frame hpre hmid10.fr (by decide) (by decide) (by decide), Or.inr ?_⟩
    rw [hl.frame_toNat (by decide), hl.frame_toNat (by decide)]
    have hlb : lanesBytes = 1024 := rfl
    omega
  refine call_then hpc10 hlanes hP10 fun ⟨d11, pc11⟩ hpc11 ⟨hn11, hew, hch, hsv⟩ ↦ ?_
  simp only at hpc11
  subst hpc11
  have hrow : wordSlice st10.data (fb m0 + BitVec.ofNat 64 536) ws.size = ws := by
    unfold wordSlice
    have := NativeRustcVm.wordsOf_of_wordsAt hws10
    rw [Array.length_toList] at this
    rw [this, Array.toArray_toList]
  simp only [e10x0, e10x1, e10x2, e10x3, hrow] at hn11 hew hch
  have hls : (lanesOf m0.regs.X0.toNat ws).size ≤ 64 := by
    have := EachRow.lanesOf_size_le m0.regs.X0.toNat ws
    omega
  have hs11 : SameOutside st10.data.dmem d11.dmem (HitF m0) :=
    EachRow.hit_of_call hl hmid10.fr.sp (N' := 0) (o := 1048) (n := 1024) (by decide) (by decide)
      (by decide) hch
  have hmid11 := hmid10.call hpre hs11 hsv
  have hx0 : d11.regs.X0 = (lanesOf m0.regs.X0.toNat ws).size.toUInt64 :=
    UInt64.toNat_inj.mp (by rw [hn11, natCast_toUInt64_toNat (by omega)])
  have hew' : EWsAt d11.dmem (fb m0 + BitVec.ofNat 64 1048) (lanesOf m0.regs.X0.toNat ws).toList :=
    hew
  rw [show k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b8Offset + b8.length =
      k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b9Offset by
    rw [Nat.add_assoc, NativeRustcVmArm.Vm.EachRowOfFinalLevel.b8_next]]
  exact iterB (lanes := lanesOf m0.regs.X0.toNat ws) hp hfold hsat hpre hmid11 hls hx0 hew'
    fun m' hmid hF hW ↦
    iterC hp hnov hpre hmid hlf hF hW cont

end

end NativeRustcVmArm.Whir.EachRowOfFinalLevel
