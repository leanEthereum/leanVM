module

public import NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Code.Vm.EachRowOfNextLevel.Names
public import NativeRustcVmArm.Code.Vm.FoldRow.Names
public import NativeRustcVmArm.Code.Vm.Kmul.Names
public import NativeRustcVmArm.Code.Vm.LanesOf.Names
public import NativeRustcVmArm.Code.Vm.Memset.Names
public import NativeRustcVmArm.Code.Vm.NovelEval.Names
public import NativeRustcVmArm.Code.Vm.RowsLeaf.Names
public import NativeRustcVmArm.Code.Vm.SubspaceAtTable.Names
public import NativeRustcVmArm.Whir.EachRowOfNextLevel.IterD
public import NativeRustcVmArm.Whir.RowsMove

/-!
# `each_row` with `next_level`'s closure: an iteration

At `.LEachRowOfNextLevel_5` (`Inv j`): `b8` reads query `j` and clears the leaf at 600
(`memset`); `b9` calls `Rows::leaf` on it; `b10` checks its `Some` (else the exit `exit_none`);
`b11` clears the lanes and calls `lanes_of` on the leaf into the lanes at 1112; then `iterB`,
`iterC`, `iterD` (`iter_step`), the batched value gaining query `j`'s term (`parOf_succ`).
-/

namespace NativeRustcVmArm.Whir.EachRowOfNextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.EachRowOfNextLevel
open NativeRustcVmArm.Ring (Fr base)
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {j : Nat}

/-- **Query `j`'s term**, added to the batched value. -/
theorem parOf_succ (hj : j < (qsOf m0).size) {ws : Array UInt64}
    (hlf : rows.leaf ((qsOf m0)[j]'hj) = some ws) :
    parOf rows m0 (j + 1) = parOf rows m0 j + (qwOf m0).getD j 0 *
      (foldRow (lanesOf m0.regs.X0.toNat ws) ((qsOf m0)[j]'hj) (eachRowArgs m0).2 +
        EW.scale ((subspaceAtTable (tableOf m0) ((qsOf m0)[j]'hj)).getD m0.regs.X4.toNat 0)
          (novelEval (highOf m0) (subspaceAtTable (tableOf m0) ((qsOf m0)[j]'hj)))) := by
  unfold parOf
  rw [EachRow.nextPartial_succ]
  unfold EachRow.nextTerm
  rw [show (leafWords rows m0).getD j #[] = ws by simp [leafWords, Array.getD, hj, hlf],
    show (qsOf m0).getD j 0 = (qsOf m0)[j] by simp [Array.getD, hj]]

/-- **The rows**, unchanged in a body. -/
theorem rowsAt_of_fr (hpre : EachRowNextPre a q rows m0) {m : MachineData} (hfr : FR m0 m) :
    RowsAt m.dmem m0.regs.X3.toBitVec a q rows := by
  have c := ctx hpre
  have hr := input_same' hpre hfr c.rin c.brows
  have ha := input_same' hpre hfr c.ain c.barea
  have hq := input_same' hpre hfr c.pin c.bpos
  refine Levels.rowsAt_move c.rowsAt (fun i hi u hu ↦ ?_) ha hq
  refine NativeRustcVm.Transcript.bytesAt_congr hu fun t ht ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at ht
  rw [off, NativeRustcVm.addr_add_add]
  exact (hr _ (by have : rowsBytes = 48 := rfl; omega))

/-- Query `j`'s address, as the executor computes it. -/
theorem qAddr_eval [Labels] {env : Env} (j : Nat)
    (h19 : env.regs .X19 = j.toUInt64.toBitVec) :
    qAddr.eval env = env.regs .X22 + BitVec.ofNat 64 (8 * j) := by
  simp only [qAddr, Sym.eval, BinOp.apply, UnOp.apply, Sym.low_W64, Sym.ext_W64, h19]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.apply_mem_extend, BitVec.unsigned, Int.shiftLeft_eq, BitVec.toNat_ofInt]
  omega

/-- Query `j`, as the entry's memory holds it. -/
theorem query_word (hpre : EachRowNextPre a q rows m0) {m : MachineData} (hfr : FR m0 m)
    (hj : j < (qsOf m0).size) :
    NativeRustcVm.wordOf m.dmem (m0.regs.X1.toBitVec + BitVec.ofNat 64 (8 * j)) =
      (qsOf m0)[j]'hj := by
  have hsz : (qsOf m0).size = m0.regs.X2.toNat := qs_size
  have hs := input_same' hpre hfr (ctx hpre).qin (ctx hpre).bq
  rw [NativeRustcVm.wordOf_congr (d := m0.dmem) fun i hi ↦ by
    rw [NativeRustcVm.addr_add_add]; exact hs _ (by omega)]
  simp [qsOf, eachRowArgs, wordSlice]

/-- The frame's bytes `[o, o + c)` are apart from an input. -/
theorem frame_apart (hpre : EachRowNextPre a q rows m0) {x : BitVec 64} {n : Nat}
    (hin : WhirIn m0 x n eachRowNextStack) {o c : Nat} (hoc : o + c ≤ 2512) (ho : o < 2512) :
    Apart (fb m0 + BitVec.ofNat 64 o) c x n := by
  have hl := lay hpre
  have hstk := (ctx hpre).stk
  have := Ring.apart_frame (F := 2512) hstk.2.1 (by decide) hin.2
  unfold Apart at this ⊢
  have hbt : (base m0 2512).toNat = m0.regs.SP.toNat - 2512 := hl.base_F
  rw [hbt] at this
  rw [hl.frame_toNat ho]
  omega

/-- A change in `[x, x + n)` of the frame's `[600, 2416)`: in `HitN`. -/
theorem hit_of_range (hpre : EachRowNextPre a q rows m0) {d d' : Mem 64} {o n : Nat}
    (ho : 600 ≤ o) (hon : o + n ≤ 2416)
    (hs : SameOutside d d' (InRange (fb m0 + BitVec.ofNat 64 o) n)) : SameOutside d d' (HitN m0) :=
  fun x hx ↦ hs x fun h ↦ hx (by
    show EachRow.Hit m0 2512 eachRowNextStack 600 2416 x
    rw [(lay hpre).hit_iff]
    have := (lay hpre).frame_toNat (o := o) (by omega)
    have hlt := m0.regs.SP.toNat_lt
    have hS : 3744 ≤ m0.regs.SP.toNat := (ctx hpre).stk.2.1
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact absurd h (Nat.not_lt_zero _)
    have h' : InRange (fb m0 + BitVec.ofNat 64 o) n x := h
    rw [Sym.inRange_iff (by rw [this]; omega), this] at h'
    omega)

variable [Host] {k : Nat}

/-- **An iteration**: from the invariant before query `j`, an exit or the invariant before query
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
    (hkmul : Spec (label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hpre : EachRowNextPre a q rows m0) {m : MachineData} (h : Inv rows m0 j m)
    (cont : ∀ m', Inv rows m0 (j + 1) m' →
      Eventually (step1 Host.exe) (Done rows m0)
        ⟨m', Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b8Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0)
      ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b8Offset)⟩ := by
  have c := ctx hpre
  have hl := lay hpre
  have hstk := c.stk
  have hS : 3744 ≤ m0.regs.SP.toNat := hstk.2.1
  have hqin := c.qin
  have hsz : (qsOf m0).size = m0.regs.X2.toNat := qs_size
  have hjq := h.hj
  have hbt : (fb m0).toNat = m0.regs.SP.toNat - 2512 := hl.base_F
  -- `b8`: query `j`, `memset`
  let qa := m0.regs.X1.toBitVec + BitVec.ofNat 64 (8 * j)
  have hqnw : m0.regs.X1.toBitVec.toNat + 8 * m0.regs.X2.toNat ≤ 2 ^ 64 := hqin.1.2
  have hqa : qa.toNat = m0.regs.X1.toBitVec.toNat + 8 * j :=
    NativeRustcVm.toNat_add_ofNat (by omega)
  have hfq : Apart (fb m0) 2512 qa 8 := by
    have := Ring.apart_frame (F := 2512) hstk.2.1 (by decide) hqin.2
    unfold Apart at this ⊢
    have hbt' : (base m0 2512).toNat = m0.regs.SP.toNat - 2512 := hl.base_F
    rw [hbt'] at this
    rw [hqa, hbt]
    omega
  let env8 := Env.ofMachine m [(fb m0, 2512), (qa, 8)]
  have hwf8 : env8.WF :=
    Env.wf_of ⟨⟨fun i hi ↦ h.fr.kept _ (Ring.frame_mapped hstk (by decide) i hi),
        Ring.base_noWrap (by omega)⟩,
      ⟨fun i hi ↦ by
        rw [NativeRustcVm.addr_add_add]
        exact h.fr.kept _ (hqin.1.1 _ (by omega)), show qa.toNat + 8 ≤ 2 ^ 64 by omega⟩, trivial⟩
      (List.pairwise_pair.mpr hfq)
  have hx19 : env8.regs .X19 = j.toUInt64.toBitVec := by
    show (m.regs.getXReg .X19).toBitVec = _
    rw [h.x19]
  have hm8 : Match env8 queryS m :=
    match_ofMachine ⟨rfl, fun _ ↦ Ring.frame_aligned hstk (by decide) rfl, rfl,
        fun h ↦ absurd h (by decide), trivial⟩
      (by rw [h.fr.sp]; simp [Sym.eval]) trivial trivial trivial
      ⟨by
        show qAddr.eval env8 = qa + BitVec.ofInt 64 0
        rw [qAddr_eval j hx19]
        show (m.regs.getXReg .X22).toBitVec + _ = qa + BitVec.ofInt 64 0
        rw [h.x22]
        simp [qa], trivial⟩
  have hk8 : b8.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b8Offset) :=
    b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk8 run_b8 hwf8 hm8 fun st8 hm8' hpc8 ↦ ?_
  have hs8 : SameOutside m.dmem st8.data.dmem (HitN m0) :=
    EachRow.hit_of_block hl hm8' hwf8 (by decide)
  have hd8 : st8.data.dmem = m.dmem := hm8'.dmem_eq hwf8 rfl
  have k8 : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X27],
      st8.data.regs.getXReg r = m.regs.getXReg r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (rv hm8' rfl).trans rfl
  have hq : st8.data.regs.getXReg .X28 = (qsOf m0)[j]'hjq := by
    refine (rv hm8' (r := .X28) rfl).trans ?_
    show UInt64.ofBitVec (env8.load 1 0 8) = _
    rw [Ring.load_eq_wordOf]
    show NativeRustcVm.wordOf m.dmem (qa + BitVec.ofNat 64 0) = _
    rw [NativeRustcVm.addr_add_zero]
    exact query_word hpre h.fr hjq
  have hmid8 : Mid rows m0 j st8.data :=
    ⟨EachRow.fr_hit hl h.fr (Match.sp_eq hm8 hm8' rfl) (hm8'.kept hwf8) hs8 slots_ok,
      hd8 ▸ h.low, hjq, h.ok, hd8 ▸ h.bat,
      (k8 .X19 (by simp)).trans h.x19, (k8 .X20 (by simp)).trans h.x20,
      (k8 .X21 (by simp)).trans h.x21, (k8 .X22 (by simp)).trans h.x22,
      by rw [k8 .X23 (by simp)]; exact h.x23, by rw [k8 .X27 (by simp)]; exact h.x27, hq⟩
  have e8x0 : st8.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 600 :=
    (hm8'.regs .X0 _ rfl).trans (EachRow.eval_ptr0 _ _ _ _ 600)
  have e8x2 : st8.data.regs.X2.toNat = 512 := by
    rw [← UInt64.toNat_toBitVec, show st8.data.regs.X2.toBitVec = _ from hm8'.regs .X2 _ rfl]; rfl
  have hP8 : MemsetPre st8.data := by
    unfold MemsetPre
    rw [e8x0, e8x2]
    exact (whirIn_frame hpre hmid8.fr (N' := 0) (by decide) (by decide) (by decide)).1
  refine call_then hpc8 hmemset hP8 fun ⟨d9, pc9⟩ hpc9 ⟨_, _, hsame9, hsv9⟩ ↦ ?_
  simp only at hpc9
  subst hpc9
  rw [e8x0, e8x2] at hsame9
  have hmid9 : Mid rows m0 j d9 :=
    hmid8.call hpre (hit_of_range hpre (by decide) (by decide) hsame9) hsv9
  -- `b9`: `Rows::leaf`
  obtain ⟨hwf9, hm9⟩ := frame_env hpre hmid9.fr
  have hk9 : b9.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b9Offset) :=
    b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  rw [show k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b8Offset + b8.length =
      k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b9Offset by
    rw [Nat.add_assoc, NativeRustcVmArm.Vm.EachRowOfNextLevel.b8_next]]
  refine exec_then hk9 run_b9 hwf9 hm9 fun st10 hm10 hpc10 ↦ ?_
  have hmid10 : Mid rows m0 j st10.data := hmid9.block hm9 hm10 hwf9 rfl rfl (by decide)
  have e10x0 : st10.data.regs.X0 = m0.regs.X3 := (rv hm10 (r := .X0) rfl).trans hmid9.x21
  have e10x1 : st10.data.regs.X1 = (qsOf m0)[j]'hjq := (rv hm10 (r := .X1) rfl).trans hmid9.x28
  have e10x2 : st10.data.regs.X2.toBitVec = fb m0 + BitVec.ofNat 64 600 :=
    (hm10.regs .X2 _ rfl).trans (EachRow.eval_ptr0 _ _ _ _ 600)
  have hout := whirIn_frame hpre hmid10.fr (o := 600) (c := 8 * maxLeafWords) (N' := 0)
    (by decide) (by decide) (by decide)
  have hP10 : RowsLeafPre a q rows st10.data := by
    unfold RowsLeafPre
    rw [e10x0, e10x2]
    exact ⟨hmid10.fr.stackOk hstk (by decide) (by decide), rowsAt_of_fr hpre hmid10.fr,
      c.rin.1.2, c.pin.1.2, c.ain.1.2, hout.1.1, hout.1.2,
      frame_apart hpre c.rin (by decide) (by decide),
      frame_apart hpre c.ain (by decide) (by decide),
      frame_apart hpre c.pin (by decide) (by decide)⟩
  refine call_then hpc10 hleaf hP10 fun ⟨d11, pc11⟩ hpc11 ⟨htag, hws, hsame11, hsv11⟩ ↦ ?_
  simp only at hpc11
  subst hpc11
  rw [e10x1] at htag hws
  rw [e10x2] at hws hsame11
  have hmid11 : Mid rows m0 j d11 :=
    hmid10.call hpre (hit_of_range hpre (by decide) (by decide) hsame11) hsv11
  -- `b10`: the leaf's `Some`
  obtain ⟨hwf11, hm11⟩ := frame_env hpre hmid11.fr
  have hk10 : b10.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b10Offset) :=
    b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
  rw [show k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b9Offset + b9.length =
      k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b10Offset by
    rw [Nat.add_assoc, NativeRustcVmArm.Vm.EachRowOfNextLevel.b9_next]]
  refine exec_then hk10 run_b10 hwf11 hm11 fun st12 hm12 hpc12 ↦ ?_
  simp only [PcOk] at hpc12
  sym_simp at hpc12
  simp only [Env.ofMachine_regs] at hpc12
  have htag' : d11.regs.getXReg .X0 = okWord (rows.leaf ((qsOf m0)[j]'hjq)).isSome := htag
  simp only [htag'] at hpc12
  cases hlf : rows.leaf ((qsOf m0)[j]'hjq) with
  | none =>
    -- no leaf: `None`
    simp only [hlf, Option.isSome_none, okWord, Bool.false_eq_true, ↓reduceIte] at hpc12
    rw [show Labels.label NativeRustcVmArm.Vm.EachRowOfNextLevel.label_11 =
        Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b22Offset) from
      hp.label (j := NativeRustcVmArm.Vm.EachRowOfNextLevel.b22Offset)
        NativeRustcVmArm.Vm.EachRowOfNextLevel.label_11_at] at hpc12
    have hfr12 : FR m0 st12.data := Ring.Fr.ofBlock hmid11.fr hm11 hm12 hwf11 rfl rfl rfl (by simp)
    obtain ⟨d, pc⟩ := st12
    simp only at hpc12
    have hpc' : pc = Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b22Offset) := by
      rw [hpc12, ite_eq_left (by decide)]
    subst hpc'
    exact exit_none hp hpre hfr12 hjq hlf
  | some ws =>
  simp only [hlf, Option.isSome_some, okWord, ↓reduceIte] at hpc12
  obtain ⟨hx1, hwsAt⟩ := hws ws hlf
  have hwsz : ws.size ≤ 64 := by
    rw [EachRow.leaf_size hlf]; exact c.rowsAt.width_le
  -- `b11`: `lanes_of`
  have hk11 : b11.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b11Offset) :=
    b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpc12' : st12.pc = Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b11Offset) := by
    rw [hpc12, ite_eq_right (by decide), Nat.add_assoc,
      NativeRustcVmArm.Vm.EachRowOfNextLevel.b10_next]
  refine exec_at hk11 (exec_after run_b10 run_b11) hwf11 hpc12' hm12 fun st13 hm13 hpc13 ↦ ?_
  have hl13 : EachRow.Lay m0 2512 eachRowNextStack 1112 2136 :=
    ⟨by decide, by decide, by decide, hS⟩
  have hs13 : SameOutside d11.dmem st13.data.dmem
      (EachRow.Hit m0 2512 eachRowNextStack 1112 2136) :=
    EachRow.hit_of_block hl13 hm13 hwf11 (by decide)
  have hs13' : SameOutside d11.dmem st13.data.dmem (HitN m0) := fun x hx ↦ hs13 x fun h' ↦ hx (by
    show EachRow.Hit m0 2512 eachRowNextStack 600 2416 x
    rw [hl.hit_iff]; rw [hl13.hit_iff] at h'; omega)
  have hmid13 : Mid rows m0 j st13.data :=
    ⟨EachRow.fr_hit hl hmid11.fr (Match.sp_eq hm11 hm13 rfl) (hm13.kept hwf11) hs13' slots_ok,
      hmid11.low.keep hl hs13', hjq, hmid11.ok,
      bat_keep hpre hmid11.bat hs13' fun q h ↦ hl.hit_stack h,
      by rw [(rv hm13 (r := .X19) rfl).trans rfl]; exact hmid11.x19,
      by rw [(rv hm13 (r := .X20) rfl).trans rfl]; exact hmid11.x20,
      by rw [(rv hm13 (r := .X21) rfl).trans rfl]; exact hmid11.x21,
      by rw [(rv hm13 (r := .X22) rfl).trans rfl]; exact hmid11.x22,
      by rw [(rv hm13 (r := .X23) rfl).trans rfl]; exact hmid11.x23,
      by rw [(rv hm13 (r := .X27) rfl).trans rfl]; exact hmid11.x27,
      by rw [(rv hm13 (r := .X28) rfl).trans rfl]; exact hmid11.x28⟩
  have hws13 : WordsAt st13.data.dmem (fb m0 + BitVec.ofNat 64 600) ws.toList := by
    refine EachRow.keep_frame hl13 hs13 (.inl ?_) hwsAt
    rw [NativeRustcVm.length_wordsBytes, Array.length_toList]
    omega
  have hl72 : (Env.ofMachine d11 [(fb m0, 2512)]).load 0 72 8 = m0.regs.X0.toBitVec :=
    Ring.load_word (hmid11.fr.slots (72, .X0) (by simp [slots]))
  have e13x0 : st13.data.regs.X0 = m0.regs.X0 := (rv hm13 (r := .X0) rfl).trans
    (by show UInt64.ofBitVec ((Env.ofMachine d11 [(fb m0, 2512)]).load 0 72 8) = _; rw [hl72])
  have e13x1 : st13.data.regs.X1.toBitVec = fb m0 + BitVec.ofNat 64 600 :=
    (hm13.regs .X1 _ rfl).trans (EachRow.eval_ptr0 _ _ _ _ 600)
  have e13x2 : st13.data.regs.X2.toNat = ws.size := by
    rw [show st13.data.regs.X2 = d11.regs.X1 from (rv hm13 (r := .X2) rfl).trans rfl]
    exact hx1
  have e13x3 : st13.data.regs.X3.toBitVec = fb m0 + BitVec.ofNat 64 1112 :=
    (hm13.regs .X3 _ rfl).trans (EachRow.eval_ptr0 _ _ _ _ 1112)
  have hP13 : LanesOfPre st13.data := by
    unfold LanesOfPre
    rw [e13x1, e13x2, e13x3]
    refine ⟨hwsz, whirIn_frame hpre hmid13.fr (by omega) (by decide) (by decide),
      whirIn_frame hpre hmid13.fr (by decide) (by decide) (by decide), Or.inr ?_⟩
    rw [hl.frame_toNat (by decide), hl.frame_toNat (by decide)]
    have hlb : lanesBytes = 1024 := rfl
    omega
  refine call_then hpc13 hlanes hP13 fun ⟨d14, pc14⟩ hpc14 ⟨hn14, hew, hch, hsv⟩ ↦ ?_
  simp only at hpc14
  subst hpc14
  have hrow : wordSlice st13.data (fb m0 + BitVec.ofNat 64 600) ws.size = ws := by
    unfold wordSlice
    have := NativeRustcVm.wordsOf_of_wordsAt hws13
    rw [Array.length_toList] at this
    rw [this, Array.toArray_toList]
  simp only [e13x0, e13x1, e13x2, e13x3, hrow] at hn14 hew hch
  have hls : (lanesOf m0.regs.X0.toNat ws).size ≤ 64 := by
    have := EachRow.lanesOf_size_le m0.regs.X0.toNat ws
    omega
  have hs14 : SameOutside st13.data.dmem d14.dmem (HitN m0) :=
    EachRow.hit_of_call hl hmid13.fr.sp (N' := 0) (o := 1112) (n := 1024) (by decide) (by decide)
      (by decide) hch
  have hmid14 := hmid13.call hpre hs14 hsv
  have hx0 : d14.regs.X0 = (lanesOf m0.regs.X0.toNat ws).size.toUInt64 :=
    UInt64.toNat_inj.mp (by rw [hn14, natCast_toUInt64_toNat (by omega)])
  have hew' : EWsAt d14.dmem (fb m0 + BitVec.ofNat 64 1112) (lanesOf m0.regs.X0.toNat ws).toList :=
    hew
  rw [show k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b11Offset + b11.length =
      k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b12Offset by
    rw [Nat.add_assoc, NativeRustcVmArm.Vm.EachRowOfNextLevel.b11_next]]
  exact iterB (lanes := lanesOf m0.regs.X0.toNat ws) hp hfold hsat hpre hmid14 hls hx0 hew'
    fun m' hmid hF hW ↦
    iterC hp hnov hpre hmid hF hW fun m'' hmid' hF' h27 hr ↦
      iterD hp hkmul hmul hpre hmid' hF' h27 hr (by rw [hlf]; rfl) (parOf_succ hjq hlf) cont

end

end NativeRustcVmArm.Whir.EachRowOfNextLevel
