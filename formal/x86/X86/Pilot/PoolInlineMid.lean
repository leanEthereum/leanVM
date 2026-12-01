module

public import X86.Pilot.PoolInlineFin
public import X86.Sym.Gf2
public meta import X86.Code.F.Stable_parallel_dispatch_b14088d6
public meta import X86.Sym

/-!
# `dispatch`'s inline path: the test and the call

`mid` (`w14`): `NUM_THREADS` read; the multithreaded path (directive 28) refuted by the inline condition
(`T < 2 || n < 2`); with no task to directive 197, else to the call (26) with `call(data, 0, n)`'s arguments.
`callReg_ok`: `callq *%rbx` pushes the return address and enters RBX. `from27`: after the task, `w27` and `fin`.
-/

namespace X86.Pilot.PoolInline

open X86 X86.Sym X86.Cfg X86.End X86.Pilot.DispatchKit X86.Pilot.PoolInlineWalks X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

/-- `callq *%rbx`. -/
def callRbxD : Directive := .instr (.regular .W64 .W64 (.call (.reg (.low .rbx .W64))))

theorem code26 : code.drop 26 = callRbxD :: code.drop 27 := by rfl

theorem or_ite_ne (a b : Bool) (h : a = true ∨ b = true) :
    (low .W8 (ext .W8 (low .W8 (if a = true then 1#64 else 0#64) ||| low .W8 (if b = true then 1#64 else 0#64))) ==
      low .W8 0#64) = false := by
  cases a <;> cases b
  · simp at h
  all_goals decide

theorem ult2 (x : BitVec 64) (h : x.toNat < 2) : BitVec.ult (low .W64 x) (low .W64 2#64) = true := by
  simp only [low_W64, BitVec.ult, decide_eq_true_eq]
  exact h

/-- The inline test fails on one thread or one task. -/
theorem inl_false [Labels] {E : Env} (h : (E.regs .rdi).toNat < 2 ∨ (E.load 1 0 8).toNat < 2) :
    (SBool.cmp .eq .W8 inl (.lit 0)).eval E = false := by
  simp only [SBool.eval, inl, Sym.eval, BinOp.apply, CmpOp.apply, Gf2.low8_replaceLow]
  exact or_ite_ne _ _ (h.imp (ult2 _) (ult2 _))

/-- `test %r14, %r14`'s zero flag. -/
theorem and0_eval [Labels] {E : Env} :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval E = (E.regs .r14 == 0) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, BitVec.and_self]
  rfl

/-- The 8 bytes a `push` of `x` stores, read back. -/
theorem loadInt_store8 (d : DataMem) (a x : BitVec 64) :
    Mem.loadInt (Mem.storeInt d a 8 x.toInt) a 8 = some (x.toNat : Int) := by
  have h : ∀ i < 8, (Mem.storeInt d a 8 x.toInt).get? (a + BitVec.ofNat 64 i) = some (byteOf x (0 + i)) := by
    intro i hi
    rw [get?_storeInt _ _ _ _ _ (by decide), BitVec.add_comm a, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_add]
    simp only [hi, ↓reduceIte]
    have := toBytes_setWidth x 8 i hi
    rwa [show x.setWidth (8 * 8) = x from BitVec.setWidth_eq x] at this
  rw [loadInt_of_get? _ _ 8 _ h, ofBytes_byteOf]
  congr 2
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt x.isLt

/-- At the call: the task's arguments, the frame, memory as at directive 14 (`d14`). -/
structure At26 [XHostV] (k : Nat) (m : MachineData) (d14 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 26)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  fs : st.data.regs.fsBase = m.regs.fsBase
  mem : st.data.dmem = d14
  rdi : reg st.data .rdi = reg m .rdx
  rsi : reg st.data .rsi = 0
  rdx : reg st.data .rdx = reg m .rdi
  rbx : reg st.data .rbx = reg m .rsi

/-- At the `movb $0, %fs:IN_TASK`: the frame. -/
structure At197 [XHostV] (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 197)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  fs : st.data.regs.fsBase = m.regs.fsBase

/-- The state `callq *%rbx` leaves from `d` at directive `j`: the return address pushed. -/
def pushed [XHostV] (k : Nat) (d : MachineData) : MachineData :=
  { d with regs := d.regs.set64 .rsp (rspOf d - 8#64),
           dmem := Mem.storeInt d.dmem (rspOf d - 8#64) 8 (Host.addrOf (k + 27)).toBitVec.toInt }

variable [XHostV]

theorem pushed_ret {k : Nat} (d : MachineData) : retOf (pushed k d) = Host.addrOf (k + 27) := by
  refine (retOf_of_loadInt ?_).trans (Int64.ofBitVec_toBitVec _)
  have h : rspOf (pushed k d) = rspOf d - 8#64 := by
    show (d.regs.set64 .rsp (rspOf d - 8#64)).get64 .rsp = _
    exact get64_set64_self _ _ _
  rw [h]
  exact loadInt_store8 _ _ _

/-- **`callq *%rbx`**: the return address pushed, RBX entered. -/
theorem callRbx_ok {k : Nat} (hp : Placed code k) {d : MachineData} (hmap : Mapped d.dmem (rspOf d - 8#64) 8) :
    Eventually stepX (fun st => st = ⟨pushed k d, Int64.ofBitVec (reg d .rbx)⟩) ⟨d, Host.addrOf (k + 26)⟩ := by
  apply X86.eventually_of_interpL (.of_instr (at_ hp code26) rfl) (at_ hp code26)
  show (@Operation.interp _ ⟨.W64⟩ .W64 (.call (.reg (.low .rbx .W64)))
    ⟨Host.addrOf (k + 26), Host.addrOf (k + 26 + 1)⟩
    d (fun s' => .done ⟨s', Host.addrOf (k + 26 + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  have hl : (Mem.loadInt d.dmem (rspOf d - 8#64) 8).isSome := loadInt_isSome_of_get? _ _ _ fun i hi => hmap i hi
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hl
  simp only [Operation.interp, RelRegOrMem.interp, MachineData.store]
  rw [Effects.All_require_write_access]
  have hy' : Mem.loadInt d.dmem (d.regs.get64 Reg64.rsp - Width.W64.bytesv) Width.W64.bytes = some y := hy
  rw [hy']
  show _ = _
  rw [get_low64]
  rfl

/-- **The test**: no task to directive 197, else to the call. -/
theorem mid [TrapHost] {k : Nat} (hp : Placed code k) (hx : ExtFs) {m : MachineData} (hg : Geo m)
    (hnum : Mapped m.dmem numThreadsAddr 8) (hnw : NoWrap numThreadsAddr 8) (hnB : Apart numThreadsAddr 8 (B m) 152)
    (hnI : ¬ InRange numThreadsAddr 8 (inTaskAddr m)) (hinl : numThreads m ≤ 1 ∨ nOf m ≤ 1) {st : MachineState}
    (h14 : At14 k m st) :
    Eventually stepX (fun st' => (nOf m = 0 ∧ At197 k m st' ∧ st'.data.dmem = st.data.dmem) ∨
      (0 < nOf m ∧ At26 k m st.data.dmem st')) st := by
  obtain ⟨d, pc⟩ := st
  have hpc := h14.pc
  dsimp only at hpc
  subst hpc
  have hBn := hg.nw
  have hBn' := hBn
  unfold NoWrap at hBn' hnw
  unfold Apart at hnB
  have hmapB : Mapped d.dmem (B m) 152 := Mapped.kept hg.map h14.cf.kept
  have hnum' : ∀ i < 8, d.dmem.get? (numThreadsAddr + BitVec.ofNat 64 i) =
      m.dmem.get? (numThreadsAddr + BitVec.ofNat 64 i) := fun i hi => h14.frame _ fun h => by
    have ha : (numThreadsAddr + BitVec.ofNat 64 i).toNat = numThreadsAddr.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases h with h | h
    · rw [inRange_iff (by omega), ha] at h
      omega
    · exact hnI (by rw [← h, inRange_iff (by omega), ha]; omega)
  have hmapN : Mapped d.dmem numThreadsAddr 8 := fun i hi => by rw [hnum' i hi]; exact hnum i hi
  let E := Env.ofMachine d [(B m, 152), (numThreadsAddr, 8)]
  have hwf : E.WF := by env_with [⟨hmapB, hBn⟩, ⟨hmapN, hnw⟩] [hnB]
  have hrsp : d.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := h14.rsp
  have hm : Match E S14 d := by
    match_with using [S14] [hrsp] []
    exact Env.base_eq rfl
  have hload : (E.load 1 0 8).toNat = numThreads m := by
    rw [load_eq (r := 1) rfl hmapN (by decide), BitVec.add_zero, numThreads, word, word,
      loadInt_congr (fun i hi => hnum' i hi)]
  ok_split w14_ok with h1k h1sp h1mem h1rg h2k h2sp h2di h2si h2dx h2mem h2rg
  refine walk_then_fs hx hp w14 hwf (by walk_ret) rfl hm ⟨fun _ ⟨_, hc, _⟩ _ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ hfs1 => ?_, fun ⟨d2, pc2⟩ ⟨hm2, hc2, hpc2⟩ hfs2 => ?_, trivial⟩
  · exfalso
    have h : (SBool.cmp .eq .W8 inl (.lit 0)).eval E = true := hc.1
    have hi : (E.regs .rdi).toNat < 2 ∨ (E.load 1 0 8).toNat < 2 := by
      rw [hload, show E.regs .rdi = reg d .rdi from rfl, h14.rdi]
      unfold nOf at hinl
      omega
    rw [inl_false hi] at h
    cases h
  · simp only [Stop.Ok] at hpc1
    subst hpc1
    dsimp only at hfs1 hm1
    have h0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval E = true := hc1.1
    rw [and0_eval, beq_iff_eq, show E.regs .r14 = reg d .r14 from rfl, h14.r14] at h0
    have hd1 : d1.dmem = d.dmem := Match.dmem_eq hm1 hwf h1mem
    refine .done _ (.inl ⟨by unfold nOf; rw [h0]; rfl, ⟨rfl, (reg_of hm1 h1sp).trans (eval_ptr (env := E) rfl 8),
      ⟨by rw [hd1]; exact h14.cf.words, hm1.df.trans h14.cf.df, by rw [hd1]; exact h14.cf.kept⟩,
      hfs1.trans h14.fs⟩, hd1⟩)
  · simp only [Stop.Ok] at hpc2
    subst hpc2
    dsimp only at hfs2 hm2
    have h0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval E = false := hc2.1
    rw [and0_eval, beq_eq_false_iff_ne, show E.regs .r14 = reg d .r14 from rfl, h14.r14] at h0
    have hd2 : d2.dmem = d.dmem := Match.dmem_eq hm2 hwf h2mem
    refine .done _ (.inr ⟨?_, ⟨rfl, (reg_of hm2 h2sp).trans (eval_ptr (env := E) rfl 8),
      ⟨by rw [hd2]; exact h14.cf.words, hm2.df.trans h14.cf.df, by rw [hd2]; exact h14.cf.kept⟩,
      hfs2.trans h14.fs, hd2, (reg_of hm2 h2di).trans h14.r13, reg_of hm2 h2si, (reg_of hm2 h2dx).trans h14.r14,
      (reg_all hm2 h2k (q := .rbx) (by simp)).trans h14.rbx⟩⟩)
    unfold nOf
    refine Nat.pos_of_ne_zero fun h => h0 ?_
    exact BitVec.eq_of_toNat_eq h

end

end X86.Pilot.PoolInline
