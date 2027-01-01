module

public import Bridge.NativeRustcVmArm.Code.Vm.ColumnKappas.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import NativeRustcVmArm.Layout.ColumnKappas.Exec
public import NativeRustcVmArm.Layout.Frame
public import NativeVm.Math.Layout

/-!
# `column_kappas` on AArch64

**`columnKappas_spec`**: rustc's `column_kappas(out, log_memory, log_bytecode, heights)`, placed
anywhere in the program, meets `ColumnKappasPre`/`ColumnKappasPost` given `memset`'s and
`memcpy`'s contracts. The function fills a `[usize; 262]` in its frame and copies it out. Column
`c`'s log-size comes from its source `srcOf c` (`colSym`), as in the model's `columnKappas`
(`NativeVm.Math.Layout.columnKappas_getD`, `kapF`): the first 71 columns are stored one by one
(`start`), the `KECCAK` table's 191, all of its height, four at a time (`turn`) but the last three
(`finish`).
-/

namespace NativeRustcVmArm.Layout.ColumnKappas

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ColumnKappas NativeVm.Model
open NativeVm.Math.Layout (kapF columnKappas_getD columnKappas_size')
open NativeRustcVm.Layout LeanVM.Protocol.Verifier
open NativeRustcVm (WordAt WordsAt addr_add_add addr_add_zero)

public section

/-! ## The sources -/

/-- A source's value: the memory's and the bytecode's log-sizes, `q_keccak`'s, a table's. -/
def srcNat (lm lb : Nat) (hs : Array Nat) : Nat → Nat
  | 0 => lm
  | 1 => lb
  | 2 => hs.getD 5 0 + 6
  | s => hs.getD (s - 3) 0

theorem kapF_eq (lm lb : Nat) (hs : Array Nat) (c : Nat) :
    kapF lm lb hs c = srcNat lm lb hs (srcOf c) := by
  unfold kapF srcOf
  rw [show bytecodeFinalCounters = 4 from rfl, show qkeccak = 5 from rfl]
  split_ifs <;> rfl

theorem srcOf_le (c : Nat) : srcOf c ≤ 8 := by
  unfold srcOf
  split_ifs <;> decide

/-- **A source's symbolic value** is its log-size. -/
theorem colSym_eval [Labels] {env : Env} {lm lb : UInt64} {hs : Array Nat}
    (h22 : env.regs .X22 = lm.toBitVec) (h21 : env.regs .X21 = lb.toBitVec)
    (hhs : ∀ t < 6, hs.getD t 0 = (env.load 1 (8 * t) 8).toNat) :
    ∀ s ≤ 8, UInt64.ofBitVec ((colSym s).eval env) = (srcNat lm.toNat lb.toNat hs s).toUInt64 := by
  intro s hs8
  apply UInt64.toNat_inj.mp
  rw [Nat.toUInt64, UInt64.toNat_ofNat']
  match s, hs8 with
  | 0, _ => simp [colSym, srcNat, Sym.eval, h22]
  | 1, _ => simp [colSym, srcNat, Sym.eval, h21]
  | 2, _ =>
    simp only [colSym, srcNat, Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    rw [UInt64.toNat_ofBitVec, BitVec.toNat_add, BitVec.toNat_ofNat, hhs 5 (by decide)]
  | t + 3, h =>
    simp only [colSym, srcNat, Sym.eval, Nat.add_sub_cancel, hhs t (by omega),
      UInt64.toNat_ofBitVec]
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm

/-! ## The state -/

/-- The six heights. -/
abbrev heights (m0 : MachineData) : Array Nat := natsOf m0 m0.regs.X3 nTables
/-- Column `c`'s log-size. -/
abbrev κ (m0 : MachineData) (c : Nat) : UInt64 :=
  (kapF m0.regs.X1.toNat m0.regs.X2.toNat (heights m0) c).toUInt64
/-- The frame's base, where the columns are filled. -/
abbrev fb (m0 : MachineData) : BitVec 64 := fbase m0 2160

/-- **The first `n` columns filled**: the frame, and the registers read from `b2` on. Nothing but
the stack is written yet. -/
structure Filled (m0 : MachineData) (n : Nat) (st : MachineData) : Prop where
  fr : Frame m0 2160 2160 slots (fun _ ↦ False) st
  x19 : st.regs.X19 = m0.regs.X0
  x23 : st.regs.X23.toBitVec = fb m0
  x10 : st.regs.X10 = κ m0 261
  cols : ∀ c < n, WordAt st.dmem (fb m0 + BitVec.ofNat 64 (8 * c)) (κ m0 c)

/-- The `KECCAK` table's columns have its height. -/
theorem κ_keccak (m0 : MachineData) {c : Nat} (hc : 71 ≤ c) : κ m0 c = κ m0 261 := by
  unfold κ
  rw [kapF_eq, kapF_eq, show srcOf c = 8 by unfold srcOf; split_ifs <;> omega]
  rfl

theorem fb_noWrap {m0 : MachineData} (hS : StackOk m0 2160) : NoWrap (fb m0) 2160 :=
  (Arrays.frame_ok hS (Nat.le_refl _)).2.1

/-- A part of the frame is in the stack. -/
theorem in_stack {m0 : MachineData} (hS : StackOk m0 2160) {o n : Nat} (hon : o + n ≤ 2160)
    {p : BitVec 64} (h : InRange (fb m0 + BitVec.ofNat 64 o) n p) :
    InRange (stackBelow m0 2160) 2160 p :=
  frame_in_stack hS (Nat.le_refl _) (NativeRustcVm.InRange.of_sub h (fb_noWrap hS) hon)

/-- A part of the array is off the slots. -/
theorem slots_off {m0 : MachineData} (hS : StackOk m0 2160) {o n : Nat} (hon : o + n ≤ lit% kappasBytes) :
    ∀ q ∈ slots, ∀ i < 8, ¬InRange (fb m0 + BitVec.ofNat 64 o) n
      (fb m0 + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 i) := fun q hq i hi ↦ by
  obtain ⟨h1, h2⟩ := (show ∀ q ∈ slots, lit% kappasBytes ≤ q.1 ∧ q.1 + 8 ≤ 2160 by decide) q hq
  rw [addr_add_add]
  exact NativeRustcVm.not_inRange_sub (fb_noWrap hS) (by omega) (by omega) (by omega)

/-- The frame is a region of every state that keeps the mapped bytes. -/
theorem frame_wf {m0 st : MachineData} (hS : StackOk m0 2160) (hk : Kept m0.dmem st.dmem) :
    (Env.ofMachine st [(fb m0, 2160)]).WF :=
  Arrays.wf_one (fun i hi ↦ hk _ ((Arrays.frame_ok hS (Nat.le_refl _)).1 i hi)) (fb_noWrap hS)

theorem frame_match [Labels] {m0 st : MachineData} (hS : StackOk m0 2160)
    (hsp : st.regs.SP.toBitVec = fb m0) : Match (Env.ofMachine st [(fb m0, 2160)]) frameS st :=
  match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned hS (Nat.le_refl _) rfl, trivial⟩
    (by rw [hsp]; simp [Sym.eval]) trivial trivial trivial trivial

/-! ## The blocks -/

variable [Host] {k : Nat}

theorem lbl_entry (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.ColumnKappas.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.ColumnKappas.b0Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.ColumnKappas.entryOffset) NativeRustcVmArm.Vm.ColumnKappas.entry_at

/-- **The prologue, `memset` and the first 71 columns** (`b0`, `b1`), to the loop's head. -/
theorem start (hp : Placed code k)
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {m0 : MachineData} (hpre : ColumnKappasPre m0) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.ColumnKappas.b2Offset) ∧
        s.data.regs.X8 = 0 ∧ Filled m0 71 s.data)
      ⟨m0, Host.addrOf (k + NativeRustcVmArm.Vm.ColumnKappas.b0Offset)⟩ := by
  obtain ⟨hS, -, -, hrh, hoh⟩ := hpre
  have nt : nTables = 6 := by
    unfold nTables
    rw [← Array.size_map (f := fun t ↦ (t.opcode, t.width)), NativeVm.Math.Layout.tablesW_shape]
    rfl
  have hS : StackOk m0 2160 := hS
  rw [nt] at hrh hoh
  obtain ⟨hwf, hm⟩ := Arrays.entry_match hS (F := 2160) (by decide) (by decide)
  -- `b0`: the prologue
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hsp, hw, hmem, hregs⟩ := after_eq run_b0 ▸ b0_frame
  have hf1 : Frame m0 2160 2160 slots (fun _ ↦ False) st1.data :=
    Frame.of_entry (rs := []) hS (Nat.le_refl _) hm1 hwf hsp hw hregs hmem
  have h0 : st1.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 568 :=
    (hm1.regs .X0 (.ptr 0 568) rfl).trans (by simp [Sym.eval, Arrays.frameEnv])
  have h2 : st1.data.regs.X2.toNat = 1528 := congrArg BitVec.toNat (hm1.regs .X2 _ rfl)
  -- `memset`
  have hrd := frame_readable hS (Nat.le_refl _) hf1 (o := 568) (k := 1528) (by decide)
  refine call_then hpc1 hms ⟨by rw [h0, h2]; exact hrd.1, by rw [h0, h2]; exact hrd.2⟩
    fun st2 hpc2 ⟨_, _, hsame2, hsv2⟩ ↦ ?_
  rw [h0, h2] at hsame2
  have hf2 := Frame.call hf1 hsame2 hsv2 (fun p h ↦ .inr (in_stack hS (by decide) h))
    (slots_off hS (by decide))
  have g19 : st2.data.regs.X19 = m0.regs.X0 := (hsv2.1 .X19 rfl).trans
    (UInt64.toBitVec_inj.mp (hm1.regs .X19 _ rfl))
  have g20 : st2.data.regs.X20 = m0.regs.X3 := (hsv2.1 .X20 rfl).trans
    (UInt64.toBitVec_inj.mp (hm1.regs .X20 _ rfl))
  have g21 : st2.data.regs.X21 = m0.regs.X2 := (hsv2.1 .X21 rfl).trans
    (UInt64.toBitVec_inj.mp (hm1.regs .X21 _ rfl))
  have g22 : st2.data.regs.X22 = m0.regs.X1 := (hsv2.1 .X22 rfl).trans
    (UInt64.toBitVec_inj.mp (hm1.regs .X22 _ rfl))
  have g23 : st2.data.regs.X23.toBitVec = fb m0 := by
    rw [show st2.data.regs.X23 = st1.data.regs.X23 from hsv2.1 .X23 rfl]
    exact (hm1.regs .X23 (.ptr 0 0) rfl).trans (by simp [Sym.eval, Arrays.frameEnv])
  -- `b1`: the first 71 columns
  have hfr := Arrays.frame_ok hS (Nat.le_refl 2160)
  have hwf2 : (Env.ofMachine st2.data [(fb m0, 2160), (m0.regs.X3.toBitVec, 48)]).WF :=
    Env.wf_of ⟨⟨fun i hi ↦ hf2.kept _ (hfr.1 i hi), hfr.2.1⟩,
      ⟨fun i hi ↦ hf2.kept _ (hrh.1 i hi), hrh.2⟩, trivial⟩ (List.pairwise_pair.mpr hoh.symm)
  have hmf : Match (Env.ofMachine st2.data [(fb m0, 2160), (m0.regs.X3.toBitVec, 48)]) fillS st2.data :=
    match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned hS (Nat.le_refl _) rfl, rfl, nofun, trivial⟩
      (by rw [hf2.sp]; simp [Sym.eval])
      ⟨(congrArg UInt64.toBitVec g20).trans (by simp [Sym.eval]), trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf2
    (hpc2.trans (by rw [Nat.add_assoc, b0_next])) hmf fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hk, hwr, hv⟩ := after_eq run_b1 ▸ b1_facts
  have hw3 := frame_write (lo := lit% kappasBytes) (slots := slots) hS (Nat.le_refl _) hm3 hwf2 hwr (by decide)
    (by decide)
  have hval := colSym_eval (env := Env.ofMachine st2.data [(fb m0, 2160), (m0.regs.X3.toBitVec, 48)])
    (hs := heights m0) (congrArg UInt64.toBitVec g22) (congrArg UInt64.toBitVec g21)
    (fun t ht ↦ by
      rw [show heights m0 = natsOf m0 m0.regs.X3 6 by simp only [heights, nt],
        natsOf_getD m0 _ ht, Arrays.load8_eq, UInt64.toNat_toBitVec]
      refine congrArg UInt64.toNat (NativeRustcVm.wordOf_congr fun i hi ↦ ?_)
      rw [addr_add_add]
      exact (hf2.same _ fun h ↦ h.elim id (Arrays.not_inRange_of_apart hoh hrh.2
        (Arrays.stack_noWrap hS) (by omega))).symm)
  refine .done _ ⟨hpc3.trans (by rw [Nat.add_assoc, b1_next]),
    UInt64.toBitVec_inj.mp (hm3.regs .X8 _ rfl),
    Frame.of_block hf2 hS (Nat.le_refl _) hmf hm3 hwf2 hk hw3.1 hw3.2, ?_, ?_, ?_, fun c hc ↦ ?_⟩
  · exact (UInt64.toBitVec_inj.mp (hm3.regs .X19 _ rfl)).trans g19
  · exact (hm3.regs .X23 _ rfl).trans g23
  · have h := hval 8 (by decide)
    rw [← hm3.regs .X10 (colSym 8) rfl, UInt64.ofBitVec_toBitVec] at h
    exact h
  · have h := Match.wordAt_write hm3 (r := 0) (o := 8 * c) rfl (by omega) (hv c hc)
    rwa [hval _ (srcOf_le c), ← kapF_eq] at h

/-- **A turn of the loop** (`b2`): columns `71 + 4 j` to `74 + 4 j`. -/
theorem turn (hp : Placed code k) {m0 : MachineData} (hS : StackOk m0 2160) {j : Nat} (hj : j < 47)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.ColumnKappas.b2Offset))
    (h8 : st.data.regs.X8 = (32 * j).toUInt64) (hI : Filled m0 (71 + 4 * j) st.data) :
    Eventually (step1 Host.exe) (fun s ↦
      (s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.ColumnKappas.b3Offset) ∧ Filled m0 259 s.data) ∨
      (j + 1 < 47 ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.ColumnKappas.b2Offset) ∧
        s.data.regs.X8 = (32 * (j + 1)).toUInt64 ∧ Filled m0 (71 + 4 * (j + 1)) s.data)) st := by
  have h8' : (st.data.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 (32 * j) :=
    congrArg UInt64.toBitVec h8
  have hrd := frame_readable hS (Nat.le_refl _) hI.fr (o := 568 + 32 * j) (k := 32) (by omega)
  have hwf := Arrays.wf_one hrd.1 hrd.2 (m := st.data)
  have hm : Match (Env.ofMachine st.data [(fb m0 + BitVec.ofNat 64 (568 + 32 * j), 32)]) quadS
      st.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl trivial trivial trivial ⟨by
      sym_simp
      simp only [Env.ofMachine_regs, Env.base_ofMachine_eq, List.getElem?_cons_zero,
        Option.map_some, Option.getD_some]
      rw [h8', show (st.data.regs.getXReg .X23).toBitVec = fb m0 from hI.x23, BitVec.ofNat_add,
        BitVec.add_comm (BitVec.ofNat 64 568), ← BitVec.add_assoc, BitVec.add_assoc (fb m0 + _),
        show BitVec.ofNat 64 568 + BitVec.ofInt 64 (-568) = 0#64 from rfl, BitVec.add_zero], trivial⟩
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hk, hw, hv⟩ := after_eq run_b2 ▸ b2_facts
  have hsame := same_of_region hm' hwf (r := 0) rfl hw
  have hI' : Filled m0 (71 + 4 * (j + 1)) st'.data := by
    refine ⟨Frame.of_region hI.fr hm hm' hwf hk hw (fun p h ↦ .inr (in_stack hS (by omega) h))
      (slots_off hS (by omega)), ?_, ?_, ?_, fun c hc ↦ ?_⟩
    · exact (UInt64.toBitVec_inj.mp (hm'.regs .X19 _ rfl)).trans hI.x19
    · exact (hm'.regs .X23 _ rfl).trans hI.x23
    · exact (UInt64.toBitVec_inj.mp (hm'.regs .X10 _ rfl)).trans hI.x10
    · by_cases hlt : c < 71 + 4 * j
      · refine Arrays.bytesAt_congr (hI.cols c hlt) fun i hi ↦ hsame _ ?_
        rw [NativeRustcVm.length_wordBytes] at hi
        rw [addr_add_add]
        exact NativeRustcVm.not_inRange_sub (fb_noWrap hS) (by omega) (by omega) (by omega)
      · have h := Match.wordAt_write hm' (r := 0) (o := 8 * (c - (71 + 4 * j))) rfl (by omega)
          (hv _ (by omega))
        rw [addr_add_add, show 568 + 32 * j + 8 * (c - (71 + 4 * j)) = 8 * c by omega] at h
        rw [κ_keccak m0 (by omega : 71 ≤ c), ← hI.x10]
        exact h
  have hc : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.reg .X8) (.lit 32)) (.lit 1504))).eval
      (Env.ofMachine st.data [(fb m0 + BitVec.ofNat 64 (568 + 32 * j), 32)]) =
      !decide (j + 1 = 47) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, Sym.low_W64, Sym.ext_W64,
      Env.ofMachine_regs, h8']
    exact (show ∀ j : Fin 47, (!(BitVec.ofNat 64 (32 * j.val) + BitVec.ofNat 64 32 ==
      BitVec.ofNat 64 1504)) = !decide (j.val + 1 = 47) by decide +kernel) ⟨j, hj⟩
  simp only [PcOk, hc] at hpc'
  by_cases hlast : j + 1 = 47
  · refine .done _ (.inl ⟨?_, ?_⟩)
    · rw [hpc']
      simp [hlast, Nat.add_assoc, b2_next]
    · rwa [hlast] at hI'
  · refine .done _ (.inr ⟨by omega, ?_, ?_, hI'⟩)
    · rw [hpc']
      simpa [hlast] using hp.label (j := NativeRustcVmArm.Vm.ColumnKappas.b2Offset) NativeRustcVmArm.Vm.ColumnKappas.label_1_at
    · apply UInt64.toBitVec_inj.mp
      have h := hm'.regs .X8 (.bin .add .W64 (.reg .X8) (.lit 32)) rfl
      sym_simp at h
      show (st'.data.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 (32 * (j + 1))
      rw [h, Env.ofMachine_regs, h8', ← BitVec.ofNat_add, Nat.mul_add]

/-- **The loop**: every column but the last three. -/
theorem loop (hp : Placed code k) {m0 : MachineData} (hS : StackOk m0 2160) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.ColumnKappas.b2Offset)) (h8 : st.data.regs.X8 = 0)
    (hI : Filled m0 71 st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.ColumnKappas.b3Offset) ∧
      Filled m0 259 s.data) st := by
  refine Sym.loop (fun n s ↦ ∃ j, j < 47 ∧ 47 - j = n ∧
      s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.ColumnKappas.b2Offset) ∧ s.data.regs.X8 = (32 * j).toUInt64 ∧
      Filled m0 (71 + 4 * j) s.data) (fun n s ⟨j, hj, hn, hpc, h8, hI⟩ ↦ ?_)
    ⟨0, by decide, rfl, hpc, h8, hI⟩
  refine Eventually.mono (turn hp hS hj hpc h8 hI) fun s h ↦ ?_
  rcases h with h | ⟨hlt, hpc', h8', hI'⟩
  · exact .inl h
  · exact .inr ⟨47 - (j + 1), by omega, j + 1, hlt, rfl, hpc', h8', hI'⟩

omit [Host] in
/-- A word of the bytes copied from `a` to `b`. -/
theorem wordAt_copied {d d' : DataMem} {a b : BitVec 64} {n o : Nat} {v : UInt64}
    (h : BytesAt d' b (NativeRustcArm.bytesOf d a n)) (ho : o + 8 ≤ n)
    (hw : WordAt d (a + BitVec.ofNat 64 o) v) : WordAt d' (b + BitVec.ofNat 64 o) v := fun i hi ↦ by
  have hg := hw i hi
  rw [NativeRustcVm.length_wordBytes] at hi
  rw [addr_add_add] at hg ⊢
  rw [h (o + i) (by simp only [NativeRustcArm.bytesOf, List.length_map, List.length_range]; omega)]
  simp only [NativeRustcArm.bytesOf, List.getElem_map, List.getElem_range, hg, Option.getD_some]

/-- **The last three columns, `memcpy` and the epilogue** (`b3`, `b4`). -/
theorem finish (hp : Placed code k)
    (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {m0 : MachineData} (hpre : ColumnKappasPre m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.ColumnKappas.b3Offset)) (hI : Filled m0 259 st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m0 ∧ ColumnKappasPost m0 s.data) st := by
  obtain ⟨hS, hro, hoo, -, -⟩ := hpre
  have hS : StackOk m0 2160 := hS
  have hfr := Arrays.frame_ok hS (Nat.le_refl 2160)
  -- `b3`: the last three columns
  have hwf := frame_wf hS hI.fr.kept
  have hm := frame_match hS hI.fr.sp
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hk, hw, hv⟩ := after_eq run_b3 ▸ b3_facts
  have hw1 := frame_write (lo := lit% kappasBytes) (slots := slots) hS (Nat.le_refl _) hm1 hwf
    (fun w h ↦ ⟨(hw w h).1, (hw w h).2.2⟩) (by decide) (by decide)
  have hf1 := Frame.of_block hI.fr hS (Nat.le_refl _) hm hm1 hwf hk hw1.1 hw1.2
  have hcol : ∀ c < lit% columnCountW, WordAt st1.data.dmem (fb m0 + BitVec.ofNat 64 (8 * c)) (κ m0 c) := by
    intro c hc
    by_cases hlt : c < 259
    · refine Arrays.bytesAt_congr (hI.cols c hlt) fun i hi ↦ hm1.get?_mem0 hwf ?_
      rw [NativeRustcVm.length_wordBytes] at hi
      rintro ⟨w, hw', b, sz, hb, h1, h2⟩
      obtain ⟨hr, hoff, -⟩ := hw w hw'
      rw [hr] at hb
      simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hnw : (fb m0).toNat + 2160 ≤ 2 ^ 64 := fb_noWrap hS
      rw [addr_add_add, Arrays.toNat_add_ofNat' (by omega)] at h1
      omega
    · have h := Match.wordAt_write hm1 (r := 0) (o := 2072 + 8 * (c - 259)) rfl (by omega)
        (hv _ (by omega))
      rw [show 2072 + 8 * (c - 259) = 8 * c by omega] at h
      rw [κ_keccak m0 (by omega : 71 ≤ c), ← hI.x10]
      exact h
  -- `memcpy`
  have g0 : st1.data.regs.X0 = m0.regs.X0 :=
    (UInt64.toBitVec_inj.mp (hm1.regs .X0 _ rfl)).trans hI.x19
  have g1 : st1.data.regs.X1.toBitVec = fb m0 :=
    (hm1.regs .X1 (.ptr 0 0) rfl).trans (by simp [Sym.eval])
  have g2 : st1.data.regs.X2.toNat = lit% kappasBytes := congrArg BitVec.toNat (hm1.regs .X2 _ rfl)
  have hap : Apart m0.regs.X0.toBitVec lit% kappasBytes (fb m0) lit% kappasBytes := by
    have h := apart_frame_sub hS (Nat.le_refl _) hoo (o := 0) (k := lit% kappasBytes) (by decide)
    rw [addr_add_zero] at h
    exact h.symm
  refine call_then hpc1 hmc (by
    unfold MemcpyPre
    rw [g0, g1, g2]
    exact ⟨fun i hi ↦ hf1.kept _ (hro.1 i hi), fun i hi ↦ hf1.kept _ (hfr.1 i (by omega)), hro.2,
      NativeRustcVm.NoWrap.mono (fb_noWrap hS) (by decide), hap⟩) fun st2 hpc2 ⟨_, hcp, hsame2, hsv2⟩ ↦ ?_
  rw [g0, g1, g2] at hcp
  rw [g0, g2] at hsame2
  have hf1' : Frame m0 2160 2160 slots (InRange m0.regs.X0.toBitVec kappasBytes) st1.data :=
    ⟨hf1.sp, hf1.frame, hf1.regs, fun p h ↦ hf1.same p fun hp ↦ h (hp.imp False.elim id), hf1.kept⟩
  have hf2 := Frame.call hf1' hsame2 hsv2 (fun _ h ↦ .inl h) fun q hq i hi h ↦ by
    have h2 := (show ∀ q ∈ slots, q.1 + 8 ≤ 2160 by decide) q hq
    rw [addr_add_add] at h
    exact Arrays.not_inRange_of_apart (NativeRustcVm.Apart.symm hoo) (Arrays.stack_noWrap hS) hro.2
      (show q.1 + i < 2160 by omega) h
  -- `b4`: the epilogue
  have hwf2 := frame_wf hS hf2.kept
  have hm2 := frame_match hS hf2.sp
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf2
    (hpc2.trans (by rw [Nat.add_assoc, b3_next])) hm2 fun st3 hm3 hpc3 ↦ ?_
  have hr := after_eq run_b4 ▸ b4_restores
  obtain ⟨hsv3, hx30⟩ := Frame.saved hf2 hm3 hwf2 (by simp [slots]) hr.1
  have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hr.2
  refine .done _ ⟨?_, ?_, fun p h ↦ by rw [hd]; exact hf2.same p h, hsv3⟩
  · simp only [PcOk] at hpc3
    exact hpc3.trans (by simp only [retOf, hx30])
  · rw [hd]
    unfold natWords
    rw [NativeRustcVm.wordsAt_iff]
    intro c hc
    have hc' : c < lit% columnCountW := by simpa [columnKappas_size'] using hc
    have h := wordAt_copied hcp (o := 8 * c) (by omega) (hcol c hc')
    have hc2 : c < (columnKappas m0.regs.X1.toNat m0.regs.X2.toNat (heights m0)).size := by
      rw [columnKappas_size']; exact hc'
    unfold κ at h
    rw [← columnKappas_getD _ _ _ hc'] at h
    simp only [Array.getD, hc2, dite_true] at h
    simpa using h

/-- **`column_kappas` meets its contract.** -/
theorem columnKappas_spec (hp : Placed code k)
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost) :
    Spec (Labels.label NativeRustcVmArm.Vm.ColumnKappas.entryLabel) ColumnKappasPre ColumnKappasPost := by
  intro m0 hpre
  rw [lbl_entry hp]
  refine Eventually.bind (start hp hms hpre) fun s1 ⟨hpc1, h8, hI1⟩ ↦ ?_
  refine Eventually.bind (loop hp hpre.1 hpc1 h8 hI1) fun s2 ⟨hpc2, hI2⟩ ↦ ?_
  exact finish hp hmc hpre hpc2 hI2

end

end NativeRustcVmArm.Layout.ColumnKappas
