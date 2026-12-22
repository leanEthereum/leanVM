module

public import NativeRustcVmArm.Bus.AccumulateSide.Common

/-!
# `accumulate_side`: the entry

`b0` saves X19 to X30, retains its arguments, and branches on the number of framework
fingerprints to process (X22). The side layout and the caller's stack arguments may alias.

- `rs0`, `rsA`: the frame; the frame and the stack arguments.
- `matchA`, `wfA`, `Fr.blockA`: blocks of the frame that read the stack arguments.
- `holds_args`: the stack arguments are the entry's in a state of the frame.
- `A0`, `entry_spec`.
-/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm.Transcript (off)

public section

/-- The frame. -/
abbrev rs0 (m0 : MachineData) : List (BitVec 64 × Nat) := [(base m0 F, F)]

/-- The frame and the stack arguments. -/
abbrev rsA (m0 : MachineData) : List (BitVec 64 × Nat) := [(base m0 F, F + argsBytes)]

/-- The stack arguments' words. -/
@[expose] def DArgs : List (Sym × Nat) :=
  [(.load 0 368 8, 8), (.load 0 376 8, 9), (.load 0 384 8, 10), (.load 0 392 8, 11),
    (.load 0 400 8, 12), (.load 0 408 8, 13), (.load 0 416 8, 14), (.load 0 424 8, 15)]

/-- The entry: the argument registers, the stack arguments, the side layout's base. -/
def DE : List (Sym × Nat) :=
  [(.reg .X0, 0), (.reg .X1, 1), (.reg .X2, 2), (.reg .X3, 3), (.reg .X4, 4), (.reg .X5, 5),
    (.reg .X6, 6), (.reg .X7, 7)] ++ DArgs

/-- After `b0`. -/
@[expose] def DA : List (Sym × Nat) :=
  [(.reg .X19, 12), (.reg .X20, 7), (.reg .X21, 6), (.reg .X25, 3),
    (.reg .X27, 13), (.reg .X28, 14), (.reg .X4, 4), (.reg .X2, 2),
    (.load 0 40 8, 0), (.load 0 96 8, 12), (.load 0 104 8, 2), (.load 0 112 8, 13),
    (.load 0 136 8, 1), (.load 0 144 8, 5), (.load 0 152 8, 4)]

/-- `b0`'s three computed registers. -/
@[expose] def DA' : List (Sym × Nat) := [(.reg .X22, 19), (.reg .X26, 17)]

theorem base_args (m0 : MachineData) (k : Nat) :
    base m0 F + BitVec.ofNat 64 (F + k) = m0.regs.SP.toBitVec + BitVec.ofNat 64 k := by
  rw [← NativeRustcVm.addr_add_add, base_add_eq]

section
variable [Labels] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData}

theorem F_le (h : Pre L rows bl Fm SL m0) : F ≤ m0.regs.SP.toNat := by
  exact Nat.le_trans (by decide : F ≤ N) h.stack.2.1

theorem N_le (h : Pre L rows bl Fm SL m0) : N ≤ m0.regs.SP.toNat := h.stack.2.1

theorem argsReadable (h : Pre L rows bl Fm SL m0) : Readable m0 m0.regs.SP.toBitVec argsBytes :=
  (h.inputOk (m0.regs.SP.toBitVec, 64) (by simp [inputs])).1.1

theorem argsNW (h : Pre L rows bl Fm SL m0) : m0.regs.SP.toBitVec.toNat + argsBytes ≤ 2 ^ 64 :=
  (argsReadable h).2

omit [Labels] in
theorem sp_toNat (m : MachineData) : m.regs.SP.toNat = m.regs.SP.toBitVec.toNat := rfl

omit [Labels] in
/-- A stack argument's word read in a state whose bytes there are the entry's. -/
theorem argLoad {st : MachineData} (rest : List (BitVec 64 × Nat)) (k : Nat)
    (hs : ∀ i < 8, st.dmem.get? (m0.regs.SP.toBitVec + BitVec.ofNat 64 (k + i)) =
      m0.dmem.get? (m0.regs.SP.toBitVec + BitVec.ofNat 64 (k + i))) (vars : Nat → BitVec 64) :
    (Env.ofMachine st ((base m0 F, F + argsBytes) :: rest) vars).load 0 (F + k) 8 =
      (stackArg m0 k).toBitVec := by
  rw [load_eq_wordOf]
  simp only [Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
    Env.ofMachine_mem0]
  rw [base_args]
  unfold stackArg
  rw [NativeRustcVm.wordOf_congr (d := m0.dmem) fun i hi ↦ by
    rw [NativeRustcVm.addr_add_add]; exact hs i hi]

/-- The stack arguments' words where the bytes there are the entry's. -/
theorem holds_args_of {st : MachineData} (rest : List (BitVec 64 × Nat))
    (hsame : ∀ k, k + 8 ≤ argsBytes → ∀ i < 8,
      st.dmem.get? (m0.regs.SP.toBitVec + BitVec.ofNat 64 (k + i)) =
        m0.dmem.get? (m0.regs.SP.toBitVec + BitVec.ofNat 64 (k + i))) :
    Holds ((base m0 F, F + argsBytes) :: rest) (sv m0) DArgs st := by
  have e : ∀ k, k + 8 ≤ argsBytes →
      tval ((base m0 F, F + argsBytes) :: rest) st (.load 0 (F + k) 8) =
      stackArg m0 k := fun k hk ↦ by
    unfold tval
    show UInt64.ofBitVec ((Env.ofMachine st _).load 0 (F + k) 8) = _
    rw [argLoad rest k (hsame k hk)]
  intro p hp
  simp only [DArgs, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e 0 (by native_decide)
  · exact e 8 (by native_decide)
  · exact e 16 (by native_decide)
  · exact e 24 (by native_decide)
  · exact e 32 (by native_decide)
  · exact e 40 (by native_decide)
  · exact e 48 (by native_decide)
  · exact e 56 (by native_decide)

/-- **The stack arguments** in a state of the frame. -/
theorem holds_args (h : Pre L rows bl Fm SL m0) {st : MachineData}
    (hfr : Fr m0 F N slots keep (outs m0) st) : Holds (rsA m0) (sv m0) DArgs st := by
  refine holds_args_of [] fun k hk i hi ↦ h.input_kept ?_
    (x := (m0.regs.SP.toBitVec, 64)) (i := k + i) (by simp [inputs]) (by
      change k + i < 64
      change k + 8 ≤ 64 at hk
      omega)
  intro q hq
  exact hfr.same q (fun he ↦ hq (he.elim .inr (fun ho ↦ .inl (.inr ho))))

/-- The frame and the stack arguments: mapped, not wrapping. -/
theorem mappedA (h : Pre L rows bl Fm SL m0) {d : DataMem} (hk : Kept m0.dmem d) :
    NativeRustcVm.Mapped d (base m0 F) (F + argsBytes) ∧ NoWrap (base m0 F) (F + argsBytes) := by
  have hFl := F_le h
  have hb := base_toNat (m0 := m0) (F := F) hFl
  have hsp := sp_toNat m0
  have hNW := argsNW h
  refine ⟨fun i hi ↦ hk _ ?_, by unfold NoWrap; rw [hb]; omega⟩
  by_cases hi' : i < F
  · exact (Bus.frame_mapped h.stack (by native_decide)).1 i hi'
  · have := (argsReadable h).1 (i - F) (by omega)
    rwa [← base_add_eq (m0 := m0) (F := F), NativeRustcVm.addr_add_add,
      show F + (i - F) = i by omega] at this

theorem wfA (h : Pre L rows bl Fm SL m0) {st : MachineData} (hk : Kept m0.dmem st.dmem) :
    (Env.ofMachine st (rsA m0)).WF :=
  Env.wf_of ⟨mappedA h hk, trivial⟩ (List.pairwise_singleton _ _)

theorem matchA (h : Pre L rows bl Fm SL m0) {st : MachineData}
    (hsp : st.regs.SP.toBitVec = base m0 F) :
    Match (Env.ofMachine st (rsA m0)) sA st :=
  match_ofMachine (sregions := [(F + argsBytes, true)]) (regions := rsA m0)
    ⟨rfl, fun _ ↦ Bus.base_aligned h.stack (by native_decide) rfl, trivial⟩
    (by simp only [Sym.eval, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some,
          Option.getD_some]; rw [hsp]; simp)
    trivial trivial trivial trivial

end

/-- **A block of the frame reading the stack arguments**: its writes in the frame, not the
slots. -/
theorem Fr.blockA [Labels] {m0 m m' : MachineData} {Nn A : Nat} {outs' : BitVec 64 → Prop}
    {rs : List (BitVec 64 × Nat)} {S : SState}
    (h : Fr m0 F Nn slots keep outs' m) (hN : Nn ≤ m0.regs.SP.toNat) (hFN : F ≤ Nn)
    (hm : Match (Env.ofMachine m ((base m0 F, F + A) :: rs)) S m')
    (hwf : (Env.ofMachine m ((base m0 F, F + A) :: rs)).WF) (hsp : S.sp = .ptr 0 0)
    (hmem : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F ∧
      ∀ p ∈ slots, w.off + w.n ≤ p.1 ∨ p.1 + 8 ≤ w.off) :
    Fr m0 F Nn slots keep outs' m' := by
  have hFnw := base_noWrap (m0 := m0) (F := F) (by omega)
  have hNnw := base_noWrap (m0 := m0) (F := Nn) hN
  refine h.step (W := Written (Env.ofMachine m ((base m0 F, F + A) :: rs)) S) ?_ (fun r hr ↦ ?_)
    (hm.kept hwf) (hm.sameOutside hwf) (fun q hq ↦ ?_) ?_
  · apply UInt64.toBitVec_inj.mp
    rw [hm.sp, hsp, h.sp]
    simp [Sym.eval]
  · cases hr
  · obtain ⟨w, hw, b, sz, hbr, h1, h2⟩ := hq
    obtain ⟨hr, hn, -⟩ := hmem w hw
    rw [hr] at hbr
    cases hbr
    left
    rw [Sym.inRange_iff hNnw, base_toNat hN]
    rw [base_toNat (by omega)] at h1 h2
    omega
  · intro p hp i hi hq
    obtain ⟨w, hw, b, sz, hbr, h1, h2⟩ := hq
    obtain ⟨hr, hn, hsl⟩ := hmem w hw
    rw [hr] at hbr
    cases hbr
    have hp8 := hsl p hp
    have hF8 := slots_le p hp
    rw [NativeRustcVm.addr_add_add] at h1 h2
    rw [NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hFnw; omega)] at h1 h2
    rcases hp8 with h | h <;> omega

/-! ## The entry -/

/-- The first prologue fragment reads the side layout, but not the caller's stack arguments. -/
abbrev rsE (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(base m0 F, F), (m0.regs.X7.toBitVec, busLayoutBytes)]

section
variable [Labels] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData}

theorem holds_entry : Holds (rsA m0) (sv m0) DE m0 := by
  refine Holds.append (fun p hp ↦ ?_) (holds_args_of _ fun _ _ _ _ ↦ rfl)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end

section
variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

private theorem frameworkCount (h : Pre L rows bl Fm SL m0) :
    (sv m0 17).toNat = SL.framework.size := by
  have hw := NativeRustcVm.wordOf_of_wordAt h.sl.framework.2.1
  change (NativeRustcVm.wordOf m0.dmem (off m0.regs.X7.toBitVec 8)).toNat = _
  rw [hw, Nat.toUInt64, UInt64.toNat_ofNat_of_lt']
  exact Nat.lt_of_le_of_lt h.sl.framework.1 (by native_decide)

private theorem match_prologue (h : Pre L rows bl Fm SL m0) :
    Match (Env.ofMachine m0 (rsE m0)) s0a m0 :=
  match_ofMachine (sregions := [(368, true), (968, false)]) (regions := rsE m0)
    ⟨rfl, fun _ ↦ Bus.base_aligned h.stack (by native_decide) rfl, rfl, nofun, trivial⟩
    (Bus.env0_sp [_]) ⟨by simp [Sym.eval, rsE]; rfl, trivial⟩ trivial trivial trivial

set_option maxHeartbeats 600000 in
theorem entry_spec (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {R : MachineState → Prop}
    (cont : ∀ st,
      Fr m0 F N slots keep (outs m0) st.data →
      SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 N) N) →
      Holds (rsA m0) (sv m0) (DA ++ DA') st.data →
      st.data.regs.X23 = sv m0 18 →
      st.pc = Host.addrOf (k + if min SL.framework.size (nA m0) = 0 then b8Offset else b1Offset) →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hsl := (h.inputOk (m0.regs.X7.toBitVec, busLayoutBytes) (by simp [inputs])).1
  have hwf : (Env.ofMachine m0 (rsE m0)).WF :=
    Bus.wf_frame2 h.stack (by native_decide) (fun _ hx ↦ hx) hsl.1 hsl.2
  have hin := b0_in_code.trans hp.1 (by simp [b0])
  rw [b0_split] at hin
  obtain ⟨ha, hb⟩ := hin.append
  refine exec_then ha run_b0a hwf (match_prologue h) fun st hm hpc ↦ ?_
  have hclean : Fr m0 F N slots keep (fun _ ↦ False) st.data :=
    Bus.Fr.ofPrologue' (A := 0) h.stack.2.1 (by native_decide) hm hwf rfl (by native_decide)
      slots_le (by native_decide) (fun _ hx ↦ nomatch hx)
  have hfr : Fr m0 F N slots keep (outs m0) st.data :=
    ⟨hclean.sp, hclean.keep, hclean.slots,
      NativeRustcVm.SameOutside.mono hclean.same (fun _ he ↦ he.elim .inl False.elim),
      hclean.kept⟩
  have hregs : Holds (rsA m0) (sv m0)
      [(.reg .X0, 0), (.reg .X1, 1), (.reg .X2, 2), (.reg .X3, 3), (.reg .X4, 4),
        (.reg .X5, 5), (.reg .X6, 6), (.reg .X7, 7), (.reg .X8, 17)] st.data := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals unfold tval; simp only [Sym.eval, Env.ofMachine_regs]
    all_goals apply UInt64.toBitVec_inj.mp
    · exact hm.regs .X0 (.reg .X0) rfl
    · exact hm.regs .X1 (.reg .X1) rfl
    · exact hm.regs .X2 (.reg .X2) rfl
    · exact hm.regs .X3 (.reg .X3) rfl
    · exact hm.regs .X4 (.reg .X4) rfl
    · exact hm.regs .X5 (.reg .X5) rfl
    · exact hm.regs .X6 (.reg .X6) rfl
    · exact (hm.regs .X7 (.ptr 1 0) rfl).trans (by simp [Sym.eval, rsE, sv])
    · refine (hm.regs .X8 (.load 1 8 8) rfl).trans ?_
      change (Env.ofMachine m0 (rsE m0)).load 1 8 8 = _
      rw [load_eq_wordOf]
      rfl
  let D : List (Sym × Nat) := [(.reg .X0, 0), (.reg .X1, 1), (.reg .X2, 2), (.reg .X3, 3), (.reg .X4, 4),
    (.reg .X5, 5), (.reg .X6, 6), (.reg .X7, 7), (.reg .X8, 17)]
  have hd : Holds (rsA m0) (sv m0) (D ++ DArgs) st.data :=
    Holds.append hregs (holds_args h hfr)
  have hcount := frameworkCount h
  have hlt : (sv m0 17).toNat < 4 := by rw [hcount]; exact Nat.lt_succ_of_le h.sl.framework.1
  have hpc' : st.pc = Host.addrOf (k + b0Offset + b0a.length) := hpc
  obtain ⟨m, pc⟩ := st
  change pc = _ at hpc'
  subst pc
  clear hpc
  have hwfb := wfA h hfr.kept
  refine exec_then hb run_b0b hwfb (matchA h hfr.sp) fun st' hm' hc ↦ ?_
  have hf' := Fr.blockA hfr h.stack.2.1 (by native_decide) hm' hwfb rfl (by native_decide)
  have hclean' := Fr.blockA hclean h.stack.2.1 (by native_decide) hm' hwfb rfl (by native_decide)
  let he := Env.ofMachine m (rsA m0)
  have hx8 : (Sym.reg .X8).eval he = (sv m0 17).toBitVec := by
    change (m.regs.getXReg .X8).toBitVec = _
    rw [Holds.reg hregs (r := .X8) (i := 17) (by native_decide)]
  have hx7 : (Sym.reg .X7).eval he = (sv m0 7).toBitVec := by
    change (m.regs.getXReg .X7).toBitVec = _
    rw [Holds.reg hregs (r := .X7) (i := 7) (by native_decide)]
  have hn : (Sym.load 0 376 8).eval he = (sv m0 9).toBitVec :=
    Holds.load (holds_args h hfr) (by native_decide)
  have hsmall : SBool.eval he (.cmp .ult .W64 (.reg .X8) (.lit 4)) = true := by
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
    change decide (((Sym.reg .X8).eval he).toNat < 4) = true
    rw [hx8, UInt64.toNat_toBitVec]
    exact decide_eq_true hlt
  have h26 : (Sym.ite (.cmp .ult .W64 (.reg .X8) (.lit 4)) (.reg .X8) (.lit 0)).eval he =
      (sv m0 17).toBitVec := by
    change (if SBool.eval he _ then (Sym.reg .X8).eval he else 0#64) = _
    rw [hsmall, hx8]
    rfl
  let sel := Sym.ite (.cmp .ult .W64 (.reg .X8) (.lit 4)) (.reg .X8) (.lit 0)
  let n := Sym.load 0 376 8
  have h22 : (Sym.ite (.cmp .ult .W64 n sel) n sel).eval he = (sv m0 19).toBitVec := by
    change (if SBool.eval he (.cmp .ult .W64 n sel) then n.eval he else sel.eval he) = _
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
    change (if decide ((n.eval he).toNat < (sel.eval he).toNat) then n.eval he else sel.eval he) = _
    rw [hn, show sel.eval he = _ from h26]
    change (if decide ((stackArg m0 8).toNat < (sv m0 17).toNat) then
      (stackArg m0 8).toBitVec else (sv m0 17).toBitVec) =
        (if (stackArg m0 8).toNat < (sv m0 17).toNat then stackArg m0 8 else sv m0 17).toBitVec
    by_cases ht : (stackArg m0 8).toNat < (sv m0 17).toNat
    · rw [ite_eq_left ht, decide_eq_true ht]
      rfl
    · rw [ite_eq_right ht, decide_eq_false ht]
      rfl
  have hc' : (sv m0 19).toNat = min SL.framework.size (nA m0) := by
    change (if (stackArg m0 8).toNat < (sv m0 17).toNat then
      stackArg m0 8 else sv m0 17).toNat = _
    split <;> simp only [nA] <;> omega
  have hh : Holds (rsA m0) (sv m0) (DA ++ DA') st'.data := by
    refine Holds.append (Holds.after (sz := [432]) rfl hd hm'
      (by decide : trackOk [432] _ (D ++ DArgs) DA = true)) ?_
    intro p hp
    simp only [DA', List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · have hreg := hm'.regs .X22 _ rfl
      exact UInt64.toBitVec_inj.mp (hreg.trans h22)
    · have hreg := hm'.regs .X26 _ rfl
      exact UInt64.toBitVec_inj.mp (hreg.trans h26)
  have h23 : st'.data.regs.X23 = sv m0 18 := by
    apply UInt64.toBitVec_inj.mp
    change (st'.data.regs.getXReg .X23).toBitVec = _
    rw [hm'.regs .X23 _ rfl]
    change (if SBool.eval he (.cmp .ult .W64 (.reg .X8) (.lit 4)) then
        (Sym.bin .add .W64 (.reg .X7) (.lit 16)).eval he else 8#64) = _
    rw [hsmall]
    change (BinOp.add.apply .W64 ((Sym.reg .X7).eval he) 16#64) = _
    rw [hx7]
    change (BinOp.add.apply .W64 m0.regs.X7.toBitVec 16#64) = (m0.regs.X7 + 16).toBitVec
    simp only [BinOp.apply, low_W64, ext_W64, UInt64.toBitVec_add]
    rfl
  refine cont st' hf' (NativeRustcVm.SameOutside.mono hclean'.same
    (fun _ he ↦ he.elim id False.elim)) hh h23 ?_
  have hbr : SBool.eval he (.cmp .eq .W64 (.ite (.cmp .ult .W64 n sel) n sel) (.lit 0)) =
      decide (min SL.framework.size (nA m0) = 0) := by
    simp only [SBool.eval, CmpOp.apply, low_W64]
    change ((Sym.ite (.cmp .ult .W64 n sel) n sel).eval he == 0#64) = _
    rw [h22, ← hc']
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro heq
      simpa using congrArg BitVec.toNat heq
    · intro heq
      apply BitVec.eq_of_toNat_eq
      simpa using heq
  change st'.pc = (if _ then _ else _) at hc
  rw [hbr] at hc
  have hfall : k + b0Offset + b0a.length + b0b.length = k + b1Offset :=
    by rw [Nat.add_assoc, Nat.add_assoc]; rfl
  have hzero := hp.label (j := b8Offset) label_4_at
  by_cases hz : min SL.framework.size (nA m0) = 0 <;> simpa [hz, hfall, hzero] using hc

end

end

end NativeRustcVmArm.Bus.AccumulateSide
