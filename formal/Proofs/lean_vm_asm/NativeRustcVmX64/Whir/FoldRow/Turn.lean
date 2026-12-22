module

public import NativeRustcVmX64.Whir.FoldRow.Inv
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names

namespace NativeRustcVmX64.Whir.FoldRow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.FoldRow
open NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (EWAt WordAt ewOf ewOf_of_ewAt)
open NativeRustcVmX64.Arrays (eval_reg eval_lit eval_load eval_mul eval_add eval_xor
  keepsRegs keepsAll freeRegs ewAt_of_writes ewArg_xor ew_add_comm load_word not_inRange_of_apart)

public section


private theorem pair_cert :
    keepsRegs pairS (after b9 pairS) (freeRegs slots) = true ∧
    (after b9 pairS).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after b9 pairS).mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
    (∀ w ∈ (after b9 pairS).mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 48 ≤ w.off)) ∧
    (∀ j < 8, findWrite 0 (72 + j) (after b9 pairS).mem =
      some (.bin .xor .W64 (.load 1 24 8) (.load 1 0 8), j)) ∧
    (∀ j < 8, findWrite 0 (80 + j) (after b9 pairS).mem =
      some (.bin .xor .W64 (.load 1 32 8) (.load 1 8 8), j)) ∧
    (∀ j < 8, findWrite 0 (88 + j) (after b9 pairS).mem =
      some (.bin .xor .W64 (.load 1 40 8) (.load 1 16 8), j)) := by native_decide

private theorem write_cert :
    keepsRegs laneS (after b10 laneS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after b10 laneS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    (∀ j < 8, findWrite 1 (0 + j) (after b10 laneS).mem =
      some (.bin .xor .W64 (.reg .rbp) (.load 0 48 8), j)) ∧
    (∀ j < 8, findWrite 1 (8 + j) (after b10 laneS).mem =
      some (.bin .xor .W64 (.reg .r12) (.load 0 56 8), j)) ∧
    (∀ j < 8, findWrite 1 (16 + j) (after b10 laneS).mem =
      some (.bin .xor .W64 (.reg .r15) (.load 0 64 8), j)) := by native_decide

private theorem guard_keeps : keepsAll bodyS (after b8 bodyS) (freeRegs slots) = true := by native_decide

private abbrev env (m st : MachineData) (b : BitVec 64) (n : Nat) (ret : BitVec 64 := 0) :=
  Env.ofMachine st [(fb m, 152), (b, n)] (fun _ ↦ 0) ret

variable {m : MachineData}

private theorem vec_env {st : MachineData} (h : Inputs m) (hfr : Fr m st) {off len : Nat}
    (hl : off + len ≤ lanesBytes) {ret : BitVec 64} :
    (env m st (a m + BitVec.ofNat 64 off) len ret).WF := by
  obtain ⟨hm, hn, _⟩ := frame_ok h.stk frame_le
  have hv := WhirIn.sub h.vec hl
  refine Env.wf_of ⟨⟨fun i hi ↦ hfr.kept _ (hm i hi), hn⟩,
    ⟨fun i hi ↦ hfr.kept _ (hv.1.1 i hi), hv.1.2⟩, trivial⟩ ?_
  apply List.pairwise_pair.mpr
  have hr : foldRowStack ≤ (rspOf m).toNat := h.stk.1
  have hF : frameBytes ≤ (rspOf m).toNat := frame_le.trans hr
  exact (NativeRustcVm.Apart.mono_right hv.2
    (y := fb m) (n' := 152)
    (by rw [Arrays.stackBelow_toNat hr, Arrays.stackBelow_toNat hF]; have := frame_le; omega)
    (by rw [Arrays.stackBelow_toNat hr, Arrays.stackBelow_toNat hF]; have _ : frameBytes = 144 := rfl; omega)).symm

private theorem frame_arg {st : MachineData} (h : Inputs m) (hf : Kept m.dmem st.dmem)
    (hsp : rspOf st = fb m) {i : Nat} (hi : 8 ≤ i) (hj : i + 24 ≤ 144) :
    EWArgOk st (fb m + BitVec.ofNat 64 i) ewMulStack := by
  obtain ⟨hm, hn, _⟩ := frame_ok h.stk frame_le
  have hr : Readable st (fb m + BitVec.ofNat 64 i) 24 :=
    Readable.sub (show Readable st (fb m) 152 from ⟨fun j hj ↦ hf _ (hm j hj), hn⟩) (by omega)
  refine ⟨hr.1, hr.2, ?_⟩
  have hs : StackOk st ewMulStack := stackOk_callee h.stk hf hsp callee_le
  right
  have hn' : (fb m).toNat + 152 ≤ 2 ^ 64 := hn
  change (stackBelow st ewMulStack).toNat + (ewMulStack + 8) ≤ _
  rw [Arrays.stackBelow_toNat hs.1, hsp, toNat_add_ofNat _ _ (by omega)]
  have hs' := hs.1
  rw [hsp] at hs'
  omega

private theorem local_callee {st st' : MachineData} (h : Inputs m) (hsp : rspOf st = fb m)
    (hs : SameOutside st.dmem st'.dmem
      (fun p ↦ InRange (fb m + BitVec.ofNat 64 48) 24 p ∨ InRange (stackBelow st ewMulStack) ewMulStack p))
    {i : Nat} {w : BitVec 64} (hi : i + 8 ≤ 48) (hw : Local m st i w) : Local m st' i w := by
  refine NativeRustcVm.BytesAt.of_sameOutside hw hs fun j hj ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at hj
  rw [addr_add]
  rintro (ho | hd)
  · have hn' : (fb m).toNat + 152 ≤ 2 ^ 64 := (frame_ok h.stk frame_le).2.1
    have hb : (fb m + BitVec.ofNat 64 48).toNat = (fb m).toNat + 48 :=
      toNat_add_ofNat _ _ (by omega)
    rw [Sym.inRange_iff (by rw [hb]; omega), hb, toNat_add_ofNat _ _ (by omega)] at ho
    omega
  · exact not_inRange_callee h.stk hsp callee_le (by change i + j < 152; omega) hd

variable [Host] {k : Nat}

/-- The guarded multiply reads lanes `2*i` and `2*i+1`, then replaces only lane `i`. -/
theorem turn (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (h : Inputs m) {r i : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b8Offset))
    (ht : TInv m r i st.data) : Eventually (step1 Host.exe)
      (fun s ↦ s.pc = Host.addrOf (k + b7Offset) ∧
        TRegs m r i s.data ∧ LanesAt m s.data.dmem (foldPart (alpha m r) (i + 1) (lanes m r))) st := by
  have hi := ht.hi
  have hn := half_le h r
  have hi32 : i < 32 := by omega
  have hfr := ht.toRBase.toBody.fr
  have hwf := hfr.wf (vars := fun _ ↦ 0) (ret := 0) h.stk frame_le
  have hm := hfr.mid_match (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (b8_in_code.trans hp.1 (by simp [b8])) run_b8 hwf (by intro l h; cases h) hpc hm
    fun s hg hpcg ↦ ?_
  have hfg := hfr.of_block hm hg hwf rfl (after_eq run_b8 ▸ guard_keeps)
  have hdg : s.data.dmem = st.data.dmem := hg.dmem_eq hwf rfl
  have keq (reg' : Reg64) (he : (after b8 bodyS).reg reg' = some (.reg reg')) :
      reg s.data reg' = reg st.data reg' := hg.regs _ _ (after_eq run_b8 ▸ he)
  have ht : TInv m r i s.data :=
    ⟨⟨⟨⟨hfg, (by simpa only [Local, hdg] using ht.out), (by simpa only [Local, hdg] using ht.vec)⟩,
      (by simpa only [Local, hdg] using ht.last), (keq .r14 rfl).trans ht.vecReg⟩,
      ht.hr, hi, (keq .r9 rfl).trans ht.cursor, (keq .rdx rfl).trans ht.active,
      (keq .r13 rfl).trans ht.index, (keq .rbx rfl).trans ht.laneOff,
      (by simpa only [Local, hdg] using ht.savedCursor), (by simpa only [Local, hdg] using ht.savedActive)⟩,
      (by simpa only [hdg] using ht.vecAt)⟩
  simp only [PcOk, Nat.add_assoc, b8_next] at hpcg
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs,
    show st.data.regs.get64 .r13 = _ from (keq .r13 rfl).symm.trans ht.index] at hpcg
  obtain ⟨_, hF⟩ := Arrays.pc_cond hpcg
  have hpc9 := hF (by
    rw [bv_ult_toNat, bv_beq_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 31 < 2 ^ 64)]
    by_cases hlt : i < 31
    · simp [hlt]
    · simp [show i = 31 by omega])
  let e := env m s.data (lane m (2 * i)) 48 (Host.addrOf (k + b10Offset)).toBitVec
  have hwf9 : e.WF := vec_env h hfg (off := 24 * (2 * i)) (by change _ ≤ 1536; omega)
  have hm9 : Match e pairS s.data := match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfg.rsp, trivial⟩ trivial trivial
    ⟨by
      change pairKey.eval e = lane m (2 * i) + BitVec.ofInt 64 32
      unfold pairKey e env
      rw [eval_add, eval_mul, eval_reg, eval_reg, eval_lit, Env.ofMachine_regs, Env.ofMachine_regs,
        show s.data.regs.get64 .r14 = _ from ht.vecReg, show s.data.regs.get64 .rbx = _ from ht.laneOff]
      change a m + BitVec.ofNat 64 (16 + 24 * i) * BitVec.ofNat 64 2 =
        lane m (2 * i) + BitVec.ofNat 64 32
      rw [← BitVec.ofNat_mul, addr_add]
      congr 2; omega, trivial⟩
  refine exec_at (b9_in_code.trans hp.1 (by simp [b9])) run_b9 hwf9
    (by intro l hl; simp only [e, env, Env.ofMachine_ret, Nat.add_assoc, b9_next]) hpc9 hm9
    fun sc hc hcc ↦ ?_
  obtain ⟨hregs, hsp, hw, hwkeep, hw0, hw1, hw2⟩ := after_eq run_b9 ▸ pair_cert
  have hspc := rsp_call hc hsp
  have hk : Kept m.dmem sc.data.dmem := fun p hp ↦ hc.kept hwf9 p (hfg.kept p hp)
  have hoff : OffStack sc.data (challenge m r) 24 ewMulStack :=
    offStack_callee (WhirIn.sub h.point (o := 24 * r) (n := 24) (by have := ht.hr; omega)).2 h.stk hspc callee_le
  have hpin : Readable sc.data (challenge m r) 24 :=
    Readable.keep (Readable.sub h.point.1 (by have := ht.hr; omega)) hk
  have hrd0 : reg sc.data .rdi = fb m + BitVec.ofNat 64 48 :=
    hc.regs .rdi (.ptr 0 48) rfl
  have hrd1 : reg sc.data .rsi = challenge m r := (hc.regs .rsi (.reg .r9) rfl).trans ht.cursor
  have hrd2 : reg sc.data .rdx = fb m + BitVec.ofNat 64 72 :=
    hc.regs .rdx (.ptr 0 72) rfl
  have hP : EWMulPre sc.data := by
    refine ⟨stackOk_callee h.stk hk hspc callee_le, ?_, ?_, ?_⟩
    · rw [hrd0]; exact frame_arg h hk hspc (by native_decide) (by native_decide)
    · rw [hrd1]; exact ⟨hpin.1, hpin.2, hoff⟩
    · rw [hrd2]; exact frame_arg h hk hspc (by native_decide) (by native_decide)
  have hkeepPair : ∀ j < lanesBytes,
      sc.data.dmem.get? (a m + BitVec.ofNat 64 j) = s.data.dmem.get? (a m + BitVec.ofNat 64 j) := by
    intro j hj
    exact hc.get?_mem0 hwf9 fun hh ↦
      not_inRange_of_apart (Arrays.apart_mono h.vec.2 (by omega : foldRowStack ≤ foldRowStack + 8))
        h.vec.1.2 (NativeRustcVm.NoWrap.mono (stack_noWrap h.stk) (by omega)) hj
        (inRange_frame h.stk frame_le (by decide : 96 ≤ frameBytes)
          (Arrays.written_region0 rfl hwf9 (by native_decide) hw hh))
  have hp0 : EWAt s.data.dmem (lane m (2 * i)) (lanes m r (2 * i)) := by
    rw [← foldPart_old (alpha m r) (lanes m r) (show i ≤ 2 * i by omega)]
    exact ht.vecAt _ (by change _ < 64; omega)
  have hp1 : EWAt s.data.dmem (lane m (2 * i + 1)) (lanes m r (2 * i + 1)) := by
    rw [← foldPart_old (alpha m r) (lanes m r) (show i ≤ 2 * i + 1 by omega)]
    exact ht.vecAt _ (by change _ < 64; omega)
  have hlane0 : lane m (2 * i) + 0#64 = lane m (2 * i) := BitVec.add_zero _
  have hlane1 : lane m (2 * i) + 24#64 = lane m (2 * i + 1) := by rw [addr_add]; congr 2
  have hp0' := (NativeRustcVm.ewAt_iff.mp hp0)
  have hp1' := (NativeRustcVm.ewAt_iff.mp hp1)
  have h0 : e.load 1 0 8 = (lanes m r (2 * i)).c0.toBitVec :=
    load_word (show WordAt s.data.dmem (lane m (2 * i) + 0#64) _ by rw [hlane0]; exact hp0'.1)
  have h1 : e.load 1 8 8 = (lanes m r (2 * i)).c1.toBitVec := load_word hp0'.2.1
  have h2 : e.load 1 16 8 = (lanes m r (2 * i)).c2.toBitVec := load_word hp0'.2.2
  have h3 : e.load 1 24 8 = (lanes m r (2 * i + 1)).c0.toBitVec :=
    load_word (show WordAt s.data.dmem (lane m (2 * i) + 24#64) _ by rw [hlane1]; exact hp1'.1)
  have h4 : e.load 1 32 8 = (lanes m r (2 * i + 1)).c1.toBitVec := by
    apply load_word; rw [show e.base 1 = lane m (2 * i) from rfl, ← addr_add (lane m (2 * i)) 24 8, hlane1]
    exact hp1'.2.1
  have h5 : e.load 1 40 8 = (lanes m r (2 * i + 1)).c2.toBitVec := by
    apply load_word; rw [show e.base 1 = lane m (2 * i) from rfl, ← addr_add (lane m (2 * i)) 24 16, hlane1]
    exact hp1'.2.2
  have hxor : EWAt sc.data.dmem (fb m + BitVec.ofNat 64 72)
      (lanes m r (2 * i) + lanes m r (2 * i + 1)) := by
    have h' := ewAt_of_writes hc (r := 0) (o := 72) rfl (by native_decide) hw0 hw1 hw2
    rw [eval_xor, eval_xor, eval_xor, eval_load, eval_load, eval_load, eval_load, eval_load, eval_load,
      h0, h1, h2, h3, h4, h5, ewArg_xor] at h'
    exact ew_add_comm _ _ ▸ h'
  have halpha : ewOf sc.data.dmem (challenge m r) = alpha m r := by
    rw [alpha_at ht.hr]
    apply NativeRustcVm.ewOf_congr
    intro j hj
    rw [addr_add]
    have hb : 24 * r + j < 24 * rn m := by have := ht.hr; omega
    rw [hc.get?_mem0 hwf9 (fun hh ↦ ?_), Env.ofMachine_mem0, hfg.same _ (fun hh ↦ ?_)]
    · rcases hh with ⟨x, hx, hr⟩ | hs
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact not_inRange_of_apart h.op.symm h.point.1.2 h.out.1.2 hb hr
        · exact not_inRange_of_apart h.vp.symm h.point.1.2 h.vec.1.2 hb hr
      · exact not_inRange_of_apart (Arrays.apart_mono h.point.2 (by omega : foldRowStack ≤ foldRowStack + 8))
          h.point.1.2 (NativeRustcVm.NoWrap.mono (stack_noWrap h.stk) (by omega)) hb hs
    · exact not_inRange_of_apart (Arrays.apart_mono h.point.2 (by omega : foldRowStack ≤ foldRowStack + 8))
        h.point.1.2 (NativeRustcVm.NoWrap.mono (stack_noWrap h.stk) (by omega)) hb
        (inRange_frame h.stk frame_le (by decide : 96 ≤ frameBytes)
          (Arrays.written_region0 rfl hwf9 (by native_decide) hw hh))
  have hlo {j : Nat} {w : BitVec 64} (hj : j = 8 ∨ j = 16 ∨ j = 24 ∨ j = 32 ∨ j = 40)
      (hl : Local m s.data j w) : Local m sc.data j w := by
    intro l hlt
    rw [NativeRustcVm.length_wordBytes] at hlt
    rw [addr_add, Match.keep hc hwf9 (r := 0) rfl (o := j) (len := 8) (by omega)
      (fun w hmem ↦ ⟨(hwkeep w hmem).1, (hwkeep w hmem).2.imp (by omega) (by omega)⟩) l hlt,
      ← addr_add]
    exact hl l (by rw [NativeRustcVm.length_wordBytes]; exact hlt)
  have hpcC : PcOk e (.call NativeRustcVmX64.Vm.EWMul.entryLabel)
      (Host.addrOf (k + b10Offset)) sc := by simpa only [Nat.add_assoc, b9_next] using hcc
  refine hfg.call hmul h.stk callee_le (L := 96) (by native_decide) slots_ok h.outputs hwf9 hm9 hc hpcC
    hregs hsp hw hP (fun _ hq ↦ ⟨hq.2.2, fun p hp ↦ hq.2.1 p (fun hq' ↦ ?_)⟩) ?_
  · rw [hrd0] at hq'
    rcases hq' with ho | hst
    · apply hp (.inr (.inl ?_))
      have hn : (fb m).toNat + 152 ≤ 2 ^ 64 := (frame_ok h.stk frame_le).2.1
      have he := toNat_add_ofNat (fb m) 48 (by omega)
      change InRange (fb m + BitVec.ofNat 64 48) 24 p at ho
      rw [Sym.inRange_iff (x := fb m + BitVec.ofNat 64 48) (n := 24) (by rw [he]; omega), he] at ho
      rw [Sym.inRange_iff (x := fb m) (n := 96) (by omega)]
      omega
    · exact hp (.inr (.inr hst))
  intro sd hpcd hfd hQ
  have hdprod : EWAt sd.data.dmem (fb m + BitVec.ofNat 64 48)
      (alpha m r * (lanes m r (2 * i) + lanes m r (2 * i + 1))) := by
    have hp := hQ.1
    rw [hrd0, hrd1, hrd2, halpha, ewOf_of_ewAt hxor] at hp
    exact hp
  have hsame : SameOutside sc.data.dmem sd.data.dmem
      (fun p ↦ InRange (fb m + BitVec.ofNat 64 48) 24 p ∨ InRange (stackBelow sc.data ewMulStack) ewMulStack p) := by
    simpa only [hrd0] using hQ.2.1
  have hlocal {j : Nat} {w : BitVec 64} (hj : j = 8 ∨ j = 16 ∨ j = 24 ∨ j = 32 ∨ j = 40)
      (hl : Local m s.data j w) := local_callee h hspc hsame (i := j) (by omega) (hlo hj hl)
  have hlanes := ht.vecAt.congr fun j hj ↦ by
    rw [hsame _ (fun hh ↦ ?_), hkeepPair j hj]
    apply not_inRange_of_apart (Arrays.apart_mono h.vec.2 (by omega : foldRowStack ≤ foldRowStack + 8))
      h.vec.1.2 (NativeRustcVm.NoWrap.mono (stack_noWrap h.stk) (by omega)) hj
    rcases hh with hh | hh
    · apply inRange_frame h.stk frame_le (L := 72) (by native_decide)
      have hn : (fb m).toNat + 152 ≤ 2 ^ 64 := (frame_ok h.stk frame_le).2.1
      rw [Sym.inRange_iff (x := fb m) (n := 72) (by omega)]
      have he := toNat_add_ofNat (fb m) 48 (by omega)
      change InRange (fb m + BitVec.ofNat 64 48) 24 _ at hh
      rw [Sym.inRange_iff (x := fb m + BitVec.ofNat 64 48) (n := 24) (by rw [he]; omega), he] at hh
      omega
    · exact inRange_callee h.stk hspc callee_le hh
  have hreg (r : Reg64) (hr : calleeSaved r = true) {v : Sym}
      (hv : (after b9 pairS).reg r = some v) : reg sd.data r = v.eval e :=
    (hQ.2.2.1 r hr).trans (hc.regs _ _ (after_eq run_b9 ▸ hv))
  let ed := env m sd.data (lane m i) 24
  have hwfd : ed.WF := vec_env h hfd (off := 24 * i) (by change _ ≤ 1536; omega)
  have h14 : reg sd.data .r14 = a m := (hreg .r14 rfl rfl).trans ht.vecReg
  have hb : reg sd.data .rbx = _ := (hreg .rbx rfl rfl).trans ht.laneOff
  have hmd : Match ed laneS sd.data := match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfd.rsp, trivial⟩ trivial trivial
    ⟨by
      change laneKey.eval ed = lane m i + BitVec.ofInt 64 16
      unfold laneKey ed env
      rw [eval_add, eval_reg, eval_reg, Env.ofMachine_regs, Env.ofMachine_regs,
        show sd.data.regs.get64 .r14 = _ from h14, show sd.data.regs.get64 .rbx = _ from hb]
      change a m + BitVec.ofNat 64 (16 + 24 * i) = lane m i + BitVec.ofNat 64 16
      rw [addr_add]; congr 2; omega, trivial⟩
  refine exec_at (b10_in_code.trans hp.1 (by simp [b10])) run_b10 hwfd (by intro l h; cases h) hpcd hmd
    fun sf hf hpcf ↦ .done _ ?_
  obtain ⟨hkr, hwr, hs0, hs1, hs2⟩ := after_eq run_b10 ▸ write_cert
  have hsf := same_region_le hf hwfd (r := 1) rfl (by native_decide) hwr
  have hfR {p : BitVec 64} (hp : InRange (lane m i) 24 p) : InRange (a m) lanesBytes p := by
    have hn : (a m).toNat + 1536 ≤ 2 ^ 64 := h.vec.1.2
    have he := toNat_add_ofNat (a m) (24 * i) (by omega)
    rw [Sym.inRange_iff (by rw [he]; omega), he] at hp
    change InRange (a m) 1536 p
    rw [Sym.inRange_iff hn]
    omega
  have hfrf := hfd.of_write hmd hf hwfd rfl hkr (r := 1) rfl (by native_decide) hwr
    (fun p hp ↦ .inl ⟨⟨a m, lanesBytes⟩, by simp only [List.mem_cons, true_or, or_true], hfR hp⟩)
    (fun q hq j hj hp ↦ by
      rw [addr_add] at hp
      exact not_inRange_frame h.stk frame_le h.vec.2 h.vec.1.2
        (by have := (slots_ok q hq).2; omega) (hfR hp))
  have hlf {j : Nat} {w : BitVec 64} (hj : j + 8 ≤ 144) (hl : Local m sd.data j w) : Local m sf.data j w :=
    NativeRustcVm.BytesAt.of_sameOutside hl hsf fun l hlt hp ↦ by
      rw [NativeRustcVm.length_wordBytes] at hlt
      rw [addr_add] at hp
      exact not_inRange_frame h.stk frame_le h.vec.2 h.vec.1.2 (by change j + l < 152; omega) (hfR hp)
  have hval : EWAt sf.data.dmem (lane m i)
      (lanes m r (2 * i) + alpha m r * (lanes m r (2 * i) + lanes m r (2 * i + 1))) := by
    have hd := NativeRustcVm.ewAt_iff.mp hdprod
    have z0 : ed.load 0 48 8 = _ := load_word hd.1
    have z1 : ed.load 0 56 8 = _ := load_word (by
      change WordAt sd.data.dmem (fb m + 56#64) _
      rw [← addr_add (fb m) 48 8]; exact hd.2.1)
    have z2 : ed.load 0 64 8 = _ := load_word (by
      change WordAt sd.data.dmem (fb m + 64#64) _
      rw [← addr_add (fb m) 48 16]; exact hd.2.2)
    have hv := ewAt_of_writes hf (r := 1) (o := 0) rfl (by native_decide) hs0 hs1 hs2
    rw [eval_xor, eval_xor, eval_xor, eval_reg, eval_reg, eval_reg, eval_load, eval_load, eval_load,
      Env.ofMachine_regs, Env.ofMachine_regs, Env.ofMachine_regs,
      show sd.data.regs.get64 .rbp = _ from hreg .rbp rfl (v := .load 1 0 8) rfl,
      show sd.data.regs.get64 .r12 = _ from hreg .r12 rfl (v := .load 1 8 8) rfl,
      show sd.data.regs.get64 .r15 = _ from hreg .r15 rfl (v := .load 1 16 8) rfl, eval_load, eval_load, eval_load,
      h0, h1, h2, z0, z1, z2, ewArg_xor, BitVec.add_zero] at hv
    exact hv
  have hupdated := LanesAt.update hlanes h (i := i) (by change _ < 64; omega) hval hsf
  have hra (x : Reg64) (hx : (after b10 laneS).reg x = some (.reg x)) :
      reg sf.data x = reg sd.data x := hf.regs _ _ (after_eq run_b10 ▸ hx)
  refine ⟨hpcf.trans (hp.label label_6_at), ?_, foldPart_succ _ _ _ ▸ hupdated⟩
  exact ⟨⟨⟨hfrf, hlf (by native_decide) (hlocal (.inl rfl) ht.out),
      hlf (by native_decide) (hlocal (.inr (.inl rfl)) ht.vec)⟩,
      hlf (by native_decide) (hlocal (.inr (.inr (.inl rfl))) ht.last), (hra .r14 rfl).trans h14⟩,
    ht.hr, hi, (hf.regs .r9 (.load 0 32 8) rfl).trans (hlocal (.inr (.inr (.inr (.inl rfl)))) ht.savedCursor).load,
    (hf.regs .rdx (.load 0 40 8) rfl).trans (hlocal (.inr (.inr (.inr (.inr rfl)))) ht.savedActive).load,
    (hra .r13 rfl).trans ((hreg .r13 rfl rfl).trans ht.index), (hra .rbx rfl).trans hb,
    hlf (by native_decide) (hlocal (.inr (.inr (.inr (.inl rfl)))) ht.savedCursor),
    hlf (by native_decide) (hlocal (.inr (.inr (.inr (.inr rfl)))) ht.savedActive)⟩

end
end NativeRustcVmX64.Whir.FoldRow
