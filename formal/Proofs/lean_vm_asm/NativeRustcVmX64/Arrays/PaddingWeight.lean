module

public import NativeRustcVmX64.Arrays.PaddingWeight.Frame
public import NativeRustcVm.Arrays.Folds
public meta import NativeRustcVmX64.Arrays.PaddingWeight.Exec

/-! `padding_weight` on x86-64: two cubic products per coordinate, then a final
product into the caller's SRET slot. -/

namespace NativeRustcVmX64.Arrays.PaddingWeight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PaddingWeight NativeRustcVmX64.Field
  NativeVm.Model
open NativeRustcVm (EWAt ewsOf ewOf)

set_option linter.concreteInstances false

private abbrev pts (m : MachineData) := ewsOf m.dmem (src m) (len m)
private def bit (m : MachineData) (i : Nat) : EW := 1 + EW.ofNat ((nn m >>> i) % 2)
private def g (m : MachineData) (p : EW) (r : EW × Nat) : EW :=
  bit m r.2 * r.1 + (bit m r.2 + r.1) * p
private def pad (m : MachineData) (i : Nat) : EW := (((pts m).zipIdx).take i).foldl (g m) 1
private abbrev coord (m : MachineData) (i : Nat) (hi : i < len m) : EW := (pts m)[i]'(by simpa using hi)
private abbrev bitWord (m : MachineData) (i : Nat) := BitVec.ofNat 64 (1 - (nn m >>> i) % 2)

private theorem pad_succ (m : MachineData) {i : Nat} (hi : i < len m) :
    pad m (i + 1) = g m (pad m i) (coord m i hi, i) := by
  unfold pad
  rw [NativeRustcVm.foldl_take_succ _ _ _ (by simpa using hi), List.getElem_zipIdx, Nat.zero_add]

private theorem model (m : MachineData) :
    paddingWeight (slice m (src m) (reg m .rdx)) (nn m) = bit m (len m) * pad m (len m) := by
  unfold slice pad paddingWeight
  rw [← Array.foldl_toList, Array.toList_zipIdx, List.take_of_length_le (by simp)]
  simp only [List.size_toArray, NativeRustcVm.length_ewsOf]
  rfl

private theorem bit_repr (m : MachineData) (i : Nat) : ewArg (bitWord m i) 0#64 0#64 = bit m i :=
  one_add_bit _ (Nat.mod_lt _ (by native_decide))

private theorem eval_bit [Labels] {env : Env} {x y : Sym} {m : MachineData} {i : Nat}
    (hx : x.eval env = reg m .rcx) (hy : (y.eval env).toNat = i) (hi : i < 64) :
    (bitS x y).eval env = bitWord m i := by
  change BinOp.apply .and .W32 (UnOp.apply .not .W32 (BinOp.apply .shr .W64 (x.eval env) (y.eval env))) 1#64 = _
  rw [nbit_eval _ _ (hy ▸ hi), hx, hy]

private structure Fixed (m s : MachineData) : Prop where
  n : reg s .r15 = reg m .rcx
  count : Word m s.dmem 40 (reg m .rdx)
  result : Word m s.dmem 96 (out m)

private theorem Fixed.block [Labels] {m st st' : MachineData} {env : Env} {T : SState}
    (h : Fixed m st) (hm : Match env T st') (he : env.regions[0]? = some (fb m, 200))
    (hd : env.mem0 = st.dmem) (hn : reg st' .r15 = reg st .r15)
    (h40 : Misses T 40 8) (h96 : Misses T 96 8) : Fixed m st' :=
  ⟨hn.trans h.n, word_keep hm he (by native_decide) h40 (hd ▸ h.count),
    word_keep hm he (by native_decide) h96 (hd ▸ h.result)⟩

private theorem Fixed.mul {m c t : MachineData} {o : Nat} (h : Fixed m c)
    (hS : StackOk m paddingWeightStack) (ho : o + 24 ≤ 144)
    (h40 : 48 ≤ o ∨ o + 24 ≤ 40) (h96 : 104 ≤ o ∨ o + 24 ≤ 96)
    (sv : Saved c t) (hk : CallKeeps m (sc m o) c.dmem t.dmem) : Fixed m t :=
  ⟨(sv.1 .r15 rfl).trans h.n, word_after_mul hS ho hk (by native_decide) (by native_decide) h40 h.count,
    word_after_mul hS ho hk (by native_decide) (by native_decide) h96 h.result⟩

private structure Inv (m : MachineData) (i : Nat) (s : MachineData) : Prop where
  frame : Fr m s
  fixed : Fixed m s
  lt : i < len m
  ptr : reg s .r12 = src m + BitVec.ofNat 64 (24 * i)
  index : reg s .rcx = BitVec.ofNat 64 i
  fin : Word m s.dmem 104 (src m + BitVec.ofNat 64 (24 * len m))
  acc : EWAt s.dmem (sc m 48) (pad m i)

variable [Host] {k : Nat}

private theorem place (hp : Placed code k) {b : List Directive} {j : Nat}
    (h : b.IsInfixAt code j) (hn : b ≠ []) : b.IsInfixAt Host.prog (k + j) := h.trans hp.1 hn

private abbrev Post (m : MachineData) (s : MachineState) :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ PaddingWeightPost m s.data

private theorem finish (hp : Placed code k) (hmul : MulSpec) {m : MachineData}
    (hpre : PaddingWeightPre m) {s : MachineState} (pc : s.pc = Host.addrOf (k + b5Offset))
    (hf : Fr m s.data) (hx : Fixed m s.data) (hacc : EWAt s.data.dmem (sc m 48) (pad m (len m))) :
    Eventually (step1 Host.exe) (Post m) s := by
  obtain ⟨hS, h64, -, ho, -⟩ := hpre
  let e := frameEnv m s.data 192 (fun _ ↦ 0) (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  have hwf : e.WF := hf.wf hS frame_le
  refine exec_at (place hp b5_in_code (by native_decide)) run_b5 hwf (fun _ _ ↦ rfl) pc hf.mid_match
    fun c hc pc₁ ↦ ?_
  have hl := word_load (env := e) rfl hx.count
  have hd : reg c.data .rdi = out m := (hc.regs .rdi (.load 0 96 8) rfl).trans (word_load (env := e) rfl hx.result)
  have ha : reg c.data .rsi = sc m 16 := hc.regs .rsi (.ptr 0 16) rfl
  have hb : reg c.data .rdx = sc m 48 := hc.regs .rdx (.ptr 0 48) rfl
  have hv : EWAt c.data.dmem (sc m 16) (bit m (len m)) := by
    have hw := ewAt_of_writes (r := 0) (o := 16) (u := bitS (.reg .r15) (.load 0 40 8))
      (v := .lit 0) (w := .lit 0) hc rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    have eb := eval_bit (env := e) (x := .reg .r15) (y := .load 0 40 8) (m := m) (i := len m)
      hx.n (congrArg BitVec.toNat hl) h64
    rw [eb] at hw
    change EWAt c.data.dmem (sc m 16) (ewArg (bitWord m (len m)) 0#64 0#64) at hw
    exact bit_repr m (len m) ▸ hw
  have hv' := ew_keep hc rfl (o := 48) (by native_decide) (by native_decide) hacc
  refine call_mul hmul hf hS ho hwf hf.mid_match hc pc₁ (after_eq run_b5 ▸ b5_call)
    hd (Or.inr rfl) ha (by native_decide) (by native_decide) hb (by native_decide) (by native_decide) hv hv' fun t pc₂ ht hres _ _ ↦ ?_
  simp only [b5_length] at pc₂
  have hwf' := ht.wf (vars := fun _ ↦ 0) (ret := 0) hS frame_le
  refine exec_at (place hp b6_in_code (by native_decide)) run_b6 hwf' (by intro l h; cases h) pc₂ ht.mid_match
    fun u hu pc₃ ↦ .done _ ?_
  obtain ⟨hr, hsp, hm, hs⟩ := ht.done hS frame_le hu pc₃ (after_eq run_b6 ▸ b6_exit).1
    (after_eq run_b6 ▸ b6_exit).2 (ret_not_in hS ho.1.2 ho.2)
  rw [← model, ← hm] at hres
  exact ⟨hr, hsp, hres, fun p hp' ↦ by rw [hm]; exact ht.same p hp', hs⟩

private theorem step (hp : Placed code k) (hmul : MulSpec) {m : MachineData}
    (hpre : PaddingWeightPre m) {i : Nat} {s : MachineState}
    (pc : s.pc = Host.addrOf (k + b2Offset)) (h : Inv m i s.data) :
    Eventually (step1 Host.exe) (fun t ↦ Post m t ∨ (t.pc = Host.addrOf (k + b2Offset) ∧ Inv m (i + 1) t.data)) s := by
  obtain ⟨hS, h64, hsrc, ho, hap⟩ := id hpre
  have hi := h.lt
  have hlen : len m < 64 := h64
  let r := coord m i hi
  let j := Host.addrOf (k + b2Offset + b2.length)
  obtain ⟨wf, hm, hcoord⟩ := h.frame.elem (ret := j.toBitVec) hS frame_le
    ⟨hsrc.1, hsrc.2, apart_symm hap, ho.1.2⟩ hi (x := .reg .r12) (o := 0) (by rw [eval_reg, add_ofNat_zero]; exact h.ptr)
  refine exec_at (place hp b2_in_code (by native_decide)) run_b2 wf (fun _ _ ↦ rfl) pc hm fun c hc pc₂ ↦ ?_
  let e := elemEnv m s.data 192 (src m) i j.toBitVec
  have ebit := eval_bit (env := e) (m := m) (i := i) (x := .reg .r15) (y := .reg .rcx)
    h.fixed.n (by change (reg s.data .rcx).toNat = i; rw [h.index, toNat_ofNat_lt (by omega)]) (by omega)
  have vbit : EWAt c.data.dmem (sc m 72) (bit m i) := by
    have hw := ewAt_of_writes (r := 0) (o := 72) (u := bitS (.reg .r15) (.reg .rcx))
      (v := .lit 0) (w := .lit 0) hc rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    rw [ebit] at hw
    change EWAt c.data.dmem (sc m 72) (ewArg (bitWord m i) 0#64 0#64) at hw
    exact bit_repr m i ▸ hw
  have vcoord : EWAt c.data.dmem (sc m 16) r := by
    have hw := ewAt_of_writes (r := 0) (o := 16) (u := .load 1 0 8) (v := .load 1 8 8) (w := .load 1 16 8)
      hc rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    rw [eval_load, eval_load, eval_load, hcoord] at hw
    exact hw
  have wi : Word m c.data.dmem 112 (BitVec.ofNat 64 (i + 1)) := by
    have hw := word_write (o := 112) (s := .bin .add .W64 (.reg .rcx) (.lit 1)) hc rfl (by native_decide) (by native_decide)
    rw [eval_add, eval_reg, eval_lit] at hw
    change Word m c.data.dmem 112 (reg s.data .rcx + BitVec.ofNat 64 1) at hw
    rwa [h.index, ← BitVec.ofNat_add] at hw
  have wc := h.fixed.block hc rfl rfl (Match.reg_eq hm hc rfl rfl) (by native_decide) (by native_decide)
  have wf₁ := word_keep hc rfl (by native_decide) (by native_decide) h.fin
  have wa₁ := ew_keep hc rfl (o := 48) (by native_decide) (by native_decide) h.acc
  have hd : reg c.data .rdi = sc m 120 := hc.regs .rdi (.ptr 0 120) rfl
  have ha : reg c.data .rsi = sc m 72 := hc.regs .rsi (.ptr 0 72) rfl
  have hb : reg c.data .rdx = sc m 16 := hc.regs .rdx (.ptr 0 16) rfl
  refine call_mul hmul h.frame hS ho wf hm hc pc₂ (after_eq run_b2 ▸ b2_call) hd
    (Or.inl ⟨120, by native_decide, by native_decide, rfl⟩) ha (by native_decide) (by native_decide) hb (by native_decide) (by native_decide) vbit vcoord
    fun t pt ht vp₁ sv₁ hk₁ ↦ ?_
  have wf₂ := (wc.mul hS (by native_decide) (by native_decide) (by native_decide) sv₁ hk₁)
  have fin₂ := word_after_mul hS (by native_decide) hk₁ (by native_decide) (by native_decide) (by native_decide) wf₁
  have i₂ := word_after_mul hS (by native_decide) hk₁ (by native_decide) (by native_decide) (by native_decide) wi
  have acc₂ := ew_after_mul hS (by native_decide) hk₁ (by native_decide) (by native_decide) (by native_decide) wa₁
  have ptr₂ : reg t.data .r12 = _ := (sv₁.1 .r12 rfl).trans ((Match.reg_eq hm hc rfl rfl).trans h.ptr)
  simp only [b2_length] at pt
  have wf₃ := ht.wf (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b3Offset + b3.length)).toBitVec) hS frame_le
  refine exec_at (place hp b3_in_code (by native_decide)) run_b3 wf₃ (fun _ _ ↦ rfl) pt ht.mid_match fun u hu pc₃ ↦ ?_
  have sum₃ : EWAt u.data.dmem (sc m 16) (bit m i + r) := by
    have hw := ewAt_of_writes (r := 0) (o := 16) (u := .bin .xor .W64 (.reg .r13) (.reg .r14))
      (v := .reg .rbp) (w := .reg .rbx) hu rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    have hb' := hc.regs .r14 (bitS (.reg .r15) (.reg .rcx)) rfl
    rw [ebit] at hb'
    rw [eval_xor, eval_reg, eval_reg, eval_reg, eval_reg] at hw
    change EWAt _ _ (ewArg (t.data.regs.get64 .r13 ^^^ t.data.regs.get64 .r14)
      (t.data.regs.get64 .rbp) (t.data.regs.get64 .rbx)) at hw
    rw [sv₁.1 .r13 rfl, sv₁.1 .r14 rfl, sv₁.1 .rbp rfl, sv₁.1 .rbx rfl,
      hc.regs .r13 (.load 1 0 8) rfl, hc.regs .rbp (.load 1 8 8) rfl, hc.regs .rbx (.load 1 16 8) rfl,
      hb', ewArg_xor_lo, bit_repr, eval_load, eval_load, eval_load, hcoord] at hw
    exact hw
  have wh₃ := wf₂.block hu rfl rfl (Match.reg_eq ht.mid_match hu rfl rfl) (by native_decide) (by native_decide)
  have fin₃ := word_keep hu rfl (by native_decide) (by native_decide) fin₂
  have i₃ := word_keep hu rfl (by native_decide) (by native_decide) i₂
  have acc₃ := ew_keep hu rfl (o := 48) (by native_decide) (by native_decide) acc₂
  have vp₁' := ew_keep hu rfl (o := 120) (by native_decide) (by native_decide) vp₁
  have hd' : reg u.data .rdi = sc m 72 := hu.regs .rdi (.ptr 0 72) rfl
  have ha' : reg u.data .rsi = sc m 16 := hu.regs .rsi (.ptr 0 16) rfl
  have hb' : reg u.data .rdx = sc m 48 := hu.regs .rdx (.ptr 0 48) rfl
  refine call_mul hmul ht hS ho wf₃ ht.mid_match hu pc₃ (after_eq run_b3 ▸ b3_call) hd'
    (Or.inl ⟨72, by native_decide, by native_decide, rfl⟩) ha' (by native_decide) (by native_decide) hb' (by native_decide) (by native_decide) sum₃ acc₃
    fun v pv hv vp₂ sv₂ hk₂ ↦ ?_
  have wh₄ := wh₃.mul hS (by native_decide) (by native_decide) (by native_decide) sv₂ hk₂
  have fin₄ := word_after_mul hS (by native_decide) hk₂ (by native_decide) (by native_decide) (by native_decide) fin₃
  have i₄ := word_after_mul hS (by native_decide) hk₂ (by native_decide) (by native_decide) (by native_decide) i₃
  have vp₁'' := ew_after_mul hS (by native_decide) hk₂ (by native_decide) (by native_decide) (by native_decide) vp₁'
  have ptr₄ : reg v.data .r12 = _ := (sv₂.1 .r12 rfl).trans ((Match.reg_eq ht.mid_match hu rfl rfl).trans ptr₂)
  simp only [b3_length] at pv
  let e₄ := frameEnv m v.data 192 (fun _ ↦ 0) 0
  have wf₄ : e₄.WF := hv.wf hS frame_le
  refine exec_at (place hp b4_in_code (by native_decide)) run_b4 wf₄ (by intro l h; cases h) pv hv.mid_match fun w hw pw ↦ ?_
  have hframe := hv.of_frame hS frame_le wf₄ hv.mid_match hw (after_eq run_b4 ▸ b4_frame).1
    (after_eq run_b4 ▸ b4_frame).2 (by native_decide) slots_ok
  have fixed₅ := wh₄.block hw rfl rfl (Match.reg_eq hv.mid_match hw rfl rfl) (by native_decide) (by native_decide)
  have fin₅ := word_keep hw rfl (by native_decide) (by native_decide) fin₄
  have acc₅ : EWAt w.data.dmem (sc m 48) (pad m (i + 1)) := by
    have he := ewAt_of_writes (r := 0) (o := 48)
      (u := .bin .xor .W64 (.load 0 72 8) (.load 0 120 8))
      (v := .bin .xor .W64 (.load 0 80 8) (.load 0 128 8))
      (w := .bin .xor .W64 (.load 0 88 8) (.load 0 136 8))
      hw rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    rw [eval_xor, eval_xor, eval_xor, eval_load, eval_load, eval_load, eval_load, eval_load, eval_load, ewArg_xor,
      ← ewOf_loads _ 0 72, ← ewOf_loads _ 0 120] at he
    change EWAt w.data.dmem (sc m 48) (ewOf v.data.dmem (sc m 72) + ewOf v.data.dmem (sc m 120)) at he
    rw [NativeRustcVm.ewOf_of_ewAt vp₂, NativeRustcVm.ewOf_of_ewAt vp₁'', ew_add_comm] at he
    rw [pad_succ m hi]
    exact he
  have advance : BitVec.ofNat 64 24 + reg v.data .r12 = src m + BitVec.ofNat 64 (24 * (i + 1)) := by
    rw [ptr₄, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 24 * i + 24 = 24 * (i + 1) by omega]
  have hptr : reg w.data .r12 = src m + BitVec.ofNat 64 (24 * (i + 1)) := by
    change w.data.regs.get64 .r12 = _
    rw [hw.regs .r12 (.bin .add .W64 (.lit 24) (.reg .r12)) rfl, eval_add, eval_lit, eval_reg]
    exact advance
  have hidx : reg w.data .rcx = BitVec.ofNat 64 (i + 1) :=
    (hw.regs .rcx (.load 0 112 8) rfl).trans (word_load (env := e₄) rfl i₄)
  have hfini := word_load (env := e₄) rfl fin₄
  simp only [PcOk] at pw
  rw [eval_not, eval_cmp_eq, eval_add, eval_lit, eval_reg, eval_load,
    show e₄.regs .r12 = reg v.data .r12 from rfl, advance, hfini, beq_add_left,
    ofNat_beq (by omega) (by omega)] at pw
  obtain ⟨hT, hF⟩ := pc_cond pw
  by_cases hlast : i + 1 = len m
  · have pc₅ := hF (by simp [hlast])
    simp only [b4_length] at pc₅
    refine Eventually.mono (finish hp hmul hpre pc₅ hframe fixed₅ ?_) fun _ hh ↦ Or.inl hh
    rwa [hlast] at acc₅
  · exact .done _ (Or.inr ⟨(hT (by simp [show 24 * (i + 1) ≠ 24 * len m by omega])).trans
      (hp.label label_2_at), ⟨hframe, fixed₅, by omega, hptr, hidx, fin₅, acc₅⟩⟩)

omit [Host] in
private theorem entry [Labels] {m s : MachineData} {T : SState}
    (hS : StackOk m paddingWeightStack) (hm : Match (frameEnv m m 192 (fun _ ↦ 0) 0) T s)
    (h : EntryFacts T) (hn : T.reg .r15 = some (.reg .rcx)) :
    Fr m s ∧ Fixed m s ∧ EWAt s.dmem (sc m 48) (pad m 0) := by
  obtain ⟨hslots, hregs, hmem, hsp, h40, h96, h48, h56, h64⟩ := h
  refine ⟨Body.of_entry hS frame_le hm hsp hslots hregs hmem, ⟨hm.regs .r15 _ hn, ?_, ?_⟩, ?_⟩
  · have hw := word_write (m₀ := m) (env := frameEnv m m 192 (fun _ ↦ 0) 0)
      (o := 40) (s := .reg .rdx) hm rfl (by native_decide) h40
    exact hw
  · have hw := word_write (m₀ := m) (env := frameEnv m m 192 (fun _ ↦ 0) 0)
      (o := 96) (s := .reg .rdi) hm rfl (by native_decide) h96
    exact hw
  · rw [show pad m 0 = ewArg 1#64 0#64 0#64 from rfl]
    exact ewAt_of_writes (r := 0) (o := 48) (sz := 200) (u := .lit 1) (v := .lit 0) (w := .lit 0)
      hm rfl (by native_decide) h48 h56 h64

/-- The pinned function writes the cubic padding weight at the entry's result pointer. -/
public theorem paddingWeight_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.PaddingWeight.entryLabel) PaddingWeightPre PaddingWeightPost := by
  intro m hpre
  rw [hp.label NativeRustcVmX64.Vm.PaddingWeight.entry_at]
  have hS := hpre.1
  have h64 : len m < 64 := hpre.2.1
  have hwf := frame_wf (m := m) (vars := fun _ ↦ 0) (ret := 0) (stackOk_mono hS frame_le) (fun _ h ↦ h)
  refine exec_then (place hp b0_in_code (by native_decide)) run_b0 hwf (by intro l h; cases h) match_frame fun s hs hpc ↦ ?_
  simp only [PcOk, b0_length] at hpc
  have hzero : (m.regs.get64 .rdx == 0#64) = decide (len m = 0) :=
    beq_ofNat (x := m.regs.get64 .rdx) (c := 0) (by native_decide)
  rw [eval_test, eval_reg, Env.ofMachine_regs, hzero] at hpc
  obtain ⟨hT, hF⟩ := pc_cond hpc
  by_cases hz : len m = 0
  · obtain ⟨hf, hx, ha⟩ := entry hS hs (after_eq run_b0 ▸ b0_entry) rfl
    exact finish hp hmul hpre ((hT (decide_eq_true hz)).trans (hp.label label_3_at)) hf hx (by rwa [hz])
  · refine exec_at (place hp b1_in_code (by native_decide)) (exec_after run_b0 run_b1) hwf (by intro l h; cases h)
      (hF (fun h ↦ hz (of_decide_eq_true h))) hs fun t ht pc₁ ↦ ?_
    obtain ⟨hf, hx, ha⟩ := entry hS ht (after_eq run_b1 ▸ b1_entry) rfl
    have hfin : Word m t.data.dmem 104 (src m + BitVec.ofNat 64 (24 * len m)) := by
      have hw := word_write (o := 104) (s := .bin .add .W64 (.reg .rsi)
        (.bin .mul .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 2))) (.lit 8)))
        ht rfl (by native_decide) (by native_decide)
      rw [eval_add, eval_mul, eval_add, eval_mul, eval_lit, eval_lit] at hw
      change Word m _ 104 (src m + (reg m .rdx + reg m .rdx * 2#64) * 8#64) at hw
      rwa [ewBytesIndex] at hw
    have hptr : reg t.data .r12 = src m + BitVec.ofNat 64 (24 * 0) := by
      change t.data.regs.get64 .r12 = _
      rw [ht.regs .r12 (.reg .rsi) rfl, add_ofNat_zero]; rfl
    have hI : Inv m 0 t.data := ⟨hf, hx, Nat.pos_of_ne_zero hz, hptr, ht.regs .rcx (.lit 0) rfl, hfin, ha⟩
    simp only [PcOk, b1_length] at pc₁
    refine Sym.loop (fun n t ↦ t.pc = Host.addrOf (k + b2Offset) ∧ ∃ i, len m - i = n ∧ Inv m i t.data)
      (fun n t ⟨pc, i, hn, h⟩ ↦ ?_) ⟨pc₁, 0, rfl, hI⟩
    refine Eventually.mono (step hp hmul hpre pc h) fun u hh ↦ ?_
    rcases hh with hh | ⟨pu, hu⟩
    · exact Or.inl hh
    · exact Or.inr ⟨len m - (i + 1), by have := hu.lt; omega, pu, i + 1, rfl, hu⟩

end NativeRustcVmX64.Arrays.PaddingWeight
