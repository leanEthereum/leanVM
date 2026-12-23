module

public import NativeRustcVmArm.Arrays.EqEvalFn.Exec
public import NativeRustcVm.Arrays.Folds
public import NativeRustcVmArm.Arrays.Common
public meta import NativeRustcVmArm.Arrays.Common
public meta import NativeRustcVmArm.Arrays.EqEvalFn.Exec

/-! `eq_eval_fn` multiplies one selector factor at a time in its stack accumulator, then
copies the three limbs to the caller's result pointer. -/

namespace NativeRustcVmArm.Arrays.EqEvalFn

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate NativeVm.Model
open NativeRustcVm (ewsOf ewOf WordAt EWAt)
open NativeRustcVmArm.Whir (Frame after keepsRegs freeRegs frame_ok frame_aligned wf_one
  load_word same_region_le inRange_frame_sub not_inRange_slot)

public section

/-- The left side: the selector's bits. -/
abbrev lft (m : MachineData) : List EW := (selectorPoint m.regs.X2.toNat m.regs.X1.toNat).toList
/-- The right slice at the entry. -/
abbrev rgt (m : MachineData) : List EW := ewsOf m.dmem m.regs.X3.toBitVec m.regs.X4.toNat
/-- The common length. -/
abbrev cnt (m : MachineData) : Nat := min m.regs.X1.toNat m.regs.X4.toNat

theorem length_lft (m : MachineData) : (lft m).length = m.regs.X1.toNat := by
  simp [lft, selectorPoint]

theorem lt_l {m : MachineData} {i : Nat} (h : i < cnt m) : i < (lft m).length := by
  rw [length_lft]; exact Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)

theorem lt_r {m : MachineData} {i : Nat} (h : i < cnt m) : i < (rgt m).length := by
  simp only [rgt, NativeRustcVm.length_ewsOf]; exact Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)

theorem getElem_lft (m : MachineData) {i : Nat} (h : i < (lft m).length) :
    (lft m)[i] = EW.ofNat ((m.regs.X2.toNat >>> i) % 2) := by
  simp [lft, selectorPoint]

/-- The product of the first `i` factors. -/
def acc (m : MachineData) (i : Nat) : EW :=
  (List.zipWith (fun x z ↦ 1 + x + z) ((lft m).take i) ((rgt m).take i)).foldl (· * ·) 1

theorem eqEval_eq_acc (m : MachineData) :
    eqEval (selectorPoint m.regs.X2.toNat m.regs.X1.toNat) (slice m m.regs.X3 m.regs.X4) =
      acc m (cnt m) := by
  unfold slice acc
  rw [← @Array.toArray_toList _ (selectorPoint _ _), NativeRustcVm.eqEval_eq,
    NativeRustcVm.zipWith_take_min, length_lft]
  simp

theorem acc_succ (m : MachineData) {i : Nat} (h : i < cnt m) :
    acc m (i + 1) = acc m i * (1 + (lft m)[i]'(lt_l h) + (rgt m)[i]'(lt_r h)) :=
  NativeRustcVm.zipFold_take_succ _ _ _ _ _ _ _

private abbrev S : Nat := eqEvalFnStack
private abbrev fb (m0 : MachineData) : BitVec 64 := m0.regs.SP.toBitVec - BitVec.ofNat 64 144
private abbrev Fr (m0 m : MachineData) : Prop := Frame m0 144 S slots [] m
private abbrev Goal (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ EqEvalFnOfProgramEvaluatePost m0 st.data

private structure Inv (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  frame : Fr m0 m
  out : m.regs.X19 = m0.regs.X0
  point : m.regs.X20.toBitVec = m0.regs.X3.toBitVec + BitVec.ofNat 64 (24 * i)
  selector : m.regs.X21 = m0.regs.X2
  count : m.regs.X22.toNat = cnt m0
  index : m.regs.X23.toNat = i
  accAt : EWAt m.dmem (fb m0 + BitVec.ofNat 64 8) (acc m0 i)

private theorem frame_readable {m0 : MachineData} (h : StackOk m0 S) : Readable m0 (fb m0) 144 :=
  ⟨(frame_ok h (by decide : 144 ≤ S)).1, (frame_ok h (by decide : 144 ≤ S)).2.1⟩

private theorem frameArg {m0 m : MachineData} (hS : StackOk m0 S) (hfr : Fr m0 m) {o : Nat}
    (hle : o + 24 ≤ 144) : Readable m (fb m0 + BitVec.ofNat 64 o) 24 ∧
      OffStack m (fb m0 + BitVec.ofNat 64 o) 24 ewMulStack := by
  have hw := frame_readable hS
  have hN := hS.2.1
  have he := (frame_ok hS (by decide : 144 ≤ S)).2.2
  refine ⟨⟨fun i hi ↦ ?_, NativeRustcVm.NoWrap.sub hw.2 hle⟩, ?_⟩
  · rw [NativeRustcVm.addr_add_add]
    exact hfr.kept _ (hw.1 _ (by omega))
  · have hsize : 144 + ewMulStack ≤ S := by native_decide
    have hsp := Whir.toNat_sp_sub hfr.sp (show 144 ≤ m0.regs.SP.toNat by omega)
    unfold OffStack Apart
    apply Or.inr
    rw [Whir.toNat_stackBelow (show ewMulStack ≤ m.regs.SP.toNat by omega),
      hsp, Arrays.toNat_add_ofNat' (by rw [he]; have := m0.regs.SP.toNat_lt; omega), he]
    change m0.regs.SP.toNat - 144 - ewMulStack + ewMulStack ≤ m0.regs.SP.toNat - 144 + o
    omega

private theorem load_ew [Labels] {env : Env} {r o : Nat} {v : EW}
    (h : EWAt env.mem0 (env.base r + BitVec.ofNat 64 o) v) :
    env.load r o 8 = v.c0.toBitVec ∧ env.load r (o + 8) 8 = v.c1.toBitVec ∧
      env.load r (o + 16) 8 = v.c2.toBitVec := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp h
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, NativeRustcVm.addr_add_add] at h1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, NativeRustcVm.addr_add_add] at h2
  exact ⟨load_word h0, load_word h1, load_word h2⟩

private theorem store_ew [Labels] {env : Env} {st : MachineData} {state : SState} {r o : Nat}
    {a : BitVec 64} {size : Nat} {v : EW} {s₀ s₁ s₂ : Sym}
    (hm : Match env state st) (hr : env.regions[r]? = some (a, size)) (hle : o + 24 ≤ size)
    (f₀ : ∀ i < 8, findWrite r (o + i) state.mem = some (s₀, i))
    (f₁ : ∀ i < 8, findWrite r (o + 8 + i) state.mem = some (s₁, i))
    (f₂ : ∀ i < 8, findWrite r (o + 16 + i) state.mem = some (s₂, i))
    (h₀ : s₀.eval env = v.c0.toBitVec) (h₁ : s₁.eval env = v.c1.toBitVec)
    (h₂ : s₂.eval env = v.c2.toBitVec) : EWAt st.dmem (a + BitVec.ofNat 64 o) v := by
  have hw0 := Whir.Match.wordAt_write hm hr (by omega) f₀
  have hw1 := Whir.Match.wordAt_write hm hr (by omega) f₁
  have hw2 := Whir.Match.wordAt_write hm hr (by omega) f₂
  rw [h₀, UInt64.ofBitVec_toBitVec] at hw0
  rw [h₁, UInt64.ofBitVec_toBitVec] at hw1
  rw [h₂, UInt64.ofBitVec_toBitVec] at hw2
  refine NativeRustcVm.ewAt_iff.mpr ⟨hw0, ?_, ?_⟩ <;> rw [NativeRustcVm.addr_add_add]
  · exact hw1
  · exact hw2

variable [Host] {k : Nat} {m0 : MachineData}

private theorem finish (hp : Placed code k) (h : EqEvalFnOfProgramEvaluatePre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset)) (hfr : Fr m0 st.data)
    (hout : st.data.regs.X19 = m0.regs.X0)
    (ha : EWAt st.data.dmem (fb m0 + BitVec.ofNat 64 8) (acc m0 (cnt m0))) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  let env := Env.ofMachine st.data [(fb m0, 144), (m0.regs.X0.toBitVec, 24)]
  have hf := hfr.readable (frame_readable h.1)
  have ho := hfr.readable h.2.2.2.1
  have hap := NativeRustcVm.Apart.symm (Whir.apart_frame h.2.2.2.2 (by decide : 144 ≤ S) h.1.2.1)
  have hwf : env.WF := Env.wf_of ⟨hf, ho, trivial⟩ (List.pairwise_pair.mpr hap)
  have hm : Match env exitS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 (by decide : 144 ≤ S) rfl, rfl, nofun, trivial⟩
      (by rw [hfr.sp]; simp [Sym.eval]) ⟨by change st.data.regs.X19.toBitVec = _; rw [hout]; simp [Sym.eval], trivial⟩
      trivial trivial trivial
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) run_b4 hwf hpc hm fun t ht hret ↦ .done _ ?_
  rw [← after_eq run_b4] at ht
  obtain ⟨hsaved, h30⟩ := hfr.ret (rs := [(m0.regs.X0.toBitVec, 24)]) ht hwf
    (by simp [slots] : XReg.X30 ∈ slots.map (·.2)) b4_restores.1
  have hs := same_region_le ht hwf (r := 1) rfl (by decide : 24 ≤ 24) b4_restores.2
  obtain ⟨l0, l1, l2⟩ := load_ew (env := env) (r := 0) (o := 8) ha
  have hv := store_ew ht (r := 1) (o := 0) rfl (by decide : 0 + 24 ≤ 24)
    (s₀ := .load 0 8 8) (s₁ := .load 0 16 8) (s₂ := .load 0 24 8)
    (by native_decide) (by native_decide) (by native_decide) l0 l1 l2
  rw [NativeRustcVm.addr_add_zero] at hv
  refine ⟨hret.trans (by simp [retOf, h30]), by rw [eqEval_eq_acc]; exact hv, ?_, hsaved⟩
  intro p hnot
  rw [hs p (fun hp ↦ hnot (.inl hp))]
  exact hfr.same p (fun hp ↦ hp.elim (fun ⟨_, hm, _⟩ ↦ List.not_mem_nil hm) (fun hp ↦ hnot (.inr hp)))

private theorem step (hp : Placed code k) (h : EqEvalFnOfProgramEvaluatePre m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {i : Nat} {st : MachineState} (hi : i < cnt m0) (hs : Inv m0 i st.data)
    (hpc : st.pc = Host.addrOf (k + b2Offset)) :
    Eventually (step1 Host.exe) (fun t ↦ Goal m0 t ∨ (i + 1 < cnt m0 ∧
      t.pc = Host.addrOf (k + b2Offset) ∧ Inv m0 (i + 1) t.data)) st := by
  let a := m0.regs.X3.toBitVec + BitVec.ofNat 64 (24 * i)
  let env := Env.ofMachine st.data [(fb m0, 144), (a, 24)]
  have hidx : i < m0.regs.X4.toNat := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have hbytes : 24 * i + 24 ≤ 24 * m0.regs.X4.toNat := by omega
  have hw := frame_readable h.1
  have hread := hs.frame.readable (Whir.Readable.sub h.2.2.1.1 hbytes)
  have hoff := Whir.OffStack.sub h.2.2.1.2 h.2.2.1.1.2 hbytes
  have hap := Whir.apart_frame hoff (by decide : 144 ≤ S) h.1.2.1
  have hwf : env.WF := Env.wf_of ⟨hs.frame.readable hw, hread, trivial⟩
    (List.pairwise_pair.mpr (NativeRustcVm.Apart.symm hap))
  have hm : Match env stepS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 (by decide : 144 ≤ S) rfl, rfl, nofun, trivial⟩
      (by rw [hs.frame.sp]; simp [Sym.eval])
      ⟨by change st.data.regs.X20.toBitVec = a + BitVec.ofInt 64 0; rw [hs.point]; exact (Arrays.add_ofNat_zero _).symm, trivial⟩
      trivial trivial trivial
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf hpc hm fun c hm' hpc' ↦ ?_
  rw [← after_eq run_b2] at hm'
  have hwrites : ∀ w ∈ (after b2 stepS).mem, w.r = 0 ∧ w.off + w.n ≤ 96 :=
    fun w hw ↦ ⟨(b2_keeps.2 w hw).1, (b2_keeps.2 w hw).2.2⟩
  have hfr := hs.frame.of_block hm hm' hwf rfl b2_keeps.1 (r := 0) rfl (by decide : 96 ≤ 144) hwrites
    (fun p hp ↦ .inr (inRange_frame_sub h.1 (F := 144) (by native_decide) (o := 0) (n := 96) (by native_decide)
      (by rw [NativeRustcVm.addr_add_zero]; exact hp)))
    (fun q hq j hj ↦ by
      have hg : 96 ≤ q.1 ∧ q.1 + 8 ≤ 144 := by revert q; native_decide
      have hno := not_inRange_slot h.1 (F := 144) (by native_decide) (o := 0) (n := 96)
        (by native_decide) hg.2 hj (.inl hg.1)
      rwa [NativeRustcVm.addr_add_zero] at hno)
  have hew : ewOf st.data.dmem a = (rgt m0)[i]'(lt_r hi) := by
    rw [NativeRustcVm.getElem_ewsOf]
    refine NativeRustcVm.ewOf_congr fun j hj ↦ ?_
    rw [NativeRustcVm.addr_add_add]
    exact hs.frame.get?_arg h.1 ⟨h.2.2.1.1, h.2.2.1.2⟩ (fun _ h ↦ False.elim (List.not_mem_nil h))
      _ (by omega)
  have hv : EWAt st.data.dmem a ((rgt m0)[i]'(lt_r hi)) :=
    hew ▸ NativeRustcVm.ewAt_of_mapped hread.1
  obtain ⟨v0, v1, v2⟩ := load_ew (env := env) (r := 1) (o := 0)
    (v := (rgt m0)[i]'(lt_r hi)) (show EWAt st.data.dmem (a + BitVec.ofNat 64 0) _ by
      rw [NativeRustcVm.addr_add_zero]; exact hv)
  obtain ⟨e0, e1, e2⟩ := load_ew (env := env) (r := 0) (o := 8) hs.accAt
  have hcopy : EWAt c.data.dmem (fb m0 + BitVec.ofNat 64 32) (acc m0 i) :=
    store_ew hm' (r := 0) (o := 32) rfl (by native_decide)
      (s₀ := .load 0 8 8) (s₁ := .load 0 16 8) (s₂ := .load 0 24 8)
      (by native_decide) (by native_decide) (by native_decide) e0 e1 e2
  let fac := 1 + (lft m0)[i]'(lt_l hi) + (rgt m0)[i]'(lt_r hi)
  let bitS := Sym.bin .and .W64 (.bin .lsrv .W64 (.reg .X21) (.reg .X23)) (.lit 1)
  have hbit : bitS.eval env = ((lft m0)[i]'(lt_l hi)).c0.toBitVec := by
    have hi64 : st.data.regs.X23.toBitVec.toNat < 64 := by
      change st.data.regs.X23.toNat < 64
      rw [hs.index]
      exact lt_of_lt_of_le hi h.2.1
    have hb := Arrays.bit_eval st.data.regs.X21.toBitVec st.data.regs.X23.toBitVec hi64
    rw [UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, hs.selector, hs.index] at hb
    rw [getElem_lft]
    change BinOp.apply .and .W64 (BinOp.apply .lsrv .W64 st.data.regs.X21.toBitVec
      st.data.regs.X23.toBitVec) 1#64 = BitVec.ofNat 64 ((m0.regs.X2.toNat >>> i) % 2)
    rw [hs.selector]
    exact hb
  have hfac : EWAt c.data.dmem (fb m0 + BitVec.ofNat 64 72) fac := by
    refine store_ew hm' (r := 0) (o := 72) rfl (by native_decide)
      (s₀ := .bin .eor .W64 (.bin .eor .W64 (.load 1 0 8) bitS) (.lit 1))
      (s₁ := .load 1 8 8) (s₂ := .load 1 16 8) (by native_decide) (by native_decide) (by native_decide) ?_ ?_ ?_
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      change (env.load 1 0 8 ^^^ bitS.eval env) ^^^ 1#64 = _
      rw [v0, hbit, ← UInt64.toBitVec_xor, ← UInt64.toBitVec_xor]
      congr 1
      change ((rgt m0)[i]'(lt_r hi)).c0 ^^^ ((lft m0)[i]'(lt_l hi)).c0 ^^^ 1 =
        (1 ^^^ ((lft m0)[i]'(lt_l hi)).c0) ^^^ ((rgt m0)[i]'(lt_r hi)).c0
      ac_rfl
    · have hzero : ((lft m0)[i]'(lt_l hi)).c1 = 0 := by rw [getElem_lft]; rfl
      change env.load 1 8 8 = (0 ^^^ ((lft m0)[i]'(lt_l hi)).c1 ^^^ ((rgt m0)[i]'(lt_r hi)).c1).toBitVec
      rw [v1, hzero, UInt64.zero_xor, UInt64.zero_xor]
    · have hzero : ((lft m0)[i]'(lt_l hi)).c2 = 0 := by rw [getElem_lft]; rfl
      change env.load 1 16 8 = (0 ^^^ ((lft m0)[i]'(lt_l hi)).c2 ^^^ ((rgt m0)[i]'(lt_r hi)).c2).toBitVec
      rw [v2, hzero, UInt64.zero_xor, UInt64.zero_xor]
  have a0 : c.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 8 := hm'.regs .X0 _ rfl
  have a1 : c.data.regs.X1.toBitVec = fb m0 + BitVec.ofNat 64 32 := hm'.regs .X1 _ rfl
  have a2 : c.data.regs.X2.toBitVec = fb m0 + BitVec.ofNat 64 72 := hm'.regs .X2 _ rfl
  have hpre : EWMulPre c.data := by
    unfold EWMulPre
    rw [a0, a1, a2]
    obtain ⟨r0, s0⟩ := frameArg h.1 hfr (o := 8) (by native_decide)
    obtain ⟨r1, s1⟩ := frameArg h.1 hfr (o := 32) (by native_decide)
    obtain ⟨r2, s2⟩ := frameArg h.1 hfr (o := 72) (by native_decide)
    exact ⟨hfr.stackOk h.1 rfl (by native_decide), r0, s0, r1, s1, r2, s2⟩
  refine call_then hpc' hmul hpre fun t hret ⟨hprod, hsame, hsv⟩ ↦ ?_
  rw [a0, a1, a2] at hprod
  rw [a0] at hsame
  have newAcc : EWAt t.data.dmem (fb m0 + BitVec.ofNat 64 8) (acc m0 (i + 1)) := by
    rw [acc_succ m0 hi]
    exact hprod _ fac hcopy hfac
  have hsame' : SameOutside c.data.dmem t.data.dmem (fun p ↦
      NativeRustcVm.InAny [⟨fb m0 + BitVec.ofNat 64 8, 24⟩] p ∨ InRange (stackBelow c.data ewMulStack) ewMulStack p) :=
    NativeRustcVm.SameOutside.mono hsame fun _ hh ↦ hh.elim
      (fun hh ↦ .inl ⟨⟨fb m0 + BitVec.ofNat 64 8, 24⟩, by simp, hh⟩) .inr
  have hft := hfr.call_out h.1 (by decide : 144 + ewMulStack ≤ S) (by decide : 8 + 24 ≤ 144)
    (by decide : ∀ q ∈ slots, 8 + 24 ≤ q.1 ∧ q.1 + 8 ≤ 144) hsame' hsv
  have kOut : t.data.regs.X19 = m0.regs.X0 := (hsv.1 .X19 rfl).trans <|
    (Match.reg_eq hm hm' (r := .X19) rfl rfl).trans hs.out
  have kPoint : t.data.regs.X20.toBitVec = a := by
    change (t.data.regs.getXReg .X20).toBitVec = a
    rw [hsv.1 .X20 rfl, hm'.regs .X20 (.ptr 1 0) (by native_decide)]
    exact Arrays.add_ofNat_zero _
  have kSel : t.data.regs.X21 = m0.regs.X2 := (hsv.1 .X21 rfl).trans <|
    (Match.reg_eq hm hm' (r := .X21) rfl rfl).trans hs.selector
  have kCount : t.data.regs.X22.toNat = cnt m0 :=
    (congrArg UInt64.toNat ((hsv.1 .X22 rfl).trans (Match.reg_eq hm hm' (r := .X22) rfl rfl))).trans hs.count
  have kIndex : t.data.regs.X23.toNat = i + 1 := by
    rw [show t.data.regs.X23 = c.data.regs.X23 from hsv.1 .X23 rfl, ← UInt64.toNat_toBitVec,
      show c.data.regs.X23.toBitVec = _ from hm'.regs .X23
        (.bin .add .W64 (.reg .X23) (.lit 1)) (by native_decide)]
    sym_simp
    rw [Env.ofMachine_regs]
    change (st.data.regs.X23.toBitVec + BitVec.ofNat 64 1).toNat = _
    rw [Arrays.toNat_add_ofNat' (by
      change st.data.regs.X23.toNat + 1 < 2 ^ 64
      rw [hs.index]
      have hcnt64 : cnt m0 ≤ 64 := h.2.1
      omega)]
    exact congrArg (· + 1) hs.index
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 (Env.wf_nil _)
    (hret.trans (by rw [Nat.add_assoc, b2_next])) (match_nil _) fun t' ht hp' ↦ ?_
  rw [← after_eq run_b3] at ht
  have hf' := hft.of_regs (match_nil _) ht (Env.wf_nil _) rfl b3_keeps.1 b3_keeps.2
  have hd : t'.data.dmem = t.data.dmem := ht.dmem_eq (Env.wf_nil _) b3_keeps.2
  have kOut' := (Match.reg_eq (match_nil _) ht (r := .X19) rfl rfl).trans kOut
  have test : (SBool.cmp .eq .W64 (.reg .X22) (.reg .X23)).not.eval (Env.ofMachine t.data []) =
      decide (cnt m0 ≠ i + 1) := by
    sym_simp
    rw [Env.ofMachine_regs, Env.ofMachine_regs, Whir.bv_beq_toNat]
    change (!decide (t.data.regs.X22.toNat = t.data.regs.X23.toNat)) = decide (cnt m0 ≠ i + 1)
    rw [kCount, kIndex, decide_not]
  simp only [PcOk] at hp'
  rw [test] at hp'
  by_cases hend : i + 1 = cnt m0
  · simp [hend] at hp'
    rw [hend] at newAcc
    exact (finish hp h (hp'.trans (by rw [Nat.add_assoc, b3_next])) hf' kOut' (hd ▸ newAcc)).mono
      (fun _ h ↦ .inl h)
  · have hlt : i + 1 < cnt m0 := by omega
    simp only [show decide (cnt m0 ≠ i + 1) = true from decide_eq_true (Ne.symm hend), ↓reduceIte] at hp'
    rw [hp.label (j := b2Offset) label_2_at] at hp'
    refine .done _ (.inr ⟨hlt, hp', hf', kOut', ?_, (Match.reg_eq (match_nil _) ht (r := .X21) rfl rfl).trans kSel,
      (congrArg UInt64.toNat (Match.reg_eq (match_nil _) ht (r := .X22) rfl rfl)).trans kCount,
      (congrArg UInt64.toNat (Match.reg_eq (match_nil _) ht (r := .X23) rfl rfl)).trans kIndex, hd ▸ newAcc⟩)
    rw [show t'.data.regs.X20.toBitVec = _ from ht.regs .X20 (.bin .add .W64 (.reg .X20) (.lit 24)) (by native_decide)]
    sym_simp
    rw [Env.ofMachine_regs, show (t.data.regs.getXReg .X20).toBitVec = a from kPoint]
    change m0.regs.X3.toBitVec + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 24 = _
    rw [NativeRustcVm.addr_add_add]
    exact congrArg (fun n ↦ m0.regs.X3.toBitVec + BitVec.ofNat 64 n) (by omega)

private theorem loop (hp : Placed code k) (h : EqEvalFnOfProgramEvaluatePre m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    ∀ n i (st : MachineState), cnt m0 - i = n → i < cnt m0 → Inv m0 i st.data →
      st.pc = Host.addrOf (k + b2Offset) → Eventually (step1 Host.exe) (Goal m0) st := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i st hn hi hInv hpc
    refine (step hp h hmul hi hInv hpc).bind fun t ht ↦ ?_
    rcases ht with h | ⟨hi', hpc', hInv'⟩
    · exact .done _ h
    · exact ih _ (by omega) (i + 1) t rfl hi' hInv' hpc'

/-- `eq_eval_fn` meets its contract at the ingested function's placement. -/
theorem eqEvalFn_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label entryLabel) EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost := by
  intro m0 h
  rw [show Labels.label entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  have hf := frame_readable h.1
  let env := Env.ofMachine m0 [(fb m0, 144)]
  have hwf : env.WF := wf_one hf.1 hf.2
  have hm : Match env entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 (by decide : 144 ≤ S) rfl, trivial⟩
      (by change _ = (fb m0) + _; simp [fb]) trivial trivial trivial trivial
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf hm fun t ht hpc ↦ ?_
  rw [← after_eq run_b0] at ht
  have hfr : Fr m0 t.data := Frame.of_entry h.1 (by native_decide) hwf ht rfl
    entry_frame.1 entry_frame.2.2 entry_frame.2.1
  have hw0 := store_ew ht (r := 0) (o := 8) rfl (by decide : 8 + 24 ≤ 144) (v := (1 : EW))
    (fun i hi ↦ (init_acc i hi).1) (fun i hi ↦ (init_acc i hi).2.1) (fun i hi ↦ (init_acc i hi).2.2)
    rfl rfl rfl
  have hOut : t.data.regs.X19 = m0.regs.X0 := UInt64.toBitVec_inj.mp (ht.regs .X19 (.reg .X0) (by native_decide))
  let nS := Sym.ite (.cmp .ult .W64 (.reg .X4) (.reg .X1)) (.reg .X4) (.reg .X1)
  have hn : (nS.eval env).toNat = cnt m0 := by
    simp only [nS, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
    exact Arrays.min_toNat _ _
  have hCnt : t.data.regs.X22.toNat = cnt m0 :=
    (congrArg BitVec.toNat (ht.regs .X22 nS (by native_decide))).trans hn
  have hc : (SBool.cmp .eq .W64 nS (.lit 0)).eval env = decide (cnt m0 = 0) := by
    simp only [SBool.eval, CmpOp.apply, low_W64]
    rw [Whir.bv_beq_toNat, hn]
    rfl
  simp only [PcOk] at hpc
  change t.pc = (if (SBool.cmp .eq .W64 nS (.lit 0)).eval env = true then Labels.label label_3
    else Host.addrOf (k + b0Offset + b0.length)) at hpc
  rw [hc] at hpc
  by_cases hz : cnt m0 = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc
    rw [hp.label (j := b4Offset) label_3_at] at hpc
    exact finish hp h hpc hfr hOut (by rw [hz]; exact hw0)
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
    refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 (Env.wf_nil _)
      (hpc.trans (by rw [Nat.add_assoc, b0_next])) (match_nil _) fun t' ht' hpc' ↦ ?_
    rw [← after_eq run_b1] at ht'
    have hf' := hfr.of_regs (match_nil _) ht' (Env.wf_nil _) rfl b1_keeps.1 b1_keeps.2
    have hd := ht'.dmem_eq (Env.wf_nil _) b1_keeps.2
    have hx2 := Match.reg_eq hm ht (r := .X2) rfl (by native_decide)
    have hx3 := Match.reg_eq hm ht (r := .X3) rfl (by native_decide)
    refine loop hp h hmul (cnt m0) 0 t' (Nat.sub_zero _) (Nat.pos_of_ne_zero hz) ?_
      (hpc'.trans (by rw [Nat.add_assoc, b1_next]))
    refine ⟨hf', (Match.reg_eq (match_nil _) ht' (r := .X19) rfl rfl).trans hOut, ?_, ?_,
      (congrArg UInt64.toNat (Match.reg_eq (match_nil _) ht' (r := .X22) rfl rfl)).trans hCnt,
      congrArg BitVec.toNat (ht'.regs .X23 _ rfl), hd ▸ hw0⟩
    · rw [show t'.data.regs.X20.toBitVec = _ from ht'.regs .X20 _ rfl]
      change (t.data.regs.getXReg .X3).toBitVec = _
      rw [hx3, Nat.mul_zero, NativeRustcVm.addr_add_zero]
      rfl
    · exact (UInt64.toBitVec_inj.mp (ht'.regs .X21 _ rfl)).trans hx2

end

end NativeRustcVmArm.Arrays.EqEvalFn
