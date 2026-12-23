module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FormBufAddScaled.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FormBufAddTerm.Names
public import NativeRustcVmArm.Layout.FormBufAddScaled.Exec
public import NativeRustcVmArm.Layout.FormBufAddTerm.Lemmas
public import NativeRustcVmArm.Layout.Frame
public meta import NativeRustcVmArm.Layout.FormBufAddScaled.Exec
public meta import NativeRustcVmArm.Spec.Layout

/-!
# `FormBuf::add_scaled`

The loop invariant tracks the byte offset of the remaining terms, the current term address, and
`acc`, the model fold over the processed prefix. `b2` multiplies into its local EW and `b3` adds
that coefficient. The add's success decides whether the loop advances or returns immediately.
-/

namespace NativeRustcVmArm.Layout.FormBufAddScaled

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FormBufAddScaled
open NativeVm.Model NativeRustcVm.Layout NativeRustcVmArm.Layout.Forms
open NativeRustcVm.Transcript (off)
open NativeRustcVm (WordAt EWAt addr_add_add addr_add_zero toNat_add_ofNat)
open NativeRustcVmArm.Arrays (Body calleeRegs inSlots keepsAll restores)

public section

/-! ## The model -/

/-- One term added to the fold. -/
abbrev stepT (w : EW) (a : FormW) (t : TermW) : FormW := FormW.addTerm a t.cols (w * t.coeff)

/-- The fold after `i` terms. -/
def acc (f other : FormW) (w : EW) (i : Nat) : FormW := (other.toList.take i).foldl (stepT w) f

theorem acc_zero (f other : FormW) (w : EW) : acc f other w 0 = f := by simp [acc]

theorem acc_succ (f other : FormW) (w : EW) {i : Nat} (hi : i < other.size) :
    acc f other w (i + 1) = stepT w (acc f other w i) other[i] := by
  unfold acc
  rw [List.take_succ_eq_append_getElem (by simpa using hi), List.foldl_append]
  simp

theorem acc_size (f other : FormW) (w : EW) : acc f other w other.size = f.addScaled other w := by
  unfold acc FormW.addScaled
  rw [← Array.foldl_toList, ← Array.length_toList, List.take_length]

/-- The fold never shrinks. -/
theorem le_size_addScaled (f other : FormW) (w : EW) (i : Nat) :
    (acc f other w i).size ≤ (f.addScaled other w).size := by
  unfold acc FormW.addScaled
  rw [← Array.foldl_toList, ← List.take_append_drop i other.toList, List.foldl_append,
    List.take_append_drop]
  exact le_size_foldl_addTerm _ _ _

/-! ## The state -/

/-- The buffer. -/
abbrev bb (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec
/-- The terms added. -/
abbrev pp (m0 : MachineData) : BitVec 64 := m0.regs.X1.toBitVec
/-- The weight. -/
abbrev ww (m0 : MachineData) : EW := NativeRustcVm.ewOf m0.dmem m0.regs.X3.toBitVec

/-- The stack. -/
abbrev SS : Nat := formBufAddScaledStack

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 80 := by native_decide

/-- **The loop head** `.L2`: `i` terms added. -/
structure Inv (f other : FormW) (m0 : MachineData) (i : Nat) (st : MachineData) : Prop where
  body : Body m0 80 SS slots (bb m0) formBufBytes st
  lt : i < other.size
  x8 : st.regs.X8.toNat = 32 * (other.size - 1 - i)
  x19 : st.regs.X19 = m0.regs.X3
  x20 : st.regs.X20.toBitVec = pp m0 + BitVec.ofNat 64 (32 * i)
  x21 : st.regs.X21 = m0.regs.X0
  form : FormBufAt st.dmem (bb m0) (acc f other (ww m0) i)

/-- `add_scaled`'s postcondition, reached. -/
abbrev Post (f other : FormW) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ FormBufAddScaledPost f other m0 st.data

/-- The facts of the precondition the blocks use. -/
structure Facts (f other : FormW) (m0 : MachineData) : Prop where
  stack : StackOk m0 SS
  size : m0.regs.X2.toNat = other.size
  form : FormBufAt m0.dmem (bb m0) f
  terms : TermsAt m0.dmem (pp m0) other
  bm : NativeRustcVm.Mapped m0.dmem (bb m0) 7912
  bn : NativeRustcVm.NoWrap (bb m0) 7912
  bo : NativeRustcVm.Apart (bb m0) 7912 (stackBelow m0 SS) SS
  pm : NativeRustcVm.Mapped m0.dmem (pp m0) (32 * other.size)
  pn : NativeRustcVm.NoWrap (pp m0) (32 * other.size)
  po : NativeRustcVm.Apart (pp m0) (32 * other.size) (stackBelow m0 SS) SS
  apart : NativeRustcVm.Apart (bb m0) 7912 (pp m0) (32 * other.size)
  wm : NativeRustcVm.Mapped m0.dmem m0.regs.X3.toBitVec 24
  wn : NativeRustcVm.NoWrap m0.regs.X3.toBitVec 24
  wo : OffStack m0 m0.regs.X3.toBitVec 24 SS
  wa : NativeRustcVm.Apart (bb m0) 7912 m0.regs.X3.toBitVec 24

theorem Facts.of_pre {f other : FormW} {m0 : MachineData} (h : FormBufAddScaledPre f other m0) :
    Facts f other m0 := by
  obtain ⟨hS, hsz, hF, hT, ⟨hbm, hbn⟩, hbo, ⟨hpm, hpn⟩, hpo, hA, ⟨hwm, hwn⟩, hwo, hwa⟩ := h
  have e : termBytes * m0.regs.X2.toNat = 32 * other.size := by rw [hsz]; rfl
  rw [e] at hpm hpn hpo hA
  exact ⟨hS, hsz, hF, hT, hbm, hbn, hbo, hpm, hpn, hpo, hA, hwm, hwn, hwo, hwa⟩

theorem toNat_sub_ofNat' {x : BitVec 64} {n : Nat} (h : x.toNat = n) (hn : 32 ≤ n) :
    (x - 32#64).toNat = n - 32 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), h]
  rfl

/-- The distance from the first term to the last (`b1`). -/
theorem x8_init (x : BitVec 64) (h1 : 1 ≤ x.toNat) (h2 : 32 * x.toNat ≤ 2 ^ 64) :
    (evalUBFM x 59 58 - 32#64).toNat = 32 * (x.toNat - 1) := by
  have h : (evalUBFM x 59 58).toNat = (32 * x.toNat) % 2 ^ 64 := by
    simp [evalUBFM, Arrays.toNat_take', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  by_cases hh : 32 * x.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hh] at h
    rw [toNat_sub_ofNat' h (by omega)]
    omega
  · rw [BitVec.toNat_sub, h]
    simp only [BitVec.toNat_ofNat]
    have he : 32 * x.toNat = 2 ^ 64 := by omega
    rw [he, Nat.mod_self]
    change (2 ^ 64 - 32 % (2 ^ 64) + 0) % (2 ^ 64) = _
    omega

theorem not_inRange_zero {a p : BitVec 64} : ¬InRange a 0 p := by
  unfold InRange; omega

/-- A term added from an argument slice apart from the outputs, read in a body. -/
theorem Facts.term {f other : FormW} {m0 st : MachineData} (hF : Facts f other m0)
    (hb : Body m0 80 SS slots (bb m0) formBufBytes st) {i : Nat} (hi : i < other.size) :
    TermWAt st.dmem (pp m0 + BitVec.ofNat 64 (32 * i)) other[i] := by
  have hs : Same m0.dmem st.dmem (pp m0) (32 * other.size) :=
    Arrays.same_of_apart hb.same hF.stack hF.pn hF.po hF.apart.symm hF.bn
  have := hF.terms i hi
  simp only [off, termBytes] at this
  exact TermWAt.of_same this (hs.sub (o := 32 * i) (k := termBytes) (by unfold termBytes; omega))

/-- The body relation viewed with a single external write region. -/
abbrev Fr (m0 st : MachineData) :=
  Layout.Frame m0 80 SS slots (InRange (bb m0) formBufBytes) st

private theorem toFrame {m0 st : MachineData} (hb : Body m0 80 SS slots (bb m0) formBufBytes st) : Fr m0 st :=
  ⟨hb.sp, hb.frame, hb.regs, hb.same, hb.kept⟩

private theorem ofFrame {m0 st : MachineData} (hb : Fr m0 st) : Body m0 80 SS slots (bb m0) formBufBytes st :=
  ⟨hb.sp, hb.frame, hb.regs, hb.same, hb.kept⟩

private theorem le_mul : 80 + ewMulStack ≤ SS := by native_decide
private theorem le_add : 80 + formBufAddTermStack ≤ SS := by native_decide

/-- The callee writes only the form and its own stack below our save slots. -/
theorem body_add {f other : FormW} {m0 st st' : MachineData} (hF : Facts f other m0)
    (hb : Body m0 80 SS slots (bb m0) formBufBytes st)
    (hc : Changes st st' formBufAddTermStack (bb m0) formBufBytes) (hs : Saved st st') :
    Body m0 80 SS slots (bb m0) formBufBytes st' := by
  have hap := Layout.apart_frame hF.stack (F := 80) (by native_decide) hF.bo
  have hn := (Arrays.frame_ok hF.stack (F := 80) (by native_decide)).2.1
  refine ofFrame ((toFrame hb).call hc hs (fun q h ↦ h.elim .inl
    (fun h ↦ .inr (Layout.callee_stack hF.stack hb.sp le_add h))) ?_)
  intro p hp j hj hq
  have hl := slots_le p hp
  rw [addr_add_add] at hq
  exact hq.elim (fun h ↦ Arrays.not_inRange_of_apart hap hn hF.bn (by omega) h)
    (Layout.callee_below hF.stack hb.sp le_add (by omega))

variable [Host] {k : Nat}

theorem pc_of {pc : Int64} {a b : Nat} (h : pc = Host.addrOf a) (e : a = b) : pc = Host.addrOf b :=
  e ▸ h

/-- **The epilogue** `b6`: X0 as the loop left it. -/
theorem finish (hp : Placed code k) {f other : FormW} {m0 : MachineData} (hF : Facts f other m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FormBufAddScaled.b6Offset))
    (hb : Body m0 80 SS slots (bb m0) formBufBytes st.data)
    (hres : if (f.addScaled other (ww m0)).size ≤ formCap then
        st.data.regs.X0 = 1 ∧ FormBufAt st.data.dmem (bb m0) (f.addScaled other (ww m0))
      else st.data.regs.X0 = 0) :
    Eventually (step1 Host.exe) (Post f other m0) st := by
  obtain ⟨hwf, hm⟩ := hb.exit_match hF.stack (by native_decide) (by native_decide)
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) run_b6 hwf hpc hm
    fun st' hm' hpc' ↦ .done _ ?_
  obtain ⟨hsaved, hx30, hdm⟩ := hb.saved hm' hwf (List.mem_map.mpr ⟨(32, .X30), by simp [slots], rfl⟩)
    (Arrays.after_eq run_b6 ▸ b6_restores).1 (Arrays.after_eq run_b6 ▸ b6_restores).2
  have h0 : st'.data.regs.X0 = st.data.regs.X0 :=
    UInt64.toBitVec_inj.mp (hm'.regs .X0 _ rfl)
  refine ⟨?_, ?_, ?_, hsaved⟩
  · simp only [PcOk] at hpc'
    rw [hpc']
    simp only [retOf, hx30]
  · rw [h0, hdm]; exact hres
  · intro q hq; rw [hdm]; exact hb.same q hq

omit [Host] in
theorem ptr_zero_eval [Labels] (env : Env) (r : Nat) : (Sym.ptr r 0).eval env = env.base r := by
  simp [Sym.eval]

omit [Host] in
theorem ofNat_beq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at this
    omega

omit [Host] in

omit [Host] in
/-- The form's bytes, apart from the stack. -/
theorem Facts.not_stack {f other : FormW} {m0 : MachineData} (hF : Facts f other m0) {j : Nat}
    (hj : j < formBufBytes) : ¬InRange (stackBelow m0 SS) SS (bb m0 + BitVec.ofNat 64 j) :=
  Arrays.not_inRange_of_apart hF.bo hF.bn (Arrays.stack_noWrap hF.stack) hj

/-- **A turn of the loop**: term `i` scaled and added; back at the head, or out with the
result. -/
theorem step (hp : Placed code k) (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hadd : ∀ f t, Spec (Labels.label NativeRustcVmArm.Vm.FormBufAddTerm.entryLabel) (FormBufAddTermPre f t)
      (FormBufAddTermPost f t))
    {f other : FormW} {m0 : MachineData} (hF : Facts f other m0) {i : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FormBufAddScaled.b2Offset)) (hI : Inv f other m0 i st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ Post f other m0 st' ∨
      (st'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FormBufAddScaled.b2Offset) ∧ Inv f other m0 (i + 1) st'.data)) st := by
  have hS := hF.stack
  have hlt := hI.lt
  have hpn := hF.pn
  unfold NativeRustcVm.NoWrap at hpn
  have hT := hF.term hI.body hlt
  let q := pp m0 + BitVec.ofNat 64 (32 * i)
  let fb := Layout.fbase m0 80
  let prod := fb + BitVec.ofNat 64 8
  have hFr : 80 ≤ SS := by native_decide
  have hqm : NativeRustcVm.Mapped m0.dmem q 32 := fun j hj ↦ by
    unfold q; rw [addr_add_add]; exact hF.pm _ (by omega)
  have hqn : NativeRustcVm.NoWrap q 32 := hF.pn.sub (o := 32 * i) (m := 32) (by omega)
  have hqa : OffStack m0 q 32 SS := offStack_sub hF.po hF.pn (by omega) (by native_decide)
  have hqb : NativeRustcVm.Apart (bb m0) formBufBytes q 32 := by
    have hb := hF.bn
    have hA := hF.apart
    unfold NativeRustcVm.Apart at hA ⊢
    unfold q
    rw [toNat_add_ofNat (a := pp m0) (i := 32 * i) (by omega)]
    show (bb m0).toNat + 7912 ≤ (pp m0).toNat + 32 * i ∨ _
    omega
  obtain ⟨hwf, hm⟩ := hI.body.exit_match hS hFr (by native_decide)
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hb1 := hI.body.of_block hm hm1 hwf rfl (Arrays.after_eq run_b2 ▸ b2_keeps)
  have hd1 := hm1.dmem_eq hwf rfl
  have e0 : st1.data.regs.X0.toBitVec = prod := hm1.regs .X0 _ rfl
  have e1 : st1.data.regs.X1.toBitVec = m0.regs.X3.toBitVec :=
    (hm1.regs .X1 _ rfl).trans (congrArg UInt64.toBitVec hI.x19)
  have e2 : st1.data.regs.X2.toBitVec = q + BitVec.ofNat 64 8 := by
    show (st1.data.regs.getXReg .X2).toBitVec = _
    rw [hm1.regs .X2 _ rfl]
    sym_simp
    change st.data.regs.X20.toBitVec + 8#64 = _
    rw [hI.x20]
  have k19 : st1.data.regs.X19 = m0.regs.X3 := (Match.reg_eq hm hm1 (r := .X19) rfl rfl).trans hI.x19
  have k20 : st1.data.regs.X20.toBitVec = q :=
    (congrArg UInt64.toBitVec (Match.reg_eq hm hm1 (r := .X20) rfl rfl)).trans hI.x20
  have k21 : st1.data.regs.X21 = m0.regs.X0 := (Match.reg_eq hm hm1 (r := .X21) rfl rfl).trans hI.x21
  have k22 : st1.data.regs.X22 = st.data.regs.X8 := UInt64.toBitVec_inj.mp (hm1.regs .X22 _ rfl)
  have hpw : EWAt st1.data.dmem m0.regs.X3.toBitVec (ww m0) :=
    EWAt.of_same (NativeRustcVm.ewAt_of_mapped hF.wm)
      (Arrays.same_of_apart hb1.same hS hF.wn hF.wo hF.wa.symm hF.bn) le_rfl
  have hpt : EWAt st1.data.dmem (q + BitVec.ofNat 64 8) other[i].coeff := hd1 ▸ hT.coeff
  have hpMul : EWMulPre st1.data := by
    unfold EWMulPre
    rw [e0, e1, e2]
    have hp : Readable m0 q 32 := ⟨hqm, hqn⟩
    exact ⟨Layout.stackOk_callee hS (toFrame hb1) (by native_decide) le_mul,
      Layout.frame_readable hS hFr (toFrame hb1) (by native_decide),
      Layout.frame_apart_callee hS hb1.sp le_mul (by native_decide),
      ⟨fun j hj ↦ hb1.kept _ (hF.wm j hj), hF.wn⟩,
      Layout.apart_callee hS hb1.sp le_mul hF.wo,
      readable_sub hp hb1.kept (by native_decide),
      Layout.apart_callee hS hb1.sp le_mul (offStack_sub hqa hqn (by native_decide) (by native_decide))⟩
  refine call_then hpc1 hmul hpMul fun st2 hpc2 ⟨hprod, hm2, hsv2⟩ ↦ ?_
  rw [e0] at hm2 hprod
  have hprod := hprod _ _ (e1 ▸ hpw) (e2 ▸ hpt)
  have hb2 := ofFrame ((toFrame hb1).call_local hS le_mul (o := 8) (n := 24) (by native_decide)
    (by native_decide) hm2 hsv2)
  have hd2 : Same st1.data.dmem st2.data.dmem (bb m0) formBufBytes := by
    have hap := Layout.apart_frame_sub hS hFr hF.bo (o := 8) (k := 24) (by native_decide)
    have hnc := (Layout.frame_readable hS hFr (toFrame hb1) (o := 8) (k := 24) (by native_decide)).2
    refine Same.of_sameOutside hm2 fun j hj h ↦ h.elim ?_ ?_
    · exact Arrays.not_inRange_of_apart hap.symm hF.bn hnc hj
    · exact fun he ↦ hF.not_stack hj (Layout.callee_stack hS hb1.sp le_mul he)
  obtain ⟨hwf2, hmm2⟩ := hb2.exit_match hS hFr (by native_decide)
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf2 (pc_of hpc2 rfl)
    hmm2 fun st3 hm3 hpc3 ↦ ?_
  have hb3 := hb2.of_block hmm2 hm3 hwf2 rfl (Arrays.after_eq run_b3 ▸ b3_keeps)
  have hd3 := hm3.dmem_eq hwf2 rfl
  have hx0 : st3.data.regs.X0.toBitVec = bb m0 :=
    (hm3.regs .X0 _ rfl).trans (congrArg UInt64.toBitVec ((hsv2.1 .X21 rfl).trans k21))
  have hx1 : st3.data.regs.X1.toBitVec = q :=
    (hm3.regs .X1 _ rfl).trans ((congrArg UInt64.toBitVec (hsv2.1 .X20 rfl)).trans k20)
  have hx2 : st3.data.regs.X2.toBitVec = prod := hm3.regs .X2 _ rfl
  have hc : NativeRustcVm.ewOf st3.data.dmem st3.data.regs.X2.toBitVec = ww m0 * other[i].coeff := by
    rw [hx2, hd3]; exact NativeRustcVm.ewOf_of_ewAt hprod
  have hpre' : FormBufAddTermPre (acc f other (ww m0) i) other[i] st3.data := by
    unfold FormBufAddTermPre
    rw [hx0, hx1, hx2]
    exact ⟨Layout.stackOk_callee hS (toFrame hb3) (by native_decide) le_add,
      hd3 ▸ FormBufAt.of_same (hd1 ▸ hI.form) hd2, hF.term hb3 hlt,
      ⟨fun j hj ↦ hb3.kept _ (hF.bm j hj), hF.bn⟩,
      Layout.apart_callee hS hb3.sp le_add hF.bo,
      ⟨fun j hj ↦ hb3.kept _ (hqm j hj), hqn⟩, Layout.apart_callee hS hb3.sp le_add hqa,
      Layout.frame_readable hS hFr (toFrame hb3) (by native_decide),
      Layout.frame_apart_callee hS hb3.sp le_add (by native_decide), hqb,
      (Layout.apart_frame_sub hS hFr hF.bo (o := 8) (k := 24) (by native_decide)).symm⟩
  refine call_then hpc3 (hadd _ _) hpre' fun st4 hpc4 hpost' ↦ ?_
  simp only [FormBufAddTermPost] at hpost'
  rw [hx0, hc, ← stepT, ← acc_succ _ _ _ hlt] at hpost'
  obtain ⟨hres, hch, hs4⟩ := hpost'
  have hb4 := body_add hF hb3 hch hs4
  -- `b4`: `add_term`'s result
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 (Env.wf_nil _) (pc_of hpc4 rfl)
    (match_nil _) fun st5 hm5 hpc5 ↦ ?_
  have hb5 := hb4.of_block (match_nil _) hm5 (Env.wf_nil _) rfl (Arrays.after_eq run_b4 ▸ b4_keeps)
  have hd5 : st5.data.dmem = st4.data.dmem := hm5.dmem_eq (Env.wf_nil _) rfl
  have k0 : st5.data.regs.X0 = st4.data.regs.X0 := Match.reg_eq (match_nil _) hm5 (r := .X0) rfl rfl
  simp only [PcOk] at hpc5
  sym_simp at hpc5
  by_cases hsz : (acc f other (ww m0) (i + 1)).size ≤ formCap
  · simp only [hsz, ↓reduceIte] at hres
    have e0 : (Env.ofMachine st4.data []).regs .X0 = 1#64 := congrArg UInt64.toBitVec hres.1
    rw [e0] at hpc5
    have hpc6 := pc_of ((Arrays.pc_cond hpc5).2 (by native_decide)) rfl
    -- `b5`: the next term
    refine exec_at (infix_of b5_in_code (by simp [b5]) hp) run_b5 (Env.wf_nil _) hpc6
      (match_nil _) fun st6 hm6 hpc7 ↦ ?_
    have hb6 := hb5.of_block (match_nil _) hm6 (Env.wf_nil _) rfl
      (Arrays.after_eq run_b5 ▸ b5_keeps)
    have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq (Env.wf_nil _) rfl
    have keepreg : ∀ r ∈ [XReg.X19, .X20, .X21, .X22], st5.data.regs.getXReg r = st1.data.regs.getXReg r := by
      intro r hr
      have hm5' := Arrays.regs_eq_of (match_nil _) hm5 [XReg.X19, .X20, .X21, .X22] rfl
      have hm3' := Arrays.regs_eq_of hmm2 hm3 [XReg.X19, .X20, .X21, .X22] rfl
      have hs : calleeSaved r = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> native_decide
      exact (hm5' r hr).trans ((hs4.1 r hs).trans ((hm3' r hr).trans (hsv2.1 r hs)))
    have c22 : st5.data.regs.X22 = st.data.regs.X8 := (keepreg .X22 (by simp)).trans k22
    have e22 : (Env.ofMachine st5.data []).regs .X22 = BitVec.ofNat 64 (32 * (other.size - 1 - i)) := by
      apply BitVec.eq_of_toNat_eq
      show st5.data.regs.X22.toNat = _
      rw [c22, hI.x8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [PcOk] at hpc7
    sym_simp at hpc7
    rw [e22, ofNat_beq (by omega) (by omega)] at hpc7
    have k0' : st6.data.regs.X0 = st5.data.regs.X0 :=
      Match.reg_eq (match_nil _) hm6 (r := .X0) rfl rfl
    have c19 : st6.data.regs.X19 = m0.regs.X3 :=
      (Match.reg_eq (match_nil _) hm6 (r := .X19) rfl rfl).trans
        ((keepreg .X19 (by simp)).trans k19)
    have c21 : st6.data.regs.X21 = m0.regs.X0 :=
      (Match.reg_eq (match_nil _) hm6 (r := .X21) rfl rfl).trans
        ((keepreg .X21 (by simp)).trans k21)
    have c20 : st5.data.regs.X20.toBitVec = q :=
      (congrArg UInt64.toBitVec (keepreg .X20 (by simp))).trans k20
    by_cases hlast : i + 1 = other.size
    · have hpc8 := pc_of ((Arrays.pc_cond hpc7).2 (by simp; omega)) rfl
      refine Eventually.mono (finish hp hF hpc8 hb6 ?_) fun _ h ↦ Or.inl h
      rw [← acc_size, ← hlast]
      simp only [hsz, ↓reduceIte]
      exact ⟨k0'.trans (k0.trans hres.1), by rw [hd6, hd5]; exact hres.2⟩
    · have hpc8 := ((Arrays.pc_cond hpc7).1 (by simp; omega)).trans (hp.label (j := NativeRustcVmArm.Vm.FormBufAddScaled.b2Offset) NativeRustcVmArm.Vm.FormBufAddScaled.label_2_at)
      have h20 := hm6.regs .X20 _ rfl
      have h8 := hm6.regs .X8 _ rfl
      sym_simp at h20 h8
      rw [e22] at h8
      refine .done _ (Or.inr ⟨hpc8, hb6, by omega, ?_, c19, ?_, c21, ?_⟩)
      · show (st6.data.regs.getXReg .X8).toBitVec.toNat = _
        rw [h8, toNat_sub_ofNat' (n := 32 * (other.size - 1 - i))
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by omega)]
        omega
      · show (st6.data.regs.getXReg .X20).toBitVec = _
        rw [h20]
        show st5.data.regs.X20.toBitVec + BitVec.ofNat 64 32 = _
        rw [c20, addr_add_add]; congr 2
      · rw [hd6, hd5]; exact hres.2
  · simp only [hsz, ↓reduceIte] at hres
    have e0 : (Env.ofMachine st4.data []).regs .X0 = 0#64 := congrArg UInt64.toBitVec hres
    rw [e0] at hpc5
    have hpc6 := ((Arrays.pc_cond hpc5).1 (by native_decide)).trans (hp.label (j := NativeRustcVmArm.Vm.FormBufAddScaled.b6Offset) NativeRustcVmArm.Vm.FormBufAddScaled.label_4_at)
    refine Eventually.mono (finish hp hF hpc6 hb5 ?_) fun _ h ↦ Or.inl h
    have hgt : ¬(f.addScaled other (ww m0)).size ≤ formCap := fun h ↦
      hsz (Nat.le_trans (le_size_addScaled _ _ _ _) h)
    simp only [hgt, ↓reduceIte]
    exact k0.trans hres

omit [Host] in
/-- The frame is inside the function's stack. -/
theorem frame_in_stack {f other : FormW} {m0 : MachineData} (hF : Facts f other m0) {p : BitVec 64}
    (h : InRange (m0.regs.SP.toBitVec - BitVec.ofNat 64 80) 80 p) :
    InRange (stackBelow m0 SS) SS p := by
  have hle : SS ≤ m0.regs.SP.toBitVec.toNat := hF.stack.2.1
  refine Arrays.inRange_mono (c := SS - 80) (n := 80) ?_ (by native_decide)
  have e : stackBelow m0 SS + BitVec.ofNat 64 (SS - 80) = m0.regs.SP.toBitVec - BitVec.ofNat 64 80 := by
    unfold stackBelow
    have : (80 : Nat) ≤ SS := by native_decide
    bv_omega
  rw [e]
  exact h

/-- **`FormBuf::add_scaled`'s contract.** -/
theorem formBufAddScaled_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hadd : ∀ f t, Spec (Labels.label NativeRustcVmArm.Vm.FormBufAddTerm.entryLabel) (FormBufAddTermPre f t)
      (FormBufAddTermPost f t)) {f other : FormW} :
    Spec (Labels.label NativeRustcVmArm.Vm.FormBufAddScaled.entryLabel) (FormBufAddScaledPre f other)
      (FormBufAddScaledPost f other) := by
  intro m0 hpre
  have hF := Facts.of_pre hpre
  have hS := hF.stack
  have hpn := hF.pn
  unfold NativeRustcVm.NoWrap at hpn
  obtain ⟨hwf, hm⟩ := Arrays.entry_match hS (F := 80) (by native_decide) (by native_decide)
  rw [show Labels.label NativeRustcVmArm.Vm.FormBufAddScaled.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.FormBufAddScaled.b0Offset) from hp.label (j := NativeRustcVmArm.Vm.FormBufAddScaled.entryOffset) NativeRustcVmArm.Vm.FormBufAddScaled.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf hm fun st0 hm0 hpc0 ↦ ?_
  simp only [PcOk] at hpc0
  sym_simp at hpc0
  have e2 : (Arrays.frameEnv m0 m0 80).regs .X2 = BitVec.ofNat 64 other.size := by
    apply BitVec.eq_of_toNat_eq
    show m0.regs.X2.toNat = _
    rw [hF.size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e2, ofNat_beq (by omega) (by omega)] at hpc0
  obtain ⟨hpa, hpb⟩ := Arrays.pc_cond hpc0
  by_cases hz : other.size = 0
  · -- no terms: `b7` returns `1`
    have hpc1 := (hpa (by simpa using hz)).trans (hp.label (j := NativeRustcVmArm.Vm.FormBufAddScaled.b7Offset) NativeRustcVmArm.Vm.FormBufAddScaled.label_5_at)
    refine exec_at (infix_of b7_in_code (by simp [b7]) hp) (Arrays.exec_after run_b0 run_b7) hwf
      hpc1 hm0 fun st1 hm1 hpc2 ↦ .done _ ?_
    have hdm : st1.data.dmem = m0.dmem :=
      hm1.dmem_eq hwf (Arrays.after_eq run_b7 ▸ b7_keeps).2
    have hg : f.addScaled other (ww m0) = f := by rw [← acc_size, hz, acc_zero]
    refine ⟨?_, ?_, ?_, Match.saved hm hm1 hwf rfl (Arrays.after_eq run_b7 ▸ b7_keeps).1⟩
    · simp only [PcOk] at hpc2
      exact hpc2.trans (retOf_of_x30 hm1 rfl rfl)
    · rw [hg]
      simp only [hF.form.len_le, ↓reduceIte]
      exact ⟨UInt64.toBitVec_inj.mp (hm1.regs .X0 _ rfl), hdm ▸ hF.form⟩
    · exact NativeRustcVm.SameOutside.of_eq hdm _
  · -- the prologue, then the loop
    have hpc1 := pc_of (hpb (by simpa using hz)) rfl
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) (Arrays.exec_after run_b0 run_b1) hwf
      hpc1 hm0 fun st1 hm1 hpc2 ↦ ?_
    obtain ⟨hw, hmem, hregs⟩ := Arrays.after_eq run_b1 ▸ b1_frame
    have hsz := hF.size
    simp only [PcOk] at hpc2
    have hI : Inv f other m0 0 st1.data := by
      have h8 := hm1.regs .X8 _ rfl
      sym_simp at h8
      refine ⟨Arrays.Body.of_entry hS (by native_decide) hm1 rfl hw hregs hmem, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · show (st1.data.regs.getXReg .X8).toBitVec.toNat = _
        rw [h8, x8_init _ (by show 1 ≤ m0.regs.X2.toNat; omega)
          (by show 32 * m0.regs.X2.toNat ≤ 2 ^ 64; omega)]
        show 32 * (m0.regs.X2.toNat - 1) = _
        rw [hF.size]
        omega
      · exact UInt64.toBitVec_inj.mp (hm1.regs .X19 _ rfl)
      · show (st1.data.regs.getXReg .X20).toBitVec = _
        rw [hm1.regs .X20 _ rfl]
        exact (addr_add_zero _).symm
      · exact UInt64.toBitVec_inj.mp (hm1.regs .X21 _ rfl)
      · rw [acc_zero]
        exact FormBufAt.of_same hF.form fun j hj ↦ Arrays.same_of_region0 hm1 hwf hmem _
          fun h ↦ hF.not_stack hj (frame_in_stack hF h)
    refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FormBufAddScaled.b2Offset) ∧ ∃ i, other.size - i = n ∧
      Inv f other m0 i st.data) (fun n st ⟨hpc, i, hn, hI⟩ ↦ ?_) ⟨pc_of hpc2 rfl, 0, rfl, hI⟩
    refine Eventually.mono (step hp hmul hadd hF hpc hI) fun st' h ↦ ?_
    rcases h with h | ⟨hpc', hI'⟩
    · exact Or.inl h
    · exact Or.inr ⟨other.size - (i + 1), by have := hI.lt; omega, hpc', i + 1, rfl, hI'⟩

end

end NativeRustcVmArm.Layout.FormBufAddScaled
