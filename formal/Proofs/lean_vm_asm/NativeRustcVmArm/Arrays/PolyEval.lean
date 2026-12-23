module

public import NativeRustcVmArm.Arrays.PolyEval.Exec
public import NativeRustcVmArm.KeccakGkr.Common
public import NativeRustcVmArm.Field.EWMem

/-! `poly_eval` folds the coefficients from high to low. The indirect result holds the
accumulator; each multiplication writes a separate temporary at `sp + 8`. -/

namespace NativeRustcVmArm.Arrays.PolyEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PolyEval NativeVm.Model
open NativeRustcVm (ewsOf ewOf EWAt InAny)
open NativeRustcVmArm.Whir (Frame Readable.sub apart_frame same_region_le inRange_frame
  toNat_sp_sub toNat_stackBelow)
open NativeRustcVmArm.KeccakGkr (load_ew)

public section

private abbrev S := polyEvalStack
private abbrev out (m : MachineData) := m.regs.X0.toBitVec
private abbrev fb (m : MachineData) := m.regs.SP.toBitVec - BitVec.ofNat 64 96
private abbrev Fr (m0 m : MachineData) := Frame m0 96 S slots [⟨out m0, 24⟩] m
private abbrev len (m : MachineData) := m.regs.X2.toNat
private abbrev coefs (m : MachineData) := ewsOf m.dmem m.regs.X1.toBitVec (len m)
private abbrev pt (m : MachineData) := ewOf m.dmem m.regs.X3.toBitVec

/-- The suffix already processed by Horner's rule. -/
private def acc (m : MachineData) (t : Nat) : EW :=
  ((coefs m).drop (len m - t)).foldr (fun c a ↦ a * pt m + c) 0

private theorem acc_zero (m : MachineData) : acc m 0 = 0 := by
  unfold acc
  rw [Nat.sub_zero, List.drop_eq_nil_of_le (by simp)]
  rfl

private theorem acc_all (m : MachineData) :
    polyEval (slice m m.regs.X1 m.regs.X2) (pt m) = acc m (len m) := by
  unfold slice acc polyEval
  rw [← Array.foldr_toList, Nat.sub_self, List.drop_zero]

private theorem coef_index {m : MachineData} {t : Nat} (h : t < len m) :
    len m - 1 - t < (coefs m).length := by
  simp only [NativeRustcVm.length_ewsOf]
  omega

private theorem acc_succ (m : MachineData) {t : Nat} (h : t < len m) :
    acc m (t + 1) = acc m t * pt m + (coefs m)[len m - 1 - t]'(coef_index h) := by
  unfold acc
  rw [show len m - (t + 1) = len m - 1 - t by omega,
    List.drop_eq_getElem_cons (coef_index h), List.foldr_cons,
    show len m - 1 - t + 1 = len m - t by omega]

private structure Inv (m0 : MachineData) (t : Nat) (m : MachineData) : Prop where
  frame : Fr m0 m
  point : m.regs.X19 = m0.regs.X3
  output : m.regs.X20 = m0.regs.X0
  count : m.regs.X21.toBitVec = -(BitVec.ofNat 64 (24 * (len m0 - t)))
  coeff : m.regs.X22.toBitVec = m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * (len m0 - 1 - t) + 16)
  value : EWAt m.dmem (out m0) (acc m0 t)

private abbrev Goal (m : MachineData) (t : MachineState) := t.pc = retOf m ∧ PolyEvalPost m t.data

private theorem frame_readable {m : MachineData} (h : StackOk m S) : Readable m (fb m) 96 :=
  ⟨(Arrays.frame_ok h (by decide : 96 ≤ S)).1, (Arrays.frame_ok h (by decide : 96 ≤ S)).2.1⟩

private theorem frame_env {m0 m : MachineData} {a : BitVec 64}
    (h : StackOk m0 S) (hk : Kept m0.dmem m.dmem) (hr : Readable m a 24)
    (ho : OffStack m0 a 24 S) : (Env.ofMachine m [(fb m0, 96), (a, 24)]).WF :=
  Env.wf_of ⟨Field.Readable.keep (frame_readable h) hk, hr, trivial⟩
    (List.pairwise_pair.mpr (NativeRustcVm.Apart.symm (apart_frame ho (by native_decide) h.2.1)))

private theorem one_out {m : MachineData} {p : BitVec 64} :
    InAny [⟨out m, 24⟩] p ↔ InRange (out m) 24 p := by
  constructor
  · rintro ⟨r, hr, hp⟩
    simp only [List.mem_singleton] at hr
    subst r
    exact NativeRustcVmArm.inRange_iff.mpr hp
  · exact fun hp ↦ ⟨⟨out m, 24⟩, by simp, NativeRustcVmArm.inRange_iff.mp hp⟩

variable [Host] {k : Nat} {m0 : MachineData}

private theorem finish (hp : Placed code k) (h : PolyEvalPre m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b3Offset)) (hf : Fr m0 st.data)
    (hv : EWAt st.data.dmem (out m0) (acc m0 (len m0))) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  have hr := hf.readable (frame_readable h.1)
  let env := Env.ofMachine st.data [(fb m0, 96)]
  have hwf : env.WF := Arrays.wf_one hr.1 hr.2
  have hm : Match env exitS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned h.1 (by decide : 96 ≤ S) rfl, trivial⟩
      (by rw [hf.sp]; simp [Sym.eval]) trivial trivial trivial trivial
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hwf hpc hm fun t ht hret ↦ .done _ ?_
  rw [← after_eq run_b3] at ht
  obtain ⟨hsaved, h30⟩ := hf.ret (rs := []) ht hwf (by simp [slots]) b3_restores
  have hd := ht.dmem_eq hwf (by decide : (after b3 exitS).mem = [])
  refine ⟨hret.trans (by simp [retOf, h30]), ?_, ?_, hsaved⟩
  · rw [acc_all, hd]
    exact hv
  · intro p hn
    rw [hd]
    exact hf.same p (by simpa only [one_out] using hn)

private theorem advance (hp : Placed code k) (h : PolyEvalPre m0) {t : Nat} {st : MachineState}
    (hi : t < len m0) (hpc : st.pc = Host.addrOf (k + b2Offset)) (hf : Fr m0 st.data)
    (h19 : st.data.regs.X19 = m0.regs.X3) (h20 : st.data.regs.X20 = m0.regs.X0)
    (h21 : st.data.regs.X21.toBitVec = -(BitVec.ofNat 64 (24 * (len m0 - t))))
    (h22 : st.data.regs.X22.toBitVec = m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * (len m0 - 1 - t) + 16) - 24#64)
    (hcoef : (⟨st.data.regs.X23, st.data.regs.X24, st.data.regs.X25⟩ : EW) =
      (coefs m0)[len m0 - 1 - t]'(coef_index hi))
    (hprod : EWAt st.data.dmem (fb m0 + BitVec.ofNat 64 8) (acc m0 t * pt m0)) :
    Eventually (step1 Host.exe) (fun u ↦ Goal m0 u ∨ (t + 1 < len m0 ∧
      u.pc = Host.addrOf (k + b1Offset) ∧ Inv m0 (t + 1) u.data)) st := by
  obtain ⟨hS, _, hc, hO, ho, _, _, _, _⟩ := id h
  let env := Env.ofMachine st.data [(fb m0, 96), (out m0, 24)]
  have hwf : env.WF := frame_env hS hf.kept (hf.readable hO) ho
  have hm : Match env updateS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned hS (by decide : 96 ≤ S) rfl, rfl, nofun, trivial⟩
      (by rw [hf.sp]; simp [Sym.eval]) ⟨by change st.data.regs.X20.toBitVec = _; rw [h20]; simp [Sym.eval], trivial⟩
      trivial trivial trivial
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf hpc hm fun u hu hpu ↦ ?_
  rw [← after_eq run_b2] at hu
  have hfu := hf.of_block hm hu hwf rfl b2_keeps.1 (r := 1) rfl (Nat.le_refl _) b2_keeps.2
    (fun p hp ↦ .inl (one_out.mpr hp)) (fun q hq j hj ↦ by
      rw [NativeRustcVm.addr_add_add]
      apply Arrays.not_inRange_of_apart (NativeRustcVm.Apart.symm (apart_frame ho (by decide : 96 ≤ S) hS.2.1))
        (frame_readable hS).2 hO.2
      have hq' := (b0_slots q hq).1
      omega)
  obtain ⟨l0, l1, l2⟩ := load_ew (env := env) (r := 0) (o := 8) hprod
  let xorLoad (o : Nat) (r : XReg) := Sym.bin .eor .W64 (.load 0 o 8) (.reg r)
  have hw := KeccakGkr.Match.ewAt_write hu (r := 1) (o := 0) rfl (by decide : 0 + 24 ≤ 24)
    (v0 := xorLoad 8 .X23) (v1 := xorLoad 16 .X24) (v2 := xorLoad 24 .X25)
    (by native_decide) (by native_decide) (by native_decide)
  simp only [xorLoad, Sym.eval, BinOp.apply, low_W64, ext_W64, l0, l1, l2,
    NativeRustcVm.addr_add_zero] at hw
  have hval : EWAt u.data.dmem (out m0) (acc m0 (t + 1)) := by
    rw [acc_succ m0 hi, ← hcoef]
    exact hw
  have hn : 24 * len m0 ≤ 2 ^ 64 := by have := hc.1.2; change _ + 24 * len m0 ≤ _ at this; omega
  have hc' : (st.data.regs.X21.toBitVec + 24#64) = -(BitVec.ofNat 64 (24 * (len m0 - (t + 1)))) := by
    rw [h21, show 24 * (len m0 - t) = 24 * (len m0 - (t + 1)) + 24 by omega, BitVec.ofNat_add]
    bv_omega
  simp only [PcOk] at hpu
  sym_simp at hpu
  have hb := pc_ne hpu
  by_cases hend : t + 1 = len m0
  · have hz : st.data.regs.X21.toBitVec + 24#64 = 0#64 := by rw [hc', hend, Nat.sub_self]; rfl
    have hpc' := (hb.2 hz).trans (by rw [Nat.add_assoc])
    exact (finish hp h hpc' hfu (hend ▸ hval)).mono fun _ q ↦ .inl q
  · have hlt : t + 1 < len m0 := by omega
    have hz : st.data.regs.X21.toBitVec + 24#64 ≠ 0#64 := by
      rw [hc']; intro he
      have hz := congrArg (fun x : BitVec 64 ↦ (-x).toNat) he
      simp only [BitVec.neg_neg, BitVec.neg_zero, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 24 * (len m0 - (t + 1)) < 2 ^ 64 by omega)] at hz
      omega
    refine .done _ (.inr ⟨hlt, (hb.1 hz).trans (hp.label label_1_at), hfu,
      (Match.reg_eq hm hu (r := .X19) rfl rfl).trans h19,
      (Match.reg_eq hm hu (r := .X20) rfl rfl).trans h20, ?_, ?_, hval⟩)
    · have hreg := hu.regs .X21 (.bin .add .W64 (.reg .X21) (.lit 24)) rfl
      sym_simp at hreg
      exact hreg.trans hc'
    · rw [show u.data.regs.X22 = st.data.regs.X22 from Match.reg_eq hm hu (r := .X22) rfl rfl, h22]
      rw [show 24 * (len m0 - 1 - t) + 16 = 24 * (len m0 - 1 - (t + 1)) + 16 + 24 by omega,
        BitVec.ofNat_add]
      bv_omega

private theorem step (hp : Placed code k) (h : PolyEvalPre m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {t : Nat} {st : MachineState} (hi : t < len m0) (hs : Inv m0 t st.data)
    (hpc : st.pc = Host.addrOf (k + b1Offset)) :
    Eventually (step1 Host.exe) (fun u ↦ Goal m0 u ∨ (t + 1 < len m0 ∧
      u.pc = Host.addrOf (k + b1Offset) ∧ Inv m0 (t + 1) u.data)) st := by
  obtain ⟨hS, _, hC, hO, ho, hP, hp', ha, hap⟩ := id h
  let j := len m0 - 1 - t
  let a := m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * j)
  have hle : 24 * j + 24 ≤ 24 * len m0 := by dsimp [j]; omega
  have hca := Readable.sub hC.1 hle
  have hco := Whir.OffStack.sub hC.2 hC.1.2 hle
  let env := Env.ofMachine st.data [(fb m0, 96), (a, 24)]
  have hwf : env.WF := frame_env hS hs.frame.kept (hs.frame.readable hca) hco
  have hm : Match env coeffS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned hS (by decide : 96 ≤ S) rfl, rfl, nofun, trivial⟩
      (by rw [hs.frame.sp]; simp [Sym.eval]) ⟨by
        change st.data.regs.X22.toBitVec = a + 16#64
        rw [hs.coeff, NativeRustcVm.addr_add_add], trivial⟩ trivial trivial trivial
  have hv : EWAt st.data.dmem a ((coefs m0)[j]'(coef_index hi)) := by
    have he := Arrays.elem_of_apart (m0 := m0) (st := st.data) (oa := out m0) (on := 24)
      (fun p hn ↦ hs.frame.same p (by simpa only [one_out] using hn)) hS hC.1.2 hC.2
      (NativeRustcVm.Apart.symm ha) hO.2 (show j < len m0 by dsimp [j]; omega)
    exact he ▸ NativeRustcVm.ewAt_of_mapped (hs.frame.readable hca).1
  have hpoint : EWAt st.data.dmem m0.regs.X3.toBitVec (pt m0) := by
    have he : ewOf st.data.dmem m0.regs.X3.toBitVec = pt m0 :=
      NativeRustcVm.ewOf_congr fun j hj ↦ hs.frame.get?_arg hS ⟨hP, hp'⟩ (by
        intro r hr
        simp only [List.mem_singleton] at hr
        subst r
        exact ⟨NativeRustcVm.Apart.symm hap, hO.2⟩) j hj
    exact he ▸ NativeRustcVm.ewAt_of_mapped (hs.frame.readable hP).1
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 hwf hpc hm fun c hc hcall ↦ ?_
  rw [← after_eq run_b1] at hc
  have hf := hs.frame.of_regs hm hc hwf rfl b1_keeps.1 b1_keeps.2
  have hd : c.data.dmem = st.data.dmem := hc.dmem_eq hwf b1_keeps.2
  have a0 : c.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 8 := hc.regs .X0 _ rfl
  have a1 : c.data.regs.X1.toBitVec = out m0 := (hc.regs .X1 _ rfl).trans (congrArg UInt64.toBitVec hs.output)
  have a2 : c.data.regs.X2.toBitVec = m0.regs.X3.toBitVec := (hc.regs .X2 _ rfl).trans (congrArg UInt64.toBitVec hs.point)
  have hsize : 96 + ewMulStack ≤ S := by native_decide
  have hpre : EWMulPre c.data := by
    unfold EWMulPre
    rw [a0, a1, a2]
    refine ⟨hf.stackOk hS rfl hsize, hf.readable (Readable.sub (frame_readable hS) (by decide : 8 + 24 ≤ 96)),
      ?_, hf.readable hO, hf.offStack hS hsize ho, hf.readable hP, hf.offStack hS hsize hp'⟩
    have hsp := toNat_sp_sub hf.sp (show 96 ≤ m0.regs.SP.toNat from Nat.le_trans (by native_decide) hS.2.1)
    have hn : S ≤ m0.regs.SP.toNat := hS.2.1
    have he : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
    have hfb := (Arrays.frame_ok hS (by decide : 96 ≤ S)).2.2
    have ht := m0.regs.SP.toBitVec.isLt
    unfold OffStack Apart
    apply Or.inr
    rw [toNat_stackBelow (show ewMulStack ≤ c.data.regs.SP.toNat by omega), hsp,
      Arrays.toNat_add_ofNat' (by rw [hfb]; omega), hfb]
    omega
  refine call_then (by simpa only [b1_length, b1Length] using hcall) hmul hpre fun v hret ⟨hmul', hm', hsv⟩ ↦ ?_
  rw [a0, a1, a2] at hmul'
  rw [a0] at hm'
  have hprod := hmul' _ _ (hd.symm ▸ hs.value) (hd.symm ▸ hpoint)
  have hsame : SameOutside c.data.dmem v.data.dmem (fun p ↦
      InAny [⟨fb m0 + BitVec.ofNat 64 8, 24⟩] p ∨ InRange (stackBelow c.data ewMulStack) ewMulStack p) :=
    NativeRustcVm.SameOutside.mono hm' fun _ hh ↦ hh.elim
      (fun q ↦ .inl ⟨⟨_, 24⟩, by simp, NativeRustcVmArm.inRange_iff.mp q⟩) .inr
  have hf' := hf.call_out hS hsize (by decide : 8 + 24 ≤ 96)
    (by decide : ∀ q ∈ slots, 8 + 24 ≤ q.1 ∧ q.1 + 8 ≤ 96) hsame hsv
  have h19 := (hsv.1 .X19 rfl).trans ((Match.reg_eq hm hc (r := .X19) rfl rfl).trans hs.point)
  have h20 := (hsv.1 .X20 rfl).trans ((Match.reg_eq hm hc (r := .X20) rfl rfl).trans hs.output)
  have h21 := congrArg UInt64.toBitVec ((hsv.1 .X21 rfl).trans (Match.reg_eq hm hc (r := .X21) rfl rfl))
  have h22 : v.data.regs.X22.toBitVec = m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * j + 16) - 24#64 := by
    change (v.data.regs.getXReg .X22).toBitVec = _
    rw [hsv.1 .X22 rfl, hc.regs .X22 (.ptr 1 (-8)) (by native_decide)]
    change a + (-8 : BitVec 64) = _
    rw [← NativeRustcVm.addr_add_add]
    dsimp [a]
    bv_omega
  obtain ⟨l0, l1, l2⟩ := load_ew (env := env) (r := 1) (o := 0)
    (show EWAt st.data.dmem (a + BitVec.ofNat 64 0) _ by rwa [NativeRustcVm.addr_add_zero])
  have hcoef : (⟨v.data.regs.X23, v.data.regs.X24, v.data.regs.X25⟩ : EW) = (coefs m0)[j]'(coef_index hi) := by
    show (⟨v.data.regs.getXReg .X23, v.data.regs.getXReg .X24, v.data.regs.getXReg .X25⟩ : EW) = _
    rw [hsv.1 .X23 rfl, hsv.1 .X24 rfl, hsv.1 .X25 rfl,
      Arrays.reg_of hc (r := .X23) (v := .load 1 0 8) rfl,
      Arrays.reg_of hc (r := .X24) (v := .load 1 8 8) rfl,
      Arrays.reg_of hc (r := .X25) (v := .load 1 16 8) rfl]
    simp only [Sym.eval]
    rw [l0, l1, l2, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]
  exact advance hp h hi (hret.trans (by rw [Nat.add_assoc]; congr 1)) hf' h19 h20
    (h21.trans hs.count) h22 hcoef hprod

private theorem loop (hp : Placed code k) (h : PolyEvalPre m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    ∀ n t (st : MachineState), len m0 - t = n → t < len m0 → Inv m0 t st.data →
      st.pc = Host.addrOf (k + b1Offset) → Eventually (step1 Host.exe) (Goal m0) st := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t st hn hi hs hpc
    refine (step hp h hmul hi hs hpc).bind fun u hu ↦ ?_
    rcases hu with hu | ⟨hi', hpc', hs'⟩
    · exact .done _ hu
    · exact ih _ (by omega) (t + 1) u rfl hi' hs' hpc'

/-- `poly_eval` meets its contract at the ingested function's placement. -/
theorem polyEval_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label entryLabel) PolyEvalPre PolyEvalPost := by
  intro m0 h
  rw [show Labels.label entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  obtain ⟨hS, hn, _, hO, ho, _, _, _, _⟩ := id h
  let env := Env.ofMachine m0 [(fb m0, 96), (out m0, 24)]
  have hwf : env.WF := frame_env hS (fun _ x ↦ x) hO ho
  have hm : Match env entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned hS (by decide : 96 ≤ S) rfl, rfl, nofun, trivial⟩
      (by change _ = fb m0 + _; simp [fb]) ⟨by change out m0 = out m0 + 0#64; simp, trivial⟩
      trivial trivial trivial
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf hm fun u hu hpu ↦ ?_
  rw [← after_eq run_b0] at hu
  have hf : Fr m0 u.data := by
    refine ⟨?_, Arrays.slotsAt_of_writes hu b0_slots, ?_, ?_, hu.kept hwf⟩
    · rw [hu.sp, show (after b0 entryS).sp = .ptr 0 0 from rfl]
      simp [Sym.eval, env]
    · intro r hr hns
      exact UInt64.toBitVec_inj.mp (hu.regs r _ (b0_regs r (Whir.mem_freeRegs hr hns)))
    · intro p hp'
      refine hu.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp' ?_
      rcases b0_writes w hw with ⟨hr, hle⟩ | ⟨hr, hle⟩
      · rw [hr] at hb
        cases hb
        refine .inr (inRange_frame (f := 96) ?_ (by native_decide) hS.2.1)
        rw [Sym.inRange_iff (frame_readable hS).2]
        omega
      · rw [hr] at hb
        cases hb
        refine .inl (one_out.mpr ?_)
        rw [Sym.inRange_iff hO.2]
        change (out m0).toNat ≤ p.toNat ∧ p.toNat < (out m0).toNat + 24
        omega
  have hz : EWAt u.data.dmem (out m0) (acc m0 0) := by
    rw [acc_zero]
    have hw := KeccakGkr.Match.ewAt_write hu (r := 1) (o := 0) rfl (by decide : 0 + 24 ≤ 24)
      (v0 := .lit 0) (v1 := .lit 0) (v2 := .lit 0) (by native_decide) (by native_decide) (by native_decide)
    rw [NativeRustcVm.addr_add_zero] at hw
    exact hw
  refine loop hp h hmul (len m0) 0 u (Nat.sub_zero _) hn ?_
    (hpu.trans (by rw [Nat.add_assoc]; congr 1))
  refine ⟨hf, UInt64.toBitVec_inj.mp (hu.regs .X19 _ rfl), ?_, ?_, ?_, hz⟩
  · apply UInt64.toBitVec_inj.mp
    change (u.data.regs.getXReg .X20).toBitVec = out m0
    simpa [Sym.eval, env] using hu.regs .X20 (.ptr 1 0) rfl
  · have hh := hu.regs .X21 (.bin .sub .W64 (.un (.ubfm 61 60) .W64 (.reg .X2))
      (.un (.shift .LSL 5) .W64 (.reg .X2))) rfl
    simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64] at hh
    change u.data.regs.X21.toBitVec = _ at hh
    rw [hh]
    have h8 : evalUBFM m0.regs.X2.toBitVec 61 60 = BitVec.ofNat 64 (8 * len m0) :=
      by simpa only [UnOp.apply, low_W64, ext_W64, UInt64.toNat_toBitVec] using Arrays.lsl3 m0.regs.X2.toBitVec
    change evalUBFM m0.regs.X2.toBitVec 61 60 - (m0.regs.X2.toBitVec <<< 5) = _
    rw [h8]
    have hs : m0.regs.X2.toBitVec <<< 5 = BitVec.ofNat 64 (32 * len m0) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
    rw [hs, Nat.sub_zero, show 32 * len m0 = 8 * len m0 + 24 * len m0 by omega, BitVec.ofNat_add]
    apply BitVec.sub_eq_iff_eq_add.mpr
    rw [BitVec.add_comm (BitVec.ofNat 64 (8 * len m0)), ← BitVec.add_assoc,
      BitVec.add_left_neg, BitVec.zero_add]
  · have hh := hu.regs .X22
      (.bin .sub .W64 (.bin .add .W64 (.bin .mul .W64 (.reg .X2) (.lit 24)) (.reg .X1)) (.lit 8)) rfl
    sym_simp at hh
    change u.data.regs.X22.toBitVec = _ at hh
    rw [hh]
    change m0.regs.X2.toBitVec * 24#64 + m0.regs.X1.toBitVec - 8#64 = _
    rw [show m0.regs.X2.toBitVec * 24#64 = BitVec.ofNat 64 (24 * len m0) by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, Nat.mul_comm], Nat.sub_zero]
    have hn' : 1 ≤ len m0 := hn
    rw [show 24 * len m0 = (24 * (len m0 - 1) + 16) + 8 by omega, BitVec.ofNat_add]
    bv_omega

end
end NativeRustcVmArm.Arrays.PolyEval
