module

public import NativeRustcVmArm.Arrays.EqEval.Exec
public import NativeRustcVm.Arrays.Folds
public import NativeRustcVmArm.KeccakGkr.Common
public import NativeRustcVmArm.Field.EWMem

/-! `eq_eval` multiplies one factor for each pair in the common prefix. Its accumulator lives
in the stack frame, so the two input slices and the final output may alias. -/

namespace NativeRustcVmArm.Arrays.EqEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EqEval NativeVm.Model
open NativeRustcVm (ewsOf ewOf EWAt WordAt InAny)
open NativeRustcVmArm.Whir (Frame Readable.sub apart_frame same_region_le inRange_frame_sub
  not_inRange_slot toNat_sp_sub toNat_stackBelow)
open NativeRustcVmArm.KeccakGkr (load_ew)

public section

private abbrev lft (m : MachineData) := ewsOf m.dmem m.regs.X1.toBitVec m.regs.X2.toNat
private abbrev rgt (m : MachineData) := ewsOf m.dmem m.regs.X3.toBitVec m.regs.X4.toNat
private abbrev cnt (m : MachineData) := min m.regs.X2.toNat m.regs.X4.toNat
private abbrev S := eqEvalStack
private abbrev fb (m : MachineData) := m.regs.SP.toBitVec - BitVec.ofNat 64 144
private abbrev Fr (m0 m : MachineData) := Frame m0 144 S slots [] m
private abbrev Goal (m0 : MachineData) (t : MachineState) := t.pc = retOf m0 ∧ EqEvalPost m0 t.data

private theorem lt_l {m : MachineData} {i : Nat} (h : i < cnt m) : i < (lft m).length := by
  simp only [NativeRustcVm.length_ewsOf]
  exact Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)

private theorem lt_r {m : MachineData} {i : Nat} (h : i < cnt m) : i < (rgt m).length := by
  simp only [NativeRustcVm.length_ewsOf]
  exact Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)

/-- The product of the first `i` factors. -/
private def acc (m : MachineData) (i : Nat) : EW :=
  (List.zipWith (fun x z ↦ 1 + x + z) ((lft m).take i) ((rgt m).take i)).foldl (· * ·) 1

private theorem eqEval_eq_acc (m : MachineData) :
    eqEval (slice m m.regs.X1 m.regs.X2) (slice m m.regs.X3 m.regs.X4) = acc m (cnt m) := by
  unfold slice acc
  rw [NativeRustcVm.eqEval_eq, NativeRustcVm.zipWith_take_min]
  simp

private theorem acc_succ (m : MachineData) {i : Nat} (h : i < cnt m) :
    acc m (i + 1) = acc m i * (1 + (lft m)[i]'(lt_l h) + (rgt m)[i]'(lt_r h)) :=
  NativeRustcVm.zipFold_take_succ _ _ _ _ _ _ _

private structure Inv (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  frame : Fr m0 m
  output : m.regs.X19 = m0.regs.X0
  right : m.regs.X20.toBitVec = m0.regs.X3.toBitVec + BitVec.ofNat 64 (24 * i)
  left : m.regs.X21.toBitVec = m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * i)
  count : m.regs.X22.toNat = cnt m0 - i
  value : EWAt m.dmem (fb m0 + BitVec.ofNat 64 8) (acc m0 i)

private theorem frame_readable {m : MachineData} (h : StackOk m S) : Readable m (fb m) 144 :=
  ⟨(Arrays.frame_ok h (by decide : 144 ≤ S)).1, (Arrays.frame_ok h (by decide : 144 ≤ S)).2.1⟩

private theorem frame_env {m0 m : MachineData} {a : BitVec 64}
    (h : StackOk m0 S) (hf : Fr m0 m) (hr : Readable m0 a 24)
    (ho : OffStack m0 a 24 S) : (Env.ofMachine m [(fb m0, 144), (a, 24)]).WF :=
  Env.wf_of ⟨hf.readable (frame_readable h), hf.readable hr, trivial⟩
    (List.pairwise_pair.mpr (NativeRustcVm.Apart.symm (apart_frame ho (by native_decide) h.2.1)))

private theorem frame_match [Labels] {m0 m : MachineData} {a : BitVec 64} {r : XReg}
    (h : StackOk m0 S) (hf : Fr m0 m) (hr : (m.regs.getXReg r).toBitVec = a) :
    Match (Env.ofMachine m [(fb m0, 144), (a, 24)])
      (init [(144, true), (24, false)] (.ptr 0 0) [(r, .ptr 1 0)]) m :=
  match_ofMachine ⟨rfl, fun _ ↦ Arrays.frame_aligned h (by decide : 144 ≤ S) rfl, rfl, nofun, trivial⟩
    (by rw [hf.sp]; simp [Sym.eval]) ⟨by change _ = a + 0#64; rw [BitVec.add_zero]; exact hr, trivial⟩
    trivial trivial trivial

private theorem scratch [Labels] {m0 m m' : MachineData} {a : BitVec 64} {A B : SState}
    (hS : StackOk m0 S) (hf : Fr m0 m) (h0 : Match (Env.ofMachine m [(fb m0, 144), (a, 24)]) A m)
    (h1 : Match (Env.ofMachine m [(fb m0, 144), (a, 24)]) B m')
    (hwf : (Env.ofMachine m [(fb m0, 144), (a, 24)]).WF)
    (hk : Whir.keepsRegs A B (Whir.freeRegs slots) = true)
    (hw : ∀ w ∈ B.mem, w.r = 0 ∧ w.off + w.n ≤ 96) : Fr m0 m' :=
  hf.of_block h0 h1 hwf rfl hk (r := 0) rfl (by native_decide) hw
    (fun p hp ↦ .inr (inRange_frame_sub hS (F := 144) (by native_decide) (o := 0) (n := 96) (by native_decide)
      (by simpa only [NativeRustcVm.addr_add_zero] using hp)))
    (fun q hq j hj ↦ by
      have hg : 96 ≤ q.1 ∧ q.1 + 8 ≤ 144 := by revert q; native_decide
      have hn := not_inRange_slot hS (F := 144) (by native_decide) (o := 0) (n := 96)
        (by native_decide) hg.2 hj (.inl hg.1)
      simpa only [NativeRustcVm.addr_add_zero] using hn)

private theorem word_keep [Labels] {m0 m m' : MachineData} {a : BitVec 64} {B : SState}
    (hm : Match (Env.ofMachine m [(fb m0, 144), (a, 24)]) B m')
    (hwf : (Env.ofMachine m [(fb m0, 144), (a, 24)]).WF) {o lo : Nat} {w : UInt64}
    (hle : o + 8 ≤ lo) (_hF : o + 8 ≤ 144) (hw : ∀ v ∈ B.mem, v.r = 0 ∧ lo ≤ v.off)
    (hv : WordAt m.dmem (fb m0 + BitVec.ofNat 64 o) w) :
    WordAt m'.dmem (fb m0 + BitVec.ofNat 64 o) w := by
  refine Arrays.bytesAt_congr hv fun j hj ↦ hm.get?_mem0 hwf ?_
  rw [NativeRustcVm.length_wordBytes] at hj
  rintro ⟨v, hmem, b, sz, hb, h1, _⟩
  obtain ⟨hr, hlo⟩ := hw v hmem
  rw [hr] at hb
  cases hb
  rw [NativeRustcVm.addr_add_add, Arrays.toNat_add_ofNat' (by
    have := hwf.noWrap 0 (fb m0) 144 rfl
    omega)] at h1
  omega

private theorem elem_at {m0 m : MachineData} (hS : StackOk m0 S) (hf : Fr m0 m) {a n i}
    (hr : Readable m0 a (24 * n)) (ho : OffStack m0 a (24 * n) S) (hi : i < n) :
    EWAt m.dmem (a + BitVec.ofNat 64 (24 * i)) ((ewsOf m0.dmem a n)[i]'(by simp; exact hi)) := by
  have he := Arrays.elem_of_apart (oa := 0) (on := 0)
    (fun p hn ↦ hf.same p (fun h ↦ h.elim (fun ⟨_, hm, _⟩ ↦ List.not_mem_nil hm) (fun hp ↦ hn (.inr hp))))
    hS hr.2 ho (Arrays.apart_zero _ _) Arrays.noWrap_zero hi
  exact he ▸ NativeRustcVm.ewAt_of_mapped (hf.readable (Readable.sub hr (by omega))).1

private theorem frameArg {m0 m : MachineData} (hS : StackOk m0 S) (hf : Fr m0 m) {o : Nat}
    (hle : o + 24 ≤ 144) : Readable m (fb m0 + BitVec.ofNat 64 o) 24 ∧
      OffStack m (fb m0 + BitVec.ofNat 64 o) 24 ewMulStack := by
  refine ⟨hf.readable (Readable.sub (frame_readable hS) hle), ?_⟩
  have hsize : 144 + ewMulStack ≤ S := by native_decide
  have hN : S ≤ m0.regs.SP.toNat := hS.2.1
  have he : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have ht := m0.regs.SP.toBitVec.isLt
  have hsp := toNat_sp_sub hf.sp (show 144 ≤ m0.regs.SP.toNat by omega)
  have hfb := (Arrays.frame_ok hS (by decide : 144 ≤ S)).2.2
  unfold OffStack Apart
  apply Or.inr
  rw [toNat_stackBelow (show ewMulStack ≤ m.regs.SP.toNat by omega), hsp,
    Arrays.toNat_add_ofNat' (by rw [hfb]; omega), hfb]
  omega

variable [Host] {k : Nat} {m0 : MachineData}

private theorem finish (hp : Placed code k) (h : EqEvalPre m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b4Offset)) (hf : Fr m0 st.data) (ho : st.data.regs.X19 = m0.regs.X0)
    (hv : EWAt st.data.dmem (fb m0 + BitVec.ofNat 64 8) (acc m0 (cnt m0))) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  let env := Env.ofMachine st.data [(fb m0, 144), (m0.regs.X0.toBitVec, 24)]
  have hwf : env.WF := frame_env h.1 hf h.2.2.2.1 h.2.2.2.2
  have hm : Match env exitS st.data := frame_match h.1 hf (congrArg UInt64.toBitVec ho)
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) run_b4 hwf hpc hm fun u hu hpu ↦ .done _ ?_
  rw [← after_eq run_b4] at hu
  obtain ⟨hsaved, h30⟩ := hf.ret (rs := [(m0.regs.X0.toBitVec, 24)]) hu hwf (by simp [slots]) b4_restores.1
  obtain ⟨l0, l1, l2⟩ := load_ew (env := env) (r := 0) (o := 8) hv
  have hw := KeccakGkr.Match.ewAt_write hu (r := 1) (o := 0) rfl (by decide : 0 + 24 ≤ 24)
    (v0 := .load 0 8 8) (v1 := .load 0 16 8) (v2 := .load 0 24 8) (by native_decide) (by native_decide) (by native_decide)
  refine ⟨hpu.trans (by simp [retOf, h30]), ?_, ?_, hsaved⟩
  · rw [eqEval_eq_acc]
    simpa only [Sym.eval, l0, l1, l2, UInt64.ofBitVec_toBitVec, NativeRustcVm.addr_add_zero] using hw
  · intro p hn
    rw [same_region_le hu hwf (r := 1) rfl (Nat.le_refl _) b4_restores.2 p (fun hp ↦ hn (.inl hp))]
    exact hf.same p (fun h ↦ h.elim (fun ⟨_, hm, _⟩ ↦ List.not_mem_nil hm) (fun hp ↦ hn (.inr hp)))

private theorem advance (hp : Placed code k) (h : EqEvalPre m0) {st : MachineState} {i : Nat}
    (hi : i < cnt m0) (hpc : st.pc = Host.addrOf (k + b3Offset)) (hf : Fr m0 st.data)
    (ho : st.data.regs.X19 = m0.regs.X0)
    (hl : st.data.regs.X21.toBitVec = m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * i))
    (hr : st.data.regs.X20.toBitVec = m0.regs.X3.toBitVec + BitVec.ofNat 64 (24 * i))
    (hn : st.data.regs.X22.toNat = cnt m0 - i)
    (hv : EWAt st.data.dmem (fb m0 + BitVec.ofNat 64 8) (acc m0 (i + 1))) :
    Eventually (step1 Host.exe) (fun u ↦ Goal m0 u ∨ (i + 1 < cnt m0 ∧
      u.pc = Host.addrOf (k + b2Offset) ∧ Inv m0 (i + 1) u.data)) st := by
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 (Env.wf_nil _) hpc (match_nil _)
    fun u hu hpu ↦ ?_
  rw [← after_eq run_b3] at hu
  have hf' := hf.of_regs (match_nil _) hu (Env.wf_nil _) rfl b3_keeps.1 b3_keeps.2
  have hd : u.data.dmem = st.data.dmem := hu.dmem_eq (Env.wf_nil _) b3_keeps.2
  have hout := (Match.reg_eq (match_nil _) hu (r := .X19) rfl rfl).trans ho
  simp only [PcOk] at hpu
  sym_simp at hpu
  have hb := pc_ne hpu
  by_cases hend : i + 1 = cnt m0
  · have hz : st.data.regs.X22.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by
      change st.data.regs.X22.toNat = 1
      omega)
    have he := (hb.2 hz).trans (by rw [Nat.add_assoc])
    exact (finish hp h he hf' hout (hd ▸ hend ▸ hv)).mono fun _ q ↦ .inl q
  · have hlt : i + 1 < cnt m0 := by omega
    have hz : st.data.regs.X22.toBitVec ≠ 1#64 := by
      intro he
      have := congrArg BitVec.toNat he
      change st.data.regs.X22.toNat = 1 at this
      omega
    refine .done _ (.inr ⟨hlt, (hb.1 hz).trans (hp.label label_2_at), hf', hout, ?_, ?_, ?_, hd ▸ hv⟩)
    · have hreg := hu.regs .X20 (.bin .add .W64 (.reg .X20) (.lit 24)) rfl
      sym_simp at hreg
      change u.data.regs.X20.toBitVec = _ at hreg
      rw [hreg, Env.ofMachine_regs, show (st.data.regs.getXReg .X20).toBitVec = _ from hr, NativeRustcVm.addr_add_add]
      rfl
    · have hreg := hu.regs .X21 (.bin .add .W64 (.reg .X21) (.lit 24)) rfl
      sym_simp at hreg
      change u.data.regs.X21.toBitVec = _ at hreg
      rw [hreg, Env.ofMachine_regs, show (st.data.regs.getXReg .X21).toBitVec = _ from hl, NativeRustcVm.addr_add_add]
      rfl
    · have hreg := hu.regs .X22 (.bin .sub .W64 (.reg .X22) (.lit 1)) rfl
      sym_simp at hreg
      change u.data.regs.X22.toBitVec = st.data.regs.X22.toBitVec - 1#64 at hreg
      rw [← UInt64.toNat_toBitVec, hreg, BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, UInt64.toNat_toBitVec]
        change 1 ≤ st.data.regs.X22.toNat
        omega), UInt64.toNat_toBitVec]
      change st.data.regs.X22.toNat - 1 = _
      omega

private theorem split_placed (hp : Placed code k) :
    b2a.IsInfixAt Host.prog (k + b2Offset) ∧ b2b.IsInfixAt Host.prog (k + b2Offset + b2a.length) ∧
      b2c.IsInfixAt Host.prog (k + b2Offset + b2a.length + b2b.length) := by
  have h := b2_in_code.trans hp.1 (by simp [b2])
  rw [show b2 = b2a ++ b2b ++ b2c by native_decide] at h
  exact ⟨h.append.1.append.1, h.append.1.append.2, by simpa only [List.length_append, Nat.add_assoc] using h.append.2⟩

omit [Host] in
private theorem factor_write [Labels] {m0 b c : MachineData} {left : BitVec 64} {x z : EW}
    (hc : Match (Env.ofMachine b [(fb m0, 144), (left, 24)]) (after b2c leftS) c)
    (h0 : (b.regs.getXReg .X10).toBitVec = (x.c0 ^^^ z.c0 ^^^ 1).toBitVec)
    (h1 : (b.regs.getXReg .X8).toBitVec = (z.c1 ^^^ x.c1).toBitVec)
    (h2 : (b.regs.getXReg .X12).toBitVec = z.c2.toBitVec)
    (hx : (Env.ofMachine b [(fb m0, 144), (left, 24)]).load 1 16 8 = x.c2.toBitVec) :
    EWAt c.dmem (fb m0 + BitVec.ofNat 64 72) (1 + x + z) := by
  have hw := KeccakGkr.Match.ewAt_write hc (r := 0) (o := 72) rfl (by decide : 72 + 24 ≤ 144)
    (v0 := .reg .X10) (v1 := .reg .X8) (v2 := .bin .eor .W64 (.reg .X12) (.load 1 16 8))
    (by native_decide) (by native_decide) (by native_decide)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at hw
  change EWAt c.dmem (fb m0 + BitVec.ofNat 64 72)
    ⟨UInt64.ofBitVec (b.regs.getXReg .X10).toBitVec, UInt64.ofBitVec (b.regs.getXReg .X8).toBitVec,
      UInt64.ofBitVec ((b.regs.getXReg .X12).toBitVec ^^^
        (Env.ofMachine b [(fb m0, 144), (left, 24)]).load 1 16 8)⟩ at hw
  rw [h0, h1, h2, hx, ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec,
    UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at hw
  have e0 : x.c0 ^^^ z.c0 ^^^ 1 = x.c0 ^^^ 1 ^^^ z.c0 := by ac_rfl
  rw [e0, UInt64.xor_comm z.c1 x.c1, UInt64.xor_comm z.c2 x.c2] at hw
  rw [Arrays.one_add]
  exact hw

private theorem multiply (hp : Placed code k) (h : EqEvalPre m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {i : Nat} {c : MachineState} (hi : i < cnt m0) (fc : Fr m0 c.data)
    (ho : c.data.regs.X19 = m0.regs.X0)
    (hl : c.data.regs.X21.toBitVec = m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * i))
    (hr : c.data.regs.X20.toBitVec = m0.regs.X3.toBitVec + BitVec.ofNat 64 (24 * i))
    (hn : c.data.regs.X22.toNat = cnt m0 - i)
    (arg0 : c.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 8)
    (arg1 : c.data.regs.X1.toBitVec = fb m0 + BitVec.ofNat 64 32)
    (arg2 : c.data.regs.X2.toBitVec = fb m0 + BitVec.ofNat 64 72)
    (hcopy : EWAt c.data.dmem (fb m0 + BitVec.ofNat 64 32) (acc m0 i))
    (hfac : EWAt c.data.dmem (fb m0 + BitVec.ofNat 64 72)
      (1 + (lft m0)[i]'(lt_l hi) + (rgt m0)[i]'(lt_r hi)))
    {env : Env} (hpc : PcOk env (.call NativeRustcVmArm.Vm.EWMul.entryLabel) (Host.addrOf (k + b3Offset)) c) :
    Eventually (step1 Host.exe) (fun u ↦ Goal m0 u ∨ (i + 1 < cnt m0 ∧
      u.pc = Host.addrOf (k + b2Offset) ∧ Inv m0 (i + 1) u.data)) c := by
  have hS := h.1
  have hsize : 144 + ewMulStack ≤ S := by native_decide
  have hpre : EWMulPre c.data := by
    unfold EWMulPre
    rw [arg0, arg1, arg2]
    obtain ⟨r0, s0⟩ := frameArg hS fc (o := 8) (by native_decide)
    obtain ⟨r1, s1⟩ := frameArg hS fc (o := 32) (by native_decide)
    obtain ⟨r2, s2⟩ := frameArg hS fc (o := 72) (by native_decide)
    exact ⟨fc.stackOk hS rfl hsize, r0, s0, r1, s1, r2, s2⟩
  refine call_then hpc hmul hpre fun v hret ⟨hmul', hm', hsv⟩ ↦ ?_
  rw [arg0, arg1, arg2] at hmul'
  rw [arg0] at hm'
  have hv : EWAt v.data.dmem (fb m0 + BitVec.ofNat 64 8) (acc m0 (i + 1)) := by
    rw [acc_succ m0 hi]
    exact hmul' _ _ hcopy hfac
  have hsame : SameOutside c.data.dmem v.data.dmem (fun p ↦
      InAny [⟨fb m0 + BitVec.ofNat 64 8, 24⟩] p ∨ InRange (stackBelow c.data ewMulStack) ewMulStack p) :=
    NativeRustcVm.SameOutside.mono hm' fun _ hh ↦ hh.elim
      (fun q ↦ .inl ⟨⟨_, 24⟩, by simp, NativeRustcVmArm.inRange_iff.mp q⟩) .inr
  have fv := fc.call_out hS hsize (by decide : 8 + 24 ≤ 144)
    (by decide : ∀ q ∈ slots, 8 + 24 ≤ q.1 ∧ q.1 + 8 ≤ 144) hsame hsv
  exact advance hp h hi hret fv ((hsv.1 .X19 rfl).trans ho)
    ((congrArg UInt64.toBitVec (hsv.1 .X21 rfl)).trans hl)
    ((congrArg UInt64.toBitVec (hsv.1 .X20 rfl)).trans hr)
    ((congrArg UInt64.toNat (hsv.1 .X22 rfl)).trans hn) hv

private theorem step (hp : Placed code k) (h : EqEvalPre m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {i : Nat} {st : MachineState} (hi : i < cnt m0) (hs : Inv m0 i st.data)
    (hpc : st.pc = Host.addrOf (k + b2Offset)) :
    Eventually (step1 Host.exe) (fun u ↦ Goal m0 u ∨ (i + 1 < cnt m0 ∧
      u.pc = Host.addrOf (k + b2Offset) ∧ Inv m0 (i + 1) u.data)) st := by
  obtain ⟨hS, hL, hR, _, _⟩ := id h
  let left := m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * i)
  let right := m0.regs.X3.toBitVec + BitVec.ofNat 64 (24 * i)
  let x := (lft m0)[i]'(lt_l hi)
  let z := (rgt m0)[i]'(lt_r hi)
  have hiL : i < m0.regs.X2.toNat := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hiR : i < m0.regs.X4.toNat := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have bL : 24 * i + 24 ≤ 24 * m0.regs.X2.toNat := by omega
  have bR : 24 * i + 24 ≤ 24 * m0.regs.X4.toNat := by omega
  have rl := Readable.sub hL.1 bL
  have rr := Readable.sub hR.1 bR
  have ol := Whir.OffStack.sub hL.2 hL.1.2 bL
  have or' := Whir.OffStack.sub hR.2 hR.1.2 bR
  obtain ⟨pa, pb, pc⟩ := split_placed hp
  -- First two left limbs; copy the first two accumulator limbs.
  let ea := Env.ofMachine st.data [(fb m0, 144), (left, 24)]
  have wa : ea.WF := frame_env hS hs.frame rl ol
  have ma : Match ea leftS st.data := frame_match hS hs.frame hs.left
  refine exec_at pa run_b2a wa hpc ma fun a ha pca ↦ ?_
  rw [← after_eq run_b2a] at ha
  have fa := scratch hS hs.frame ma ha wa b2a_keeps.1 (fun w hw ↦ ⟨(b2a_keeps.2 w hw).1, by
    have := (b2a_keeps.2 w hw).2.2; omega⟩)
  obtain ⟨al0, al1, al2⟩ := load_ew (env := ea) (r := 0) (o := 8) hs.value
  have xa : EWAt st.data.dmem (left + BitVec.ofNat 64 0) x := by
    rw [NativeRustcVm.addr_add_zero]
    exact elem_at hS hs.frame hL.1 hL.2 hiL
  obtain ⟨xl0, xl1, _⟩ := load_ew (env := ea) (r := 1) (o := 0) xa
  have a0 := Sumcheck.Match.wordAt_write ha (r := 0) (o := 32) rfl (by decide : 32 + 8 ≤ 144)
    (v := .load 0 8 8) (by native_decide)
  have a1 := Sumcheck.Match.wordAt_write ha (r := 0) (o := 40) rfl (by decide : 40 + 8 ≤ 144)
    (v := .load 0 16 8) (by native_decide)
  simp only [Sym.eval, al0, al1, UInt64.ofBitVec_toBitVec] at a0 a1
  have a2 : WordAt a.data.dmem (fb m0 + BitVec.ofNat 64 24) (acc m0 i).c2 := by
    obtain ⟨_, _, h2⟩ := NativeRustcVm.ewAt_iff.mp hs.value
    rw [NativeRustcVm.addr_add_add] at h2
    exact word_keep ha wa (by decide : 24 + 8 ≤ 32) (by native_decide) (fun w hw ↦
      ⟨(b2a_keeps.2 w hw).1, (b2a_keeps.2 w hw).2.1⟩) h2
  have ar := (congrArg UInt64.toBitVec (Match.reg_eq ma ha (r := .X20) rfl rfl)).trans hs.right
  -- All three right limbs; complete the accumulator copy and XOR the low and middle limbs.
  let eb := Env.ofMachine a.data [(fb m0, 144), (right, 24)]
  have wb : eb.WF := frame_env hS fa rr or'
  have mb : Match eb rightS a.data := frame_match hS fa ar
  refine exec_at pb run_b2b wb pca mb fun b hb pcb ↦ ?_
  rw [← after_eq run_b2b] at hb
  have fb' := scratch hS fa mb hb wb b2b_keeps.1 (fun w hw ↦ ⟨(b2b_keeps.2 w hw).1, by
    have := (b2b_keeps.2 w hw).2.2; omega⟩)
  have b0 := word_keep hb wb (by decide : 32 + 8 ≤ 48) (by native_decide)
    (fun w hw ↦ ⟨(b2b_keeps.2 w hw).1, (b2b_keeps.2 w hw).2.1⟩) a0
  have b1 := word_keep hb wb (by decide : 40 + 8 ≤ 48) (by native_decide)
    (fun w hw ↦ ⟨(b2b_keeps.2 w hw).1, (b2b_keeps.2 w hw).2.1⟩) a1
  have b2 := Sumcheck.Match.wordAt_write hb (r := 0) (o := 48) rfl (by decide : 48 + 8 ≤ 144)
    (v := .reg .X10) (by native_decide)
  have ha2 : (a.data.regs.getXReg .X10).toBitVec = (acc m0 i).c2.toBitVec :=
    (ha.regs .X10 (.load 0 24 8) rfl).trans al2
  change WordAt b.data.dmem (fb m0 + BitVec.ofNat 64 48)
    (UInt64.ofBitVec (a.data.regs.getXReg .X10).toBitVec) at b2
  rw [ha2, UInt64.ofBitVec_toBitVec] at b2
  have zb : EWAt a.data.dmem (right + BitVec.ofNat 64 0) z := by
    rw [NativeRustcVm.addr_add_zero]
    exact elem_at hS fa hR.1 hR.2 hiR
  obtain ⟨zl0, zl1, zl2⟩ := load_ew (env := eb) (r := 1) (o := 0) zb
  have ha0 : (a.data.regs.getXReg .X11).toBitVec = x.c0.toBitVec := (ha.regs .X11 (.load 1 0 8) rfl).trans xl0
  have ha1 : (a.data.regs.getXReg .X8).toBitVec = x.c1.toBitVec := (ha.regs .X8 (.load 1 8 8) rfl).trans xl1
  have hb0 : (b.data.regs.getXReg .X10).toBitVec = (x.c0 ^^^ z.c0 ^^^ 1).toBitVec := by
    rw [hb.regs .X10 (.bin .eor .W64 (.bin .eor .W64 (.reg .X11) (.load 1 0 8)) (.lit 1)) rfl]
    sym_simp
    rw [Env.ofMachine_regs, ha0, zl0, UInt64.toBitVec_xor, UInt64.toBitVec_xor]
    rfl
  have hb1 : (b.data.regs.getXReg .X8).toBitVec = (z.c1 ^^^ x.c1).toBitVec := by
    rw [hb.regs .X8 (.bin .eor .W64 (.load 1 8 8) (.reg .X8)) rfl]
    sym_simp
    rw [Env.ofMachine_regs, ha1, zl1, UInt64.toBitVec_xor]
  have hb2 : (b.data.regs.getXReg .X12).toBitVec = z.c2.toBitVec := (hb.regs .X12 (.load 1 16 8) rfl).trans zl2
  have al : (a.data.regs.getXReg .X21).toBitVec = left := by
    rw [ha.regs .X21 (.ptr 1 0) rfl]; exact Arrays.add_ofNat_zero _
  have bl := (congrArg UInt64.toBitVec (Match.reg_eq mb hb (r := .X21) rfl rfl)).trans al
  -- The last left limb and the final factor stores, immediately before the multiply call.
  let ec := Env.ofMachine b.data [(fb m0, 144), (left, 24)]
  have wc : ec.WF := frame_env hS fb' rl ol
  have mc : Match ec leftS b.data := frame_match hS fb' bl
  refine exec_at pc run_b2c wc pcb mc fun c hc pcc ↦ ?_
  rw [← after_eq run_b2c] at hc
  have fc := scratch hS fb' mc hc wc b2c_keeps.1 (fun w hw ↦ ⟨(b2c_keeps.2 w hw).1, (b2c_keeps.2 w hw).2.2⟩)
  have keep : ∀ w ∈ (after b2c leftS).mem, w.r = 0 ∧ 64 ≤ w.off :=
    fun w hw ↦ ⟨(b2c_keeps.2 w hw).1, (b2c_keeps.2 w hw).2.1⟩
  have hcopy : EWAt c.data.dmem (fb m0 + BitVec.ofNat 64 32) (acc m0 i) := by
    rw [NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
    exact ⟨word_keep hc wc (by native_decide) (by native_decide) keep b0,
      word_keep hc wc (by native_decide) (by native_decide) keep b1, word_keep hc wc (by native_decide) (by native_decide) keep b2⟩
  have xc : EWAt b.data.dmem (left + BitVec.ofNat 64 0) x := by
    rw [NativeRustcVm.addr_add_zero]
    exact elem_at hS fb' hL.1 hL.2 hiL
  obtain ⟨_, _, xl2⟩ := load_ew (env := ec) (r := 1) (o := 0) xc
  have hfac := factor_write hc hb0 hb1 hb2 xl2
  have arg0 : c.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 8 := by
    rw [show c.data.regs.X0 = b.data.regs.X0 from Match.reg_eq mc hc (r := .X0) rfl rfl,
      show b.data.regs.X0 = a.data.regs.X0 from Match.reg_eq mb hb (r := .X0) rfl rfl]
    exact ha.regs .X0 (.ptr 0 8) rfl
  have arg1 : c.data.regs.X1.toBitVec = fb m0 + BitVec.ofNat 64 32 := by
    rw [show c.data.regs.X1 = b.data.regs.X1 from Match.reg_eq mc hc (r := .X1) rfl rfl,
      show b.data.regs.X1 = a.data.regs.X1 from Match.reg_eq mb hb (r := .X1) rfl rfl]
    exact ha.regs .X1 (.ptr 0 32) rfl
  have arg2 : c.data.regs.X2.toBitVec = fb m0 + BitVec.ofNat 64 72 := by
    rw [show c.data.regs.X2 = b.data.regs.X2 from Match.reg_eq mc hc (r := .X2) rfl rfl,
      show b.data.regs.X2 = a.data.regs.X2 from Match.reg_eq mb hb (r := .X2) rfl rfl]
    exact ha.regs .X2 (.ptr 0 72) rfl
  have vo := (Match.reg_eq mc hc (r := .X19) rfl rfl).trans
    ((Match.reg_eq mb hb (r := .X19) rfl rfl).trans ((Match.reg_eq ma ha (r := .X19) rfl rfl).trans hs.output))
  have vn := congrArg UInt64.toNat ((Match.reg_eq mc hc (r := .X22) rfl rfl).trans
    ((Match.reg_eq mb hb (r := .X22) rfl rfl).trans (Match.reg_eq ma ha (r := .X22) rfl rfl)))
  have vl : (c.data.regs.getXReg .X21).toBitVec = left := by
    rw [hc.regs .X21 (.ptr 1 0) rfl]
    exact Arrays.add_ofNat_zero _
  have vr : (c.data.regs.getXReg .X20).toBitVec = right := by
    rw [Match.reg_eq mc hc (r := .X20) rfl rfl, hb.regs .X20 (.ptr 1 0) rfl]
    exact Arrays.add_ofNat_zero _
  exact multiply hp h hmul hi fc vo vl vr (vn.trans hs.count) arg0 arg1 arg2 hcopy hfac
    (env := ec) ⟨pcc.1, pcc.2.trans (by simp only [Nat.add_assoc]; congr 1)⟩

private theorem loop (hp : Placed code k) (h : EqEvalPre m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    ∀ n i (st : MachineState), cnt m0 - i = n → i < cnt m0 → Inv m0 i st.data →
      st.pc = Host.addrOf (k + b2Offset) → Eventually (step1 Host.exe) (Goal m0) st := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i st hn hi hs hpc
    refine (step hp h hmul hi hs hpc).bind fun u hu ↦ ?_
    rcases hu with hu | ⟨hi', hpc', hs'⟩
    · exact .done _ hu
    · exact ih _ (by omega) (i + 1) u rfl hi' hs' hpc'

/-- `eq_eval` meets its contract at the ingested function's placement. -/
theorem eqEval_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label entryLabel) EqEvalPre EqEvalPost := by
  intro m0 h
  rw [show Labels.label entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  obtain ⟨hwf, hm⟩ := Arrays.entry_match h.1 (by decide : 144 ≤ S) rfl
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf hm fun t ht hpc ↦ ?_
  rw [← after_eq run_b0] at ht
  have hf : Fr m0 t.data := Frame.of_entry h.1 (by native_decide) hwf ht rfl entry_frame.1 entry_frame.2.2 entry_frame.2.1
  have ha : EWAt t.data.dmem (fb m0 + BitVec.ofNat 64 8) (acc m0 0) :=
    KeccakGkr.Match.ewAt_write ht (r := 0) (o := 8) rfl (by native_decide)
      (v0 := .lit 1) (v1 := .lit 0) (v2 := .lit 0) (by native_decide) (by native_decide) (by native_decide)
  have ho : t.data.regs.X19 = m0.regs.X0 := UInt64.toBitVec_inj.mp (ht.regs .X19 (.reg .X0) rfl)
  let nS := Sym.ite (.cmp .ult .W64 (.reg .X4) (.reg .X2)) (.reg .X4) (.reg .X2)
  have hn : (nS.eval (Arrays.frameEnv m0 m0 144)).toNat = cnt m0 := by
    simp only [nS, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
    exact Arrays.min_toNat _ _
  have hc : t.data.regs.X22.toNat = cnt m0 := (congrArg BitVec.toNat (ht.regs .X22 nS rfl)).trans hn
  have hz : (SBool.cmp .eq .W64 nS (.lit 0)).eval (Arrays.frameEnv m0 m0 144) = decide (cnt m0 = 0) := by
    simp only [SBool.eval, CmpOp.apply, low_W64]
    rw [Whir.bv_beq_toNat, hn]
    rfl
  simp only [PcOk] at hpc
  change t.pc = (if (SBool.cmp .eq .W64 nS (.lit 0)).eval (Arrays.frameEnv m0 m0 144) = true then Labels.label label_3
    else Host.addrOf (k + b0Offset + b0.length)) at hpc
  rw [hz] at hpc
  by_cases he : cnt m0 = 0
  · simp only [he, decide_true, ↓reduceIte] at hpc
    exact finish hp h (hpc.trans (hp.label label_3_at)) hf ho (he.symm ▸ ha)
  · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
    refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 (Env.wf_nil _)
      (hpc.trans (by rw [Nat.add_assoc]; congr 1)) (match_nil _) fun u hu hpu ↦ ?_
    rw [← after_eq run_b1] at hu
    have hf' := hf.of_regs (match_nil _) hu (Env.wf_nil _) rfl b1_keeps.1 b1_keeps.2
    have hd : u.data.dmem = t.data.dmem := hu.dmem_eq (Env.wf_nil _) b1_keeps.2
    refine loop hp h hmul (cnt m0) 0 u (Nat.sub_zero _) (Nat.pos_of_ne_zero he) ?_
      (hpu.trans (by rw [Nat.add_assoc]; congr 1))
    refine ⟨hf', (Match.reg_eq (match_nil _) hu (r := .X19) rfl rfl).trans ho, ?_, ?_, ?_, hd ▸ ha⟩
    · have hreg := Match.reg_eq hm ht (r := .X3) rfl rfl
      have hreg' := hu.regs .X20 (.reg .X3) rfl
      change u.data.regs.X20.toBitVec = (t.data.regs.getXReg .X3).toBitVec at hreg'
      rw [hreg', hreg, Nat.mul_zero, NativeRustcVm.addr_add_zero]
      rfl
    · have hreg := Match.reg_eq hm ht (r := .X1) rfl rfl
      have hreg' := hu.regs .X21 (.reg .X1) rfl
      change u.data.regs.X21.toBitVec = (t.data.regs.getXReg .X1).toBitVec at hreg'
      rw [hreg', hreg, Nat.mul_zero, NativeRustcVm.addr_add_zero]
      rfl
    · rw [Nat.sub_zero]
      exact (congrArg UInt64.toNat (Match.reg_eq (match_nil _) hu (r := .X22) rfl rfl)).trans hc

end
end NativeRustcVmArm.Arrays.EqEval
