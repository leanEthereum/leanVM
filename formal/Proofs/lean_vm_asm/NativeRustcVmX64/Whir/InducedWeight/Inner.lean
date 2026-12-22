module

public import NativeRustcVmX64.Whir.InducedWeight.Acc
public import Bridge.NativeRustcVmX64.Code.Vm.Kmul.Names

namespace NativeRustcVmX64.Whir.InducedWeight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.InducedWeight NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (EWAt WordAt ewOf_of_ewAt)
open NativeRustcVm.Transcript (off)
open NativeRustcVmX64.Field (midS frameEnv)
open NativeRustcVmX64.Arrays (eval_load eval_xor eval_add eval_reg wordAt_of_write ewAt_of_writes)
open NativeRustcVmX64.Whir.Leaf (apart_frame')

public section

abbrev KmulSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost

private theorem kmul_le : F + kmulStack ≤ N := by native_decide
private theorem mul_le : F + ewMulStack ≤ N := by native_decide

variable [Host] {k : Nat} {m : MachineData}

private theorem scalarCall (hkmul : KmulSpec) {st s : MachineState} {S : SState} {next : Int64}
    {R : MachineState → Prop} (hS : StackOk m N) (hf : Fr m st.data)
    (hm : Match (frameEnv m st.data F (fun _ ↦ 0) next.toBitVec) S s.data)
    (hpc : PcOk (frameEnv m st.data F (fun _ ↦ 0) next.toBitVec)
      (.call NativeRustcVmX64.Vm.Kmul.entryLabel) next s)
    (hfoot : CallFoot (midS F) S) {a b : UInt64}
    (h0 : reg s.data .rdi = a.toBitVec) (h1 : reg s.data .rsi = b.toBitVec)
    (cont : ∀ s' : MachineState, s'.pc = next → Fr m s'.data →
      reg s'.data .rax = (kmul a b).toBitVec → Saved s.data s'.data →
      (∀ o n, o + n ≤ F + 8 → Keep m s.data.dmem s'.data.dmem o n) →
      Eventually (step1 Host.exe) R s') : Eventually (step1 Host.exe) R s := by
  have hwf := hf.wf (vars := fun _ ↦ 0) (ret := next.toBitVec) hS frame_le
  have hsp := rsp_call hm hfoot.2.1
  refine callLocal hkmul hf hS kmul_le (o := 0) (n := 0) (by native_decide) hwf hf.mid_match hm hpc
    hfoot (stackOk_callee hS (fun p h ↦ hm.kept hwf p (hf.kept p h)) hsp kmul_le)
    (fun _ ⟨_, hc, hv⟩ ↦ ⟨hv, fun p hp ↦ hc p fun h ↦ hp (.inr h)⟩)
    fun s' hp' hf' ⟨hv, hc, hsv⟩ ↦ ?_
  rw [h0, h1, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at hv
  exact cont s' hp' hf' hv hsv fun o n hl i hi ↦ by
    rw [addr_add]
    exact hc _ (not_inRange_callee hS hsp kmul_le (by omega))

private theorem preserveScalar {st s : MachineData} {S : SState} {ret : BitVec 64}
    (hm : Match (frameEnv m st F (fun _ ↦ 0) ret) S s)
    (hwf : (frameEnv m st F (fun _ ↦ 0) ret).WF)
    {s' : MachineData} (hk : ∀ o n, o + n ≤ F + 8 → Keep m s.dmem s'.dmem o n)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ (w.off = 144 ∧ w.n = 8))) :
    ∀ o n, 8 ≤ o → o + n ≤ F + 8 → (o + n ≤ 144 ∨ 152 ≤ o) → Keep m st.dmem s'.dmem o n := by
  intro o n ho hl hp
  exact (keepBlock hm hwf (o := o) (n := n) rfl hl fun w h ↦ by
    obtain ⟨hr, hh⟩ := hw w h
    exact ⟨hr, by omega⟩).trans (hk o n hl)

/-- The extension multiplication consumes the product and the three computed limbs. -/
private theorem multiply (hp : Placed code k) (hmul : MulSpec) (p : Pre m) {st : MachineState}
    {j i : Nat} {q : UInt64} {x : EW} {v : UInt64}
    (hpc : st.pc = Host.addrOf (k + b14Offset)) (base : ProdBase m j q st.data)
    (hi : i < len m) (hstep : prod m j q (i + 1) = prod m j q i * indFactor x v)
    (hprod : EWAt st.data.dmem (loc m 152) (prod m j q i))
    (hr12 : reg st.data .r12 = loc m (224 + 8 * i))
    (hr14 : reg st.data .r14 = off (reg m .r9) (24 * i))
    (hr15 : reg st.data .r15 = BitVec.ofNat 64 (len m - i))
    (hb : reg st.data .rbx = (kmul (1 ^^^ v) x.c0).toBitVec)
    (hc : reg st.data .rbp = (kmul (1 ^^^ v) x.c1).toBitVec)
    (hd : reg st.data .rax = (kmul (1 ^^^ v) x.c2).toBitVec)
    (again : ∀ s : MachineState, s.pc = Host.addrOf (k + b11Offset) → Inner m j q (i + 1) s.data →
      Eventually (step1 Host.exe) (Goal m) s)
    (done : ∀ s : MachineState, s.pc = Host.addrOf (k + b6Offset) → ProdBase m j q s.data →
      reg s.data .rbp = loc m 152 → EWAt s.data.dmem (loc m 40) (prod m j q (len m)) →
      Eventually (step1 Host.exe) (Goal m) s) : Eventually (step1 Host.exe) (Goal m) st := by
  have hS := p.1.1
  have hf := base.fixed.fr
  let e := frameEnv m st.data F (fun _ ↦ 0) (Host.addrOf (k + b15Offset)).toBitVec
  have hwf : e.WF := hf.wf hS frame_le
  refine exec_at (b14_in_code.trans hp.1 (by simp [b14])) run_b14 hwf
    (by intro _ _; rw [Env.ofMachine_ret, Nat.add_assoc, b14_next]) hpc hf.mid_match
    fun s1 hm hp1 ↦ ?_
  rw [Nat.add_assoc, b14_next] at hp1
  have hfoot : CallFoot (midS F) (after b14 (midS F)) := by unfold CallFoot; native_decide
  have hfoot1 := after_eq run_b14 ▸ hfoot
  have hsp := rsp_call hm hfoot1.2.1
  have hk := fun p h ↦ hm.kept hwf p (hf.kept p h)
  have h0 : reg s1.data .rdi = loc m 40 := hm.regs .rdi (.ptr 0 40) rfl
  have h1 : reg s1.data .rsi = loc m 152 := hm.regs .rsi (.ptr 0 152) rfl
  have h2 : reg s1.data .rdx = loc m 192 := hm.regs .rdx (.ptr 0 192) rfl
  have hp1m : EWMulPre s1.data := by
    refine ⟨stackOk_callee hS hk hsp mul_le, ?_, ?_, ?_⟩
    all_goals first | rw [h0] | rw [h1] | rw [h2]
    all_goals exact ewArg (localIn hS hk hsp (by native_decide) (by native_decide) (by native_decide) mul_le)
  have factor : EWAt s1.data.dmem (loc m 192) (indFactor x v) := by
    have he := ewAt_of_writes hm (r := 0) (o := 192) (b := fb m) (sz := F + 8) rfl (by native_decide)
      (u := .bin .xor .W64 (.reg .rbx) (.lit 1)) (v := .reg .rbp) (w := .reg .rax)
      (by native_decide) (by native_decide) (by native_decide)
    change EWAt _ _ (NativeRustcVmX64.ewArg (reg st.data .rbx ^^^ 1#64) (reg st.data .rbp) (reg st.data .rax)) at he
    rw [hb, hc, hd, show (1#64 : BitVec 64) = (1 : UInt64).toBitVec from rfl,
      ← UInt64.toBitVec_xor, NativeRustcVmX64.ewArg, UInt64.ofBitVec_toBitVec,
      UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at he
    rw [indFactor_eq]
    exact he
  have kb (o n : Nat) (he : o + n ≤ F + 8)
      (hw : ∀ w ∈ (after b14 (midS F)).mem, w.r = 0 ∧ (w.off + w.n ≤ o ∨ o + n ≤ w.off)) :=
    keepBlock hm hwf (o := o) (n := n) (rfl : e.regions[0]? = some (fb m, F + 8)) he (after_eq run_b14 ▸ hw)
  have hprod1 := kEW (kb 152 24 (by native_decide) (by native_decide)) hprod
  refine callLocal hmul hf hS mul_le (o := 40) (n := 24) (by native_decide) hwf hf.mid_match hm hp1 hfoot1 hp1m
    (fun _ ⟨_, hs, hv⟩ ↦ ⟨hv, h0 ▸ hs⟩) fun s2 hp2 hf2 ⟨hmulv, hs, hsv⟩ ↦ ?_
  rw [h0] at hs
  rw [h0, h1, h2, ewOf_of_ewAt hprod1, ewOf_of_ewAt factor] at hmulv
  have hval : EWAt s2.data.dmem (loc m 40) (prod m j q (i + 1)) := by
    rw [hstep]
    exact hmulv
  have kc (o n : Nat) (he : o + n ≤ F + 8) (ha : 40 + 24 ≤ o ∨ o + n ≤ 40) :=
    keepCall hS hsp mul_le (o := o) (l := n) (by native_decide) (by native_decide) he ha hs
  have fixed2 := base.fixed.keep hf2 ((kb 64 48 (by native_decide) (by native_decide)).trans (kc 64 48 (by native_decide) (by native_decide)))
    ((kb 728 504 (by native_decide) (by native_decide)).trans (kc 728 504 (by native_decide) (by native_decide)))
  have base2 := base.keep fixed2 ((kb 16 24 (by native_decide) (by native_decide)).trans (kc 16 24 (by native_decide) (by native_decide)))
    ((kb 112 32 (by native_decide) (by native_decide)).trans (kc 112 32 (by native_decide) (by native_decide)))
    ((kb 216 256 (by native_decide) (by native_decide)).trans (kc 216 256 (by native_decide) (by native_decide)))
  have r12 : reg s2.data .r12 = loc m (224 + 8 * i) := (hsv.1 .r12 rfl).trans ((hm.regs .r12 (.reg .r12) rfl).trans hr12)
  have r14 : reg s2.data .r14 = off (reg m .r9) (24 * i) := (hsv.1 .r14 rfl).trans ((hm.regs .r14 (.reg .r14) rfl).trans hr14)
  have r15 : reg s2.data .r15 = BitVec.ofNat 64 (len m - i) := (hsv.1 .r15 rfl).trans ((hm.regs .r15 (.reg .r15) rfl).trans hr15)
  have rbp : reg s2.data .rbp = loc m 152 := (hsv.1 .rbp rfl).trans (hm.regs .rbp (.ptr 0 152) rfl)
  let e2 := frameEnv m s2.data F
  have hwf2 : e2.WF := hf2.wf hS frame_le
  refine exec_at (b15_in_code.trans hp.1 (by simp [b15])) run_b15 hwf2 (by intro l h; cases h) hp2 hf2.mid_match
    fun s3 hm3 hp3 ↦ ?_
  have hfr3 := hf2.of_block hf2.mid_match hm3 hwf2 rfl (by native_decide)
  have hd3 : s3.data.dmem = s2.data.dmem := hm3.dmem_eq hwf2 rfl
  have b3 := base2.keep (fixed2.keep hfr3 (fun _ _ ↦ by rw [hd3]) (fun _ _ ↦ by rw [hd3]))
    (fun _ _ ↦ by rw [hd3]) (fun _ _ ↦ by rw [hd3]) (fun _ _ ↦ by rw [hd3])
  have hsub : BinOp.apply .sub .W64 (e2.regs .r15) 1#64 = BitVec.ofNat 64 (len m - (i + 1)) := by
    change BinOp.apply .sub .W64 (reg s2.data .r15) 1#64 = _
    rw [r15, NativeRustcVmX64.Whir.Leaf.sub64]
    have he : len m - i = (len m - (i + 1)) + 1 := by omega
    rw [he, BitVec.ofNat_add, BitVec.add_sub_cancel]
  have hts : (tab m).size ≤ rootCap := by simpa only [Array.length_toList] using base.fixed.table.1
  have hlen : len m ≤ 31 := le_trans (Nat.min_le_right _ _) hts
  have htest : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0))).eval e2 =
      decide (i + 1 < len m) := by
    simp only [SBool.eval, Sym.eval, hsub, CmpOp.apply, low_W64, bv_beq_toNat,
      NativeRustcVmX64.Arrays.toNat_ofNat_lt (by omega : len m - (i + 1) < 2 ^ 64)]
    change (!decide (len m - (i + 1) = 0)) = _
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  simp only [PcOk, htest] at hp3
  by_cases hn : i + 1 < len m
  · have hp11 : s3.pc = Host.addrOf (k + b11Offset) := by
      rw [show b11Offset = label_8Offset from rfl]
      simpa only [hn, decide_true, ↓reduceIte, hp.label label_8_at] using hp3
    have h14 : reg s3.data .r14 = off (reg m .r9) (24 * (i + 1)) := by
      refine (hm3.regs .r14 _ rfl).trans ?_
      rw [eval_add, eval_reg]
      change 24#64 + reg s2.data .r14 = _
      rw [r14, BitVec.add_comm (24#64), show 24 * (i + 1) = 24 * i + 24 by omega]
      exact addr_add _ (24 * i) 24
    have h12 : reg s3.data .r12 = loc m (224 + 8 * (i + 1)) := by
      refine (hm3.regs .r12 _ rfl).trans ?_
      rw [eval_add, eval_reg]
      change 8#64 + reg s2.data .r12 = _
      rw [r12, BitVec.add_comm (8#64), show 224 + 8 * (i + 1) = (224 + 8 * i) + 8 by omega]
      exact addr_add _ (224 + 8 * i) 8
    exact again s3 hp11 ⟨b3, hn, h14, h12, (hm3.regs .r15 _ rfl).trans hsub, hd3 ▸ hval⟩
  · have hp16 : s3.pc = Host.addrOf (k + b16Offset) := by
      simpa only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b15_next] using hp3
    have hwf3 := hfr3.wf (vars := fun _ ↦ 0) (ret := 0) hS frame_le
    refine exec_at (b16_in_code.trans hp.1 (by simp [b16])) run_b16 hwf3 (by intro l h; cases h) hp16
      hfr3.mid_match fun s4 hm4 hp4 ↦ ?_
    have hp6 : s4.pc = Host.addrOf (k + b6Offset) := by
      rw [show b6Offset = label_9Offset from rfl]
      simpa only [PcOk, hp.label label_9_at] using hp4
    have hf4 := hfr3.of_block hfr3.mid_match hm4 hwf3 rfl (by native_decide)
    have hd4 : s4.data.dmem = s3.data.dmem := hm4.dmem_eq hwf3 rfl
    have b4 := b3.keep (b3.fixed.keep hf4 (fun _ _ ↦ by rw [hd4]) (fun _ _ ↦ by rw [hd4]))
      (fun _ _ ↦ by rw [hd4]) (fun _ _ ↦ by rw [hd4]) (fun _ _ ↦ by rw [hd4])
    exact done s4 hp6 b4 ((hm4.regs .rbp (.reg .rbp) rfl).trans ((hm3.regs .rbp (.reg .rbp) rfl).trans rbp))
      (by rw [hd4, hd3, show len m = i + 1 by omega]; exact hval)

private theorem scalarTriple (hp : Placed code k) (hkmul : KmulSpec) (hmul : MulSpec) (p : Pre m)
    {st : MachineState} {j i : Nat} {q : UInt64} {x : EW} {v : UInt64}
    (hpc : st.pc = Host.addrOf (k + b11Offset + (b11.take 13).length)) (base : ProdBase m j q st.data)
    (hi : i < len m) (hstep : prod m j q (i + 1) = prod m j q i * indFactor x v)
    (hprod : EWAt st.data.dmem (loc m 152) (prod m j q i))
    (hr12 : reg st.data .r12 = loc m (224 + 8 * i))
    (hr14 : reg st.data .r14 = off (reg m .r9) (24 * i))
    (hr15 : reg st.data .r15 = BitVec.ofNat 64 (len m - i))
    (hW : reg st.data .r13 = v.toBitVec)
    (hx0 : reg st.data .rsi = x.c0.toBitVec)
    (hx1 : reg st.data .rbp = x.c1.toBitVec)
    (hx2 : reg st.data .rax = x.c2.toBitVec)
    (again : ∀ s : MachineState, s.pc = Host.addrOf (k + b11Offset) → Inner m j q (i + 1) s.data →
      Eventually (step1 Host.exe) (Goal m) s)
    (done : ∀ s : MachineState, s.pc = Host.addrOf (k + b6Offset) → ProdBase m j q s.data →
      reg s.data .rbp = loc m 152 → EWAt s.data.dmem (loc m 40) (prod m j q (len m)) →
      Eventually (step1 Host.exe) (Goal m) s) : Eventually (step1 Host.exe) (Goal m) st := by
  have hS := p.1.1
  have hf := base.fixed.fr
  have hs : (b11.drop 13).IsInfixAt Host.prog (k + b11Offset + (b11.take 13).length) := by
    have h := b11_in_code.trans hp.1 (by simp [b11])
    rw [← List.take_append_drop 13 b11] at h
    exact h.append.2
  let e := frameEnv m st.data F (fun _ ↦ 0) (Host.addrOf (k + b12Offset)).toBitVec
  have hwf : e.WF := hf.wf hS frame_le
  have hnext : b11Offset + ((b11.take 13).length + (b11.drop 13).length) = b12Offset := by native_decide
  refine exec_at hs run_b11c hwf
    (by intro _ _; rw [Env.ofMachine_ret, Nat.add_assoc (k + b11Offset), Nat.add_assoc k b11Offset, hnext])
    hpc hf.mid_match fun s1 hm hp1 ↦ ?_
  rw [Nat.add_assoc (k + b11Offset), Nat.add_assoc k b11Offset, hnext] at hp1
  have hfoot : CallFoot (midS F) (after (b11.drop 13) (midS F)) := by unfold CallFoot; native_decide
  have hp0 : reg s1.data .rdi = (1 ^^^ v).toBitVec := by
    refine (hm.regs .rdi _ rfl).trans ?_
    rw [eval_xor, eval_reg]
    change reg st.data .r13 ^^^ 1#64 = _
    rw [hW, UInt64.toBitVec_xor, BitVec.xor_comm]
    rfl
  have hp1v : reg s1.data .rsi = x.c0.toBitVec := (hm.regs .rsi (.reg .rsi) rfl).trans hx0
  have hw2 := wordAt_of_write hm (r := 0) (o := 144) (b := fb m) (sz := F + 8) rfl (by native_decide)
    (v := .reg .rax) (by native_decide)
  have hw2' : WordAt s1.data.dmem (loc m 144) x.c2 := by
    change WordAt _ _ (.ofBitVec (reg st.data .rax)) at hw2
    rwa [hx2, UInt64.ofBitVec_toBitVec] at hw2
  refine scalarCall hkmul hS hf hm hp1 (after_eq run_b11c ▸ hfoot) hp0 hp1v fun s2 hp2 hf2 ax0 sv0 k0 ↦ ?_
  have kA := preserveScalar hm hwf k0 (by native_decide)
  have fixed2 := base.fixed.keep hf2 (kA 64 48 (by native_decide) (by native_decide) (by native_decide)) (kA 728 504 (by native_decide) (by native_decide) (by native_decide))
  have base2 := base.keep fixed2 (kA 16 24 (by native_decide) (by native_decide) (by native_decide))
    (kA 112 32 (by native_decide) (by native_decide) (by native_decide)) (kA 216 256 (by native_decide) (by native_decide) (by native_decide))
  have p2 := kEW (kA 152 24 (by native_decide) (by native_decide) (by native_decide)) hprod
  have w2 := kWord (k0 144 8 (by native_decide)) hw2'
  have c2 : reg s2.data .r13 = (1 ^^^ v).toBitVec := by
    exact (sv0.1 .r13 rfl).trans ((hm.regs .r13 _ rfl).trans ((hm.regs .rdi _ rfl).symm.trans hp0))
  have r2 : reg s2.data .rbp = x.c1.toBitVec := (sv0.1 .rbp rfl).trans ((hm.regs .rbp (.reg .rbp) rfl).trans hx1)
  have r12' : reg s2.data .r12 = loc m (224 + 8 * i) := (sv0.1 .r12 rfl).trans ((hm.regs .r12 (.reg .r12) rfl).trans hr12)
  have r14' : reg s2.data .r14 = off (reg m .r9) (24 * i) := (sv0.1 .r14 rfl).trans ((hm.regs .r14 (.reg .r14) rfl).trans hr14)
  have r15' : reg s2.data .r15 = BitVec.ofNat 64 (len m - i) := (sv0.1 .r15 rfl).trans ((hm.regs .r15 (.reg .r15) rfl).trans hr15)
  let e2 := frameEnv m s2.data F (fun _ ↦ 0) (Host.addrOf (k + b13Offset)).toBitVec
  have hwf2 : e2.WF := hf2.wf hS frame_le
  refine exec_at (b12_in_code.trans hp.1 (by simp [b12])) run_b12 hwf2
    (by intro _ _; rw [Env.ofMachine_ret, Nat.add_assoc, b12_next]) hp2 hf2.mid_match fun s3 hm3 hp3 ↦ ?_
  rw [Nat.add_assoc, b12_next] at hp3
  have hfoot : CallFoot (midS F) (after b12 (midS F)) := by unfold CallFoot; native_decide
  refine scalarCall hkmul hS hf2 hm3 hp3 (after_eq run_b12 ▸ hfoot)
    ((hm3.regs .rdi (.reg .r13) rfl).trans c2) ((hm3.regs .rsi (.reg .rbp) rfl).trans r2)
    fun s4 hp4 hf4 ax1 sv1 k1 ↦ ?_
  have kB := preserveScalar hm3 hwf2 k1 (by native_decide)
  have fixed4 := base2.fixed.keep hf4 (kB 64 48 (by native_decide) (by native_decide) (by native_decide)) (kB 728 504 (by native_decide) (by native_decide) (by native_decide))
  have base4 := base2.keep fixed4 (kB 16 24 (by native_decide) (by native_decide) (by native_decide))
    (kB 112 32 (by native_decide) (by native_decide) (by native_decide)) (kB 216 256 (by native_decide) (by native_decide) (by native_decide))
  have p4 := kEW (kB 152 24 (by native_decide) (by native_decide) (by native_decide)) p2
  have w4 := kWord ((keepBlock hm3 hwf2 (o := 144) (n := 8) rfl (by native_decide) (by native_decide)).trans
    (k1 144 8 (by native_decide))) w2
  have c4 : reg s4.data .r13 = (1 ^^^ v).toBitVec := (sv1.1 .r13 rfl).trans ((hm3.regs .r13 (.reg .r13) rfl).trans c2)
  have rb4 : reg s4.data .rbx = (kmul (1 ^^^ v) x.c0).toBitVec := (sv1.1 .rbx rfl).trans ((hm3.regs .rbx (.reg .rax) rfl).trans ax0)
  have r12'' : reg s4.data .r12 = loc m (224 + 8 * i) := (sv1.1 .r12 rfl).trans ((hm3.regs .r12 (.reg .r12) rfl).trans r12')
  have r14'' : reg s4.data .r14 = off (reg m .r9) (24 * i) := (sv1.1 .r14 rfl).trans ((hm3.regs .r14 (.reg .r14) rfl).trans r14')
  have r15'' : reg s4.data .r15 = BitVec.ofNat 64 (len m - i) := (sv1.1 .r15 rfl).trans ((hm3.regs .r15 (.reg .r15) rfl).trans r15')
  let e4 := frameEnv m s4.data F (fun _ ↦ 0) (Host.addrOf (k + b14Offset)).toBitVec
  have hwf4 : e4.WF := hf4.wf hS frame_le
  refine exec_at (b13_in_code.trans hp.1 (by simp [b13])) run_b13 hwf4
    (by intro _ _; rw [Env.ofMachine_ret, Nat.add_assoc, b13_next]) hp4 hf4.mid_match fun s5 hm5 hp5 ↦ ?_
  rw [Nat.add_assoc, b13_next] at hp5
  have hfoot : CallFoot (midS F) (after b13 (midS F)) := by unfold CallFoot; native_decide
  refine scalarCall hkmul hS hf4 hm5 hp5 (after_eq run_b13 ▸ hfoot)
    ((hm5.regs .rdi (.reg .r13) rfl).trans c4)
    ((hm5.regs .rsi (.load 0 144 8) rfl).trans
      (loadWord (show e4.regions[0]? = some (fb m, F + 8) from rfl) w4))
    fun s6 hp6 hf6 ax2 sv2 k2 ↦ ?_
  have kC := preserveScalar hm5 hwf4 k2 (by native_decide)
  have fixed6 := base4.fixed.keep hf6 (kC 64 48 (by native_decide) (by native_decide) (by native_decide)) (kC 728 504 (by native_decide) (by native_decide) (by native_decide))
  have base6 := base4.keep fixed6 (kC 16 24 (by native_decide) (by native_decide) (by native_decide))
    (kC 112 32 (by native_decide) (by native_decide) (by native_decide)) (kC 216 256 (by native_decide) (by native_decide) (by native_decide))
  exact multiply hp hmul p hp6 base6 hi hstep (kEW (kC 152 24 (by native_decide) (by native_decide) (by native_decide)) p4)
    ((sv2.1 .r12 rfl).trans ((hm5.regs .r12 (.reg .r12) rfl).trans r12''))
    ((sv2.1 .r14 rfl).trans ((hm5.regs .r14 (.reg .r14) rfl).trans r14''))
    ((sv2.1 .r15 rfl).trans ((hm5.regs .r15 (.reg .r15) rfl).trans r15''))
    ((sv2.1 .rbx rfl).trans ((hm5.regs .rbx (.reg .rbx) rfl).trans rb4))
    ((sv2.1 .rbp rfl).trans ((hm5.regs .rbp (.reg .rax) rfl).trans ax1)) ax2 again done

/-- Multiply by the factor for coordinate `i`, then either continue or leave the inner loop. -/
theorem innerStep (hp : Placed code k) (hkmul : KmulSpec) (hmul : MulSpec) (p : Pre m)
    {st : MachineState} {j i : Nat} {q : UInt64}
    (hpc : st.pc = Host.addrOf (k + b11Offset)) (h : Inner m j q i st.data)
    (again : ∀ s : MachineState, s.pc = Host.addrOf (k + b11Offset) → Inner m j q (i + 1) s.data →
      Eventually (step1 Host.exe) (Goal m) s)
    (done : ∀ s : MachineState, s.pc = Host.addrOf (k + b6Offset) → ProdBase m j q s.data →
      reg s.data .rbp = loc m 152 → EWAt s.data.dmem (loc m 40) (prod m j q (len m)) →
      Eventually (step1 Host.exe) (Goal m) s) : Eventually (step1 Host.exe) (Goal m) st := by
  have hS := p.1.1
  have hf := h.base.fixed.fr
  have hP := p.1.2.2.2.2.1
  have hip : i < (pt m).size := lt_of_lt_of_le h.hi (Nat.min_le_left _ _)
  have hiw : i < (what m q).size := by rw [what_size]; exact lt_of_lt_of_le h.hi (Nat.min_le_right _ _)
  let x := @getElem (Array EW) Nat EW (fun a z ↦ z < a.size) inferInstance (pt m) i hip
  let v := @getElem (Array UInt64) Nat UInt64 (fun a z ↦ z < a.size) inferInstance (what m q) i hiw
  let pa := off (reg m .r9) (24 * i)
  have hstep : prod m j q (i + 1) = prod m j q i * indFactor x v :=
    indProd_succ _ _ _ hip hiw
  let wa := loc m (224 + 8 * i)
  have hpa : WhirIn m pa 24 N := WhirIn.sub hP (by rw [pt_size] at hip; omega)
  have hwa : (224 + 8 * i) + 8 ≤ F + 8 := by
    have ht := h.base.what.1
    rw [Array.length_toList] at ht
    change (what m q).size ≤ 31 at ht
    change 224 + 8 * i + 8 ≤ 1280 + 8
    omega
  have hwp : WordAt st.data.dmem wa v := by
    have hw := NativeRustcVm.wordsAt_getElem h.base.what.2.2 (i := i) (by rwa [Array.length_toList])
    rw [show loc m 216 + 8#64 = loc m 224 from addr_add _ 216 8, addr_add] at hw
    simpa only [v, Array.getElem_toList] using hw
  have hpx : EWAt m.dmem pa x := by
    have he : x = NativeRustcVm.ewOf m.dmem pa := by
      simp [x, pa, pt, slice, NativeRustcVm.ewsOf, off]
    rw [he]; exact NativeRustcVm.ewAt_of_mapped hpa.1.1
  have hs : (b11.take 9).IsInfixAt Host.prog (k + b11Offset) ∧
      ((b11.drop 9).take 4).IsInfixAt Host.prog (k + b11Offset + (b11.take 9).length) := by
    have h := b11_in_code.trans hp.1 (by simp [b11])
    rw [← List.take_append_drop 9 b11] at h
    have h' := h.append.2
    rw [← List.take_append_drop 4 (b11.drop 9)] at h'
    exact ⟨h.append.1, h'.append.1⟩
  let e := frameEnv m st.data F
  have hwf : e.WF := hf.wf hS frame_le
  refine exec_at hs.1 run_b11a hwf (by intro l h; cases h) hpc hf.mid_match fun s1 hm1 hp1 ↦ ?_
  have hw : ∀ w ∈ (after (b11.take 9) (midS F)).mem, w.r = 0 ∧ w.off + w.n ≤ 1232 := by native_decide
  have hsreg : NativeRustcVmX64.Arrays.keepsRegs (midS F) (after (b11.take 9) (midS F))
      (.rsp :: NativeRustcVmX64.Arrays.freeRegs slots) = true := by native_decide
  have hmFrame : Match e (midS F) st.data := hf.mid_match
  have hf1 : Fr m s1.data := stepWrite hS hf hmFrame hm1 hwf rfl
    (show e.regions[0]? = some (fb m, F + 8) from rfl) (after_eq run_b11a ▸ hsreg) (after_eq run_b11a ▸ hw)
  have kb (o n : Nat) (he : o + n ≤ F + 8)
      (hw : ∀ w ∈ (after (b11.take 9) (midS F)).mem, w.r = 0 ∧ (w.off + w.n ≤ o ∨ o + n ≤ w.off)) :=
    keepBlock hm1 hwf (o := o) (n := n) (rfl : e.regions[0]? = some (fb m, F + 8)) he (after_eq run_b11a ▸ hw)
  have fixed1 := h.base.fixed.keep hf1 (kb 64 48 (by native_decide) (by native_decide)) (kb 728 504 (by native_decide) (by native_decide))
  have base1 := h.base.keep fixed1 (kb 16 24 (by native_decide) (by native_decide))
    (kb 112 32 (by native_decide) (by native_decide)) (kb 216 256 (by native_decide) (by native_decide))
  have hpv : EWAt s1.data.dmem (loc m 152) (prod m j q i) := by
    obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp h.value
    have he := ewAt_of_writes hm1 (r := 0) (o := 152) (b := fb m) (sz := F + 8) rfl (by native_decide)
      (u := .load 0 40 8) (v := .load 0 48 8) (w := .load 0 56 8)
      (by native_decide) (by native_decide) (by native_decide)
    have h1' : WordAt st.data.dmem (loc m 48) (prod m j q i).c1 := by
      rw [show loc m 48 = loc m 40 + 8#64 from (addr_add _ 40 8).symm]; exact h1
    have h2' : WordAt st.data.dmem (loc m 56) (prod m j q i).c2 := by
      rw [show loc m 56 = loc m 40 + 16#64 from (addr_add _ 40 16).symm]; exact h2
    have ld {o w} (hw : WordAt st.data.dmem (loc m o) w) :=
      loadWord (show e.regions[0]? = some (fb m, F + 8) from rfl) hw
    rw [eval_load, eval_load, eval_load, ld h0, ld h1', ld h2'] at he
    generalize prod m j q i = a at he ⊢
    cases a; simpa [NativeRustcVmX64.ewArg] using he
  have hpa1 : EWAt s1.data.dmem pa x := fun t ht ↦ by
    have hlen : t < 24 := by simpa only [NativeRustcVm.length_ewBytes] using ht
    exact (hf1.get?_arg hS hpa (by simp) t hlen).trans (hpx t ht)
  have hwa1 : WordAt s1.data.dmem wa v := kWord (kb (224 + 8 * i) 8 hwa (by
    intro w hw
    have ok : ∀ w ∈ (after (b11.take 9) (midS F)).mem, w.r = 0 ∧ w.off + w.n ≤ 192 := by native_decide
    exact ⟨(ok w hw).1, .inl (le_trans (ok w hw).2 (by omega))⟩)) hwp
  have hwr : Readable s1.data wa 8 := localReadable hS hf1.kept hwa
  have hpr := hf1.readable hpa.1
  have hfe : wa.toNat = (fb m).toNat + (224 + 8 * i) := by
    have x := NativeRustcVmX64.Whir.Leaf.fb_toNat hS frame_le (j := 224 + 8 * i) (by omega)
    have h := (frame_ok hS frame_le).2.2
    rw [h]; exact x
  have hsep : Apart pa 24 (fb m) (F + 8) := apart_frame' hS frame_le hpa.2
  have hap : Apart pa 24 wa 8 := NativeRustcVm.Apart.mono_right hsep
    (by rw [hfe]; omega) (by rw [hfe]; omega)
  let e1 := Env.ofMachine s1.data [(pa, 24), (wa, 8)]
  have hwf1 : e1.WF := Env.wf_of ⟨⟨hpr.1, hpr.2⟩, ⟨hwr.1, hwr.2⟩, trivial⟩ (List.pairwise_pair.mpr hap)
  have r14 : reg s1.data .r14 = pa := (hm1.regs .r14 (.reg .r14) rfl).trans h.point
  have r12 : reg s1.data .r12 = wa := (hm1.regs .r12 (.reg .r12) rfl).trans h.what
  have r15 : reg s1.data .r15 = BitVec.ofNat 64 (len m - i) := (hm1.regs .r15 (.reg .r15) rfl).trans h.remain
  have hm0 : Match e1 xyS s1.data := by
    change Match _ (init [24, 8] [(.r14, .ptr 0 0), (.r12, .ptr 1 0)]) _
    exact match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨by change reg s1.data .r14 = pa + 0#64; rwa [BitVec.add_zero],
       by change reg s1.data .r12 = wa + 0#64; rwa [BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine exec_at hs.2 run_b11b hwf1 (by intro l h; cases h) hp1 hm0 fun s2 hm2 hp2 ↦ ?_
  have hd : s2.data.dmem = s1.data.dmem := hm2.dmem_eq hwf1 rfl
  have hf2 := hf1.of_block hm0 hm2 hwf1 rfl (by native_decide)
  have b2 := base1.keep (fixed1.keep hf2 (fun _ _ ↦ by rw [hd]) (fun _ _ ↦ by rw [hd]))
    (fun _ _ ↦ by rw [hd]) (fun _ _ ↦ by rw [hd]) (fun _ _ ↦ by rw [hd])
  have he : (b11.take 9).length + ((b11.drop 9).take 4).length = (b11.take 13).length := by native_decide
  rw [Nat.add_assoc (k + b11Offset), he] at hp2
  obtain ⟨ha0, ha1, ha2⟩ := NativeRustcVm.ewAt_iff.mp hpa1
  have hvw : WordAt e1.mem0 (off wa 0) v := by
    change WordAt s1.data.dmem (off wa 0) v
    rw [show off wa 0 = wa from BitVec.add_zero _]
    exact hwa1
  have h0w : WordAt e1.mem0 (off pa 0) x.c0 := by
    change WordAt s1.data.dmem (off pa 0) x.c0
    rw [show off pa 0 = pa from BitVec.add_zero _]
    exact ha0
  exact scalarTriple hp hkmul hmul p (x := x) (v := v) hp2 b2 h.hi hstep (hd ▸ hpv)
    ((hm2.regs .r12 (.ptr 1 0) rfl).trans (BitVec.add_zero _))
    ((hm2.regs .r14 (.ptr 0 0) rfl).trans (BitVec.add_zero _))
    ((hm2.regs .r15 (.reg .r15) rfl).trans r15)
    ((hm2.regs .r13 (.load 1 0 8) rfl).trans
      (loadWord (show e1.regions[1]? = some (wa, 8) from rfl) hvw))
    ((hm2.regs .rsi (.load 0 0 8) rfl).trans
      (loadWord (show e1.regions[0]? = some (pa, 24) from rfl) h0w))
    ((hm2.regs .rbp (.load 0 8 8) rfl).trans (loadWord (show e1.regions[0]? = some (pa, 24) from rfl) ha1))
    ((hm2.regs .rax (.load 0 16 8) rfl).trans (loadWord (show e1.regions[0]? = some (pa, 24) from rfl) ha2))
    again done

end
end NativeRustcVmX64.Whir.InducedWeight
