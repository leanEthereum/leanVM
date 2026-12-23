module

public import NativeRustcVmX64.Arrays.MultilinearEvalBy.Steps
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names

/-! A carry pairs with the pending entry: clear its flag, form `1 + r`, call the cubic
multiplier twice, then XOR all three product limbs into the result. -/

namespace NativeRustcVmX64.Arrays.MleFrame
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeVm.Model
open NativeRustcVm (ewOf EWAt)
open NativeRustcVm.Mle (stream cont)
open NativeRustcVmX64.Arrays.MleOfMultilinearEval
open NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval

set_option linter.concreteInstances false

public section

abbrev MulSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost

private abbrev MulArg (m : MachineData) (a : BitVec 64) : Prop :=
  (∃ o, 8 ≤ o ∧ o + 24 ≤ 1760 ∧ a = atOff (fb m) o) ∨
    (Readable m a 24 ∧ OffStack m a 24 mleStack)

private theorem mul_arg {m c : MachineData} {a : BitVec 64} (hS : StackOk m mleStack)
    (hsp : rspOf c = fb m) (hk : Kept m.dmem c.dmem) (h : MulArg m a) : EWArgOk c a ewMulStack := by
  rcases h with ⟨o, h₁, h₂, rfl⟩ | ⟨hr, ho⟩
  · exact ewArgOk_local hS call_le h₁ h₂ hsp hk
  · exact ewArgOk_offStack hS call_le (by native_decide) hsp hk hr ho

variable [Host] {p : Nat}

/-- The two call sites have the same mechanics: a return address push and a local cubic result.
All operands are either in the live part of the frame or outside the caller's stack. -/
private theorem mul_local (hmul : MulSpec) {m : MachineData} {s : MachineState}
    {ds : List Directive} {j o : Nat} {S : SState} {u v w : Sym}
    (hS : StackOk m mleStack) (ho : EWResultOk m mleStack) (hb : MleBody m s.data)
    (hpc : s.pc = Host.addrOf j) (hplace : ds.IsInfixAt Host.prog j)
    (hrun : exec ds mid = some (S, .call NativeRustcVmX64.Vm.EWMul.entryLabel))
    (h₀ : S.reg .rdi = some u) (h₁ : S.reg .rsi = some v) (h₂ : S.reg .rdx = some w)
    (hsp : S.reg .rsp = some (.ptr 0 0))
    (hregs : keepsRegs mid S calleeRegs = true)
    (hw : ∀ x ∈ S.mem, x.r = 0 ∧ x.off + x.n ≤ 8)
    (ho₁ : 8 ≤ o) (ho₂ : o + 24 ≤ 112)
    {a b : BitVec 64} (ha : MulArg m a) (hB : MulArg m b)
    (hu : u.eval (frameEnv m s.data 1760 (fun _ ↦ 0) (Host.addrOf (j + ds.length)).toBitVec) = atOff (fb m) o)
    (hv : v.eval (frameEnv m s.data 1760 (fun _ ↦ 0) (Host.addrOf (j + ds.length)).toBitVec) = a)
    (hz : w.eval (frameEnv m s.data 1760 (fun _ ↦ 0) (Host.addrOf (j + ds.length)).toBitVec) = b)
    {Q : MachineState → Prop}
    (next : ∀ t : MachineState, t.pc = Host.addrOf (j + ds.length) → MleBody m t.data →
      EWAt t.data.dmem (atOff (fb m) o) (ewOf s.data.dmem a * ewOf s.data.dmem b) →
      (∀ r, calleeSaved r = true → reg t.data r = reg s.data r) →
      (∀ l, 8 ≤ l → l < 1768 → (l < o ∨ o + 24 ≤ l) →
        t.data.dmem.get? (atOff (fb m) l) = s.data.dmem.get? (atOff (fb m) l)) →
      ewOf t.data.dmem (out m) = ewOf s.data.dmem (out m) →
      Eventually (step1 Host.exe) Q t) : Eventually (step1 Host.exe) Q s := by
  let env := frameEnv m s.data 1760 (fun _ ↦ 0) (Host.addrOf (j + ds.length)).toBitVec
  have hwf : env.WF := hb.wf hS frame_le
  have hm : Match env mid s.data := hb.mid_match
  refine exec_at hplace hrun hwf (fun _ _ ↦ rfl) hpc hm fun c hc hcp ↦ ?_
  have hd : reg c.data .rdi = atOff (fb m) o := (hc.regs .rdi _ h₀).trans hu
  have hA : reg c.data .rsi = a := (hc.regs .rsi _ h₁).trans hv
  have hB' : reg c.data .rdx = b := (hc.regs .rdx _ h₂).trans hz
  have hcsp : rspOf c.data = fb m := (hc.regs .rsp _ hsp).trans (ptr0 (env := env) (r := 0) rfl)
  have hl := fun q hq ↦ hc.kept hwf q (hb.kept q hq)
  have hcs := callStackOk hS call_le (F := 1760) (by native_decide) hcsp hl
  have hca := mul_arg hS hcsp hl ha
  have hcb := mul_arg hS hcsp hl hB
  have hco := ewArgOk_offStack hS call_le (F := 1760) (C := ewMulStack) (by native_decide) hcsp hl ho.1 ho.2
  have hframe : (fb m).toNat + 1768 ≤ 2 ^ 64 := frame_noWrap (stackOk_mono hS frame_le)
  have hpush : ∀ q, Written env S q → InRange (fb m) 8 q :=
    fun _ h ↦ written_region0 rfl hwf (by native_decide) hw h
  have hbefore {x : BitVec 64} (hx : EWArgOk c.data x ewMulStack) : ewOf c.data.dmem x = ewOf s.data.dmem x := by
    have hret : Apart x 24 (fb m) 8 := by
      have hh := hx.2.2
      have hs := hcs.1
      unfold Apart at *
      rw [stackBelow_toNat hcs.1, hcsp] at hh
      rw [hcsp] at hs
      omega
    refine NativeRustcVm.ewOf_congr fun l hl ↦ hc.get?_mem0 hwf fun hw' ↦ ?_
    exact not_inRange_of_apart hret hx.2.1 (by unfold NoWrap; omega) hl (hpush _ hw')
  have hslt : ∀ x ∈ mleSlots, 112 ≤ x.1 ∧ x.1 + 8 ≤ 1760 := fun x hx ↦
    ⟨by have := (slots_ok x hx).1; omega, (slots_ok x hx).2⟩
  refine Body.callEW (L := 112) hmul hb hS call_le (by native_decide) (by native_decide) hslt hwf hm hc hcp
    (by rw [free_slots]; rfl) hsp (fun x hx ↦ ⟨(hw x hx).1, by have := (hw x hx).2; omega⟩)
    (fun hRsp hKept hStack ↦ by
      rw [EWMulPre, hd, hA, hB']
      exact ⟨hStack, ewArgOk_local hS call_le ho₁ (by omega) hRsp hKept, hca, hcb⟩) ?_
    (offStack_frame hS frame_le ho.1.2 ho.2) fun t hpt ht hprod hsv hchange ↦ ?_
  · intro q hq
    have hnat := frame_add_nat hS (o := o) (by omega)
    rw [hd, Sym.inRange_iff (x := atOff (fb m) o) (n := 24) (by omega), hnat] at hq
    exact .inl ((Sym.inRange_iff (x := fb m) (n := 112) (by omega)).2 (by omega))
  · have hv' : EWAt t.data.dmem (atOff (fb m) o) (ewOf s.data.dmem a * ewOf s.data.dmem b) := by
      rw [hd, hA, hB', hbefore hca, hbefore hcb] at hprod
      exact hprod
    refine next t hpt ht hv' (fun r hr ↦ (hsv.1 r hr).trans
      (regs_eq_of hm hc hregs r (mem_calleeRegs hr))) ?_ ?_
    · intro l hl hlt ha
      have hn := frame_add_nat hS (o := o) (by omega)
      have hn' := frame_add_nat hS hlt
      have hs' := hcs.1
      rw [hcsp] at hs'
      refine (hchange _ ?_).trans (hc.get?_mem0 hwf ?_)
      · intro hh
        rcases hh with hh | hh
        · rw [hd, Sym.inRange_iff (x := atOff (fb m) o) (n := 24) (by omega), hn, hn'] at hh
          omega
        · unfold stackBelow at hh
          rw [hcsp] at hh
          exact not_inRange_below hs' (by omega) hh
      · intro hh
        exact not_inRange_above hl (by omega) (hpush _ hh)
    · have hOut : Apart (out m) 24 (atOff (fb m) o) 24 :=
        apart_symm (frame_off hS (by omega) (by native_decide) ho.2)
      refine NativeRustcVm.ewOf_congr fun l hl ↦ ?_
      have hret : Apart (out m) 24 (fb m) 8 := by
        have ha := frame_off hS (o := 0) (n := 8) (by native_decide) (by native_decide) ho.2
        simpa only [atOff, add_ofNat_zero] using apart_symm ha
      refine (hchange _ ?_).trans (hc.get?_mem0 hwf ?_)
      · intro hh
        rcases hh with hh | hh
        · rw [hd] at hh
          exact not_inRange_of_apart hOut ho.1.2 (frame_piece hS hb.kept (by omega) (by native_decide)).2 hl hh
        · exact not_inRange_of_apart (apart_mono hco.2.2 (Nat.le_add_right _ _)) ho.1.2
            (by
              have hs := hcs.1
              unfold NoWrap
              rw [stackBelow_toNat hs]
              have := (rspOf c.data).isLt
              omega) hl hh
      · intro hh
        exact not_inRange_of_apart hret ho.1.2 (by unfold NoWrap; omega) hl (hpush _ hh)

private theorem sum_val {m s t : MachineData} {S : SState}
    (hm : Match (sumEnv m s) S t) {x y : EW}
    (hx : EWAt s.dmem (atOff (fb m) 16) x) (hy : EWAt s.dmem (atOff (fb m) 88) y)
    (h₀ : stored S 1 0 (.bin .xor .W64 (.load 0 16 8) (.load 0 88 8)))
    (h₁ : stored S 1 8 (.bin .xor .W64 (.load 0 24 8) (.load 0 96 8)))
    (h₂ : stored S 1 16 (.bin .xor .W64 (.load 0 32 8) (.load 0 104 8))) :
    EWAt t.dmem (out m) (y + x) := by
  have hv := triple hm (r := 1) (o := 0) rfl (by native_decide) h₀ h₁ h₂
  simp only [atOff, add_ofNat_zero, eval_xor, eval_load, ewArg_xor] at hv
  have ex := ewOf_loads (sumEnv m s) 0 16
  have ey := ewOf_loads (sumEnv m s) 0 88
  change ewOf s.dmem (atOff (fb m) 16) = _ at ex
  change ewOf s.dmem (atOff (fb m) 88) = _ at ey
  rw [← ex, ← ey, NativeRustcVm.ewOf_of_ewAt hx, NativeRustcVm.ewOf_of_ewAt hy, ew_add_comm] at hv
  exact hv

omit [Host] in
private theorem keep_ew {d d' : DataMem} {a : BitVec 64} {x : EW}
    (hx : EWAt d a x) (h : ∀ j < 24, d'.get? (atOff a j) = d.get? (atOff a j)) : EWAt d' a x := by
  intro j hj
  have h₁ := NativeRustcVm.length_ewBytes x
  rw [h j (by omega)]
  exact hx j hj

/-- One successful pairing either advances by 24 bytes or completes the reduction. -/
theorem pair_step (hp : Placed code p) (hmul : MulSpec) {m : MachineData} {i k : Nat}
    {s : MachineState} (hS : StackOk m mleStack) (ho : EWResultOk m mleStack)
    (hP : SliceOk m (reg m .r8) (reg m .r9) mleStack) (hAP : EWResultApart m (reg m .r8) (reg m .r9))
    (hpc : s.pc = Host.addrOf (p + b9Offset)) (hI : Inner m i k s.data)
    (hsome : pendOf s.data.dmem m k = some (ewOf s.data.dmem (pending m k))) :
    Eventually (step1 Host.exe) (fun t ↦
      (t.pc = Host.addrOf (p + b8Offset) ∧ Inner m i (k + 1) t.data) ∨
      (t.pc = Host.addrOf (p + b19Offset) ∧ AtEnd m t.data)) s := by
  let env := prepEnv m s.data k
  have hk : k < 64 := Nat.lt_trans hI.hk hI.lt
  have hpoint : Readable m (coord m k) 24 := elem_mapped hP.1 (fun _ h ↦ h) hI.hk
  have hpointOff := elem_offStack hP.1 hP.2 hI.hk
  have h0 := frame_piece hS hI.fr.body.kept (o := 0) (n := 112) (by native_decide) (by native_decide)
  have a01 := frame_apart hS (o := 0) (n := 112) (o' := 112 + k) (n' := 1)
    (by omega) (by omega) (by native_decide) (by native_decide)
  have a02 := frame_off hS (o := 0) (n := 112) (by native_decide) (by native_decide) hpointOff
  simp only [atOff, add_ofNat_zero] at h0 a01 a02
  have hwf : env.WF := wf3 h0 (frame_piece hS hI.fr.body.kept (by omega) (by native_decide))
    (elem_mapped hP.1 hI.fr.body.kept hI.hk) a01 a02 (frame_off hS (by omega) (by native_decide) hpointOff)
  have hm : Match env prepS s.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hI.fr.body.rsp, hI.r14.trans (ptr0 (env := env) (r := 1) rfl).symm,
      hI.rbp.trans (ptr0 (env := env) (r := 2) rfl).symm, trivial⟩ trivial trivial trivial
  have hsplit : prep.IsInfixAt Host.prog (p + b9Offset) ∧
      firstCall.IsInfixAt Host.prog (p + b9Offset + prep.length) := by
    have h := place hp b9_in_code
    rw [← List.take_append_drop 8 b9] at h
    exact h.append
  refine exec_at hsplit.1 run_prep hwf (by intro l h; cases h) hpc hm fun t ht hpt ↦ ?_
  have hW : ∀ q, Written env (after prep prepS) q → Covers [((fb m).toNat + 16, 24),
      ((fb m).toNat + (112 + k), 1)] q := by
    intro q hq
    unfold Covers
    obtain ⟨w, hw, b, n, hb, hl, hh⟩ := hq
    have hor := (by decide : ∀ w ∈ (after prep prepS).mem,
      (w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 40) ∨ (w.r = 1 ∧ w.off = 0 ∧ w.n = 1)) w hw
    rcases hor with ⟨hr, hlo, hhi⟩ | ⟨hr, hlo, hhi⟩
    · have he : env.regions[0]? = some (fb m, 112) := rfl
      rw [hr, he] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb
      exact ⟨((fb m).toNat + 16, 24), by simp, by omega, by omega⟩
    · have he : env.regions[1]? = some (flag m k, 1) := rfl
      rw [hr, he] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb
      rw [frame_add_nat hS (by omega)] at hl hh
      exact ⟨((fb m).toNat + (112 + k), 1), by simp, by omega, by omega⟩
  have hb := body_of_effect hS ho hI.fr.body ht hwf rfl (Match.reg_eq hm ht (r := .rsp) rfl rfl)
    fun q hq ↦ by
      obtain ⟨x, hx, hl, hh⟩ := hW q (by rwa [after_eq run_prep])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      unfold Covers
      rcases hx with rfl | rfl <;> dsimp only at hl hh <;>
        exact ⟨((fb m).toNat + 8, 1704), by simp, by omega, by omega⟩
  have hkeep : ∀ j, 40 ≤ j → j < 1768 → j ≠ 112 + k →
      t.data.dmem.get? (atOff (fb m) j) = s.data.dmem.get? (atOff (fb m) j) := by
    intro j h₁ h₂ h₃
    apply ht.get?_mem0 hwf
    intro hq
    obtain ⟨x, hx, hl, hh⟩ := hW _ (by rwa [after_eq run_prep])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [frame_add_nat hS h₂] at hl hh
    rcases hx with rfl | rfl <;> dsimp only at hl hh <;> omega
  have hf : t.data.dmem.get? (flag m k) = some 0 := by
    have h := byte_of_write ht (r := 1) (o := 0) (v := 0) rfl (by native_decide) (by native_decide)
    rw [show byteOf 0#64 0 = 0 from rfl] at h
    simpa only [atOff, add_ofNat_zero] using h
  have hpendVal : ewOf t.data.dmem (pending m k) = ewOf s.data.dmem (pending m k) := by
    refine NativeRustcVm.ewOf_congr fun j hj ↦ ?_
    simp only [pending, atOff, NativeRustcVm.addr_add]
    exact hkeep _ (by omega) (by omega) (by omega)
  have hPk : ewOf s.data.dmem (coord m k) = (pts m)[k]'(by simpa only [NativeRustcVm.length_ewsOf] using hI.hk) :=
    elem_of_apart hI.fr.body.same hS hP.1.2 hP.2 (apart_symm hAP) ho.1.2 hI.hk
  have htemp : ewOf t.data.dmem (atOff (fb m) 16) = 1 + ewOf s.data.dmem (coord m k) := by
    have hv := NativeRustcVm.ewOf_of_ewAt (triple ht (r := 0) (o := 16) rfl (by native_decide)
      (by decide : stored _ _ _ (.bin .xor .W64 (.load 2 0 8) (.lit 1)))
      (by decide : stored _ _ _ (.load 2 8 8)) (by decide : stored _ _ _ (.load 2 16 8)))
    have he := ewOf_loads env 2 0
    rw [Env.base_eq (show env.regions[2]? = some (coord m k, 24) from rfl), add_ofNat_zero] at he
    change ewOf s.data.dmem (coord m k) = _ at he
    rw [he, hv, eval_xor, eval_lit, eval_load, eval_load, eval_load, ewArg_xor_lo]
    rfl
  have hout : ewOf t.data.dmem (out m) = ewOf s.data.dmem (out m) := by
    have hoff : Apart (atOff (fb m) 0) 1768 (out m) 24 :=
      frame_off hS (by native_decide) (by native_decide) ho.2
    simp only [atOff, add_ofNat_zero] at hoff
    unfold Apart at hoff
    refine NativeRustcVm.ewOf_congr fun j hj ↦ ht.get?_mem0 hwf fun hw ↦ ?_
    obtain ⟨x, hx, hl, hh⟩ := hW _ (by rwa [after_eq run_prep])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have hn : NoWrap (out m) 24 := ho.1.2
    unfold NoWrap at hn
    rw [toNat_add_ofNat _ _ (by omega)] at hl hh
    rcases hx with rfl | rfl <;> dsimp only at hl hh <;> omega
  have hregs := regs_eq_of hm ht (rs := calleeRegs) (by native_decide)
  have hnext : p + b9Offset + prep.length + firstCall.length = p + b10Offset := by
    rw [Nat.add_assoc (p + b9Offset), show prep.length + firstCall.length = b9.length from rfl,
      Nat.add_assoc, b9_next]
  refine mul_local hmul hS ho hb hpt hsplit.2 run_firstCall rfl rfl rfl rfl (by native_decide)
    (by native_decide) (o := 88) (by native_decide) (by native_decide)
    (.inl ⟨176 + 24 * k, by omega, by omega, rfl⟩) (.inl ⟨16, by native_decide, by native_decide, rfl⟩)
    (eval_ptr (r := 0) rfl)
    ((hregs .r15 (mem_calleeRegs rfl)).trans hI.r15) ((hregs .r12 (mem_calleeRegs rfl)).trans hI.fr.r12)
    fun u hup hu hprod1 hregs1 hkeep1 hout1 ↦ ?_
  rw [hnext] at hup
  rw [hpendVal, htemp, hPk] at hprod1
  have hreg1 (r : Reg64) (hr : calleeSaved r = true) : reg u.data r = reg s.data r :=
    (hregs1 r hr).trans (hregs r (mem_calleeRegs hr))
  refine mul_local hmul hS ho hu hup (place hp b10_in_code) run_secondCall rfl rfl rfl rfl
    (by native_decide) (by native_decide) (o := 16) (by native_decide) (by native_decide)
    (.inr ho) (.inr ⟨hpoint, hpointOff⟩)
    ((hreg1 .r12 rfl).trans hI.fr.r12) ((hreg1 .rbx rfl).trans hI.fr.rbx)
    ((hreg1 .rbp rfl).trans hI.rbp) fun v hvp hv hprod2 hregs2 hkeep2 _ ↦ ?_
  have hvp' : v.pc = Host.addrOf (p + b11Offset) := hvp.trans (by rw [Nat.add_assoc, b10_next])
  have hpointU := elem_of_apart hu.same hS hP.1.2 hP.2 (apart_symm hAP) ho.1.2 hI.hk
  rw [hout1, hout, hpointU] at hprod2
  have hprod1' := keep_ew (d' := v.data.dmem) hprod1 fun j hj ↦ by
    simp only [atOff, NativeRustcVm.addr_add]
    exact hkeep2 (88 + j) (by omega) (by omega) (by omega)
  have hreg2 (r : Reg64) (hr : calleeSaved r = true) : reg v.data r = reg s.data r :=
    (hregs2 r hr).trans (hreg1 r hr)
  let env' := sumEnv m v.data
  have hwf' : env'.WF := wf_two (stackOk_mono hS frame_le) hv.kept (out_read ho hv.kept)
    (offStack_apart_frame hS frame_le ho.2)
  have hm' : Match env' sumS v.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hv.rsp, ((hreg2 .rbx rfl).trans hI.fr.rbx).trans (ptr0 (env := env') (r := 1) rfl).symm, trivial⟩
    trivial trivial trivial
  refine exec_at (place hp b11_in_code) run_sum hwf' (by intro l h; cases h) hvp' hm' fun z hz hzp ↦ ?_
  have hzbody := body_out (r := 1) hS ho hv hz hwf' rfl (Match.reg_eq hm' hz (r := .rsp) rfl rfl) rfl (by native_decide)
  have hzval := sum_val hz hprod2 hprod1' (by native_decide) (by native_decide) (by native_decide)
  have hzkeep : ∀ j, 40 ≤ j → j < 1768 → (j < 88 ∨ 112 ≤ j) →
      z.data.dmem.get? (atOff (fb m) j) = t.data.dmem.get? (atOff (fb m) j) := by
    intro j h₁ h₂ h₃
    rw [out_frame_keep (r := 1) hS ho hz hwf' rfl rfl (by native_decide) h₂,
      hkeep2 j (by omega) h₂ (by omega), hkeep1 j (by omega) h₂ h₃]
  have hzflag : z.data.dmem.get? (flag m k) = some 0 := by
    rw [hzkeep (112 + k) (by omega) (by omega) (by omega)]
    exact hf
  have hflag : ∀ j < 64, j ≠ k → z.data.dmem.get? (flag m j) = s.data.dmem.get? (flag m j) := by
    intro j hj hne
    rw [hzkeep (112 + j) (by omega) (by omega) (by omega)]
    exact hkeep _ (by omega) (by omega) (by omega)
  have hpend : pendOf z.data.dmem m = NativeRustcVm.Mle.setP (pendOf s.data.dmem m) k none := by
    refine pend_update (by rw [pendOf, hzflag]; simp) hflag ?_
    intro j hj hne
    refine NativeRustcVm.ewOf_congr fun l hl ↦ ?_
    simp only [pending, atOff, NativeRustcVm.addr_add]
    rw [hzkeep _ (by omega) (by omega) (by omega), hkeep _ (by omega) (by omega) (by omega)]
  have hval : cont (pts m) ((ents m).drop (i + 1)) (pendOf z.data.dmem m) (k + 1)
      (ewOf z.data.dmem (out m)) = stream (pts m) (ents m) (fun _ ↦ none) := by
    rw [hpend, NativeRustcVm.ewOf_of_ewAt hzval, ← hI.val,
      NativeRustcVm.Mle.cont_some _ _ (by simpa only [NativeRustcVm.length_ewsOf] using hI.hk) hsome]
  have hr13 : reg v.data .r13 = BitVec.ofNat 64 (mm m - k) := (hreg2 .r13 rfl).trans hI.r13
  have hdec : (Sym.bin .sub .W64 (.reg .r13) (.lit 1)).eval env' = BitVec.ofNat 64 (mm m - (k + 1)) := by
    change reg v.data .r13 - 1#64 = _
    rw [hr13, show mm m - k = (mm m - (k + 1)) + 1 by have := hI.hk; omega, BitVec.ofNat_add]
    simp
  have hlt : mm m - (k + 1) < 2 ^ 64 := by have := hI.lt; omega
  simp only [PcOk, eval_not, eval_cmp_eq, hdec, eval_lit, ofNat_beq hlt (by decide : 0 < 2 ^ 64)] at hzp
  obtain ⟨hyes, hno⟩ := pc_cond hzp
  by_cases hlast : k + 1 = mm m
  · have hzp' : z.pc = Host.addrOf (p + b12Offset) := (hno (by simp [hlast])).trans
      (by rw [Nat.add_assoc, b11_next])
    have hent : (pts m).length ≤ k + 1 := by rw [NativeRustcVm.length_ewsOf, hlast]
    rw [NativeRustcVm.Mle.cont_top _ hent] at hval
    refine exec_at (place hp b12_in_code) run_finishPair (Env.wf_nil _) (by intro l h; cases h)
      hzp' (match_nil _) fun f hf hfp ↦ .done _ (.inr ⟨hfp.trans (hp.label label_12_at), ?_⟩)
    refine ⟨body_nowrite hS ho hzbody hf (Env.wf_nil _) rfl
      (Match.reg_eq (match_nil _) hf (r := .rsp) rfl rfl) rfl, ?_⟩
    rw [hf.dmem_eq (Env.wf_nil _) rfl, ← hval, NativeRustcVm.ewOf_of_ewAt hzval]
    exact hzval
  · have hmore : k + 1 < mm m := by have := hI.hk; omega
    have hneq : mm m - (k + 1) ≠ 0 := by omega
    refine .done _ (.inl ⟨(hyes (by simp [hneq])).trans (hp.label label_7_at), ⟨?_,
      hI.hi, hmore, hI.lt, ?_, ?_, ?_, ?_, (hz.regs .r13 _ rfl).trans hdec, hval⟩⟩)
    · refine ⟨hzbody, args_keep hI.fr.args ?_, ?_, ?_, flags_update hI.fr.flags (.inl hzflag) hflag⟩
      · intro j h₁ h₂
        rw [hzkeep j h₁ (by omega) (.inl (by omega)), hkeep j h₁ (by omega) (by omega)]
      · exact (Match.reg_eq hm' hz (r := .rbx) rfl rfl).trans ((hreg2 .rbx rfl).trans hI.fr.rbx)
      · exact (Match.reg_eq hm' hz (r := .r12) rfl rfl).trans ((hreg2 .r12 rfl).trans hI.fr.r12)
    · refine index_keep hI.wi fun j h₁ h₂ ↦ ?_
      rw [hzkeep j (by omega) (by omega) (.inl h₂), hkeep j (by omega) (by omega) (by omega)]
    · have he := (hreg2 .r14 rfl).trans hI.r14
      show z.data.regs.get64 .r14 = _
      rw [hz.regs .r14 _ rfl, eval_add, eval_reg, eval_lit]
      change reg v.data .r14 + 1#64 = _
      rw [he]
      simpa only [Nat.one_mul] using stride_addr (fb m) 112 1 k
    · have he := (hreg2 .r15 rfl).trans hI.r15
      show z.data.regs.get64 .r15 = _
      rw [hz.regs .r15 _ rfl, eval_add, eval_reg, eval_lit]
      change 24#64 + reg v.data .r15 = _
      rw [he, BitVec.add_comm]
      exact stride_addr (fb m) 176 24 k
    · have he := (hreg2 .rbp rfl).trans hI.rbp
      show z.data.regs.get64 .rbp = _
      rw [hz.regs .rbp _ rfl, eval_add, eval_reg, eval_lit]
      change 24#64 + reg v.data .rbp = _
      rw [he, BitVec.add_comm]
      simpa only [Nat.zero_add] using stride_addr (reg m .r8) 0 24 k

end
end NativeRustcVmX64.Arrays.MleFrame
