module

public import NativeRustcVmX64.Arrays.MultilinearEvalByOfMultilinearEval.Exec
public meta import NativeRustcVmX64.Arrays.MultilinearEvalByOfMultilinearEval.Exec

/-! Stream steps that do not call the multiplier: testing and pushing a pending entry,
returning zero, and restoring the caller's registers. -/

namespace NativeRustcVmX64.Arrays.MleFrame
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeVm.Model
open NativeRustcVm (ewOf EWAt)
open NativeRustcVm.Mle (stream cont)
open NativeRustcVmX64.Arrays.MleOfMultilinearEval
open NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval

set_option linter.concreteInstances false

public section

abbrev stored (S : SState) (r o : Nat) (v : Sym) : Prop :=
  ∀ j < 8, findWrite r (o + j) S.mem = some (v, j)

/-- The three limbs stored by a block, with the result assembled in memory order. -/
theorem triple [Labels] {env : Env} {S : SState} {s : MachineData} (hm : Match env S s)
    {r o len : Nat} {b : BitVec 64} (hr : env.regions[r]? = some (b, len)) (ho : o + 24 ≤ len)
    {u v w : Sym} (h₀ : stored S r o u) (h₁ : stored S r (o + 8) v) (h₂ : stored S r (o + 16) w) :
    EWAt s.dmem (atOff b o) (ewArg (u.eval env) (v.eval env) (w.eval env)) :=
  ewAt_of_writes hm hr ho h₀ h₁ h₂

theorem copy_value [Labels] {env : Env} {S : SState} {s : MachineData} (hm : Match env S s)
    {r r' : Nat} {b a : BitVec 64} (hr : env.regions[r]? = some (b, 24))
    (hr' : env.regions[r']? = some (a, 24)) (h₀ : stored S r 0 (.load r' 0 8))
    (h₁ : stored S r 8 (.load r' 8 8)) (h₂ : stored S r 16 (.load r' 16 8)) :
    EWAt s.dmem b (ewOf env.mem0 a) := by
  have hv := triple hm hr (by native_decide) h₀ h₁ h₂
  have he := ewOf_loads env r' 0
  rw [Env.base_eq hr', add_ofNat_zero] at he
  rw [he]
  simpa only [atOff, add_ofNat_zero, eval_load] using hv

theorem body_out [Labels] {m s s' : MachineData} {env : Env} {S : SState} {r : Nat}
    (hS : StackOk m mleStack) (ho : EWResultOk m mleStack) (hb : MleBody m s)
    (hm : Match env S s') (hwf : env.WF) (hm0 : env.mem0 = s.dmem) (hrsp : rspOf s' = rspOf s)
    (hr : env.regions[r]? = some (out m, 24)) (hw : ∀ w ∈ S.mem, w.r = r ∧ w.off + w.n ≤ 24) :
    MleBody m s' := body_of_effect hS ho hb hm hwf hm0 hrsp fun p hp ↦ by
  unfold Covers
  exact ⟨((out m).toNat, 24), by simp,
    written_window hr hp fun w h ↦ ⟨(hw w h).1, Nat.zero_le _, (hw w h).2⟩⟩

theorem out_frame_keep [Labels] {m s s' : MachineData} {env : Env} {S : SState} {r j : Nat}
    (hS : StackOk m mleStack) (ho : EWResultOk m mleStack)
    (hm : Match env S s') (hwf : env.WF) (hm0 : env.mem0 = s.dmem)
    (hr : env.regions[r]? = some (out m, 24)) (hw : ∀ w ∈ S.mem, w.r = r ∧ w.off + w.n ≤ 24)
    (hj : j < 1768) : s'.dmem.get? (atOff (fb m) j) = s.dmem.get? (atOff (fb m) j) := by
  rw [← hm0]
  apply hm.get?_mem0 hwf
  intro hW
  have h := written_window hr hW (o := 0) (n := 24) fun w h ↦ ⟨(hw w h).1, Nat.zero_le _, (hw w h).2⟩
  exact offStack_frame hS frame_le ho.1.2 ho.2 j hj ((Sym.inRange_iff ho.1.2).2 h)

theorem body_nowrite [Labels] {m s s' : MachineData} {env : Env} {S : SState}
    (hS : StackOk m mleStack) (ho : EWResultOk m mleStack) (hb : MleBody m s)
    (hm : Match env S s') (hwf : env.WF) (hm0 : env.mem0 = s.dmem)
    (hrsp : rspOf s' = rspOf s) (hmem : S.mem = []) : MleBody m s' :=
  body_of_effect hS ho hb hm hwf hm0 hrsp fun _ ⟨w, hw, _⟩ ↦ by rw [hmem] at hw; cases hw

/-- Words at successive indices advance by the stride of one cubic element. -/
theorem stride_addr (a : BitVec 64) (o n k : Nat) :
    atOff (atOff a (o + n * k)) n = atOff a (o + n * (k + 1)) := by
  simp only [atOff, addr_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]

theorem ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem eq_count (i : Nat) (x : BitVec 64) (hi : i < 2 ^ 64) :
    ((BitVec.ofNat 64 i) == x) = decide (i = x.toNat) := by
  simpa only [ofNat_toNat] using ofNat_beq hi x.isLt

theorem ptr0 [Labels] {env : Env} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : env.regions[r]? = some (b, n)) : (Sym.ptr r 0).eval env = b := by
  simpa only [atOff, add_ofNat_zero, Nat.cast_zero] using eval_ptr (o := 0) h

variable [Host] {p : Nat}

theorem place {ds : List Directive} {o : Nat} (hp : Placed code p)
    (h : ds.IsInfixAt code o) (hne : ds ≠ [] := by native_decide) :
    ds.IsInfixAt Host.prog (p + o) := h.trans hp.1 hne

/-- The flag test is read-only and selects the push or pairing continuation. -/
theorem flag_step (hp : Placed code p) {m : MachineData} {i k : Nat} {s : MachineState}
    (hS : StackOk m mleStack) (ho : EWResultOk m mleStack)
    (hpc : s.pc = Host.addrOf (p + b8Offset)) (hI : Inner m i k s.data) {Q : MachineState → Prop}
    (push : ∀ t : MachineState, t.pc = Host.addrOf (p + b14Offset) → Inner m i k t.data →
      pendOf t.data.dmem m k = none → Eventually (step1 Host.exe) Q t)
    (pair : ∀ t : MachineState, t.pc = Host.addrOf (p + b9Offset) → Inner m i k t.data →
      pendOf t.data.dmem m k = some (ewOf t.data.dmem (pending m k)) → Eventually (step1 Host.exe) Q t) :
    Eventually (step1 Host.exe) Q s := by
  let env := Env.ofMachine s.data [(flag m k, 1)]
  have hk : k < 64 := Nat.lt_trans hI.hk hI.lt
  have hwf : env.WF := wf1 (by exact frame_piece hS hI.fr.body.kept (by omega) (by native_decide))
  have hm : Match env flagS s.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hI.r14.trans (ptr0 (env := env) (r := 0) rfl).symm, trivial⟩
    trivial trivial trivial
  refine exec_at (place hp b8_in_code) run_flag hwf (by intro l h; cases h) hpc hm fun t ht hpt ↦ ?_
  have hd : t.data.dmem = s.data.dmem := ht.dmem_eq hwf rfl
  have hb := body_nowrite hS ho hI.fr.body ht hwf rfl (Match.reg_eq hm ht (r := .rsp) rfl rfl) rfl
  have he := regs_eq_of hm ht (rs := [.rbx, .r12, .r14, .r15, .rbp, .r13]) (by native_decide)
  have hI' : Inner m i k t.data := ⟨⟨hb, hd ▸ hI.fr.args,
      (he .rbx (by simp)).trans hI.fr.rbx, (he .r12 (by simp)).trans hI.fr.r12, hd ▸ hI.fr.flags⟩,
    hI.hi, hI.hk, hI.lt, hd ▸ hI.wi, (he .r14 (by simp)).trans hI.r14,
    (he .r15 (by simp)).trans hI.r15, (he .rbp (by simp)).trans hI.rbp,
    (he .r13 (by simp)).trans hI.r13, hd ▸ hI.val⟩
  obtain ⟨hyes, hno⟩ := pc_cond hpt
  rcases flag_cases hk hI.fr.flags with ⟨hz, hn⟩ | ⟨hz, hs⟩
  · refine push t ((hyes ?_).trans (hp.label label_8_at)) hI' (by rwa [hd])
    show CmpOp.apply .eq .W8 (env.load 0 0 1) 0#64 = true
    rw [load_byte (env := env) (r := 0) hz]; native_decide
  · refine pair t ((hno ?_).trans (by rw [Nat.add_assoc, b8_next])) hI' (by rwa [hd])
    show ¬CmpOp.apply .eq .W8 (env.load 0 0 1) 0#64 = true
    rw [load_byte (env := env) (r := 0) hz]; native_decide

/-- A waiting entry is written to the pending stack; the loop advances or returns zero. -/
theorem push_step (hp : Placed code p) {m : MachineData} {i k : Nat} {s : MachineState}
    (hS : StackOk m mleStack) (ho : EWResultOk m mleStack) (hn : (ents m).length = nn m)
    (hpc : s.pc = Host.addrOf (p + b14Offset)) (hI : Inner m i k s.data)
    (hnone : pendOf s.data.dmem m k = none) :
    Eventually (step1 Host.exe) (fun t ↦
      (t.pc = Host.addrOf (p + b3Offset) ∧ Outer m (i + 1) t.data) ∨
      (t.pc = Host.addrOf (p + b18Offset) ∧ MleBody m t.data ∧ reg t.data .rbx = out m ∧
        stream (pts m) (ents m) (fun _ ↦ none) = 0)) s := by
  let env := pushEnv m s.data k
  have hk : k < 64 := Nat.lt_trans hI.hk hI.lt
  have h0 := frame_piece hS hI.fr.body.kept (o := 0) (n := 112) (by native_decide) (by native_decide)
  have h1 := frame_piece hS hI.fr.body.kept (o := 112 + k) (n := 1) (by omega) (by native_decide)
  have h2 := frame_piece hS hI.fr.body.kept (o := 176 + 24 * k) (n := 24) (by omega) (by native_decide)
  have a01 := frame_apart hS (o := 0) (n := 112) (o' := 112 + k) (n' := 1)
    (by omega) (by omega) (by native_decide) (by native_decide)
  have a02 := frame_apart hS (o := 0) (n := 112) (o' := 176 + 24 * k) (n' := 24)
    (by omega) (by omega) (by native_decide) (by native_decide)
  have a03 := frame_off hS (o := 0) (n := 112) (by native_decide) (by native_decide) ho.2
  simp only [atOff, add_ofNat_zero] at h0 a01 a02 a03
  have hwf : env.WF := wf4 h0 h1 h2 (out_read ho hI.fr.body.kept) a01 a02 a03
    (frame_apart hS (by omega) (by omega) (by native_decide) (by native_decide))
    (frame_off hS (by omega) (by native_decide) ho.2) (frame_off hS (by omega) (by native_decide) ho.2)
  have hm : Match env pushS s.data := match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩
    ⟨hI.fr.body.rsp, hI.r14.trans (ptr0 (env := env) (r := 1) rfl).symm,
      hI.r15.trans (ptr0 (env := env) (r := 2) rfl).symm,
      hI.fr.rbx.trans (ptr0 (env := env) (r := 3) rfl).symm, trivial⟩ trivial trivial trivial
  refine exec_at (place hp b14_in_code) run_push hwf (by intro l h; cases h) hpc hm fun t ht hpt ↦ ?_
  have hW : ∀ q, Written env (after b14 pushS) q → Covers [((fb m).toNat + (112 + k), 1),
      ((fb m).toNat + (176 + 24 * k), 24)] q := by
    intro q hq
    unfold Covers
    obtain ⟨w, hw, b, n, hb, hl, hh⟩ := hq
    have hor : (w.r = 1 ∧ w.off = 0 ∧ w.n = 1) ∨ (w.r = 2 ∧ w.off + w.n ≤ 24) :=
      (by decide : ∀ w ∈ (after b14 pushS).mem,
        (w.r = 1 ∧ w.off = 0 ∧ w.n = 1) ∨ (w.r = 2 ∧ w.off + w.n ≤ 24)) w hw
    rcases hor with ⟨hr, hof, hlen⟩ | ⟨hr, hlen⟩
    · have he : env.regions[1]? = some (flag m k, 1) := rfl
      rw [hr, he] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb
      rw [frame_add_nat hS (by omega)] at hl hh
      exact ⟨((fb m).toNat + (112 + k), 1), by simp, by omega, by omega⟩
    · have he : env.regions[2]? = some (pending m k, 24) := rfl
      rw [hr, he] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb
      rw [frame_add_nat hS (by omega)] at hl hh
      exact ⟨((fb m).toNat + (176 + 24 * k), 24), by simp, by omega, by omega⟩
  have hb := body_of_effect hS ho hI.fr.body ht hwf rfl
    (Match.reg_eq hm ht (r := .rsp) rfl rfl) fun q hq ↦ by
    obtain ⟨x, hx, hl, hh⟩ := hW q (by rwa [after_eq run_push])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    unfold Covers
    rcases hx with rfl | rfl <;> dsimp only at hl hh <;>
      exact ⟨((fb m).toNat + 8, 1704), by simp, by omega, by omega⟩
  have hkeep : ∀ j < 1768, j ≠ 112 + k → (j < 176 + 24 * k ∨ 200 + 24 * k ≤ j) →
      t.data.dmem.get? (atOff (fb m) j) = s.data.dmem.get? (atOff (fb m) j) := by
    intro j hj hflag hpend
    apply ht.get?_mem0 hwf
    intro hq
    obtain ⟨x, hx, hl, hh⟩ := hW _ (by rwa [after_eq run_push])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [frame_add_nat hS hj] at hl hh
    rcases hx with rfl | rfl <;> dsimp only at hl hh <;> omega
  have hf : t.data.dmem.get? (flag m k) = some 1 := by
    have h := byte_of_write ht (r := 1) (o := 0) (v := 1) rfl (by native_decide) (by native_decide)
    rw [show byteOf 1#64 0 = 1 from rfl] at h
    simpa only [atOff, add_ofNat_zero] using h
  have hrbx : reg t.data .rbx = out m :=
    (ht.regs .rbx _ rfl).trans (ptr0 (env := env) (r := 3) rfl)
  have hv := NativeRustcVm.ewOf_of_ewAt (copy_value ht (r := 2) (r' := 3) rfl rfl
    (by native_decide) (by native_decide) (by native_decide))
  have hflag : ∀ j < 64, j ≠ k → t.data.dmem.get? (flag m j) = s.data.dmem.get? (flag m j) :=
    fun j hj hne ↦ hkeep _ (by omega) (by omega) (.inl (by omega))
  have hpending : pendOf t.data.dmem m = NativeRustcVm.Mle.setP (pendOf s.data.dmem m) k
      (some (ewOf s.data.dmem (out m))) := by
    refine pend_update (by rw [pendOf, hf, ite_eq_left ⟨hk, rfl⟩, hv]; rfl) hflag ?_
    intro j hj hne
    apply NativeRustcVm.ewOf_congr
    intro l hl
    simp only [pending, atOff, NativeRustcVm.addr_add]
    exact hkeep _ (by omega) (by omega) (by omega)
  have hstream : stream (pts m) ((ents m).drop (i + 1)) (pendOf t.data.dmem m) =
      stream (pts m) (ents m) (fun _ ↦ none) := by
    rw [hpending, ← NativeRustcVm.Mle.cont_none _ (by simpa only [NativeRustcVm.length_ewsOf] using hI.hk) hnone]
    exact hI.val
  have hArg {o : Nat} {v : BitVec 64} (h : (o,v) ∈ argVals m) : env.load 0 o 8 = v :=
    load_val (env := env) (r := 0) hI.fr.args h
  have hIdx : env.load 0 80 8 = BitVec.ofNat 64 (i + 1) :=
    load_val (env := env) (r := 0) hI.wi (by simp)
  have hcount : env.load 0 40 8 = reg m .rsi := hArg (by simp)
  have hi : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (by have := hI.hi; omega) (show nn m < 2 ^ 64 from (reg m .rsi).isLt)
  simp only [PcOk, eval_not, eval_cmp_eq, eval_load, hIdx, hcount, eq_count _ _ hi] at hpt
  obtain ⟨hyes, hno⟩ := pc_cond hpt
  by_cases hlast : i + 1 = nn m
  · have hpt' : t.pc = Host.addrOf (p + b15Offset) := (hno (by simp [hlast])).trans
      (by rw [Nat.add_assoc, b14_next])
    refine exec_at (place hp b15_in_code) run_finishPush (Env.wf_nil _) (by intro l h; cases h)
      hpt' (match_nil _) fun u hu hpu ↦ .done _ (.inr ⟨hpu.trans (hp.label label_9_at),
        body_nowrite hS ho hb hu (Env.wf_nil _) rfl (Match.reg_eq (match_nil _) hu (r := .rsp) rfl rfl) rfl,
        (Match.reg_eq (match_nil _) hu (r := .rbx) rfl rfl).trans hrbx, ?_⟩)
    · rw [← hstream, List.drop_of_length_le (by omega)]
      rfl
  · refine .done _ (.inl ⟨(hyes (by simp [hlast])).trans (hp.label label_3_at), ⟨?_,
      by have := hI.hi; omega, by have := hI.hk; omega, hI.lt,
      (ht.regs .rdi _ rfl).trans hIdx, (ht.regs .rdx _ rfl).trans (hArg (by simp)),
      (ht.regs .rcx _ rfl).trans (hArg (by simp)), (ht.regs .r8 _ rfl).trans (hArg (by simp)),
      (ht.regs .r9 _ rfl).trans (hArg (by simp)), ht.regs .r14 _ rfl, ht.regs .r15 _ rfl, hstream⟩⟩)
    exact ⟨hb, args_keep hI.fr.args fun j hl hh ↦ hkeep _ (by omega) (by omega) (.inl (by omega)),
      hrbx,
      (Match.reg_eq hm ht (r := .r12) rfl rfl).trans hI.fr.r12, flags_update hI.fr.flags (.inr hf) hflag⟩

/-- Return zero through the same memory-result epilogue as the nonzero paths. -/
theorem zero_step (hp : Placed code p) {m : MachineData} {s : MachineState}
    (hS : StackOk m mleStack) (ho : EWResultOk m mleStack) (hb : MleBody m s.data)
    (hrbx : reg s.data .rbx = out m) (hpc : s.pc = Host.addrOf (p + b18Offset))
    (hz : stream (pts m) (ents m) (fun _ ↦ none) = 0) :
    Eventually (step1 Host.exe) (fun t ↦ t.pc = Host.addrOf (p + b19Offset) ∧ AtEnd m t.data) s := by
  let env := outEnv m s.data
  have hwf : env.WF := wf1 (out_read ho hb.kept)
  have hm : Match env outS s.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrbx.trans (ptr0 (env := env) (r := 0) rfl).symm, trivial⟩ trivial trivial trivial
  refine exec_at (place hp b18_in_code) run_zero hwf (by intro l h; cases h) hpc hm fun t ht hpt ↦ ?_
  refine .done _ ⟨hpt.trans (by rw [Nat.add_assoc, b18_next]),
    body_out (r := 0) hS ho hb ht hwf rfl (Match.reg_eq hm ht (r := .rsp) rfl rfl) rfl (by native_decide), ?_⟩
  rw [hz]
  have hv := triple ht (r := 0) (o := 0) rfl (by native_decide)
    (by decide : stored _ _ _ (.lit 0)) (by decide : stored _ _ _ (.lit 0)) (by decide : stored _ _ _ (.lit 0))
  change EWAt t.data.dmem (out m + BitVec.ofNat 64 0) 0 at hv
  simpa only [add_ofNat_zero] using hv

/-- The function returns with ABI preservation and the exact stack/output write footprint. -/
theorem finish (hp : Placed code p) {m : MachineData} {s : MachineState}
    (hS : StackOk m mleStack) (ho : EWResultOk m mleStack)
    (hpc : s.pc = Host.addrOf (p + b19Offset)) (h : AtEnd m s.data) :
    Eventually (step1 Host.exe) (fun t ↦ t.pc = retOf m ∧ rspOf t.data = rspOf m + 8#64 ∧
      EWAt t.data.dmem (out m) (stream (pts m) (ents m) (fun _ ↦ none)) ∧
      Changes m t.data mleStack (out m) 24 ∧ Saved m t.data) s := by
  refine exec_at (place hp b19_in_code) run_return
    (h.body.wf (vars := fun _ ↦ 0) (ret := 0) hS frame_le)
    (by intro l h; cases h) hpc h.body.mid_match fun t ht hpt ↦ .done _ ?_
  have hret (j : Nat) (hj : j < 8) : ¬InRange (out m) 24 (rspOf m + BitVec.ofNat 64 j) := by
    rw [← frame_add 1760 j]
    exact offStack_frame hS frame_le ho.1.2 ho.2 _ (by omega)
  obtain ⟨hpt', hsp, hd, hs⟩ := h.body.done hS frame_le ht hpt (by native_decide) rfl hret
  exact ⟨hpt', hsp, hd ▸ h.val, fun q hq ↦ by rw [hd]; exact h.body.same q hq, hs⟩

end
end NativeRustcVmX64.Arrays.MleFrame
