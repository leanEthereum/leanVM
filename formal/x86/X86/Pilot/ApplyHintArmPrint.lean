module

public import X86.Pilot.ApplyHintArmPrintWalks
public import X86.Pilot.ApplyHintOom

/-!
# `cpu::execute::apply_hint`, arm 15 (`Print`)

`RHint::Print { cell, .. } => { cell_at(fp, cell)?; }`: `Ok(())` when `fp + cell < MAX_CELLS = 2^28`, else
`Err(fault(Fault::OutOfMemory))` (the shared tail, `oom`). The hint's `cell` is the `u32` at `h + 4`.
-/

namespace X86.Pilot.ApplyHint.Print

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

theorem wordN4_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 4) : (wordN d a 4).toNat < 2 ^ 32 := by
  have h := loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 4 = [0, 1, 2, 3] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  have l1 := ((d.get? (a + BitVec.ofNat 64 1)).getD 0).toNat_lt
  have l2 := ((d.get? (a + BitVec.ofNat 64 2)).getD 0).toNat_lt
  have l3 := ((d.get? (a + BitVec.ofNat 64 3)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

/-- The hint's `cell`, the `u32` at `h + 4`. -/
def cellOf (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 4) 4

/-- `fp + cell` as `u64`. -/
def cP (m : MachineData) : Nat := (cellOf m).toNat + (reg m .rsi).toNat % 2 ^ 32

/-- `fp + cell`, the walk's term. -/
def cS : Sym := .bin .add .W64 (.load 1 4 4) (.un .trunc .W32 (.reg .r14))

/-- The branch to the fault: `fp + cell > MAX_CELLS - 1`. -/
def gtS : SBool := .and (.not (.cmp .ult .W64 cS (.lit 268435455))) (.not (.cmp .eq .W64 cS (.lit 268435455)))

theorem cS_eval [Labels] {E : Env} {a x : BitVec 64} (ha : a.toNat < 2 ^ 32) (h1 : (Sym.load 1 4 4).eval E = a)
    (h2 : E.regs .r14 = UnOp.apply .trunc .W32 x) : (cS.eval E).toNat = a.toNat + x.toNat % 2 ^ 32 := by
  show (BinOp.apply .add .W64 ((Sym.load 1 4 4).eval E) (UnOp.apply .trunc .W32 (E.regs .r14))).toNat = _
  rw [h1, h2]
  simp only [BinOp.apply, UnOp.apply, ext, low, BitVec.toNat_add, BitVec.toNat_setWidth,
    Width.bits]
  omega

theorem gt_eval [Labels] {E : Env} {c : Nat} (h : (cS.eval E).toNat = c) : gtS.eval E = decide (2 ^ 28 ≤ c) := by
  have hc := (cS.eval E).isLt
  have hx : cS.eval E = BitVec.ofNat 64 c := BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat]; omega)
  show (!CmpOp.apply .ult .W64 (cS.eval E) (BitVec.ofNat 64 268435455) &&
    !CmpOp.apply .eq .W64 (cS.eval E) (BitVec.ofNat 64 268435455)) = _
  have he : CmpOp.apply .eq .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 268435455) = decide (c = 268435455) := by
    simp only [CmpOp.apply, low_W64]
    by_cases hq : c = 268435455
    · subst hq; rfl
    · rw [decide_eq_false hq, beq_eq_false_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      omega
  have hu : CmpOp.apply .ult .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 268435455) = decide (c < 268435455) := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 268435455 < 2 ^ 64 by decide)]
  rw [hx, hu, he]
  by_cases h28 : 2 ^ 28 ≤ c
  · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true h28]
    rfl
  · rw [decide_eq_false h28]
    by_cases hq : c = 268435455
    · rw [decide_eq_true hq]
      simp
    · rw [decide_eq_true (by omega)]
      rfl

variable [AllocModel]

/-- The arm's own precondition: the hint's first 8 bytes data memory, not wrapping, apart from the frame. -/
structure BP (m : MachineData) : Prop where
  hMap : Mapped m.dmem (reg m .rdi) 8
  hNw : NoWrap (reg m .rdi) 8
  fh : Apart (R 208 m) 216 (reg m .rdi) 8

/-- The postcondition: below `MAX_CELLS`, `Ok(())` (RAX 0) and the memory outside the stack below the return address
as it was; past it, `Err` and a box holding `Fault::OutOfMemory` (tag 6); the callee-saved registers kept. -/
def Q (m m' : MachineData) : Prop :=
  (cP m < 2 ^ 28 → reg m' .rax = 0 ∧ SameOutside m.dmem m'.dmem (InRange (W 224 m) (stack + 224))) ∧
    (2 ^ 28 ≤ cP m → BoxAt m m' (reg m' .rax) 6) ∧ Saved m m'

variable [XHostV]

/-- **Arm 15**: `Print` checks its cell's range. -/
theorem body {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) : BodyOk k 15 BP Q := by
  intro m hpre hbp st ha
  have hs := hpre.stk
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have hfh := hbp.fh
  have hhn := hbp.hNw
  unfold Apart at hfh
  unfold NoWrap at hhn
  let E := Env.ofMachine st.data [(R 208 m, 216), (reg m .rdi, 8)] (fun _ => 0) 0
  have hBm : Mapped st.data.dmem (R 208 m) 216 := hBm0.of_kept ha.cf.kept
  have hHm : Mapped st.data.dmem (reg m .rdi) 8 := hbp.hMap.of_kept ha.cf.kept
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, ⟨hHm, hbp.hNw⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hbp.fh)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  have hm : Match E SP st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨ha.rsp.trans (eval_ptr rfl 8).symm, ha.r13.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have e160 := frame_nat hBn (o := 160) (by decide)
  have hcell : (Sym.load 1 4 4).eval E = cellOf m := by
    show E.load 1 4 4 = _
    rw [load_eqN (r := 1) rfl hHm (by decide)]
    unfold cellOf
    exact ha.frame.wordN fun i hi hx => by
      rw [inRange_iff (by omega), e160, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega
  have hcv : (cS.eval E).toNat = cP m :=
    cS_eval (wordN4_lt (hbp.hMap.shift (o := 4) (n' := 4) (by decide))) hcell ha.r14
  have fr : ∀ {d : MachineData}, SameOutside st.data.dmem d.dmem (fun _ => False) →
      SameOutside m.dmem d.dmem (InRange (W 224 m) (stack + 224)) := fun hf =>
    (ha.frame.trans hf).mono fun q h => h.elim (inW hs (o := 160) (n := 48) (by decide)) False.elim
  ok_split wP_ok0 with hsp0 hww0 hr0
  ok_split wP_ok1 with hsp1 hpop1 hax1 hww1 hr1
  refine walk_then hp wP hwf (by walk_ret) ha.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ ?_, trivial⟩
  · have hge : 2 ^ 28 ≤ cP m := by
      have h : gtS.eval E = true := hc.1
      rw [gt_eval hcv] at h
      exact of_decide_eq_true h
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf hww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hcf1 : CallFrame m (R 208 m) (ws m) st1.data :=
      ha.cf.walk hm1 hwf hww0 (r := 0) (sz := 216) rfl rfl fun q hq => by simp at hq
    have hk1 : Kept m.dmem st1.data.dmem := ha.cf.kept.trans (hm1.kept hwf)
    refine Eventually.mono (oom hp hfault hs hpc1 ((hm1.regs .rsp _ hsp0).trans (eval_ptr rfl 8)) hcf1)
      fun st' ⟨hpc', hsp', ho⟩ => ⟨hpc', hsp', fun h => absurd h (by omega), fun _ => ho.box hs hk1 (fr hf1),
        ho.2.2.2.2.2.2⟩
  · have hlt : cP m < 2 ^ 28 := by
      have h : gtS.eval E = false := hc.1
      rw [gt_eval hcv] at h
      exact Nat.lt_of_not_le (of_decide_eq_false h)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf hww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
    obtain ⟨hpops, hkeep⟩ := exit_regs ha.cf
    exact ⟨exit_ret (r := 0) rfl hBm (o := 208) (by decide) (ha.cf.word_at (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp1 (k := 216) (by rw [← r_add 208 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun _ => ⟨(hm1.regs .rax _ hax1).trans rfl, fr hf1⟩, fun h => absurd h (by omega),
      exit_saved hm1 rfl hBm hpop1 hpops hkeep, ha.cf.kept.trans (hm1.kept hwf), hm1.df.trans ha.cf.df⟩

end

end X86.Pilot.ApplyHint.Print
