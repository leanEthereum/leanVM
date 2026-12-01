module

public import X86.Pilot.NC37WKit

/-!
# `induce_basis`' tables task: into `novel_basis_at`'s loop

`w40` back from `what`'s `__rust_alloc`: a null block traps (excluded, the allocation succeeds), else `i`, `i + 1`
and `what`'s header (`mu + 1`, `p`, `0`) into the frame, `CONSTANTS` in RAX, step `0` (`toLoop`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_ccde8afd X86.Pilot.NC37Walks

@[expose] public section

section
variable [XHostV] [AllocModel]

theorem T_trunc (hpre : ∀ {m : MachineData}, Pre m → XmulXAt.T.toNat < 2 ^ 32) {m : MachineData} (hp : Pre m)
    (E : Env) : (Sym.un .trunc .W32 (.label XmulXAt.cL)).eval E = XmulXAt.T := by
  have h := hpre hp
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (Labels.label XmulXAt.cL).toBitVec).toNat = _
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  unfold XmulXAt.T at h ⊢
  omega

/-- **Into the loop**: from `what`'s block to step `0`. -/
theorem toLoop {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hC : C40 k m i st) : Eventually (stepX) (L52 k m i (reg st.data .rax) 0) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hcu := hC.cu
  have hk := hcu.bs.cf.kept
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  let E := Env.ofMachine st.data [(B m, 384)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hFm, hFn⟩] [g0]
  have hal0 : (E.base 0).toNat % 2 ^ 4 = 0 := by
    rw [Env.base_eq (b := B m) (n := 384) rfl, g2]
    have := hpre.al
    omega_only [this, g0]
  have h0 : Match E (init [384] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]) st.data := match_ofMachine
    ⟨rfl, trivial⟩ ⟨hcu.r12.trans (eval_ptr rfl 288).symm, hcu.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
    trivial trivial trivial
  have hm : Match E S40 st.data := h0.withAlign hal0
  refine walk_then hp w40 hwf ?_ hC.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_⟩
  · exfalso
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval E = true := hl.2.1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hcu.wb.ne h
  have hm1 : Match E w40.S1 st1.data := hl.1
  have hpc1 := hl.2.2
  simp only [Stop.Ok] at hpc1
  ok_split w40_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 m64 m56 m48 m192 m24 hww o19
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hX := fun (a : BitVec 64) (h : ∃ p ∈ ([(0, 24, 32), (0, 48, 72), (0, 192, 200)] : List (Nat × Nat × Nat)),
      ∃ b sz, E.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) =>
    wr_frame hpre (d := st.data) (vars := fun _ => 0) (ret := 0) (R := [(B m, 384)]) rfl (by decide) h
  have hf1 := hm1.sameOutside_within hwf hww
  have hlv := live_nreg hf1 fun a h => (hX a h).2
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    CallFrame.walk hcu.bs.cf hm1 hwf hww (r := 0) (sz := 384) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hbs1 : Bs m i st1.data :=
    hcu.bs.gen hpre (Nat.le_of_lt hcu.ie) hcf1 (keptX_of hk1) hf1 (fun a h => .inr (.inr (.inl (hX a h).1)))
      (fun a _ => hlv a) (fun _ _ _ x _ => hlv x.1)
  have hW : ∀ o, o + 8 ≤ 384 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w40.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 384) (by rw [o19]; rfl) rfl ho
  have hrax : E.regs .rax = reg st.data .rax := rfl
  have hrbx : E.regs .rbx = BitVec.ofNat 64 i := hC.rbx
  have hr15 : E.regs .r15 = BitVec.ofNat 64 (mu m) := hC.r15
  have hm64 := hpre.mu64
  have e15 : (Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval E = BitVec.ofNat 64 (mu m + 1) := by
    show BinOp.apply .add .W64 (E.regs .r15) (BitVec.ofNat 64 1) = _
    rw [hr15, addN]
  have hiL : i < 2 ^ 64 := Nat.lt_trans hcu.ie (reg m .rdx).isLt
  refine .done _ ⟨hpc1, ⟨hcu.si, hcu.ie, hbs1, (hm1.regs .rsp _ o10).trans (eval_ptr rfl 16),
    (hm1.regs .r12 _ o11).trans (eval_ptr rfl 288), hcu.wb.keep hk1 (hlv _), fun i' h1 h2 x hx => ?_⟩,
    Nat.zero_le _, fun q hq => ?_, ?_, (hm1.regs .rbx _ o8).trans rfl,
    (hm1.regs .r14 (.reg .r14) (keeps_reg o6 (by simp))).trans hC.r14, (hm1.regs .r15 _ o12).trans e15,
    (hm1.regs .rbp _ o9).trans hrax, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · rw [bk_gen hpre hf1 (Nat.le_of_lt hcu.ie) (fun a ha hx => out_not hpre (Nat.le_of_lt hcu.ie) hk ha
      (.inr (.inr (.inl (hX a hx).1)))) h1 h2] at hx
    exact hcu.wap i' h1 h2 x hx
  · simp only [iw, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [hW 24 (by decide), m24]; exact hrbx
    · rw [hW 48 (by decide), m48]; exact e15
    · rw [hW 56 (by decide), m56]; exact hrax
    · rw [hW 64 (by decide), m64]; rfl
    · rw [hW 192 (by decide), m192]
      show BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 1) = _
      rw [hrbx, addN]
  · refine (hm1.regs .rax _ o7).trans ?_
    refine (T_trunc (fun h => h.t32) hpre E).trans ?_
    simp

end

end

end X86.Pilot.NC37Model
