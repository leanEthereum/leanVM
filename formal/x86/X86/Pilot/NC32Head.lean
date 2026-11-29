module

public import X86.Pilot.NC32Turn

/-!
# `New_call_32`: a chunk's head, its `DIV` (`8 i` by `stride`), to element 0's turn
-/

namespace X86.Pilot.NC32

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_32 X86.Pilot.NC32Walks

@[expose] public section

section
variable [Host]

/-- **A chunk's head**: `stride`'s quotient and remainder, `len`, to element 0's turn. -/
theorem headStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : Head k m i st) : Eventually (step1 Host.exe) (Inner k m i 0) st := by
  have hle := hH.lt
  have hk : Mapped st.data.dmem (F m) 328 := hpre.kMap.of_kept hH.cf.kept
  have hwm : Mapped st.data.dmem (wP m) 8 := hpre.wMap.of_kept hH.cf.kept
  have hhm : Mapped st.data.dmem (hP m) 8 := hpre.hMap.of_kept hH.cf.kept
  have wK := hpre.wK
  have hK := hpre.hK
  have wh := hpre.wh
  unfold Apart at wK hK wh
  let E := Env.ofMachine st.data [(F m, 328), (wP m, 8), (hP m, 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hk, hpre.kNw⟩, ⟨hwm, hpre.wNw⟩, ⟨hhm, hpre.hNw⟩] [wK, hK, wh]
  have hw0 : E.load 0 0 8 = wP m := by
    rw [load_eq (r := 0) rfl hk (by decide)]
    exact hH.cf.words (0, wP m) (by simp [ws])
  have hm : Match E SB st.data := by match_with using [SB] [hH.rsp, hH.r10, hw0] []
  have hl1 : E.load 1 0 8 = word m.dmem (wP m) := by
    rw [load_eq (r := 1) rfl hwm (by decide), BitVec.add_zero]
    exact keep0 hpre (by omega) hH.frame hpre.wNw hpre.oW.symm hpre.wK
  have hl2 : E.load 2 0 8 = BitVec.ofNat 64 (H m) := by
    rw [load_eq (r := 2) rfl hhm (by decide), BitVec.add_zero,
      keep0 hpre (by omega) hH.frame hpre.hNw hpre.oH.symm hpre.hK]
    exact ofNat_toNat64 _
  have h8 : i * 8 < 2 ^ 64 := by have := hpre.big; omega
  ok_split wB_ok with b1k b1ax b1dx b1sp b1r14 b1m
  refine walk_then hp wB hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨_, hc, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · -- A zero stride: excluded.
    exfalso
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 1 0 8) (E.load 1 0 8))
      (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq, hl1] at h1
    exact hpre.wnz (by unfold W; rw [h1]; rfl)
  · obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wB_d
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W64 .r14 :: code.drop 26).IsInfixAt Host.prog (k + 25) :=
      List.IsInfixAt.trans (show (divD .W64 .r14 :: code.drop 26).IsInfixAt code 25 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR b1dx]
      rfl
    · rw [get_low, hm1.regs .r14 _ b1r14, low_W64]
      show (E.load 1 0 8).toNat ≠ 0
      rw [hl1]
      exact hpre.wnz
    have hst : SC = S' := by
      unfold SC
      rw [lB1, hS']
      rfl
    ok_split wC_ok with c0k c0ax c0dx c0sp c0r12 c0r13 c0r14 c0r15 c0m
    refine walk_then hp wC hwf (by walk_ret) hpc2 (hst ▸ hm2) ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
    have hd : st3.data.dmem = st.data.dmem := Match.dmem_eq hm3 hwf c0m
    have hx8 : x8S.eval E = BitVec.ofNat 64 (8 * i) := by
      show BinOp.apply .mul .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 8) = _
      rw [hH.rsi, mulN, Nat.mul_comm]
    have hk3 : ∀ q ∈ [Reg64.rbx, .rcx, .rsi, .rdi, .r8, .r10, .r11], st3.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => kreg hm3 c0k hq
    refine ⟨hpc3, ⟨hH.ge, hH.lt, by omega, (hk3 .rcx (by simp)).trans hH.rcx, (hk3 .r8 (by simp)).trans hH.r8,
      (hk3 .r10 (by simp)).trans hH.r10, (hk3 .r11 (by simp)).trans hH.r11, (hk3 .rbx (by simp)).trans hH.rbx,
      (hk3 .rdi (by simp)).trans hH.rdi, (hk3 .rsi (by simp)).trans hH.rsi,
      (hm3.regs .rsp _ c0sp).trans (eval_ptr rfl 120), ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨fun p hp => hd ▸ hH.cf.words p hp, hm3.df.trans hH.cf.df, hd ▸ hH.cf.kept⟩,
      fun t h1 h2 => hd ▸ hH.done t h1 h2, hd ▸ hH.frame, fun t ht => absurd ht (Nat.not_lt_zero _)⟩⟩
    · rw [hm3.regs .rax _ c0ax]
      show BinOp.apply .udiv .W64 (x8S.eval E) (E.load 1 0 8) = _
      rw [hx8, udivN (by omega), hl1]
      rfl
    · rw [hm3.regs .rdx _ c0dx]
      show BinOp.apply .umod .W64 (x8S.eval E) (E.load 1 0 8) = _
      rw [hx8, umodN (by omega), hl1]
      rfl
    · rw [hm3.regs .r15 _ c0r15]
      exact hl2
    · rw [hm3.regs .r14 _ c0r14]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      rw [hH.rsi, addN]
    · rw [hm3.regs .r13 _ c0r13]
      rfl
    · rw [hm3.regs .r12 _ c0r12]
      rfl

end

end

end X86.Pilot.NC32
