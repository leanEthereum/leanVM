module

public import X86.Cfg.PoolSegW5

/-!
# The workers' segments: the call of the task

`wTask`: from `callq *%r12` (directive 54) to the task's entry.
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

theorem wcode54 : code.drop 54 = .instr (.regular .W64 .W64 (.call (.reg (.low .r12 .W64)))) :: code.drop 55 := by
  rfl

variable [XHost]

theorem wTask {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kw) {d : WkD} {seen ctr e q : Nat} {s : MachineState}
    (hpc : s.pc = wA c.toEnv 54) (hB : WBase d seen 0 s) (hD : wDrain c true s) (hdi : rq s .rdi = c.F.data)
    (hsi : rq s .rsi = BitVec.ofNat 64 ctr) (hdx : rq s .rdx = BitVec.ofNat 64 e)
    (hmap : Mapped s.data.dmem (d.sp - 80#64) 8)
    (hit : ¬ InRange (d.sp - 80#64) 8 (inTaskOf d.fs)) :
    Eventually (lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d)) (wGoal c d seen (.task ctr e) q) s := by
  have hs : 80 ≤ c.stk := by have := hc.stk; omega
  obtain ⟨m, pc⟩ := s
  simp only at hpc
  subst hpc
  have hdp := infix_at hp wcode54
  have hA : m.regs.get64 .rsp - 8#64 = d.sp - 80#64 := by
    have := hB.rsp
    simp only [rq] at this
    rw [this]
    have hw : Width.W64.bits = 64 := rfl
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hw]
    omega
  have hb : (Mem.loadInt m.dmem (m.regs.get64 .rsp - 8#64) 8).isSome := by
    rw [hA]
    exact Sym.loadInt_isSome_of_get? _ _ _ hmap
  have hr12 : m.regs.get64 .r12 = c.F.fn.toBitVec := hD.1
  have hpcf : Int64.ofBitVec (m.regs.get64 .r12) = c.F.fn := by rw [hr12]; rfl
  let m' : MachineData := { m with
    regs := m.regs.set64 .rsp (m.regs.get64 .rsp - 8#64)
    dmem := Mem.storeInt m.dmem (m.regs.get64 .rsp - 8#64) 8 (Host.addrOf (c.kw + 54 + 1)).toBitVec.toInt }
  have hk : ∀ r, r ≠ .rsp → m'.regs.get64 r = m.regs.get64 r := fun r h ↦ get64_set64_ne _ _ (Ne.symm h)
  have hrsp' : m'.regs.get64 .rsp = d.sp - BitVec.ofNat 64 80 := by
    simp only [m', get64_set64_self, hA]
  have hfs' : m'.regs.fsBase = m.regs.fsBase := set64_fsBase _ _ _
  have hso : SameOutside m.dmem m'.dmem (wW c.toEnv d) := fun p hp ↦ by
    show (Mem.storeInt _ _ _ _).get? p = _
    rw [Sym.get?_storeInt _ _ _ _ _ (by decide), hA]
    have : ¬ (p - (d.sp - 80#64)).toNat < 8 := fun h ↦ hp (wR_cov hs d h)
    simp only [this, ↓reduceIte]
  have hnp : ¬ poolPc c.toEnv c.F.fn := fun h ↦ hc.fn _ h rfl
  have hfr : wFr c.toEnv d ⟨m', Int64.ofBitVec (m.regs.get64 .r12)⟩ :=
    ⟨by rw [show (⟨m', _⟩ : MachineState).data.regs.fsBase = m.regs.fsBase from hfs']; exact hB.fs, 80,
      .inr (.inr (.inr (.inr (.inr (.inr ⟨by rw [hpcf]; exact hnp, rfl⟩))))), hrsp'⟩
  refine .step _ (fun st ↦ st = ⟨m', Int64.ofBitVec (m.regs.get64 .r12)⟩)
    (lstepP_step1 hdp (.inr (.inl ⟨54, by omega, rfl⟩)) rfl (step_callReg hdp hb ⟨hso, hfr, rfl⟩)) ?_
  rintro _ rfl
  refine .done _ ⟨hpcf, ?_, ⟨hrsp', ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold retOf rspOf
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m'.dmem (m'.regs.get64 .rsp) 8).getD 0)) = _
    have e : m'.regs.get64 .rsp = m.regs.get64 .rsp - 8#64 := by
      simp only [m', get64_set64_self]
    rw [e]
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt (Mem.storeInt _ _ _ _) _ 8).getD 0)) = _
    rw [loadInt_store64]
    simp only [Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · show m'.regs.fsBase.toBitVec = _
    rw [hfs']
    exact hB.fs
  · exact hB.df
  · have hI := hB.inTask
    unfold inTaskIs at hI ⊢
    show m'.dmem.get? (inTaskOf m'.regs.fsBase.toBitVec) = some 1
    rw [hfs']
    simp only [m']
    rw [Sym.get?_storeInt _ _ _ _ _ (by decide), hA]
    rw [hB.fs] at hI ⊢
    have hn : ¬ (inTaskOf d.fs - (d.sp - 80#64)).toNat < 8 := hit
    simp only [hn, ↓reduceIte]
    exact hI
  · exact (hk .r15 (by decide)).trans hB.r15
  · exact (hk .rbx (by decide)).trans hB.rbx
  · exact (hk .r12 (by decide)).trans hD.1
  · exact (hk .r14 (by decide)).trans hD.2.1
  · exact (hk .r13 (by decide)).trans hD.2.2.1
  · exact (hk .rbp (by decide)).trans hD.2.2.2
  · exact (hk .rdi (by decide)).trans hdi
  · exact (hk .rsi (by decide)).trans hsi
  · exact (hk .rdx (by decide)).trans hdx

end

end X86.Conc.Rel
