module

public import X86.Pilot.AddTermLoop
public meta import X86.Code.F.Constraints_add_term_8066f1a7
public meta import X86.Sym

/-! # `constraints::add_term`: the scan head's test -/

namespace X86.Pilot.AddTerm

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddTermWalks
  X86.Code.F.Constraints_add_term_8066f1a7

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem rcx_test [Labels] {E : Env} {n : Nat} (hn : n < 2 ^ 64) (h : E.regs .rcx = BitVec.ofNat 64 n) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval E = decide (n = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rcx) (E.regs .rcx)) (BitVec.ofNat 64 0) = _
  rw [h, andZ, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

omit [AllocModel] [XHostV] in
theorem Hd.move {m : MachineData} {j : Nat} {st st' : MachineState} (h : Hd m j st)
    (hr : ∀ q ∈ all9, reg st'.data q = reg st.data q) (hsp : rspOf st'.data = rspOf st.data)
    (hd : st'.data.dmem = st.data.dmem) (hdf : st'.data.df = st.data.df) : Hd m j st' :=
  ⟨h.le, (hr _ (by simp [all9])).trans h.rax, (hr _ (by simp [all9])).trans h.rbx, (hr _ (by simp [all9])).trans h.rcx,
    (hr _ (by simp [all9])).trans h.rdx, (hr _ (by simp [all9])).trans h.r12, (hr _ (by simp [all9])).trans h.r13,
    (hr _ (by simp [all9])).trans h.r14, (hr _ (by simp [all9])).trans h.r15, (hr _ (by simp [all9])).trans h.rbp,
    hsp.trans h.rsp, ⟨by rw [hd]; exact h.cf.words, hdf.trans h.cf.df, by rw [hd]; exact h.cf.kept⟩,
    by rw [hd]; exact h.fr, h.miss⟩

/-- **The head's test**: an element to compare, or the scan done. -/
theorem head {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 15)) (hH : Hd m j st) :
    Eventually (stepX) (fun st' => (st'.pc = Host.addrOf (k + 18) ∧ j < lenM m ∧ Hd m j st') ∨
      (st'.pc = Host.addrOf (k + 26) ∧ j = lenM m ∧ Hd m j st')) st := by
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre.stk
  have hBm : Mapped st.data.dmem (B m) 56 := hBm0.of_kept hH.cf.kept
  have hlen := len24 hpre
  have hle := hH.le
  have hrsp := hH.rsp
  have hrcx := hH.rcx
  let E := Env.ofMachine st.data [(B m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SL st.data := by match_auto using [SL] [hrsp]
  ok_split wL_ok with hk hsp hmem hr
  have hd : ∀ st' : MachineState, Match E wL.S0 st'.data → Hd m j st' := fun st' hm' =>
    hH.move (fun q hq => keep_of hm' hk hq) ((reg_of hm' hsp).trans ((eval_ptr rfl 8).trans hrsp.symm))
      (hm'.dmem_eq hwf hmem) hm'.df
  have ht := rcx_test (E := E) (n := 24 * (lenM m - j)) (by omega) hrcx
  refine walk_then hp wL hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ⟨hpc', ?_, hd _ hm'⟩),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ⟨hpc', ?_, hd _ hm'⟩), trivial⟩
  · have h := hc.1
    dsimp only at h
    rw [ht] at h
    simp only [decide_eq_true_eq] at h
    omega
  · have h := hc.1
    dsimp only at h
    rw [ht] at h
    simp only [decide_eq_false_iff_not] at h
    omega

end

end X86.Pilot.AddTerm
