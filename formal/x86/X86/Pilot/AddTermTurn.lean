module

public import X86.Pilot.AddTermLoop
public import X86.Pilot.AddTermFound
public meta import X86.Code.F.Constraints_add_term_8066f1a7
public meta import X86.Sym

/-! # `constraints::add_term`: one comparison of the scan -/

namespace X86.Pilot.AddTerm

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddTermWalks
  X86.Code.F.Constraints_add_term_8066f1a7

@[expose] public section

variable [AllocModel] [XHostV]

/-- **One comparison**: element `j`'s index is not `c` (the next head), or it is (the XOR and the return). -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 18)) (hj : j < lenM m) (hH : Hd m j st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ (st'.pc = Host.addrOf (k + 15) ∧ Hd m (j + 1) st')) st := by
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre.stk
  obtain ⟨sM0, sN, sB, sV⟩ := slot_ok hpre hj
  have hBm : Mapped st.data.dmem (B m) 56 := hBm0.of_kept hH.cf.kept
  have sM : Mapped st.data.dmem (slot m j) 24 := sM0.of_kept hH.cf.kept
  have sB' := sB
  unfold Apart at sB'
  have hrsp := hH.rsp
  have hrdx := hH.rdx
  let E := Env.ofMachine st.data [(B m, 56), (slot m j, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E AddTermWalks.ST st.data := by match_auto using [AddTermWalks.ST] [hrsp, hrdx]
  ok_split wT_ok with hk0 hcx0 hdx0 hsp0 hmem0 hr0 u1 u2 u3 u4 u5 u6 u7
  have hkey : word st.data.dmem (slot m j) = word m.dmem (slot m j) := hH.fr.word fun i hi =>
    not_inRange_of_apart (sB.mono (Nat.le_refl _) (by omega)) sN (hBn.mono (by omega)) (by omega)
  refine walk_then hp wT hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_,
    trivial⟩
  · have hd := hm'.dmem_eq hwf hmem0
    have hne : word st.data.dmem (slot m j) ≠ cOf m := by
      have h1 : (Sym.load 1 0 8).eval E = word st.data.dmem (slot m j) := by
        rw [show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl, load_eq (r := 1) rfl sM (by decide),
          BitVec.add_zero]
      exact key_ne h1 hH.r12 hc.1
    refine .done _ (.inr ⟨hpc', by omega, (keep_of hm' hk0 (by simp)).trans hH.rax,
      (keep_of hm' hk0 (by simp)).trans hH.rbx, ?_, ?_, (keep_of hm' hk0 (by simp)).trans hH.r12,
      (keep_of hm' hk0 (by simp)).trans hH.r13, (keep_of hm' hk0 (by simp)).trans hH.r14,
      (keep_of hm' hk0 (by simp)).trans hH.r15, (keep_of hm' hk0 (by simp)).trans hH.rbp,
      (reg_of hm' hsp0).trans (eval_ptr rfl 8),
      ⟨by rw [hd]; exact hH.cf.words, hm'.df.trans hH.cf.df, by rw [hd]; exact hH.cf.kept⟩,
      by rw [hd]; exact hH.fr, fun t ht => ?_⟩)
    · refine (reg_of hm' hcx0).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (reg st.data .rcx) = _
      rw [hH.rcx]
      exact rcx_dec hj
    · refine (reg_of hm' hdx0).trans ?_
      show BinOp.apply .add .W64 (reg st.data .rdx) (BitVec.ofNat 64 24) = _
      rw [hH.rdx]
      exact rdx_inc _ _
    · rcases Nat.lt_or_ge t j with h | h
      · exact hH.miss t h
      · obtain rfl : t = j := by omega
        rw [← hkey]
        exact hne
  · exact .done _ (.inl (found hpre hj hH hm' hc.1 hpc'))

end

end X86.Pilot.AddTerm
