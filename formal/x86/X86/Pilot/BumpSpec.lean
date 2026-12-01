module

public import X86.Pilot.BumpTail2

/-!
# Pilot: `cpu::execute::Mem::bump_access_counts`

`bump_access_counts(&mut self, cells, out)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): `entry`
(`w0`), then each turn `turnA` (`w13` and `at`) and `turnB` (`w18`: the count to the output slot, the count and
`counts` bumped, back to the loop head or the return). `spec`: `BumpSpec` given `at`'s contract.
-/

namespace X86.Pilot.Bump

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall X86.Pilot.PutStore X86.Pilot.Put X86.Pilot.ExecScalarsMemSpec
  X86.Pilot.ExecScalarsCuts X86.Code.F.Bump_access_counts_e4dfe3e1

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData}

/-- The return with `BumpPost`. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ BumpPost m st.data

omit [AllocModel] [XHostV] in
theorem f72 (m : MachineData) : F m + BitVec.ofNat 64 72 = rspOf m + 8#64 := by
  unfold F
  rw [show BitVec.ofNat 64 72 = BitVec.ofNat 64 64 + 8#64 from rfl, ← BitVec.add_assoc, below_add]

theorem turnB {k : Nat} (hp' : Placed code k) (hpre : BumpPre m) {i : Nat} {st : MachineState} (hA : A18 k m i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Inv k m (i + 1) st') st := by
  have hp := P.of hpre
  have hwf := env18 hpre hA
  have hm := match18 hA
  have hi := hA.lt
  have hn32 := hp.n32
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (nOf m) := by
    rw [hA.r14, nOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrbp := hA.rbp
  ok_split w18_ok with hk0 hsp0 h130 hw0 hpop hsp1 hw1
  walk_open hp' w18 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have M := post18 hpre hA hm1 hw0
    have hlt : i + 1 < nOf m := by leaf_only hc1 [E18, hr14, hrbp] [hi, hn32]
    refine .done _ (.inr ⟨hpc1, hlt, by reg_fast [E18] [], (reg_all hm1 hk0 (by simp)).trans hA.r12,
      (reg_of hm1 h130).trans hA.rbp, (reg_all hm1 hk0 (by simp)).trans hA.r14,
      (reg_all hm1 hk0 (by simp)).trans hA.r15, (reg_all hm1 hk0 (by simp)).trans hA.rbx, M.words, M.df, M.eff,
      M.inv, M.hdr, M.dec, M.out⟩)
  · have M := post18 hpre hA hm1 hw1
    have heq : i + 1 = nOf m := by leaf_only hc1 [E18, hr14, hrbp] [hi, hn32]
    have hFm : Mapped st.data.dmem (F m) 72 := hwf.mapped 0 _ _ rfl
    have hW := hA.words
    have hn : (cellsOf m).take (i + 1) = cellsOf m := by
      rw [heq]; exact List.take_of_length_le (by simp [cellsOf, u32s, nOf])
    have hr : mdl m (i + 1) = MemW.bump (cellsOf m) (memOf m.dmem (reg m .rdi)) := by unfold mdl; rw [hn]; rfl
    refine .done _ (.inl ⟨exit_ret (r := 0) (o := 64) rfl hFm (by decide) (hW (64, word m.dmem (rspOf m))
      (by simp [ws])) hpc1, exit_rsp hm1 (r := 0) rfl hsp1 (f72 m), ?_, ?_, ?_, M.df⟩)
    · have h := M.eff.mem M.inv (X' := fun q => Win m q ∨ InRange (reg m .rcx) (4 * (reg m .rdx).toNat) q)
        fun q h => .inr (.inr (.inl h))
      rw [M.dec, hr] at h
      exact h
    · show u32s st1.data.dmem (oOf m) (nOf m) = _
      rw [← heq, ← hr]
      exact M.out
    · refine exit_saved hm1 (r := 0) rfl hFm hpop (fun p hp => ?_) fun q hq hnq => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, hW (16, reg m .rbx) (by simp [ws])⟩
        · exact ⟨by decide, hW (24, reg m .r12) (by simp [ws])⟩
        · exact ⟨by decide, hW (32, reg m .r13) (by simp [ws])⟩
        · exact ⟨by decide, hW (40, reg m .r14) (by simp [ws])⟩
        · exact ⟨by decide, hW (48, reg m .r15) (by simp [ws])⟩
        · exact ⟨by decide, hW (56, reg m .rbp) (by simp [ws])⟩
      · have h := calleeSaved_mem hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hnq

/-- **`Mem::bump_access_counts`' contract**, given `at`'s. -/
theorem spec {k : Nat} (hp' : Placed code k) (hat : Spec (Labels.label atL) ExecAt.Pre ExecAt.Post) :
    Spec (Host.addrOf k) BumpPre BumpPost := by
  intro m hpre
  refine (entry hp' hpre).bind fun st0 h0 => ?_
  refine Sym.loop (Q := Ret m) (fun n st => ∃ i, n = nOf m - i ∧ Inv k m i st) (fun n st ⟨i, hn, hI⟩ => ?_)
    ⟨0, rfl, h0⟩
  refine (turnA hp' hat hpre hI).bind fun st1 hA => (turnB hp' hpre hA).mono fun st2 h => ?_
  rcases h with h | h
  · exact .inl h
  · exact .inr ⟨nOf m - (i + 1), by have := hI.lt; omega, i + 1, rfl, h⟩

end

end X86.Pilot.Bump
