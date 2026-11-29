module

public import X86.Pilot.NC15Steps9

/-!
# `combine_rows`' fold block task: a row's end

Past row `i`: the next row's head, or the store of the block's vector (`cstep`).
-/

namespace X86.Pilot.NC15Steps10

open X86.Sym X86.Cfg X86.Code.F.New_call_15 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Pilot.NC15Steps5 X86.Pilot.NC15Steps7 X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel] [Host]

/-- **Past row `i`**: the next row's head, or the store of the block's vector. -/
theorem cstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b i : Nat} {p : BitVec 64}
    (st : MachineState) (hC : C103 k m b i p st) :
    Eventually (step1 Host.exe) (fun st' => I48 k m b (i + 1) p st' ∨ O107 k m b p st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hR := hC.rw
  have hBk := hR.bk
  obtain ⟨hmG, hnG⟩ := mapG hpre hBk.bs.cf.kept
  let E := Env.ofMachine st.data [(G m, 240)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S103 st.data := by
    have h0 : Match E (init [240] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
        16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hBk.rg.r13.trans (eval_ptr rfl 160).symm,
        hBk.rg.r14.trans (eval_ptr rfl 112).symm, hBk.rg.r15.trans (eval_ptr rfl 128).symm,
        hBk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)
  have hi64 : i + 1 < 2 ^ 64 := by have := (hiW m b).isLt; have := hC.i2; unfold hiT at this; omega
  have hcond : ∀ c : Bool,
      (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.load 0 80 8))).eval E = c →
      (c = true ↔ i + 1 ≠ hiT m b) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hc
    rw [← hc, show E.regs .rax = _ from hC.rax, show E.load 0 80 8 = _ from
      (load_eq (r := 0) rfl hmG (by decide)).trans hR.w80, ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'; exact h (by rw [h']; exact (toN _).symm)
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rwa [ofNat_toNat_lt hi64] at this
  ok_split w103_0 with hkp hpt hrg hmem hrr
  have after : ∀ st1 : MachineState, Match E w103.S0 st1.data →
      Rw m b p st1.data ∧ st1.data.dmem = st.data.dmem ∧ st1.data.regs.get64 .rax = BitVec.ofNat 64 (i + 1) := by
    intro st1 hm1
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
    refine ⟨rw_eqd hR hd hm1.df (rg_of hm1 rfl hpt) (hm1.regs .rsi _ (kp_of hkp (by simp)))
      (hm1.regs .rdi _ (kp_of hkp (by simp))), hd, ?_⟩
    rw [hm1.regs .rax _ (regs_of hrg (s := .bin .add .W64 (.reg .rax) (.lit 1)) (by simp))]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
    rw [hC.rax, add_eq, ← BitVec.ofNat_add]
  refine walk_then hp w103 hwf (by walk_ret) hC.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hne := (hcond _ hc.1).mp rfl
    obtain ⟨hR1, hd, hax⟩ := after st1 hm1
    exact ⟨hpc1, hR1, by have := hC.i1; omega, by have := hC.i2; omega, hax, hd ▸ hC.vals⟩
  · have he : i + 1 = hiT m b := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hR1, hd, -⟩ := after st1 hm1
    refine ⟨hpc1, hR1.bk, ?_⟩
    rw [← he, hd]
    exact hC.vals

end

end X86.Pilot.NC15Steps10
