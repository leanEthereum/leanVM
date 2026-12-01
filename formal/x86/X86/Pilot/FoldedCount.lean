module

public import X86.Sym.Div
public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Count_d1f9d08a
public meta import X86.Code.F.Count_d1f9d08a
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# Pilot: `whir_lanes::Folded::count`, a division

`Folded::count(&self) = self.coefs.len() / self.stride` (`crates/stable_prover/pcs/src/whir_lanes.rs`): LTO passes
the length in RDI and the stride in RSI; a zero stride traps. The walk stops at the `DIV` (`div_ok` takes the machine
past it).
-/

namespace X86.Pilot.FoldedCount

open X86.Sym X86.Code.F.Count_d1f9d08a

@[expose] public section

def SB : SState := init [8] [(.rsp, .ptr 0 0)]

sym_walk wA := run code jumps [5] 0 SB
sym_walk wB := run code jumps [] 6 ((divState .W64 .rsi (leafState (run code jumps [5] 0 SB) 1 SB)).getD SB)

theorem wA_ok : (wA.S1.reg .rax == some (.reg .rdi) && wA.S1.reg .rsi == some (.reg .rsi) &&
    wA.S1.getR (.low .rdx .W64) == some (.lit 0) && wA.S1.reg .rsp == some (.ptr 0 0) && csOk wA.S1 &&
    wA.S1.mem == []) = true := by decide +kernel
theorem wA_d : (divState .W64 .rsi wA.S1).isSome = true := by decide +kernel
theorem lA1 : leafState (run code jumps [5] 0 SB) 1 SB = wA.S1 := by rw [wA]; rfl
theorem wB_ok : (wB.S0.reg .rax == some (.bin .udiv .W64 (.reg .rdi) (.reg .rsi)) && wB.S0.reg .rsp == some (.ptr 0 8) &&
    csOk wB.S0 && wB.S0.mem == []) = true := by decide +kernel

section
variable [XHostV]

/-- The precondition: a nonzero stride (the Rust panics otherwise); the return address data memory. -/
structure Pre (m : MachineData) : Prop where
  stride : m.regs.get64 .rsi ≠ 0
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8

/-- The postcondition: the count; memory and the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = m.regs.get64 .rdi / m.regs.get64 .rsi ∧ m'.dmem = m.dmem ∧ Saved m m'

theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  let E := Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (by simp [E])
  have hm : Match E SB m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hax, hsi⟩, hdx⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st ⟨_, hc, _⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    trivial⟩
  · exfalso
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (m.regs.get64 .rsi) (m.regs.get64 .rsi))
      (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h1
    exact hpre.stride h1
  · obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wA_d
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W64 .rsi :: code.drop 6).IsInfixAt Host.prog (k + 5) :=
      List.IsInfixAt.trans (show (divD .W64 .rsi :: code.drop 6).IsInfixAt code 5 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have hsi1 : d1.regs.get64 .rsi = m.regs.get64 .rsi := hm1.regs .rsi _ hsi
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR hdx]
      rfl
    · rw [get_low, hsi1, low_W64]
      intro h
      exact hpre.stride (BitVec.eq_of_toNat_eq (h.trans rfl))
    have hst : (divState .W64 .rsi (leafState (run code jumps [5] 0 SB) 1 SB)).getD SB = S' := by
      rw [lA1, hS']
      rfl
    have hok := wB_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hax2, hsp2⟩, hcs2⟩, hmem2⟩ := hok
    refine walk_then hp wB hwf (by walk_ret) hpc2 (hst ▸ hm2) ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
    have hd : st3.data.dmem = m.dmem := Match.dmem_eq hm3 hwf hmem2
    obtain ⟨hpcR, hspR⟩ := hm3.ret_frame (r := 0) (sz := 8) rfl hpre.kMap (by decide) rfl hsp2 hpc3
    refine ⟨hpcR, hspR, ?_, hd, fun r hr => hm3.calleeSaved hcs2 r hr, hd ▸ Kept.refl _, hm3.df⟩
    rw [hm3.regs .rax _ hax2]
    show BinOp.apply .udiv .W64 (m.regs.get64 .rdi) (m.regs.get64 .rsi) = _
    simp only [BinOp.apply, low_W64, ext_W64]

end

end

end X86.Pilot.FoldedCount
