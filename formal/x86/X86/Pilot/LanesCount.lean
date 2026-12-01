module

public import X86.Pilot.FoldedCount
public import X86.Code.F.Count_549ee9b3
public meta import X86.Code.F.Count_549ee9b3
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# Pilot: `whir_lanes::Lanes::count`, an enum's two arms

`Lanes::count` (`crates/stable_prover/pcs/src/whir_lanes.rs`): `Stack { words, len }` divides inline, `Folded` jumps to
`Folded::count` with its length and stride. Layout: a capacity of `-1` (a niche of `Folded`'s `Vec`) tags `Stack`,
whose words' length is at 24; `Folded`'s length is at 16; the divisor at 32 in both.
-/

namespace X86.Pilot.LanesCount

open X86.Sym X86.Code.F.Count_549ee9b3

@[expose] public section

def foldedL : Label := "_RNvMNtCs7AEUeLLfiuW_10stable_pcs10whir_lanesNtB2_6Folded5count"

def SB : SState := init [8, 40] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]

sym_walk wA := run code jumps [13] 0 SB
sym_walk wB := run code jumps [] 14 ((divState .W64 .rcx (leafState (run code jumps [13] 0 SB) 1 SB)).getD SB)

theorem wA_ok : (wA.S1.reg .rax == some (.load 1 24 8) && wA.S1.reg .rcx == some (.load 1 32 8) &&
    wA.S1.getR (.low .rdx .W64) == some (.lit 0) && wA.S2.reg .rdi == some (.load 1 16 8) &&
    wA.S2.reg .rsi == some (.load 1 32 8) && wA.S2.reg .rsp == some (.ptr 0 0) && csOk wA.S2 && wA.S2.mem == []) =
    true := by decide +kernel
theorem wA_d : (divState .W64 .rcx wA.S1).isSome = true := by decide +kernel
theorem lA1 : leafState (run code jumps [13] 0 SB) 1 SB = wA.S1 := by rw [wA]; rfl
theorem wB_ok : (wB.S0.reg .rax == some (.bin .udiv .W64 (.load 1 24 8) (.load 1 32 8)) &&
    wB.S0.reg .rsp == some (.ptr 0 8) && csOk wB.S0 && wB.S0.mem == []) = true := by decide +kernel

theorem niche_eq : BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 := by decide

section
variable [XHostV]

/-- `self`, RDI. -/
def selfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi

/-- The word at `o` in `self`. -/
def wOf (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 o)

/-- The precondition: `self`'s 40 bytes and the return address data memory, apart, not wrapping; a nonzero divisor
(the Rust panics otherwise). -/
structure Pre (m : MachineData) : Prop where
  sMap : Mapped m.dmem (selfOf m) 40
  sNw : NoWrap (selfOf m) 40
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  ks : Apart (rspOf m) 8 (selfOf m) 40
  div : wOf m 32 ≠ 0

/-- The postcondition: the arm's length over the divisor; memory and the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = (if wOf m 0 = BitVec.allOnes 64 then wOf m 24 else wOf m 16) / wOf m 32 ∧
    m'.dmem = m.dmem ∧ Saved m m'

theorem spec {k : Nat} (hp : Placed code k) (hfc : Spec (Labels.label foldedL) FoldedCount.Pre FoldedCount.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  let E := Env.ofMachine m [(rspOf m, 8), (selfOf m, 40)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.sMap, hpre.sNw⟩, trivial⟩ (by simp [E, hpre.ks])
  have hm : Match E SB m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hw : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval E = wOf m o := fun o ho => load_eq (r := 1) rfl hpre.sMap ho
  have hrsp : (Sym.ptr 0 0).eval E = rspOf m := (eval_ptr rfl 0).trans (BitVec.add_zero _)
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hax, hcx⟩, hdx⟩, hdi⟩, hsi⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st ⟨_, hc, _⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 1 32 8).eval E) ((Sym.load 1 32 8).eval E))
      (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq, hw 32 (by omega)] at h1
    exact hpre.div h1
  · have h0 : CmpOp.apply .eq .W64 ((Sym.load 1 0 8).eval E) (BitVec.ofNat 64 18446744073709551615) = true :=
      hc1.2.1
    simp only [CmpOp.apply, low_W64, beq_iff_eq, hw 0 (by omega), niche_eq] at h0
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wA_d
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W64 .rcx :: code.drop 14).IsInfixAt Host.prog (k + 13) :=
      List.IsInfixAt.trans (show (divD .W64 .rcx :: code.drop 14).IsInfixAt code 13 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have hcx1 : d1.regs.get64 .rcx = wOf m 32 := (hm1.regs .rcx _ hcx).trans (hw 32 (by omega))
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR hdx]
      rfl
    · rw [get_low, hcx1, low_W64]
      intro h
      exact hpre.div (BitVec.eq_of_toNat_eq (h.trans rfl))
    have hst : (divState .W64 .rcx (leafState (run code jumps [13] 0 SB) 1 SB)).getD SB = S' := by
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
    show BinOp.apply .udiv .W64 ((Sym.load 1 24 8).eval E) ((Sym.load 1 32 8).eval E) = _
    simp only [BinOp.apply, low_W64, ext_W64, hw 24 (by omega), hw 32 (by omega), h0, ↓reduceIte]
  · have h0 : CmpOp.apply .eq .W64 ((Sym.load 1 0 8).eval E) (BitVec.ofNat 64 18446744073709551615) = false :=
      hc1.1
    simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne, hw 0 (by omega), niche_eq] at h0
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hd : d1.dmem = m.dmem := Match.dmem_eq hm1 hwf hmem
    have hsp1 : rspOf d1 = rspOf m := (hm1.regs .rsp _ hsp).trans hrsp
    have hsi1 : d1.regs.get64 .rsi = wOf m 32 := (hm1.regs .rsi _ hsi).trans (hw 32 (by omega))
    have hdi1 : d1.regs.get64 .rdi = wOf m 16 := (hm1.regs .rdi _ hdi).trans (hw 16 (by omega))
    have hret : retOf d1 = retOf m := by simp only [retOf, hd, hsp1]
    refine Eventually.bind (hfc d1 ⟨hsi1 ▸ hpre.div, hd ▸ hsp1 ▸ hpre.kMap, hsp1 ▸ hpre.kNw⟩)
      fun st2 ⟨hpc2, hsp2, hax2, hd2, hcs2, hk2, hdf2⟩ => .done _ ?_
    refine ⟨hpc2.trans hret, hsp2.trans (by rw [hsp1]), ?_, hd2.trans hd, fun r hr => ?_, hd ▸ hk2, hdf2.trans hm1.df⟩
    · rw [hax2, hdi1, hsi1]
      simp only [h0, ↓reduceIte]
    · rw [hcs2 r hr]
      exact hm1.calleeSaved hcs r hr

end

end

end X86.Pilot.LanesCount
