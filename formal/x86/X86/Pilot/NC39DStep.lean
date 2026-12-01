module

public import X86.Pilot.NC39DMatch
public import X86.Pilot.NC39DCall
public import X86.Pilot.NC39DTerm
public import X86.Pilot.NC39Iface
import all X86.Pilot.NC39DWalks

/-!
# `eq_sums`' fold block task: a column's turn (`T135Ok`)

`w135`'s leaves: back to the test past a column ending at or before `z0` (`skipLeaf`), the bounds check's `ud2`
refuted (`h < h1 ≤ hi.len()`), `field::mul` with no terms (`callLeaf`), the first term (`termLeaf`).
-/

namespace X86.Pilot.NC39DStep

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model
open X86.Pilot.NC39DKit X86.Pilot.NC39DKeep X86.Pilot.NC39DEnv X86.Pilot.NC39DMatch X86.Pilot.NC39DWalks
open X86.Pilot.NC39DLeaf X86.Pilot.NC39DLeaves X86.Pilot.NC39DTerm X86.Pilot.NC39DCall

@[expose] public section

variable [AllocModel] [XHostV]

theorem t135Ok {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post) :
    NC39Iface.T135Ok k := by
  intro m hpre b i h t p st hT
  have hc := hT.tc.hc
  have hK := hc.rw.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hK.lt
  have ht : t < colL m := Nat.lt_of_lt_of_le hT.t2 (Nat.min_le_left _ _)
  have hh : h < hiL m := Nat.lt_of_lt_of_le hc.hlt (h1_le m i)
  let E := Env.ofMachine st.data (R135 m t h) (fun _ => 0) (Host.addrOf (k + 244)).toBitVec
  have hwf : E.WF := env135 hpre hK.bs.cf.kept ht hh _
  have hm : Match E S135 st.data := m135 hpre hT _
  walk_open hp w135 hwf hT.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact .done _ ⟨.inl (skipLeaf hpre hT hm1 w135_0 hc1.1 hpc1), fun q _ => by rw [skip_dmem hpre hT hm1 w135_0]⟩
  · exfalso
    obtain ⟨-, -, -, -, -, -, l316, -, -⟩ := ld135 hpre hb hK.bs ht hh (Host.addrOf (k + 244)).toBitVec
    have hc : (SBool.not (.cmp .ult .W64 (.reg .rbp) (.load 3 16 8))).eval E = true := hc1.1
    rw [bnd_eval hT.tc.rbp l316] at hc
    have := of_decide_eq_true hc
    rw [lt64 (Nat.lt_trans hh (hiLW m).isLt)] at this
    exact absurd hh (Nat.not_lt.mpr this)
  · exact Eventually.mono (callLeaf hmul hpre hT hm1 w135_2 hc1.2.1 hc1.2.2.1 hpc1) fun _ ⟨hA, hl⟩ =>
      ⟨.inr (.inr hA), NC39Iface.Lv.all hl⟩
  · exact .done _ ⟨.inr (.inl (termLeaf hpre hT hm1 w135_3 hc1.1 hc1.2.1 hpc1)),
      NC39Iface.Lv.all (term_live hpre hT hm1 w135_3)⟩

end

end X86.Pilot.NC39DStep
