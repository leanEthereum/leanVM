module

public import X86.Auto.ApMInv
public meta import X86.Auto.ApMInv
public meta import X86.Sym

/-!
# `apply_map`: the entry
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Ring_switch_apply_map_4f483979
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

theorem halF (hpre : PreV m) : (rspOf m - BitVec.ofNat 64 280).toNat % 2 ^ 4 = 0 := by
  have hn := nwW hpre
  have h := hpre.sp
  have h2 := hpre.al
  unfold NoWrap at hn
  rw [toNat_below (by omega_only [h])]
  omega_only [h2, h]

theorem entryA (hpre : PreV m) : At2H k m 280 [] cE (fun _ _ => True) (entryG m 280 []) ⟨m, Host.addrOf k⟩ := by
  have hS : Sep m.dmem (entryCells m 280 [] ++ [(chA m, 256)]) [(T, 16)] :=
    Sep.roHead (own := entryCells m 280 []) hpre.sep (fun y hy => by
      rw [List.mem_singleton] at hy
      rw [hy]
      exact Or.inr (Or.inr hpre.tC))
  refine At2H.entryH (rest := []) (ro := [(T, 16)]) (H := [(chA m, 256)]) (hs := heapE) hS (by simp) ?_
    (by simp) (by simp)
  show [((Sym.var 3).eval _, ((Sym.lit 256).eval _).toNat)] = _
  rw [ev_var, vars_envAt]
  rfl

end

end

end X86.Auto.ApM
