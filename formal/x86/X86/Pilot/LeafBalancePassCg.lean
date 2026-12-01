module

public import X86.Pilot.LeafBalanceDispSep

/-!
# `prove_balance`: the pass's task's entry reads what `dispatch`'s entry describes

A task's entry `m1` (`TaskIn famP d1 s e m1`) holds `d1`'s inputs, so `New_call_13`'s closure, environments, views,
trees and `eq` read at `m1` as at `dv d1` (`Cg`, `cgOf`); its range is `s..e`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- **What `New_call_13` reads at `m1` as at `dv d1`**: the closure's and environments' pointers and numbers, the
views' and the trees' words, `eq`'s. -/
structure Cg (m1 d : MachineData) : Prop where
  cl : clP m1 = clP d
  np : nP m1 = nP d
  bp : bP m1 = bP d
  fp : fP m1 = fP d
  ob : outB m1 = outB d
  nt : nT m1 = nT d
  nbl : nBl m1 = nBl d
  vp : viewsP m1 = viewsP d
  gp : gP m1 = gP d
  tp : treesP m1 = treesP d
  chp : chunkP m1 = chunkP d
  spp : spanP m1 = spanP d
  rp : rP m1 = rP d
  epp : eqPP m1 = eqPP d
  chv : chunkV m1 = chunkV d
  sp : span m1 = span d
  es : eqS m1 = eqS d
  vw : ∀ t < 3, ∀ o, o + 8 ≤ 32 → vw m1 t o = vw d t o
  tw : ∀ t < 3, ∀ o, o + 8 ≤ 48 → tw m1 t o = tw d t o
  eqw : eqS d ≠ 0 → ∀ o, o + 8 ≤ 56 → eqW m1 o = eqW d o
  eqb : eqS d ≠ 0 → eqLb m1 = eqLb d
  tag : (m1.dmem.get? (rP m1)) = d.dmem.get? (rP d)
  rv : ∀ e < 8, ∀ h < 2, at8 m1 (rP m1) (32 + 16 * e + 8 * h) = at8 d (rP d) (32 + 16 * e + 8 * h)

section
variable [XHostV]

/-- **`Cg` at a task's entry.** -/
theorem cgOf {d1 m1 : MachineData} {s e : Nat} (hin : DispatchKit.TaskIn famP d1 s e m1) : Cg m1 (dv d1) := by
  have ag : ∀ x ∈ env0 (dv d1), Ag (dv d1).dmem m1.dmem x.1 x.2 := fun x hx q hq =>
    hin.shared q (.inl (.inl ⟨x, hx, hq⟩))
  have W : ∀ x ∈ env0 (dv d1), ∀ o, o + 8 ≤ x.2 → word m1.dmem (at' x.1 o) = word (dv d1).dmem (at' x.1 o) :=
    fun x hx o ho => (ag x hx).word ho
  have hcl : clP m1 = clP (dv d1) := hin.data.trans (dv_rdi d1).symm
  have cw' : ∀ o, o + 8 ≤ 40 → cw m1 o = cw (dv d1) o := fun o ho => by
    unfold cw at8; rw [hcl]; exact W (clP (dv d1), 40) (by simp [env0]) o ho
  have hnp : nP m1 = nP (dv d1) := cw' 8 (by decide)
  have hbp : bP m1 = bP (dv d1) := cw' 16 (by decide)
  have hfp : fP m1 = fP (dv d1) := cw' 24 (by decide)
  have hfw : ∀ o, o + 8 ≤ 16 → at8 m1 (fP m1) o = at8 (dv d1) (fP (dv d1)) o := fun o ho => by
    unfold at8; rw [hfp]; exact W (fP (dv d1), 16) (by simp [env0]) o ho
  have hgp : gP m1 = gP (dv d1) := hfw 8 (by decide)
  have gw' : ∀ o, o + 8 ≤ 40 → gw m1 o = gw (dv d1) o := fun o ho => by
    unfold gw at8; rw [hgp]; exact W (gP (dv d1), 40) (by simp [env0]) o ho
  have hchp : chunkP m1 = chunkP (dv d1) := gw' 8 (by decide)
  have hspp : spanP m1 = spanP (dv d1) := gw' 16 (by decide)
  have hrp : rP m1 = rP (dv d1) := gw' 24 (by decide)
  have hepp : eqPP m1 = eqPP (dv d1) := gw' 32 (by decide)
  have hvp : viewsP m1 = viewsP (dv d1) := hfw 0 (by decide)
  have htp : treesP m1 = treesP (dv d1) := gw' 0 (by decide)
  have hes : eqS m1 = eqS (dv d1) := by
    unfold eqS at8; rw [hepp]; exact W (eqPP (dv d1), 8) (by simp [env0]) 0 (by simp)
  have agE : eqS (dv d1) ≠ 0 → Ag (dv d1).dmem m1.dmem (eqS (dv d1)) 56 := fun hne q hq =>
    hin.shared q (.inl (.inr (.inr (.inr ⟨hne, .inl hq⟩))))
  have agR : Ag (dv d1).dmem m1.dmem (rP (dv d1)) 160 := ag (rP (dv d1), 160) (by simp [env0])
  refine ⟨hcl, hnp, hbp, hfp, cw' 32 (by decide), ?_, ?_, hvp, hgp, htp, hchp, hspp, hrp, hepp, ?_, ?_, hes,
    fun t ht o ho => ?_, fun t ht o ho => ?_, fun hne o ho => ?_, fun hne => ?_, ?_, fun e he h hh => ?_⟩
  · unfold nT at8; rw [hnp]; exact W (nP (dv d1), 8) (by simp [env0]) 0 (by simp)
  · unfold nBl at8; rw [hbp]; exact W (bP (dv d1), 8) (by simp [env0]) 0 (by simp)
  · unfold chunkV at8; rw [hchp]; exact W (chunkP (dv d1), 8) (by simp [env0]) 0 (by simp)
  · unfold span at8; rw [hspp]; exact W (spanP (dv d1), 8) (by simp [env0]) 0 (by simp)
  · unfold NC13Model.vw at8; rw [hvp]; exact W (viewsP (dv d1), 96) (by simp [env0]) _ (by omega)
  · unfold NC13Model.tw at8; rw [htp]; exact W (treesP (dv d1), 144) (by simp [env0]) _ (by omega)
  · unfold eqW at8; rw [hes]; exact (agE hne).word ho
  · unfold eqLb; rw [hes]
    have := agE hne (eqS (dv d1) + BitVec.ofNat 64 48) (StackOpenPs.inR (by decide))
    rw [this]
  · rw [hrp]
    have := agR (rP (dv d1)) (by unfold InRange; simp)
    rw [this]
  · unfold at8; rw [hrp]; exact agR.word (by omega)

end

end

end X86.Pilot.LeafBalanceRound
