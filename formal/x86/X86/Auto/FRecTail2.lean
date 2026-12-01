module

public import X86.Auto.FRecKey5
public import X86.Auto.LinkCall
public import X86.Auto.ViewLoop

/-!
# `fors_recover`: the tree's end

The root stored in its slot, the counter stepped: the next tree's head, or after the last tree the call to `th` over the
roots.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)
open X86.Code.F.Fors_fors_recover_532f93ae

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **The tree's end**: the next head, or the key's `th`. -/
theorem stepTail (hp : Placed code k) (hpre : PreV hs m)
    (hth : Spec (Labels.label X86.Code.F.Hash_th_f887c0e6.sym) HashTh.Pre HashTh.Post)
    {J : List (BitVec 64 × Nat)} (hJ : J1 (E0 hs m) J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cP (IP hs m) g st) :
    Eventually (stepX) (fun st2 => ∃ J', J1 (E0 hs m) J' ∧
      ((∃ g', At2H k (E0 hs m) 560 (allocO m 560 cW ++ J') cH (InvH hs m) g' st2 ∧
          (g' 18).toNat = (g 18).toNat + 1) ∨
        ∃ g', At2H k (E0 hs m) 560 (allocO m 560 cW ++ J') cK (IK hs m) g' st2)) st := by
  have hb : ((Sym.var 18).eval (cP.envAt k g st.data)).toNat < 24 := hA.p.1
  refine At2H.walkB hp hA hb vP (by walk_ret) ?_
  auto_leaves (fail "no ret")
    (refine leafToHD hA (σ0 := []) (B := cH) (P' := InvH hs m) (by decide +kernel)
       fun st' hm hc => ⟨fun q hq => ?_, ?_, fun hB => ⟨J, hJ, .inl ⟨_, hB, ?_⟩⟩⟩
     · rw [show (cH : Cut2H).hregs = [] from rfl] at hq
       cases hq
     · conds hc []
       have hz := hA.p.1
       have hlt : (g 18).toNat + 1 < 24 := by omega_only [hc, hz]
       exact tailInv hpre hA hm hlt (by auto_ghosts)
     · have hg : edgeG [] cP cH vP.S0 (cP.envAt k g st.data) 18 = g 18 + 1#64 := by auto_ghosts
       have hz := hA.p.1
       rw [hg]
       exact toNat_add_ofNat _ 1 (by omega_only [hz]))
    (intro st1 hl
     obtain ⟨-, hc, -⟩ := id hl
     have hc23 : (g 18).toNat = 23 := by
       conds hc []
       have hz := hA.p.1
       omega_only [hc, hz]
     refine (At2H.callOJ hA hJ (allocWinE hpre) hth (σ0 := []) (res := []) (resM := [])
       (clim := [(0, 0, 8), (1, 0, 16)]) (K := 1088) FRecC.okKey rfl (by show 1088 ≤ stack + 1312; omega)
       (fun st1' hm hk hso hdf hr hK0 hWm hWn hWg => ?_)
       (fun st1' st2 hm hfoot hq => ?_) st1 hl).mono fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', .inr ⟨_, h⟩⟩
     · exact ThS.preV (keyPre hpre hA hm hc23 hr (hdf.trans hpre.df))
     · refine ⟨?_, hq.2.2.2.1, fun q _ h => hq.2.2.2.2.1 q h, hq.2.2.2.2.2, ?_⟩
       · have hout : HashTh.outOf st1'.data = outF m := (keyRegs hpre hA hm).1
         exact hq.2.2.1.mono fun a h => by
           rcases h with h | h
           · refine .inl (At2H.inLimR hA (r := 1) (j := 5) (sz := 16) rfl (clim := [(0, 0, 8), (1, 0, 16)])
               (lo := 0) (hi := 16) (by simp) (by omega) ?_)
             rw [show g 5 = outF m from Fixed.rdi (m0 := E0 hs m) hA.fixed,
               show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, ← hout]
             exact h
           · exact .inr (.inl h)
       · obtain ⟨hV2, hM2⟩ := keyViews hpre hA hm hc23 hq
         exact ⟨keyDg hpre hA hm hc23 hq, hV2, hM2⟩)
    (fail "no trap")

end

end

end X86.Auto.FRec
