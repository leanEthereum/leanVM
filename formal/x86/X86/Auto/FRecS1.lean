module

public import X86.Auto.FRecFr
public import X86.Auto.RulesHD
public meta import X86.Auto.FRecCuts
public meta import X86.Sym

/-!
# `fors_recover`: from the head to the leaf's carve

The head's walk to the stop before the leaf's load (the loop's counter bounded), then the leaf's word carved from
the leaves' heap range: element region 19 at `leaves + 8 c`, the stop's invariant the head's.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt)
open X86.Auto.PfF (dmem_eq)
open X86.Auto.FRecC (cE cH cS cC vH)
open X86.Code.F.Fors_fors_recover_532f93ae

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **The walk to the stop** before the leaf's load. -/
theorem toS (hp : Placed code k) (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st :
  MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cH (InvH hs m) g st) :
    Eventually (stepX) (fun st2 => ∃ g', At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cS (InvH hs m) g' st2 ∧
      g' 18 = g 18) st := by
  have hb : ((Sym.var 18).eval (cH.envAt k g st.data)).toNat < 24 := hA.p.1
  refine At2H.walkB hp hA hb vH (by walk_ret) ?_
  auto_leaves (fail "no ret")
    (refine leafToHD hA (σ0 := []) (B := cS) (P' := InvH hs m) (by decide +kernel)
       fun st' hm hc => ⟨fun q hq => ?_, ?_, fun hB => ⟨_, hB, by auto_ghosts⟩⟩
     · rw [show (cS : Cut2H).hregs = [] from rfl] at hq
       cases hq
     · have h14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14 :=
         hm.regs .r14 (.reg .r14) (by decide +kernel)
       have hrs := rootsSame hA rfl hm (by decide +kernel)
       rw [rootA_eq hA.fixed.base (rfl : rspOf (E0 hs m) = rspOf m)] at hrs
       have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
       have hI := InvH.step hpre hA.p (d' := st'.data) hfr (hm.kept hA.wf) hrs h14
       unfold InvH at hI ⊢
       auto_ghosts
       exact hI)
    (fail "no call")

/-- **The leaf's word carved**: its element region 19 is the leaves' word `c`. -/
def IC (hs : List Strm) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvH hs m g d ∧ g 19 = lvF m + BitVec.ofNat 64 (8 * (g 18).toNat)

/-- The leaf's carve. -/
theorem carveL {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cS (InvH hs m) g st) :
    ∃ g', At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cC (IC hs m) g' st ∧ g' 18 = g 18 := by
  have hy : (cS.H k g st.data)[0]? = some (g 2, 192) := rfl
  have h2 : g 2 = lvF m := Fixed.rcx (m0 := E0 hs m) hA.fixed
  have hz : (g 18).toNat < 24 := hA.p.1
  have hn := hA.p.2.1.sep.nw (lvF m, 192) (by simp [own])
  refine ⟨_, At2H.carveH hA 19 8 0 FRecC.elemX FRecC.okC hy ?_ ?_, ?_⟩
  · unfold Within
    auto_ghosts
    rw [h2]
    unfold NoWrap at hn
    bv_omega
  · have hp := hA.p
    unfold IC
    auto_ghosts
    refine ⟨hp, ?_⟩
    rw [h2]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  · auto_ghosts

end

end

end X86.Auto.FRec
