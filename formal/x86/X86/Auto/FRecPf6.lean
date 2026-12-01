module

public import X86.Auto.FRecPf3
public import X86.Auto.FRecPfV

/-!
# `fors_recover`: the call to `path_fold`, its arguments as the model's

`PfF.rootOf` and `PfF.hintsOf` at the call are tree `c`'s `rootF` and `hintsC`'s next step: the seed's bytes, `idx`,
`c`, `s`, the path's entries and the leaf's block read at the call's state are the model's.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfF (adrsF nmA spNodes hintsF foldF)
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)

@[expose] public section

theorem foldF_congr {pk : List UInt8} {idx c s : Nat} {sib sib' : Nat → Dg} {leaf : Dg}
    (h : ∀ z, z < 10 → sib z = sib' z) : ∀ n ≤ 10, foldF pk idx c s sib leaf n = foldF pk idx c s sib' leaf n
  | 0, _ => rfl
  | n + 1, hn => by
    unfold foldF
    rw [foldF_congr h n (by omega), h n (by omega)]

theorem hintsF_congr {hs : List Strm} {pk : List UInt8} {idx c s : Nat} {sib sib' : Nat → Dg} {leaf : Dg}
    (h : ∀ z, z < 10 → sib z = sib' z) :
    ∀ n ≤ 10, hintsF hs pk idx c s sib leaf n = hintsF hs pk idx c s sib' leaf n
  | 0, _ => rfl
  | n + 1, hn => by
    unfold hintsF
    rw [hintsF_congr h n (by omega), foldF_congr h n (by omega), h n (by omega)]

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **`path_fold`'s inputs at the call are the model's**. -/
theorem pfEqs (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    (hm : Match (cL.envAt k g st.data) vL.S0 st1.data) :
    PfF.pkB st1.data = pkB m ∧ PfF.idxOf st1.data = idxF m ∧ PfF.cOf st1.data = (g 18).toNat ∧
      PfF.sOf st1.data = sF m (g 18).toNat ∧ (∀ i, i < 10 → PfF.sibOf st1.data i = sibF m (g 18).toNat i) ∧
      PfF.leafOf st1.data = leafF m (g 18).toNat := by
  have hI := pfIL1 hpre hA hm
  obtain ⟨hdi, hsi, hdx, hr8, hr9, hcx⟩ := pfRegs hpre hA hm
  obtain ⟨hw0, hw1, hw2⟩ := pfWords hpre hA hm
  have hz : (g 18).toNat < 24 := hI.1.1
  have hK := hI.1.2.2.2.2.2
  have hf17 : g 17 = rspOf m - BitVec.ofNat 64 560 := Fixed.frame (m0 := E0 hs m) hA.fixed
  have hpk : PfF.pkP st1.data = pkF m := by
    unfold PfF.pkP
    rw [show PfF.envOf st1.data = rspOf m - BitVec.ofNat 64 528 from hr9]
    exact hw0
  have k16 := frameSame hA rfl hm (lo := 16) (hi := 24) (by omega) (by decide +kernel)
  have k88 := frameSame hA rfl hm (lo := 88) (hi := 96) (by omega) (by decide +kernel)
  have w16 := At2H.knownW hA (w := ⟨0, 16, 8, .var 3⟩) (by decide +kernel) rfl rfl
  have w88 := At2H.knownW hA (w := ⟨0, 88, 8, .var 18⟩) (by decide +kernel) rfl rfl
  have a16 : rspOf m - BitVec.ofNat 64 544 = g 17 + BitVec.ofNat 64 16 := by
    rw [hf17, fr_add hpre (o := 16) (x := 544) (by omega)]
  have a88 : rspOf m - BitVec.ofNat 64 472 = g 17 + BitVec.ofNat 64 88 := by
    rw [hf17, fr_add hpre (o := 88) (x := 472) (by omega)]
  have e16 : word st1.data.dmem (rspOf m - BitVec.ofNat 64 544) = g 3 := by
    rw [a16]
    exact (SameOn.w8 k16).trans w16
  have e88 : word st1.data.dmem (rspOf m - BitVec.ofNat 64 472) = g 18 := by
    rw [a88]
    exact (SameOn.w8 k88).trans w88
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold PfF.pkB pkB
    rw [hpk]
    refine List.map_congr_left fun i hi => ?_
    exact congrArg (fun x => x.getD 0)
      (hK.1 3 (pkF m, 16) rfl (by decide) _ (in_off _ (List.mem_range.mp hi)))
  · unfold PfF.idxOf idxF
    rw [show PfF.idxP st1.data = rspOf m - BitVec.ofNat 64 544 by
      unfold PfF.idxP; rw [show PfF.envOf st1.data = rspOf m - BitVec.ofNat 64 528 from hr9]; exact hw1, e16,
      Fixed.rdx (m0 := E0 hs m) hA.fixed]
    rfl
  · unfold PfF.cOf
    rw [show PfF.cP st1.data = rspOf m - BitVec.ofNat 64 472 by
      unfold PfF.cP; rw [show PfF.envOf st1.data = rspOf m - BitVec.ofNat 64 528 from hr9]; exact hw2, e88]
  · unfold PfF.sOf
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [show st1.data.regs.get64 .rdx = BitVec.ofNat 64 (sF m (g 18).toNat) from hdx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold sF; exact (word _ _).isLt)
  · intro i hi
    unfold PfF.sibOf sibF
    rw [show PfF.pathOf st1.data = opF m + BitVec.ofNat 64 (176 * (g 18).toNat) from hcx]
    rw [show opF m + BitVec.ofNat 64 (176 * (g 18).toNat) + BitVec.ofNat 64 (16 * i) =
      opF m + BitVec.ofNat 64 (176 * (g 18).toNat + 16 * i) from (X86.Sym.add_ofNat_add _ _ _).symm]
    have hon := hpre.hv.sep.nw (opF m, 4224) (by simp [own])
    have hw : Wi (opF m + BitVec.ofNat 64 (176 * (g 18).toNat + 16 * i), 16) (opF m, 4224) :=
      wi_off hon (by omega) (by omega)
    exact PfF.dgAt_keep ((hK.1 5 (opF m, 4224) rfl (by decide)).sub hw hon) (nowrap_within hw hon)
  · unfold PfF.leafOf
    show dgAt st1.data.dmem (st1.data.regs.get64 .rsi) = _
    rw [show st1.data.regs.get64 .rsi = curA m from hsi]
    exact hI.2.1

end

end

end X86.Auto.FRec
