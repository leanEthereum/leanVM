module

public import X86.Auto.FRecPf1
public import X86.Auto.CallV
public meta import X86.Auto.FRecCuts
public meta import X86.Sym

/-!
# `fors_recover`: `path_fold`'s precondition at the call, by `call_v`
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.FRecC (cL vL)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **`path_fold`'s precondition at the call**, the hints holding the first `c` trees' pushes. -/
theorem pfPreV (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    (hm : Match (cL.envAt k g st.data) vL.S0 st1.data)
    (hr : rspOf st1.data = rspOf (E0 hs m) - BitVec.ofNat 64 560) (hdf : st1.data.df = false) :
    PfF.PreV (hintsC hs m (g 18).toNat) st1.data := by
  have hI := pfIL1 hpre hA hm
  call_v hA hm regs [.rdi, .rsi, .r8, .r9, .rcx] words [32, 40, 48] using hI.1.2.1.sep
    [PfF.own, PfF.ro, own, ro, W, X86.Auto.V.fb, FRF, PfF.FR, PfF.curOf, PfF.outOf, PfF.hOf, PfF.envOf, PfF.pathOf,
      PfF.pkP, PfF.idxP, PfF.cP, hr, show rspOf (E0 hs m) = rspOf m from rfl, ← X86.Sym.add_ofNat_add,
      Fixed.rsi hA.fixed, Fixed.r8 hA.fixed, Fixed.r9 hA.fixed, show (E0 hs m).regs = m.regs from rfl,
      show m.regs.get64 .rsi = pkF m from rfl, show m.regs.get64 .r8 = opF m from rfl,
      show m.regs.get64 .r9 = hF m from rfl] facts [hpre.sp, hpre.opLt, hI.1.1, hpre.al]
    with [hI.1.2.1.hat, hpre.pkLt, hpre.nmLt]
  case sp =>
    have h1 := hpre.sp
    simp only [FRF] at h1
    simp only [PfF.FR, hr, show rspOf (E0 hs m) = rspOf m from rfl]
    bv_lin [h1]
  case al =>
    have h1 := hpre.sp
    simp only [FRF] at h1
    simp only [hr, show rspOf (E0 hs m) = rspOf m from rfl]
    bv_lin [h1, hpre.al]
  case nm =>
    have hn := hpre.hv.sep.nw (PfF.nmA, 13) (by simp [ro, PfF.ro])
    rw [← hpre.nm]
    exact List.map_congr_left fun i hi => congrArg (fun x => x.getD 0) (hI.1.2.2.2.2.2.2 (PfF.nmA, 13)
      (by simp [ro, PfF.ro]) _ (DispatchKit.inRange_self hn (List.mem_range.mp hi)))
  case rcAt =>
    have hn := hpre.hv.sep.nw (KeccakF.tbl KeccakF.rcL, 192) (by simp [ro, PfF.ro])
    exact fun i hi => (hI.1.2.2.2.2.2.2 (KeccakF.tbl KeccakF.rcL, 192) (by simp [ro, PfF.ro]) _
      (DispatchKit.inRange_self hn (by have := KeccakF.rcBytes_length; omega))).trans (hpre.rcAt i hi)
  case fit =>
    have := fit_hintsC hpre.fit m (g 18).toNat (by have := hI.1.1; omega)
    rw [show 240 - 10 * (g 18).toNat = 10 + (240 - 10 * ((g 18).toNat + 1)) by have := hI.1.1; omega] at this
    exact ⟨by have := this.1; omega, fun s hs' => by have := this.2 s hs'; omega⟩

end

end

end X86.Auto.FRec
