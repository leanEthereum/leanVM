module

public import X86.Auto.FRecPf1

/-!
# `fors_recover`: the call to `path_fold`, its arguments and precondition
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

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **`path_fold`'s arguments at the call**. -/
theorem pfRegs {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hpre : PreV hs m) (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    (hm : Match (cL.envAt k g st.data) vL.S0 st1.data) :
    reg st1.data .rdi = rspOf m - BitVec.ofNat 64 464 ∧ reg st1.data .rsi = rspOf m - BitVec.ofNat 64 448 ∧
      reg st1.data .rdx = BitVec.ofNat 64 (sF m (g 18).toNat) ∧ reg st1.data .r8 = hF m ∧
      reg st1.data .r9 = rspOf m - BitVec.ofNat 64 528 ∧
      reg st1.data .rcx = opF m + BitVec.ofNat 64 (176 * (g 18).toNat) := by
  have hf17 : g 17 = rspOf m - BitVec.ofNat 64 560 := Fixed.frame (m0 := E0 hs m) hA.fixed
  have h20 := hA.p.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [At2H.argP hm (r := 0) (j := 17) (sz := 568) rfl .rdi 96 (by decide +kernel), hf17,
      fr_add hpre (o := 96) (x := 464) (by omega)]
  · rw [At2H.argP hm (r := 0) (j := 17) (sz := 568) rfl .rsi 112 (by decide +kernel), hf17,
      fr_add hpre (o := 112) (x := 448) (by omega)]
  · rw [At2H.argV hm .rdx 20 (by decide +kernel), h20]
  · exact (At2H.argV hm .r8 9 (by decide +kernel)).trans (Fixed.r9 (m0 := E0 hs m) hA.fixed)
  · rw [At2H.argP hm (r := 0) (j := 17) (sz := 568) rfl .r9 32 (by decide +kernel), hf17,
      fr_add hpre (o := 32) (x := 528) (by omega)]
  · have h := hm.regs .rcx (.bin .add .W64 (.var 8) (.bin .mul .W64 (.var 18) (.lit 176))) (by decide +kernel)
    rw [reg, h]
    simp only [ev_bin, ev_var, ev_lit, vars_envAt, ap_add, ap_mul]
    rw [Fixed.r8 (m0 := E0 hs m) hA.fixed, mul_ofNat176 (g 18)]
    rfl

/-- **The closure's words at the call**: the seed, `&idx`, `&c`. -/
theorem pfWords {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hpre : PreV hs m) (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    (hm : Match (cL.envAt k g st.data) vL.S0 st1.data) :
    word st1.data.dmem (rspOf m - BitVec.ofNat 64 528) = pkF m ∧
      word st1.data.dmem (rspOf m - BitVec.ofNat 64 528 + BitVec.ofNat 64 8) = rspOf m - BitVec.ofNat 64 544 ∧
      word st1.data.dmem (rspOf m - BitVec.ofNat 64 528 + BitVec.ofNat 64 16) = rspOf m - BitVec.ofNat 64 472 := by
  have hf17 : g 17 = rspOf m - BitVec.ofNat 64 560 := Fixed.frame (m0 := E0 hs m) hA.fixed
  have hb : (cL.envAt k g st.data).regions[0]? = some (g 17, 568) := by
    show (cL.regions g)[0]? = _
    rw [Cut.regions_get]
    rfl
  have a32 : rspOf m - BitVec.ofNat 64 528 = g 17 + BitVec.ofNat 64 32 := by
    rw [hf17, fr_add hpre (o := 32) (x := 528) (by omega)]
  have ep16 : (Sym.ptr 0 16).eval (cL.envAt k g st.data) = g 17 + BitVec.ofNat 64 16 := eval_ptr hb 16
  have ep88 : (Sym.ptr 0 88).eval (cL.envAt k g st.data) = g 17 + BitVec.ofNat 64 88 := eval_ptr hb 88
  refine ⟨?_, ?_, ?_⟩
  · rw [a32, At2H.leafWord hA hm (r := 0) (j := 17) (sz := 568) rfl (o := 32) (by omega) (t := .var 4)
      (by decide +kernel)]
    exact Fixed.rsi (m0 := E0 hs m) hA.fixed
  · rw [a32, BitVec.add_assoc, ← BitVec.ofNat_add, At2H.leafWord hA hm (r := 0) (j := 17) (sz := 568) rfl
      (o := 32 + 8) (by omega) (t := .ptr 0 16) (by decide +kernel), ep16, hf17,
      fr_add hpre (o := 16) (x := 544) (by omega)]
  · rw [a32, BitVec.add_assoc, ← BitVec.ofNat_add, At2H.leafWord hA hm (r := 0) (j := 17) (sz := 568) rfl
      (o := 32 + 16) (by omega) (t := .ptr 0 88) (by decide +kernel), ep88, hf17,
      fr_add hpre (o := 88) (x := 472) (by omega)]

end

end

end X86.Auto.FRec
