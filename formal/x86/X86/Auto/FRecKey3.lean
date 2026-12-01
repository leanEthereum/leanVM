module

public import X86.Auto.FRecKey2

/-!
# `fors_recover`: the key's `th`, its arguments and precondition
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **The key `th`'s arguments at the call**. -/
theorem keyRegs {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : PreV hs m)
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cP (IP hs m) g st)
    (hm : Match (cP.envAt k g st.data) vP.S1 st1.data) :
    reg st1.data .rdi = outF m ∧ reg st1.data .rsi = pkF m ∧ reg st1.data .rdx = rspOf m - BitVec.ofNat 64 528 ∧
      reg st1.data .rcx = rspOf m - BitVec.ofNat 64 432 ∧ reg st1.data .r8 = BitVec.ofNat 64 384 := by
  have hf17 : g 17 = rspOf m - BitVec.ofNat 64 560 := Fixed.frame (m0 := E0 hs m) hA.fixed
  refine ⟨?_, (At2H.argV hm .rsi 4 (by decide +kernel)).trans (Fixed.rsi (m0 := E0 hs m) hA.fixed), ?_, ?_,
    (hm.regs .r8 (.lit 384) (by decide +kernel)).trans (ev_lit _ _)⟩
  · rw [At2H.argP hm (r := 1) (j := 5) (sz := 16) rfl .rdi 0 (by decide +kernel),
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact Fixed.rdi (m0 := E0 hs m) hA.fixed
  · rw [At2H.argP hm (r := 0) (j := 17) (sz := 568) rfl .rdx 32 (by decide +kernel), hf17,
      fr_add hpre (o := 32) (x := 528) (by omega)]
  · rw [At2H.argP hm (r := 0) (j := 17) (sz := 568) rfl .rcx 128 (by decide +kernel), hf17,
      fr_add hpre (o := 128) (x := 432) (by omega)]

/-- **The key `th`'s precondition at the call**. -/
theorem keyPre {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : PreV hs m)
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cP (IP hs m) g st)
    (hm : Match (cP.envAt k g st.data) vP.S1 st1.data) (hc23 : (g 18).toNat = 23)
    (hr : rspOf st1.data = rspOf (E0 hs m) - BitVec.ofNat 64 560) (hdf : st1.data.df = false) :
    ThS.PreV st1.data := by
  obtain ⟨hV, -, hK, -⟩ := keyInv hpre hA hm hc23
  obtain ⟨hdi, hsi, hdx, hcx, hr8⟩ := keyRegs hpre hA hm
  have h' : stack + 1872 ≤ (rspOf m).toNat := hpre.sp
  have hr' : rspOf st1.data = rspOf m - BitVec.ofNat 64 560 := hr
  have hrN : (rspOf st1.data).toNat = (rspOf m).toNat - 560 := by
    rw [hr']
    exact toNat_below (by omega_only [h'])
  have hlt := (rspOf m).isLt
  refine ⟨keySep hpre hV hr' hdi hsi hdx hcx hr8, by omega_only [hrN, h'], by omega_only [hrN, h', hpre.al], hdf,
    ?_, ?_, ?_, ?_, ?_⟩
  · show (st1.data.regs.get64 .rsi).toNat + 16 < 2 ^ 64
    rw [show st1.data.regs.get64 .rsi = pkF m from hsi]
    exact hpre.pkLt
  · show (st1.data.regs.get64 .rdx).toNat + 32 < 2 ^ 64
    rw [show st1.data.regs.get64 .rdx = rspOf m - BitVec.ofNat 64 528 from hdx, toNat_below (by omega_only [h'])]
    omega_only [hlt, h']
  · have hml : HashTh.mlOf st1.data = 384 := congrArg BitVec.toNat hr8
    rw [hml]
    show (st1.data.regs.get64 .rcx).toNat + 384 < 2 ^ 64
    rw [show st1.data.regs.get64 .rcx = rspOf m - BitVec.ofNat 64 432 from hcx, toNat_below (by omega_only [h'])]
    omega_only [hlt, h']
  · have hml : HashTh.mlOf st1.data = 384 := congrArg BitVec.toNat hr8
    rw [hml]
    omega
  · have hrc : BytesAt m.dmem (tbl rcL) rcBytes := hpre.rcAt
    have hro' := hK.2 (tbl rcL, 192) (by simp [ro, PfF.ro])
    have hn := hpre.hv.sep.nw (tbl rcL, 192) (by simp [ro, PfF.ro])
    exact fun i hi => (hro' _ (DispatchKit.inRange_self hn (by have := KeccakF.rcBytes_length; omega))).trans (hrc i hi)

end

end

end X86.Auto.FRec
