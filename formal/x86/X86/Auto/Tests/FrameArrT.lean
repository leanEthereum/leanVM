module

public import X86.Auto.ApEncWalks

/-! Frozen tests: frame arrays at a symbolic index on `Program_encode_2f991b8e`'s loop (`ArrW.loadx` for the
exponent `g_pow` gets, `At2H.leafArrSet` for the result stored, both on the binary's walks). -/

namespace X86.Auto.Tests.FrameArrT

open X86 X86.Sym X86.Cfg X86.Auto X86.Auto.ApEnc

section
variable [XHostV] {k : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- The head's array read: `g_pow`'s argument is the exponent `i`. -/
example (hA : At2H k m0 328 O c0h P g st) {e : Nat → BitVec 64} (ha : ArrW st.data.dmem (g 17) 140 4 4 9 e)
    (hi : (g 18).toNat < 9) :
    (Sym.loadx 0 140 (.bin .mul .W64 (.var 18) (.lit 4)) 4).eval (c0h.envAt k g st.data) = e (g 18).toNat :=
  ArrW.loadx hA (r := 0) (j := 17) (sz := 336) rfl ha hi (by
    show (BinOp.apply .mul .W64 (g 18) (BitVec.ofNat 64 4)).toNat = 4 * (g 18).toNat
    simp only [BinOp.apply, low_W64, ext_W64]
    bv_omega) (by omega)

/-- The back edge's array write: the results with element `i` set to `g_pow`'s result. -/
example (hA : At2H k m0 328 O c0c P g st) (hm : Match (c0c.envAt k g st.data) wC0.S0 st'.data)
    {f : Nat → BitVec 64} (ha : ArrW st.data.dmem (g 17) 176 8 8 9 f) :
    ArrW st'.data.dmem (g 17) 176 8 8 9 (fun j => if (g 18).toNat = j then Sym.bytesOf (g 21) 0 8 else f j) :=
  At2H.leafArrSet hA hm (r := 0) (j := 17) (sz := 336) rfl (by decide) (by decide) (by decide) okSlots rfl ha

end

end X86.Auto.Tests.FrameArrT
