module

public import NativeRustcArm.Code.Sphincs.WotsLeaf
public import Elf.Arm.Basic

/-!
# The blocks of `wots_leaf` in the program

`hb<i>`: block `b<i>` is at its offset in any program that holds the function at `k`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (by simp [b0])

theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (by simp [b1])

theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (by simp [b2])

theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (by simp [b3])

theorem hb4 (hp : Placed code k) : b4.IsInfixAt Host.prog (k + b4Offset) :=
  b4_in_code.trans hp.1 (by simp [b4])

theorem hb5 (hp : Placed code k) : b5.IsInfixAt Host.prog (k + b5Offset) :=
  b5_in_code.trans hp.1 (by simp [b5])

theorem hb6 (hp : Placed code k) : b6.IsInfixAt Host.prog (k + b6Offset) :=
  b6_in_code.trans hp.1 (by simp [b6])

theorem hb7 (hp : Placed code k) : b7.IsInfixAt Host.prog (k + b7Offset) :=
  b7_in_code.trans hp.1 (by simp [b7])

theorem hb8 (hp : Placed code k) : b8.IsInfixAt Host.prog (k + b8Offset) :=
  b8_in_code.trans hp.1 (by simp [b8])

theorem hb9 (hp : Placed code k) : b9.IsInfixAt Host.prog (k + b9Offset) :=
  b9_in_code.trans hp.1 (by simp [b9])

theorem hb10 (hp : Placed code k) : b10.IsInfixAt Host.prog (k + b10Offset) :=
  b10_in_code.trans hp.1 (by simp [b10])

theorem hb11 (hp : Placed code k) : b11.IsInfixAt Host.prog (k + b11Offset) :=
  b11_in_code.trans hp.1 (by simp [b11])

theorem hb12 (hp : Placed code k) : b12.IsInfixAt Host.prog (k + b12Offset) :=
  b12_in_code.trans hp.1 (by simp [b12])

theorem hb13 (hp : Placed code k) : b13.IsInfixAt Host.prog (k + b13Offset) :=
  b13_in_code.trans hp.1 (by simp [b13])

theorem hb14 (hp : Placed code k) : b14.IsInfixAt Host.prog (k + b14Offset) :=
  b14_in_code.trans hp.1 (by simp [b14])

theorem hb15 (hp : Placed code k) : b15.IsInfixAt Host.prog (k + b15Offset) :=
  b15_in_code.trans hp.1 (by simp [b15])

theorem hb16 (hp : Placed code k) : b16.IsInfixAt Host.prog (k + b16Offset) :=
  b16_in_code.trans hp.1 (by simp [b16])

theorem hb17 (hp : Placed code k) : b17.IsInfixAt Host.prog (k + b17Offset) :=
  b17_in_code.trans hp.1 (by simp [b17])

theorem hb18 (hp : Placed code k) : b18.IsInfixAt Host.prog (k + b18Offset) :=
  b18_in_code.trans hp.1 (by simp [b18])

theorem hb19 (hp : Placed code k) : b19.IsInfixAt Host.prog (k + b19Offset) :=
  b19_in_code.trans hp.1 (by simp [b19])

theorem hb20 (hp : Placed code k) : b20.IsInfixAt Host.prog (k + b20Offset) :=
  b20_in_code.trans hp.1 (by simp [b20])

theorem hb21 (hp : Placed code k) : b21.IsInfixAt Host.prog (k + b21Offset) :=
  b21_in_code.trans hp.1 (by simp [b21])

theorem hb22 (hp : Placed code k) : b22.IsInfixAt Host.prog (k + b22Offset) :=
  b22_in_code.trans hp.1 (by simp [b22])

theorem hb23 (hp : Placed code k) : b23.IsInfixAt Host.prog (k + b23Offset) :=
  b23_in_code.trans hp.1 (by simp [b23])

theorem hb24 (hp : Placed code k) : b24.IsInfixAt Host.prog (k + b24Offset) :=
  b24_in_code.trans hp.1 (by simp [b24])

theorem hb25 (hp : Placed code k) : b25.IsInfixAt Host.prog (k + b25Offset) :=
  b25_in_code.trans hp.1 (by simp [b25])

theorem hb26 (hp : Placed code k) : b26.IsInfixAt Host.prog (k + b26Offset) :=
  b26_in_code.trans hp.1 (by simp [b26])

theorem hb27 (hp : Placed code k) : b27.IsInfixAt Host.prog (k + b27Offset) :=
  b27_in_code.trans hp.1 (by simp [b27])

theorem hb28 (hp : Placed code k) : b28.IsInfixAt Host.prog (k + b28Offset) :=
  b28_in_code.trans hp.1 (by simp [b28])

theorem hb29 (hp : Placed code k) : b29.IsInfixAt Host.prog (k + b29Offset) :=
  b29_in_code.trans hp.1 (by simp [b29])

theorem hb30 (hp : Placed code k) : b30.IsInfixAt Host.prog (k + b30Offset) :=
  b30_in_code.trans hp.1 (by simp [b30])

theorem hb31 (hp : Placed code k) : b31.IsInfixAt Host.prog (k + b31Offset) :=
  b31_in_code.trans hp.1 (by simp [b31])

theorem hb32 (hp : Placed code k) : b32.IsInfixAt Host.prog (k + b32Offset) :=
  b32_in_code.trans hp.1 (by simp [b32])

theorem hb33 (hp : Placed code k) : b33.IsInfixAt Host.prog (k + b33Offset) :=
  b33_in_code.trans hp.1 (by simp [b33])

theorem hb34 (hp : Placed code k) : b34.IsInfixAt Host.prog (k + b34Offset) :=
  b34_in_code.trans hp.1 (by simp [b34])

theorem hb35 (hp : Placed code k) : b35.IsInfixAt Host.prog (k + b35Offset) :=
  b35_in_code.trans hp.1 (by simp [b35])

theorem hb36 (hp : Placed code k) : b36.IsInfixAt Host.prog (k + b36Offset) :=
  b36_in_code.trans hp.1 (by simp [b36])

theorem hb37 (hp : Placed code k) : b37.IsInfixAt Host.prog (k + b37Offset) :=
  b37_in_code.trans hp.1 (by simp [b37])

theorem hb38 (hp : Placed code k) : b38.IsInfixAt Host.prog (k + b38Offset) :=
  b38_in_code.trans hp.1 (by simp [b38])

theorem hb39 (hp : Placed code k) : b39.IsInfixAt Host.prog (k + b39Offset) :=
  b39_in_code.trans hp.1 (by simp [b39])

theorem hb40 (hp : Placed code k) : b40.IsInfixAt Host.prog (k + b40Offset) :=
  b40_in_code.trans hp.1 (by simp [b40])

theorem hb41 (hp : Placed code k) : b41.IsInfixAt Host.prog (k + b41Offset) :=
  b41_in_code.trans hp.1 (by simp [b41])

theorem hb42 (hp : Placed code k) : b42.IsInfixAt Host.prog (k + b42Offset) :=
  b42_in_code.trans hp.1 (by simp [b42])

theorem hb43 (hp : Placed code k) : b43.IsInfixAt Host.prog (k + b43Offset) :=
  b43_in_code.trans hp.1 (by simp [b43])

theorem hb44 (hp : Placed code k) : b44.IsInfixAt Host.prog (k + b44Offset) :=
  b44_in_code.trans hp.1 (by simp [b44])

end

end NativeRustcArm.WotsLeaf
