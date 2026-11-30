/-
  Guest.Functions.Whir.CHonNames1

  The arms' callees' kinds at rate 1, by kernel evaluation.
-/

module

public import Guest.Functions.Whir.CHonNames

namespace LeanVM.Guest.Functions.Whir

@[expose] public section

set_option maxRecDepth 100000 in
theorem honNames_0_1 : HonNames (osCfgR 0 1) := by decide +kernel

set_option maxRecDepth 100000 in
theorem honNames_1_1 : HonNames (osCfgR 1 1) := by decide +kernel

set_option maxRecDepth 100000 in
theorem honNames_2_1 : HonNames (osCfgR 2 1) := by decide +kernel

set_option maxRecDepth 100000 in
theorem honNames_3_1 : HonNames (osCfgR 3 1) := by decide +kernel

set_option maxRecDepth 100000 in
theorem honNames_4_1 : HonNames (osCfgR 4 1) := by decide +kernel

set_option maxRecDepth 100000 in
theorem honNames_5_1 : HonNames (osCfgR 5 1) := by decide +kernel

set_option maxRecDepth 100000 in
theorem honNames_6_1 : HonNames (osCfgR 6 1) := by decide +kernel

set_option maxRecDepth 100000 in
theorem honNames_7_1 : HonNames (osCfgR 7 1) := by decide +kernel

set_option maxRecDepth 100000 in
theorem honNames_8_1 : HonNames (osCfgR 8 1) := by decide +kernel

set_option maxRecDepth 100000 in
theorem honNames_9_1 : HonNames (osCfgR 9 1) := by decide +kernel

set_option maxRecDepth 100000 in
theorem honNames_10_1 : HonNames (osCfgR 10 1) := by decide +kernel

end
end LeanVM.Guest.Functions.Whir
