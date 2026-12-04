/-
  Guest.Functions.Whir.Facts3

  Size 3's facts at each rate, by kernel evaluation.
-/

module

public import Guest.Functions.Whir.Facts

namespace LeanVM.Guest.Functions.Whir

@[expose] public section

set_option maxRecDepth 100000 in
theorem candB_3_0 : candB 3 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem candB_3_1 : candB 3 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem candB_3_2 : candB 3 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem candB_3_3 : candB 3 3 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Whir
