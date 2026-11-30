/-
  Guest.Functions.Whir.Facts6

  Size 6's facts at each rate, by kernel evaluation.
-/

module

public import Guest.Functions.Whir.Facts

namespace LeanVM.Guest.Functions.Whir

@[expose] public section

set_option maxRecDepth 100000 in
theorem candB_6_0 : candB 6 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem candB_6_1 : candB 6 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem candB_6_2 : candB 6 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem candB_6_3 : candB 6 3 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Whir
