/-
  Guest.Functions.Whir.Facts9

  Size 9's facts at each rate, by kernel evaluation.
-/

module

public import Guest.Functions.Whir.Facts

namespace LeanVM.Guest.Functions.Whir

@[expose] public section

set_option maxRecDepth 100000 in
theorem candB_9_0 : candB 9 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem candB_9_1 : candB 9 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem candB_9_2 : candB 9 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem candB_9_3 : candB 9 3 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Whir
