/-
  Guest.Functions.Whir.Facts2

  Size 2's facts at each rate, by kernel evaluation.
-/

module

public import Guest.Functions.Whir.Facts

namespace LeanVM.Guest.Functions.Whir

@[expose] public section

theorem candB_2_0 : candB 2 0 = true := by decide +kernel

theorem candB_2_1 : candB 2 1 = true := by decide +kernel

theorem candB_2_2 : candB 2 2 = true := by decide +kernel

theorem candB_2_3 : candB 2 3 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Whir
