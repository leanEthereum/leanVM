/-
  Guest.Functions.Whir.CHonAlloc1

  The arms' buffer sizes at every rate, by kernel evaluation.
-/

module

public import Guest.Functions.Whir.CHonAlloc

namespace LeanVM.Guest.Functions.Whir

@[expose] public section

theorem bodySizes_all : ∀ m < 11, ∀ ri < 4, BodySizes (osCfgR m ri) := by decide +kernel

end
end LeanVM.Guest.Functions.Whir
