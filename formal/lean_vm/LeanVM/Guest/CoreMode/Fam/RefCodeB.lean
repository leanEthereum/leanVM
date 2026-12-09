/-
  LeanVM.Guest.CoreMode.Fam.RefCodeB

  The compiled guest's functions `300` to `599`: every instruction kinded, and their tables, by the kernel.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefCodeDefs
import all LeanVM.Guest.Data.Functions

namespace LeanVM.Guest.EndExec

@[expose] public section

theorem fnsOk_300 : fnsOk ((B2C.dropR Data.functions 300).take 300) (B2C.dropR CoreMode.ckT 300)
    (B2C.dropR CoreMode.ckO 300) (B2C.dropR CoreMode.ckF 300) (B2C.dropR CoreMode.ckX 300) = true := by
  decide +kernel

theorem sndOk_300 : sndOk 300 300 = true := by decide +kernel

end

end LeanVM.Guest.EndExec
