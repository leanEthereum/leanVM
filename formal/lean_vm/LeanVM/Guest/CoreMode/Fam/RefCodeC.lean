/-
  LeanVM.Guest.CoreMode.Fam.RefCodeC

  The compiled guest's functions `600` to `899`: every instruction kinded, and their tables, by the kernel.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefCodeDefs
import all LeanVM.Guest.Data.Functions

namespace LeanVM.Guest.EndExec

@[expose] public section

theorem fnsOk_600 : fnsOk ((B2C.dropR Data.functions 600).take 300) (B2C.dropR CoreMode.ckT 600)
    (B2C.dropR CoreMode.ckO 600) (B2C.dropR CoreMode.ckF 600) (B2C.dropR CoreMode.ckX 600) = true := by
  decide +kernel

theorem sndOk_600 : sndOk 600 300 = true := by decide +kernel

end

end LeanVM.Guest.EndExec
