/-
  LeanVM.Guest.CoreMode.Fam.RefCodeD

  The compiled guest's functions `900` to `1199`: every instruction kinded, and their tables, by the kernel.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefCodeDefs
import all LeanVM.Guest.Data.Functions

namespace LeanVM.Guest.EndExec

@[expose] public section

theorem fnsOk_900 : fnsOk ((B2C.dropR Data.functions 900).take 300) (B2C.dropR CoreMode.ckT 900)
    (B2C.dropR CoreMode.ckO 900) (B2C.dropR CoreMode.ckF 900) (B2C.dropR CoreMode.ckX 900) = true := by
  decide +kernel

theorem sndOk_900 : sndOk 900 (nFns - 900) = true := by decide +kernel

end

end LeanVM.Guest.EndExec
