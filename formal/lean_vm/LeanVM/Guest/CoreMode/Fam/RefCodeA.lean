/-
  LeanVM.Guest.CoreMode.Fam.RefCodeA

  The compiled guest's functions `0` to `299`: every instruction kinded, and their tables, by the kernel;
  the jump table's cells unkinded in `main`'s frame.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefCodeDefs
import all LeanVM.Guest.Data.Functions

namespace LeanVM.Guest.EndExec

@[expose] public section

theorem fnsOk_0 : fnsOk ((B2C.dropR Data.functions 0).take 300) (B2C.dropR CoreMode.ckT 0)
    (B2C.dropR CoreMode.ckO 0) (B2C.dropR CoreMode.ckF 0) (B2C.dropR CoreMode.ckX 0) = true := by
  decide +kernel

theorem sndOk_1 : sndOk 1 299 = true := by decide +kernel

/-- The jump table's cells hold no token word in `main`'s frame. -/
theorem tableCells_kinds : ListK.allK Memory.tableCells (fun q => !kindsJ 1 q.1) = true := by decide +kernel

end

end LeanVM.Guest.EndExec
