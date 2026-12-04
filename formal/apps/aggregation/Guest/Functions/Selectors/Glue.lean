/-
  Guest.Functions.Selectors.Glue

  The selector functions at the guest's `coreProgram`: the kernel checks that its functions are the
  templates, and the statements they give.
-/

module

public import Guest.Functions.Selectors.IndexMle
public import Guest.Functions.Selectors.Interface

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Guest.Core

@[expose] public section

theorem imCheck_all : (List.range 34).all (imCheckP coreProgram) = true := by decide +kernel

theorem index_mle_holds : index_mle_Spec := index_mle_holdsP coreProgram imCheck_all

end
end LeanVM.Guest.Functions.Tables
