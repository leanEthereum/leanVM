import LeanVM.Guest.CoreData
import LeanVMTests.Guest.CoreDataCheck
import LeanVM.Guest.CoreIds

/-!
# The core IR's data, accessed

`coreProgram` by index, by id (`FnId`) and against the compiled functions; `CoreDataCheck.lean` checks
the data against the expansion (`lake exe test-runs`).
-/

namespace LeanVMTests.Guest.CoreData

open Lean LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core

/-! ## Access

By index, by id and against the compiled functions, at `main`, at three specialized functions, at the two largest (`__loop2_main`, the raw leanXMSS loop with `verify_lean_xmss` inlined, and `sp_wots`) and at `main_loop3`, the leanSPHINCS loop with `verify_lean_sphincs` inlined; each named by its stable name (`idx%`, `fn_idx%`, `name%`), so another function's change moves none. The id `fn_idx% s` indexes the compiled function of name `name% s`. -/

set_option maxRecDepth 100000

example : coreProgram.length = core_count% := coreProgram_length

example : coreProgram.find? fn_idx% «main» = some fn% «main» :=
  (coreProgram_find_succ (j := idx% «main») (by decide +kernel)).trans rfl

example : coreProgram.find? fn_idx% «main_loop2» = some fn% «main_loop2» :=
  (coreProgram_find_succ (j := idx% «main_loop2») (by decide +kernel)).trans rfl

example : coreProgram.find? fn_idx% «sp_layer» = some fn% «sp_layer» :=
  (coreProgram_find_succ (j := idx% «sp_layer») (by decide +kernel)).trans rfl

example : coreProgram.find? fn_idx% «main_loop3» = some fn% «main_loop3» :=
  (coreProgram_find_succ (j := idx% «main_loop3») (by decide +kernel)).trans rfl

example : coreProgram.find? fn_idx% «squeeze_point_from__L18» = some fn% «squeeze_point_from__L18» :=
  (coreProgram_find_succ (j := idx% «squeeze_point_from__L18») (by decide +kernel)).trans rfl

example : coreProgram.find? fn_idx% «level_residual_sum__L8_L4_L78» = some fn% «level_residual_sum__L8_L4_L78» :=
  (coreProgram_find_succ (j := idx% «level_residual_sum__L8_L4_L78») (by decide +kernel)).trans rfl

example : coreProgram.find? fn_idx% «residual_query_slow__L20_L4_L300» = some fn% «residual_query_slow__L20_L4_L300» :=
  (coreProgram_find_succ (j := idx% «residual_query_slow__L20_L4_L300») (by decide +kernel)).trans rfl

example : (fn% «sp_layer»).id = fn_idx% «sp_layer» ∧
    (Data.functions[fn_idx% «sp_layer»]'(by decide +kernel)).name = name% «sp_layer» := ⟨rfl, rfl⟩

example : (fn% «main_loop3»).id = fn_idx% «main_loop3» ∧
    (Data.functions[fn_idx% «main_loop3»]'(by decide +kernel)).name = name% «main_loop3» := ⟨rfl, rfl⟩

example : (fn% «main_loop2»).id = fn_idx% «main_loop2» ∧
    (Data.functions[fn_idx% «main_loop2»]'(by decide +kernel)).name = name% «main_loop2» := ⟨rfl, rfl⟩

example : (fn% «level_residual_sum__L8_L4_L78»).id = fn_idx% «level_residual_sum__L8_L4_L78» ∧
    (Data.functions[fn_idx% «level_residual_sum__L8_L4_L78»]'(by decide +kernel)).name = name% «level_residual_sum__L8_L4_L78» := ⟨rfl, rfl⟩

example : (fn% «residual_query_slow__L20_L4_L300»).id = fn_idx% «residual_query_slow__L20_L4_L300» ∧
    (Data.functions[fn_idx% «residual_query_slow__L20_L4_L300»]'(by decide +kernel)).name = name% «residual_query_slow__L20_L4_L300» := ⟨rfl, rfl⟩

end LeanVMTests.Guest.CoreData
