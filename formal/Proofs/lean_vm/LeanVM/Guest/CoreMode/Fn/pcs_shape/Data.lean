/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.Data

  The routing data of the shape record's family (`CoreMode/FnReg.lean`): the callers of the functions it is carried
  to, and the stream link of the functions that read a leanPCS opening's stream.
-/

module

public meta import LeanVM.Guest.CoreRef
public meta import LeanVM.Guest.KernelLit
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Core
public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.B2C.Defs
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.pcs_open

namespace LeanVM.Guest.CoreMode.Own.pcs_shape

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.CoreMode

@[expose] public section

/-- **The callers of the functions the shape record is carried to** (`Res.callersM`): `pcs_open` enters level `0`,
the final level and its two loops, which enter the levels between and the glued weights; a level enters its tree,
which enters `pcs_queries` at its base; and the chain from `main`'s loop over the raw leanPCS statements down to
`pcs_open`. -/
def glCallers : List (FnId × List FnId) :=
  [(fn_idx% «pcs_open_loop0», [fn_idx% «pcs_open»]),
    (fn_idx% «pcs_open_loop1», [fn_idx% «pcs_open»]),
    (fn_idx% «pcs_level__L1_L6», [fn_idx% «pcs_open»]),
    (fn_idx% «pcs_level__L0_L5», [fn_idx% «pcs_open_loop0»]),
    (fn_idx% «pcs_final», [fn_idx% «pcs_open»]),
    (fn_idx% «pcs_glued», [fn_idx% «pcs_open_loop1»]),
    (fn_idx% «pcs_tree__L1_L6», [fn_idx% «pcs_level__L1_L6»]),
    (fn_idx% «pcs_tree__L0_L5», [fn_idx% «pcs_level__L0_L5», fn_idx% «pcs_final»]),
    (fn_idx% «pcs_queries__L0_L1», [fn_idx% «pcs_tree__L0_L5»]),
    (fn_idx% «pcs_queries__L0_L2», [fn_idx% «pcs_tree__L0_L5»]),
    (fn_idx% «pcs_queries__L0_L3», [fn_idx% «pcs_tree__L0_L5»]),
    (fn_idx% «pcs_queries__L0_L4», [fn_idx% «pcs_tree__L0_L5»]),
    (fn_idx% «pcs_queries__L1_L1», [fn_idx% «pcs_tree__L1_L6»]),
    (fn_idx% «pcs_queries__L1_L2», [fn_idx% «pcs_tree__L1_L6»]),
    (fn_idx% «pcs_queries__L1_L3», [fn_idx% «pcs_tree__L1_L6»]),
    (fn_idx% «pcs_queries__L1_L4», [fn_idx% «pcs_tree__L1_L6»]),
    (fn_idx% «main_loop5», [fn_idx% «main»]),
    (fn_idx% «verify_lean_pcs_statement», [fn_idx% «main_loop5»]),
    (fn_idx% «verify_lean_pcs_statement_loop0», [fn_idx% «verify_lean_pcs_statement»]),
    (fn_idx% «pcs_claim_opening», [fn_idx% «verify_lean_pcs_statement_loop0»]),
    (fn_idx% «pcs_open», [fn_idx% «pcs_claim_opening»])]

/-- The cell of `pcs_open`'s frame that holds its stream (`B2C.cert`). -/
kernel_lit compiled streamCell : ℕ := B2C.cert fn_idx% «pcs_open» (.n (val% «pcs_open» "stream"))

/-- The length of the stream `pcs_open` hints. -/
def streamCap : ℕ := guest_const% PCS_STREAM_CAP

/-- **The functions with a linked stream** (`CoreMode.lkK`): the levels' loop, the levels and the final level read
`pcs_open`'s stream, the run `[0, PCS_STREAM_CAP)` at the word their link names. -/
def lkLoops : List (FnId × ℕ) :=
  [(fn_idx% «pcs_open_loop0», streamCap), (fn_idx% «pcs_level__L1_L6», streamCap),
    (fn_idx% «pcs_level__L0_L5», streamCap), (fn_idx% «pcs_final», streamCap)]

/-- A contract with no entry set, the return set `post`, and the stream `h` header hops above its frame
(`SemC.lk`). -/
def streamSem (np nr h : ℕ) (post : Reader → List E → K → Prop) : SemC :=
  ⟨np, nr, fun _ _ _ ↦ False, post, some (h, streamCell, streamCap)⟩

/-- The contract of the levels' loop, `pcs_open_loop0`: one hop below `pcs_open`. -/
def streamLoopSem : SemC := streamSem 6 0 1 fun _ _ _ ↦ False

/-- The contract of level `0`, `pcs_level__L1_L6`: one hop below `pcs_open`. -/
def streamFirstSem : SemC := streamSem 4 0 1 fun _ _ _ ↦ False

/-- The contract of the levels between, `pcs_level__L0_L5`: one hop below the loop, two below `pcs_open`. -/
def streamLevelSem : SemC := streamSem 4 0 2 fun _ _ _ ↦ False

/-- The contract of the final level, `pcs_final`: one hop below `pcs_open`. -/
def streamFinalSem : SemC := streamSem 5 2 1 fun _ _ _ ↦ False

/-- **Their semantic contracts** (`FnReg.semOf`): the stream linked. -/
def sems : List (FnId × SemC) :=
  [(fn_idx% «pcs_open_loop0», streamLoopSem), (fn_idx% «pcs_level__L1_L6», streamFirstSem),
    (fn_idx% «pcs_level__L0_L5», streamLevelSem), (fn_idx% «pcs_final», streamFinalSem)]

/-- **Their obligations are proved by hand** (`CoreMode.semB`), and `pcs_open`'s, which calls them: no run exempt
but the linked stream's. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  [(fn_idx% «pcs_open_loop0», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «pcs_level__L1_L6», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «pcs_level__L0_L5», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «pcs_final», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «pcs_open», (fun _ ↦ false), fun _ ↦ false)]

end

end LeanVM.Guest.CoreMode.Own.pcs_shape
