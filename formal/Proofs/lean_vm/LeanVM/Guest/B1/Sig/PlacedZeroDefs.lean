/-
  LeanVM.Guest.B1.Sig.PlacedZeroDefs

  The signature functions' bad values and `main_loop3`'s and `main_loop4`'s chunks: what `PlacedZeroK/`'s kernel
  checks read and `PlacedZeroFns` assembles.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZero
public import LeanVM.Guest.B1.Sig.PlacedZeroChunks
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.B1.Sig.PlacedNamed
public import LeanVM.Guest.Memory.DeadList
public import LeanVM.Compiler.Moded
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3
import LeanVM.Guest.Data.ValNames.main_loop4
import LeanVM.Guest.Data.ValNames.sp_layer
public import LeanVM.Core.Memory.Atoms

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory

@[expose] public section

/-- The analysis' passes before the check: the check gives their return facts to the copies before them. -/
abbrev nPasses : ℕ := 1

/-- No callee pins anything. -/
abbrev noPins : FnId → List ℕ := fun _ ↦ []

/-- `sp_layer`'s caller pins its returned leaf's second cell. -/
abbrev spRet : List ℕ := [1]

/-- **`sp_layer`'s argument positions it pins.** -/
noncomputable def spPins : List ℕ := paramPins noPins nPasses (fn% «sp_layer»)

/-- What `main_loop4`'s callees pin of their arguments. -/
noncomputable def rawSSm (g : FnId) : List ℕ := if g = fn_idx% «sp_layer» then spPins else []

/-- What `main_loop4`'s callees require of their returned values. -/
def rawSRp (g : FnId) : List ℕ := if g = fn_idx% «sp_layer» then spRet else []

/-- **`sp_layer`'s bad values.** -/
noncomputable def spBad : List Tag := badOf noPins noPins spRet nPasses (fn% «sp_layer»).body

/-- **`main_loop3`'s bad values.** -/
noncomputable def xBad : List Tag := badOf noPins noPins [] nPasses (fn% «main_loop3»).body

/-- **`main_loop4`'s bad values.** -/
noncomputable def lBad : List Tag := badOf rawSSm rawSRp [] nPasses (fn% «main_loop4»).body

/-! ## The bad values, by function -/

/-- `main_loop3`'s bad values' indices: the cells its placed writes land on that no check pins, the second cells of
`range_row`'s four unused outputs (`spare[1]`), the digest input's cells `dg[2]` and `dg[3]` (the root's bytes `8` to
`28`, written at byte `8`), and the one-time key's grid, `grid[0]` to `grid[96]`, `grid[97]` and `grid[98]` (its
chains' last steps, at bytes past the slot's start). -/
def xBadIdx : List ℕ :=
  [val% «main_loop3» "spare[1]@1", val% «main_loop3» "spare[1]@2", val% «main_loop3» "spare[1]@3",
    val% «main_loop3» "spare[1]@4", val% «main_loop3» "dg[2]", val% «main_loop3» "dg[3]"] ++
    (List.range 97).map (val% «main_loop3» "grid[0]" + ·) ++
    [val% «main_loop3» "grid[97]", val% «main_loop3» "grid[98]"]

/-- `main_loop4`'s bad values' indices: the second cells of the four range rows' unused outputs (`spare[1]`),
the digest input's cells `dg[2]`, `dg[3]` (the top root's node) and the FORS key's stream (the FORS trees' roots).
The second cells of the slots `signed0` to `signed2` the hashes below a layer write are not here: `sp_layer` reads
them as a `KECCAK` value slot, so it pins its argument `4` (`spPins`) and each call gives them. -/
def lBadIdx : List ℕ :=
  [val% «main_loop4» "verify_lean_sphincs.spare[1]", val% «main_loop4» "spare[1]@2",
    val% «main_loop4» "spare[1]@3", val% «main_loop4» "spare[1]@4", val% «main_loop4» "dg[2]",
    val% «main_loop4» "dg[3]"] ++
    (List.range 19).map (val% «main_loop4» "rgrid[0]" + ·) ++
    [val% «main_loop4» "rgrid[19]"]

/-- `sp_layer`'s bad values' indices: the one-time key's stream, the cells the chains' ends land on. -/
def spBadIdx : List ℕ := (List.range 48).map (val% «sp_layer» "grid[0]" + ·) ++ [val% «sp_layer» "grid[48]"]

/-- **The values whose placed writes are not fresh slots**, by function: the hinted grids and claim cells. -/
def badList (f : FnId) : List V :=
  if f = fn_idx% «main_loop3» then xBadIdx.map V.n
  else if f = fn_idx% «main_loop4» then lBadIdx.map V.n
  else if f = fn_idx% «sp_layer» then spBadIdx.map V.n
  else []

/-! ### `main_loop3`'s check, in chunks

The body's some hundred thousand statements are too many for one kernel run (`PlacedZeroChunks`). It is cut
at the top level into `xLens` and a last block (`pieces`): each `match` (those that dispatch a chain's digits) a
chunk, each run of statements between two another (`matchCuts`). The facts after chunk `i` are the facts before it
with the values `xAdds i` added (`xS1`: no chunk's facts lose one), and the check's, from the returned facts `xP`,
hold at every boundary, its needs one of two lists (`xNF`). Each chunk is checked in a run of its own, from the
state its predecessor ends in, five chunks a module (`PlacedZeroK/`). -/

/-- The set of the values with these indices. -/
def mask (l : List ℕ) : ℕ := l.foldl (fun a i ↦ a ||| 1 <<< i) 0

/-- A top-level `match`. -/
def isMatch : Stmt → Bool
  | .match_ .. => true
  | _ => false

/-- The chunks' lengths: each top-level `match` a chunk, and each run of statements between two (`run` of them
so far); the statements after the last `match` are the last block. -/
def matchCuts : List Stmt → ℕ → List ℕ
  | [], _ => []
  | s :: ss, run => if isMatch s then (if run = 0 then [1] else [run, 1]) ++ matchCuts ss 0 else matchCuts ss (run + 1)

/-- The facts each chunk adds to those before it, as values' indices. -/
def xAdds : List (List ℕ) := [
    [val% «main_loop3» "mark~0", val% «main_loop3» "h[1]", val% «main_loop3» "h[2]", val% «main_loop3» "h[3]", val% «main_loop3» "h[4]",
      val% «main_loop3» "h[5]", val% «main_loop3» "rnd[1]", val% «main_loop3» "first[0]",
      val% «main_loop3» "first[1]", val% «main_loop3» "s3.i4:verify_lean_xmss.s10.i2:range_row.s1#0",
      val% «main_loop3» "s3.i4:verify_lean_xmss.s10.i2:range_row.s1#0[1]",
      val% «main_loop3» "s3.i4:verify_lean_xmss.s10.i2:range_row.s1#0[2]",
      val% «main_loop3» "s3.i4:verify_lean_xmss.s10.i2:range_row.s1#0[3]",
      val% «main_loop3» "s3.i4:verify_lean_xmss.s10.i2:range_row.s1#0[4]",
      val% «main_loop3» "s3.i4:verify_lean_xmss.s11.i0:range_row.s1#0",
      val% «main_loop3» "s3.i4:verify_lean_xmss.s12.i0:range_row.s1#0",
      val% «main_loop3» "s3.i4:verify_lean_xmss.s13.i0:range_row.s1#0", val% «main_loop3» "b2~0",
      val% «main_loop3» "b1~0", val% «main_loop3» "b0~0", val% «main_loop3» "kp~0", val% «main_loop3» "tail~0",
      val% «main_loop3» "tail~3", val% «main_loop3» "tail~6", val% «main_loop3» "run[0]", val% «main_loop3» "run[1]",
      val% «main_loop3» "run[2]", val% «main_loop3» "run[3]", val% «main_loop3» "grid[0]",
      val% «main_loop3» "s3.i4:verify_lean_xmss.s41#1", val% «main_loop3» "powers[0]", val% «main_loop3» "powers[1]",
      val% «main_loop3» "powers[2]", val% «main_loop3» "powers[3]", val% «main_loop3» "powers[4]",
      val% «main_loop3» "powers[5]", val% «main_loop3» "powers[6]", val% «main_loop3» "powers[7]",
      val% «main_loop3» "powers[8]", val% «main_loop3» "powers[9]", val% «main_loop3» "powers[10]",
      val% «main_loop3» "powers[11]", val% «main_loop3» "powers[12]"],
    [val% «main_loop3» "digit_product@1", val% «main_loop3» "encoded_lo@1"],
    [val% «main_loop3» "encoded_lo@2"],
    [val% «main_loop3» "encoded_lo@3"],
    [val% «main_loop3» "encoded_lo@4"],
    [], [], [], [], [], [], [], [], [], [], [], [], [],
    [val% «main_loop3» "encoded_hi@1"],
    [val% «main_loop3» "encoded_hi@2"],
    [val% «main_loop3» "encoded_hi@3"],
    [val% «main_loop3» "encoded_hi@4"],
    [val% «main_loop3» "digest[1]", val% «main_loop3» "vals[1]", val% «main_loop3» "vals[3]"],
    [val% «main_loop3» "cur[1]", val% «main_loop3» "sib[1]", val% «main_loop3» "sib[3]", val% «main_loop3» "sib[5]",
      val% «main_loop3» "sib[7]", val% «main_loop3» "sib[9]", val% «main_loop3» "sib[11]",
      val% «main_loop3» "sib[13]", val% «main_loop3» "sib[15]", val% «main_loop3» "cur[3]",
      val% «main_loop3» "cur[5]", val% «main_loop3» "cur[7]", val% «main_loop3» "cur[9]",
      val% «main_loop3» "cur[11]", val% «main_loop3» "cur[13]", val% «main_loop3» "cur[15]"],
    [],
    [val% «main_loop3» "sib[17]", val% «main_loop3» "sib[19]", val% «main_loop3» "sib[21]",
      val% «main_loop3» "sib[23]", val% «main_loop3» "sib[25]", val% «main_loop3» "sib[27]",
      val% «main_loop3» "sib[29]", val% «main_loop3» "sib[31]", val% «main_loop3» "cur[17]",
      val% «main_loop3» "cur[19]", val% «main_loop3» "cur[21]", val% «main_loop3» "cur[23]",
      val% «main_loop3» "cur[25]", val% «main_loop3» "cur[27]", val% «main_loop3» "cur[29]",
      val% «main_loop3» "cur[31]"],
    [],
    [val% «main_loop3» "sib[33]", val% «main_loop3» "sib[35]", val% «main_loop3» "sib[37]",
      val% «main_loop3» "sib[39]", val% «main_loop3» "sib[41]", val% «main_loop3» "sib[43]",
      val% «main_loop3» "sib[45]", val% «main_loop3» "sib[47]", val% «main_loop3» "cur[33]",
      val% «main_loop3» "cur[35]", val% «main_loop3» "cur[37]", val% «main_loop3» "cur[39]",
      val% «main_loop3» "cur[41]", val% «main_loop3» "cur[43]", val% «main_loop3» "cur[45]",
      val% «main_loop3» "cur[47]"],
    [],
    [val% «main_loop3» "his[3]", val% «main_loop3» "sib[49]", val% «main_loop3» "sib[51]",
      val% «main_loop3» "sib[53]", val% «main_loop3» "sib[55]", val% «main_loop3» "sib[57]",
      val% «main_loop3» "sib[59]", val% «main_loop3» "sib[61]", val% «main_loop3» "sib[63]",
      val% «main_loop3» "cur[49]", val% «main_loop3» "cur[51]", val% «main_loop3» "cur[53]",
      val% «main_loop3» "cur[55]", val% «main_loop3» "cur[57]", val% «main_loop3» "cur[59]",
      val% «main_loop3» "cur[61]", val% «main_loop3» "cur[63]"]]

/-- What the check's facts have more than the returned facts `xP`, after each of the first chunks. -/
def xAdds2 : List (List ℕ) :=
  [[val% «main_loop3» "h[0]"], [val% «main_loop3» "starts[1]", val% «main_loop3» "starts[3]"]]

/-- The facts before chunk `i`. -/
def xS1 (i : ℕ) : ℕ := mask ((xAdds.take i).flatten)

/-- The needs before chunk `i`: the unread outputs' second cells so far, then `range_row`'s. -/
def xNF (i : ℕ) : List Tag :=
  if i = 0 then []
  else if i < 23 then
    [(V.n (val% «main_loop3» "digest[1]"), false), (V.n (val% «main_loop3» "spare[1]@4"), false),
      (V.n (val% «main_loop3» "spare[1]@3"), false), (V.n (val% «main_loop3» "spare[1]@2"), false),
      (V.n (val% «main_loop3» "spare[1]@1"), false)]
  else
    [(V.n (val% «main_loop3» "cur[1]"), false), (V.n (val% «main_loop3» "digest[1]"), false),
      (V.n (val% «main_loop3» "spare[1]@4"), false), (V.n (val% «main_loop3» "spare[1]@3"), false),
      (V.n (val% «main_loop3» "spare[1]@2"), false), (V.n (val% «main_loop3» "spare[1]@1"), false)]

/-- `main_loop3`'s statements. -/
noncomputable abbrev xBody : List Stmt := (fn% «main_loop3»).body

/-- The chunks' lengths (`matchCuts`). -/
noncomputable def xLens : List ℕ := matchCuts xBody 0

theorem xLens_length : xLens.length = 30 := by decide +kernel

/-- The chunks and the last block. -/
noncomputable def xCs : List (List Stmt) := (pieces xLens xBody).1

noncomputable def xLast : List Stmt := (pieces xLens xBody).2

/-- The facts the check starts from: what the analysis' pass returns. -/
noncomputable def xP : ℕ := ((anL noPins [] (xS1 xLens.length) xLast).2).getD 0

/-- The check's facts before chunk `i`: the returned facts and what the chunks before it add. -/
noncomputable def xT (i : ℕ) : ℕ := mask ((xAdds2.take i).flatten) ||| xP

theorem xCs_length : xCs.length = 30 := by rw [xCs, pieces_length, xLens_length]

/-! ### `main_loop4`'s check, in chunks

Its body is cut at the top level into `lLens` and a last block (`pieces`). The analysis' pass runs over the chunks
in turn, each from the facts the one before ends in, which the kernel writes out (`PlacedZeroK/LPass`,
`passStep`), up to the returned facts `lP`. The check runs each chunk from `lP` itself rather than from the state
its predecessor ends in (`chkL_chain_from`): from fewer facts a check finds every bad value it finds from more, and
each chunk's claim (`lChunk`) says the chunk ends holding `lP` again. The last block holds the calls of
`sp_layer` and the `ret` that pins their returned slots, whose facts the check finds there and `lP` lacks. -/

/-- `rawSSm` with `sp_layer`'s pins written out (`spPins_eq`). -/
def rawSSmK (g : FnId) : List ℕ := if g = fn_idx% «sp_layer» then [4] else []

/-- `main_loop4`'s statements. -/
noncomputable abbrev lBody : List Stmt := (fn% «main_loop4»).body

/-- The chunks' lengths: the statements before the first top-level `match`, then seventeen chunks of two `match`es
each with the statements up to the next (`matchCuts`). The last block is the rest. -/
def lLens : List ℕ := 236 :: List.replicate 17 7

/-- The chunks and the last block. -/
noncomputable def lCs : List (List Stmt) := (pieces lLens lBody).1

noncomputable def lLast : List Stmt := (pieces lLens lBody).2

theorem lCs_length : lCs.length = 18 := by rw [lCs, pieces_length]; rfl

/-- The needs before chunk `i` (`needsL`). -/
noncomputable def lNF (i : ℕ) : List Tag := needsL rawSSmK rawSRp [] [] (lCs.take i).flatten

theorem lNF_zero : lNF 0 = [] := by rw [lNF, List.take_zero, List.flatten_nil]; rfl

/-- A bad value of `main_loop4` is a placed write's in `lBadIdx`. -/
abbrev lOk (p : Tag) : Prop := p.2 = false ∧ p.1 ∈ lBadIdx.map V.n

/-! ### Bad values named before their writes

A dead value (`Memory.deadList`) is canonical on the reference tree; any other bad value (`badNonDead`) is named
before its placed write, by `PlacedNamed`'s pass over the body of each of the three functions, `main_loop3`'s and
`main_loop4`'s in their chunks (`xCs`, `lCs`), `sp_layer`'s in `spCs`. -/

/-- **The bad values that are not dead.** -/
def badNonDead (f : FnId) : List V := (badList f).filter fun v ↦ !(Memory.deadList f).contains v

/-- The set of a function's bad values that are not dead. -/
def bmOf (f : FnId) : ℕ := mask ((badNonDead f).map (·.idx))

/-- A placed `KECCAK`. -/
def isPlaced : Atom → Bool
  | .keccak _ _ f => f.place.isSome
  | _ => false

/-- Chunk `i` of the guest's functions (`64` each): none but `main_loop3`, `main_loop4` and `sp_layer` has a placed
`KECCAK`. -/
noncomputable def placedChunk (i : ℕ) : Bool :=
  ((coreProgram.drop (64 * i)).take 64).all fun fn ↦ Nat.beq fn.id (fn_idx% «main_loop3») ||
    Nat.beq fn.id (fn_idx% «main_loop4») || Nat.beq fn.id (fn_idx% «sp_layer») ||
    (blockAtoms fn.body).all fun a ↦ !isPlaced a

/-- `sp_layer`'s statements. -/
noncomputable abbrev spBody : List Stmt := (fn% «sp_layer»).body

/-- `sp_layer`'s chunks' lengths. -/
def spLens : List ℕ := List.replicate 6 50

/-- `sp_layer`'s chunks and last block. -/
noncomputable def spCs : List (List Stmt) := (pieces spLens spBody).1

noncomputable def spLast : List Stmt := (pieces spLens spBody).2

theorem spCs_length : spCs.length = 6 := by rw [spCs, pieces_length]; rfl

end

end LeanVM.Guest.B1.Sig.PlacedZero
