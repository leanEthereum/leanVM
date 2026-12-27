/-
  LeanVM.Guest.Budget.LeanPcsShape

  The shape of the tree of a raw leanPCS statement's check, as a function of its claims' sizes: what
  the completeness of `verify_lean_pcs_statement` gives of its tree for the count.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Budget.Shape
public import LeanVM.Guest.B1.LeanPcs.Shape
public import LeanVM.Guest.Count.LeanPcsCountData
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` and `param%` insert literals, so importers need not see the guest.
import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Program.LeanPcsClaim
import LeanVM.Guest.Program.LeanPcsOpeningProofs
import LeanVM.Guest.Program.StackedWhirOpening

/-!
# A raw leanPCS statement's tree

`verify_lean_pcs_statement` runs every size of an opening proof on one code, which reads a level's
counts (its queries, its squeezes, its cap's nodes) and selectors (its grind, its windows) from the
shape record. No static certificate knows them, and `lean_pcs_tree`'s sums the four window arms of its
queries. So the functions that read them are counted by their trees' shapes (`Budget.Shp`):
`verify_lean_pcs_statement` and its loop, `lean_pcs_claim_opening_proof`, `lean_pcs_claim`, `lean_pcs_open` and its two
loops, `lean_pcs_level`, `lean_pcs_final`, `lean_pcs_glued` and `lean_pcs_tree`. Every callee below them is a leaf,
counted by its static certificate at the exponents the shape gives its arguments, each named by
its parameter (`param%`). A path is counted whole whatever its tie: `lean_pcs_queries`' certificate
takes the costliest arm of each path.

The numbers of level `i` of an opening proof of `2^n` words are the verifier's
(`LeanPcs.levelQueries`, `levelFoldGrind`, `levelVars`, `residualVars`, `levelCount`) and the
guest's closed forms of `B1/LeanPcs/Shape.lean` (`levelCapDepth`, `levelWindows`, `levelSqueezes`,
`levelPair`), which `B1.LeanPcs.levelTables` equates with the shape record's rows. A dispatch's arms are
`Count/LeanPcsCountData.lean`'s, by the selector's value.

`statementShp ns` is the shape of the check of a statement whose claims have the sizes `ns`, in
order, `claimSizes claims` those of the claims' bytes `claims`. A node's `heap` is the words of its
own `HeapBuf`s.
-/

namespace LeanVM.Guest.Budget

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest
open LeanVM.Guest.Count LeanVM.Guest.B1.LeanPcs LeanPcs

@[expose] public section

/-- The arm `i` of a dispatch, counted by its certificate at the exponents `es`. -/
def armShp (arms : List FnId) (i : ℕ) (es : List (ℕ × ℕ)) : Shp := .leaf (arms.getD i 0) es

/-! ## A level -/

/-- **Level `i`'s tree** (`lean_pcs_tree`): its cap at the cap's depth (`lean_pcs_cap_hints`, which
allocates the cap's buffer and its flags', six words and two a leaf, hints them and checks the
cap's `2^depth` nodes by `lean_pcs_cap`), and its queries' paths at its windows. Its own `HeapBuf`:
what its rows fold by, level `0`'s weights, a later level's eq table of its folds. -/
def treeShp (n i : ℕ) : Shp :=
  .node (if i = 0 then fn_idx% «lean_pcs_tree__L1_L6» else fn_idx% «lean_pcs_tree__L0_L5»)
    (if i = 0 then guest_const% EQW_0 else 2 ^ (levelFold i + 1) - 2)
    [.node (leanPcsCapHintsArms.getD (levelCapDepth n i - leanPcsCapMin) 0) (8 * 2 ^ levelCapDepth n i)
        [.leaf fn_idx% «lean_pcs_cap» [(param% lean_pcs_cap "nodes_g", 2 ^ levelCapDepth n i)]],
      armShp (if i = 0 then leanPcsQueriesArms0 else leanPcsQueriesArms) (levelWindows n i - 1)
        [(param% lean_pcs_queries "n_g", levelQueries n i)]]

/-- **Level `i` before the final one** (`lean_pcs_level`): its fold rounds at its grind, its
out-of-domain point, its positions from its squeezes, its tree. Its `HeapBuf`s: the point and the
query records. -/
def levelShp (n i : ℕ) : Shp :=
  .node (if i = 0 then fn_idx% «lean_pcs_level__L1_L6» else fn_idx% «lean_pcs_level__L0_L5»)
    (guest_const% LEAN_PCS_MU_CAP + 4 * guest_const% LIG_POS_CAP)
    [armShp leanPcsFoldArms (levelFoldGrind n i) [(param% lean_pcs_fold_rounds "rounds_g", levelFold i)],
      armShp leanPcsSqueezeArms (levelVars n i - leanPcsMuMin) [],
      armShp leanPcsPositionsArms (levelPair n i)
        [(param% level_positions "squeezes_g", levelSqueezes n i)],
      .leaf fn_idx% «is_zero» [],
      treeShp n i,
      .leaf fn_idx% «lean_pcs_power» []]

/-- **The final level**, level `i` (`lean_pcs_final`): its fold rounds, the final polynomial of
`residualVars n` variables, its positions, its tree, each query's check and the closing sumcheck.
Its `HeapBuf`s: the polynomial and the query records. -/
def finalShp (n i : ℕ) : Shp :=
  .node fn_idx% «lean_pcs_final» (2 ^ leanPcsYrCap + 4 * guest_const% LIG_POS_CAP)
    [armShp leanPcsFoldArms (levelFoldGrind n i) [(param% lean_pcs_fold_rounds "rounds_g", levelFold i)],
      armShp leanPcsMessageArms (residualVars n - 1) [],
      armShp leanPcsPositionsArms (levelPair n i)
        [(param% level_positions "squeezes_g", levelSqueezes n i)],
      treeShp n i,
      armShp leanPcsFinalFoldsArms (residualVars n - 1)
        [(param% lean_pcs_final_folds "n_g", levelQueries n i)],
      armShp leanPcsClosingArms (residualVars n - 1) []]

/-- **Level `i`'s glued claims** (`lean_pcs_glued`): its `levelVars n i` columns' weights and its
queries' residuals, by batches of `RES_BATCH`. Its `HeapBuf`s: the inverses, the row and the
out-of-domain chain. -/
def gluedShp (n i : ℕ) : Shp :=
  .node fn_idx% «lean_pcs_glued» (3 * guest_const% LEAN_PCS_MU_CAP + 1)
    [armShp leanPcsVanishArms (levelVars n i - leanPcsMuMin) [],
      .leaf fn_idx% «lean_pcs_basis_row» [(param% lean_pcs_basis_row "mu_g", levelVars n i)],
      armShp leanPcsResidualArms (levelVars n i - leanPcsMuMin)
        [(param% level_residual "batches_g", levelQueries n i / leanPcsResBatch),
          (param% level_residual "rest_g", levelQueries n i % leanPcsResBatch)],
      armShp leanPcsSlowArms (levelVars n i - leanPcsMuMin)
        [(param% lean_pcs_residual_slow "batches_g", levelQueries n i / leanPcsResBatch),
          (param% lean_pcs_residual_slow "rest_g", levelQueries n i % leanPcsResBatch)],
      .leaf fn_idx% «eq_prefix_chain» []]

/-! ## An opening proof -/

/-- The `m` levels from level `i`, an iteration of `lean_pcs_open`'s first loop each. -/
def levelsShp (n : ℕ) : ℕ → ℕ → Shp
  | 0, _ => .skip fn_idx% lean_pcs_open_loop0
  | m + 1, i => .node fn_idx% lean_pcs_open_loop0 0 [levelShp n i, levelsShp n m (i + 1)]

/-- The glued claims of the `m` levels from level `i`, an iteration of `lean_pcs_open`'s second loop
each. -/
def gluedsShp (n : ℕ) : ℕ → ℕ → Shp
  | 0, _ => .skip fn_idx% lean_pcs_open_loop1
  | m + 1, i => .node fn_idx% lean_pcs_open_loop1 0 [gluedShp n i, gluedsShp n m (i + 1)]

/-- The words of `lean_pcs_open`'s `HeapBuf`s: the shape record, the scalars, the closing point twice,
the levels' records, the running claims and the four eq chains. -/
def openHeap : ℕ :=
  guest_const% LEAN_PCS_HEAD + guest_const% LEAN_PCS_LS * leanPcsMaxLevels + leanPcsStreamCap + 2 * leanPcsMaxVars +
    guest_const% LEAN_PCS_LV * (leanPcsMaxLevels + 1) + 2 * leanPcsMaxLevels + 4 * (leanPcsMaxVars + 1)

/-- **One opening proof of `2^n` words** (`lean_pcs_open`): its shape record, level `0`, the levels after
it before the final one, the final level, the closing point's `1 +`, each level's glued claims, and
the claim's four eq chains. -/
def openShp (n : ℕ) : Shp :=
  .node fn_idx% «lean_pcs_open» openHeap
    [armShp leanPcsShapeArms (n - leanPcsMinVars) [],
      levelShp n 0,
      levelsShp n (levelCount n - 2) 1,
      finalShp n (levelCount n - 1),
      armShp leanPcsPlusOneArms (n - leanPcsMinVars) [],
      gluedsShp n (levelCount n - 1) 0,
      .leaf fn_idx% «eq_prefix_chain» [], .leaf fn_idx% «eq_prefix_chain» [],
      .leaf fn_idx% «eq_prefix_chain» [], .leaf fn_idx% «eq_prefix_chain» []]

/-! ## A claim -/

/-- **One claim's bytes read and hashed** (`lean_pcs_claim`): the root's five lanes, the elements by
pairs, the value alone at an odd size, the claim's hash and its seed's (`lean_pcs_shake` twice) over
their block pairs, and the out-of-domain point's `n` coordinates. Its `HeapBuf`s: the elements, the
message and the carries. -/
def claimShp (n : ℕ) : Shp :=
  .node fn_idx% «lean_pcs_claim»
    (guest_const% LEAN_PCS_ELEMS_CAP + guest_const% LEAN_PCS_MSG_CELLS + guest_const% LEAN_PCS_PAIRS_CAP + 1)
    (List.replicate 5 (.leaf fn_idx% «lean_pcs_lane» []) ++
      [.loop fn_idx% lean_pcs_claim_loop0 0 (n / 2 + 1)] ++
      (if n % 2 = 1 then [.leaf fn_idx% «lean_pcs_odd_value» []] else []) ++
      [.leaf fn_idx% «lean_pcs_shake» [(param% lean_pcs_shake "pairs_g", (122 + 24 * n) / 136 / 2)],
        .leaf fn_idx% «lean_pcs_shake» [(param% lean_pcs_shake "pairs_g", (90 + 24 * n) / 136 / 2)],
        .loop fn_idx% lean_pcs_claim_loop1 0 n])

/-- **One claim of `2^n` words with its opening proof** (`lean_pcs_claim_opening_proof`). Its `HeapBuf`s: the
point, the out-of-domain point and the claim's record. -/
def openingProofShp (n : ℕ) : Shp :=
  .node fn_idx% «lean_pcs_claim_opening_proof» (2 * leanPcsMaxVars + guest_const% LEAN_PCS_CLAIM_REC)
    [claimShp n, openShp n]

/-! ## A statement -/

/-- A claim's number of variables as its bytes hold it: their second byte
(`LeanPcs.Claim.encode`). -/
def claimSize (bytes : LeanVM.Protocol.Compile.Bytes) : ℕ := (bytes.getD 1 0).toNat

/-- The sizes of a raw statement's claims, each as its bytes, in order. -/
def claimSizes (claims : List LeanVM.Protocol.Compile.Bytes) : List ℕ := claims.map claimSize

/-- The claims of the sizes `ns`, an iteration of `verify_lean_pcs_statement`'s loop each. -/
def claimsShp : List ℕ → Shp
  | [] => .skip fn_idx% verify_lean_pcs_statement_loop0
  | n :: ns => .node fn_idx% verify_lean_pcs_statement_loop0 0 [openingProofShp n, claimsShp ns]

/-- **A raw statement's check** (`verify_lean_pcs_statement`) on claims of the sizes `ns`: each
claim with its opening proof, then the statement's hash. Its `HeapBuf`: the claim hashes' lanes. -/
def statementShp (ns : List ℕ) : Shp :=
  .node fn_idx% «verify_lean_pcs_statement» (5 * guest_const% LEAN_PCS_MAX_CLAIMS)
    [claimsShp ns, .leaf fn_idx% «lean_pcs_statement» []]

end
end LeanVM.Guest.Budget
