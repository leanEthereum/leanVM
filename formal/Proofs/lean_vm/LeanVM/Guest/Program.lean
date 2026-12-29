/-
  LeanVM.Guest.Program

  The guest program: its functions with the `Const` instances each reaches.
-/

module

public import LeanVM.Guest.Program.AggregationNode
public import LeanVM.Dsl.Program

/-!
# The guest's function list

`program` names each function the guest reaches, with its instances: the roots (`roots`), and the specializations
they reach, each built from its family (`families`, `Dsl.Program.close`). A new root or family must be listed here; a
new instance of a listed family, as a changed table of shapes makes, is found.
-/

namespace LeanVM.Guest.Program

open LeanVM.Dsl

@[expose] public section

/-- The guest's roots: `main`, then the functions without compile-time parameters that are not inlined, in the order
of their sections (the compiler's roots). -/
def roots : List (String × GFn) := [
  ("main", main),
  ("is_zero", isZero),
  ("exponent_tables", exponentTables),
  ("g_power_of_word", gPowerOfWord),
  ("assert_small_g_power", assertSmallGPower),
  ("eq_prefix_chain", eqPrefixChain),
  ("eq_prefix_chain_rev", eqPrefixChainRev),
  ("rs_eq_run", rsEqRun),
  ("plain_round", plainRound),
  ("lean_pcs_absorb_pair", leanPcsAbsorbPair),
  ("lean_pcs_absorb", leanPcsAbsorb),
  ("lean_pcs_shake", leanPcsShake),
  ("lean_pcs_lane", leanPcsLane),
  ("lean_pcs_reverse", leanPcsReverse),
  ("lean_pcs_element", leanPcsElement),
  ("lean_pcs_pair", leanPcsPair),
  ("lean_pcs_odd_value", leanPcsOddValue),
  ("lean_pcs_ood_coordinate", leanPcsOodCoordinate),
  ("lean_pcs_claim", leanPcsClaim),
  ("lean_pcs_pack", leanPcsPack),
  ("lean_pcs_statement", leanPcsStatement),
  ("verify_bus_gkr", verifyBusGkr),
  ("shared_selector_tables", sharedSelectorTables),
  ("verify_tables", verifyTables),
  ("keccak_claims", keccakClaims),
  ("verify_keccak", verifyKeccak),
  ("ring_switch_target", ringSwitchTarget),
  ("ring_switch_weight", ringSwitchWeight),
  ("certify_placement", certifyPlacement),
  ("selector_tables", selectorTables),
  ("check_opening_terminal", checkOpeningTerminal),
  ("verify_sub", verifySub),
  ("lean_pcs_leaf0", leanPcsLeaf0),
  ("lean_pcs_leaf1", leanPcsLeaf1),
  ("lean_pcs_same_digest", leanPcsSameDigest),
  ("lean_pcs_cap_node", leanPcsCapNode),
  ("lean_pcs_cap", leanPcsCap),
  ("lean_pcs_power", leanPcsPower),
  ("lean_pcs_final", leanPcsFinal),
  ("lean_pcs_basis_row", leanPcsBasisRow),
  ("lean_pcs_glued", leanPcsGlued),
  ("lean_pcs_open", leanPcsOpen),
  ("sp_layer", spLayer),
  ("statement_digest", statementDigest),
  ("list_split", listSplit),
  ("claim_list_digest", claimListDigest),
  ("claim_list_chain", claimListChain),
  ("claim_list_tail", claimListTail),
  ("child_claim_list_digest", childClaimListDigest),
  ("child_claim_list_any", childClaimListAny),
  ("child_claim_list_mono", childClaimListMono),
  ("lean_pcs_claim_opening_proof", leanPcsClaimOpeningProof),
  ("verify_lean_pcs_statement", verifyLeanPcsStatement),
  ("da_verify", daVerify),
  ("da_weights", daWeights),
  ("da_pad", daPad),
  ("da_padding", daPadding),
  ("da_verify_blob", daVerifyBlob),
  ("da_verify_cell", daVerifyCell),
  ("da_vector", daVector),
  ("da_column_offsets", daColumnOffsets),
  ("aggregate_claims", aggregateClaims)]

/-- The families of the specializations the roots reach, each by its number of compile-time arguments. -/
def families : List LeanVM.Dsl.Program.Family := [
  .of1 eqPrefixRun, .of1 eqPrefixRunRev, .of1 rsEqRows, .of1 leanPcsShakeTail, .of1 gkrLayers, .of2 gkrLastLayers,
  .of2 gkrLayer, .of1 selPartialNibble, .of1 paddingWeight, .of1 plusOneRun, .of1 blockSelector, .of1 indexMle,
  .of1 blockSelectorTab, .of1 keccakLayer, .of1 keccakPlainRounds, .of1 columnSelector, .of2 log2CeilInTheExponent,
  .of1 squeezePointFrom, .of1 openStacked, .of2 levelPositions, .of8 levelQueries, .of2 openingMessage,
  .of1 foldFinalMsg, .of1 levelResidual, .of3 levelResidualSlow, .of2 decodeQueryWindows, .of1 verifyMerkleCap,
  .of4 openingQueries, .of1 finalFolds, .of3 levelResidualSum, .of3 openingFirst, .of2 level0Row, .of2 level0Rows,
  .of3 residualQuerySlow, .of1 leanPcsFoldRounds, .of2 leanPcsTree, .of1 leanPcsFinalFolds, .of1 leanPcsClosing,
  .of1 leanPcsCapHints, .of2 leanPcsQueries, .of2 leanPcsPath, .of1 shakeWindow, .of1 shakePart,
  .of1 leanPcsVanishInvs, .of2 leanPcsResidualSlow, .of1 leanPcsShape, .of2 leanPcsLevel, .of1 claimListLast,
  .of1 childClaimListLast, .of1 childClaimListMonoLast, .of2 daLevels, .of2 daExpand, .of3 daFactors,
  .of1 batchSumcheck]

/-- **The guest's functions**: each root, followed by the specializations it reaches first (`Program.close`). A
function, so that the guest is elaborated when a tool asks for it, not when a program importing this module starts. -/
def program (_ : Unit := ()) : List (String × List GFn) :=
  match LeanVM.Dsl.Program.close roots families with
  | .ok p => p
  | .error e => panic! e

end
end LeanVM.Guest.Program
