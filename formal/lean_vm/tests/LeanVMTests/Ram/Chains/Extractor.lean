import LeanVMTests.Ram.Chains.FastLib
import LeanVM.Cost.AS.Top

/-!
# Tests: `ram_compile` on the extractor's chains

Slices of `Cost/Extractor/` (the transcript's sorted maps and index, the replay's pure parts, the
layout, the runner) and of `Cost/AS/` (Newton's one-error decoding, Keccak-256 through the
replay's index, the descent's stack), under fresh names, their callees compiled on demand.
-/

namespace LeanVMTests.Ram.Chains

attribute [local instance] lexOrd

open LeanVM.Cost LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Semantics
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Cost.Extractor
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Sound.Newton LeanVM.Protocol.EndToEnd.Sound

ram_rewrite LeanVM.Cost.ExtractorRewrites.shiftedEntryDegree?_eq
ram_rewrite placement_index_eq
ram_rewrite keccakRound_shared
ram_rewrite executeWith_shared
ram_rewrite LeanVM.Cost.AS.versionTag_eq

/-! ## `Cost/Extractor/` -/

ram_compile compareLexC := @List.compareLex.{0}
ram_compile bytesBeqC := @List.beq UInt8 _
ram_compile searchPreC := @searchIn (List UInt64 × ℕ) Hits _
ram_compile insertPreC := @SortedMap.insert (List UInt64 × ℕ) Hits _ _ _
ram_compile getPreC := @SortedMap.get? (List UInt64 × ℕ) Hits _
ram_compile transcriptIndexC := transcriptIndex
ram_compile commitPureC := commitPure
ram_compile placementsOfC := placementsOf
ram_compile ladderC := LeanVM.Parameters.Whir.ladder
ram_compile buildLayoutLiteC := buildLayoutLite
ram_compile novelInvC := novelInv
ram_compile runWithTablesC := runWithTables

/-! ## `Cost/AS/` -/

ram_compile decode1KC := decode1K
ram_compile hashMC := LeanVM.Cost.AS.hashM
ram_compile stackAC := stackA

/--
info: insertPreC.costSpec : ∀ (P : MachineProgram),
  Includes P insertPreC.costDeps →
    ∀ (m : SortedMap (List UInt64 × FnId) Hits) (k : List UInt64 × FnId) (v : Hits),
      LeanVM.Ram.RunsBody P insertPreC.costIdx [encodeValue m, encodeValue k, encodeValue v]
        (encodeValue (m.insert k v)) (insertPreC.price m k v)
-/
#guard_msgs (whitespace := lax) in
#check @insertPreC.costSpec
/--
info: transcriptIndexC.costSpec : ∀ (P : MachineProgram),
  Includes P transcriptIndexC.costDeps →
    ∀ (T : List (Common.PermutationQuery KeccakState × KeccakState)) (L : FnId),
      LeanVM.Ram.RunsBody P transcriptIndexC.costIdx [encodeValue T, encodeValue L] (encodeValue
        (transcriptIndex T L))
        (transcriptIndexC.price T L)
-/
#guard_msgs (whitespace := lax) in
#check @transcriptIndexC.costSpec
/--
info: runWithTablesC.costSpec : ∀ (P : MachineProgram),
  Includes P runWithTablesC.costDeps →
    ∀ (tabs : Option (Array (FnId × FnId) × Array (FnId × FnId) × Registers K × FnId)) (prog :
      LeanIsaProgram)
      (input : PublicInput) (layout : LayoutLite) (q : Vector K (2 ^ layout.stackLog)),
      LeanVM.Ram.RunsBody P runWithTablesC.costIdx
        [encodeValue tabs, encodeValue prog, encodeValue input, encodeValue layout, encodeValue q]
        (encodeValue (runWithTables tabs prog input layout q)) (runWithTablesC.price tabs prog input
          layout q)
-/
#guard_msgs (whitespace := lax) in
#check @runWithTablesC.costSpec
/--
info: decode1KC.costSpec : ∀ (P : MachineProgram),
  Includes P decode1KC.costDeps →
    ∀ (d : FnId) (pts : List (K × E)),
      LeanVM.Ram.RunsBody P decode1KC.costIdx [encodeValue d, encodeValue pts] (encodeValue
        (decode1K d pts))
        (decode1KC.price d pts)
-/
#guard_msgs (whitespace := lax) in
#check @decode1KC.costSpec
/--
info: hashMC.costSpec : ∀ (P : MachineProgram),
  Includes P hashMC.costDeps →
    ∀ (M : SortedMap (List UInt64) KeccakState) (m : Bytes),
      LeanVM.Ram.RunsBody P hashMC.costIdx [encodeValue M, encodeValue m] (encodeValue (AS.hashM M
        m))
        (hashMC.price M m)
-/
#guard_msgs (whitespace := lax) in
#check @hashMC.costSpec
/--
info: stackAC.costSpec : ∀ (P : MachineProgram),
  Includes P stackAC.costDeps →
    ∀ (μ : FnId) (VA : AV),
      LeanVM.Ram.RunsBody P stackAC.costIdx [encodeValue μ, encodeValue VA] (encodeValue (stackA μ
        VA))
        (stackAC.price μ VA)
-/
#guard_msgs (whitespace := lax) in
#check @stackAC.costSpec

end LeanVMTests.Ram.Chains
