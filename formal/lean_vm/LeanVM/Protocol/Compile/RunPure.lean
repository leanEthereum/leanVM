/-
  LeanVM.Protocol.Compile.RunPure

  The verifier program run with every permutation answered by `default` (`Compile.runPure`), and
  the layout and rate a stream announces (`Verifier.announcedLayoutAndRate`), both in
  `Statement/Verifier/Lib.lean`, where the extractor's budget reads them.
-/

module

public import Common.FieldBridge
import Statement.Verifier.Lib
