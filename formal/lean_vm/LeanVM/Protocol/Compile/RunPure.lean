/-
  LeanVM.Protocol.Compile.RunPure

  The verifier program run with every permutation answered by `default` (`Compile.runPure`), and
  the layout and rate a stream announces (`Verifier.announcedLayoutAndRate`), both in
  `Functional/Verifier/Lib.lean`, where the extractor's budget reads them.
-/

module

import Functional.Verifier.Lib
public import CompPoly.Fields.Binary.BF64
