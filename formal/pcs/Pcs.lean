module

public import Pcs.RingVerifier
public import Pcs.Rom.SpecRules.CommitStack
public import Pcs.Whir.Complete.OpeningProof
public import Pcs.Whir.Fast.Erasure
public import Pcs.Whir.Sound.Cut
public import Pcs.Whir.Sound.StackA

/-! # The polynomial commitment scheme

Stacked WHIR with ring switching, the opening leanVM's verifier runs (`Pcs/Statement/`), its
completeness (`Pcs/Whir/Complete/`) and its round-by-round knowledge soundness by list decoding
(`Pcs/Whir/Sound/`). `pcs` states no end theorem of its own; leanVM's (`zkvm`) are proved from these.
-/
