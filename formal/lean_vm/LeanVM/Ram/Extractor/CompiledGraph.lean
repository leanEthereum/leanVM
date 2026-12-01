module

public import LeanVM.Ram.Extractor.GraphLib

/-!
# The fast extractor compiled: the store of the sponge graph, Keccak-f

EthLib's code at the dictionary's instance (`Ram/Tables/SpongeStore.lean`), compiled as it is
with the registrations of `Ram/Extractor/GraphLib.lean`: the key of a node (`key256`), the replay
of a transcript into the store (`transcriptGraphOn256`), its first forward answers
(`forward256`), the message of a digest and a length (`preimage256`), and Keccak-f[1600]
(`keccakF`) for the run's checks.
-/

namespace LeanVM.Ram.Extractor

open EthLib.Cryptography.Hash.Keccak

@[expose] public section

ram_compile key256C := key256

ram_compile transcriptGraphOn256C := transcriptGraphOn256 (M := Dict)

ram_compile forward256C := forward256 (M := Dict)

ram_compile preimage256C := preimage256 (M := Dict)

ram_measure keccakF.roundsFrom := fun i _ ↦ ROUNDS - i

ram_compile keccakFC := keccakF

end

end LeanVM.Ram.Extractor
