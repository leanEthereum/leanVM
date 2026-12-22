rodata-contracts-sites.json: the runtime sites' (lane B) entries for rodata-contracts.json, to be appended to its
"contracts" list when lane A's rodata.sh (prover-fv/a-rodata) joins this branch. None is marked clean: the sites'
constants are stated by `gPowersConst`, `fillConst` and `mleConst` (Proofs/lean_prover_asm/ProverAsm/Runtime), not in a
`Statement/**` table list, which rodata-closure.py reads.
