module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsCall
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispPre

/-!
# `step_sums`' sums dispatch: the call entry's lemmas

The site-generic lemmas at a dispatch's call entry (`pubW_off`, `PubKeep.rtAt`, `PubKeep.tls`,
`stack_entry`) are `Mid.DispPre`'s; this module joins them to the sums site's calls (`SumsCall`)
for `SumsMemAt` and `SumsJob`.
-/
