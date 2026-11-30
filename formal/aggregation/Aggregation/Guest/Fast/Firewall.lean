import Aggregation.Guest.Fast.GLanesCheck
import Aggregation.Guest.Fast.XmssTablesCheck
import Aggregation.Guest.Fast.SpWotsTablesCheck
import Aggregation.Guest.Fast.WhirTablesCheck
import Aggregation.Guest.Fast.PreTable

/-! **The kernel-checked tables of the decoder's readers read the templates alone.** The checks
of `Fast/*TablesCheck.lean` evaluate the template generators in the kernel (`WhirTablesCheck` most
of a minute), and a module is rebuilt whenever what a module it imports exports changes. So they
import the literal tables, the numbers they are checked against (`Fast/Numbers.lean`), the
templates (`B1/Sig/XmssT`, `B1/Sig/SpWotsT` with its layout `SpWotsLayout`, which reads the arms'
starts off the shared codeword's `WotsSound`, `B1/Whir/InterfaceW`), the functions' indices
(`Fast/FunctionNames`) and their preconditions (`Fast/PreTable`, over
`Fast/PreSig` and the certificates' data), not the readers (`Fast/Xmss`, `Sphincs`, `Whir`) or the
precondition's test (`Fast/PreTest`), the lemmas proving the numbers equal to the generators
(`Fast/Wots`, `SpWots`, `LogG`), the checker (`CheckSound`), the
replay (`Located/`), the schemes' soundness, `verify_sub`'s, `main`'s, the cost compiler or the
statement's end: an edit there rebuilds no table. This module, which imports the five checks, fails
to build if their imports reach any of those. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let forbidden := [`Aggregation.Guest.Fast.Xmss, `Aggregation.Guest.Fast.Sphincs, `Aggregation.Guest.Fast.Whir,
    `Aggregation.Guest.Fast.Wots, `Aggregation.Guest.Fast.SpWots, `Aggregation.Guest.Fast.LogG,
    `Aggregation.Guest.Fast.Common, `Aggregation.Guest.Fast.PreTest, `Aggregation.Guest.CheckSound,
    `Aggregation.Guest.Located, `Aggregation.Guest.B1.Sig.XmssSegSound, `Aggregation.Guest.B1.Sig.XmssLoop2,
    `Aggregation.Guest.B1.Sig.SphincsSound,
    `Aggregation.Guest.B1.VerifySub, `Aggregation.Guest.B1.Main.SoundV, `Aggregation.Guest.B1.Main.Interface,
    `Snark.Cost, `Aggregation.Cost, `Aggregation.Guest.End, `Aggregation.Guest.EndFinal, `Aggregation.Statement.Theorems,
    `Aggregation.Statement.Corollaries,
    `Snark.Statement.Theorems, `Pcs.Statement.Theorems,
    `LeanXmss.Statement.Theorems, `Sphincs.Statement.Theorems, `LeanDa.Statement.Theorems]
  let reached := (← getEnv).header.moduleNames.filter fun m ↦
    forbidden.any (·.isPrefixOf m) || ((`Cost).isPrefixOf m && !(`Cost.Statement).isPrefixOf m)
  unless reached.isEmpty do
    throwError m!"the decoder's table checks import {reached.toList}: keep the functions they \
      evaluate in modules that do not (see `Aggregation/Guest/Fast/Firewall.lean`)"
