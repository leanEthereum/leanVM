import Guest.Fast.GLanesCheck
import Guest.Fast.XmssTablesCheck
import Guest.Fast.SpWotsTablesCheck
import Guest.Fast.WhirTablesCheck
import Guest.Fast.PreTable

/-! **The kernel-checked tables of the decoder's readers read the templates alone.** The checks
of `Fast/*TablesCheck.lean` evaluate the template generators in the kernel (`WhirTablesCheck` most
of a minute), and a module is rebuilt whenever what a module it imports exports changes. So they
import the literal tables, the numbers they are checked against (`Fast/Numbers.lean`), the
templates (`Functions/Sig/XmssT`, `Functions/Sig/SpWotsT` with its layout `SpWotsLayout`, which reads the arms'
starts off the shared codeword's `WotsSound`, `Functions/Whir/InterfaceW`), the functions' indices
(`Fast/FunctionNames`) and their preconditions (`Fast/PreTable`, over
`Fast/PreSig` and the certificates' data), not the readers (`Fast/Xmss`, `Sphincs`, `Whir`) or the
precondition's test (`Fast/PreTest`), the lemmas proving the numbers equal to the generators
(`Fast/Wots`, `SpWots`, `LogG`), the checker (`CheckSound`), the
replay (`Located/`), the schemes' soundness, `verify_sub`'s, `main`'s, the cost compiler or the
statement's end: an edit there rebuilds no table. This module, which imports the five checks, fails
to build if their imports reach any of those. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let forbidden := [`Guest.Fast.Xmss, `Guest.Fast.Sphincs, `Guest.Fast.Whir,
    `Guest.Fast.Wots, `Guest.Fast.SpWots, `Guest.Fast.LogG,
    `Guest.Fast.Common, `Guest.Fast.PreTest, `Guest.CheckSound,
    `Guest.Located, `Guest.Functions.Sig.XmssSegSound, `Guest.Functions.Sig.XmssLoop2,
    `Guest.Functions.Sig.SphincsSound,
    `Guest.Functions.VerifySub, `Guest.Functions.Main.SoundV, `Guest.Functions.Main.Interface,
    `Zkvm.Cost, `Guest.Cost, `Guest.End, `Guest.EndFinal, `Guest.Statement.Theorems,
    `Guest.Statement.Corollaries,
    `Snark.Statement.Theorems, `Zkvm.Statement.Theorems, `Zkvm.Statement.Corollaries, `Pcs.Statement.Theorems,
    `LeanXmss.Statement.Theorems, `Sphincs.Statement.Theorems, `LeanDa.Statement.Theorems]
  let reached := (← getEnv).header.moduleNames.filter fun m ↦
    forbidden.any (·.isPrefixOf m) || ((`Cost).isPrefixOf m && !(`Cost.Statement).isPrefixOf m)
  unless reached.isEmpty do
    throwError m!"the decoder's table checks import {reached.toList}: keep the functions they \
      evaluate in modules that do not (see `Guest/Fast/Firewall.lean`)"
