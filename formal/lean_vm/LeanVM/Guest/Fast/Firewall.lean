import LeanVM.Guest.Fast.GLanesCheck
import LeanVM.Guest.Fast.XmssTablesCheck
import LeanVM.Guest.Fast.SpWotsTablesCheck
import LeanVM.Guest.Fast.WhirTablesCheck

/-! **The kernel-checked tables of the decoder's readers read the templates alone.** The checks
of `Fast/*TablesCheck.lean` evaluate the template generators in the kernel (`WhirTablesCheck` most
of a minute), and a module is rebuilt whenever what a module it imports exports changes. So they
import the literal tables, the numbers they are checked against (`Fast/Numbers.lean`), the
templates (`B1/Sig/XmssT`, `B1/Sig/SpWotsT` with its layout `SpWotsLayout`, which reads the arms'
starts off the shared codeword's `WotsSound`, `B1/Whir/InterfaceW`) and the functions' indices
(`Fast/FunctionNames`), not the readers (`Fast/Xmss`, `Sphincs`, `Whir`), the lemmas proving the
numbers equal to the generators (`Fast/Wots`, `SpWots`, `LogG`), the replay (`Located/`), the schemes' soundness, `verify_sub`'s, `main`'s, the compiler (`LeanVM.Ram`) or the
statement's end: an edit there rebuilds no table. This module, which imports the four checks, fails
to build if their imports reach any of those. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let forbidden := [`LeanVM.Guest.Fast.Xmss, `LeanVM.Guest.Fast.Sphincs, `LeanVM.Guest.Fast.Whir,
    `LeanVM.Guest.Fast.Wots, `LeanVM.Guest.Fast.SpWots, `LeanVM.Guest.Fast.LogG,
    `LeanVM.Guest.Fast.Common, `LeanVM.Guest.Located, `LeanVM.Guest.B1.Sig.XmssSegSound, `LeanVM.Guest.B1.Sig.XmssLoop2,
    `LeanVM.Guest.B1.Sig.SphincsSound,
    `LeanVM.Guest.B1.VerifySub, `LeanVM.Guest.B1.Main.SoundV, `LeanVM.Guest.B1.Main.Interface,
    `LeanVM.Ram, `LeanVM.Guest.End, `LeanVM.Guest.EndDecode, `LeanVM.Guest.EndFinal, `Statement.Theorems,
    `Statement.Corollaries]
  let reached := (← getEnv).header.moduleNames.filter fun m ↦ forbidden.any (·.isPrefixOf m)
  unless reached.isEmpty do
    throwError m!"the decoder's table checks import {reached.toList}: keep the functions they \
      evaluate in modules that do not (see `LeanVM/Guest/Fast/Firewall.lean`)"
