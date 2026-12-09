/-
  LeanVM.Guest.CoreMode.CertLit

  `core_cert%`, `cert_in%` and `sig_in%`: the declarations `scripts/core-mode/certs.py` writes for
  each routed function, written once here so that the generated modules state them in one line.
-/

module

public meta import Lean.Elab.Command
public import LeanVM.Guest.KernelLit
public import LeanVM.Guest.CoreMode.ListLit

/-!
# A routed function's certificate in one line

`core_cert% «k» «p» i [«m₀», …]` (`nz` before the list when its residuals are its walk's) is

* `noncomputable def «k».modeCert : Mode.Cert := ⟨envC, funC, code.chunks.flatten⟩`;
* `kernel_rfl «k».modeSigs : «k».modeCert.E.sigs = CoreMode.sigTrie [«m₀».csigT, …]` (the callees' data-only
  signatures);
* `noncomputable def «k».ce`, the certificate with its facts (`EndExec.CertE`), its core data the
  `i`-th of pack `p`'s.

`cert_in% «k» «p» i` is `theorem «k».modeCert_in`: the certificate is the `i`-th of pack `p`'s,
which are among `CoreMode.coreCerts` (`CorePack.«p».ces_in`). `sig_in% «k»` is `⟨_, Fn.«k».modeCert_in, rfl, rfl, rfl⟩`: a
callee's signature is a certificate's among them. Unhygienic: each expands to the text the generator
wrote before, its names resolved where it is written, so its elaboration is the same.
-/

public section

open Lean in
/-- `k`'s declaration named `k.s`. -/
meta def LeanVM.Guest.CertLit.dot (k : TSyntax `ident) (s : Name) : TSyntax `ident :=
  mkIdent (k.getId ++ s)

open LeanVM.Guest.CertLit in
set_option hygiene false in
/-- `core_cert% «k» «p» i [nz] [«m₀», …]`: `k`'s certificate, its callees' signatures and its facts. -/
macro "core_cert% " k:ident p:ident i:num nz:("nz")? "[" ms:ident,* "]" : command => do
  let sigs := ms.getElems.map (dot · `csigT)
  let ok := Lean.mkIdent (`ModePack ++ p.getId ++ `coreFns_ok)
  let nzT ← if nz.isSome then `(nzOnly_of (j := idx) (by decide +kernel)) else `(nzOnly_nil rfl)
  `(noncomputable def $(dot k `modeCert) : Mode.Cert := ⟨envC, funC, code.chunks.flatten⟩
    kernel_rfl $(dot k `modeSigs) : $(dot k `modeCert).E.sigs = CoreMode.sigTrie [$sigs,*]
    noncomputable def $(dot k `ce) : EndExec.CertE CoreMode.hcTab CoreMode.coreNzs CoreMode.tsigAll :=
      ⟨modeCert, cfun, $ok _ (list_mem% $i), ⟨Mode.staticB_of_flat (by decide +kernel), rfl, rfl⟩, rfl, rfl, rfl, fnSpecC,
        by decide +kernel,
        Mode.fnLink_of code_mem rfl rfl rfl, termOk_of_J tie.1 (by decide +kernel), $nzT, rfl, rfl⟩)

open LeanVM.Guest.CertLit in
set_option hygiene false in
/-- `cert_in% «k» «p» i`: `k`'s certificate, the `i`-th of pack `p`'s, is among the core route's. -/
macro "cert_in% " k:ident p:ident i:num : command => do
  let ces := Lean.mkIdent (`CorePack ++ p.getId ++ `ces_in)
  `(theorem $(dot k `modeCert_in) : $(dot k `modeCert) ∈ CoreMode.coreCerts := $ces $(dot k `ce) (list_mem% $i))

set_option hygiene false in
/-- `sig_in% «k»`: `k`'s signature is a certificate's among the core route's. -/
macro "sig_in% " k:ident : term =>
  `(⟨_, $(Lean.mkIdent (`Fn ++ k.getId ++ `modeCert_in)), rfl, rfl, rfl⟩)

end
