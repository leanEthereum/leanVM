import Statement.LeanXmss
import Statement.Fast.Keccak
import LeanVM.Cli.Common

/-!
# `scheme-vectors`: EthLib's test vectors on the statement's leanXMSS, compiled

`lake exe scheme-vectors` runs the statement's leanXMSS (`Statement/LeanXmss.lean`, over
Keccak-f[1600] in `Id`) on its EthLib test vectors as the crate vendors them
(`lean_xmss/tests/lean_xmss/ethlib` under this repository's `crates`, `../../crates`; the first
argument overrides it):

* by default, verification (`verify`) and the signature's leaf index (`signature_index`);
* with `--xmss-sign`, key generation and signing (`key_gen`, `sign`): slow (a key builds a tree
  of `2^16` one-time keys), so run by hand.

A case whose output is `null` is an input the crate rejects for its length: the statement's
scheme takes values of fixed sizes, so it is skipped. The exit code is `0` when every case passes.
Not a proof: evidence that the statement's scheme is the crate's.
-/

open HashSig LeanVM.Cli

namespace SchemeVectors

/-- The bytes of a hexadecimal string, `0x` first. -/
def hexBytes (s : String) : List Nat :=
  let rec go : List Char → List Nat
    | a :: b :: rest => (16 * (hexDigit? a).getD 0 + (hexDigit? b).getD 0) :: go rest
    | _ => []
  go ((s.drop 2).toString.toList)

/-- A field of a case's YAML: `key: value`, the quotes dropped. -/
def field (text : String) (key : String) : Option String :=
  (text.splitOn "\n").findSome? fun line =>
    let t := line.trimAscii.toString
    if t.startsWith (key ++ ": ") then
      some (((t.drop (key.length + 2)).toString.replace "'" "").replace "\"" "")
    else none

/-- The bytes as a byte array. -/
def byteArray (bytes : List Nat) : ByteArray := ⟨(bytes.map Nat.toUInt8).toArray⟩

/-- A leanXMSS public key: the root, then the parameter (EthLib's `decodePublicKey`). -/
def publicKeyOf (bytes : List Nat) : Option EthLib.Cryptography.Xmss.PublicKey :=
  (EthLib.Cryptography.Xmss.decodePublicKey (byteArray bytes)).toOption

/-- A leanXMSS signature (`sign/format.md`): the 4-byte leaf index, then the bottom and top
layers, each a randomizer, 58 chain values and 16 siblings (EthLib's `decodeSignature`). -/
def xmssSignatureOf (bytes : List Nat) : Option EthLib.Cryptography.Xmss.Signature :=
  (EthLib.Cryptography.Xmss.decodeSignature (byteArray bytes)).toOption

/-- A case's verdict. -/
inductive Verdict where
  | pass | fail | skip

/-- Runs one case of a kind on its YAML. -/
def runCase (kind : String) (text : String) : Verdict := Id.run do
  let some output := field text "output" | return .fail
  if output == "null" then return .skip
  let bytes (key : String) : List Nat := hexBytes ((field text key).getD "")
  match kind with
  | "xmss/key_gen" =>
    let key := (Id.run (EthLib.Cryptography.Xmss.keyGenWith (LeanXmss.xmssHash (m
        := Id) LeanVM.Semantics.keccakF1600)
      (LeanXmss.lanesOfBits (bitsLE 256 (bytes "seed"))))).1
    return if some key == publicKeyOf (hexBytes output) then .pass else .fail
  | "xmss/sign" =>
    let (_, secretKey) := Id.run (EthLib.Cryptography.Xmss.keyGenWith
      (LeanXmss.xmssHash (m := Id) LeanVM.Semantics.keccakF1600)
      (LeanXmss.lanesOfBits (bitsLE 256 (bytes "seed"))))
    let index := (field text "leaf_index").bind String.toNat? |>.getD 0
    let signature := (Id.run (EthLib.Cryptography.Xmss.signWith
      (LeanXmss.xmssHash (m := Id) LeanVM.Semantics.keccakF1600) secretKey (UInt32.ofNat index)
      (LeanXmss.lanesOfBits (bitsLE 256 (bytes "message"))))).1.toOption
    return if signature == xmssSignatureOf (hexBytes output) then .pass else .fail
  | "xmss/verify" =>
    let ok := match publicKeyOf (bytes "public_key"), xmssSignatureOf (bytes "signature") with
      | some key, some signature => LeanXmss.verifyWithKeccak key
          (LeanXmss.lanesOfBits (bitsLE 256 (bytes "message"))) signature
      | _, _ => false
    return if ok == (output == "true") then .pass else .fail
  | "xmss/signature_index" =>
    let sig := bytes "signature"
    if sig.length != 2404 then return .skip
    let index := (EthLib.Cryptography.Xmss.signatureIndex (byteArray sig)).toOption
    return if index.map (·.toNat) == output.toNat? then .pass else .fail
  | _ => return .fail

end SchemeVectors

open SchemeVectors in
/-- The driver: every case of every kind, in order. -/
def main (args : List String) : IO UInt32 := do
  let crates : System.FilePath := (args.filter (!·.startsWith "--")).headD "../../crates"
  let vectors (scheme : String) : System.FilePath :=
    crates / s!"lean_{scheme}" / "tests" / s!"lean_{scheme}" / "ethlib"
  let kinds := ["xmss/verify", "xmss/signature_index"] ++
    (if args.contains "--xmss-sign" then ["xmss/key_gen", "xmss/sign"] else [])
  let mut failed := 0
  let mut passed := 0
  let mut skipped := 0
  for kind in kinds do
    let (scheme, handler) := match kind.splitOn "/" with
      | [scheme, handler] => (scheme, handler)
      | _ => (kind, "")
    let dir := vectors scheme / handler
    let entries ← dir.readDir
    let cases := (entries.map (·.fileName)).qsort (· < ·)
    for name in cases do
      let file := dir / name / "data.yaml"
      unless ← file.pathExists do continue
      let text ← IO.FS.readFile file
      let start ← IO.monoMsNow
      let verdict := runCase kind text
      let ms := (← IO.monoMsNow) - start
      match verdict with
      | .pass => passed := passed + 1; IO.println s!"{kind}/{name}: ok ({ms} ms)"
      | .skip => skipped := skipped + 1; IO.println s!"{kind}/{name}: skipped (an input of another length)"
      | .fail => failed := failed + 1; IO.println s!"{kind}/{name}: FAILED"
      (← IO.getStdout).flush
  IO.println s!"{passed} passed, {failed} failed, {skipped} skipped"
  return if failed == 0 && passed > 0 then 0 else 1
