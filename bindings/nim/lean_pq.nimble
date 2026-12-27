mode = ScriptMode.Verbose

from std/os import quoteShell
from std/strutils import startsWith

packageName   = "lean_pq"
version       = "0.27.0" # x-release-please-version
author        = "The leanVM contributors"
description   = "leanXMSS and leanSPHINCS post-quantum signatures, leanPCS, and their recursive aggregation"
license       = "MIT or Apache License 2.0"
# Nimble's default file selection would leave the header out. The first build downloads the
# native archive into `native/` (lean_pq/abi.nim).
installFiles  = @["lean_pq.nim"]
installDirs   = @["lean_pq", "include"]

requires "nim >= 2.4.4"
requires "results"

taskRequires "test", "unittest2"

task test, "Run the tests under refc and orc":
  # Passes on lean_pq/abi.nim's archive switches, as in `nimble test -d:leanPqNativeDir=DIR`.
  var archive = ""
  for param in commandLineParams:
    if param.startsWith("-d:leanPqNative") or param.startsWith("--define:leanPqNative"):
      archive.add " " & quoteShell(param)
  for mm in ["refc", "orc"]:
    exec "nim c -r -d:release --mm:" & mm & archive & " --nimcache:nimcache/" & mm &
      " --outdir:nimcache tests/test_lean_pq.nim"
