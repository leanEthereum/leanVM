import XmssAsm.Witness.X64

/-!
`lake env lean --run run/check-witness-layout-x64.lean ELF`: whether the layout that
`checkLinkedElfX64` finds in `ELF` is the committed `lay` of `XmssAsm/Witness/X64.lean`.
`run/xmss-check.sh` runs it on the library the witness names (`libxmss_wrap_all_x86_64.so`), so a
change that moves the linked code fails here until the witness takes the new layout.
-/

open NativeRustcX64.BinaryBridge XmssAsm.Witness.X64

def main (args : List String) : IO UInt32 := do
  let [path] := args
    | IO.eprintln "usage: check-witness-layout-x64.lean ELF"; return 2
  match checkLinkedElfX64 spec (← IO.FS.readBinFile path) with
  | .error e => IO.eprintln s!"FAIL {path}: {e}"; return 1
  | .ok found =>
    if found == lay then
      IO.println s!"{path}: the layout of XmssAsm.Witness.X64.lay"; return 0
    IO.eprintln s!"FAIL {path}: the checker finds\n{reprStr found}\nand XmssAsm.Witness.X64.lay is\n{reprStr lay}"
    return 1
