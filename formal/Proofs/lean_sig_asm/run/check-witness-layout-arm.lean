import XmssAsm.Witness.Arm

/-!
`lake env lean --run run/check-witness-layout-arm.lean ELF`: whether the layout that
`checkLinkedElfArm` finds in `ELF` is the committed `lay` of `XmssAsm/Witness/Arm.lean`.
`run/xmss-check.sh` runs it on the library the witness names (`libxmss_wrap_all_aarch64.so`), so a
change that moves the linked code fails here until the witness takes the new layout.
-/

open NativeRustcArm.BinaryBridge XmssAsm.Witness.Arm

def main (args : List String) : IO UInt32 := do
  let [path] := args
    | IO.eprintln "usage: check-witness-layout-arm.lean ELF"; return 2
  match checkLinkedElfArm spec (← IO.FS.readBinFile path) with
  | .error e => IO.eprintln s!"FAIL {path}: {e}"; return 1
  | .ok found =>
    if found == lay then
      IO.println s!"{path}: the layout of XmssAsm.Witness.Arm.lay"; return 0
    IO.eprintln s!"FAIL {path}: the checker finds\n{reprStr found}\nand XmssAsm.Witness.Arm.lay is\n{reprStr lay}"
    return 1
