module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyLayer
public import Bridge.NativeRustcVmX64.Code.Vm.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.VerifyLayer

/-! Symbolic blocks of the pinned x86-64 layer. Region 0 includes the outgoing return
slot at offset 0, the 3912-byte frame, and the incoming return address. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVmX64.Transcript

@[expose] public section

abbrev frameBytes : Nat := 3920

/-- The nonvolatile registers pushed by the prologue. -/
def slots : Slots :=
  [(3912, .rbp), (3904, .r15), (3896, .r14), (3888, .r13), (3880, .r12), (3872, .rbx)]

abbrev projL : Label := NativeRustcVmX64.Vm.Symbols.rodata4Label
abbrev rcL : Label := NativeRustcVmX64.Vm.Symbols.rodata5Label
abbrev yInvL : Label := NativeRustcVmX64.Vm.Symbols.rodata6Label

/-- The frame plus the extra read or write regions of a particular block. -/
def fr (o : Nat) (ex : List Nat := []) (lb : List (Label × Nat) := [])
    (bd : List (Sym × Nat) := []) (al : List (Sym × Nat × Int) := []) : SState :=
  init (3928 :: ex) [(.rsp, .ptr 0 o)] lb bd al

abbrev bodyS : SState := fr 8

/-- The GOT slot is ordinary memory; its eight bytes identify the actual callee. -/
def gotS (o : Nat) (l : Label) : SState :=
  (fr o [8] [] [] [(.label (gotLabel l), 1, 0)]).withKnownBytes 1 0 8 (.label l)

/-- The argument register points at the third limb of the element. -/
def tripleS (r : Reg64) : SState := fr 8 [24] [] [] [(.reg r, 1, 16)]

def claimS (p : Sym) : SState := fr 8 [1144] [] [] [(p, 1, 0)]

def claimCopyS : SState :=
  (fr 8 [1144, 8] [] [] [(.load 0 128 8, 1, 0), (.label "memcpy@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "memcpy")

/-- The round constant for the given segment, using the step spilled at offset 40. -/
def rcIdx (r width : Nat) : Sym :=
  .bin .shl .W32 (.bin .sub .W32 (.lit r) (.load 0 40 width)) (.lit 3)

def projS : SState := fr 8 [128] [] [(.reg .r8, 121)] [(.reg .rbx, 1, 0)]

def scratchStoreS : SState :=
  fr 8 [24] [] [] [(.bin .add .W64 (.reg .r13) (.reg .rbp), 1, 0)]

/-- In the outer weight loop, RSI walks the 25 lanes and RAX counts backward in slices.
The symbolic executor keeps all three-limb values abstract while resolving these indices. -/
def laneS (lane : Nat) : SState :=
  init [3928]
    [(.rsp, .ptr 0 8), (.rsi, .lit lane), (.rax, .lit (1600 - 64 * lane))] [] [] []

end

set_option Elab.async false

sym_block e0 := exec b0 (gotS frameBytes "memset")

sym_block e1 := exec b1 bodyS
sym_block e2 := exec b2 bodyS
sym_block e3 := exec b3 (claimS (.reg .r14))
sym_block e5 := exec b5 bodyS
sym_block e6 := exec b6 bodyS
sym_block e7 := exec b7 bodyS
sym_block e8 := exec b8 bodyS
sym_block e9 := exec b9 bodyS
sym_block e11 := exec b11 bodyS
sym_block e12 := exec b12 projS
sym_block e13 := exec b13 (tripleS .rdi)
sym_block e14 := exec b14 (claimS (.load 0 128 8))
sym_block e15 := exec b15 bodyS
sym_block e16 := exec b16 (fr 8 [192] [(rcL, 1)] [(rcIdx 11 8, 89)])
sym_block e18 := exec b18 (tripleS .rdx)
sym_block e19 := exec b19 bodyS
sym_block e20 := exec b20 bodyS
sym_block e21 := exec b21 bodyS
sym_block e22 := exec b22 bodyS
sym_block e23 := exec b23 (fr 8 [192] [(rcL, 1)] [(rcIdx 23 4, 185)])
sym_block e25 := exec b25 (tripleS .rdx)
sym_block e26 := exec b26 bodyS
sym_block e27 := exec b27 bodyS
sym_block e28 := exec b28 bodyS
sym_block e29 := exec b29 bodyS
sym_block e30 := exec b30 bodyS
sym_block e31 := exec b31 bodyS
sym_block e32 := exec b32 (claimS (.load 0 128 8))
sym_block e33 := exec b33 (claimS (.reg .rax))
sym_block e34 := exec b34 (claimS (.reg .rax))
sym_block e35 := exec b35 bodyS
sym_block e36 := exec b36 bodyS
sym_block e37 := exec b37 bodyS
sym_block e38 := exec b38 bodyS
sym_block e39 := exec b39 bodyS
sym_block e40 := exec b40 (gotS 8 "memset")
sym_block e41 := exec b41 bodyS
sym_block e42 := exec b42 bodyS
sym_block e43 := exec b43 bodyS
sym_block e44 := exec b44 (gotS 8 "memset")
sym_block e45 := exec b45 bodyS
sym_block e46 := exec b46 bodyS
sym_block e47 := exec b47 bodyS
sym_block e48 := exec b48 bodyS
sym_block e49 := exec b49 (gotS 8 "memset")
sym_block e50 := exec b50 bodyS
sym_block e51 := exec b51 bodyS
sym_block e52 := exec b52 bodyS
sym_block e53 := exec b53 bodyS
sym_block e54 := exec b54 bodyS
sym_block e55 := exec b55 bodyS
sym_block e56 := exec b56 bodyS
sym_block e57 := exec b57 bodyS
sym_block e58 := exec b58 bodyS
sym_block e59 := exec b59 bodyS
sym_block e60 := exec b60 bodyS
sym_block e61 := exec b61 bodyS
sym_block e62 := exec b62 bodyS
sym_block e63 := exec b63 bodyS
sym_block e64 := exec b64 bodyS
sym_block e65 := exec b65 bodyS
sym_block e67 := exec b67 bodyS
sym_block e68 := exec b68 bodyS
sym_block e69 := exec b69 bodyS
sym_block e70 := exec b70 scratchStoreS
sym_block e71 := exec b71 bodyS
sym_block e72 := exec b72 bodyS
sym_block e73 := exec b73 bodyS
sym_block e74 := exec b74 bodyS
sym_block e75 := exec b75 claimCopyS

public theorem e66_isSome : ∀ lane : Fin 25, (exec b66 (laneS lane)).isSome = true := by
  decide +kernel
sym_block e76 := exec b76 (claimS (.reg .rbx))
sym_block e77 := exec b77 bodyS
sym_block e78 := exec b78 bodyS
sym_block e79 := exec b79 bodyS
sym_block e80 := exec b80 bodyS

end NativeRustcVmX64.KeccakGkr.VerifyLayer
