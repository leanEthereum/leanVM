module

public import NativeRustcArm.SphincsVerify.Fors.Wrap
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify

/-!
# The FORS trees' blocks, run by the symbolic executor

The symbolic states the trees' blocks start from (`fE`, the same as `fS`) and the executor's
results (`run_*`). Where the proof knows a hasher's `buf_len`, the start state holds it as a
literal word (`litE`), so the executor folds the update loops' branches. `b39` (a level's head)
loads the two children through selected addresses: it runs in seven pieces, the loads each in an
environment of the 20 bytes the address points to (`ldE`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Fors

open NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

def fE (k : List (XReg × Sym)) (bs : List (Sym × Nat) := []) (ws : List Write := []) : SState :=
  { init [(16960, true)] (.ptr 0 0) ((.X29, .ptr 0 16864) :: k) [] bs with mem := ws }

/-- A literal 64-bit word in the frame (`litW`). -/
def litE (off v : Nat) : Write := ⟨0, off, 8, .lit v⟩

def ldE (x : XReg) : SState := init [(20, false)] .sp [(x, .ptr 0 0)]

def b39a : List Directive := b39.take 21
def b39b : List Directive := (b39.drop 21).take 2
def b39c : List Directive := (b39.drop 23).take 5
def b39d : List Directive := (b39.drop 28).take 1
def b39e : List Directive := (b39.drop 29).take 1
def b39f : List Directive := (b39.drop 30).take 1
def b39g : List Directive := b39.drop 31

def s33 : SState :=
  fE [(.X25, .ptr 0 15272), (.X24, .ptr 0 16064), (.X21, .ptr 0 14464), (.X9, .lit 220),
    (.X10, .lit 3)] [(.reg .X26, 17)]
def sP3 : SState := fE [(.X22, .ptr 0 7520)]
def sP7 : SState := fE [(.X12, .lit 3)]
def s40 : SState := fE [(.X20, .ptr 0 7720)] [] [litE 7856 0]
def s45 : SState := fE [(.X28, .lit 136), (.X23, .lit 20), (.X25, .lit 22), (.X21, .ptr 0 11264)]
def s46 : SState := fE [(.X1, .lit 42), (.X23, .lit 20)]
def s47 : SState := fE [(.X20, .ptr 0 7720), (.X23, .lit 20), (.X21, .ptr 0 11264), (.X22, .lit 22)]
def s48 : SState := fE [(.X22, .lit 22)] [] [litE 7856 20]
def s44 : SState := fE [(.X25, .lit 22), (.X22, .lit 22), (.X21, .ptr 0 11264)]
def s53 : SState := fE [(.X28, .lit 136), (.X23, .lit 42), (.X25, .lit 40), (.X21, .ptr 0 13664)]
def s54 : SState := fE [(.X1, .lit 82), (.X23, .lit 42)]
def s55 : SState := fE [(.X20, .ptr 0 7720), (.X23, .lit 42), (.X21, .ptr 0 13664), (.X22, .lit 40)]
def s56 : SState := fE [(.X22, .lit 40)] [] [litE 7856 42]
def s52 : SState := fE [(.X25, .lit 40), (.X22, .lit 40), (.X21, .ptr 0 13664)]
def s60 : SState := fE [(.X23, .lit 82)]
def s61 : SState := fE [(.X20, .ptr 0 7720), (.X23, .lit 82)]
def s62 : SState := fE [(.X23, .lit 82)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_block run_b33 := exec b33 s33
sym_block run_b34 := exec b34 (fE [])
sym_block run_b35 := exec b35 (fE [])
sym_block run_b36 := exec b36 (fE [])
sym_block run_b37 := exec b37 (fE [])
sym_block run_b38 := exec b38 (fE [])
sym_block run_b39a := exec b39a (fE [])
sym_block run_b39b := exec b39b (ldE .X9)
sym_block run_b39c := exec b39c sP3
sym_block run_b39d := exec b39d (ldE .X8)
sym_block run_b39e := exec b39e (fE [])
sym_block run_b39f := exec b39f (ldE .X8)
sym_block run_b39g := exec b39g sP7
sym_block run_b40 := exec b40 s40
sym_block run_b43 := exec b43 (fE [])
sym_block run_b45 := exec b45 s45
sym_block run_b46 := exec b46 s46
sym_block run_b47 := exec b47 s47
sym_block run_b48 := exec b48 s48
sym_block run_b44 := exec b44 s44
sym_block run_b51 := exec b51 (fE [])
sym_block run_b53 := exec b53 s53
sym_block run_b54 := exec b54 s54
sym_block run_b55 := exec b55 s55
sym_block run_b56 := exec b56 s56
sym_block run_b52 := exec b52 s52
sym_block run_b59 := exec b59 (fE [])
sym_block run_b60 := exec b60 s60
sym_block run_b61 := exec b61 s61
sym_block run_b62 := exec b62 s62
sym_block run_b63 := exec b63 (fE [])

end NativeRustcArm.SphincsVerifyProof.Fors
