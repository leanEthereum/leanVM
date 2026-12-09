module

public import NativeRustcArm.SphincsVerify.Fors.Wrap
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify

/-!
# The FORS trees' blocks, run by the symbolic executor

The symbolic states the trees' blocks start from (`fE`, the same as `fS`) and the executor's
results (`run_*`). Where the proof knows a hasher's `buf_len`, the start state holds it as a
literal word (`litE`), so the executor folds the update loops' branches. `b52` (a level's head)
loads the two children through selected addresses: it runs in seven pieces, the loads each in an
environment of the 18 bytes the address points to (`ldE`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Fors

open NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

def fE (k : List (XReg × Sym)) (bs : List (Sym × Nat) := []) (ws : List Write := []) : SState :=
  { init [(25776, true)] (.ptr 0 0) ((.X29, .ptr 0 25680) :: k) [] bs with mem := ws }


/-- A literal 64-bit word in the frame (`litW`). -/
def litE (off v : Nat) : Write := ⟨0, off, 8, .lit v⟩

def ldE (x : XReg) : SState := init [(18, false)] .sp [(x, .ptr 0 0)]

def b52a : List Directive := b52.take 22
def b52b : List Directive := (b52.drop 22).take 2
def b52c : List Directive := (b52.drop 24).take 4
def b52d : List Directive := (b52.drop 28).take 1
def b52e : List Directive := (b52.drop 29).take 1
def b52f : List Directive := (b52.drop 30).take 1
def b52g : List Directive := b52.drop 31

def sP1 : SState := fE [(.X13, .ptr 0 16064)]
def sP3 : SState := fE [(.X13, .ptr 0 16064)]
def sP7 : SState := fE [(.X13, .ptr 0 16064)]
def s53 : SState := fE [(.X20, .ptr 0 10720)] [] [litE 10856 0]
def s58 : SState := fE [(.X25, .lit 136), (.X23, .lit 18), (.X26, .lit 22), (.X21, .ptr 0 16064)]
def s59 : SState := fE [(.X1, .lit 40), (.X23, .lit 18)]
def s60 : SState := fE [(.X20, .ptr 0 10720), (.X23, .lit 18), (.X21, .ptr 0 16064), (.X22, .lit 22)]
def s61 : SState := fE [(.X22, .lit 22)] [] [litE 10856 18]
def s57 : SState := fE [(.X26, .lit 22), (.X22, .lit 22), (.X21, .ptr 0 16064)]
def s66 : SState := fE [(.X25, .lit 136), (.X23, .lit 40), (.X26, .lit 36), (.X21, .ptr 0 18656)]
def s67 : SState := fE [(.X1, .lit 76), (.X23, .lit 40)]
def s68 : SState := fE [(.X20, .ptr 0 10720), (.X23, .lit 40), (.X21, .ptr 0 18656), (.X22, .lit 36)]
def s69 : SState := fE [(.X22, .lit 36)] [] [litE 10856 40]
def s65 : SState := fE [(.X26, .lit 36), (.X22, .lit 36), (.X21, .ptr 0 18656)]
def s73 : SState := fE [(.X23, .lit 76)]
def s74 : SState := fE [(.X20, .ptr 0 10720), (.X23, .lit 76)]
def s75 : SState := fE [(.X23, .lit 76)]
def s46 : SState := fE [(.X24, .ptr 0 23848), (.X21, .ptr 0 22544), (.X9, .lit 198), (.X10, .ptr 0 92), (.X11, .lit 3)] [(.reg .X28, 28)]


end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_block run_b46 := exec b46 s46
sym_block run_b47 := exec b47 (fE [])
sym_block run_b48 := exec b48 (fE [])
sym_block run_b49 := exec b49 (fE [])
sym_block run_b50 := exec b50 (fE [])
sym_block run_b51 := exec b51 (fE [])
sym_block run_b52a := exec b52a sP1
sym_block run_b52b := exec b52b (ldE .X9)
sym_block run_b52c := exec b52c sP3
sym_block run_b52d := exec b52d (ldE .X8)
sym_block run_b52e := exec b52e (fE [])
sym_block run_b52f := exec b52f (ldE .X8)
sym_block run_b52g := exec b52g sP7
sym_block run_b53 := exec b53 s53
sym_block run_b56 := exec b56 (fE [])
sym_block run_b58 := exec b58 s58
sym_block run_b59 := exec b59 s59
sym_block run_b60 := exec b60 s60
sym_block run_b61 := exec b61 s61
sym_block run_b57 := exec b57 s57
sym_block run_b64 := exec b64 (fE [])
sym_block run_b66 := exec b66 s66
sym_block run_b67 := exec b67 s67
sym_block run_b68 := exec b68 s68
sym_block run_b69 := exec b69 s69
sym_block run_b65 := exec b65 s65
sym_block run_b72 := exec b72 (fE [])
sym_block run_b73 := exec b73 s73
sym_block run_b74 := exec b74 s74
sym_block run_b75 := exec b75 s75
sym_block run_b76 := exec b76 (fE [])

end NativeRustcArm.SphincsVerifyProof.Fors
