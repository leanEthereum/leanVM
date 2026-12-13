module

public import NativeRustcArm.SphincsVerify.Fors.Wrap
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify

/-!
# The FORS trees' blocks, run by the symbolic executor

The symbolic states the trees' blocks start from (`fE`, the same as `fS`) and the executor's
results (`run_*`). Where the proof knows a hasher's `buf_len`, the start state holds it as a
literal word (`litE`), so the executor folds the update loops' branches. `b38` (a level's head)
loads the two children through selected addresses: it runs in seven pieces, the loads each in an
environment of the 18 bytes the address points to (`ldE`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Fors

open NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

def fE (k : List (XReg × Sym)) (bs : List (Sym × Nat) := []) (ws : List Write := []) : SState :=
  { init [(14592, true)] (.ptr 0 0) ((.X29, .ptr 0 14496) :: k) [] bs with mem := ws }

/-- A literal 64-bit word in the frame (`litW`). -/
def litE (off v : Nat) : Write := ⟨0, off, 8, .lit v⟩

def ldE (x : XReg) : SState := init [(18, false)] .sp [(x, .ptr 0 0)]

def b38a : List Directive := b38.take 22
def b38b : List Directive := (b38.drop 22).take 2
def b38c : List Directive := (b38.drop 24).take 3
def b38d : List Directive := (b38.drop 27).take 1
def b38e : List Directive := (b38.drop 28).take 1
def b38f : List Directive := (b38.drop 29).take 1
def b38g : List Directive := b38.drop 30

def sP1 : SState := fE [(.X21, .ptr 0 9632), (.X25, .ptr 0 6464)]
def sP3 : SState := fE [(.X21, .ptr 0 9632)]
def sP7 : SState := fE [(.X21, .ptr 0 9632)]
def s32 : SState :=
  fE [(.X13, .ptr 0 12232), (.X23, .ptr 0 13520), (.X8, .lit 198), (.X11, .ptr 0 288),
    (.X9, .lit 3)] [(.reg .X20, 16)]
def s39 : SState := fE [(.X19, .ptr 0 6664)] [] [litE 6800 0]
def s44 : SState := fE [(.X28, .lit 136), (.X22, .lit 18), (.X25, .lit 22), (.X20, .ptr 0 9632)]
def s45 : SState := fE [(.X1, .lit 40), (.X22, .lit 18)]
def s46 : SState := fE [(.X19, .ptr 0 6664), (.X22, .lit 18), (.X20, .ptr 0 9632), (.X21, .lit 22)]
def s47 : SState := fE [(.X21, .lit 22)] [] [litE 6800 18]
def s43 : SState := fE [(.X25, .lit 22), (.X21, .lit 22), (.X20, .ptr 0 9632)]
def s52 : SState := fE [(.X28, .lit 136), (.X22, .lit 40), (.X25, .lit 36), (.X20, .ptr 0 10928)]
def s53 : SState := fE [(.X1, .lit 76), (.X22, .lit 40)]
def s54 : SState := fE [(.X19, .ptr 0 6664), (.X22, .lit 40), (.X20, .ptr 0 10928), (.X21, .lit 36)]
def s55 : SState := fE [(.X21, .lit 36)] [] [litE 6800 40]
def s51 : SState := fE [(.X25, .lit 36), (.X21, .lit 36), (.X20, .ptr 0 10928)]
def s59 : SState := fE [(.X22, .lit 76)]
def s60 : SState := fE [(.X19, .ptr 0 6664), (.X22, .lit 76)]
def s61 : SState := fE [(.X22, .lit 76)]
def s62 : SState := fE [(.X21, .ptr 0 9632)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_block run_b32 := exec b32 s32
sym_block run_b33 := exec b33 (fE [])
sym_block run_b34 := exec b34 (fE [])
sym_block run_b35 := exec b35 (fE [])
sym_block run_b36 := exec b36 (fE [])
sym_block run_b37 := exec b37 (fE [])
sym_block run_b38a := exec b38a sP1
sym_block run_b38b := exec b38b (ldE .X9)
sym_block run_b38c := exec b38c sP3
sym_block run_b38d := exec b38d (ldE .X8)
sym_block run_b38e := exec b38e (fE [])
sym_block run_b38f := exec b38f (ldE .X8)
sym_block run_b38g := exec b38g sP7
sym_block run_b39 := exec b39 s39
sym_block run_b42 := exec b42 (fE [])
sym_block run_b44 := exec b44 s44
sym_block run_b45 := exec b45 s45
sym_block run_b46 := exec b46 s46
sym_block run_b47 := exec b47 s47
sym_block run_b43 := exec b43 s43
sym_block run_b50 := exec b50 (fE [])
sym_block run_b52 := exec b52 s52
sym_block run_b53 := exec b53 s53
sym_block run_b54 := exec b54 s54
sym_block run_b55 := exec b55 s55
sym_block run_b51 := exec b51 s51
sym_block run_b58 := exec b58 (fE [])
sym_block run_b59 := exec b59 s59
sym_block run_b60 := exec b60 s60
sym_block run_b61 := exec b61 s61
sym_block run_b62 := exec b62 s62

end NativeRustcArm.SphincsVerifyProof.Fors
