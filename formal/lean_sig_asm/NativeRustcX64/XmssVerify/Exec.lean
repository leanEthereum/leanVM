module

public import NativeRustcX64.Sym
public import NativeRustcX64.Code.Xmss.XmssVerify
public meta import NativeRustcX64.Code.Xmss.XmssVerify

/-!
# `xmss_verify`'s blocks, run by the symbolic executor (x86-64)

The symbolic states the proof starts blocks from, the executor's results (`run_b<k>`) and the
states they end in (`after`). Region 0 is the frame region (3368 bytes, RSP after the prologue at
its offset 24) unless said otherwise:
- `st0`, the entry (`b0`, ending in the first `callq LayerSignature::read`): RSP at 3360, region 1
  the key's 32 bytes (RDI), region 2 the signature's 2404 bytes (RDX); both read-only, so that
  they need not be apart from one another;
- `stF known`, the frame with RSP at 24, the two GOT slots and the registers `known` (`b1`, `b2`,
  `b4`, `b5`, `b7`–`b11`, `b13`, `b15`, `b17`–`b25`); `stR`, RSP at 8, after `wots_leaf` (`b3`,
  `b14`);
- `stN known`, a turn of a loop over a layer's path (`b6`, `b12`, `b16`): region 1 the path's
  node of the turn.
-/

namespace NativeRustcX64.Xmss.XmssVerify

open NativeRustcX64.Sym

@[expose] public section

/-- The state `exec ds S` ends in (`S` where it fails). -/
def after (ds : List Directive) (S : SState) : SState := ((exec ds S).getD (S, .fall)).1

theorem after_eq {ds : List Directive} {S S₁ : SState} {x : Exit} (h : exec ds S = some (S₁, x)) :
    after ds S = S₁ := by
  rw [after, h]
  rfl

/-- The frame and the two ordinary-memory GOT slots. -/
def stG (sp : Int) (known : List (Reg64 × Sym)) : SState :=
  ((init [3368, 8, 8] ((.rsp, .ptr 0 sp) :: known) [] []
    [(.gotSlot "memcpy", 1, 0), (.gotSlot "memset", 2, 0)]).withKnownBytes
      1 0 8 (.label "memcpy")).withKnownBytes 2 0 8 (.label "memset")

/-- The entry: the frame, the key at RDI (region 1) and the signature at RDX (region 2), the two
inputs read-only. -/
def st0 : SState :=
  initRo [1, 2] [3368, 32, 2404] [(.rsp, .ptr 0 3360), (.rdi, .ptr 1 0), (.rdx, .ptr 2 0)]

/-- The frame, RSP at its offset 24, with the registers `known`. -/
def stF (known : List (Reg64 × Sym)) : SState := stG 24 known

/-- After `wots_leaf`: RSP at the frame's offset 8. -/
def stR : SState := init [3368] [(.rsp, .ptr 0 8)]

/-- A turn over a layer's path: region 0 the frame below the layers, region 1 the turn's node,
and region 2 the memset GOT slot. -/
def stN (known : List (Reg64 × Sym)) : SState :=
  (init [908, 16, 8] ((.rsp, .ptr 0 24) :: known) [] []
    [(.gotSlot "memset", 2, 0)]).withKnownBytes 2 0 8 (.label "memset")

def st1 : SState := stF [(.r15, .ptr 0 136)]
def st5 : SState := stF [(.rbp, .ptr 0 56)]
def st9 : SState := stN [(.r12, .ptr 1 0), (.rbx, .ptr 0 136)]
def stH : SState := stF [(.rbx, .ptr 0 136)]
def stH1 : SState := stF [(.rbx, .ptr 0 136), (.r13, .ptr 0 560)]
def st15 : SState := stN [(.r14, .ptr 0 544), (.r12, .ptr 1 0)]
def st19 : SState :=
  stN [(.r14, .ptr 1 0), (.rbp, .ptr 0 104), (.rbx, .ptr 0 560), (.r15, .ptr 0 136)]
def stT : SState := stF [(.r15, .ptr 0 136)]
def stH2 : SState := stF [(.r15, .ptr 0 136), (.rbx, .ptr 0 560)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 st0
sym_block run_b1 := exec b1 st1
sym_block run_b2 := exec b2 st5
sym_block run_b3 := exec b3 stR
sym_block run_b4 := exec b4 (stF [])
sym_block run_b5 := exec b5 (stF [])
sym_block run_b6 := exec b6 st9
sym_block run_b7 := exec b7 stH
sym_block run_b8 := exec b8 stH
sym_block run_b9 := exec b9 stH
sym_block run_b10 := exec b10 stH1
sym_block run_b11 := exec b11 stH1
sym_block run_b12 := exec b12 st15
sym_block run_b13 := exec b13 (stF [])
sym_block run_b14 := exec b14 stR
sym_block run_b15 := exec b15 (stF [])
sym_block run_b16 := exec b16 st19
sym_block run_b17 := exec b17 stT
sym_block run_b18 := exec b18 stT
sym_block run_b19 := exec b19 stH2
sym_block run_b20 := exec b20 stH2
sym_block run_b21 := exec b21 stH2
sym_block run_b22 := exec b22 (stF [])
sym_block run_b23 := exec b23 (stF [])
sym_block run_b24 := exec b24 (stF [])
sym_block run_b25 := exec b25 (stF [])

end NativeRustcX64.Xmss.XmssVerify
