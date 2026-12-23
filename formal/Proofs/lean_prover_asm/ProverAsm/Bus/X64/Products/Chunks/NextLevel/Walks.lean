module

public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.Div
public import Elf.X64.Sym.Cfg.Frame
public import Bridge.ProverX64V3Clmul.Code.Bus.NextLevelClosure0Closure0
public meta import Bridge.ProverX64V3Clmul.Code.Bus.NextLevelClosure0Closure0
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverX64V3Clmul.Pool.Basic

/-!
# `next_level`'s trampoline, walked (x86-64)

The trampoline of `next_level`'s `for_each_chunks_mut` job (`NextLevelClosure0Closure0`) as walks of
the symbolic executor. Every walk but the loop's runs on the frame, region `0`: the `12376` bytes from
`fb`, `12368` below the entry's RSP, to the entry's return address; the loop's RSP is `fb + 8`.
Offsets in it: `0` a call's return slot, `8` the claim's end (`stop`), `16` and `24` the stage's
length and `products_into`'s, `32` the stage (`512` scalars, the three probed pages), `12320` to
`12368` the six saved registers (RBX, R12, R13, R14, R15, RBP), `12368` the entry's return address.

- `wE`: the prologue (six pushes, the three-page probe, `stop` at `8`), to `L2` or, `start ≥ stop`,
  `L20`;
- `wH`: the task's head (the view's width, zero to `L8`, the 64- or 32-bit `div`); `wA`, `wB`: after
  the `div`, the count, the chunk, the slice's bounds (`L23`, `L21` the panics), the call of
  `products_into` into the stage;
- `wP`: after it, the assertion (`L14`), `memcpy` of the `h` bytes to the chunk's next 64-byte
  boundary; `wM`: the loop's bound, to `L18` or, none, `L19`; `wL`: an iteration of the loop of
  streaming stores; `wX` (`L19`): the next task, `memcpy` of the rest; `wN`: `sfence`, the claim's
  end or `L2`; `wR` (`L20`): the epilogue;
- `wS23`, `wS21`, `wS14`: the panics' calls.

The calls through the GOT read `memcpy`'s slot, region `1` of `pT` and `xT`.
-/

namespace ProverAsm.Bus.X64.Products.NextLevelTramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Bus.NextLevelClosure0Closure0
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverX64V3Clmul.Pool (slice)
open ProverAsm.Statement.Bus.X64 (productsIntoLabel)

@[expose] public section

/-- `memcpy`'s GOT slot as the code names it. -/
def nlGot : Label := "memcpy@GOTPCREL"

/-- The entry: the frame from `fb` (RSP at `12368`), the environment's word at RDI. -/
def eT : Tpl where
  sizes := [12376, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 12368), (.rdi, .ptr 1 0)]

/-- The task's head: the frame (RSP at `8`), RBX `w0`'s two words; the view, `a`'s word, `h`'s
two, each through its loaded pointer. -/
def hT : Tpl where
  sizes := [12376, 16, 24, 8, 16]
  ro := [1, 2, 3, 4]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
  aliases := [(.load 1 8 8, 2, 0), (.load 1 0 8, 3, 0), (.load 3 0 8, 4, 0)]

/-- After `products_into`: the stage in RAX, its length `n` (`40`) in R12, the returned length (`43`)
in RDX, the chunk (`41`) in R13; `memcpy`'s slot. -/
def pT : Tpl where
  sizes := [12376, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 0 32), (.rdx, .var 43), (.r12, .var 40), (.r13, .var 41)]
  aliases := [(.label nlGot, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

/-- After the first `memcpy`: the rest's bytes `L - h` (`44`) in R12, the chunk (`41`) in R13, `h`
(`45`) in R15, the stage (`46`) in RBP. -/
def mT : Tpl where
  sizes := [12376]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 44), (.r13, .var 41), (.r15, .var 45), (.rbp, .var 46)]

/-- An iteration of the loop at offset `c` (`71`, RDI): the destination's 64 bytes from `A + c`
(`A` in RCX, `70`; `A + 32` in RSI, `73`), the source's from `Sv + c` (`Sv + 32` in RDX, `72`), the
bound `B` (`61`) in RAX. -/
def lT : Tpl where
  sizes := [64, 64]
  ro := [1]
  regs := [(.rcx, .var 70), (.rdi, .var 71), (.rdx, .var 72), (.rsi, .var 73), (.rax, .var 61)]
  bounds := [alignFact 0 32]
  aliases := [(.bin .add .W64 (.var 70) (.var 71), 0, 0), (.bin .add .W64 (.var 73) (.var 71), 0, 32),
    (.bin .add .W64 (.var 72) (.var 71), 1, 32)]

/-- At `L19`: as `mT`, the loop's bound `B` (`47`) in RAX; `memcpy`'s slot. -/
def xT : Tpl where
  sizes := [12376, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 44), (.r13, .var 41), (.r15, .var 45), (.rbp, .var 46),
    (.rax, .var 47)]
  aliases := [(.label nlGot, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

/-- The frame alone, RSP at `8`. -/
def nT : Tpl where
  sizes := [12376]
  regs := [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

public section

sym_walk wE := run code (jumpTable code) [label_2Offset, label_20Offset] 0 eT.S

sym_walk wH := run code (jumpTable code) [label_8Offset] label_2Offset hT.S

sym_walk wA := run code (jumpTable code) [label_23Offset, label_21Offset] 48 (afterDiv 0 1 wH.S2)

sym_walk wB := run code (jumpTable code) [label_23Offset, label_21Offset] 72 (afterDiv 0 1 wH.S1)

sym_walk wP := run code (jumpTable code) [label_14Offset] 96 pT.S

sym_walk wM := run code (jumpTable code) [label_18Offset, label_19Offset] 113 mT.S

sym_walk wL := run code (jumpTable code) [label_18Offset, label_19Offset] label_18Offset lT.S

sym_walk wX := run code (jumpTable code) [] label_19Offset xT.S

sym_walk wN := run code (jumpTable code) [label_2Offset, label_20Offset] 31 nT.S

sym_walk wR := run code (jumpTable code) [] label_20Offset nT.S

sym_walk wS23 := run code (jumpTable code) [] label_23Offset nT.S

sym_walk wS21 := run code (jumpTable code) [] label_21Offset nT.S

sym_walk wS14 := run code (jumpTable code) [] label_14Offset nT.S

end


/-! ## The leaves, checked here, where the kernel sees the states -/

@[expose] public section

/-- The six saved registers' frame offsets. -/
def saveOffs : List (Nat × Reg64) :=
  [(12320, .rbx), (12328, .r12), (12336, .r13), (12344, .r14), (12352, .r15), (12360, .rbp)]

/-- The task count `q + 1 - [r = 0]` from the quotient and the remainder. -/
def cntS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 0) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 1) (.lit 1)) (.lit 1) (.lit 0))

/-- `t` below the task count. -/
def cntC : SBool := .cmp .ult .W64 (.reg .r14) cntS

/-- The view's width and length, the chunk's length `n = min (len - w t) w`. -/
def wS : Sym := .load 2 8 8
def lenS : Sym := .load 2 16 8
def nS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 lenS (.bin .mul .W64 wS (.reg .r14))) wS)) wS
    (.bin .sub .W64 lenS (.bin .mul .W64 wS (.reg .r14)))

/-- `2048 t`, the slice's first scalar, and `3 · 2048 t`. -/
def t11S : Sym := .bin .shl .W64 (.reg .r14) (.lit 11)
def t3S : Sym := .bin .add .W64 t11S (.bin .mul .W64 t11S (.lit 2))

/-- The slice's address `cp + 24 · 2048 t`, the chunk's `dst + 24 w t`. -/
def curS : Sym := .bin .add .W64 (.load 4 0 8) (.bin .mul .W64 t3S (.lit 8))
def dstS : Sym :=
  .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .add .W64 (.bin .mul .W64 wS (.reg .r14))
    (.bin .mul .W64 (.bin .mul .W64 wS (.reg .r14)) (.lit 2))) (.lit 3))

/-- The stage's bytes `24 n`, the bytes to the chunk's next 64-byte boundary, `h` their minimum. -/
def l24S : Sym := .bin .add .W64 (.bin .shl .W64 (.var 40) (.lit 3))
  (.bin .mul .W64 (.bin .shl .W64 (.var 40) (.lit 3)) (.lit 2))
def toBS : Sym :=
  .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.var 41) (.lit 56)) (.lit 18446744073709551552)) (.var 41)
def hS : Sym := .ite (.cmp .ult .W64 l24S toBS) l24S toBS

/-- The loop's bound and what the copy's tail starts after. -/
def bS : Sym := .bin .and .W64 (.var 44) (.lit 18446744073709551552)
def bhS : Sym := .bin .or .W64 (.var 47) (.var 45)

/-- A leaf of `wA` or `wB`: a panic's block (`L23`, `L21`) with RSP at `8`, `t` past the count
(`bad`), or the call of `products_into`. -/
def ACase (bad : SBool × Bool) (lf : Leaf) : Prop :=
  ((lf.stop = .at label_23Offset ∨ lf.stop = .at label_21Offset) ∧ lf.S.reg .rsp = some (.ptr 0 8)) ∨
    bad ∈ lf.conds ∨
    (lf.S = wA.S6 ∧ lf.stop = .call productsIntoLabel 96)

instance (bad : SBool × Bool) (lf : Leaf) : Decidable (ACase bad lf) := by
  unfold ACase; infer_instance

/-- A stop whose call returns to `96`, after `products_into`'s. -/
def Ret96 : Stop → Bool
  | .call _ i => i == 96
  | .at _ => true
  | _ => false

end

public section

theorem wE_S1 : wE.S1.reg .rbx = some (.load 1 0 8) ∧ wE.S1.reg .r14 = some (.reg .rsi) ∧
    wE.S1.reg .rsp = some (.ptr 0 8) ∧ writesWithin wE.S1 [(0, 8, 12368)] = true ∧
    (∀ i < 8, findWrite 0 (8 + i) wE.S1.mem = some (.reg .rdx, i)) ∧
    ∀ j ∈ saveOffs, ∀ i < 8, findWrite 0 (j.1 + i) wE.S1.mem = some (.reg j.2, i) := by
  heavy_decide

theorem wH_S1 : wH.S1.reg .rax = some (.un .trunc .W32 lenS) ∧ wH.S1.reg .rdx = some (.lit 0) ∧
    wH.S1.reg .rdi = some wS ∧ wH.S1.mem = [] := by
  heavy_decide

theorem wH_S2 : wH.S2.reg .rax = some lenS ∧ wH.S2.reg .rdx = some (.lit 0) ∧
    wH.S2.reg .rdi = some wS ∧ wH.S2.mem = [] := by
  heavy_decide

theorem div32_at : slice code 71 1 = [divDir .W32 .rdi] := by decide +kernel

theorem div64_at : slice code 47 1 = [divDir .W64 .rdi] := by decide +kernel

theorem wA_cases : ∀ lv, run code (jumpTable code) [label_23Offset, label_21Offset] 48
    (afterDiv 0 1 wH.S2) = some lv → ∀ lf ∈ lv, ACase (.not cntC, true) lf := by
  intro lv h
  rw [wA] at h
  obtain rfl := Option.some.inj h
  heavy_decide

theorem wB_cases : ∀ lv, run code (jumpTable code) [label_23Offset, label_21Offset] 72
    (afterDiv 0 1 wH.S1) = some lv → ∀ lf ∈ lv, ACase (cntC, false) lf := by
  intro lv h
  rw [wB] at h
  obtain rfl := Option.some.inj h
  heavy_decide

theorem wA_ret : ∀ lv, run code (jumpTable code) [label_23Offset, label_21Offset] 48
    (afterDiv 0 1 wH.S2) = some lv → ∀ lf ∈ lv, Ret96 lf.stop = true := by
  intro lv h
  rw [wA] at h
  obtain rfl := Option.some.inj h
  heavy_decide

theorem wB_ret : ∀ lv, run code (jumpTable code) [label_23Offset, label_21Offset] 72
    (afterDiv 0 1 wH.S1) = some lv → ∀ lf ∈ lv, Ret96 lf.stop = true := by
  intro lv h
  rw [wB] at h
  obtain rfl := Option.some.inj h
  heavy_decide

theorem wA_S6 : wA.S6.reg .rdi = some curS ∧ wA.S6.reg .rsi = some (.bin .mul .W64 nS (.lit 4)) ∧
    wA.S6.reg .rdx = some (.ptr 0 32) ∧ wA.S6.reg .rcx = some nS ∧ wA.S6.reg .r12 = some nS ∧
    wA.S6.reg .r13 = some dstS ∧ wA.S6.reg .rsp = some (.ptr 0 0) ∧ wA.S6.reg .rbx = some (.ptr 1 0) ∧
    wA.S6.reg .r14 = some (.reg .r14) ∧ wA.S6.mem = [⟨0, 0, 8, .retAddr⟩] := by
  heavy_decide

theorem wP_S0 : wP.S0.reg .rsp = some (.ptr 0 8) := by heavy_decide

theorem wP_S1 : wP.S1.reg .rdi = some (.var 41) ∧ wP.S1.reg .rsi = some (.ptr 0 32) ∧
    wP.S1.reg .rdx = some hS ∧ wP.S1.reg .r15 = some hS ∧
    wP.S1.reg .r12 = some (.bin .sub .W64 l24S hS) ∧ wP.S1.reg .r13 = some (.var 41) ∧
    wP.S1.reg .rbp = some (.ptr 0 32) ∧ wP.S1.reg .rsp = some (.ptr 0 0) ∧
    wP.S1.reg .rbx = some (.reg .rbx) ∧ wP.S1.reg .r14 = some (.reg .r14) ∧
    writesWithin wP.S1 [(0, 0, 8), (0, 16, 32)] = true := by
  heavy_decide

theorem wM_S0 : wM.S0.reg .rax = some bS ∧ wM.S0.reg .rsp = some (.ptr 0 8) ∧
    wM.S0.reg .rbp = some (.var 46) ∧ wM.S0.reg .r12 = some (.var 44) ∧
    wM.S0.reg .r13 = some (.var 41) ∧ wM.S0.reg .r15 = some (.var 45) ∧
    wM.S0.reg .rbx = some (.reg .rbx) ∧ wM.S0.reg .r14 = some (.reg .r14) ∧ wM.S0.mem = [] := by
  heavy_decide

theorem wM_S1 : wM.S1.reg .rax = some bS ∧ wM.S1.reg .rsp = some (.ptr 0 8) ∧
    wM.S1.reg .rbp = some (.var 46) ∧ wM.S1.reg .r12 = some (.var 44) ∧
    wM.S1.reg .r13 = some (.var 41) ∧ wM.S1.reg .r15 = some (.var 45) ∧
    wM.S1.reg .rbx = some (.reg .rbx) ∧ wM.S1.reg .r14 = some (.reg .r14) ∧ wM.S1.mem = [] ∧
    wM.S1.reg .rcx = some (.bin .add .W64 (.var 45) (.var 41)) ∧
    wM.S1.reg .rdx = some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 45) (.var 46))) ∧
    wM.S1.reg .rsi = some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 45) (.var 41))) ∧
    wM.S1.reg .rdi = some (.lit 0) := by
  heavy_decide

theorem wP_leaves : run code (jumpTable code) [label_14Offset] 96 pT.S =
    some [⟨[((SBool.cmp .eq .W64 (.var 40) (.var 43)).not, true)], wP.S0, .at 153⟩,
      ⟨[((SBool.cmp .eq .W64 (.var 40) (.var 43)).not, false)], wP.S1, .call "memcpy" 113⟩] := wP

theorem wM_leaves : run code (jumpTable code) [label_18Offset, label_19Offset] 113 mT.S =
    some [⟨[(.cmp .eq .W64 bS (.lit 0), true)], wM.S0, .at 20⟩,
      ⟨[(.cmp .eq .W64 bS (.lit 0), false)], wM.S1, .at 123⟩] := wM

theorem wL_leaves : run code (jumpTable code) [label_18Offset, label_19Offset] label_18Offset lT.S =
    some [⟨[(.cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 71)) (.var 61), true)], wL.S0, .at 123⟩,
      ⟨[(.cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 71)) (.var 61), false)], wL.S0, .at 20⟩] := wL

theorem wN_leaves : run code (jumpTable code) [label_2Offset, label_20Offset] 31 nT.S =
    some [⟨[(.cmp .eq .W64 (.reg .r14) (.load 0 8 8), true)], wN.S0, .at 134⟩,
      ⟨[(.cmp .eq .W64 (.reg .r14) (.load 0 8 8), false)], wN.S0, .at 34⟩] := wN

theorem offsets : label_2Offset = 34 ∧ label_18Offset = 123 ∧ label_19Offset = 20 ∧
    label_20Offset = 134 := by decide

theorem wL_bytes : ∀ i < 64, findWrite 0 i wL.S0.mem = some (.load 1 (8 * (i / 8)) 8, i % 8) := by
  heavy_decide

theorem wL_regs : wL.S0.reg .rdi = some (.bin .add .W64 (.lit 64) (.var 71)) ∧
    ∀ r ∈ allRegs, r ≠ .rdi → r ≠ .r8 → wL.S0.reg r = lT.S.reg r := by
  heavy_decide

theorem wL_within : writesWithin wL.S0 [(0, 0, 64)] = true := by heavy_decide

theorem lT_some : ∀ r ∈ allRegs, (lT.S.reg r).isSome = true := by heavy_decide

theorem wX_S0 : wX.S0.reg .rdi = some (.bin .add .W64 bhS (.var 41)) ∧
    wX.S0.reg .rsi = some (.bin .add .W64 bhS (.var 46)) ∧
    wX.S0.reg .rdx = some (.bin .and .W32 (.var 44) (.lit 56)) ∧
    wX.S0.reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)) ∧ wX.S0.reg .rbx = some (.reg .rbx) ∧
    wX.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wX.S0 [(0, 0, 8)] = true := by
  heavy_decide

theorem wN_S0 : wN.S0.reg .rsp = some (.ptr 0 8) ∧ wN.S0.reg .rbx = some (.reg .rbx) ∧
    wN.S0.reg .r14 = some (.reg .r14) ∧ wN.S0.mem = [] := by
  heavy_decide

theorem wR_S0 : wR.S0.reg .rsp = some (.ptr 0 12376) ∧
    (∀ j ∈ saveOffs, wR.S0.reg j.2 = some (.load 0 j.1 8)) ∧ wR.S0.mem = [] := by
  heavy_decide

theorem stops : "_RNvNtNtCskADBYZwJmSU_4core5slice5index16slice_index_fail" ∈ ProverAsm.Runtime.stopEntries ∧
    "_RINvNtCskADBYZwJmSU_4core9panicking13assert_failedjjEB4_" ∈ ProverAsm.Runtime.stopEntries := by
  refine ⟨?_, ?_⟩ <;> simp [ProverAsm.Runtime.stopEntries]

end

end ProverAsm.Bus.X64.Products.NextLevelTramp

