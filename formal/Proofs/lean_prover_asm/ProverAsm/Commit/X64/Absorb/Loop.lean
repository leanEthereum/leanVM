module

public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the chunks' loop

The walks of the chunks' loop: its head (`wH`, `LeafHasher::hash` into the scratch), after it (`wL`, to the
climb), the climb's head (`wI`, `hash_many_from_state_uninit` of a level), after it (`wK`, the next level or
the tops' `memcpy`), after the `memcpy` (`wM`, the next chunk or `complete` of the tops).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk wH := run code (jumpTable code) cuts cH.i cH.S
sym_walk wL := run code (jumpTable code) cuts cL.i cL.S
sym_walk wI := run code (jumpTable code) cuts cI.i cI.S
sym_walk wK := run code (jumpTable code) cuts cK.i cK.S
sym_walk wM := run code (jumpTable code) cuts cM.i cM.S

/-- The scratch's two halves of `256` digests each, at `96` and `8288` in the frame (`88(%rsp)` and
`8280(%rsp)`), which `LeafHasher::hash` and `hash_many_from_state_uninit` write. -/
def climS : List (Nat × Nat × Nat) := [(0, 96, 16480)]

/-- The locals of the loop's walks: the return slot and the locals below the scratch. -/
def lim96 : List (Nat × Nat × Nat) := [(0, 0, 96)]

/-- The call of `LeafHasher::hash` on chunk `k`: the hasher (the builder, RDI), the chunk's rows (RSI, RDX
bytes), the scratch's first half (RCX), the chunk (R8). -/
theorem wH_call_regs : wH.S0.reg .rdi = some (.ptr 1 0) ∧ wH.S0.reg .rsi = some (.var 34) ∧
    wH.S0.reg .rdx = some (.var 31) ∧ wH.S0.reg .rcx = some (.ptr 0 96) ∧ wH.S0.reg .r8 = some (.var 23) ∧
    wH.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem eL_ww : writesWithin wH.S0 limF = true := by decide +kernel
theorem eL_ok : callOk2 [] [] [] cH cL 3 wH.S0 limF climS [] = true := by decide +kernel
theorem eL_cov : (cH.dirty ++ limF ++ climS).all (covered [] (exOf [] []) cH cL) = true := by decide +kernel

/-- The ghosts at the climb's first level: the level's nodes in the scratch's first half (38), the next
level's in its second (39), the chunk's count (42), the cut's levels (43). -/
def σI0 : List (Nat × Sym) := [(38, .ptr 0 96), (39, .ptr 0 8288), (42, .var 23), (43, .load 1 320 8)]
theorem eI0_ok : edgeOkF 18 σI0 cL cI 3 wL.S1 limF = true := by decide +kernel
theorem eI0_ww : writesWithin wL.S1 lim96 = true := by decide +kernel
theorem eI0_cov : (cL.dirty ++ limF).all (covered σI0 [] cL cI) = true := by decide +kernel

/-- The test of an uncut tree after the leaves, the cut's word. -/
theorem wL_cond : wL.S1.reg .rbx = some (.load 1 320 8) := by decide +kernel

/-- The call of `hash_many_from_state_uninit` on a level: its nodes (RDI, RSI bytes), `64` bytes each (RDX),
`ZERO_STATE` (RCX), the next level's slots (R8, R9 bytes). -/
theorem wI_call_regs : wI.S0.reg .rdi = some (.var 38) ∧
    wI.S0.reg .rsi = some (.bin .shl .W64 (.var 42) (.lit 5)) ∧ wI.S0.reg .rdx = some (.lit 64) ∧
    wI.S0.reg .rcx = some (.label ".Lanon.8452a034753561ef8dfe2924a1481160.226") ∧
    wI.S0.reg .r8 = some (.var 39) ∧
    wI.S0.reg .r9 = some (.bin .shl .W64 (.bin .shr .W64 (.var 42) (.lit 1)) (.lit 5)) ∧
    wI.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

/-- The ghosts after a level: the next level's count (42) and bytes (44). -/
def σK : List (Nat × Sym) :=
  [(42, .bin .shr .W64 (.var 42) (.lit 1)), (44, .bin .shl .W64 (.bin .shr .W64 (.var 42) (.lit 1)) (.lit 5))]
theorem eK_ww : writesWithin wI.S0 limF = true := by decide +kernel
theorem eK_ww96 : writesWithin wI.S0 lim96 = true := by decide +kernel
theorem eK_ok : callOk2 σK [] [] cI cK 3 wI.S0 limF climS [] = true := by decide +kernel
theorem eK_cov : (cI.dirty ++ limF ++ climS).all (covered σK (exOf [] []) cI cK) = true := by decide +kernel

/-- The ghosts at the climb's next level: the level written is read (38), the one read is written (39), a
level less to climb (43). -/
def σI : List (Nat × Sym) := [(38, .var 39), (39, .var 38), (43, .bin .sub .W64 (.var 43) (.lit 1))]
theorem eI_ok : edgeOkF 18 σI cK cI 3 wK.S0 limF = true := by decide +kernel
theorem eI_ww : writesWithin wK.S0 lim96 = true := by decide +kernel
theorem eI_cov : (cK.dirty ++ limF).all (covered σI [] cK cI) = true := by decide +kernel

/-- The test of the climb's last level: the levels left less one. -/
theorem wK_cond : wK.S0.reg .rbx = some (.bin .sub .W64 (.var 43) (.lit 1)) := by decide +kernel

/-- The tops' slots: the nodes' buffer plus `32` times the flat index of the chunk's first top,
`(first >> cut) + k (chunk >> cut)` from the cut's start. -/
def topsSym : Sym :=
  .bin .add .W64 (.bin .add .W64 (.load 1 248 8) (.bin .shl .W64 (.bin .sub .W64
      (.bin .shr .W64 (.bin .add .W64 (.load 1 256 8) (.load 1 256 8)) (.un (.zext .W8) .W32 (.load 1 264 1)))
      (.bin .shr .W64 (.bin .add .W64 (.load 1 256 8) (.load 1 256 8)) (.bin .and .W32 (.load 1 320 8) (.lit 63))))
      (.lit 5)))
    (.bin .add .W64 (.bin .shl .W64 (.bin .shr .W64 (.var 4) (.bin .and .W32 (.load 1 320 8) (.lit 63))) (.lit 5))
      (.bin .shl .W64 (.bin .mul .W64 (.var 42) (.var 33)) (.lit 5)))

/-- The call of `memcpy` of the tops: their slots (RDI), the level written (RSI), its bytes (RDX). -/
theorem wK_call_regs : wK.S1.reg .rdi = some topsSym ∧ wK.S1.reg .rsi = some (.var 39) ∧
    wK.S1.reg .rdx = some (.var 44) ∧ wK.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel

/-- The ghosts after the tops' `memcpy`: the bytes left (45), the next chunk's index (46) and rows (47). -/
def σM : List (Nat × Sym) :=
  [(45, .bin .sub .W64 (.var 35) (.var 31)), (46, .bin .add .W64 (.var 33) (.lit 1)),
    (47, .bin .add .W64 (.var 31) (.var 34))]
theorem eM_ww : writesWithin wK.S1 limF = true := by decide +kernel
theorem eM_ww96 : writesWithin wK.S1 lim96 = true := by decide +kernel
theorem eM_ok : callOk2 σM [] [] cK cM 3 wK.S1 limF [] [] = true := by decide +kernel
theorem eM_cov : (cK.dirty ++ limF ++ []).all (covered σM (exOf [] []) cK cM) = true := by decide +kernel

/-- The ghosts at the next chunk's head. -/
def σH : List (Nat × Sym) := [(33, .var 46), (34, .var 47), (35, .var 45)]
theorem eH_ok : edgeOkF 18 σH cM cH 3 wM.S1 limF = true := by decide +kernel
theorem eH_ww : writesWithin wM.S1 limF = true := by decide +kernel
theorem eH_cov : (cM.dirty ++ limF).all (covered σH [] cM cH) = true := by decide +kernel

/-- The call of `complete(cut, first >> cut, n >> cut)`: the builder (RDI), the cut (RSI), the tops' first
(RDX) and count (RCX). -/
theorem wM_call_regs : wM.S0.reg .rdi = some (.ptr 1 0) ∧ wM.S0.reg .rsi = some (.load 1 320 8) ∧
    wM.S0.reg .rdx = some (.bin .shr .W64 (.var 4) (.bin .and .W32 (.un .trunc .W32 (.load 1 320 8)) (.lit 63))) ∧
    wM.S0.reg .rcx = some (.var 36) ∧ wM.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem eCM_ok : callOk2 [] [] [] cM cC 3 wM.S0 limF [] [] = true := by decide +kernel
theorem eCM_ww : writesWithin wM.S0 limF = true := by decide +kernel
theorem eCM_cov : (cM.dirty ++ limF ++ []).all (covered [] (exOf [] []) cM cC) = true := by decide +kernel

end

end ProverAsm.Commit.X64.Absorb
