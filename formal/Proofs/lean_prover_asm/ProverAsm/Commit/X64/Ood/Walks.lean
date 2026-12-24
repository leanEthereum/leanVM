module

public import ProverAsm.Commit.X64.Ood.Cuts
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public import NativeRustcProverX64.Transcript.Proof.ObserveExec
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Ood.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `ood_sample`'s walks between its cuts (`ProverAsm.Commit.X64.Ood.Cuts`)

One walk from each cut but the stop calls' (`stopSites`, `Ood.Stops`):

- `w0` from `c0`: `sample_vec`;
- `wS` from `cS`: `mle_eval_par`;
- `wM` from `cM`: a grind's challenge waiting (`panic_fmt`), the store's join (fewer than four scalars waiting), or
  `duplex`;
- `wD` from `cD`: the store's join;
- `wJ` from `cJ`: a lane past the state (`slice_index_fail`), or the store, whose lane is the count's: the executor
  stops there (`stuck`), and `wJ0` to `wJ3` go on from it for each count below four (`storeS`), each to
  `do_reserve_and_handle` or the append;
- `wR` from `cR`: the append;
- `wW` from `cW`: the stop (3748).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code jt cuts c0.i c0.S
sym_walk wS := run code jt cuts cS.i cS.S
sym_walk wM := run code jt cuts cM.i cM.S
sym_walk wD := run code jt cuts cD.i cD.S
sym_walk wJ := run code jt cuts cJ.i cJ.S
/-- The state at the store (3706, after `shlq $2, %rdi`), RDI `4 c` for a count `c`. -/
def storeS (c : Nat) : SState := wJ.S1.setReg .rdi (some (.lit (4 * c)))

sym_walk wJ0 := run code jt cuts 3706 (storeS 0)
sym_walk wJ1 := run code jt cuts 3706 (storeS 1)
sym_walk wJ2 := run code jt cuts 3706 (storeS 2)
sym_walk wJ3 := run code jt cuts 3706 (storeS 3)
sym_walk wR := run code jt cuts cR.i cR.S
sym_walk wW := run code jt cuts cW.i cW.S

/-! ## The edge checks, each in the module of its walk -/

/-- `sample_vec`'s call leaf of `w0`: the point's `Vec` at `320` (RDI), the `ProverState` at `960` (RSI), `log_n`
(RDX, ghost 18), RSP the callees' return slot. -/
theorem w0_regs : w0.S0.reg .rdi = some (.ptr 0 328) ∧ w0.S0.reg .rsi = some (.ptr 0 968) ∧
    w0.S0.reg .rdx = some (.var 18) ∧ w0.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`sample_vec`'s call to `cS`**: no result; `sample_vec` writes the point's `Vec` and the `ProverState`; the
walk writes the return slot. -/
theorem w0_ok : callOk2 [] [] [] c0 cS 1 w0.S0 [(0, 0, 8)] [(0, 328, 352), (0, 968, 1256)] [] = true ∧
    ([(0, 0, 8), (0, 328, 352), (0, 968, 1256)] : List (Nat × Nat × Nat)).all (covered [] [] c0 cS) = true ∧
    writesWithin w0.S0 [(0, 0, 8)] = true := by
  decide +kernel

/-- `mle_eval_par`'s call leaf of `wS`: the result at `1344` (RDI), the stack's buffer (RSI, ghost 19) and length
(RDX, R14's ghost), the point's buffer and length (RCX, R8: the `Vec`'s words at `328` and `336`), RSP the callees'
return slot. -/
theorem wS_regs : wS.S0.reg .rdi = some (.ptr 0 1352) ∧ wS.S0.reg .rsi = some (.var 19) ∧
    wS.S0.reg .rdx = some (.var Reg64.r14.idx) ∧ wS.S0.reg .rcx = some (.load 0 336 8) ∧
    wS.S0.reg .r8 = some (.load 0 344 8) ∧ wS.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- The walk `wS`'s writes: the return slot, the words at `480` and `512`. -/
def limS : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 488, 496), (0, 520, 528)]

/-- The value's limbs, `mle_eval_par`'s memory results: the words at `1344`, `1352`, `1360` (ghosts 20 to 22). -/
def resV : List (Nat × Nat × Nat) := [(0, 1352, 20), (0, 1360, 21), (0, 1368, 22)]

/-- **`mle_eval_par`'s call to `cM`**: the value at `1344`, its limbs the memory results `resV`. -/
theorem wS_ok : callOk2 [] [] resV cS cM 1 wS.S0 limS [(0, 1352, 1376)] [] = true ∧
    (limS ++ [(0, 1352, 1376)]).all (covered [] [20, 21, 22] cS cM) = true ∧ writesWithin wS.S0 limS = true := by
  decide +kernel

/-- `wM`'s panic jumps to its call with RSP as at the start. -/
theorem wM_stop_rsp : wM.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`wM`'s jump to the store's join** (fewer than four scalars waiting): the count the state's at `1192`. -/
theorem wM_join_ok : edgeOk2 [(23, .load 0 1200 8)] cM cJ 1 wM.S1 [] = true := by
  decide +kernel

/-- `duplex`'s call leaf of `wM`: the challenge at `480` (RDI), the state at `960` (RSI), RSP the callees' return
slot. -/
theorem wM_dup_regs : wM.S2.reg .rdi = some (.ptr 0 488) ∧ wM.S2.reg .rsi = some (.ptr 0 968) ∧
    wM.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`duplex`'s call to `cD`**: no result; `duplex` writes the challenge and the state's 240 bytes. -/
theorem wM_dup_ok : callOk2 [] [] [] cM cD 1 wM.S2 [(0, 0, 8)] [(0, 488, 512), (0, 968, 1208)] [] = true ∧
    ([(0, 0, 8), (0, 488, 512), (0, 968, 1208)] : List (Nat × Nat × Nat)).all (covered [] [] cM cD) = true ∧
    writesWithin wM.S2 [(0, 0, 8)] = true := by
  decide +kernel

/-- **`wD` to the store's join**: the count reloaded from `1192`. -/
theorem wD_ok : edgeOk2 [(23, .load 0 1200 8)] cD cJ 1 wD.S0 [] = true := by
  decide +kernel

/-- `wJ`'s jump to `slice_index_fail`'s call with RSP as at the start, and its stuck leaf at the store, RDI
`4 c` (the count, ghost 23, shifted). -/
theorem wJ_regs : wJ.S0.reg .rsp = some (.ptr 0 8) ∧
    wJ.S1.reg .rdi = some (.bin .shl .W64 (.var 23) (.lit 2)) := by
  decide +kernel

/-- The writes of the store for a count `c`: the return slot, the four lanes `4 c` from `992`, the count. -/
def limJ : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 968, 1256)]

/-- `do_reserve_and_handle`'s call leaves of `wJ0` to `wJ3`: the `RawVecInner` at `1200` (RDI), the proof's
length (RSI, the word at `1216`), `24` more (RDX), RSP the callees' return slot. -/
theorem wJ_res_regs : (wJ0.S0.reg .rdi = some (.ptr 0 1208) ∧ wJ0.S0.reg .rsi = some (.load 0 1224 8) ∧
      wJ0.S0.reg .rdx = some (.lit 24) ∧ wJ0.S0.reg .rsp = some (.ptr 0 0)) ∧
    (wJ1.S0.reg .rdi = some (.ptr 0 1208) ∧ wJ1.S0.reg .rsi = some (.load 0 1224 8) ∧
      wJ1.S0.reg .rdx = some (.lit 24) ∧ wJ1.S0.reg .rsp = some (.ptr 0 0)) ∧
    (wJ2.S0.reg .rdi = some (.ptr 0 1208) ∧ wJ2.S0.reg .rsi = some (.load 0 1224 8) ∧
      wJ2.S0.reg .rdx = some (.lit 24) ∧ wJ2.S0.reg .rsp = some (.ptr 0 0)) ∧
    (wJ3.S0.reg .rdi = some (.ptr 0 1208) ∧ wJ3.S0.reg .rsi = some (.load 0 1224 8) ∧
      wJ3.S0.reg .rdx = some (.lit 24) ∧ wJ3.S0.reg .rsp = some (.ptr 0 0)) := by
  decide +kernel

/-- **`do_reserve_and_handle`'s calls to `cR`**: no result; it writes the `RawVecInner` (`1200`, 16 bytes). -/
theorem wJ_res_ok :
    (callOk2 [] [] [] cJ cR 1 wJ0.S0 limJ [(0, 1208, 1224)] [] = true ∧ writesWithin wJ0.S0 limJ = true) ∧
    (callOk2 [] [] [] cJ cR 1 wJ1.S0 limJ [(0, 1208, 1224)] [] = true ∧ writesWithin wJ1.S0 limJ = true) ∧
    (callOk2 [] [] [] cJ cR 1 wJ2.S0 limJ [(0, 1208, 1224)] [] = true ∧ writesWithin wJ2.S0 limJ = true) ∧
    (callOk2 [] [] [] cJ cR 1 wJ3.S0 limJ [(0, 1208, 1224)] [] = true ∧ writesWithin wJ3.S0 limJ = true) ∧
    (limJ ++ [(0, 1208, 1224)]).all (covered [] [] cJ cR) = true := by
  decide +kernel

/-- The ghosts at the append: the proof's length (24), RBP and R13 (25, 26), region 1's base (27). -/
def σW (rbp r13 : Sym) : List (Nat × Sym) :=
  [(24, .load 0 1224 8), (25, rbp), (26, r13), (27, .bin .add .W64 (.load 0 1216 8) (.load 0 1224 8))]

/-- **The stores' jumps to the append** (room for the value), RBP and R13 as at the start. -/
theorem wJ_app_ok :
    edgeOk2 (σW (.var Reg64.rbp.idx) (.var Reg64.r13.idx)) cJ cW 1 wJ0.S1 limJ = true ∧
    edgeOk2 (σW (.var Reg64.rbp.idx) (.var Reg64.r13.idx)) cJ cW 1 wJ1.S1 limJ = true ∧
    edgeOk2 (σW (.var Reg64.rbp.idx) (.var Reg64.r13.idx)) cJ cW 1 wJ2.S1 limJ = true ∧
    edgeOk2 (σW (.var Reg64.rbp.idx) (.var Reg64.r13.idx)) cJ cW 1 wJ3.S1 limJ = true ∧
    limJ.all (covered (σW (.var Reg64.rbp.idx) (.var Reg64.r13.idx)) [] cJ cW) = true := by
  decide +kernel

/-- The store of `c` scalars waiting at a leaf `S`: the value's limbs (ghosts 20 to 22) and the tag at lane `4 c` of the
state (the frame's `960`, region 0's `968`), the count incremented (`stored`). -/
def StoredAt (S : SState) (c : Nat) : Prop :=
  ∀ j < 240, findWrite 0 (968 + j) S.mem =
    NativeRustcProverX64.Transcript.Observe.stored (.bin .add .W64 (.load 0 (968 + 232) 8) (.lit 1)) (.var 20)
      (.var 21) (.var 22) c j

/-- **The stores of `wJ0` to `wJ3`**, at the call of `do_reserve_and_handle` and at the jump to the append. -/
theorem wJ_stored : (StoredAt wJ0.S0 0 ∧ StoredAt wJ0.S1 0) ∧ (StoredAt wJ1.S0 1 ∧ StoredAt wJ1.S1 1) ∧
    (StoredAt wJ2.S0 2 ∧ StoredAt wJ2.S1 2) ∧ (StoredAt wJ3.S0 3 ∧ StoredAt wJ3.S1 3) := by
  unfold StoredAt
  decide +kernel

/-- The stores' writes: the callees' return slot, the state's 240 bytes. -/
def limSt : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 968, 1208)]

/-- **The stores of `wJ0` to `wJ3` write only `limSt`**, at both leaves. -/
theorem wJ_writes : (writesWithin wJ0.S0 limSt = true ∧ writesWithin wJ0.S1 limSt = true) ∧
    (writesWithin wJ1.S0 limSt = true ∧ writesWithin wJ1.S1 limSt = true) ∧
    (writesWithin wJ2.S0 limSt = true ∧ writesWithin wJ2.S1 limSt = true) ∧
    (writesWithin wJ3.S0 limSt = true ∧ writesWithin wJ3.S1 limSt = true) := by
  decide +kernel

/-- **`wR` to the append**: RBP and R13 reloaded from `1696` and `136`. -/
theorem wR_ok : edgeOk2 (σW (.load 0 1704 8) (.load 0 144 8)) cR cW 1 wR.S0 [] = true := by
  decide +kernel

/-- The writes of `wW`: the frame's slots from `2192` to `2432`, the proof's length, the value's 24 bytes after the
proof's. -/
def limW : List (Nat × Nat × Nat) := [(0, 1224, 1232), (0, 2200, 2440), (1, 0, 24)]

/-- `wW`'s leaf at the stop: RBP and R13 the ghosts', RSP as at the start, its writes in `limW`. -/
theorem wW_ok : wW.S0.reg .rbp = some (.var 25) ∧ wW.S0.reg .r13 = some (.var 26) ∧
    wW.S0.reg .rsp = some (.ptr 0 8) ∧ writesWithin wW.S0 limW = true := by
  decide +kernel

/-- The claim's words `wW` writes from `2360(%rsp)` (region 0's `2368`): the point's `Vec` (the words at `320`), the
offset `0`, the value's limbs. -/
def claimS : List Sym := [.load 0 328 8, .load 0 336 8, .load 0 344 8, .lit 0, .var 20, .var 21, .var 22]

/-- **`wW`'s writes**: the value's limbs in region 1 (after the proof's bytes), the proof's new length at `1216`
(region 0's `1224`), the claim. -/
theorem wW_writes : (∀ j < 3, ∀ i < 8, findWrite 1 (8 * j + i) wW.S0.mem = some (.var (20 + j), i)) ∧
    (∀ i < 8, findWrite 0 (1224 + i) wW.S0.mem = some (.bin .add .W64 (.lit 24) (.var 24), i)) ∧
    (∀ j < 7, ∀ i < 8, findWrite 0 (2368 + 8 * j + i) wW.S0.mem = some (claimS.getD j (.lit 0), i)) := by
  decide +kernel

end

end ProverAsm.Commit.X64.Ood
