module

public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverAsm.Statement.TranscriptTier.Grind
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `ProverState::grind` of the x86v3clmul tier: the cuts and the walks

The frame (region 0, ghost 17 its base) is the 680 bytes from 672 below the entry's RSP: the
callees' return slot at 0, `grind`'s 616 bytes from 8 (`F`, RSP after the prologue, is the base
plus 8), the pushed RBX, R12 to R15 and RBP at 624 to 664, the return address at 672. Region 1 is the
`ProverState` (RDI at the entry, 288 bytes). From the window loop on, region 2 is the thread's
`IN_TASK` byte and region 3 `TOPOLOGY`'s 24 bytes (read-only).

The frame's slots, as offsets in region 0 (`F + o` is `o + 8`):

- `36`: the bits (`17`, 4 bytes); `80`: the nonce's lane `4 p`; `424`: the template (200 bytes);
- `184` to `424`: the copy of the state, which the copy's `duplex` and the zero nonce change;
- `64`: `IN_TASK`'s address; `72`: the windows left;
- `88`: `best`; `96`: the closure's environment `[&best, &ctx]`; `136`: the window's first batch;
- `144`: `ctx = [&inner, &w]`; `160`: `inner = [&template, &lane, &bits]`;
- `120`: the state's lanes' address; `128`: the state's address.

The cuts:

- `entry` (0): the state's ground empty (else `panic_fmt`), with four scalars waiting the copy's
  `duplex` (`afterDup0`, 36), else `join0` (37);
- `join0` (37): the count `p < 4` (ghost 30); the walk stops at the zero nonce's store, which the
  executor cannot place (`stuck0`); for each `p` the walk goes on with RDI the literal `4 p`
  (`wStore00` to `wStore03`), copies the lanes into the template, and calls `__tls_get_addr` (`afterTls`, 78);
- `afterTls` (78): RAX the thread's block (ghost 31), to the window head;
- `win` (90): RAX the windows left (ghost 32), R15 the window's first batch (ghost 33), R14
  `IN_TASK`; `IN_TASK` clear (else `panic_fmt`), set; `TOPOLOGY`'s `Once` word `0` (else its
  initialization, infeasible); fewer than two threads to the scan (`scan`, 117), else to the
  dispatch (153), whose block `DispatchSpec` states;
- `scan` (117): RCX the task (ghost 36), `best` still `usize::MAX`; past the window or at `best` to the join (259), else
  `first_nonce` (`afterScan`, 140); a hit takes the task into `best` by `fetch_min` and joins;
- `joinW` (259): `IN_TASK` cleared; no hit to the next window (or the return with `1` after the
  last), else `first_nonce` on the batch (`afterBatch`, 275), its nonce in RDX;
- `hit` (391): the state's ground empty (else `panic_fmt`), with four scalars waiting `duplex`
  (`afterDup1`, 402), else `join1` (404);
- `join1` (404): the count `p < 4` (ghost 39); the walk stops at the nonce's store (`stuck1`); for
  each `p` (`wStore10` to `wStore13`) the walk stores the nonce and its tag, then calls `duplex` (`ground`, 418);
- `ground` (418): the challenge into the state's ground, the proof's room checked: with fewer than
  24 bytes `do_reserve_and_handle` (`grown`, 499), else `push` (428);
- `push` (428): RSI the proof's length (ghost 40), region 2 the 24 bytes after the proof's bytes
  (ghost 41); the nonce sent, AL `0`, the return.

Each cut's registers are the callee-saved ones at their entry values (`saved`) but those it names.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)

set_option Elab.async false

@[expose] public section

/-- The registers the prologue keeps, at their entry values. -/
def saved : List (Reg64 × Sym) :=
  [.rbx, .rbp, .r12, .r13, .r14, .r15].map fun r => (r, .var r.idx)

/-- `saved` with the registers of `ov` replaced, and RSP after the prologue. -/
def setRegs (ov : List (Reg64 × Sym)) : List (Reg64 × Sym) :=
  (.rsp, .ptr 0 8) :: ov ++ saved.filter fun p => !ov.any (·.1 == p.1)

/-- The frame's words every cut knows: the pushed registers and the return address. -/
def pushWords : List Write :=
  [⟨0, 624, 8, .var Reg64.rbx.idx⟩, ⟨0, 632, 8, .var Reg64.r12.idx⟩, ⟨0, 640, 8, .var Reg64.r13.idx⟩,
    ⟨0, 648, 8, .var Reg64.r14.idx⟩, ⟨0, 656, 8, .var Reg64.r15.idx⟩, ⟨0, 664, 8, .var Reg64.rbp.idx⟩,
    ⟨0, 672, 8, .var 16⟩]

/-- The entry: the frame (672 bytes and the return address), the state at RDI; the copy's `duplex`
returns to 36. -/
def entry : Cut2 := Cut2.entry 672 [(Reg64.rdi.idx, 288)] [] [] 36 [1]

/-- The regions of the first phase: the frame, the state. -/
def rs0 : List (Nat × Nat) := [(17, 680), (Reg64.rdi.idx, 288)]

/-- After the copy's `duplex` (36): RBX the state. -/
def afterDup0 : Cut2 where
  i := 36
  rs := rs0
  regs := setRegs [(.rbx, .ptr 1 0)]
  words := pushWords
  ro := [1]
  dirty := [(0, 0, 624)]

/-- `.LBB151_3` (37): RDI and the copy's count `p` (ghost 30), below four; `__tls_get_addr`
returns to 78. -/
def join0 : Cut2 where
  i := 37
  rs := rs0
  regs := setRegs [(.rbx, .ptr 1 0), (.rdi, .var 30)]
  words := pushWords ++ [⟨0, 416, 8, .var 30⟩]
  bounds := [(.var 30, 4)]
  ro := [1]
  dirty := [(0, 0, 624)]
  ret := 78

/-- The words of the zero nonce's phase: the bits, the state's lanes and address, the inner
environment `[&template, &lane, &bits]`. -/
def stateWords : List Write :=
  [⟨0, 36, 4, .lit 17⟩, ⟨0, 120, 8, .ptr 1 32⟩, ⟨0, 128, 8, .ptr 1 0⟩,
    ⟨0, 160, 8, .ptr 0 424⟩, ⟨0, 168, 8, .ptr 0 80⟩, ⟨0, 176, 8, .ptr 0 36⟩]

/-- After `__tls_get_addr` (78): RAX the thread's block (ghost 31), RBX the state, RBP `CLOSED`;
the lane `4 p` (ghost 30). -/
def afterTls : Cut2 where
  i := 78
  rs := rs0
  regs := setRegs [(.rbx, .ptr 1 0), (.rax, .var 31), (.rbp, .lit 9223372036854775808)]
  words := pushWords ++ stateWords ++ [⟨0, 80, 8, .var 30⟩]
  ro := [1]
  dirty := [(0, 0, 624)]

/-- The regions of the window loop: the frame, the state, `IN_TASK` (ghost 34), `TOPOLOGY`
(ghost 35). -/
def rsW : List (Nat × Nat) := rs0 ++ [(34, 1), (35, 24)]

/-- The words of the window loop: the pushes, the state's, the lane, `IN_TASK`'s address. -/
def loopWords : List Write :=
  pushWords ++ stateWords ++ [⟨0, 80, 8, .var 30⟩, ⟨0, 64, 8, .ptr 2 0⟩]

/-- The window head (90): RAX the windows left (ghost 32), R15 the window's first batch (ghost 33),
R14 `IN_TASK`, RBP `CLOSED`. -/
def win : Cut2 where
  i := 90
  rs := rsW
  labels := [(ProverAsm.Runtime.topologyLabel, 3)]
  ro := [1, 3]
  dirty := [(0, 0, 624), (2, 0, 1)]
  words := loopWords
  regs := setRegs [(.rax, .var 32), (.r15, .var 33), (.r14, .ptr 2 0),
    (.rbp, .lit 9223372036854775808)]

/-- The words in a window: the loop's, the closure's environment and its context, the window's
first batch, the windows left. -/
def winWords : List Write :=
  loopWords ++ [⟨0, 96, 8, .ptr 0 88⟩, ⟨0, 104, 8, .ptr 0 144⟩, ⟨0, 144, 8, .ptr 0 160⟩,
    ⟨0, 152, 8, .ptr 0 136⟩, ⟨0, 136, 8, .var 33⟩, ⟨0, 72, 8, .var 32⟩]

/-- The scan's head (117): RCX the task (ghost 36), RBX `best`'s address, R13 `ctx`'s; `best`
still `usize::MAX`, `IN_TASK` set; `first_nonce` returns to 140. -/
def scan : Cut2 where
  i := 117
  rs := rsW
  labels := [(ProverAsm.Runtime.topologyLabel, 3)]
  ro := [1, 3]
  dirty := [(0, 0, 624), (2, 0, 1)]
  words := winWords ++ [⟨0, 88, 8, .lit 18446744073709551615⟩, ⟨2, 0, 1, .lit 1⟩]
  regs := setRegs [(.rcx, .var 36), (.rbx, .ptr 0 88), (.r13, .ptr 0 144), (.r15, .var 33),
    (.r14, .ptr 2 0), (.rbp, .lit 9223372036854775808)]
  ret := 140

/-- After the scan's `first_nonce` (140): RAX its tag (ghost 37), R12 the task. -/
def afterScan : Cut2 where
  i := 140
  rs := rsW
  labels := [(ProverAsm.Runtime.topologyLabel, 3)]
  ro := [1, 3]
  dirty := [(0, 0, 624), (2, 0, 1)]
  words := winWords ++ [⟨0, 88, 8, .lit 18446744073709551615⟩, ⟨2, 0, 1, .lit 1⟩]
  regs := setRegs [(.rax, .var 37), (.r12, .var 36), (.rbx, .ptr 0 88), (.r13, .ptr 0 144),
    (.r15, .var 33), (.r14, .ptr 2 0), (.rbp, .lit 9223372036854775808)]

/-- The join (259): the window's dispatch or scan done, `IN_TASK` set; `first_nonce` returns to
275. -/
def joinW : Cut2 where
  i := 259
  rs := rsW
  labels := [(ProverAsm.Runtime.topologyLabel, 3)]
  ro := [1, 3]
  dirty := [(0, 0, 624), (2, 0, 1)]
  words := winWords
  regs := setRegs [(.r15, .var 33), (.r14, .ptr 2 0), (.rbp, .lit 9223372036854775808)]
  ret := 275

/-- After the batch's `first_nonce` (275): RAX its tag (ghost 37), RDX its nonce (ghost 38). -/
def afterBatch : Cut2 where
  i := 275
  rs := rsW
  labels := [(ProverAsm.Runtime.topologyLabel, 3)]
  ro := [1, 3]
  dirty := [(0, 0, 624), (2, 0, 1)]
  words := winWords
  regs := setRegs [(.rax, .var 37), (.rdx, .var 38), (.r15, .var 33), (.r14, .ptr 2 0),
    (.rbp, .lit 9223372036854775808)]

/-- The words of the hit path: the pushes, the state's address. -/
def hitWords : List Write := pushWords ++ [⟨0, 120, 8, .ptr 1 32⟩, ⟨0, 128, 8, .ptr 1 0⟩]

/-- The hit (391): RDX the nonce (ghost 38); the state's `duplex` returns to 402. -/
def hit : Cut2 where
  i := 391
  rs := rs0
  dirty := [(0, 0, 624)]
  words := hitWords
  regs := setRegs [(.rdx, .var 38)]
  ret := 402

/-- After the state's `duplex` (402): RBX the nonce, R14 the state. -/
def afterDup1 : Cut2 where
  i := 402
  rs := rs0
  dirty := [(0, 0, 624), (1, 0, 288)]
  words := hitWords
  regs := setRegs [(.rbx, .var 38), (.r14, .ptr 1 0)]

/-- `.LBB151_85` (404): RDI the count `p` (ghost 39), below four; RDX the nonce, R14 the state;
the last `duplex` returns to 418. -/
def join1 : Cut2 where
  i := 404
  rs := rs0
  dirty := [(0, 0, 624), (1, 0, 288)]
  words := hitWords
  regs := setRegs [(.rdi, .var 39), (.rdx, .var 38), (.r14, .ptr 1 0)]
  bounds := [(.var 39, 4)]
  ret := 418

/-- After the last `duplex` (418): RBX the nonce, R14 the state; `do_reserve_and_handle` returns
to 499. -/
def ground : Cut2 where
  i := 418
  rs := rs0
  dirty := [(0, 0, 624), (1, 0, 288)]
  words := hitWords
  regs := setRegs [(.rbx, .var 38), (.r14, .ptr 1 0)]
  ret := 499

/-- After `do_reserve_and_handle` (499): RBX the nonce, R14 the state. -/
def grown : Cut2 := { ground with i := 499, ret := 0 }

/-- `.LBB151_88` (428): RSI the proof's length (ghost 40), the 24 bytes after the proof's bytes
(region 2, ghost 41). -/
def push : Cut2 where
  i := 428
  rs := rs0 ++ [(41, 24)]
  dirty := [(0, 0, 624), (1, 0, 288)]
  words := hitWords
  regs := setRegs [(.rbx, .var 38), (.r14, .ptr 1 0), (.rsi, .var 40)]
  aliases := [(.bin .add .W64 (.load 1 248 8) (.var 40), 2, 0)]

/-- The walks' cuts. -/
def cuts : List Nat := [36, 37, 78, 90, 117, 140, 153, 259, 275, 391, 402, 404, 418, 428, 499]

/-- The state where the walk from `join0` stops, at the zero nonce's store. -/
def stuck0 : SState :=
  match (run code (jumpTable code) cuts join0.i join0.S).bind (·.getLast?) with
  | some lf => lf.S
  | none => init []

/-- At the zero nonce's store with `p` scalars waiting: RDI the lane index `4 p`. -/
def store0S (p : Nat) : SState := stuck0.setReg .rdi (some (.lit (4 * p)))

/-- The state where the walk from `join1` stops, at the nonce's store. -/
def stuck1 : SState :=
  match (run code (jumpTable code) cuts join1.i join1.S).bind (·.getLast?) with
  | some lf => lf.S
  | none => init []

/-- At the nonce's store with `p` scalars waiting: RDI the lane index `4 p`. -/
def store1S (p : Nat) : SState := stuck1.setReg .rdi (some (.lit (4 * p)))

end

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wDup0 := run code (jumpTable code) cuts afterDup0.i afterDup0.S
sym_walk wJoin0 := run code (jumpTable code) cuts join0.i join0.S
sym_walk wStore00 := run code (jumpTable code) cuts 47 (store0S 0)
sym_walk wStore01 := run code (jumpTable code) cuts 47 (store0S 1)
sym_walk wStore02 := run code (jumpTable code) cuts 47 (store0S 2)
sym_walk wStore03 := run code (jumpTable code) cuts 47 (store0S 3)
sym_walk wTls := run code (jumpTable code) cuts afterTls.i afterTls.S
sym_walk wWin := run code (jumpTable code) cuts win.i win.S
sym_walk wScan := run code (jumpTable code) cuts scan.i scan.S
sym_walk wAfterScan := run code (jumpTable code) cuts afterScan.i afterScan.S
sym_walk wJoinW := run code (jumpTable code) cuts joinW.i joinW.S
sym_walk wBatch := run code (jumpTable code) cuts afterBatch.i afterBatch.S
sym_walk wHit := run code (jumpTable code) cuts hit.i hit.S
sym_walk wDup1 := run code (jumpTable code) cuts afterDup1.i afterDup1.S
sym_walk wJoin1 := run code (jumpTable code) cuts join1.i join1.S
sym_walk wStore10 := run code (jumpTable code) cuts 409 (store1S 0)
sym_walk wStore11 := run code (jumpTable code) cuts 409 (store1S 1)
sym_walk wStore12 := run code (jumpTable code) cuts 409 (store1S 2)
sym_walk wStore13 := run code (jumpTable code) cuts 409 (store1S 3)
sym_walk wGround := run code (jumpTable code) cuts ground.i ground.S
sym_walk wGrown := run code (jumpTable code) cuts grown.i grown.S
sym_walk wPush := run code (jumpTable code) cuts push.i push.S

end ProverAsm.Transcript.X64Tier.Grind
