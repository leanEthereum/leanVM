module

public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.Basic
public import Bridge.ProverX64V3Clmul.Code.Ntt.ReplicateClosure1Closure0
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.ReplicateClosure1Closure0

/-!
# `replicate`'s task closure, run by the symbolic executor (x86-64)

The code (`ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0`, blocks `b0` to `b14`):

- `b0`: seven pushes, then `lo ≥ hi` to the epilogue (`.L…_10`, `b13`);
- `b1`: the closure's address to R15, `replicas`' address to R12, `16384` to R13, `memcpy`'s GOT word
  to RBP, `hi` to RBX, `t = lo` to R14; then the task loop (`.L…_2`);
- the task's head (`b5`, `b6`): `replicas` to RCX (zero: the panic, `b14`), then a 64-bit `div` when
  `t` or `replicas` is `2^32` or more (`b7`), else a 32-bit one (`.L…_4`, `b10`), each around the `div`
  the executor does not follow (`slice`); the remainder zero to `.L…_7` (`b11`): `in_place` skips the
  task (`.L…_9`); else `.L…_8` (`b3`): `memcpy(dst + 8 (rem · msg_len + start), msg + 8 start, 8 len)`;
- `.L…_9` (`b4`): the next task, or the epilogue (`b13`: the pops and `ret`).

Regions: at the entry (`entryS`) the frame (the 64 bytes below the entry's RSP and the return
address), the word at RDI, the closure's five words, `memcpy`'s GOT slot; at the task's head
(`headS`) the frame (RSP at its offset 8), the closure, and the five captured values (read-only).
Each path from the `div` to the copy runs on into `b3` (`copy64n` …).
-/

namespace ProverX64V3Clmul.Ntt.Replicate

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0

@[expose] public section

/-- At the entry: the frame (RSP at its offset 64), the word at RDI, the closure (its address that
word), `memcpy`'s GOT slot (read-only but the frame). -/
def entryS : SState := initRo [1, 2, 3] [72, 8, 40, 8] [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)]
  [(gotLabel "memcpy", 3)] [] [(.load 1 0 8, 2, 0)]

/-- At the entry, the frame only (no task: `b0` to the epilogue). -/
def entry0S : SState := init [72] [(.rsp, .ptr 0 64)]

/-- At the task's head: the frame (RSP at its offset 8), the closure (R15), `replicas` (R12),
`in_place`, `msg_len`, the window's base and the message's address (from the closure's words), RBP
`memcpy`, R13 the chunk. -/
def headS : SState := initRo [1, 2, 3, 4, 5, 6] [72, 40, 8, 1, 8, 8, 8]
  [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.r12, .ptr 2 0), (.rbp, .label "memcpy"), (.r13, .lit 16384)] []
  [] [(.load 1 8 8, 3, 0), (.load 1 16 8, 4, 0), (.load 1 24 8, 5, 0), (.load 1 32 8, 6, 0)]

/-- After `div`: RAX and RDX the environment's variables `0` (quotient) and `1` (remainder). -/
def divS (S : SState) : SState :=
  ((S.setReg .rax (some (.var 0))).setReg .rdx (some (.var 1))).setFlags unknownFlags

/-- At the epilogue: the frame, RSP at its offset 8. -/
def epiS : SState := init [72] [(.rsp, .ptr 0 8)]

/-- `lo ≥ hi`: no task. -/
def noTaskC : SBool := .not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))

/-- `replicas = 0`: the panic. -/
def zeroC : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 2 0 8) (.load 2 0 8)) (.lit 0)

/-- `t` and `replicas` below `2^32`: the 32-bit `div`. -/
def smallC : SBool :=
  .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.reg .r14) (.load 2 0 8)) (.lit 32)) (.lit 0)

/-- The remainder zero. -/
def remC : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 1) (.var 1)) (.lit 0)

/-- `in_place`. -/
def inPlaceC : SBool := .not (.cmp .eq .W8 (.load 3 0 1) (.lit 0))

/-- The registers the loop keeps across a task's head. -/
def loopRegs : List Reg64 := [.rbx, .rsp, .rbp, .r12, .r13, .r14, .r15]

/-- `S` keeps `headS`'s values of the loop's registers. -/
def keepsLoop (S : SState) : Bool := loopRegs.all (fun r ↦ S.reg r == headS.reg r) && S.mem == []

/-- The paths from the task's head to the `div`, 64- and 32-bit. -/
def pre64Path : List (List Directive × Option Label) :=
  [(b5, none), (b6, none), (slice b7 0 2, none)]
def pre32Path : List (List Directive × Option Label) :=
  [(b5, none), (b6, some ".LReplicateClosure1Closure0_4"), (slice b10 0 3, none)]

/-- From the `div` to the copy (`n`: remainder nonzero; `z`: zero, not in place) or to the next task
(`s`: skipped). -/
def p64nPath : List (List Directive × Option Label) :=
  [(slice b7 3 2, none), (b8, some ".LReplicateClosure1Closure0_8")]
def p64zPath : List (List Directive × Option Label) :=
  [(slice b7 3 2, some ".LReplicateClosure1Closure0_7"), (b11, none), (b12, some ".LReplicateClosure1Closure0_8")]
def p64sPath : List (List Directive × Option Label) :=
  [(slice b7 3 2, some ".LReplicateClosure1Closure0_7"), (b11, some ".LReplicateClosure1Closure0_9")]
def p32nPath : List (List Directive × Option Label) :=
  [(slice b10 4 2, some ".LReplicateClosure1Closure0_8")]
def p32zPath : List (List Directive × Option Label) :=
  [(slice b10 4 2, none), (b11, none), (b12, some ".LReplicateClosure1Closure0_8")]
def p32sPath : List (List Directive × Option Label) :=
  [(slice b10 4 2, none), (b11, some ".LReplicateClosure1Closure0_9")]

/-- Into a `div`: RAX the dividend, RDX zero, RCX `replicas`, the loop's registers kept. -/
def preOk (S : SState) (rax : Sym) : Bool :=
  S.reg .rax == some rax && S.reg .rdx == some (.lit 0) && S.reg .rcx == some (.load 2 0 8) && keepsLoop S

/-- The copy's chunk length, `min chunk (msg_len - start)`, as `b3` computes it. -/
def lenS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 4 0 8) (.bin .shl .W64 (.var 0) (.lit 14))) (.lit 16384)))
    (.lit 16384) (.bin .sub .W64 (.load 4 0 8) (.bin .shl .W64 (.var 0) (.lit 14)))

/-- The copy's destination, `dst + 8 (rem · msg_len) + 8 start`. -/
def dstS : Sym := .bin .add .W64 (.bin .shl .W64 (.var 0) (.lit 17))
  (.bin .add .W64 (.load 5 0 8) (.bin .shl .W64 (.bin .mul .W64 (.var 1) (.load 4 0 8)) (.lit 3)))

/-- The copy's source, `msg + 8 start`. -/
def srcS : Sym := .bin .add .W64 (.load 6 0 8) (.bin .shl .W64 (.var 0) (.lit 17))

/-- The copy's bytes, `8 len`. -/
def cntS : Sym := .bin .shl .W32 lenS (.lit 3)

/-- **The copy's call**: `memcpy(dst + 8 (rem · msg_len) + 8 start, msg + 8 start, 8 len)` (the
quotient and the remainder the environment's variables `0` and `1`), RSP the frame's base with the
return address there, the loop's registers but RSP kept. -/
def copyOk (S : SState) (x : Exit) : Bool :=
  x == .call "memcpy" &&
    S.reg .rdi == some dstS && S.reg .rsi == some srcS && S.reg .rdx == some cntS &&
    S.reg .rsp == some (.ptr 0 0) &&
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun r ↦ S.reg r == headS.reg r) &&
    S.mem == [⟨0, 0, 8, .retAddr⟩]

/-- **The entry into the loop**: RBX `hi`, R14 `lo`, R15 the closure, R12 `replicas`' address, R13
the chunk, RBP the GOT word, RSP at the frame's offset 8; the pushed registers at 8 to 56. -/
def entOk (S : SState) : Bool :=
  S.reg .rbx == some (.reg .rdx) && S.reg .r14 == some (.reg .rsi) && S.reg .r15 == some (.load 1 0 8) &&
    S.reg .r12 == some (.load 2 0 8) && S.reg .r13 == some (.lit 16384) && S.reg .rbp == some (.load 3 0 8) &&
    S.reg .rsp == some (.ptr 0 8) &&
    S.mem == [⟨0, 8, 8, .reg .rax⟩, ⟨0, 16, 8, .reg .rbx⟩, ⟨0, 24, 8, .reg .r12⟩, ⟨0, 32, 8, .reg .r13⟩,
      ⟨0, 40, 8, .reg .r14⟩, ⟨0, 48, 8, .reg .r15⟩, ⟨0, 56, 8, .reg .rbp⟩]

end

set_option Elab.async false

sym_part entZ := pathPart [(b0, some ".LReplicateClosure1Closure0_10")] entry0S
sym_part zret := exec b13 entZ.out
sym_part ent := pathPart [(b0, none), (b1, some ".LReplicateClosure1Closure0_2")] entryS
sym_part pre64 := pathPart pre64Path headS
sym_part pre32 := pathPart pre32Path headS
sym_part p64n := pathPart p64nPath (divS pre64.out)
sym_part p64z := pathPart p64zPath (divS pre64.out)
sym_part p64s := pathPart p64sPath (divS pre64.out)
sym_part p32n := pathPart p32nPath (divS pre32.out)
sym_part p32z := pathPart p32zPath (divS pre32.out)
sym_part p32s := pathPart p32sPath (divS pre32.out)
sym_part copy64n := exec b3 p64n.out
sym_part copy64z := exec b3 p64z.out
sym_part copy32n := exec b3 p32n.out
sym_part copy32z := exec b3 p32z.out
sym_part tail := exec b4 (init [])
sym_part epi := exec b13 epiS

public section

theorem entZ_exit : entZ.exit = .cond (condsB [(noTaskC, true)]) "" := by decide +kernel
theorem zret_exit : zret.exit = .ret (.load 0 64 8) := by decide +kernel
theorem zret_rsp : zret.out.reg .rsp = some (.ptr 0 ((64 + 8 : Nat) : Int)) := by decide +kernel
theorem zret_keeps : keeps entry0S zret.out = true := by decide +kernel
theorem zret_mem : ∀ w ∈ zret.out.mem, w.r = 0 ∧ w.off + w.n ≤ 64 := by decide +kernel

theorem ent_exit : ent.exit = .cond (condsB [(noTaskC, false)]) "" := by decide +kernel
theorem ent_ok : entOk ent.out = true := by decide +kernel

theorem pre64_exit : pre64.exit = .cond (condsB [(zeroC, false), (smallC, false)]) "" := by decide +kernel
theorem pre64_ok : preOk pre64.out (.reg .r14) = true := by decide +kernel
theorem pre32_exit : pre32.exit = .cond (condsB [(zeroC, false), (smallC, true)]) "" := by decide +kernel
theorem pre32_ok : preOk pre32.out (.un .trunc .W32 (.reg .r14)) = true := by decide +kernel

theorem p64n_exit : p64n.exit = .cond (condsB [(remC, false)]) "" := by decide +kernel
theorem p64z_exit : p64z.exit = .cond (condsB [(remC, true), (inPlaceC, false)]) "" := by decide +kernel
theorem p64s_exit : p64s.exit = .cond (condsB [(remC, true), (inPlaceC, true)]) "" := by decide +kernel
theorem p32n_exit : p32n.exit = .cond (condsB [(.not remC, true)]) "" := by decide +kernel
theorem p32z_exit : p32z.exit = .cond (condsB [(.not remC, false), (inPlaceC, false)]) "" := by decide +kernel
theorem p32s_exit : p32s.exit = .cond (condsB [(.not remC, false), (inPlaceC, true)]) "" := by decide +kernel
theorem to_skip_ok : keepsLoop p64s.out = true ∧ keepsLoop p32s.out = true := by decide +kernel

theorem copy_ok : copyOk copy64n.out copy64n.exit = true ∧ copyOk copy64z.out copy64z.exit = true ∧
    copyOk copy32n.out copy32n.exit = true ∧ copyOk copy32z.out copy32z.exit = true := by decide +kernel

theorem tail_exit : tail.exit = .cond (.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r14) (.lit 1)))
    ".LReplicateClosure1Closure0_10" := by decide +kernel
theorem tail_r14 : tail.out.reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)) := by decide +kernel
theorem tail_keeps : [Reg64.rbx, .rbp, .r12, .r13, .r15, .rsp].all (fun r ↦ tail.out.reg r == some (.reg r)) = true ∧
    tail.out.mem = [] := by decide +kernel

theorem epi_exit : epi.exit = .ret (.load 0 64 8) := by decide +kernel
theorem epi_rsp : epi.out.reg .rsp = some (.ptr 0 72) := by decide +kernel
theorem epi_mem : epi.out.mem = [] := by decide +kernel
/-- The entry pushes the registers to the frame's offsets 8 to 56. -/
theorem ent_pushed : ∀ q ∈ [(16, Reg64.rbx), (24, .r12), (32, .r13), (40, .r14), (48, .r15), (56, .rbp)],
    firstOverlap 0 q.1 8 ent.out.mem = some ⟨0, q.1, 8, .reg q.2⟩ := by decide +kernel

theorem ent_mem : ∀ w ∈ ent.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 64 := by decide +kernel

theorem label10 : label_10Offset = b13Offset := by decide

theorem epi_regs : epi.out.reg .rbx = some (.load 0 16 8) ∧ epi.out.reg .r12 = some (.load 0 24 8) ∧
    epi.out.reg .r13 = some (.load 0 32 8) ∧ epi.out.reg .r14 = some (.load 0 40 8) ∧
    epi.out.reg .r15 = some (.load 0 48 8) ∧ epi.out.reg .rbp = some (.load 0 56 8) := by decide +kernel

/-- The paths in the code. -/
theorem paths_at :
    (pathAt code [(b0, some ".LReplicateClosure1Closure0_10")] 0).map Prod.snd = some b13Offset ∧
      (pathAt code [(b0, none), (b1, some ".LReplicateClosure1Closure0_2")] 0).map Prod.snd = some b5Offset ∧
      (pathAt code pre64Path b5Offset).map Prod.snd = some (b7Offset + 2) ∧
      (pathAt code pre32Path b5Offset).map Prod.snd = some (b10Offset + 3) ∧
      (pathAt code p64nPath (b7Offset + 3)).map Prod.snd = some b3Offset ∧
      (pathAt code p64zPath (b7Offset + 3)).map Prod.snd = some b3Offset ∧
      (pathAt code p64sPath (b7Offset + 3)).map Prod.snd = some b4Offset ∧
      (pathAt code p32nPath (b10Offset + 4)).map Prod.snd = some b3Offset ∧
      (pathAt code p32zPath (b10Offset + 4)).map Prod.snd = some b3Offset ∧
      (pathAt code p32sPath (b10Offset + 4)).map Prod.snd = some b4Offset := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Replicate
