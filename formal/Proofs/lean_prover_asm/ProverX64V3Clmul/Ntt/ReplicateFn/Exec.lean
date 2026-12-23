module

public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverX64V3Clmul.Code.Ntt.SourceReplicate
public import ProverX64V3Clmul.Ntt.ReplicateFn.WakeGot
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import Bridge.ProverAsm.Statement.Runtime.Pool
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.SourceReplicate
public meta import ProverX64V3Clmul.Ntt.ReplicateFn.WakeGot

/-!
# `source::replicate`'s walks (x86-64)
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.SourceReplicate
open ProverX64V3Clmul.Pool (slice)
open ProverAsm.Runtime (topologyLabel poolLabel globalPanicCountLabel inTaskDtpoffLabel inTaskTlsIndexLabel)

@[expose] public section

def frameBytes : Nat := 184

def entryS : SState := init [frameBytes] [(.rsp, .ptr 0 176)]

def divS (i j : Nat) (S : SState) : SState :=
  ((S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags

def taskS : SState := initRo [1] [frameBytes, 20, 1] [(.rsp, .ptr 0 8)] [(topologyLabel, 1)] []
  [(.bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel), 2, 0)]

def lockS : SState := initRo [1, 2] [frameBytes, 12, 8, 640] [(.rsp, .ptr 0 8)]
  [(poolLabel, 1), (globalPanicCountLabel, 2)] [] [(.load 1 0 8, 3, 0)]

def wake0S : SState := init [640] [(.r14, .ptr 0 0)]

def callS : SState := init [frameBytes, 640] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

def joinS : SState := init [640] [(.r14, .ptr 0 0)]

def unlockS : SState := initRo [1] [640, 8] [(.r14, .ptr 0 0), (.rbx, .ptr 0 536)] [(globalPanicCountLabel, 1)]

def inl0S : SState :=
  (initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 48 8, 0, 88), (.load 0 88 8, 0, 64),
    (.label "memcpy@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8 (.label "memcpy")

def headS : SState :=
  (initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 0 88), (.r12, .ptr 0 64),
    (.rbp, .label "memcpy"), (.r13, .lit 16384)] [] []
    [(.load 0 96 8, 0, 23), (.load 0 104 8, 0, 56), (.load 0 112 8, 0, 72), (.load 0 120 8, 0, 80)])

def replWakeRegs : ProverX64V3Clmul.Runtime.WakeLoop.WakeRegs := ⟨.rbx, .r15, .r13, .r12, [.r14, .rbp]⟩

def doneS : SState := init [frameBytes, 1] [(.rsp, .ptr 0 8)] [] [] [(.load 0 24 8, 1, 0)]

end

set_option Elab.async false

public abbrev cuts : List Nat := [68, 105, 111, 122, 127, 176, 208, 212, 238, 248, 255, 266, 267, 272,
  275, 278, 285, 292, 302, 309, 316, 322, 332, 342, 351, 362, 368, 374, 380]

sym_walk wEntry := run code (jumpTable code) cuts 0 entryS
sym_walk wDiv64 := run code (jumpTable code) cuts 19 (divS 0 1 wEntry.S2)
sym_walk wDiv32 := run code (jumpTable code) cuts 25 (divS 0 1 wEntry.S1)
sym_walk wTask := run code (jumpTable code) cuts 52 taskS
sym_walk wLock := run code (jumpTable code) cuts 68 lockS
sym_walk wWake0 := run code (jumpTable code) cuts 238 wake0S
sym_walk wHead := run code (jumpTable code) cuts 248 (ProverX64V3Clmul.Runtime.WakeLoop.WakeRegs.wakeS replWakeRegs)
sym_walk wPark := run code (jumpTable code) cuts 255 (parkSG replWakeRegs)
sym_walk wBack := run code (jumpTable code) cuts 266 (init [])
sym_walk wCall := run code (jumpTable code) cuts 105 callS
sym_walk wJoin0 := run code (jumpTable code) cuts 109 joinS
sym_walk wClose := run code (jumpTable code) cuts 111 joinS
sym_walk wSpin := run code (jumpTable code) cuts 122 joinS
sym_walk wUnlock := run code (jumpTable code) cuts 127 unlockS
sym_walk wInl0 := run code (jumpTable code) cuts 176 inl0S
sym_walk wInlHead := run code (jumpTable code) cuts 212 headS
sym_walk wInl64 := run code (jumpTable code) cuts 223 (divS 0 1 wInlHead.S2)
sym_walk wInl32 := run code (jumpTable code) cuts 231 (divS 0 1 wInlHead.S1)
sym_walk wNext := run code (jumpTable code) cuts 208 (init [])
sym_walk wDone := run code (jumpTable code) cuts 351 doneS
#print wInlHead.S0
#print wInl64.S0
#print wUnlock.S0
#print wEntry.S0
#print wEntry.S1
#print wTask.S0
#print wTask.S2
#print wTask.S3
#print wLock.S4
#print wWake0.S0
#print wHead.S0
#print wHead.S1
#print wHead.S2
#print wPark.S0
#print wPark.S1
#print wBack.S0
#print wCall.S0
#print wJoin0.S0
#print wClose.S0
#print wClose.S1
#print wSpin.S0
#print wUnlock.S0
#print wUnlock.S1
#print wUnlock.S2
#print wInl0.S0
#print wInl0.S1
#print wInlHead.S0
#print wInlHead.S1
#print wInlHead.S2
#print wInl64.S0
#print wInl64.S1
#print wInl32.S0
#print wInl32.S1
#print wNext.S0
#print wDone.S0
