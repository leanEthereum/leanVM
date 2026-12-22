module

public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Transcript.X64Tier.Grind.Cuts
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Transcript.X64Tier.Grind.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `grind`'s walks the later steps take

The walks from the cuts after the copy's `duplex` (`Cuts`). Each moves to the module whose proof
evaluates its states when that step is proved; `Entry` holds the entry's.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)

set_option Elab.async false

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
