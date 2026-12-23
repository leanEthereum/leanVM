module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueHeadSite
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueZeroWalks
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueXorCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispEnter
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueHeadSite
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueXorCuts
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispEnter
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueZeroWalks
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `AtInstance::value`'s dispatch: the walks to the pool's test (x86-64)

- `w1394`: from the tags zeroed (`c1394`), the stores `1395`–`1404` (the buffer at code `0` and
  `1032`, `T` at `144`, `48` and `1048`, `1` at `1040`, `&1032` at `192`, `&240` at `200`) and
  `IN_TASK`'s address into R14 (`1405`), to the head (`1406`);
- `wHead`: the head (`valueSite.headS`): `IN_TASK` set (`2385`), `TOPOLOGY` uninitialized
  (`2415`), fewer than two tasks or threads (`1558`, twice), else `POOL`'s test (`1420`).

The words of the dispatch's end (`c1529`), sorted by where they come from (`c1529_words`): a frame
word the head's walk leaves (`headWord`: one of `c1394`'s it does not touch, or one it writes),
the site's slot at code `56` (`slotWord`, `TOPOLOGY`'s second count from RBX), or a GOT slot
(`headGotWord`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve
open ProverX64V3Clmul.Runtime (untouched)

set_option Elab.async false

public section

/-- The head walk's stops. -/
@[expose] def headCuts : List Nat := [2385, 2415, 1558, 1420]

sym_walk w1394 := run code jt ([1406] ++ stopSites) c1394.i c1394.S
sym_walk wHead := run code jt headCuts valueSite.head valueSite.headS

end

public section

/-- `w1394`'s leaf: RSP, R14 `IN_TASK`'s address, writes in the frame that miss the task count
(code `128`), `IN_TASK`'s address (code `32`) and the first claim's `mu`. -/
theorem w1394_ok : w1394.S0.reg .rsp = some (.ptr 0 16) ∧ w1394.S0.reg .r14 = some (.var 112) ∧
    writesWithin w1394.S0 lim0 = true ∧ writesWithin w1394.S0 [(0, 8, 1576)] = true ∧
    untouched 0 144 8 w1394.S0.mem = true ∧ untouched 0 48 8 w1394.S0.mem = true := by
  heavy_decide

/-- The words `w1394`'s leaf reads at the head: the task count, `IN_TASK`'s address. -/
theorem c1394_words : (⟨0, 144, 8, .var 123⟩ : Write) ∈ c1394.words ∧
    (⟨0, 48, 8, .var 112⟩ : Write) ∈ c1394.words := by
  decide

/-- **A frame word the head's walk leaves**: from offset `16`, off the site's slots (`32`, `72`),
ghosts only; one of `c1394`'s the walk does not touch, or one the walk writes. -/
@[expose] def headWord (w : Write) : Bool :=
  w.r == 0 && w.n == 8 && decide (16 ≤ w.off) && decide (w.off + 8 ≤ 2016) &&
    decide (w.off + 8 ≤ 32 ∨ 40 ≤ w.off) && decide (w.off + 8 ≤ 72 ∨ 80 ≤ w.off) &&
    w.v.ghostOnly &&
    ((decide (w ∈ c1394.words) && untouched 0 w.off 8 w1394.S0.mem) ||
      ProverX64V3Clmul.Runtime.wroteAt 0 w.off 8 w.v w1394.S0.mem)

/-- The site's slot at code `56`: `TOPOLOGY`'s second count (RBX). -/
@[expose] def slotWord : Write := ⟨0, 72, 8, .var 128⟩

/-- A runtime function's GOT slot, one of `c1394`'s label regions. -/
@[expose] def headGotWord (w : Write) : Bool :=
  ProverAsm.Runtime.runtimeSyms.any fun l ↦
    c1394.labels.lookup (gotLabel l) == some w.r && w.off == 0 && w.n == 8 && decide (w.v = .label l)

/-- **Every word of the dispatch's end** is a head word, the slot or a GOT slot. -/
theorem c1529_words : c1529.words.all (fun w ↦ headWord w || decide (w = slotWord) || headGotWord w) =
    true := by
  heavy_decide

/-- `w1394` keeps RBX `TOPOLOGY`'s second count. -/
theorem w1394_rbx : w1394.S0.reg .rbx = some (.var 128) := by heavy_decide

/-- The head's leaves at the inline path and at `POOL`'s test pass the kit's checks. -/
theorem wHead_ok : leafOk valueSite [] wHead.S2 = true ∧ leafOk valueSite [] wHead.S3 = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
