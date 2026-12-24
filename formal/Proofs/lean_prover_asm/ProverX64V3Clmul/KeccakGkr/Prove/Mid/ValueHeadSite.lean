module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitJoin
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueJob

/-!
# `AtInstance::value`'s dispatch: `fold_reduce`'s site (x86-64)

`valueSite`: the dispatch kit's numbers for `fold_reduce`'s inlined pool dispatch (`1406`–`1531`):
the head (`IN_TASK`'s test at `1406`, its address the frame's word at code `32`), the task count at
code `128`, the inline path at `.LBB220_282` (`1558`), `drain`'s return (`1462`), the clear
(`1527`, after the join) and the dispatch's end (`1529`); the job's environment at code `192`; the
slots: `TOPOLOGY`'s second count (code `56`, `1414`) and the dispatch lock's address (code `16`,
`1443`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- **`fold_reduce`'s site.** -/
def valueSite : DispSite where
  head := 1406
  inl := 1558
  back := 1462
  tback := 1527
  clear := 1527
  done := 1529
  itS := .reg .r14
  itO := 48
  nS := .load 0 144 8
  data := 208
  vt := vVt
  tramp := vTramp
  slots := [(72, 8, .kept .rbx), (32, 8, .lock)]
  hslots := [(72, 8, .kept .rbx)]
  callRegs := []
  outRegs := []
  headRegs := []

end

end ProverX64V3Clmul.KeccakGkr.Prove
