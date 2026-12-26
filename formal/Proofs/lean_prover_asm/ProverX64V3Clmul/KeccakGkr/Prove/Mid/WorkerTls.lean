module

public import ProverX64V3Clmul.Mle.FillTab.Contract

/-!
# `WORKER_ID`'s thread-local access at a dispatch (x86-64)

`parallel::WORKER_ID` is a thread-local of the `parallel` crate, read by local-dynamic access: the
module's block (`__tls_get_addr` on the `tls_index` `WORKER_ID@TLSLD`) plus its `@DTPOFF`. Two facts
a dispatch site needs that `ProvePre` and `DispAt` leave unstated, shared by the sites of
`Witness::prove`:

- `WorkerIdCell X`: the dispatching thread's `WORKER_ID` (`DispAt`'s `X.cell`, holding `X.w0`) is at
  the module's block `X.tb + X.dtp` (the one `IN_TASK` is read from, `Disp.it`) plus `WORKER_ID`'s
  `@DTPOFF`. An inline path reads it there: `prove`'s `AtInstance::value` inline path loads the
  block from code `72` (stored at `745`) and reads `WORKER_ID@DTPOFF(%rax)` (directives
  `1559`–`1563`).
- `WorkerTls Rd d X`: the `tls_index` `WORKER_ID@TLSLD` is 16 bytes of data memory that do not wrap
  around, its offset word (at `+8`) `X.dtp`, all read bytes (`Rd`). A trampoline calls
  `__tls_get_addr` on it (`drain_into_slots`' closure, `.Lfunc_begin270`: `leaq
  WORKER_ID@TLSLD(%rip), %rdi`), so its contract's invariant states it.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Mle.FillTab (Disp)

@[expose] public section

variable [Kraken.Labels]

/-- `parallel::WORKER_ID`'s thread-local value. -/
def workerIdLabel : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL"

/-- `WORKER_ID`'s offset in the module's block (`…@DTPOFF`). -/
def workerIdDtpoff : Label := workerIdLabel ++ "@DTPOFF"

/-- `WORKER_ID`'s `tls_index` (`…@TLSLD`). -/
def workerIdTlsIndex : Label := workerIdLabel ++ "@TLSLD"

/-- **The dispatching thread's `WORKER_ID` cell** is the module's block plus `WORKER_ID@DTPOFF`. -/
def WorkerIdCell (X : Disp) : Prop :=
  X.cell = X.tb + BitVec.ofNat 64 X.dtp + addrOf workerIdDtpoff

/-- **`WORKER_ID`'s `tls_index`**: 16 bytes of data memory that do not wrap around, its offset word
`X.dtp`, read bytes. -/
def WorkerTls (Rd : BitVec 64 → Prop) (d : DataMem) (X : Disp) : Prop :=
  Mapped d (addrOf workerIdTlsIndex) 16 ∧ NoWrap (addrOf workerIdTlsIndex) 16 ∧
    WordAt d (addrOf workerIdTlsIndex + 8#64) 8 X.dtp ∧
    ∀ i < 16, Rd (addrOf workerIdTlsIndex + BitVec.ofNat 64 i)

end

end ProverX64V3Clmul.KeccakGkr.Prove
