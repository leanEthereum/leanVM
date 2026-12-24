module

public import ProverX64V3Clmul.Ntt.Transpose.Contract
public import ProverAsm.Runtime.X64.ReservePcs

/-!
# `pcsReserveSym` is `ReservePcs.reserveSym`

The transpose's contract names `pcs`'s `do_reserve_and_handle` `pcsReserveSym`; its machine proof
(`ProverAsm.Runtime.X64.ReservePcs`) names it `reserveSym`. This module, which imports both, states
that they are one label (`pcsReserveSym_eq`) and gives the transpose's and the deep closure's callee
contract on `Vec<Line>` from the allocator's (`reserve_spec`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.RawVec

public section

/-- **The two names of `pcs`'s `do_reserve_and_handle` are one label.** -/
theorem pcsReserveSym_eq : pcsReserveSym = ProverAsm.Runtime.X64.ReservePcs.reserveSym := by
  simp [pcsReserveSym, ProverAsm.Runtime.X64.ReservePcs.reserveSym]

/-- **`pcsReserveSym`'s contract on `Vec<Line>`**, from the allocator's contracts with `Salloc` bytes
of stack each, for a budget `Sres` of at least `Salloc + Rf` (`ReservePcs.reserve_pcs_spec`). -/
theorem reserve_spec [Host] {k kf : Nat} (hp : Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {rt : Runtime}
    {Salloc Sres : Nat} (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc)
    (hfree : FreeSpec rt Salloc) (hS : Salloc + ProverAsm.Runtime.X64.ReservePcs.Rf ≤ Sres) :
    ReserveSpecFor pcsReserveSym lineBytes lineBytes true rt Sres := by
  rw [pcsReserveSym_eq]
  exact ProverAsm.Runtime.X64.ReservePcs.reserve_pcs_spec hp hpf hpm hcpy hfree hS

end

end ProverX64V3Clmul.Ntt.Transpose
