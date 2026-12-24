module

public import ProverAsm.Runtime.X64.Reserve
public meta import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Runtime.X64.FinishGrowPcs
public meta import ProverAsm.Runtime.X64.FinishGrowPcs
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal2
public meta import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal2
public import Bridge.ProverAsm.Statement.Runtime.Tls

/-!
# `do_reserve_and_handle` of `pcs`, on `Vec<Line>`

`pcs`'s copy of `RawVecInner::reserve::do_reserve_and_handle` (`reserveSym`) takes the element's
alignment and size in RCX and R8 like `lean_vm_core`'s, whose code it is with its labels renamed
(`pcs_copy`): `Reserve.reserve_specQ_relabel` serves it, under the contract of `pcs`'s own
`finish_grow` for the alignment `64` of a `Line` (`FinishGrowPcs.fg_spec_pcs`).

The budget: `posix_memalign`, `memcpy` and `free` each take `Salloc` bytes of stack;
`do_reserve_and_handle`'s frames (`Rf`) are its own 48 bytes and `finish_grow`'s 80, so the
reserve's budget `Sres` is at least `Salloc + Rf`.

Every stop is at `raw_vec::handle_error` (`reserve_pcs_he`), RDI its `TryReserveError`'s first word:
zero (`CapacityOverflow`, an internal panic) after `len + additional` overflowed
(`reserve_pcs_ovf`), the alignment `64` (`AllocError`, an allocation failure) for a failed
`posix_memalign`. Under the caller's bounds, which exclude both overflows (the sum's and the
layout's), the only stop is the allocation failure (`reserve_pcs_alloc`).
-/

namespace ProverAsm.Runtime.X64.ReservePcs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime.X64.Reserve ProverAsm.Statement.RawVec ProverAsm.Statement.TranscriptTier

set_option Elab.async false

public section

/-- `RawVecInner::reserve::do_reserve_and_handle::<Global>`, `pcs`'s. -/
@[expose] def reserveSym : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-- `do_reserve_and_handle`'s frames above the allocator: its own 48 bytes (two pushes, 24 bytes,
`finish_grow`'s return slot) and `finish_grow`'s 80 (six pushes, 24 bytes, the allocator's return
slot). -/
@[expose] def Rf : Nat := 128

/-- **`pcs`'s `do_reserve_and_handle` is `lean_vm_core`'s**, its labels renamed: its symbol, its
`finish_grow`'s, and the same `handle_error`. -/
theorem pcs_copy :
    ProverX64V3Clmul.Std.AllocGlobal2.code =
        ProverX64V3Clmul.Runtime.ReserveCore.code.map
          (relabel (relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code
            ProverX64V3Clmul.Std.AllocGlobal2.code)) ∧
      relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Std.AllocGlobal2.code
        coreReserveSym = reserveSym ∧
      relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Std.AllocGlobal2.code
        FinishGrow.fgSym = FinishGrowPcs.fgSym ∧
      relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Std.AllocGlobal2.code
        handleErrorSym = handleErrorSym := by
  heavy_decide

/-- **`pcs`'s `do_reserve_and_handle` on `Vec<Line>` returns grown or stops at `handle_error`**,
from the allocator's contracts with `Salloc` bytes of stack each, for a budget `Sres` of at least
`Salloc + Rf`; RDI at the stop as `Reserve.ResStop` says. -/
theorem reserve_pcs_he [Host] {k kf : Nat} (hp : Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {rt : Runtime}
    {Salloc Sres : Nat} (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc)
    (hfree : FreeSpec rt Salloc) (hS : Salloc + Rf ≤ Sres) (σ0 : RtState) (h : VecHdr)
    (m0 : MachineData) (hpre : ReservePreFor lineBytes lineBytes true rt Sres σ0 h m0) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ ReservePostFor lineBytes lineBytes rt Sres σ0 h m0 st.data) ∨
      ResStop lineBytes lineBytes h m0 st) ⟨m0, Kraken.label! reserveSym⟩ := by
  obtain ⟨hc, hr, hf, hh⟩ := pcs_copy
  rw [← hr]
  exact reserve_he_relabel _ (hc ▸ hp) (hf ▸ FinishGrowPcs.fg_spec_pcs hpf hpm hcpy hfree) hh
    (by unfold Rf at hS; omega) (by decide) (by decide) σ0 h m0 hpre

/-- **Under the caller's bounds, `pcs`'s `do_reserve_and_handle` on `Vec<Line>` returns grown or
stops at an allocation failure** (`handle_error` with RDI, the alignment `64`, not zero): the length
plus the additional count fits in 64 bits (no `CapacityOverflow` from the sum), and `newCap`'s
capacity of 64-byte lines plus the alignment fits in `2^63` (no `CapacityOverflow` from the
layout), with `newCap` the largest of `len + additional`, twice the capacity (`0` for an empty
`Vec`) and 4. -/
theorem reserve_pcs_alloc [Host] {k kf : Nat}
    (hp : Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {rt : Runtime}
    {Salloc Sres : Nat} (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc)
    (hfree : FreeSpec rt Salloc) (hS : Salloc + Rf ≤ Sres) (σ0 : RtState) (h : VecHdr)
    (m0 : MachineData) (hpre : ReservePreFor lineBytes lineBytes true rt Sres σ0 h m0)
    (hB1 : (reg m0 .rsi).toNat + (reg m0 .rdx).toNat < 2 ^ 64)
    (hB2 : lineBytes * newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat lineBytes +
      lineBytes ≤ 2 ^ 63) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ ReservePostFor lineBytes lineBytes rt Sres σ0 h m0 st.data) ∨
      (AtHandleError st ∧ reg st.data .rdi ≠ 0)) ⟨m0, Kraken.label! reserveSym⟩ :=
  (reserve_pcs_he hp hpf hpm hcpy hfree hS σ0 h m0 hpre).mono fun _ hs => hs.imp_right
    fun ⟨he, hr⟩ => ⟨he, hr.elim (fun ⟨hc, _⟩ => absurd hc (by omega)) fun ⟨_, hr⟩ => hr hB2⟩

/-- **When `len + additional` overflows, `pcs`'s `do_reserve_and_handle` stops at `handle_error`
with RDI zero** (`CapacityOverflow`): not an allocation failure. -/
theorem reserve_pcs_ovf [Host] {k kf : Nat}
    (hp : Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {rt : Runtime}
    {Salloc Sres : Nat} (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc)
    (hfree : FreeSpec rt Salloc) (hS : Salloc + Rf ≤ Sres) (σ0 : RtState) (h : VecHdr)
    (m0 : MachineData) (hpre : ReservePreFor lineBytes lineBytes true rt Sres σ0 h m0)
    (hov : 2 ^ 64 ≤ (reg m0 .rsi).toNat + (reg m0 .rdx).toNat) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ ReservePostFor lineBytes lineBytes rt Sres σ0 h m0 st.data) ∨
      (AtHandleError st ∧ reg st.data .rdi = 0)) ⟨m0, Kraken.label! reserveSym⟩ :=
  (reserve_pcs_he hp hpf hpm hcpy hfree hS σ0 h m0 hpre).mono fun _ hs => hs.imp_right
    fun ⟨he, hr⟩ => ⟨he, hr.elim (fun ⟨_, h0⟩ => h0) fun ⟨hc, _⟩ => absurd hc (by omega)⟩

/-- **The contract of `pcs`'s `do_reserve_and_handle` on `Vec<Line>`** (64-byte elements aligned to
64), from the allocator's contracts: `reserve_pcs_he`, `handle_error` a stop entry. -/
theorem reserve_pcs_spec [Host] {k kf : Nat} (hp : Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {rt : Runtime}
    {Salloc Sres : Nat} (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc)
    (hfree : FreeSpec rt Salloc) (hS : Salloc + Rf ≤ Sres) :
    ReserveSpecFor reserveSym lineBytes lineBytes true rt Sres := fun σ0 h m0 hpre =>
  (reserve_pcs_he hp hpf hpm hcpy hfree hS σ0 h m0 hpre).mono fun _ hst =>
    hst.imp_right fun hr => hr.1.atStop

end

end ProverAsm.Runtime.X64.ReservePcs
