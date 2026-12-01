module

public import X86.Auto.ViewSpec
public import X86.Auto.ViewVec

/-!
# `Projection::new` (`New_354f5ef1`): the contract as views

`Projection { terms, last: None, q: vec![F128::ZERO; terms.patterns.len() * blocks.len()],
rings: terms.rings.iter().map(|_| RingRun::ZERO).collect(), blocks }` (`stable_pcs`, `stack_open/basis.rs`): RDI the
result, RSI `terms`, RDX `blocks.start`, RCX `blocks.end`. The result's fields: `last` (a tag word, `None`) at 0, the
vector `q` at 520, the vector `rings` at 544, `terms` at 568, `blocks` at 576. A run is 3136 bytes, 32-aligned: its
first byte the `None` tag of `fold`, its mass and sigma the 2064 bytes from 1056 zero.

`PreV`: the frame with the callees' stack (`from_elem`'s window, `posix_memalign`'s, `memset`'s red zone), the result
(`&mut`), `terms` read-only; the product of `q`'s length and the rings' count within the allocator's limits (the Rust
panics otherwise). `PostV`: `PostBs` (the cells written, `Saved`, the blocks `q`'s and the runs' when nonempty),
the fields.
-/

namespace X86.Auto.ProjNew

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.RustStd

@[expose] public section

section
variable [AllocModel]

def outP (m : MachineData) : BitVec 64 := reg m .rdi
def termsP (m : MachineData) : BitVec 64 := reg m .rsi
def startW (m : MachineData) : BitVec 64 := reg m .rdx
def endW (m : MachineData) : BitVec 64 := reg m .rcx
/-- `terms.patterns.len()`. -/
def nq (m : MachineData) : BitVec 64 := word m.dmem (termsP m + BitVec.ofNat 64 40)
/-- `terms.rings.len()`. -/
def rn (m : MachineData) : Nat := (word m.dmem (termsP m + BitVec.ofNat 64 64)).toNat
/-- `blocks.len()`: the empty range for `end < start`. -/
def nb (m : MachineData) : BitVec 64 := if (startW m).toNat ≤ (endW m).toNat then endW m - startW m else 0
/-- `q`'s length, `patterns.len() * blocks.len()` (wrapping, as the release build does). -/
def nOf (m : MachineData) : Nat := (nb m * nq m).toNat
/-- The frame: `from_elem`'s window (the largest callee's), then the pushes and the locals. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 392)

def own (m : MachineData) : List Rng := [(W m, stack + 400), (outP m, 592)]
def ro (m : MachineData) : List Rng := [(termsP m, 72)]

/-- A run of zero mass: `fold = None` and the 2064 bytes of mass and sigma zero. -/
def runZero (d : DataMem) (a : BitVec 64) : Prop :=
  d.get? a = some 0 ∧ ∀ i < 2064, d.get? (a + BitVec.ofNat 64 (1056 + i)) = some 0

/-- The rings' decoder: a run is its 3136 bytes. -/
def decRun : Dec Prop :=
  ⟨3136, runZero, fun d d' a h => by
    unfold runZero
    have h0 := h 0 (by decide)
    rw [BitVec.add_zero] at h0
    rw [h0]
    refine congrArg (_ ∧ ·) (propext ⟨fun hh i hi => ?_, fun hh i hi => ?_⟩)
    · rw [← h (1056 + i) (by omega)]; exact hh i hi
    · rw [h (1056 + i) (by omega)]; exact hh i hi⟩

structure PreV (m : MachineData) : Prop where
  sep : Sep m.dmem (own m) (ro m)
  sp : stack + 392 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  n16 : 16 * nOf m ≤ 9223372036854775800
  rings : rn m ≤ 2941126287262364

/-- **The postcondition**: the window and the result written (`Eff`), `Saved`; `q`'s buffer (when it has a capacity) and
the runs' (when there are rings) fresh since the entry, registered, apart, the runs 32-aligned; every other registry
entry at a byte of data memory kept; the result's fields: `last` a `None` tag, `q` (header words, `n` zero items),
    the `rings` vector
of zero runs (dangling `32` when empty), `terms` and the range. -/
def PostV (m m' : MachineData) : Prop :=
  ∃ (qp rp : BitVec 64) (qc : Nat), nOf m ≤ qc ∧ qc * 16 < 2 ^ 63 ∧
    Eff m.dmem m'.dmem [(W m, stack + 400), (outP m, 592)] ∧ Saved m m' ∧
    (qc ≠ 0 → qp ≠ 0 ∧ Fresh m.dmem m'.dmem qp (qc * 16) ∧ live m'.dmem qp = some (qc * 16)) ∧
    (rn m ≠ 0 → rp ≠ 0 ∧ Fresh m.dmem m'.dmem rp (3136 * rn m) ∧ live m'.dmem rp = some (3136 * rn m) ∧
      rp.toNat % 32 = 0 ∧ (qc ≠ 0 → Ap (qp, 16 * qc) (rp, 3136 * rn m))) ∧
    (∀ q, (qc ≠ 0 → q ≠ qp) → (rn m ≠ 0 → q ≠ rp) → (m.dmem.get? q).isSome →
      live m'.dmem q = live m.dmem q) ∧
    (rn m = 0 → rp = 32) ∧ word m'.dmem (outP m) = 0 ∧
    (word m'.dmem (outP m + BitVec.ofNat 64 520)).toNat = qc ∧ word m'.dmem (outP m + BitVec.ofNat 64 528) = qp ∧
    (word m'.dmem (outP m + BitVec.ofNat 64 536)).toNat = nOf m ∧
    (∀ t < nOf m, word m'.dmem (qp + BitVec.ofNat 64 (16 * t)) = 0 ∧
      word m'.dmem (qp + BitVec.ofNat 64 (16 * t + 8)) = 0) ∧
    VecV decRun m'.dmem (outP m + BitVec.ofNat 64 544) rp (rn m) (rn m) (fun _ => True) ∧
    word m'.dmem (outP m + BitVec.ofNat 64 568) = termsP m ∧
    word m'.dmem (outP m + BitVec.ofNat 64 576) = startW m ∧ word m'.dmem (outP m + BitVec.ofNat 64 584) = endW m

end

end

end X86.Auto.ProjNew
