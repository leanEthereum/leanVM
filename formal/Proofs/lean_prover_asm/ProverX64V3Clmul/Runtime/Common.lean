module

public import Elf.X64.Frame
public import Elf.X64.Got
public import Elf.X64.Sym.Run
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.ProverAsm.Statement.Runtime.Libc

/-!
# What the runtime's contracts need at a call site

A call into the C library from the prover's code applies the callee's contract (`Spec.apply`) at a
state that the caller's own blocks reach. These lemmas carry the caller's facts there:

- `StackOk.mono`, `StackOk.of_same`: a smaller stack, and the stack after writes elsewhere.
- `RtPre.of_same`: the runtime's precondition survives the caller's writes outside the runtime's
  memory and the scratch stack, with RSP unchanged.
- `retOf_congr`: the return address of states with the same RSP and the same bytes there.
- `df_then`: the direction flag kept along a run, where every step keeps it (`DfKept`).
- `inRange_add`: the bytes from an address are in its range.
- `BytesAt.of_same`, `bytesOf_congr`: bytes read where memory is the same.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

theorem StackOk.mono {m : MachineData} {S S' : Nat} (h : StackOk m S) (hle : S' ≤ S) :
    StackOk m S' := by
  refine ⟨by have := h.1; omega, h.2.1, fun i hi ↦ ?_⟩
  have := h.2.2 (S - S' + i) (by omega)
  have hS := h.1
  rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - S' + i) =
    rspOf m - BitVec.ofNat 64 S' + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := (rspOf m).isLt
      omega] at this

/-- The stack of a state with the same RSP whose memory keeps the mapped bytes. -/
theorem StackOk.of_same {m m' : MachineData} {S : Nat} (h : StackOk m S)
    (hr : rspOf m' = rspOf m) (hk : Kept m.dmem m'.dmem) : StackOk m' S := by
  rw [StackOk, hr]
  exact ⟨h.1, h.2.1, fun i hi ↦ hk _ (h.2.2 i hi)⟩

/-- The scratch stack depends only on RSP. -/
theorem scratch_congr {m m' : MachineData} {S : Nat} (hr : rspOf m' = rspOf m) :
    scratch m' S = scratch m S := by
  unfold scratch
  rw [hr]

/-- **The runtime's precondition after the caller's writes**: RSP unchanged, the mapped bytes
kept, and memory changed only at bytes `W` that the runtime does not own. -/
theorem RtPre.of_same {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}
    {W : BitVec 64 → Prop} (h : RtPre rt S σ m) (hr : rspOf m' = rspOf m)
    (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem W)
    (hown : ∀ p, W p → ¬ σ.own p) : RtPre rt S σ m' :=
  ⟨StackOk.of_same h.1 hr hk, rt.inv_frame σ _ _ h.2.1 fun p hp ↦ hw p fun hW ↦ hown p hW hp, h.2.2.1,
    fun p hp ↦ h.2.2.2 p (by rwa [scratch_congr hr] at hp)⟩

/-- **The direction flag along a run**: where every step keeps it, a run's continuation may assume
the flag as at the run's start. -/
theorem df_then [Host] (hk : DfKept) {Q R : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) Q s)
    (cont : ∀ st, Q st → st.data.df = s.data.df → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R s :=
  Eventually.bind (h.dfKept hk) fun st hq ↦ cont st hq.1 hq.2

/-- The return address of states with the same RSP and the same bytes there. -/
theorem retOf_congr {m m' : MachineData} (hr : rspOf m' = rspOf m)
    (h : ∀ j < 8, m'.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 j)) : retOf m' = retOf m := by
  unfold retOf
  rw [hr, loadInt_congr h]

/-- Bytes kept where memory is the same. -/
theorem BytesAt.of_same {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hs : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs := fun i hi ↦ (hs i hi).trans (h i hi)

/-- `bytesOf` reads only its bytes. -/
theorem bytesOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (hs : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    NativeRustcX64.bytesOf d' a n = NativeRustcX64.bytesOf d a n := by
  unfold NativeRustcX64.bytesOf
  exact List.map_congr_left fun i hi ↦ by rw [hs i (List.mem_range.mp hi)]

/-- The bytes `[a, a + n)` are all of `InRange a n`'s. -/
theorem inRange_add {a : BitVec 64} {n i : Nat} (hn : n < 2 ^ 64) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

end

end ProverX64V3Clmul.Runtime
