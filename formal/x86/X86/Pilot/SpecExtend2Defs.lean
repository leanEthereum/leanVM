module

public import X86.Pilot.SpecExtendKit
public import X86.Pilot.Memcpy

/-!
# `Vec<F128>::spec_extend` from a slice: the contract

`v.extend_from_slice(s)` for `Vec<F128>` (`self`, the slice's start and end; `stable_lean_vm_core`'s copy):
`reserve(self, n)` with `n = (end - start) / 16`; then `memcpy(ptr + 16 len, start, end - start)` when the slice is
not empty, and `len += n`. The precondition, the postcondition and the geometry of the frame.
-/

namespace X86.Pilot.SpecExtend2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

@[expose] public section

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def srcOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- `end - start`, as the binary computes it. -/
def nB (m : MachineData) : BitVec 64 := reg m .rdx - reg m .rsi
/-- The slice's bytes. -/
def bOf (m : MachineData) : Nat := (nB m).toNat
/-- The slice's elements. -/
def nOf (m : MachineData) : Nat := bOf m / 16
def lenOf (m : MachineData) : Nat := lenW m.dmem (selfOf m)
def capOf (m : MachineData) : Nat := capW m.dmem (selfOf m)
def ptrOf (m : MachineData) : BitVec 64 := ptrW m.dmem (selfOf m)
/-- The elements' bytes. -/
def lenB (m : MachineData) : Nat := 16 * lenOf m
/-- The old buffer. -/
def Old (m : MachineData) : BitVec 64 → Prop := InRange (ptrOf m) (oszW 16 m.dmem (selfOf m))
/-- The frame: the callees' return address, five pushes, the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(8, reg m .rbx), (16, reg m .r12), (24, reg m .r13), (32, reg m .r14), (40, reg m .r15), (48, word m.dmem (rspOf m))]

section
variable [AllocModel]

/-- The window: `reserve`'s, then the frame; `stack + 264` bytes below RSP, then the return address. -/
def WS (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 264)

/-- The precondition: the window data memory, not wrapping, apart from the registry, the stack aligned as at a call;
the header (`Hdr`); the slice's bytes a multiple of 16, data memory, not wrapping, apart from the window, the header,
the old buffer and the registry; a growth's new layout `max 4 (max (2 cap) (len + n))` elements at most
`isize::MAX - 7` bytes (the Rust panics otherwise); DF clear. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 264 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (WS m) (stack + 272)
  wNw : NoWrap (WS m) (stack + 272)
  wG : Apart (WS m) (stack + 272) base size
  hdr : Hdr 16 m.dmem (selfOf m) (WS m) (stack + 272)
  b16 : bOf m % 16 = 0
  bMap : Mapped m.dmem (srcOf m) (bOf m)
  bNw : NoWrap (srcOf m) (bOf m)
  bW : Apart (srcOf m) (bOf m) (WS m) (stack + 272)
  bS : Apart (srcOf m) (bOf m) (selfOf m) 24
  bG : Apart (srcOf m) (bOf m) base size
  bO : capOf m ≠ 0 → Apart (srcOf m) (bOf m) (ptrOf m) (capOf m * 16)
  fit : capOf m - lenOf m < nOf m → lenOf m + nOf m < 2 ^ 64 ∧
    max 4 (max (2 * capOf m) (lenOf m + nOf m)) * 16 ≤ 2 ^ 63 - 8
  df : m.df = false

/-- What the call changes: the header, the old and new buffers, the registry and the stack below the return
address. -/
def Chg (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 24 q ∨ Old m q ∨ InRange (ptrW d (selfOf m)) (capW d (selfOf m) * 16) q ∨
    InRange base size q ∨ InRange (WS m) (stack + 264) q

/-- The postcondition: room for the `n` elements (`Room`), `len + n` the new length, the slice's bytes at
`ptr + 16 len`;
every byte outside the header, the buffers, the registry and the stack as it was; the callee-saved registers kept,
every data byte outside the old buffer still data memory. -/
def Post (m m' : MachineData) : Prop :=
  Room 16 (nOf m) m.dmem m'.dmem (selfOf m) ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m + nOf m) ∧
    bytesOf m'.dmem (ptrW m'.dmem (selfOf m) + BitVec.ofNat 64 (lenB m)) (bOf m) =
      bytesOf m.dmem (srcOf m) (bOf m) ∧
    SameOutside m.dmem m'.dmem (Chg m m'.dmem) ∧ SavedOut m m' (Old m)

theorem geo {m : MachineData} (h : Pre m) :
    (WS m).toNat = (rspOf m).toNat - (stack + 264) ∧ (F m).toNat = (rspOf m).toNat - 48 ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h0 := h.sp
  have h1 := h.wNw
  unfold NoWrap at h1
  have e1 : (WS m).toNat = (rspOf m).toNat - (stack + 264) := toNat_below h0
  exact ⟨e1, toNat_below (by omega), by omega⟩

/-- The frame within the window: data memory, not wrapping, apart from the registry. -/
theorem frame_ok {m : MachineData} (h : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (F m) 56 ∧ NoWrap (F m) 56 ∧ Apart (F m) 56 base size := by
  obtain ⟨hW, hF, hE⟩ := geo h
  have h0 := h.sp
  have g := h.wG
  unfold Apart at g
  obtain ⟨hm, hn⟩ := part_ok h.wMap h.wNw hk (b := F m) (n := 56) (by omega) (by omega)
  exact ⟨hm, hn, by unfold Apart; omega⟩

omit [AllocModel] in
theorem f56 (m : MachineData) : F m + BitVec.ofNat 64 56 = rspOf m + 8#64 := by
  unfold F
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [AllocModel] in
theorem f48 (m : MachineData) : F m + BitVec.ofNat 64 48 = rspOf m := below_add _ _

end

end

end X86.Pilot.SpecExtend2
