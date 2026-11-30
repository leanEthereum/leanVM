module

public import X86.Pilot.Reg0Inv
public import X86.Pilot.MallocKit

/-!
# Std: an allocator call's window inside a caller's stack range

Every call of `malloc`, `calloc`, `realloc` or `free` asks `Alloc.Base` (its window of `stack + 8` bytes below RSP
data memory, not wrapping, apart from the registry) and, for a block it frees or moves, `Alloc.Owned`. A caller
states its stack once as a `StackRange` `(W, N)` (data memory, not wrapping, apart from the registry), and each call
gives only that its window and return address lie inside it (`Within`, two inequalities on numbers):
`StackRange.toBase`, `.owned`, `.mallocPre`, `.callocPre`, `.freePre`, `.freeNull`, `.reallocPre`. `of_stk` takes a
`MallocKit.Stk` frame, `of_kept` carries a range over a callee, `sub` takes a part.
-/

namespace X86.RustStd

open X86 X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel]

/-- **A caller's stack range** `(W, N)`: data memory, not wrapping, apart from the registry. -/
structure StackRange (d : DataMem) (W : BitVec 64) (N : Nat) : Prop where
  map : Mapped d W N
  nw : NoWrap W N
  rg : Apart W N base size

/-- An allocator call's window and return address inside `(W, N)`. -/
structure Within (W : BitVec 64) (N : Nat) (m : MachineData) : Prop where
  lo : W.toNat + stack ≤ (rspOf m).toNat
  hi : (rspOf m).toNat + 8 ≤ W.toNat + N

theorem win_toNat {W : BitVec 64} {N : Nat} {m : MachineData} (h : Within W N m) :
    (win m).toNat = (rspOf m).toNat - stack := by
  unfold win
  exact toNat_below (by have := h.lo; omega)

/-- Through a callee that keeps data memory. -/
theorem StackRange.of_kept {d d' : DataMem} {W : BitVec 64} {N : Nat} (h : StackRange d W N) (hk : Kept d d') :
    StackRange d' W N :=
  ⟨h.map.of_kept hk, h.nw, h.rg⟩

/-- A part of the range. -/
theorem StackRange.sub {d : DataMem} {W W' : BitVec 64} {N N' : Nat} (h : StackRange d W N)
    (h1 : W.toNat ≤ W'.toNat) (h2 : W'.toNat + N' ≤ W.toNat + N) : StackRange d W' N' := by
  have g := h.rg
  have nw := h.nw
  unfold Apart at g
  unfold NoWrap at nw
  exact ⟨mapped_sub h.map h.nw h1 h2, by unfold NoWrap; omega, by unfold Apart; omega⟩

/-- A `MallocKit.Stk` frame's window, frame and return address. -/
theorem StackRange.of_stk {fr : Nat} {m : MachineData} (h : Pilot.MallocKit.Stk fr m) :
    StackRange m.dmem (Pilot.MallocKit.W fr m) (stack + fr + 8) :=
  ⟨h.wMap, h.wNw, h.wG⟩

/-- **`Alloc.Base`** at a call whose window lies in the range. -/
theorem StackRange.toBase {m : MachineData} {W : BitVec 64} {N : Nat} (h : StackRange m.dmem W N)
    (hw : Within W N m) (hdf : m.df = false) : Base m := by
  have e := win_toNat hw
  have g := h.rg
  have nw := h.nw
  have := hw.lo
  have := hw.hi
  unfold Apart at g
  unfold NoWrap at nw
  exact ⟨by omega, mapped_sub h.map h.nw (by omega) (by omega), by unfold NoWrap; omega,
    by unfold Apart; omega, hdf⟩

/-- **`Alloc.Owned`**: a live block apart from the range is apart from the call's window. -/
theorem StackRange.owned {m : MachineData} {W : BitVec 64} {N : Nat} (hw : Within W N m) {p : BitVec 64} {n : Nat}
    (hl : live m.dmem p = some n) (hm : Mapped m.dmem p n) (hn : NoWrap p n) (hg : Apart p n base size)
    (ha : Apart p n W N) : Owned m p n := by
  have e := win_toNat hw
  have := hw.lo
  have := hw.hi
  unfold Apart at ha
  exact ⟨hl, hm, hn, hg, by unfold Apart; omega⟩

theorem StackRange.mallocPre {m : MachineData} {W : BitVec 64} {N : Nat} (h : StackRange m.dmem W N)
    (hw : Within W N m) (hdf : m.df = false) : MallocPre m :=
  h.toBase hw hdf

theorem StackRange.callocPre {m : MachineData} {W : BitVec 64} {N : Nat} (h : StackRange m.dmem W N)
    (hw : Within W N m) (hdf : m.df = false) : CallocPre m :=
  h.toBase hw hdf

/-- **`free(p)`'s precondition** for a live block apart from the range. -/
theorem StackRange.freePre {m : MachineData} {W : BitVec 64} {N : Nat} (h : StackRange m.dmem W N)
    (hw : Within W N m) (hdf : m.df = false) {p : BitVec 64} {n : Nat} (hdi : reg m .rdi = p)
    (hl : live m.dmem p = some n) (hm : Mapped m.dmem p n) (hn : NoWrap p n) (hg : Apart p n base size)
    (ha : Apart p n W N) : FreePre m :=
  ⟨h.toBase hw hdf, .inr ⟨n, by rw [hdi]; exact StackRange.owned hw hl hm hn hg ha⟩⟩

/-- `free(NULL)`'s precondition. -/
theorem StackRange.freeNull {m : MachineData} {W : BitVec 64} {N : Nat} (h : StackRange m.dmem W N)
    (hw : Within W N m) (hdf : m.df = false) (hdi : reg m .rdi = 0) : FreePre m :=
  ⟨h.toBase hw hdf, .inl hdi⟩

/-- **`realloc(p, n)`'s precondition** for a live block apart from the range, `n` nonzero. -/
theorem StackRange.reallocPre {m : MachineData} {W : BitVec 64} {N : Nat} (h : StackRange m.dmem W N)
    (hw : Within W N m) (hdf : m.df = false) (hsi : reg m .rsi ≠ 0) {p : BitVec 64} {n : Nat}
    (hdi : reg m .rdi = p) (hl : live m.dmem p = some n) (hm : Mapped m.dmem p n) (hn : NoWrap p n)
    (hg : Apart p n base size) (ha : Apart p n W N) : ReallocPre m :=
  ⟨h.toBase hw hdf, hsi, .inr ⟨n, by rw [hdi]; exact StackRange.owned hw hl hm hn hg ha⟩⟩

end

end X86.RustStd
