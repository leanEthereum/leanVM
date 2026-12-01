module

public import X86.Pilot.PushKit
public import X86.Pilot.PushSiteKit
public import X86.Pilot.RustAllocKit
public import X86.Pilot.RustAlloc
public import X86.Pilot.Memcpy
public import X86.Pilot.PushClaimWalks
public import X86.Cfg.Tac2

/-!
# `cpu::push_claim`: the model, the contract

`push_claim(claims, l, col, point)` (`crates/stable_prover/lean_vm_core/src/cpu/mod.rs`): the claims' vector header in
RDI, `l.placements` as its pointer (RSI) and length (RDX), `col` in RCX, `point` as its pointer (R8) and length `n`
(R9). The offset is `placements[4].offset + (slot << n)` for a `q_keccak` slot (`slotOf`, `keccak_value` as the binary
computes it), else `placements[col].offset` (`offOf`), each index bounds-checked (a trap the precondition excludes).
`point.to_vec()` is a fresh block of `16 n` bytes holding the point (`__rust_alloc`, then `memcpy`), or the dangling
pointer 8 when `n = 0`; then `StackClaim { offset, low_point }` (its words: capacity, pointer, length, offset) is
pushed, through `grow_one` when the vector is full.

The frame is `B m`, 72 bytes up to the return address's end (the call slot, then the pushes); `Stk 280` is the stack
`grow_one` needs below it.
-/

namespace X86.Pilot.PushClaim

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushClaimWalks

@[expose] public section

def vOf (m : MachineData) : BitVec 64 := reg m .rdi
def plOf (m : MachineData) : BitVec 64 := reg m .rsi
def plenOf (m : MachineData) : Nat := (reg m .rdx).toNat
def colOf (m : MachineData) : BitVec 64 := reg m .rcx
def ptOf (m : MachineData) : BitVec 64 := reg m .r8
def nOf (m : MachineData) : Nat := (reg m .r9).toNat

/-- `keccak_value(col)`'s `q_keccak` slot as the binary computes it: `col - 16` for `66 ≤ col ≤ 79`, `col - 81` when
that is below 25, else none. -/
def slotOf (c : BitVec 64) : Option (BitVec 64) :=
  if c.toNat < 66 then none
  else if c.toNat ≤ 79 then some (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) c)
  else if (BinOp.apply .add .W64 c (BitVec.ofNat 64 18446744073709551535)).toNat < 25 then
    some (BinOp.apply .add .W64 c (BitVec.ofNat 64 18446744073709551535))
  else none

/-- The claim's offset: `placements[4].offset + (slot << n)` (the shift by `n mod 64`), else `placements[col].offset`
(placements of 16 bytes, the offset at 8). -/
def offOf (m : MachineData) : BitVec 64 :=
  match slotOf (colOf m) with
  | some s => BinOp.apply .add .W64 (word m.dmem (plOf m + BitVec.ofNat 64 72)) (BinOp.apply .shl .W64 s (reg m .r9))
  | none => word m.dmem (plOf m + BitVec.ofNat 64 (16 * (colOf m).toNat) + BitVec.ofNat 64 8)

/-- The point's copy's capacity word: `n`, zero for an empty point. -/
def capW (m : MachineData) : BitVec 64 := if nOf m = 0 then 0 else reg m .r9

section
variable [AllocModel]

def lenM (m : MachineData) : Nat := lenAt m.dmem (vOf m)
def capM (m : MachineData) : Nat := capAt m.dmem (vOf m)
def ptrM (m : MachineData) : BitVec 64 := ptrAt m.dmem (vOf m)
def blkM (m : MachineData) : Nat := blkAt m.dmem (vOf m) 32
/-- The claims at the entry. -/
def xsOf (m : MachineData) : List (List (BitVec 64)) := elems m.dmem (ptrM m) 4 (lenM m)

/-- The frame: the call slot, the pushes, the return address. -/
def B (m : MachineData) : BitVec 64 := R 64 m
def W (m : MachineData) : BitVec 64 := MallocKit.W 280 m

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m .rbx), (24, reg m .r12), (32, reg m .r13), (40, reg m .r14), (48, reg m .r15), (56, reg m .rbp),
    (64, word m.dmem (rspOf m))]

/-- The precondition: the stack `grow_one` needs below the frame (`Stk 280`), aligned as at a call; the claims a vector
of 32-byte elements, its header data memory apart from the registry and the stack, its block apart from the stack, a
full vector's new capacity valid; the placements and the point data memory, not wrapping, apart from the stack, the
column in bounds (`placements[4]` for a slot), the point's bytes below `2 ^ 63`. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 280 m
  al : (rspOf m).toNat % 16 = 8
  vM : Mapped m.dmem (vOf m) 24
  vN : NoWrap (vOf m) 24
  vG : Apart (vOf m) 24 base size
  vW : Apart (vOf m) 24 (W m) (stack + 288)
  vec : VecAt m.dmem (vOf m) 32
  bW : capM m ≠ 0 → Apart (ptrM m) (capM m * 32) (W m) (stack + 288)
  fit : lenM m = capM m → ncap 32 (capM m) * 32 ≤ 2 ^ 63 - 8
  plM : Mapped m.dmem (plOf m) (16 * plenOf m)
  plN : NoWrap (plOf m) (16 * plenOf m)
  plW : Apart (plOf m) (16 * plenOf m) (W m) (stack + 288)
  inb : slotOf (colOf m) = none → (colOf m).toNat < plenOf m
  inq : slotOf (colOf m) ≠ none → 4 < plenOf m
  n16 : 16 * nOf m < 2 ^ 63
  ptM : Mapped m.dmem (ptOf m) (16 * nOf m)
  ptN : NoWrap (ptOf m) (16 * nOf m)
  ptW : Apart (ptOf m) (16 * nOf m) (W m) (stack + 288)
  ptG : Apart (ptOf m) (16 * nOf m) base size

/-- The frame of the contract: the header's length, the old and new blocks, the point's copy, the registry, the stack
below the return address. -/
def Fr (m : MachineData) (d : DataMem) (q : BitVec 64) (a : BitVec 64) : Prop :=
  InRange (vOf m) 24 a ∨ InRange (ptrM m) (blkM m) a ∨ InRange (ptrAt d (vOf m)) (capAt d (vOf m) * 32) a ∨
    InRange q (16 * nOf m) a ∨ InRange base size a ∨ InRange (W m) (stack + 280) a

/-- The postcondition: the point's copy `q`, the dangling 8 for an empty point, else a fresh live block, 8-aligned,
holding the point's bytes; the claims still a vector, the entry's with `[capW, q, n, offset]` pushed, its block
reallocated, the registry otherwise kept; every byte outside `Fr` as it was; the callee-saved registers kept, every
data byte outside the old block still data memory. -/
def Post (m m' : MachineData) : Prop :=
  ∃ q : BitVec 64, (nOf m = 0 → q = 8) ∧
    (nOf m ≠ 0 → Fresh m.dmem m'.dmem q (16 * nOf m) ∧ q.toNat % 8 = 0 ∧ live m'.dmem q = some (16 * nOf m) ∧
      bytesOf m'.dmem q (16 * nOf m) = bytesOf m.dmem (ptOf m) (16 * nOf m)) ∧
    VecAt m'.dmem (vOf m) 32 ∧
    elems m'.dmem (ptrAt m'.dmem (vOf m)) 4 (lenAt m'.dmem (vOf m)) =
      xsOf m ++ [[capW m, q, reg m .r9, offOf m]] ∧
    (∀ i < capAt m'.dmem (vOf m) * 32, ¬InRange (ptrM m) (blkM m) (ptrAt m'.dmem (vOf m) + BitVec.ofNat 64 i) →
      m.dmem.get? (ptrAt m'.dmem (vOf m) + BitVec.ofNat 64 i) = none) ∧
    (blkM m ≠ 0 → ptrM m ≠ ptrAt m'.dmem (vOf m) → live m'.dmem (ptrM m) = none) ∧
    (∀ a, (blkM m ≠ 0 → a ≠ ptrM m) → a ≠ ptrAt m'.dmem (vOf m) → (nOf m ≠ 0 → a ≠ q) →
      live m'.dmem a = live m.dmem a) ∧
    SameOutside m.dmem m'.dmem (Fr m m'.dmem q) ∧ SavedOut m m' (InRange (ptrM m) (blkM m))

def Ret [XHostV] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What the precondition gives as numbers. -/
structure Geo (m : MachineData) : Prop where
  hB : (B m).toNat = (rspOf m).toNat - 64
  hW : (W m).toNat = (rspOf m).toNat - (stack + 280)
  h0 : stack + 280 ≤ (rspOf m).toNat
  w0 : (W m).toNat + (stack + 288) ≤ 2 ^ 64
  wG : (W m).toNat + (stack + 288) ≤ base.toNat ∨ base.toNat + size ≤ (W m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64
  vN : (vOf m).toNat + 24 ≤ 2 ^ 64
  vW : (vOf m).toNat + 24 ≤ (W m).toNat ∨ (W m).toNat + (stack + 288) ≤ (vOf m).toNat
  vG : (vOf m).toNat + 24 ≤ base.toNat ∨ base.toNat + size ≤ (vOf m).toNat

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have hW : (W m).toNat = (rspOf m).toNat - (stack + 280) := hpre.stk.nat.1
  have hB : (B m).toNat = (rspOf m).toNat - 64 := toNat_below (by have := hpre.stk.sp; omega)
  have h0 := hpre.stk.sp
  have w0 : NoWrap (W m) (stack + 280 + 8) := hpre.stk.wNw
  have wG : Apart (W m) (stack + 280 + 8) base size := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  have vN := hpre.vN
  have vW := hpre.vW
  have vG := hpre.vG
  unfold NoWrap at w0 b0 vN
  unfold Apart at wG vW vG
  exact ⟨hB, hW, h0, by omega_only [w0], by omega_only [wG], b0, vN, vW, vG⟩

omit [AllocModel] in
theorem B_ret (m : MachineData) : B m + BitVec.ofNat 64 64 = rspOf m := r_add 64 m

omit [AllocModel] in
theorem B_ret8 (m : MachineData) : B m + BitVec.ofNat 64 72 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 72 = BitVec.ofNat 64 64 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, B_ret]

/-- The frame: mapped, not wrapping. -/
theorem frame_ok {m : MachineData} (hpre : Pre m) : Mapped m.dmem (B m) 72 ∧ NoWrap (B m) 72 := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  have wM : Mapped m.dmem (W m) (stack + 280 + 8) := hpre.stk.wMap
  have wN : NoWrap (W m) (stack + 280 + 8) := hpre.stk.wNw
  exact part_ok wM wN (Kept.refl _) (by omega_only [hB, hW, h0]) (by omega_only [hB, hW, h0, w0])

/-- A byte of the frame's first 64 lies in the stack window. -/
theorem B_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 64 q) :
    InRange (W m) (stack + 280) q := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [hB, hW, h0, w0, h, this]

end

end

end X86.Pilot.PushClaim
