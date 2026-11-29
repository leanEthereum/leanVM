module

public import X86.Pilot.ToBytes2Walks
public import X86.Pilot.SpecExtendDefs
public import X86.Pilot.GrowNNInlineKit
public import X86.Pilot.GrowNNOne4

/-!
# `AggregateClaims::to_bytes`: the contract

`to_bytes(&self) -> Vec<u8>` (`claims`, returned through `out`): for leanXMSS, then leanSPHINCS, the count as a
little-endian `u64` and the count's 64-byte pubkey/message pairs (`encC`), then `0`, or `1` and the 32-byte DA root
(`encT`): `enc`. Each piece goes through `spec_extend`; the tag byte through a push (`grow_one` when full).

`VecOk m d bs`: the frame's vector holds `bs`, its buffer's bytes not data memory at the entry `m`. `Mid`: what every
cut keeps (the frame's words, the vector, every byte outside the stack, the registry and the buffers).
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def selfOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- Region 0: 184 below RSP. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 184
/-- The vector's header. -/
def V (m : MachineData) : BitVec 64 := B m + BitVec.ofNat 64 24

/-- The schemes' claims: pointer and count. -/
def ptr1 (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 8)
def cnt1 (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 16)
def ptr2 (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 32)
def cnt2 (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 40)
/-- The DA commitment's tag byte. -/
def tag (m : MachineData) : UInt8 := (m.dmem.get? (selfOf m + BitVec.ofNat 64 48)).getD 0

/-- `u64::to_le_bytes`. -/
def le8 (x : BitVec 64) : List UInt8 := (List.range 8).map (byteOf x)

/-- A scheme's claims: the count, then the pairs. -/
def encC (d : DataMem) (p c : BitVec 64) : List UInt8 := le8 c ++ bytesOf d p (64 * c.toNat)
/-- The DA commitment: `0`, or `1` and the root. -/
def encT (m : MachineData) : List UInt8 :=
  if tag m = 1 then 1 :: bytesOf m.dmem (selfOf m + BitVec.ofNat 64 49) 32 else [0]
/-- **The encoding** `to_bytes` returns. -/
def enc (m : MachineData) : List UInt8 :=
  encC m.dmem (ptr1 m) (cnt1 m) ++ encC m.dmem (ptr2 m) (cnt2 m) ++ encT m

/-- The returned vector's pointer and capacity. -/
def outP (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)
def outC (m m' : MachineData) : Nat := (word m'.dmem (outOf m)).toNat

/-- The caller's words: `out`, `self`, the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(80, outOf m), (88, selfOf m), (136, reg m .rbx), (144, reg m .r12), (152, reg m .r13), (160, reg m .r14),
    (168, reg m .r15), (176, reg m .rbp), (184, word m.dmem (rspOf m))]

section
variable [AllocModel]

/-- The window: the callees' stack (`stack + 240` bytes below region 0), region 0, the return address. -/
def Wc (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 424)

/-- The precondition: the window data memory, not wrapping, apart from the registry, the stack aligned as at a call;
`self`'s 81 bytes and `out`'s 24 data memory, not wrapping, apart from the window, the registry and each other; each
scheme's pairs data memory, not wrapping, apart from the window and the registry; the encoding below `2 ^ 60` bytes
(the Rust's capacity overflow is far above); DF clear. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 424 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (Wc m) (stack + 432)
  wNw : NoWrap (Wc m) (stack + 432)
  wG : Apart (Wc m) (stack + 432) base size
  sMap : Mapped m.dmem (selfOf m) 81
  sNw : NoWrap (selfOf m) 81
  sW : Apart (selfOf m) 81 (Wc m) (stack + 432)
  sG : Apart (selfOf m) 81 base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (Wc m) (stack + 432)
  oG : Apart (outOf m) 24 base size
  oS : Apart (outOf m) 24 (selfOf m) 81
  aMap : Mapped m.dmem (ptr1 m) (64 * (cnt1 m).toNat)
  aNw : NoWrap (ptr1 m) (64 * (cnt1 m).toNat)
  aW : (cnt1 m).toNat ≠ 0 → Apart (ptr1 m) (64 * (cnt1 m).toNat) (Wc m) (stack + 432)
  aG : (cnt1 m).toNat ≠ 0 → Apart (ptr1 m) (64 * (cnt1 m).toNat) base size
  bMap : Mapped m.dmem (ptr2 m) (64 * (cnt2 m).toNat)
  bNw : NoWrap (ptr2 m) (64 * (cnt2 m).toNat)
  bW : (cnt2 m).toNat ≠ 0 → Apart (ptr2 m) (64 * (cnt2 m).toNat) (Wc m) (stack + 432)
  bG : (cnt2 m).toNat ≠ 0 → Apart (ptr2 m) (64 * (cnt2 m).toNat) base size
  lenOk : 64 * (cnt1 m).toNat + 64 * (cnt2 m).toNat + 49 ≤ 2 ^ 60
  df : m.df = false

/-- The postcondition: `out` is a vector holding `enc m` (its length, its bytes), its buffer live with its capacity,
data memory, not wrapping, apart from the registry and not data memory at the entry; every byte outside `out`, the
stack below the return address, the registry and the bytes that were not data memory as it was; the callee-saved
registers, the data memory and DF kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (enc m).length ∧
    bytesOf m'.dmem (outP m m') (enc m).length = enc m ∧ (enc m).length ≤ outC m m' ∧ outC m m' < 2 ^ 63 ∧
    outP m m' ≠ 0 ∧ live m'.dmem (outP m m') = some (outC m m') ∧ Mapped m'.dmem (outP m m') (outC m m') ∧
    NoWrap (outP m m') (outC m m') ∧ Apart (outP m m') (outC m m') base size ∧
    (∀ i < outC m m', m.dmem.get? (outP m m' + BitVec.ofNat 64 i) = none) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (Wc m) (stack + 424) q ∨
      InRange base size q ∨ m.dmem.get? q = none) ∧ Saved m m'

/-- What may change before the return: the stack below the return address, the registry, the bytes that were not
data memory at the entry. -/
def Xf (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (Wc m) (stack + 424) q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- **The frame's vector holds `bs`**: its header (`Hdr`, the callees' window apart), its length and bytes, its buffer
not data memory at the entry. -/
structure VecOk (m : MachineData) (d : DataMem) (bs : List UInt8) : Prop where
  hdr : Hdr 1 d (V m) (Wc m) (stack + 256)
  len : lenW d (V m) = bs.length
  bytes : bytesOf d (ptrW d (V m)) bs.length = bs
  fresh : ∀ i < capW d (V m), m.dmem.get? (ptrW d (V m) + BitVec.ofNat 64 i) = none

/-- **What every cut keeps**: the caller's words, the vector holding `bs`, every byte outside `Xf`. -/
structure Mid (m : MachineData) (bs : List UInt8) (d : MachineData) : Prop where
  cf : CallFrame m (B m) (ws m) d
  vec : VecOk m d.dmem bs
  fr : SameOutside m.dmem d.dmem (Xf m)

/-- The numbers of the stack. -/
theorem geo {m : MachineData} (h : Pre m) :
    (Wc m).toNat = (rspOf m).toNat - (stack + 424) ∧ (B m).toNat = (rspOf m).toNat - 184 ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ (B m).toNat % 16 = 0 := by
  have h0 := h.sp
  have h1 := h.wNw
  have h2 := h.al
  unfold NoWrap at h1
  have e1 : (Wc m).toNat = (rspOf m).toNat - (stack + 424) := toNat_below h0
  have e2 : (B m).toNat = (rspOf m).toNat - 184 := toNat_below (by omega)
  exact ⟨e1, e2, by omega, by omega⟩

/-- A part of region 0 as a number. -/
theorem bN {m : MachineData} (h : Pre m) {o : Nat} (ho : o < 192) :
    (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := by
  obtain ⟨-, e, hE, -⟩ := geo h
  exact toNat_add_ofNat _ _ (by omega)

/-- Region 0 in the window: data memory, not wrapping, apart from the registry. -/
theorem frame_ok {m : MachineData} (h : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 192 ∧ NoWrap (B m) 192 ∧ Apart (B m) 192 base size := by
  obtain ⟨hW, hB, hE, -⟩ := geo h
  have h0 := h.sp
  have g := h.wG
  unfold Apart at g
  obtain ⟨hm, hn⟩ := part_ok h.wMap h.wNw hk (b := B m) (n := 192) (by omega) (by omega)
  exact ⟨hm, hn, by unfold Apart; omega⟩

/-- A window byte as a number. -/
theorem winR {m : MachineData} (h : Pre m) {q : BitVec 64} :
    InRange (Wc m) (stack + 424) q ↔ (Wc m).toNat ≤ q.toNat ∧ q.toNat < (Wc m).toNat + stack + 424 := by
  rw [inRange_iff (h.wNw.mono (by omega))]
  omega

end

end

end X86.Pilot.ToBytes2
