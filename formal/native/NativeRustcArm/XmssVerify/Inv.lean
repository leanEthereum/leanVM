module

public import NativeRustcArm.LayerRead.Glue
public import NativeRustcArm.Spec.XmssVerify
public import NativeRustcArm.Code.Xmss.XmssVerify

/-!
# `xmss_verify`: the addresses and the facts of its proof

For an entry state `m₀`: the stack `xmss_verify` may use, `xmssVerifyStack` bytes from
`lo m₀` (its frame of 3424 bytes at its top, from `ad m₀ fb`, and below it the deepest callee's
stack); an address `ad m₀ o`, `o` bytes from `lo m₀`. `Pre`: the facts of the precondition: the
stack, the round constants, and the caller's three buffers (`pkA`, `msgA`, `sigA`), each apart
from the stack (`Ext`) and nothing more.
`Common`: what holds after the prologue at every step of the body: SP the frame's base, X29 its
save area, the entry's callee-saved registers in the save area, memory as at entry but in the
stack. Frame offsets (`fb + o`): the key at `0`, the layers at `44` and `1244`, the leaf index at
`2444`, `wots_leaf`'s output and the hasher at `2960`, the save area at `3328`. The message and
the signature's bytes stay in the caller's buffers.
-/

namespace NativeRustcArm.Xmss.XmssVerify

open NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The lowest byte of the stack `xmss_verify` may use. -/
def lo (m₀ : MachineData) : BitVec 64 := stackBelow m₀ xmssVerifyStack

/-- The address `o` bytes from `lo`. -/
def ad (m₀ : MachineData) (o : Nat) : BitVec 64 := lo m₀ + BitVec.ofNat 64 o

/-- The frame's base, from `lo`: the deepest callee's stack is below it. -/
def fb : Nat := wotsLeafStack

theorem fb_eq : fb = 3328 := rfl

theorem stack_eq : xmssVerifyStack = 6752 := rfl

/-- Arithmetic on frame offsets: `omega` with `fb`'s value. -/
macro "fbo" : tactic =>
  `(tactic| first | (rw [fb_eq] <;> omega) | ((try simp only [fb_eq, stack_eq] at *) <;> omega))

/-- The callee-saved registers the prologue saves, in the order of their slots from `3328`. -/
def saveRegs : List XReg :=
  [.X29, .X30, .X28, .X27, .X26, .X25, .X24, .X23, .X22, .X21, .X20, .X19]

/-- The key's address. -/
def pkA (m₀ : MachineData) : BitVec 64 := m₀.regs.X0.toBitVec

/-- The message's address. -/
def msgA (m₀ : MachineData) : BitVec 64 := m₀.regs.X1.toBitVec

/-- The signature's address. -/
def sigA (m₀ : MachineData) : BitVec 64 := m₀.regs.X2.toBitVec

/-- A caller's buffer of `n` bytes at `a`: it does not wrap around and is apart from the stack. -/
structure Ext (m₀ : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  nw : NoWrap a n
  apart : Apart a n (lo m₀) 6752

/-- The facts of the precondition the proof uses. The three input buffers are each apart from the
stack; nothing relates them to one another or to the round constants. -/
structure Pre [Labels] (w : XmssInput) (m₀ : MachineData) : Prop where
  sp16 : m₀.regs.SP.toNat % 16 = 0
  spLe : 6752 ≤ m₀.regs.SP.toNat
  loNat : (lo m₀).toNat = m₀.regs.SP.toNat - 6752
  mapped : Mapped m₀.dmem (lo m₀) 6752
  rc : BytesAt m₀.dmem rcAddr rcBytes
  rcNW : NoWrap rcAddr 192
  rcApart : Apart rcAddr 192 (lo m₀) 6752
  pk : BytesAt m₀.dmem (pkA m₀) w.pk
  pkExt : Ext m₀ (pkA m₀) 32
  msg : BytesAt m₀.dmem (msgA m₀) w.msg
  msgExt : Ext m₀ (msgA m₀) 32
  sig : BytesAt m₀.dmem (sigA m₀) w.sig
  sigExt : Ext m₀ (sigA m₀) 2404

theorem pre_of [Labels] {w : XmssInput} {m₀ : MachineData} (h : XmssVerifyPre w m₀) : Pre w m₀ := by
  obtain ⟨⟨h16, hle, hmap⟩, ⟨hrc, hrcw, hrca⟩, ⟨hpk, hpkw, hpka⟩, ⟨hmsg, hmsgw, hmsga⟩,
    ⟨hsig, hsigw, hsiga⟩⟩ := h
  have hlo : (lo m₀).toNat = m₀.regs.SP.toNat - 6752 := by
    unfold lo stackBelow
    rw [BitVec.toNat_sub]
    have := m₀.regs.SP.toBitVec.isLt
    simp only [UInt64.toNat_toBitVec, BitVec.toNat_ofNat] at *
    rw [stack_eq] at *
    omega
  rw [w.hpk] at hpkw hpka
  rw [w.hmsg] at hmsgw hmsga
  rw [w.hsig] at hsigw hsiga
  exact ⟨h16, hle, hlo, hmap, hrc, hrcw, hrca, hpk, ⟨hpkw, hpka⟩, hmsg, ⟨hmsgw, hmsga⟩, hsig,
    ⟨hsigw, hsiga⟩⟩

section
variable [Labels] {w : XmssInput} {m₀ : MachineData}

theorem Pre.loNW (P : Pre w m₀) : NoWrap (lo m₀) 6752 := by
  have := m₀.regs.SP.toBitVec.isLt
  have := P.loNat
  have := P.spLe
  unfold NoWrap
  simp only [UInt64.toNat_toBitVec] at *
  omega

omit [Labels] in
theorem ad_add (m₀ : MachineData) (o t : Nat) : ad m₀ o + BitVec.ofNat 64 t = ad m₀ (o + t) :=
  addr_add_addr _ _ _

theorem Pre.ad_toNat (P : Pre w m₀) {o : Nat} (ho : o < 6752) : (ad m₀ o).toNat = (lo m₀).toNat + o :=
  toNat_addr P.loNW ho

theorem Pre.ad_nw (P : Pre w m₀) {o s : Nat} (h : o + s ≤ 6752) : NoWrap (ad m₀ o) s :=
  NoWrap.sub P.loNW h

/-- Two ranges of the stack that do not overlap are apart. -/
theorem Pre.apart_ad (P : Pre w m₀) {o s o' s' : Nat} (h : o + s ≤ o' ∨ o' + s' ≤ o)
    (ho : o + s ≤ 6752) (ho' : o' + s' ≤ 6752) (hs : 0 < s) (hs' : 0 < s') :
    Apart (ad m₀ o) s (ad m₀ o') s' :=
  apart_offsets P.loNW h ho ho' hs hs'

/-- An address of the stack outside a range of it. -/
theorem Pre.not_inRange_ad (P : Pre w m₀) {o s x : Nat} (ho : o + s ≤ 6752) (hx : x < 6752)
    (h : x < o ∨ o + s ≤ x) : ¬InRange (ad m₀ o) s (ad m₀ x) := by
  unfold ad
  rw [inRange_offsets P.loNW ho hx]
  omega

theorem Pre.inRange_lo (P : Pre w m₀) {o s : Nat} (ho : o + s ≤ 6752) {p : BitVec 64}
    (h : InRange (ad m₀ o) s p) : InRange (lo m₀) 6752 p :=
  inRange_sub P.loNW ho h

/-- A range of a caller's buffer is apart from a range of the stack. -/
theorem Pre.ext_apart (P : Pre w m₀) {a : BitVec 64} {n : Nat} (E : Ext m₀ a n) {i k o s : Nat}
    (hi : i + k ≤ n) (ho : o + s ≤ 6752) (hk : 0 < k) (hs : 0 < s) :
    Apart (a + BitVec.ofNat 64 i) k (ad m₀ o) s :=
  (E.apart.sub_left E.nw hi hk).sub_right P.loNW ho hs

theorem Pre.rc_apart (P : Pre w m₀) {o s : Nat} (ho : o + s ≤ 6752) (hs : 0 < s) :
    Apart rcAddr 192 (ad m₀ o) s :=
  P.rcApart.sub_right P.loNW ho hs

/-- A byte of a caller's buffer is outside the stack. -/
theorem Pre.ext_not_lo (P : Pre w m₀) {a : BitVec 64} {n : Nat} (E : Ext m₀ a n) {i : Nat}
    (hi : i < n) : ¬InRange (lo m₀) 6752 (a + BitVec.ofNat 64 i) :=
  not_inRange_of_apart P.loNW (E.apart.sub_left (i := i) (k := 1) E.nw (by omega) (by omega)).symm

theorem Pre.rc_not_lo (P : Pre w m₀) {i : Nat} (hi : i < 192) :
    ¬InRange (lo m₀) 6752 (rcAddr + BitVec.ofNat 64 i) :=
  not_inRange_of_apart P.loNW (P.rcApart.sub_left (i := i) (k := 1) P.rcNW (by omega) (by omega)).symm

/-- A caller's buffer's bytes, after any state that differs from the entry's only in the stack. -/
theorem Pre.ext_at (P : Pre w m₀) {a : BitVec 64} {bs : List UInt8} (E : Ext m₀ a bs.length)
    (h : BytesAt m₀.dmem a bs) {d : DataMem}
    (hs : SameOutside m₀.dmem d (InRange (lo m₀) 6752)) : BytesAt d a bs :=
  h.sameOutside hs fun _ ht => P.ext_not_lo E ht

/-- The key's bytes in any state that differs from the entry's only in the stack. -/
theorem Pre.pk_at (P : Pre w m₀) {d : DataMem}
    (hs : SameOutside m₀.dmem d (InRange (lo m₀) 6752)) : BytesAt d (pkA m₀) w.pk :=
  P.ext_at (by rw [w.hpk]; exact P.pkExt) P.pk hs

/-- The message's bytes in any state that differs from the entry's only in the stack. -/
theorem Pre.msg_at (P : Pre w m₀) {d : DataMem}
    (hs : SameOutside m₀.dmem d (InRange (lo m₀) 6752)) : BytesAt d (msgA m₀) w.msg :=
  P.ext_at (by rw [w.hmsg]; exact P.msgExt) P.msg hs

/-- The signature's bytes in any state that differs from the entry's only in the stack. -/
theorem Pre.sig_at (P : Pre w m₀) {d : DataMem}
    (hs : SameOutside m₀.dmem d (InRange (lo m₀) 6752)) : BytesAt d (sigA m₀) w.sig :=
  P.ext_at (by rw [w.hsig]; exact P.sigExt) P.sig hs

end

/-- **What holds after the prologue**: SP the frame's base, X29 the save area, the entry's
callee-saved registers in their slots, memory as at entry but in the stack, every mapped byte
kept. -/
structure Common (m₀ m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = ad m₀ fb
  x29 : (m.regs.getXReg .X29).toBitVec = ad m₀ (fb + 3328)
  save : ∀ j < 12, BytesAt m.dmem (ad m₀ (fb + 3328 + 8 * j))
    (regBytes (m₀.regs.getXReg (saveRegs.getD j .X0)).toBitVec)
  same : SameOutside m₀.dmem m.dmem (InRange (lo m₀) 6752)
  kept : Kept m₀.dmem m.dmem

section
variable {w : XmssInput} {m₀ m : MachineData}

/-- The stack below SP is `at` of the frame's base less its size. -/
theorem Common.stackBelow (C : Common m₀ m) {n : Nat} (hn : n ≤ fb) :
    stackBelow m n = ad m₀ (fb - n) := by
  have h : BitVec.ofNat 64 fb = BitVec.ofNat 64 (fb - n) + BitVec.ofNat 64 n := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hn]
  unfold NativeRustcArm.stackBelow
  rw [C.sp, ad, ad, h, ← BitVec.add_assoc, BitVec.add_sub_cancel]

end

end

end NativeRustcArm.Xmss.XmssVerify
