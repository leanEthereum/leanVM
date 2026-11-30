module

public import NativeRustcX64.Spec.XmssVerify
public import NativeRustcX64.LayerRead.Glue
public import NativeRustcX64.XmssVerify.Model

/-!
# `xmss_verify`: the addresses and the facts of its proof (x86-64)

For an entry state `m₀` (RSP `S`): the stack `xmss_verify` may use, `xmssVerifyStack` bytes
from `lo m₀`, and the return address at `S`; an address `ad m₀ o`, `o` bytes from
`lo m₀`. The frame region, the 3368 bytes from `ad m₀ fr` (`fr = wotsLeafStack`): at its offset
`0` to `24` `wots_leaf`'s stack arguments and the return addresses of the calls, at `24` the frame
(RSP after the prologue), at `3312` the pushed registers (`saveRegs`), at `3360` the return
address. Below it `wots_leaf`'s stack, the deepest callee's. Region offsets `q` of the frame:
the hash address at `24`, the public key at `40` (its root, then the public parameter at `56`),
a node's children at `72`, the current node at `104`, the cursor and `wots_leaf`'s output and the
hasher at `136`, the codeword and leaf at `486`, a second hasher at `560`, the layers at `908` and
`2108`, the leaf index at `3308`. The message and the signature stay in the caller's buffers.

`Pre`: the facts of the precondition. `Common`: what holds after the prologue at every step of
the body: the entry's callee-saved registers in their slots, memory as at entry but in the stack,
every mapped byte kept.
-/

namespace NativeRustcX64.Xmss.XmssVerify

open NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The lowest byte of the stack `xmss_verify` may use. -/
def lo (m₀ : MachineData) : BitVec 64 := stackBelow m₀ xmssVerifyStack

/-- The address `o` bytes from `lo`. -/
def ad (m₀ : MachineData) (o : Nat) : BitVec 64 := lo m₀ + BitVec.ofNat 64 o

/-- The frame region's base, from `lo`: the deepest callee's stack is below it. -/
def fr : Nat := wotsLeafStack

theorem fr_eq : fr = 3440 := rfl

theorem stack_eq : xmssVerifyStack = 6800 := rfl

/-- Arithmetic on frame offsets: `omega` with `fr`'s value. -/
macro "fro" : tactic =>
  `(tactic| first | (rw [fr_eq] <;> omega) | ((try simp only [fr_eq, stack_eq] at *) <;> omega))

/-- The callee-saved registers the prologue pushes, in the order of their slots from `3312`. -/
def saveRegs : List Reg64 := [.rbx, .r12, .r13, .r14, .r15, .rbp]

/-- The facts of the precondition the proof uses. -/
structure Pre [Labels] (w : Inputs) (m₀ : MachineData) : Prop where
  spLe : 6800 ≤ (rspOf m₀).toNat
  spNW : (rspOf m₀).toNat + 8 ≤ 2 ^ 64
  loNat : (lo m₀).toNat = (rspOf m₀).toNat - 6800
  mapped : Mapped m₀.dmem (lo m₀) 6808
  rc : BytesAt m₀.dmem rcAddr rcBytes
  rcNW : NoWrap rcAddr 192
  rcApart : Apart rcAddr 192 (lo m₀) 6808
  pkLen : (pkB w).length = 32
  msgLen : (msgB w).length = 32
  sigLen : (sigB w).length = 2404
  pk : BytesAt m₀.dmem (reg m₀ .rdi) (pkB w)
  pkNW : NoWrap (reg m₀ .rdi) 32
  pkApart : Apart (reg m₀ .rdi) 32 (lo m₀) 6808
  msg : BytesAt m₀.dmem (reg m₀ .rsi) (msgB w)
  msgNW : NoWrap (reg m₀ .rsi) 32
  msgApart : Apart (reg m₀ .rsi) 32 (lo m₀) 6808
  sig : BytesAt m₀.dmem (reg m₀ .rdx) (sigB w)
  sigNW : NoWrap (reg m₀ .rdx) 2404
  sigApart : Apart (reg m₀ .rdx) 2404 (lo m₀) 6808
  got : GotAt m₀ xmssVerifyStack [] ["memcpy", "memset"]

theorem pre_of [Labels] {w : Inputs} {m₀ : MachineData} (h : XmssVerifyPre w.pk w.msg w.sig m₀) :
    Pre w m₀ := by
  obtain ⟨hpkl, hmsgl, hsigl, ⟨hle, hnw, hmap⟩, ⟨hrc, hrcw, hrca⟩, ⟨hpk, hpkw, hpka⟩,
    ⟨hmsg, hmsgw, hmsga⟩, ⟨hsig, hsigw, hsiga⟩, hgot⟩ := h
  have hlo : (lo m₀).toNat = (rspOf m₀).toNat - 6800 := by
    unfold lo stackBelow
    rw [BitVec.toNat_sub]
    have := (rspOf m₀).isLt
    simp only [BitVec.toNat_ofNat] at *
    rw [stack_eq] at *
    omega
  rw [hpkl] at hpkw hpka
  rw [hmsgl] at hmsgw hmsga
  rw [hsigl] at hsigw hsiga
  exact ⟨hle, hnw, hlo, hmap, hrc, hrcw, hrca, hpkl, hmsgl, hsigl, hpk, hpkw, hpka, hmsg, hmsgw,
    hmsga, hsig, hsigw, hsiga, hgot⟩

section
variable [Labels] {w : Inputs} {m₀ : MachineData}

theorem Pre.loNW (P : Pre w m₀) : NoWrap (lo m₀) 6808 := by
  have := P.loNat
  have := P.spLe
  have := P.spNW
  unfold NoWrap
  omega

omit [Labels] in
theorem ad_add (m₀ : MachineData) (o t : Nat) : ad m₀ o + BitVec.ofNat 64 t = ad m₀ (o + t) :=
  addr_add_addr _ _ _

theorem Pre.ad_toNat (P : Pre w m₀) {o : Nat} (ho : o < 6808) :
    (ad m₀ o).toNat = (lo m₀).toNat + o :=
  toNat_addr P.loNW ho

theorem Pre.ad_nw (P : Pre w m₀) {o s : Nat} (h : o + s ≤ 6808) : NoWrap (ad m₀ o) s :=
  NoWrap.sub P.loNW h

/-- Two ranges of the stack that do not overlap are apart. -/
theorem Pre.apart_ad (P : Pre w m₀) {o s o' s' : Nat} (h : o + s ≤ o' ∨ o' + s' ≤ o)
    (ho : o + s ≤ 6808) (ho' : o' + s' ≤ 6808) (hs : 0 < s) (hs' : 0 < s') :
    Apart (ad m₀ o) s (ad m₀ o') s' :=
  apart_offsets P.loNW h ho ho' hs hs'

/-- An address of the stack outside a range of it. -/
theorem Pre.not_inRange_ad (P : Pre w m₀) {o s x : Nat} (ho : o + s ≤ 6808) (hx : x < 6808)
    (h : x < o ∨ o + s ≤ x) : ¬InRange (ad m₀ o) s (ad m₀ x) := by
  unfold ad
  rw [inRange_offsets P.loNW ho hx]
  omega

theorem Pre.inRange_lo (P : Pre w m₀) {o s : Nat} (ho : o + s ≤ 6800) {p : BitVec 64}
    (h : InRange (ad m₀ o) s p) : InRange (lo m₀) 6800 p :=
  inRange_sub (NoWrap.sub (i := 0) (k := 6800) P.loNW (by omega) |> fun h' => by
    simpa using h') ho h

/-- A part of a read-only input is apart from a range of the stack. -/
theorem Pre.input_apart (P : Pre w m₀) {a : BitVec 64} {N : Nat} (hnw : NoWrap a N)
    (hap : Apart a N (lo m₀) 6808) {i n o s : Nat} (hi : i + n ≤ N) (ho : o + s ≤ 6808)
    (hn : 0 < n) (hs : 0 < s) :
    Apart (a + BitVec.ofNat 64 i) n (ad m₀ o) s :=
  (hap.sub_left hnw hi hn).sub_right P.loNW ho hs

theorem Pre.rc_apart (P : Pre w m₀) {o s : Nat} (ho : o + s ≤ 6808) (hs : 0 < s) :
    Apart rcAddr 192 (ad m₀ o) s :=
  P.rcApart.sub_right P.loNW ho hs

/-- A byte of a read-only input is outside the stack and the return address. -/
theorem Pre.input_not_lo (P : Pre w m₀) {a : BitVec 64} {N : Nat} (hnw : NoWrap a N)
    (hap : Apart a N (lo m₀) 6808) {i : Nat} (hi : i < N) :
    ¬InRange (lo m₀) 6808 (a + BitVec.ofNat 64 i) :=
  not_inRange_of_apart P.loNW (hap.sub_left (i := i) (k := 1) hnw (by omega) (by omega)).symm

theorem Pre.rc_not_lo (P : Pre w m₀) {i : Nat} (hi : i < 192) :
    ¬InRange (lo m₀) 6808 (rcAddr + BitVec.ofNat 64 i) :=
  not_inRange_of_apart P.loNW (P.rcApart.sub_left (i := i) (k := 1) P.rcNW (by omega)
    (by omega)).symm

/-- The stack proper is in the stack and the return address. -/
theorem Pre.lo_mono (P : Pre w m₀) {p : BitVec 64} (h : InRange (lo m₀) 6800 p) :
    InRange (lo m₀) 6808 p := by
  have h1 : (lo m₀).toNat + 6800 ≤ 2 ^ 64 := by have := P.loNW; unfold NoWrap at this; omega
  rw [inRange_iff h1] at h
  rw [inRange_iff P.loNW]
  omega

/-- **A read-only input's bytes** are as at entry in any state that changed the stack only. -/
theorem Pre.input_at (P : Pre w m₀) {a : BitVec 64} {bs : List UInt8} {N : Nat}
    (hb : BytesAt m₀.dmem a bs) (hl : bs.length = N) (hnw : NoWrap a N)
    (hap : Apart a N (lo m₀) 6808) {d : DataMem}
    (hs : SameOutside m₀.dmem d (InRange (lo m₀) 6800)) : BytesAt d a bs :=
  hb.sameOutside hs fun t ht h =>
    P.input_not_lo hnw hap (by omega) (P.lo_mono h)

/-- The key's bytes in any state that changed the stack only. -/
theorem Pre.pk_at (P : Pre w m₀) {d : DataMem}
    (hs : SameOutside m₀.dmem d (InRange (lo m₀) 6800)) : BytesAt d (reg m₀ .rdi) (pkB w) :=
  P.input_at P.pk P.pkLen P.pkNW P.pkApart hs

/-- The message's bytes in any state that changed the stack only. -/
theorem Pre.msg_at (P : Pre w m₀) {d : DataMem}
    (hs : SameOutside m₀.dmem d (InRange (lo m₀) 6800)) : BytesAt d (reg m₀ .rsi) (msgB w) :=
  P.input_at P.msg P.msgLen P.msgNW P.msgApart hs

/-- The signature's bytes in any state that changed the stack only. -/
theorem Pre.sig_at (P : Pre w m₀) {d : DataMem}
    (hs : SameOutside m₀.dmem d (InRange (lo m₀) 6800)) : BytesAt d (reg m₀ .rdx) (sigB w) :=
  P.input_at P.sig P.sigLen P.sigNW P.sigApart hs

end

/-- **What holds after the prologue**: the entry's callee-saved registers in their slots, memory
as at entry but in the stack, every mapped byte kept. -/
structure Common (m₀ m : MachineData) : Prop where
  save : ∀ j < 6, BytesAt m.dmem (ad m₀ (fr + 3312 + 8 * j))
    (regBytes (reg m₀ (saveRegs.getD j .rax)))
  same : SameOutside m₀.dmem m.dmem (InRange (lo m₀) 6800)
  kept : Kept m₀.dmem m.dmem

end

end NativeRustcX64.Xmss.XmssVerify
