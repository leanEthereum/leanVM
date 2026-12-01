module

public import X86.Pilot.RdStrKit
public import X86.Pilot.RdStrWalks
public import X86.Pilot.MallocKit
public import X86.Cfg.Tac2

/-!
# `bytes::Reader::string`: the model, the contract

`Reader::string(&mut self, n: u32) -> Option<String>` (`crates/isa/src/bytes.rs`): `self.bytes(n)?` splits off the
slice's first `n` bytes (`None`, `self` untouched, when it has fewer), then each byte is pushed onto a `String::new()`
(`grow_amortized` when full), `None` at the first byte at least `0x80` (the string's block freed). `out` in RDI (the
`Option<String>`, `None` a capacity word of `-1`), `self` in RSI (the slice's pointer and length), `n` in EDX. The
model: the `n` bytes (`bs`), `Some` when `n` is at most the length and every byte is ASCII (`okM`).

The frame is `B m`, 88 bytes up to the return address's end (the call slot, the string's header at 8, the pushes);
`Stk 280` the stack below it with `grow_amortized`'s window.
-/

namespace X86.Pilot.RdStr

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def selfOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat % 2 ^ 32
/-- The slice's pointer and length. -/
def p0Of (m : MachineData) : BitVec 64 := word m.dmem (selfOf m)
def lnOf (m : MachineData) : Nat := (word m.dmem (selfOf m + BitVec.ofNat 64 8)).toNat

/-- The bytes split off. -/
def bs (m : MachineData) : List UInt8 := bytesOf m.dmem (p0Of m) (nOf m)

/-- **The model**: `Some` exactly when the slice holds `n` bytes, all ASCII. -/
def okM (m : MachineData) : Prop := nOf m ≤ lnOf m ∧ ∀ b ∈ bs m, b < 128

section
variable [AllocModel]

/-- The frame: the call slot, the header, the pushes, the return address. -/
def B (m : MachineData) : BitVec 64 := R 80 m
/-- The string's header. -/
def hv (m : MachineData) : BitVec 64 := B m + BitVec.ofNat 64 8
def W (m : MachineData) : BitVec 64 := MallocKit.W 280 m

/-- The caller's words: the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, reg m .rbx), (40, reg m .r12), (48, reg m .r13), (56, reg m .r14), (64, reg m .r15), (72, reg m .rbp),
    (80, word m.dmem (rspOf m))]

/-- The precondition: the stack below the frame (`Stk 280`), aligned as at a call; `self`'s 16 bytes and `out`'s 24
data memory, not wrapping, apart from each other, the stack and the registry; when the slice holds `n` bytes, they
are data memory, not wrapping, and (for `n` nonzero) apart from `self`, `out`, the stack and the registry. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 280 m
  al : (rspOf m).toNat % 16 = 8
  sM : Mapped m.dmem (selfOf m) 16
  sN : NoWrap (selfOf m) 16
  sW : Apart (selfOf m) 16 (W m) (stack + 288)
  sG : Apart (selfOf m) 16 base size
  oM : Mapped m.dmem (outOf m) 24
  oN : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W m) (stack + 288)
  oG : Apart (outOf m) 24 base size
  so : Apart (selfOf m) 16 (outOf m) 24
  dM : nOf m ≤ lnOf m → Mapped m.dmem (p0Of m) (nOf m)
  dN : nOf m ≤ lnOf m → NoWrap (p0Of m) (nOf m)
  dS : nOf m ≤ lnOf m → nOf m ≠ 0 → Apart (p0Of m) (nOf m) (selfOf m) 16
  dW : nOf m ≤ lnOf m → nOf m ≠ 0 → Apart (p0Of m) (nOf m) (W m) (stack + 288)
  dG : nOf m ≤ lnOf m → nOf m ≠ 0 → Apart (p0Of m) (nOf m) base size
  dO : nOf m ≤ lnOf m → nOf m ≠ 0 → Apart (p0Of m) (nOf m) (outOf m) 24

/-- The postcondition: `self` advanced by `n` when it holds `n` bytes, else as it was; for `Some`, `out` a vector of
bytes (`VecRel` from the dangling pointer `1`: its block fresh, the registry otherwise kept or rid of blocks the
growths allocated) holding `bs`; for `None`, `out`'s capacity word `-1` and the registry as at the entry but for
blocks the growths allocated and freed; every byte outside `out`, `self`, the registry, the stack below the return
address and bytes that were not data memory as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (nOf m ≤ lnOf m → word m'.dmem (selfOf m) = p0Of m + BitVec.ofNat 64 (nOf m) ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (lnOf m - nOf m)) ∧
  (lnOf m < nOf m → word m'.dmem (selfOf m) = p0Of m ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 8) = word m.dmem (selfOf m + BitVec.ofNat 64 8)) ∧
  (okM m → VecRel m.dmem m'.dmem (outOf m) 1 1 0 ∧
    bytesOf m'.dmem (ptrAt m'.dmem (outOf m)) (lenAt m'.dmem (outOf m)) = bs m) ∧
  (¬okM m → word m'.dmem (outOf m) = BitVec.allOnes 64 ∧
    ∀ q, live m'.dmem q = live m.dmem q ∨ (live m'.dmem q = none ∧ m.dmem.get? q = none)) ∧
  SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (selfOf m) 16 q ∨ InRange base size q ∨
    InRange (W m) (stack + 280) q ∨ m.dmem.get? q = none) ∧
  Saved m m'

section
variable [XHostV]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

/-- **The memory after `i` bytes**: the vector at the frame's header against the entry (`VecRel` from the dangling
pointer), its bytes the slice's first `i`, all ASCII; `self` advanced; every byte outside `self`, the registry, the
stack and bytes that were not data memory the entry's. -/
structure SM (m : MachineData) (i : Nat) (d : DataMem) : Prop where
  vr : VecRel m.dmem d (hv m) 1 1 0
  len : lenAt d (hv m) = i
  byt : bytesOf d (ptrAt d (hv m)) i = bytesOf m.dmem (p0Of m) i
  asc : ∀ b ∈ bytesOf m.dmem (p0Of m) i, b < 128
  s0 : word d (selfOf m) = p0Of m + BitVec.ofNat 64 (nOf m)
  s8 : word d (selfOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (lnOf m - nOf m)
  fr : SameOutside m.dmem d fun q => InRange (selfOf m) 16 q ∨ InRange base size q ∨
    InRange (W m) (stack + 280) q ∨ m.dmem.get? q = none

theorem SM.kept {m : MachineData} {i : Nat} {d : DataMem} (h : SM m i d) : Kept m.dmem d :=
  fun q hq => h.vr.ko q PushLoopKit.not_in0 hq

section
variable [XHostV]

/-- The registers and words every loop point keeps, `i` bytes pushed. -/
structure LP (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  lt : i < nOf m
  le : nOf m ≤ lnOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  r15 : reg st.data .r15 = B m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = outOf m
  r12 : reg st.data .r12 = BitVec.ofNat 64 (nOf m)
  r13 : reg st.data .r13 = p0Of m
  r14 : reg st.data .r14 = BitVec.ofNat 64 i
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  mem : SM m i st.data.dmem

/-- **The loop's head**. -/
structure H (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 29)
  lp : LP m i st
  rax : reg st.data .rax = ptrAt st.data.dmem (hv m)

/-- The slice's byte `i`. -/
def byteAt (m : MachineData) (i : Nat) : UInt8 := (m.dmem.get? (p0Of m + BitVec.ofNat 64 i)).getD 0

/-- **The store**: byte `i` ASCII in BPL, the vector with room, RAX its pointer. -/
structure St (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 35)
  lp : LP m i st
  rax : reg st.data .rax = ptrAt st.data.dmem (hv m)
  rbp : low .W8 (reg st.data .rbp) = (byteAt m i).toBitVec
  asc : byteAt m i < 128
  room : i < capAt st.data.dmem (hv m)

end

/-! ## Geometry -/

theorem geo {m : MachineData} (hpre : Pre m) : (B m).toNat = (rspOf m).toNat - 80 ∧
    (W m).toNat = (rspOf m).toNat - (stack + 280) ∧ stack + 280 ≤ (rspOf m).toNat ∧
    (W m).toNat + (stack + 288) ≤ 2 ^ 64 := by
  have h0 := hpre.stk.sp
  have w0 := hpre.stk.wNw
  unfold NoWrap at w0
  exact ⟨toNat_below (by omega), toNat_below h0, h0, w0⟩

theorem wNw {m : MachineData} (hpre : Pre m) : NoWrap (W m) (stack + 288) := hpre.stk.wNw
theorem wMap {m : MachineData} (hpre : Pre m) : Mapped m.dmem (W m) (stack + 288) := hpre.stk.wMap
theorem wG {m : MachineData} (hpre : Pre m) : Apart (W m) (stack + 288) base size := hpre.stk.wG

/-- The frame: data memory at every point, not wrapping. -/
theorem B_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 88 ∧ NoWrap (B m) 88 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  exact part_ok (wMap hpre) (wNw hpre) hk (by omega) (by omega)

/-- The frame inside the stack. -/
theorem B_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} {lo n : Nat} (hn : lo + n ≤ 80)
    (h : InRange (B m + BitVec.ofNat 64 lo) n q) : InRange (W m) (stack + 280) q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, hW, w0, hn])] at h
  have := q.isLt
  omega_only [h, hB, hW, h0, w0, this, hn]

end

end

end X86.Pilot.RdStr
