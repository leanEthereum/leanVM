module

public import X86.Pilot.ProverTr

/-!
# `ProverState::grind`: the model, `grind_from`'s contract, `grind`'s contract

`grind(bits)` (`crates/fiat_shamir_prover/src/transcript.rs`): `grind_from(&mut self.fs, bits, 0)`, then the nonce
pushed on the stream (`Vec<F128>` at `self + 232`) as the scalar `(nonce, 0)`. `FiatShamirState::grind_from(bits,
from)` (`crates/fiat_shamir_prover/src/lib.rs`), for `0 < bits < 64`: the least nonce `n >= from` whose permutation
(`permN`: the state with `(n, 0)` absorbed, tag four) has `bits` low zero bits in its third lane (`passes`); then the
nonce absorbed, the permutation run, the rate zeroed, nothing pending (`grindT`), and the challenge it draws held
(`Ground`). `grind_from`'s contract (`GFPre`, `GFPost`, `K` bytes of stack) is a hypothesis of `grind`'s.
-/

namespace X86.Pilot.GrindN

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrowKit X86.Model.Keccak
  X86.Pilot.ProverTr
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Pilot.AddScalar (selfOf vOf lenM capM ptrM blkM xsOf)

@[expose] public section

/-- The permutation of nonce `n`'s input: `t` with `(n, 0)` absorbed, tag four. -/
def permN (t : T) (n : Nat) : KeccakState := keccakF1600 (stT (absorb t (BitVec.ofNat 64 n) 0 4))

/-- Nonce `n` passes a `bits` grind from `t`. -/
def passes (t : T) (bits n : Nat) : Prop := (lane (permN t n) 2).toNat % 2 ^ bits = 0

/-- `n` is the least passing nonce at least `frm`. -/
def IsNonce (t : T) (bits frm n : Nat) : Prop :=
  frm ≤ n ∧ n < 2 ^ 64 ∧ passes t bits n ∧ ∀ j, frm ≤ j → j < n → ¬passes t bits j

/-- The lanes after the grind: the nonce's permutation, the rate zeroed, nothing pending. -/
def grindT (t : T) (n : Nat) : T := ⟨fun j => if j < 16 then 0 else (lane (permN t n) j).toBitVec, 0⟩

/-- The state at `self` after the grind, the challenge held: tag one, the output's first two lanes. -/
def Ground (d : DataMem) (self : BitVec 64) (t : T) (n : Nat) : Prop :=
  TAt d self (grindT t n) ∧ word d self = 1 ∧ word d (self + BitVec.ofNat 64 8) = (lane (permN t n) 0).toBitVec ∧
    word d (self + BitVec.ofNat 64 16) = (lane (permN t n) 1).toBitVec

/-- `Ground` over bytes of `self`'s first 232 that agree. -/
theorem Ground.congr {d d' : DataMem} {self : BitVec 64} {t : T} {n : Nat}
    (hw : ∀ o, o + 8 ≤ 232 → word d' (self + BitVec.ofNat 64 o) = word d (self + BitVec.ofNat 64 o))
    (h : Ground d self t n) : Ground d' self t n := by
  obtain ⟨⟨hl, hc⟩, h0, h8, h16⟩ := h
  refine ⟨⟨fun j hj => (hw _ (by omega)).trans (hl j hj), (hw 224 (by decide)).trans hc⟩, ?_,
    (hw 8 (by decide)).trans h8, (hw 16 (by decide)).trans h16⟩
  have := hw 0 (by decide)
  rw [BitVec.add_zero] at this
  exact this.trans h0

/-- The grinding bits (ESI). -/
def bitsOf (m : MachineData) : Nat := (reg m .rsi).toNat % 2 ^ 32

/-- The state at `self`, lanes past the 25th zero. -/
def tCut (d : DataMem) (self : BitVec 64) : T :=
  ⟨fun j => if j < 25 then word d (self + BitVec.ofNat 64 (24 + 8 * j)) else 0,
    (word d (self + BitVec.ofNat 64 224)).toNat⟩

/-- The state at `self` at the entry. -/
def tIn (m : MachineData) : T := tCut m.dmem (selfOf m)

theorem tAt_tCut (d : DataMem) (self : BitVec 64) : TAt d self (tCut d self) :=
  ⟨fun j hj => by simp [tCut, hj], by simp [tCut]⟩

/-- `tCut` over bytes of `self`'s first 232 that agree. -/
theorem tCut_congr {d d' : DataMem} {self : BitVec 64}
    (hw : ∀ o, o + 8 ≤ 232 → word d' (self + BitVec.ofNat 64 o) = word d (self + BitVec.ofNat 64 o)) :
    tCut d' self = tCut d self := by
  unfold tCut
  congr 1
  · funext j
    split
    · exact hw _ (by omega)
    · rfl
  · rw [hw 224 (by decide)]

section
variable [AllocModel] [XHostV]

/-- **`grind_from`'s precondition**, `0 < bits < 64`: `K` bytes of stack, aligned as at a call; no challenge held
and at most four scalars pending; `self`'s 232 bytes data memory, not wrapping, apart from the registry and the stack;
the round constants, apart from `self` and the stack. -/
structure GFPre (K : Nat) (m : MachineData) : Prop where
  bits0 : 0 < bitsOf m
  bits : bitsOf m < 64
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  ground : word m.dmem (selfOf m) = 0
  n4 : (tIn m).n ≤ 4
  sM : Mapped m.dmem (selfOf m) 232
  sN : NoWrap (selfOf m) 232
  sG : Apart (selfOf m) 232 base size
  sW : Apart (selfOf m) 232 (W K m) (stack + K + 8)
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 232
  rcW : Apart (tbl rcL) 192 (W K m) (stack + K + 8)

/-- **`grind_from`'s postcondition**: `Some(n)` (RAX one, RDX `n`) for the least passing nonce `n` at least `from`
(RDX at the entry); the state the grind leaves; every byte outside `self`'s 232, the registry and the stack as it
was, the registry's entries kept; the callee-saved registers kept. -/
def GFPost (K : Nat) (m m' : MachineData) : Prop :=
  ∃ n, IsNonce (tIn m) (bitsOf m) (reg m .rdx).toNat n ∧ reg m' .rax = 1 ∧ reg m' .rdx = BitVec.ofNat 64 n ∧
    Ground m'.dmem (selfOf m) (tIn m) n ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (selfOf m) 232 q ∨ InRange base size q ∨
      InRange (W K m) (stack + K) q) ∧
    (∀ q, live m'.dmem q = live m.dmem q) ∧ Saved m m'

/-- The frame: the call's return slot and the three pushes, then the return address. -/
def B (m : MachineData) : BitVec 64 := R 32 m

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(8, reg m .rbx), (16, reg m .r14), (24, reg m .r15), (32, word m.dmem (rspOf m))]

/-- **`grind`'s precondition**, `0 < bits < 64`: `grind_from`'s stack (`K`, room for `grow_one`'s) below the frame,
aligned as at a call; no challenge held and at most four scalars pending; `self`'s 256 bytes (the Fiat-Shamir state,
then the stream's header) data memory, not wrapping, apart from the registry and the stack; the stream a vector of
16-byte elements whose block is apart from the stack and the state; the round constants, apart from `self` and the
stack; a full stream's new capacity valid. -/
structure Pre (K : Nat) (m : MachineData) : Prop where
  bits0 : 0 < bitsOf m
  bits : bitsOf m < 64
  kG : 216 ≤ K
  stk : Stk (K + 32) m
  al : (rspOf m).toNat % 16 = 8
  ground : word m.dmem (selfOf m) = 0
  n4 : (tIn m).n ≤ 4
  sM : Mapped m.dmem (selfOf m) 256
  sN : NoWrap (selfOf m) 256
  sG : Apart (selfOf m) 256 base size
  sW : Apart (selfOf m) 256 (W (K + 32) m) (stack + K + 40)
  vec : VecAt m.dmem (vOf m) 16
  bW : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (W (K + 32) m) (stack + K + 40)
  bS : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (selfOf m) 232
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 232
  rcW : Apart (tbl rcL) 192 (W (K + 32) m) (stack + K + 40)
  fit : lenM m = capM m → ncap 16 (capM m) * 16 ≤ 2 ^ 63 - 8

/-- The frame of the contract: the state and the header, the old and new blocks, the registry, the stack below the
return address. -/
def Fr (K : Nat) (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 256 q ∨ InRange (ptrM m) (blkM m) q ∨ InRange (ptrAt d (vOf m)) (capAt d (vOf m) * 16) q ∨
    InRange base size q ∨ InRange (W (K + 32) m) (stack + K + 32) q

/-- **`grind`'s postcondition**: for the least passing nonce `n`, the state the grind leaves; the stream still a
vector, its elements the entry's with `(n, 0)` pushed, its block reallocated; every byte outside `Fr` as it was; the
callee-saved registers kept, every data byte outside the old block still data memory. -/
def Post (K : Nat) (m m' : MachineData) : Prop :=
  ∃ n, IsNonce (tIn m) (bitsOf m) 0 n ∧ Ground m'.dmem (selfOf m) (tIn m) n ∧ VecAt m'.dmem (vOf m) 16 ∧
    elems m'.dmem (ptrAt m'.dmem (vOf m)) 2 (lenAt m'.dmem (vOf m)) = xsOf m ++ [[BitVec.ofNat 64 n, 0]] ∧
    Realloc m.dmem m'.dmem (ptrM m) (blkM m) (ptrAt m'.dmem (vOf m)) (capAt m'.dmem (vOf m) * 16) ∧
    SameOutside m.dmem m'.dmem (Fr K m m'.dmem) ∧ SavedOut m m' (InRange (ptrM m) (blkM m))

/-- `grind_from`'s frame and the frame's writes. -/
def XH (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 232 q ∨ InRange base size q ∨ InRange (W (K + 32) m) (stack + K + 32) q

/-- Back from `grind_from`, the nonce `n`. -/
structure Hd (K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  rbx : reg st.data .rbx = selfOf m
  rax : reg st.data .rax = 1
  rdx : reg st.data .rdx = BitVec.ofNat 64 n
  rbp : reg st.data .rbp = reg m .rbp
  r12 : reg st.data .r12 = reg m .r12
  r13 : reg st.data .r13 = reg m .r13
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (XH K m)
  live : ∀ q, live st.data.dmem q = live m.dmem q
  gr : Ground st.data.dmem (selfOf m) (tIn m) n

/-- At the store, the nonce `n`: the stream not full, its elements the entry's. -/
structure St (K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  rbx : reg st.data .rbx = selfOf m
  r14 : reg st.data .r14 = BitVec.ofNat 64 n
  r15 : reg st.data .r15 = BitVec.ofNat 64 (lenM m)
  rbp : reg st.data .rbp = reg m .rbp
  r12 : reg st.data .r12 = reg m .r12
  r13 : reg st.data .r13 = reg m .r13
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  vec : VecAt st.data.dmem (vOf m) 16
  len : lenAt st.data.dmem (vOf m) = lenM m
  lt : lenM m < capAt st.data.dmem (vOf m)
  xs : elems st.data.dmem (ptrAt st.data.dmem (vOf m)) 2 (lenM m) = xsOf m
  rel : Realloc m.dmem st.data.dmem (ptrM m) (blkM m) (ptrAt st.data.dmem (vOf m)) (capAt st.data.dmem (vOf m) * 16)
  bS : Apart (ptrAt st.data.dmem (vOf m)) (capAt st.data.dmem (vOf m) * 16) (selfOf m) 232
  bW : Apart (ptrAt st.data.dmem (vOf m)) (capAt st.data.dmem (vOf m) * 16) (W (K + 32) m) (stack + K + 40)
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  ko : KeptOut m.dmem st.data.dmem (InRange (ptrM m) (blkM m))
  gr : Ground st.data.dmem (selfOf m) (tIn m) n
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (selfOf m) 232 q ∨ InRange (vOf m) 16 q ∨
    InRange (ptrM m) (blkM m) q ∨ InRange (ptrAt st.data.dmem (vOf m)) (capAt st.data.dmem (vOf m) * 16) q ∨
    InRange base size q ∨ InRange (W (K + 32) m) (stack + K + 32) q)

/-- What the precondition gives as numbers. -/
structure Geo (K : Nat) (m : MachineData) : Prop where
  hB : (B m).toNat = (rspOf m).toNat - 32
  hW : (W (K + 32) m).toNat = (rspOf m).toNat - (stack + K + 32)
  h0 : stack + K + 32 ≤ (rspOf m).toNat
  w0 : (W (K + 32) m).toNat + (stack + K + 40) ≤ 2 ^ 64
  sN : (selfOf m).toNat + 256 ≤ 2 ^ 64
  sW : (selfOf m).toNat + 256 ≤ (W (K + 32) m).toNat ∨ (W (K + 32) m).toNat + (stack + K + 40) ≤ (selfOf m).toNat
  wG : (W (K + 32) m).toNat + (stack + K + 40) ≤ base.toNat ∨ base.toNat + size ≤ (W (K + 32) m).toNat
  sG : (selfOf m).toNat + 256 ≤ base.toNat ∨ base.toNat + size ≤ (selfOf m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64
  hv : (vOf m).toNat = (selfOf m).toNat + 232
  kG : 216 ≤ K

theorem geo {K : Nat} {m : MachineData} (hpre : Pre K m) : Geo K m := by
  obtain ⟨hW, -⟩ := hpre.stk.nat
  have h0 := hpre.stk.sp
  have hR : (B m).toNat = (rspOf m).toNat - 32 := toNat_below (by omega)
  have w0 := hpre.stk.wNw
  have s0 := hpre.sN
  have sW := hpre.sW
  have wG := hpre.stk.wG
  have sG := hpre.sG
  unfold NoWrap at w0 s0
  unfold Apart at sW wG sG
  refine ⟨hR, by rw [hW]; omega, by omega, by omega, s0, by omega, by omega, sG, base_nw, ?_, hpre.kG⟩
  unfold vOf
  rw [toNat_add_ofNat _ _ (by omega)]

theorem frame_ok {K : Nat} {m : MachineData} (hpre : Pre K m) : Mapped m.dmem (B m) 40 ∧ NoWrap (B m) 40 := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -⟩ := geo hpre
  exact part_ok hpre.stk.wMap hpre.stk.wNw (Kept.refl _) (by omega) (by omega)

theorem hdr_ok {K : Nat} {m : MachineData} (hpre : Pre K m) : Mapped m.dmem (vOf m) 24 ∧ NoWrap (vOf m) 24 := by
  obtain ⟨-, -, -, -, s0, -, -, -, -, hv, -⟩ := geo hpre
  exact part_ok hpre.sM hpre.sN (Kept.refl _) (by omega) (by omega)

end

end

end X86.Pilot.GrindN
