module

public import X86.Pilot.ClaimListsOk
public import X86.Pilot.RustAllocKit
public import X86.Spec.EnvKit
public import X86.Cfg.Tac

/-!
# `statement::claim_lists`: model, contract, invariants

`claim_lists(claims)` (`crates/aggregation/src/statement.rs`) collects each scheme's `(pk, message)` pairs as
`[pk.to_bytes(), *message]`: the binary copies each 64-byte element as it lies (the pubkey's bytes are its
`to_bytes`), so the model is a copy. `out` (48 bytes) gets the leanXMSS vector at 0 and the leanSPHINCS one at 24, each
`Vec { cap: n, ptr, len: n }`, `ptr` dangling (1) for `n = 0`, else a fresh block of `64 n` bytes (`__rust_alloc`,
alignment 1, a trap on null). The frame is 16-byte aligned (`vmovaps`), so the entry RSP is `8 mod 16`; region 0 of
the walks starts 184 below it (`G`): the return slot of the calls at 8, the pushes from 152, the return address at 184.
-/

namespace X86.Pilot.ClaimLists

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- `&claims`: the leanXMSS vector's header at 0, the leanSPHINCS one's at 24. -/
def cl (m : MachineData) : BitVec 64 := reg m .rsi
def src1 (m : MachineData) : BitVec 64 := word m.dmem (cl m + BitVec.ofNat 64 8)
def l1 (m : MachineData) : BitVec 64 := word m.dmem (cl m + BitVec.ofNat 64 16)
def n1 (m : MachineData) : Nat := (l1 m).toNat
def src2 (m : MachineData) : BitVec 64 := word m.dmem (cl m + BitVec.ofNat 64 32)
def l2 (m : MachineData) : BitVec 64 := word m.dmem (cl m + BitVec.ofNat 64 40)
def n2 (m : MachineData) : Nat := (l2 m).toNat

/-- The walks' frame: 184 below the entry RSP. -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 184

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(152, reg m .rbx), (160, reg m .r12), (168, reg m .r14), (176, reg m .r15), (184, word m.dmem (rspOf m))]

/-- `n` elements of 64 bytes at `p` in `d` copied from `s` in `m`. -/
def Copied (m : MachineData) (d : DataMem) (p s : BitVec 64) (n : Nat) : Prop :=
  ∀ t < n, ∀ j < 8, word d (p + BitVec.ofNat 64 (64 * t + 8 * j)) = word m.dmem (s + BitVec.ofNat 64 (64 * t + 8 * j))

section
variable [AllocModel]

/-- A source slice: data memory, not wrapping, apart from the stack, the registry, `out` and the headers. -/
structure Src (m : MachineData) (s : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem s (64 * n)
  nw : NoWrap s (64 * n)
  sW : Apart s (64 * n) (WR 176 m) (stack + 216)
  sG : Apart s (64 * n) base size
  so : Apart s (64 * n) (outOf m) 48
  sc : Apart s (64 * n) (cl m) 48

/-- The precondition: the stack `__rust_alloc` and the frame use (`RStk 176`), RSP `8 mod 16` (the ABI's); each list's
`64 n ≤ isize::MAX` (else a trap); `out` and the headers data memory, not wrapping, apart from each other, the stack
and the registry; each nonempty source slice too (`Src`). -/
structure Pre (m : MachineData) : Prop where
  stk : RStk 176 m
  al : (rspOf m).toNat % 16 = 8
  b1 : 64 * n1 m < 2 ^ 63
  b2 : 64 * n2 m < 2 ^ 63
  oMap : Mapped m.dmem (outOf m) 48
  oNw : NoWrap (outOf m) 48
  oW : Apart (outOf m) 48 (WR 176 m) (stack + 216)
  oG : Apart (outOf m) 48 base size
  cMap : Mapped m.dmem (cl m) 48
  cNw : NoWrap (cl m) 48
  cW : Apart (cl m) 48 (WR 176 m) (stack + 216)
  cG : Apart (cl m) 48 base size
  oc : Apart (outOf m) 48 (cl m) 48
  s1 : n1 m ≠ 0 → Src m (src1 m) (n1 m)
  s2 : n2 m ≠ 0 → Src m (src2 m) (n2 m)

/-- One vector: dangling for `n = 0`, else a fresh block holding the copy. -/
def Ph (m : MachineData) (d : DataMem) (p s : BitVec 64) (n : Nat) : Prop :=
  (n = 0 → p = 1) ∧ (n ≠ 0 → p ≠ 0 ∧ Fresh m.dmem d p (64 * n) ∧ Copied m d p s n)

/-- The registry: each nonempty vector's block added. -/
def LiveOut (m : MachineData) (d : DataMem) (p1 p2 : BitVec 64) : Prop :=
  (n1 m ≠ 0 → live d p1 = some (64 * n1 m)) ∧ (n2 m ≠ 0 → live d p2 = some (64 * n2 m)) ∧
    ∀ q, (n1 m = 0 ∨ q ≠ p1) → (n2 m = 0 ∨ q ≠ p2) → live d q = live m.dmem q

/-- What the function writes: `out`, the blocks, the registry, the stack below the return address. -/
def Wr (m : MachineData) (p1 p2 : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (outOf m) 48 q ∨ InRange p1 (64 * n1 m) q ∨ InRange p2 (64 * n2 m) q ∨ InRange base size q ∨
    InRange (WR 176 m) (stack + 208) q

def blk1 (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)
def blk2 (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 32)

/-- The postcondition: `out` holds both vectors, `cap = len = n`, the pointers `blk1`, `blk2` (`Ph`), the blocks apart;
the registry gains the nonempty ones' blocks; every byte outside `Wr` as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = l1 m ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = l1 m ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 24) = l2 m ∧ word m'.dmem (outOf m + BitVec.ofNat 64 40) = l2 m ∧
    Ph m m'.dmem (blk1 m m') (src1 m) (n1 m) ∧ Ph m m'.dmem (blk2 m m') (src2 m) (n2 m) ∧
    (n1 m ≠ 0 → n2 m ≠ 0 → Apart (blk1 m m') (64 * n1 m) (blk2 m m') (64 * n2 m)) ∧
    LiveOut m m'.dmem (blk1 m m') (blk2 m m') ∧ SameOutside m.dmem m'.dmem (Wr m (blk1 m m') (blk2 m m')) ∧
    Saved m m'

/-- The places as numbers. -/
structure Geo (m : MachineData) : Prop where
  g : (G m).toNat = (rspOf m).toNat - 184
  w : (WR 176 m).toNat = (rspOf m).toNat - (stack + 208)
  r : (R 176 m).toNat = (rspOf m).toNat - 176
  lo : stack + 208 ≤ (rspOf m).toNat
  top : (rspOf m).toNat + 8 ≤ 2 ^ 64
  al : (rspOf m).toNat % 16 = 8

theorem Pre.geo {m : MachineData} (hpre : Pre m) : Geo m := by
  obtain ⟨hW, hR⟩ := hpre.stk.nat
  have hs := hpre.stk.sp
  have w0 := hpre.stk.wNw
  unfold NoWrap at w0
  exact ⟨toNat_below (by omega), hW, hR, by omega, by omega, hpre.al⟩

/-- A part of the stack: mapped (through `Kept`), not wrapping. -/
theorem stk {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64} {n : Nat}
    (h1 : (WR 176 m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (WR 176 m).toNat + (stack + 216)) :
    Mapped d b n ∧ NoWrap b n :=
  part_ok hpre.stk.wMap hpre.stk.wNw hk h1 h2

/-- A byte of `d`'s stack below the return address lies in `Wr`. -/
theorem wr_stk {m : MachineData} (hpre : Pre m) (p1 p2 : BitVec 64) {q : BitVec 64}
    (h1 : (WR 176 m).toNat ≤ q.toNat) (h2 : q.toNat < (WR 176 m).toNat + (stack + 208)) : Wr m p1 p2 q :=
  .inr (.inr (.inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨h1, h2⟩))))

variable [XHostV]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The first phase's writes: its block, the registry, the stack below the return address. -/
def F1 (m : MachineData) (p : BitVec 64) (q : BitVec 64) : Prop :=
  InRange p (64 * n1 m) q ∨ InRange base size q ∨ InRange (WR 176 m) (stack + 208) q

/-- **The first copy loop's head**, element `i`, the block at `p`. -/
structure Head1 (k : Nat) (m : MachineData) (p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 42)
  lt : i < n1 m
  rdi : reg st.data .rdi = BitVec.ofNat 64 (64 * i)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (n1 m - i)
  r12 : reg st.data .r12 = src1 m + BitVec.ofNat 64 32
  rax : reg st.data .rax = p
  rdx : reg st.data .rdx = G m + BitVec.ofNat 64 112
  rsi : reg st.data .rsi = G m + BitVec.ofNat 64 64
  rbx : reg st.data .rbx = outOf m
  r14 : reg st.data .r14 = cl m
  r15 : reg st.data .r15 = l1 m
  rcx : reg st.data .rcx = 288230376151711743#64
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  ks : ∀ q ∈ ClaimListsOk.kept2, reg st.data q = reg m q
  cf : CallFrame m (G m) (ws m) st.data
  l24 : word st.data.dmem (G m + BitVec.ofNat 64 24) = l1 m
  l32 : word st.data.dmem (G m + BitVec.ofNat 64 32) = p
  p0 : p ≠ 0
  fresh : Fresh m.dmem st.data.dmem p (64 * n1 m)
  adds : Adds m.dmem st.data.dmem p (64 * n1 m)
  done : Copied m st.data.dmem p (src1 m) i
  frame : SameOutside m.dmem st.data.dmem (F1 m p)

/-- **Between the phases** (directive 63), the first vector's pointer `p` at the frame's 32. -/
structure Mid (k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 63)
  rbx : reg st.data .rbx = outOf m
  r14 : reg st.data .r14 = cl m
  r15 : reg st.data .r15 = l1 m
  rcx : reg st.data .rcx = 288230376151711743#64
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  ks : ∀ q ∈ ClaimListsOk.kept2, reg st.data q = reg m q
  cf : CallFrame m (G m) (ws m) st.data
  l24 : word st.data.dmem (G m + BitVec.ofNat 64 24) = l1 m
  l32 : word st.data.dmem (G m + BitVec.ofNat 64 32) = p
  ph : Ph m st.data.dmem p (src1 m) (n1 m)
  live1 : n1 m ≠ 0 → live st.data.dmem p = some (64 * n1 m)
  live : ∀ q, (n1 m = 0 ∨ q ≠ p) → live st.data.dmem q = live m.dmem q
  frame : SameOutside m.dmem st.data.dmem (F1 m p)

/-- **The second copy loop's head**, element `i`, the blocks at `p1` and `p2`. -/
structure Head2 (k : Nat) (m : MachineData) (p1 p2 : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 104)
  lt : i < n2 m
  rsi : reg st.data .rsi = BitVec.ofNat 64 (64 * i)
  rdi : reg st.data .rdi = BitVec.ofNat 64 (n2 m - i)
  r14 : reg st.data .r14 = src2 m + BitVec.ofNat 64 32
  rax : reg st.data .rax = p2
  rcx : reg st.data .rcx = G m + BitVec.ofNat 64 112
  rdx : reg st.data .rdx = G m + BitVec.ofNat 64 64
  rbx : reg st.data .rbx = outOf m
  r12 : reg st.data .r12 = l2 m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  ks : ∀ q ∈ ClaimListsOk.kept2, reg st.data q = reg m q
  cf : CallFrame m (G m) (ws m) st.data
  l24 : word st.data.dmem (G m + BitVec.ofNat 64 24) = l2 m
  l32 : word st.data.dmem (G m + BitVec.ofNat 64 32) = p2
  o0 : word st.data.dmem (outOf m) = l1 m
  o8 : word st.data.dmem (outOf m + BitVec.ofNat 64 8) = p1
  o16 : word st.data.dmem (outOf m + BitVec.ofNat 64 16) = l1 m
  ph : Ph m st.data.dmem p1 (src1 m) (n1 m)
  p0 : p2 ≠ 0
  fresh : Fresh m.dmem st.data.dmem p2 (64 * n2 m)
  ap : n1 m ≠ 0 → Apart p1 (64 * n1 m) p2 (64 * n2 m)
  live : LiveOut m st.data.dmem p1 p2
  done : Copied m st.data.dmem p2 (src2 m) i
  frame : SameOutside m.dmem st.data.dmem (Wr m p1 p2)

end

/-- **One more element copied**: the earlier ones kept by a frame that misses them, the new one's words given. -/
theorem copied_succ {m : MachineData} {d d' : DataMem} {p s : BitVec 64} {i : Nat} (hd : Copied m d p s i)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hnw : p.toNat + 64 * (i + 1) ≤ 2 ^ 64)
    (hX : ∀ q, p.toNat ≤ q.toNat → q.toNat < p.toNat + 64 * i → ¬X q)
    (hn : ∀ j < 8, word d' (p + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 (8 * j)) =
      word m.dmem (s + BitVec.ofNat 64 (64 * i + 8 * j))) : Copied m d' p s (i + 1) := by
  intro t ht j hj
  rcases Nat.lt_or_ge t i with h | h
  · rw [hf.word fun b hb hx => hX _ ?_ ?_ hx]
    · exact hd t h j hj
    · rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
  · obtain rfl : t = i := by omega
    rw [← hn j hj, BitVec.add_assoc, ← BitVec.ofNat_add]

end

end X86.Pilot.ClaimLists
