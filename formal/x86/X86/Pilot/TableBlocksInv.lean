module

public import X86.Pilot.TableBlocksDefs
public import X86.Cfg.Tac2Kit

/-!
# `cpu::layout::table_blocks`: the points between walks

The frame `G` is 216 below the entry RSP (region 0 of the walks). Its words `ws` stay through the loop: the flushes'
pointer and end, `t`, `flushes`' capacity, the row, `out`, `kappa`, `rows`, the pushes, the return address and
`&flushes`. What the heap holds after `i` flushes is `Heap`: `out` a vector of the entry's blocks and `i` new ones,
the paddings at `ps` (`Pads`), apart from `out`'s current block, whose bytes outside the old one were not data memory
at the entry; the registry as `LiveMid` says; every byte outside `WrMid` as at the entry.

The cuts: `Head` (27, flush `i`), `AtA` (42, back from `__rust_alloc` with the padding block `p`), `Inner` (53,
coordinate `j`), `AtE` (59, back from `coord_at`), `AtM` (77, the padding done), `AtS` (85, `out` not full).
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg

@[expose] public section

def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 216

/-- The flushes' end, `ptr + 24 len`. -/
def fend (m : MachineData) : BitVec 64 := fptr m + BitVec.ofNat 64 (24 * fn m)

/-- The frame's words through the loop. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, fptr m), (24, fend m), (32, reg m .rsi), (72, word m.dmem (flp m)), (80, padP m), (88, reg m .r9),
    (96, outOf m), (104, reg m .rdx), (112, reg m .rcx), (168, reg m .rbx), (176, reg m .r12), (184, reg m .r13),
    (192, reg m .r14), (200, reg m .r15), (208, reg m .rbp), (216, word m.dmem (rspOf m)), (224, flp m)]

section
variable [AllocModel] [XHostV]

/-- What the loop has written after `i` flushes: `out`'s header, its old and current blocks, the first `i` paddings,
the registry, the stack below the return address. -/
def WrMid (D : Nat) (m : MachineData) (d : DataMem) (ps : Nat → BitVec 64) (i : Nat) (q : BitVec 64) : Prop :=
  InRange (outOf m) 24 q ∨ InRange (ptrM m) (blkM m) q ∨
    InRange (ptrAt d (outOf m)) (capAt d (outOf m) * 80) q ∨ InPads m ps i q ∨ InRange base size q ∨
    InRange (X D m) (xlo D) q

/-- The registry after `i` flushes: the paddings and `out`'s current block added, the old block gone if it moved. -/
def LiveMid (m : MachineData) (d : DataMem) (ps : Nat → BitVec 64) (i : Nat) : Prop :=
  (blkM m ≠ 0 → ptrM m ≠ ptrAt d (outOf m) → live d (ptrM m) = none) ∧
    ∀ q, (blkM m ≠ 0 → q ≠ ptrM m) → q ≠ ptrAt d (outOf m) →
      (∀ k < i, hlen m k ≠ 0 → q ≠ ps k) → live d q = live m.dmem q

/-- **The heap after `i` flushes.** -/
structure Heap (D : Nat) (m : MachineData) (d : DataMem) (ps : Nat → BitVec 64) (i : Nat) : Prop where
  vec : VecAt d (outOf m) 80
  len : lenAt d (outOf m) = lenM m + i
  el : elems d (ptrAt d (outOf m)) 10 (lenM m + i) = xsOf m ++ (List.range i).map (fun k => blockW m k (ps k))
  pads : Pads m d ps i
  padB : ∀ k < i, hlen m k ≠ 0 → Apart (ps k) (8 * hlen m k) (ptrAt d (outOf m)) (capAt d (outOf m) * 80)
  newB : ∀ b < capAt d (outOf m) * 80, ¬InRange (ptrM m) (blkM m) (ptrAt d (outOf m) + BitVec.ofNat 64 b) →
    m.dmem.get? (ptrAt d (outOf m) + BitVec.ofNat 64 b) = none
  live : LiveMid m d ps i
  fr : SameOutside m.dmem d (WrMid D m d ps i)
  ko : KeptOut m.dmem d (InRange (ptrM m) (blkM m))

/-- The frame's words and DF, the bytes outside `out`'s old block that were data memory still so. -/
abbrev Frame (m : MachineData) (d : MachineData) : Prop := CallFrameOut m (G m) (ws m) (InRange (ptrM m) (blkM m)) d

/-- **The outer loop's head**, flush `i`. -/
structure Head (D k : Nat) (m : MachineData) (ps : Nat → BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  lt : i < fn m
  rax : reg st.data .rax = hd m i
  rbp : reg st.data .rbp = padP m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  fr : Frame m st.data
  heap : Heap D m st.data.dmem ps i

/-- The words the frame holds for flush `i` from the test of its capacity on. -/
def flushW (m : MachineData) (i : Nat) : List (Nat × BitVec 64) :=
  [(120, hptr m i), (128, hcap m i), (136, hd m (i + 1))]

/-- **Back from `__rust_alloc(8 n, 8)`** for flush `i`, `n` its nonzero length, RAX the block. -/
structure AtA (D k : Nat) (m : MachineData) (ps : Nat → BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 42)
  lt : i < fn m
  ne : hlen m i ≠ 0
  rbx : reg st.data .rbx = hptr m i
  r14 : reg st.data .r14 = hlenW m i
  rbp : reg st.data .rbp = padP m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  fr : Frame m st.data
  fw : WordsAt st.data.dmem (G m) (flushW m i)
  heap : Heap D m st.data.dmem ps i
  p0 : reg st.data .rax ≠ 0
  pF : FreshOut m st.data.dmem (reg st.data .rax) (8 * hlen m i)
  pL : live st.data.dmem (reg st.data .rax) = some (8 * hlen m i)
  pA : ∀ k < i, hlen m k ≠ 0 → Apart (reg st.data .rax) (8 * hlen m i) (ps k) (8 * hlen m k)
  pB : Apart (reg st.data .rax) (8 * hlen m i) (ptrAt st.data.dmem (outOf m)) (capAt st.data.dmem (outOf m) * 80)
  pX : Apart (reg st.data .rax) (8 * hlen m i) (X D m) (xlo D + 16)

/-- The padding block `p` of flush `i` holding its first `j` values. -/
def Done (m : MachineData) (d : DataMem) (i : Nat) (p : BitVec 64) (j : Nat) : Prop :=
  ∀ j' < j, word d (p + BitVec.ofNat 64 (8 * j')) = val m i j'

/-- What the frame holds while flush `i`'s padding `p` is filled. -/
def fillW (m : MachineData) (i : Nat) (p : BitVec 64) : List (Nat × BitVec 64) :=
  [(40, p), (48, hlenW m i), (56, p), (64, 0)] ++ flushW m i

/-- **The inner loop's head**, coordinate `j` of flush `i`, its padding block `p`. -/
structure Inner (D k : Nat) (m : MachineData) (ps : Nat → BitVec 64) (i : Nat) (p : BitVec 64) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 53)
  lt : i < fn m
  jlt : j < hlen m i
  rbx : reg st.data .rbx = cp m i j
  rbp : reg st.data .rbp = padP m
  r12 : reg st.data .r12 = reg m .r9
  r13 : reg st.data .r13 = baseOf m
  r14 : reg st.data .r14 = hlenW m i
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  fr : Frame m st.data
  fw : WordsAt st.data.dmem (G m) (fillW m i p)
  heap : Heap D m st.data.dmem ps i
  p0 : p ≠ 0
  pF : FreshOut m st.data.dmem p (8 * hlen m i)
  pL : live st.data.dmem p = some (8 * hlen m i)
  pA : ∀ k < i, hlen m k ≠ 0 → Apart p (8 * hlen m i) (ps k) (8 * hlen m k)
  pB : Apart p (8 * hlen m i) (ptrAt st.data.dmem (outOf m)) (capAt st.data.dmem (outOf m) * 80)
  pX : Apart p (8 * hlen m i) (X D m) (xlo D + 16)
  done : Done m st.data.dmem i p j

/-- **Back from `coord_at`** for coordinate `j` of flush `i`: RAX its value, the rest as at `Inner`. -/
structure AtE (D k : Nat) (m : MachineData) (ps : Nat → BitVec 64) (i : Nat) (p : BitVec 64) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 59)
  lt : i < fn m
  jlt : j < hlen m i
  rax : reg st.data .rax = val m i j
  rbx : reg st.data .rbx = cp m i j
  rbp : reg st.data .rbp = padP m
  r12 : reg st.data .r12 = reg m .r9
  r13 : reg st.data .r13 = baseOf m
  r14 : reg st.data .r14 = hlenW m i
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  fr : Frame m st.data
  fw : WordsAt st.data.dmem (G m) (fillW m i p)
  heap : Heap D m st.data.dmem ps i
  p0 : p ≠ 0
  pF : FreshOut m st.data.dmem p (8 * hlen m i)
  pL : live st.data.dmem p = some (8 * hlen m i)
  pA : ∀ k < i, hlen m k ≠ 0 → Apart p (8 * hlen m i) (ps k) (8 * hlen m k)
  pB : Apart p (8 * hlen m i) (ptrAt st.data.dmem (outOf m)) (capAt st.data.dmem (outOf m) * 80)
  pX : Apart p (8 * hlen m i) (X D m) (xlo D + 16)
  done : Done m st.data.dmem i p j

/-- **Flush `i`'s padding done** (77): `ps i` its block (dangling for none), the paddings of the first `i + 1` flushes
as `Pads` says, `out` holding `i` new blocks. -/
structure AtM (D k : Nat) (m : MachineData) (ps : Nat → BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 77)
  lt : i < fn m
  rax : reg st.data .rax = ps i
  r12 : reg st.data .r12 = hlenW m i
  r15 : reg st.data .r15 = hlenW m i
  rbp : reg st.data .rbp = padP m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  fr : Frame m st.data
  fw : WordsAt st.data.dmem (G m) ((144, hlenW m i) :: flushW m i)
  heap : Heap D m st.data.dmem ps i
  pad : PadAt m st.data.dmem i (ps i)
  pA : hlen m i ≠ 0 → ∀ k < i, hlen m k ≠ 0 → Apart (ps i) (8 * hlen m i) (ps k) (8 * hlen m k)
  pB : hlen m i ≠ 0 →
    Apart (ps i) (8 * hlen m i) (ptrAt st.data.dmem (outOf m)) (capAt st.data.dmem (outOf m) * 80)
  pX : hlen m i ≠ 0 → Apart (ps i) (8 * hlen m i) (X D m) (xlo D + 16)

/-- The words the frame holds at the store. -/
def storeW (m : MachineData) (i : Nat) (p : BitVec 64) : List (Nat × BitVec 64) :=
  [(144, hlenW m i), (152, p), (160, hlenW m i)] ++ flushW m i

/-- **At the store** (85): `out`'s header at R14, not full, its length in RBX. -/
structure AtS (D k : Nat) (m : MachineData) (ps : Nat → BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 85)
  lt : i < fn m
  rbx : reg st.data .rbx = BitVec.ofNat 64 (lenM m + i)
  r12 : reg st.data .r12 = hlenW m i
  r14 : reg st.data .r14 = outOf m
  rbp : reg st.data .rbp = padP m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  fr : Frame m st.data
  fw : WordsAt st.data.dmem (G m) (storeW m i (ps i))
  heap : Heap D m st.data.dmem ps i
  room : lenM m + i < capAt st.data.dmem (outOf m)
  pad : PadAt m st.data.dmem i (ps i)
  pA : hlen m i ≠ 0 → ∀ k < i, hlen m k ≠ 0 → Apart (ps i) (8 * hlen m i) (ps k) (8 * hlen m k)
  pB : hlen m i ≠ 0 →
    Apart (ps i) (8 * hlen m i) (ptrAt st.data.dmem (outOf m)) (capAt st.data.dmem (outOf m) * 80)
  pX : hlen m i ≠ 0 → Apart (ps i) (8 * hlen m i) (X D m) (xlo D + 16)

/-- What the precondition gives as numbers. -/
structure Geo (D : Nat) (m : MachineData) : Prop where
  x : (X D m).toNat = (rspOf m).toNat - xlo D
  g : (G m).toNat = (rspOf m).toNat - 216
  lo : xlo D ≤ (rspOf m).toNat
  top : (rspOf m).toNat + 16 ≤ 2 ^ 64
  wG : (X D m).toNat + (xlo D + 16) ≤ base.toNat ∨ base.toNat + size ≤ (X D m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64
  al : (rspOf m).toNat % 16 = 8

theorem Pre.geo {D : Nat} {m : MachineData} (hpre : Pre D m) : Geo D m := by
  have hs := hpre.sp
  have w0 := hpre.wNw
  have g := hpre.wG
  unfold NoWrap at w0
  unfold Apart at g
  have hx : (X D m).toNat = (rspOf m).toNat - xlo D := toNat_below hs
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  refine ⟨hx, toNat_below (by omega), hs, by omega, g, base_nw, hpre.al⟩

/-- The frame and the return address: data memory, not wrapping. -/
theorem frame_ok {D : Nat} {m : MachineData} (hpre : Pre D m) : Mapped m.dmem (G m) 232 ∧ NoWrap (G m) 232 := by
  obtain ⟨hx, hg, hlo, htop, -, -, -⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  exact part_ok hpre.wMap hpre.wNw (Kept.refl _) (by omega) (by omega)

end

end

end X86.Pilot.TableBlocks
