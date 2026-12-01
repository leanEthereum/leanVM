module

public import X86.Pilot.GrpOrdModel
public import X86.Pilot.GrpOrdWalks
public import X86.Pilot.GPow
public import X86.Pilot.RustAllocKit
public import X86.Pilot.AllocZeroed
public import X86.Pilot.SpecExtendTail
public import X86.Pilot.FromIterGpDefs
public import X86.Cfg.Tac2Kit

/-!
# `child::group_order`: the contract and the cuts

`group_order(members) -> Vec<F128>`: `out` in RDI, `members` in RSI (`n` entries of 24 bytes, RDX). `order` is
`Vec::with_capacity(n)` (`__rust_alloc(24 n, 8)` for `n ≠ 0`), filled by the insertion sort (`srt`); `runs` is
`Vec::with_capacity(groups)` (`__rust_alloc(16 groups, 8)` for `groups ≠ 0`), filled with `count(group)` for each
run (`runs`), `g_pow`'s value `(gpv, 0)`; `order` freed; `runs` returned in `out`. The precondition excludes the
final `assert_eq` (`runsOk`) and keeps `16 groups` in range (`n24`, `bit`); `order`'s pushes never grow it and
`runs`' never do either.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def sOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat

/-- Member `i`'s place and `starts` byte. -/
def pl0 (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (sOf m + BitVec.ofNat 64 (24 * i))
def pl1 (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (sOf m + BitVec.ofNat 64 (24 * i + 8))
def stB (m : MachineData) (i : Nat) : Nat := (wordN m.dmem (sOf m + BitVec.ofNat 64 (24 * i + 16)) 1).toNat % 256

/-- `groups` after the members `0..i`. -/
def grp (m : MachineData) : Nat → Nat
  | 0 => 0
  | i + 1 => grp m i + stB m i

/-- Member `i`'s entry: its place, `groups - 1`. -/
def elOf (m : MachineData) (i : Nat) : El := (pl0 m i, pl1 m i, BitVec.ofNat 64 (grp m (i + 1)) - 1)

/-- The sorted order, the number of groups, the runs' groups. -/
def ord (m : MachineData) : Nat → El := srt (elOf m) (nOf m)
def gN (m : MachineData) : Nat := grp m (nOf m)
def runL (m : MachineData) : List (BitVec 64) := runs (ord m) (nOf m)

/-- `order`'s first `c` entries. -/
def OrdAt (d : DataMem) (ob : BitVec 64) (f : Nat → El) (c : Nat) : Prop :=
  ∀ q < c, word d (ob + BitVec.ofNat 64 (24 * q)) = (f q).1 ∧ word d (ob + BitVec.ofNat 64 (24 * q + 8)) = (f q).2.1 ∧
    word d (ob + BitVec.ofNat 64 (24 * q + 16)) = (f q).2.2

/-- The stack frame: 152 bytes below the return address (a callee's return slot at 8). -/
def B (m : MachineData) : BitVec 64 := R 152 m

/-- The caller's words in the frame: `out`, the saves, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(80, reg m .rdi), (104, reg m .rbx), (112, reg m .r12), (120, reg m .r13), (128, reg m .r14), (136, reg m .r15),
    (144, reg m .rbp), (152, word m.dmem (rspOf m))]

section
variable [AllocModel] [XHostV]

/-- `g_pow(e)` with the entry's tables: `G_LOW[e]`, or `G_LOW[e & 0xFFFF] * G_HIGH[e >> 16]`, `e` as a `u32`. -/
def gpv (m : MachineData) (e : BitVec 64) : BitVec 64 :=
  if e.toNat % 2 ^ 32 / 65536 = 0 then GPow.gLo m (e.toNat % 2 ^ 32)
  else XmulXAt.mulF64 (GPow.gLo m (e.toNat % 2 ^ 32 % 65536)) (GPow.gHi m (e.toNat % 2 ^ 32 / 65536))

/-- Run `r`'s element in `runs` at `rb`, for `r < c`. -/
def RunsAt (m : MachineData) (d : DataMem) (rb : BitVec 64) (c : Nat) : Prop :=
  ∀ r < c, word d (rb + BitVec.ofNat 64 (16 * r)) = gpv m ((runL m).getD r 0) ∧
    word d (rb + BitVec.ofNat 64 (16 * r + 8)) = 0

/-- The stack: the callees' windows and the frame, `stack + 264` bytes below RSP, then the return address. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 264)

/-- The precondition: the stack data memory, not wrapping, apart from the registry, aligned as at a call; the members
(`24 n < 2^63`, as a slice) data memory, not wrapping, apart from the stack and the registry, each `starts` a `bool`;
`out`'s 24 bytes the same and apart from the members; `g_pow`'s tables data memory, not wrapping, apart from each
other, the stack and the registry; DF clear; and the runs one per group (the Rust's final `assert_eq`). -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 264 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) (stack + 272)
  wNw : NoWrap (W m) (stack + 272)
  wG : Apart (W m) (stack + 272) base size
  n24 : 24 * nOf m < 2 ^ 63
  sMap : Mapped m.dmem (sOf m) (24 * nOf m)
  sNw : NoWrap (sOf m) (24 * nOf m)
  sW : Apart (sOf m) (24 * nOf m) (W m) (stack + 272)
  sG : Apart (sOf m) (24 * nOf m) base size
  bit : ∀ i < nOf m, stB m i ≤ 1
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W m) (stack + 272)
  oG : Apart (outOf m) 24 base size
  oS : Apart (outOf m) 24 (sOf m) (24 * nOf m)
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  mNw : NoWrap GPow.mT 8
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  lW : Apart GPow.loT 524288 (W m) (stack + 272)
  hW : Apart GPow.hiT 524288 (W m) (stack + 272)
  mW : Apart GPow.mT 8 (W m) (stack + 272)
  lG : Apart GPow.loT 524288 base size
  hG : Apart GPow.hiT 524288 base size
  mG : Apart GPow.mT 8 base size
  df : m.df = false
  runsOk : (runL m).length = gN m

/-- What the function may change: the registry, the stack below the return address, bytes not data memory at the
entry. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange base size q ∨ InRange (W m) (stack + 264) q ∨ m.dmem.get? q = none

/-- The result's pointer, as `out` holds it at the return. -/
def rbOf (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The postcondition: `out` is `Vec { cap: groups, ptr, len: groups }`, `ptr` dangling (8) for no group, else a
fresh block of `16 groups` bytes in the registry holding `(g_pow(group), 0)` for each run's group; every other entry
of the registry kept or gone (`order`'s block); every byte outside `out` and `Fr` as it was; the callee-saved
registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (gN m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (gN m) ∧
    (gN m = 0 → rbOf m m' = 8#64) ∧
    (gN m ≠ 0 → rbOf m m' ≠ 0 ∧ Fresh m.dmem m'.dmem (rbOf m m') (16 * gN m) ∧
      live m'.dmem (rbOf m m') = some (16 * gN m) ∧ RunsAt m m'.dmem (rbOf m m') (gN m)) ∧
    (∀ q, (gN m = 0 ∨ q ≠ rbOf m m') → live m'.dmem q = live m.dmem q ∨ live m'.dmem q = none) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ Fr m q) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- `order`'s block at `ob`: the dangling `8` for no member with the registry the entry's, else fresh, live, the other
entries the entry's. -/
structure OrdBlk (m : MachineData) (ob : BitVec 64) (d : MachineData) : Prop where
  z : nOf m = 0 → ob = 8#64 ∧ ∀ q, live d.dmem q = live m.dmem q
  nz : nOf m ≠ 0 → ob ≠ 0 ∧ Fresh m.dmem d.dmem ob (24 * nOf m) ∧ live d.dmem ob = some (24 * nOf m) ∧
    ∀ q, q ≠ ob → live d.dmem q = live m.dmem q

/-- What every point of the sort keeps: `order`'s block, the frame, the caller's words, `order`'s capacity and
pointer. -/
structure MemS (m : MachineData) (ob : BitVec 64) (d : MachineData) : Prop where
  blk : OrdBlk m ob d
  f : SameOutside m.dmem d.dmem (Fr m)
  cf : CallFrame m (B m) (ws m) d
  vec : WordsAt d.dmem (B m) [(56, BitVec.ofNat 64 (nOf m)), (64, ob)]

/-- At 33, the sort's head: members `0..i` sorted into `order`. -/
structure At33 (k : Nat) (m : MachineData) (ob : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 33)
  lt : i < nOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  rax : reg st.data .rax = ob
  rdi : reg st.data .rdi = BitVec.ofNat 64 (nOf m)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (grp m i)
  r9 : reg st.data .r9 = BitVec.ofNat 64 i
  r10 : reg st.data .r10 = sOf m + BitVec.ofNat 64 (24 * nOf m)
  r11 : reg st.data .r11 = BitVec.ofNat 64 (24 * i)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (i + 1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 i - 1
  r14 : reg st.data .r14 = sOf m + BitVec.ofNat 64 (24 * i)
  e88 : word st.data.dmem (B m + BitVec.ofNat 64 88) = sOf m + BitVec.ofNat 64 (24 * nOf m)
  len : word st.data.dmem (B m + BitVec.ofNat 64 72) = BitVec.ofNat 64 i
  mem : MemS m ob st.data
  srtd : OrdAt st.data.dmem ob (srt (elOf m) i) i

/-- At 64, the insertion's head: member `i`'s entry at `j`, the larger ones above it. -/
structure At64 (k : Nat) (m : MachineData) (ob : BitVec 64) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 64)
  lt : i < nOf m
  j1 : 1 ≤ j
  ji : j ≤ i
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  rax : reg st.data .rax = ob
  rbx : reg st.data .rbx = (elOf m i).1
  rbp : reg st.data .rbp = (elOf m i).2.1
  rcx : reg st.data .rcx = BitVec.ofNat 64 (24 * j)
  rdi : reg st.data .rdi = BitVec.ofNat 64 (nOf m)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (grp m i)
  r9 : reg st.data .r9 = BitVec.ofNat 64 (i + 1)
  r10 : reg st.data .r10 = sOf m + BitVec.ofNat 64 (24 * nOf m)
  r11 : reg st.data .r11 = BitVec.ofNat 64 (24 * i)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (i + 1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (i - 1)
  r14 : reg st.data .r14 = sOf m + BitVec.ofNat 64 (24 * i)
  e24 : word st.data.dmem (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (stB m i)
  e88 : word st.data.dmem (B m + BitVec.ofNat 64 88) = sOf m + BitVec.ofNat 64 (24 * nOf m)
  len : word st.data.dmem (B m + BitVec.ofNat 64 72) = BitVec.ofNat 64 (i + 1)
  mem : MemS m ob st.data
  srtd : OrdAt st.data.dmem ob (insAt (srt (elOf m) i) j (elOf m i)) (i + 1)
  stop : stopAt (srt (elOf m) i) (elOf m i) i = stopAt (srt (elOf m) i) (elOf m i) j

/-- At 88, member `i` inserted. -/
structure At88 (k : Nat) (m : MachineData) (ob : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 88)
  lt : i < nOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  rax : reg st.data .rax = ob
  rdi : reg st.data .rdi = BitVec.ofNat 64 (nOf m)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (grp m i)
  r9 : reg st.data .r9 = BitVec.ofNat 64 (i + 1)
  r10 : reg st.data .r10 = sOf m + BitVec.ofNat 64 (24 * nOf m)
  r11 : reg st.data .r11 = BitVec.ofNat 64 (24 * i)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (i + 1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 i - 1
  r14 : reg st.data .r14 = sOf m + BitVec.ofNat 64 (24 * i)
  e24 : word st.data.dmem (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (stB m i)
  e88 : word st.data.dmem (B m + BitVec.ofNat 64 88) = sOf m + BitVec.ofNat 64 (24 * nOf m)
  len : word st.data.dmem (B m + BitVec.ofNat 64 72) = BitVec.ofNat 64 (i + 1)
  mem : MemS m ob st.data
  srtd : OrdAt st.data.dmem ob (srt (elOf m) (i + 1)) (i + 1)

/-- At 103, the sort done. -/
structure At103 (k : Nat) (m : MachineData) (ob : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 103)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  r8 : reg st.data .r8 = BitVec.ofNat 64 (gN m)
  r9 : reg st.data .r9 = BitVec.ofNat 64 (nOf m)
  len : word st.data.dmem (B m + BitVec.ofNat 64 72) = BitVec.ofNat 64 (nOf m)
  mem : MemS m ob st.data
  srtd : OrdAt st.data.dmem ob (ord m) (nOf m)

/-- `runs`' block at `rb`: the dangling `8` for no group, else fresh, live and apart from `order`'s. -/
structure RunBlk (m : MachineData) (ob rb : BitVec 64) (d : MachineData) : Prop where
  z : gN m = 0 → rb = 8#64
  nz : gN m ≠ 0 → rb ≠ 0 ∧ Fresh m.dmem d.dmem rb (16 * gN m) ∧ live d.dmem rb = some (16 * gN m) ∧
    (nOf m ≠ 0 → Apart rb (16 * gN m) ob (24 * nOf m))
  lv : ∀ q, (gN m = 0 ∨ q ≠ rb) → (nOf m = 0 ∨ q ≠ ob) → live d.dmem q = live m.dmem q
  o8 : nOf m = 0 → ob = 8#64
  onz : nOf m ≠ 0 → ob ≠ 0 ∧ Fresh m.dmem d.dmem ob (24 * nOf m) ∧ live d.dmem ob = some (24 * nOf m)

/-- What every point of the runs' loop keeps: the blocks, the frame, the caller's words, `groups` and `order`'s
capacity in the frame, `runs`' capacity and pointer. -/
structure MemR (m : MachineData) (ob rb : BitVec 64) (d : MachineData) : Prop where
  blk : RunBlk m ob rb d
  f : SameOutside m.dmem d.dmem (Fr m)
  cf : CallFrame m (B m) (ws m) d
  vec : WordsAt d.dmem (B m) [(16, BitVec.ofNat 64 (gN m)), (24, BitVec.ofNat 64 (nOf m)),
    (32, BitVec.ofNat 64 (gN m)), (40, rb)]

/-- At 146, the runs' head: entries `0..i` read, their runs written. -/
structure At146 (k : Nat) (m : MachineData) (ob rb : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 146)
  lt : i < nOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  rbx : reg st.data .rbx = ob
  rsi : reg st.data .rsi = rb
  r8 : reg st.data .r8 = BitVec.ofNat 64 (gN m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (runs (ord m) i).length
  r14 : reg st.data .r14 = BitVec.ofNat 64 (24 * nOf m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (24 * i)
  cl : low .W8 (reg st.data .rcx) = BitVec.ofNat 8 (if i = 0 then 0 else 1)
  rax : i ≠ 0 → reg st.data .rax = (ord m (i - 1)).2.2
  len : word st.data.dmem (B m + BitVec.ofNat 64 48) = BitVec.ofNat 64 (runs (ord m) i).length
  mem : MemR m ob rb st.data
  srtd : OrdAt st.data.dmem ob (ord m) (nOf m)
  done : RunsAt m st.data.dmem rb (runs (ord m) i).length

/-- At 180, the runs written. -/
structure At180 (k : Nat) (m : MachineData) (ob rb : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 180)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  rbx : reg st.data .rbx = ob
  r8 : reg st.data .r8 = BitVec.ofNat 64 (gN m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (gN m)
  len : word st.data.dmem (B m + BitVec.ofNat 64 48) = BitVec.ofNat 64 (gN m)
  mem : MemR m ob rb st.data
  done : RunsAt m st.data.dmem rb (gN m)

/-! ## The stack's numbers -/

/-- The window, the frame and the return address as numbers. -/
structure Geo (m : MachineData) : Prop where
  w : (W m).toNat = (rspOf m).toNat - (stack + 264)
  b : (B m).toNat = (rspOf m).toNat - 152
  lo : stack + 264 ≤ (rspOf m).toNat
  top : (rspOf m).toNat + 8 ≤ 2 ^ 64

theorem Pre.geo {m : MachineData} (h : Pre m) : Geo m := by
  have h0 := h.sp
  have h1 := h.wNw
  unfold NoWrap at h1
  have e1 : (W m).toNat = (rspOf m).toNat - (stack + 264) := toNat_below h0
  exact ⟨e1, toNat_below (by omega), h0, by omega⟩

/-- A range within the stack: data memory, not wrapping, apart from the registry, the members, `out` and the
tables. -/
theorem Pre.sub {m : MachineData} (h : Pre m) {b : BitVec 64} {k : Nat} (h1 : (W m).toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ (W m).toNat + (stack + 272)) :
    Mapped m.dmem b k ∧ NoWrap b k ∧ Apart b k base size ∧ Apart b k (sOf m) (24 * nOf m) ∧
      Apart b k (outOf m) 24 :=
  ⟨mapped_sub h.wMap h.wNw h1 h2, SpecExtend.nw_in h.wNw h2, SpecExtend.apart_in h.wG h1 h2,
    SpecExtend.apart_in h.sW.symm h1 h2, SpecExtend.apart_in h.oW.symm h1 h2⟩

/-- The frame region: data memory, not wrapping, apart from the registry, the members and `out`. -/
theorem Pre.frame {m : MachineData} (h : Pre m) :
    Mapped m.dmem (B m) 160 ∧ NoWrap (B m) 160 ∧ Apart (B m) 160 base size ∧ Apart (B m) 160 (sOf m) (24 * nOf m) ∧
      Apart (B m) 160 (outOf m) 24 := by
  have g := h.geo
  have := g.w
  have := g.b
  have := g.lo
  exact h.sub (by omega) (by omega)

end

end

end X86.Pilot.GrpOrd
