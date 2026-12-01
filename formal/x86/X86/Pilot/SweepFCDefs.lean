module

public import X86.Pilot.SweepFCPushQ
public import X86.Pilot.SweepFCWalks
public import X86.Pilot.ColKappa
public import X86.Pilot.FromElemF128
public import X86.Cfg.Tac2Kit

/-!
# `cpu::finish_claims`: the model, the contract

`finish_claims(l, bus, table_claims, r_pi)` (`crates/stable_prover/lean_vm_core/src/cpu/mod.rs`), as the binary takes
it: `out` in RDI, `l` in RSI, `bus` in RDX, `table_claims.chi` as its pointer (RCX) and length (R8), `r_pi`'s limbs in
R9 and the stack argument. It pushes, through `push_claim`, a claim per bus claim (`busL`), per table column but the
KECCAK output lanes (`tabL`), and on `MEMORY_0`, `MEMORY_1` at `pi_point(r_pi, l)` (`piL`), then moves the vector to
`out`. A claim is its offset word, its point's length and bytes (`CE`); the vector holds `[cap, q, n, offset]` for each,
`q` a fresh copy of the point (`CopyOk`).

The frame is `B m`, 192 bytes from the call slot to the stack argument's end; `W0 m` the stack below it.
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def lOf (m : MachineData) : BitVec 64 := reg m .rsi
def busOf (m : MachineData) : BitVec 64 := reg m .rdx
def chiOf (m : MachineData) : BitVec 64 := reg m .rcx
def chiN (m : MachineData) : Nat := (reg m .r8).toNat
def c0Of (m : MachineData) : BitVec 64 := reg m .r9
def c1Of (m : MachineData) : BitVec 64 := word m.dmem (rspOf m + BitVec.ofNat 64 8)
/-- `l.placements`: its pointer, its length word. -/
def plOf (m : MachineData) : BitVec 64 := word m.dmem (lOf m + BitVec.ofNat 64 80)
def plW (m : MachineData) : BitVec 64 := word m.dmem (lOf m + BitVec.ofNat 64 88)
def plenOf (m : MachineData) : Nat := (plW m).toNat
/-- `l.taus[t]`. -/
def tauW (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (lOf m + BitVec.ofNat 64 (112 + 8 * t))
def tauOf (m : MachineData) (t : Nat) : Nat := (tauW m t).toNat
/-- `bus.claims` (16-byte `(col, n_vars)`) and `bus.point`. -/
def bcOf (m : MachineData) : BitVec 64 := word m.dmem (busOf m + BitVec.ofNat 64 8)
def bnOf (m : MachineData) : Nat := (word m.dmem (busOf m + BitVec.ofNat 64 16)).toNat
def bpOf (m : MachineData) : BitVec 64 := word m.dmem (busOf m + BitVec.ofNat 64 32)
def bplW (m : MachineData) : BitVec 64 := word m.dmem (busOf m + BitVec.ofNat 64 40)
def bplOf (m : MachineData) : Nat := (bplW m).toNat
def colJ (m : MachineData) (j : Nat) : BitVec 64 := word m.dmem (bcOf m + BitVec.ofNat 64 (16 * j))
def nWJ (m : MachineData) (j : Nat) : BitVec 64 := word m.dmem (bcOf m + BitVec.ofNat 64 (16 * j + 8))
def nJ (m : MachineData) (j : Nat) : Nat := (nWJ m j).toNat
/-- `placements[MEMORY_0].n_vars`. -/
def nvW (m : MachineData) : BitVec 64 := word m.dmem (plOf m)
def nvOf (m : MachineData) : Nat := (nvW m).toNat

/-- `push_claim`'s offset for column `c` at a point of length `nn` (`PushClaim.offOf`). -/
def offC (d : DataMem) (pl c nn : BitVec 64) : BitVec 64 :=
  match PushClaim.slotOf c with
  | some s => BinOp.apply .add .W64 (word d (pl + BitVec.ofNat 64 72)) (BinOp.apply .shl .W64 s nn)
  | none => word d (pl + BitVec.ofNat 64 (16 * c.toNat) + BitVec.ofNat 64 8)

/-- A claim: its offset word, its point's length and bytes. -/
structure CE where
  off : BitVec 64
  n : Nat
  pt : List UInt8

/-- The pushed `StackClaim` for a claim and its point's copy: capacity, pointer, length, offset. -/
def elemOf (c : CE × BitVec 64) : List (BitVec 64) :=
  [if c.1.n = 0 then 0 else BitVec.ofNat 64 c.1.n, c.2, BitVec.ofNat 64 c.1.n, c.1.off]

def baseT (t : Nat) : Nat := globalColumnBases.getD t 0
def widthT (t : Nat) : Nat := tableWidths.getD t 0
/-- `keccak_value(col)` an output lane. -/
def skipC (c : Nat) : Bool := decide (106 ≤ c) && decide (c < 131)

def busC (m : MachineData) (j : Nat) : CE :=
  ⟨offC m.dmem (plOf m) (colJ m j) (nWJ m j), nJ m j, bytesOf m.dmem (bpOf m) (16 * nJ m j)⟩
def tabC (m : MachineData) (t c : Nat) : CE :=
  ⟨offC m.dmem (plOf m) (BitVec.ofNat 64 c) (tauW m t), tauOf m t, bytesOf m.dmem (chiOf m) (16 * tauOf m t)⟩
/-- `pi_point(r_pi, l)`'s bytes: `r_pi`, then zeros. -/
def piByte (c0 c1 : BitVec 64) (i : Nat) : UInt8 :=
  if i < 8 then UInt8.ofNat (c0.toNat / 256 ^ i) else if i < 16 then UInt8.ofNat (c1.toNat / 256 ^ (i - 8)) else 0
def piPt (m : MachineData) : List UInt8 := (List.range (16 * nvOf m)).map (piByte (c0Of m) (c1Of m))
def piC (m : MachineData) (c : Nat) : CE := ⟨offC m.dmem (plOf m) (BitVec.ofNat 64 c) (nvW m), nvOf m, piPt m⟩

def busL (m : MachineData) (j : Nat) : List CE := (List.range j).map (busC m)
def rowL (m : MachineData) (t i : Nat) : List CE :=
  ((List.range i).filter fun x => !skipC (baseT t + x)).map fun x => tabC m t (baseT t + x)
def tabL (m : MachineData) (t : Nat) : List CE := (List.range t).flatMap fun u => rowL m u (widthT u)
def piL (m : MachineData) (j : Nat) : List CE := (List.range j).map (piC m)
/-- Every claim, in the order the opening's weights take them. -/
def claimsOf (m : MachineData) : List CE := busL m (bnOf m) ++ tabL m 6 ++ piL m 2

section
variable [AllocModel]

/-- The stack below the frame, the frame, the return address and the stack argument start at `W0`. -/
def W0 (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 472)
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 176
/-- The claims' vector's header in the frame. -/
def hv (m : MachineData) : BitVec 64 := B m + BitVec.ofNat 64 24

/-- The caller's words the frame keeps throughout: `r_pi`, `out`, the pushes, the return address. -/
def wsC (m : MachineData) : List (Nat × BitVec 64) :=
  [(48, c1Of m), (56, c0Of m), (64, outOf m), (128, reg m .rbx), (136, reg m .r12), (144, reg m .r13),
    (152, reg m .r14), (160, reg m .r15), (168, reg m .rbp), (176, word m.dmem (rspOf m))]
/-- `chi`'s length and pointer, kept until the public-input claims. -/
def wsT (m : MachineData) : List (Nat × BitVec 64) := [(16, reg m .r8), (88, reg m .rcx)]
/-- `bus.point`'s pointer and length, kept by the bus loop. -/
def wsB (m : MachineData) : List (Nat × BitVec 64) := [(72, bpOf m), (80, bplW m)]

section
variable [XHostV]

/-- The precondition: the stack below the frame data memory, not wrapping, apart from the registry, aligned as at a
call; `out`, `l`, `bus`, its claims and point, `chi`, the placements and the two tables data memory, not wrapping,
apart from the stack and the registry (`bus` and `l`, the tables apart from each other); fewer than `2 ^ 40` bus
claims, each column in the placements' bounds (or a `q_keccak` slot) and each point within `bus.point`; every
`taus[t]` within `chi`; the placements covering every column; `placements[MEMORY_0].n_vars` nonzero, its bytes below
`isize::MAX - 7`; the points' bytes below `2 ^ 63`. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 472 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wM : Mapped m.dmem (W0 m) (stack + 488)
  wN : NoWrap (W0 m) (stack + 488)
  wG : Apart (W0 m) (stack + 488) base size
  df : m.df = false
  oM : Mapped m.dmem (outOf m) 24
  oN : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W0 m) (stack + 488)
  oG : Apart (outOf m) 24 base size
  lM : Mapped m.dmem (lOf m) 160
  lN : NoWrap (lOf m) 160
  lW : Apart (lOf m) 160 (W0 m) (stack + 488)
  lG : Apart (lOf m) 160 base size
  uM : Mapped m.dmem (busOf m) 48
  uN : NoWrap (busOf m) 48
  uW : Apart (busOf m) 48 (W0 m) (stack + 488)
  uG : Apart (busOf m) 48 base size
  ul : Apart (busOf m) 48 (lOf m) 160
  bn : bnOf m ≤ 2 ^ 40
  cM : Mapped m.dmem (bcOf m) (16 * bnOf m)
  cN : NoWrap (bcOf m) (16 * bnOf m)
  cW : Apart (bcOf m) (16 * bnOf m) (W0 m) (stack + 488)
  cG : Apart (bcOf m) (16 * bnOf m) base size
  cInb : ∀ j < bnOf m, PushClaim.slotOf (colJ m j) = none → (colJ m j).toNat < plenOf m
  cLe : ∀ j < bnOf m, nJ m j ≤ bplOf m
  pM : Mapped m.dmem (bpOf m) (16 * bplOf m)
  pN : NoWrap (bpOf m) (16 * bplOf m)
  pW : Apart (bpOf m) (16 * bplOf m) (W0 m) (stack + 488)
  pG : Apart (bpOf m) (16 * bplOf m) base size
  p16 : 16 * bplOf m < 2 ^ 63
  hM : Mapped m.dmem (chiOf m) (16 * chiN m)
  hN : NoWrap (chiOf m) (16 * chiN m)
  hW : Apart (chiOf m) (16 * chiN m) (W0 m) (stack + 488)
  hG : Apart (chiOf m) (16 * chiN m) base size
  h16 : 16 * chiN m < 2 ^ 63
  tau : ∀ t < 6, tauOf m t ≤ chiN m
  plen : 158 ≤ plenOf m
  qM : Mapped m.dmem (plOf m) (16 * plenOf m)
  qN : NoWrap (plOf m) (16 * plenOf m)
  qW : Apart (plOf m) (16 * plenOf m) (W0 m) (stack + 488)
  qG : Apart (plOf m) (16 * plenOf m) base size
  nv1 : 1 ≤ nvOf m
  nv16 : 16 * nvOf m ≤ 9223372036854775800
  bAt : BytesAt m.dmem (tb t8L) basesBytes
  bN : NoWrap (tb t8L) 48
  bW : Apart (tb t8L) 48 (W0 m) (stack + 488)
  bG : Apart (tb t8L) 48 base size
  tAt : BytesAt m.dmem (tb t9L) widthsBytes
  tN : NoWrap (tb t9L) 48
  tW : Apart (tb t9L) 48 (W0 m) (stack + 488)
  tG : Apart (tb t9L) 48 base size
  bt : Apart (tb t8L) 48 (tb t9L) 48

end

/-- A pushed claim's copy: the dangling 8 for an empty point; else a block not data memory at the entry, now data
memory, not wrapping, apart from the registry, live, 8-aligned, holding the point's bytes, apart from the vector's
block `(p, nb)`. -/
def CopyOk (m0 : MachineData) (d : DataMem) (p : BitVec 64) (nb : Nat) (c : CE × BitVec 64) : Prop :=
  (c.1.n = 0 → c.2 = 8#64) ∧ (c.1.n ≠ 0 → (∀ i < 16 * c.1.n, m0.dmem.get? (c.2 + BitVec.ofNat 64 i) = none) ∧
    Mapped d c.2 (16 * c.1.n) ∧ NoWrap c.2 (16 * c.1.n) ∧ Apart c.2 (16 * c.1.n) base size ∧
    live d c.2 = some (16 * c.1.n) ∧ c.2.toNat % 8 = 0 ∧ bytesOf d c.2 (16 * c.1.n) = c.1.pt ∧
    (nb ≠ 0 → Apart c.2 (16 * c.1.n) p nb))

/-- Two copies apart. -/
def CopyApart (a b : CE × BitVec 64) : Prop := a.1.n ≠ 0 → b.1.n ≠ 0 → Apart a.2 (16 * a.1.n) b.2 (16 * b.1.n)

/-- **The claims' vector at `v`** after pushing `ps`: a vector of 32-byte elements, `ps`'s, its block (for a nonzero
capacity) not data memory at the entry; the copies `CopyOk` and pairwise apart. -/
structure VecOk (m0 : MachineData) (ps : List (CE × BitVec 64)) (d : DataMem) (v : BitVec 64) : Prop where
  vec : VecAt d v 32
  len : lenAt d v = ps.length
  xs : elems d (ptrAt d v) 4 ps.length = ps.map elemOf
  blk : capAt d v ≠ 0 → ∀ i < capAt d v * 32, m0.dmem.get? (ptrAt d v + BitVec.ofNat 64 i) = none
  cps : ∀ c ∈ ps, CopyOk m0 d (ptrAt d v) (capAt d v * 32) c
  pw : ps.Pairwise CopyApart

/-- What the function may write: the stack below the return address, the registry, bytes that were not data memory. -/
def Y (m : MachineData) (a : BitVec 64) : Prop :=
  InRange (W0 m) (stack + 472) a ∨ InRange base size a ∨ m.dmem.get? a = none

/-- **The memory at every point**: the vector in the frame, every other byte the entry's but `Y`, the registry's
entries at the entry's data memory kept (but at 8). -/
structure Mem (m0 : MachineData) (ps : List (CE × BitVec 64)) (d : DataMem) : Prop where
  ok : VecOk m0 ps d (hv m0)
  fr : SameOutside m0.dmem d (Y m0)
  lv : ∀ a, a ≠ 8#64 → (m0.dmem.get? a).isSome → live d a = live m0.dmem a

/-- The contract's frame: `out`, and `Y`. -/
def Fr (m : MachineData) (a : BitVec 64) : Prop := InRange (outOf m) 24 a ∨ Y m a

/-- The postcondition: `out` is the vector of `claimsOf`'s claims, each with its point's fresh copy (`VecOk`); the
registry's entries at the entry's data memory kept (but at 8); every byte outside `Fr` as it was; the callee-saved
registers and the data memory kept. -/
def Post (m m' : MachineData) : Prop :=
  ∃ ps : List (CE × BitVec 64), ps.map Prod.fst = claimsOf m ∧ VecOk m ps m'.dmem (outOf m) ∧
    (∀ a, a ≠ 8#64 → (m.dmem.get? a).isSome → live m'.dmem a = live m.dmem a) ∧
    SameOutside m.dmem m'.dmem (Fr m) ∧ Saved m m'

def Ret [XHostV] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The stack as numbers. -/
structure Geo (m : MachineData) : Prop where
  hW : (W0 m).toNat = (rspOf m).toNat - (stack + 472)
  hB : (B m).toNat = (rspOf m).toNat - 176
  h0 : stack + 472 ≤ (rspOf m).toNat
  w0 : (W0 m).toNat + (stack + 488) ≤ 2 ^ 64
  wG : (W0 m).toNat + (stack + 488) ≤ base.toNat ∨ base.toNat + size ≤ (W0 m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64

theorem geo [XHostV] {m : MachineData} (hpre : Pre m) : Geo m := by
  have h0 := hpre.sp
  have w0 := hpre.wN
  have wG := hpre.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 b0
  unfold Apart at wG
  exact ⟨toNat_below h0, toNat_below (by omega), h0, w0, wG, b0⟩

/-- The frame: data memory, not wrapping, apart from the registry. -/
theorem frame_ok [XHostV] {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (B m) 192 ∧ NoWrap (B m) 192 ∧ Apart (B m) 192 base size := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨a, b⟩ := part_ok hpre.wM hpre.wN (Kept.refl _) (b := B m) (n := 192) (by omega_only [hW, hB, h0])
    (by omega_only [hW, hB, h0, w0])
  refine ⟨a, b, ?_⟩
  unfold Apart
  omega_only [hW, hB, h0, w0, wG]

end

end

end X86.Pilot.SweepFC
