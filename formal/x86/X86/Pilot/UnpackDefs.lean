module

public import X86.Pilot.UnpackWalks
public import X86.Pilot.RustAllocNN
public import X86.Spec.EnvKit

/-!
# `constraints::unpack`: model, contract, places

`unpack(state, width, rows)` (`crates/stable_prover/lean_vm_core/src/constraints.rs`) is
`(0..rows * width).map(|v| shifted(state[v % width], v / width)).collect()`, `shifted(x, lane)` lane `lane` of `x`
in lane 0 and zero elsewhere. An `F128x8` is 128 bytes, 16 words, lane `l` words `2 l` and `2 l + 1`. The binary
allocates with `posix_memalign(32)` (a trap on failure), loops with a `DIV` by `width` per element (so LTO's callers
pass `width > 0`, a precondition the Rust does not state), and traps on `v % width ≥ state.len()` and on a lane past 8.
-/

namespace X86.Pilot.Unpack

open X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

/-- **`shifted(x, lane)`**, word `h` of it, `x` by its words. -/
def shifted (x : Nat → BitVec 64) (lane h : Nat) : BitVec 64 := if h < 2 then x (2 * lane + h) else 0

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- `&state`: the vector's header (capacity, pointer, length). -/
def hdr (m : MachineData) : BitVec 64 := reg m .rsi
def wOf (m : MachineData) : Nat := (reg m .rdx).toNat
def rowsOf (m : MachineData) : Nat := (reg m .rcx).toNat
def nOf (m : MachineData) : Nat := rowsOf m * wOf m
def sptr (m : MachineData) : BitVec 64 := word m.dmem (hdr m + BitVec.ofNat 64 8)
def slen (m : MachineData) : Nat := (word m.dmem (hdr m + BitVec.ofNat 64 16)).toNat
/-- Word `g` of `state[c]`. -/
def stW (m : MachineData) (c g : Nat) : BitVec 64 := word m.dmem (sptr m + BitVec.ofNat 64 (128 * c + 8 * g))
/-- Word `h` of element `u` of the result: `shifted(state[u % width], u / width)`. -/
def unpackW (m : MachineData) (u h : Nat) : BitVec 64 := shifted (stW m (u % wOf m)) (u / wOf m) h

/-- The pushes and the return address; the aligned RSP; the frame from 32 below it. -/
def PB (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
def A (m : MachineData) : BitVec 64 :=
  (PB m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 192
def L (m : MachineData) : BitVec 64 := A m - BitVec.ofNat 64 32

/-- The result's pointer, as `out` holds it at the return. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, reg m .rbx), (8, reg m .r12), (16, reg m .r13), (24, reg m .r14), (32, reg m .r15), (40, reg m .rbp),
    (48, word m.dmem (rspOf m))]

section
variable [AllocModel]

/-- The stack the function and `posix_memalign` use, to the return address. -/
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 304)

/-- The precondition: `width > 0` (LTO's callers); at most eight rows and `width <= state.len()` (the Rust panics
otherwise); `128 rows width <= isize::MAX - 31` (the allocation's size, else a trap); the state's elements 32-byte
aligned (`F128x8`'s alignment); the stack, `out`, the header and the first `width` elements data memory, not
wrapping, apart from each other where one is written and from the registry; DF clear. -/
structure Pre (m : MachineData) : Prop where
  w0 : 0 < wOf m
  r8 : rowsOf m ≤ 8
  wl : wOf m ≤ slen m
  nb : 128 * nOf m ≤ 9223372036854775776
  sal : (sptr m).toNat % 32 = 0
  kLo : stack + 304 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) (stack + 312)
  kNw : NoWrap (T m) (stack + 312)
  kG : Apart (T m) (stack + 312) base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  hMap : Mapped m.dmem (hdr m) 24
  hNw : NoWrap (hdr m) 24
  eMap : Mapped m.dmem (sptr m) (128 * wOf m)
  eNw : NoWrap (sptr m) (128 * wOf m)
  ok : Apart (outOf m) 24 (T m) (stack + 312)
  oh : Apart (outOf m) 24 (hdr m) 24
  oe : Apart (outOf m) 24 (sptr m) (128 * wOf m)
  oG : Apart (outOf m) 24 base size
  hk : Apart (hdr m) 24 (T m) (stack + 312)
  hG : Apart (hdr m) 24 base size
  ek : Apart (sptr m) (128 * wOf m) (T m) (stack + 312)
  eG : Apart (sptr m) (128 * wOf m) base size
  df : m.df = false

/-- What the function writes: `out`, the block, the registry, the stack below the return address. -/
def Wr (m : MachineData) (p q : BitVec 64) : Prop :=
  InRange (outOf m) 24 q ∨ InRange p (128 * nOf m) q ∨ InRange base size q ∨ InRange (T m) (stack + 304) q

/-- The postcondition: `out` is `Vec { cap: n, ptr, len: n }`, `n = rows * width`; `ptr` dangling (32) for `n = 0`,
else a fresh 32-byte aligned block in the registry whose element `u` is `shifted(state[u % width], u / width)`; every
byte outside `Wr` as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (nOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nOf m) ∧
    (nOf m = 0 → blk m m' = BitVec.ofNat 64 32 ∧ Same m.dmem m'.dmem) ∧
    (nOf m ≠ 0 → blk m m' ≠ 0 ∧ (blk m m').toNat % 32 = 0 ∧ Fresh m.dmem m'.dmem (blk m m') (128 * nOf m) ∧
      Adds m.dmem m'.dmem (blk m m') (128 * nOf m) ∧
      ∀ u < nOf m, ∀ h < 16, word m'.dmem (blk m m' + BitVec.ofNat 64 (128 * u + 8 * h)) = unpackW m u h) ∧
    SameOutside m.dmem m'.dmem (Wr m (blk m m')) ∧ Saved m m'

/-! ## Places -/

/-- The places as numbers. -/
structure Geo (m : MachineData) : Prop where
  pb : (PB m).toNat = (rspOf m).toNat - 48
  a : (A m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 192
  l : (L m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 224
  t : (T m).toNat = (rspOf m).toNat - (stack + 304)
  top : (rspOf m).toNat + 8 ≤ 2 ^ 64

theorem Pre.geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have hl := hpre.kLo
  have hk := hpre.kNw
  unfold NoWrap at hk
  have hpb : (PB m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega)
  have ha := X86.and_m32 (PB m)
  rw [hpb] at ha
  have hA : (A m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 192 := by
    unfold A
    rw [toNat_below (by rw [ha]; omega), ha]
  have ht : (T m).toNat = (rspOf m).toNat - (stack + 304) := toNat_below hl
  refine ⟨hpb, hA, ?_, ht, by omega⟩
  unfold L
  rw [toNat_below (by rw [hA]; omega), hA]
  omega

/-- A part of the stack: mapped (through `Kept`), not wrapping. -/
theorem stk {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64} {n : Nat}
    (h1 : (T m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (T m).toNat + (stack + 312)) : Mapped d b n ∧ NoWrap b n :=
  part_ok hpre.kMap hpre.kNw hk h1 h2

theorem wr_T {m : MachineData} (hpre : Pre m) (p : BitVec 64) {q : BitVec 64} (h1 : (T m).toNat ≤ q.toNat)
    (h2 : q.toNat < (T m).toNat + (stack + 304)) : Wr m p q :=
  .inr (.inr (.inr ((inRange_iff (hpre.kNw.mono (by omega))).mpr ⟨h1, h2⟩)))

theorem wr_O {m : MachineData} (hpre : Pre m) (p : BitVec 64) {q : BitVec 64} (h1 : (outOf m).toNat ≤ q.toNat)
    (h2 : q.toNat < (outOf m).toNat + 24) : Wr m p q := .inl ((inRange_iff hpre.oNw).mpr ⟨h1, h2⟩)

theorem wr_B {m : MachineData} {p q : BitVec 64} (hn : NoWrap p (128 * nOf m)) (h1 : p.toNat ≤ q.toNat)
    (h2 : q.toNat < p.toNat + 128 * nOf m) : Wr m p q := .inr (.inl ((inRange_iff hn).mpr ⟨h1, h2⟩))

/-- A byte of the registry is not one of a range apart from it. -/
theorem notG {a q : BitVec 64} {n : Nat} (hG : Apart a n base size) (h1 : a.toNat ≤ q.toNat)
    (h2 : q.toNat < a.toNat + n) : ¬InRange base size q := by
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  unfold Apart at hG
  rw [inRange_iff b0]
  omega

end

/-! ## The loop's head, past the `DIV` -/

section
variable [XHostV] [AllocModel]

omit [AllocModel] in
/-- The zero vector's value does not depend on the environment. -/
theorem zeroV_eval (e e' : Env) : UnpackWalks.zeroV.eval e = UnpackWalks.zeroV.eval e' := by
  simp only [UnpackWalks.zeroV, VSym.eval, Sym.eval]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- **The loop's head for element `v`**, past the `DIV`: `p` the block. -/
structure Head (k : Nat) (m : MachineData) (p : BitVec 64) (v : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 65)
  lt : v < nOf m
  rax : reg st.data .rax = BitVec.ofNat 64 (v / wOf m)
  rcx : reg st.data .rcx = BitVec.ofNat 64 v
  r11 : reg st.data .r11 = BitVec.ofNat 64 (v % wOf m)
  r10 : reg st.data .r10 = BitVec.ofNat 64 ((v + 1) % wOf m)
  r9 : reg st.data .r9 = 0
  r14 : reg st.data .r14 = reg m .rdx
  r13 : reg st.data .r13 = BitVec.ofNat 64 (nOf m)
  r8 : reg st.data .r8 = word m.dmem (hdr m + BitVec.ofNat 64 16)
  rdi : reg st.data .rdi = sptr m
  rsi : reg st.data .rsi = p + BitVec.ofNat 64 (128 * v) + BitVec.ofNat 64 16
  rbx : reg st.data .rbx = outOf m
  rbp : reg st.data .rbp = PB m + BitVec.ofNat 64 40
  rsp : rspOf st.data = L m + BitVec.ofNat 64 32
  mm0 : st.data.zmms.get512 .mm0 = UnpackWalks.zeroV.eval (Env.ofMachine st.data [])
  cf : CallFrame m (PB m) (ws m) st.data
  l40 : word st.data.dmem (L m + BitVec.ofNat 64 40) = BitVec.ofNat 64 (nOf m)
  l48 : word st.data.dmem (L m + BitVec.ofNat 64 48) = p
  p0 : p ≠ 0
  al : p.toNat % 32 = 0
  fresh : Fresh m.dmem st.data.dmem p (128 * nOf m)
  adds : Adds m.dmem st.data.dmem p (128 * nOf m)
  done : ∀ u < v, ∀ h < 16, word st.data.dmem (p + BitVec.ofNat 64 (128 * u + 8 * h)) = unpackW m u h
  frame : SameOutside m.dmem st.data.dmem (Wr m p)

end

end

end X86.Pilot.Unpack
