module

public import X86.Pilot.NC36Walks
public import X86.Pilot.BasisEqEnd

/-!
# The pool task of `initial_basis`' claim blocks: the model and the contract

`initial_basis` (`crates/stable_prover/pcs/src/stack_open/basis.rs`) maps each claim `c` of the task's range `s..e`
to `ClaimBlocks { gamma, range: first..end }`: `gamma = eq_part(&claims[c].low_point, claims[c].offset,
LOW_VARS..lane_vars)` (`LOW_VARS = 6`), `first` its first nonzero entry's index (`0` if none), `end` one past its last
(`0` if none). The closure holds `claims` (pointer at 8, length at 16), `&lane_vars` (24) and the output's base (32);
a `StackClaim` its point's pointer and length at 8 and 16, its offset at 24; a `ClaimBlocks` is 40 bytes, the `Vec`
then the range.
-/

namespace X86.Pilot.NC36Model

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El eqT TblAt)
open X86.Pilot.BasisEq (midN posN)

@[expose] public section

/-! ## The scans -/

/-- `rposition(|g| *g != 0).map_or(0, |h| h + 1)` over the first `n` entries. -/
def lastE (f : Nat → El) : Nat → Nat
  | 0 => 0
  | n + 1 => if f n = (0, 0) then lastE f n else n + 1

/-- `position(|g| *g != 0).unwrap_or(0)` over the first `n` entries. -/
def firstNZ (f : Nat → El) : Nat → Nat
  | 0 => 0
  | n + 1 => if lastE f n = 0 then (if f n = (0, 0) then 0 else n) else firstNZ f n

theorem lastE_zero {f : Nat → El} : ∀ {n : Nat}, (∀ j < n, f j = (0, 0)) → lastE f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [lastE, h n (by omega), ↓reduceIte]
    exact lastE_zero fun j hj => h j (by omega)

theorem zero_of_lastE {f : Nat → El} : ∀ {n : Nat}, lastE f n = 0 → ∀ j < n, f j = (0, 0)
  | 0, _, j, hj => absurd hj (by omega)
  | n + 1, h, j, hj => by
    by_cases hn : f n = (0, 0)
    · simp only [lastE, hn, ↓reduceIte] at h
      by_cases hjn : j = n
      · subst hjn
        exact hn
      · exact zero_of_lastE h j (by omega)
    · simp only [lastE, hn, ↓reduceIte] at h <;> omega

theorem lastE_hit {f : Nat → El} {n : Nat} (h : f n ≠ (0, 0)) : lastE f (n + 1) = n + 1 := by
  simp only [lastE, h, ↓reduceIte]

theorem lastE_skip {f : Nat → El} {a : Nat} :
    ∀ {n : Nat}, a ≤ n → (∀ j, a ≤ j → j < n → f j = (0, 0)) → lastE f n = lastE f a
  | 0, ha, _ => by rw [Nat.le_zero.mp ha]
  | n + 1, ha, h => by
    by_cases han : a = n + 1
    · rw [han]
    · simp only [lastE, h n (by omega) (by omega), ↓reduceIte]
      exact lastE_skip (by omega) fun j h1 h2 => h j h1 (by omega)

theorem firstNZ_hit {f : Nat → El} {t : Nat} (hz : ∀ j < t, f j = (0, 0)) (ht : f t ≠ (0, 0)) :
    ∀ {n : Nat}, t < n → firstNZ f n = t
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    by_cases htn : t = n
    · subst htn
      simp only [firstNZ, lastE_zero hz, ht, ↓reduceIte]
    · have hl : lastE f n ≠ 0 := fun h0 => ht (zero_of_lastE h0 t (by omega))
      simp only [firstNZ, hl, ↓reduceIte]
      exact firstNZ_hit hz ht (by omega)

theorem firstNZ_none {f : Nat → El} : ∀ {n : Nat}, (∀ j < n, f j = (0, 0)) → firstNZ f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    have h0 : lastE f n = 0 := lastE_zero fun j hj => h j (by omega)
    simp only [firstNZ, h0, h n (by omega), ↓reduceIte]

/-! ## `eq_part`'s result over a point in memory -/

/-- Coordinate `k` of the slice at `r`. -/
def ptA (dm : DataMem) (r : BitVec 64) (k : Nat) : El :=
  (word dm (r + BitVec.ofNat 64 (16 * k)), word dm (r + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8))

/-- `eq_part(point, offset, s..e)`'s entry `j`, `point` at `p` of length `n`. -/
def resA (dm : DataMem) (p : BitVec 64) (n o s e : Nat) (j : Nat) : El :=
  if posN o s (midN n s e) e ≤ j ∧ j < posN o s (midN n s e) e + 2 ^ (midN n s e - s) then
    eqT (ptA dm (p + BitVec.ofNat 64 (16 * s))) (midN n s e - s) (j - posN o s (midN n s e) e) else (0, 0)

theorem resT_eq [AllocModel] (d : MachineData) : BasisEq.resT d =
    resA d.dmem (BasisEq.pP d) (BasisEq.nOf d) (BasisEq.offOf d) (BasisEq.sOf d) (BasisEq.eOf d) := rfl

theorem resA_congr {dm dm' : DataMem} {p : BitVec 64} {n o s e : Nat}
    (h : ∀ k < midN n s e - s,
      ptA dm (p + BitVec.ofNat 64 (16 * s)) k = ptA dm' (p + BitVec.ofNat 64 (16 * s)) k) :
    ∀ j, resA dm p n o s e j = resA dm' p n o s e j := by
  intro j
  simp only [resA, FromSums.eqT_congr h]

/-! ## The inputs -/

def clOf (m : MachineData) : BitVec 64 := reg m .rdi
def sOf (m : MachineData) : Nat := (reg m .rsi).toNat
def eOf (m : MachineData) : Nat := (reg m .rdx).toNat
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 o)
/-- `claims` (pointer, length), `&lane_vars`, the output. -/
def cP (m : MachineData) : BitVec 64 := cw m 8
def nC (m : MachineData) : Nat := (cw m 16).toNat
def lvP (m : MachineData) : BitVec 64 := cw m 24
def outP (m : MachineData) : BitVec 64 := cw m 32
def lv (m : MachineData) : Nat := (word m.dmem (lvP m)).toNat
/-- Claim `i`: its `StackClaim`, the point's pointer and length, the offset. -/
def clm (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (cP m + BitVec.ofNat 64 (8 * i))
def ptP (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (clm m i + BitVec.ofNat 64 8)
def plen (m : MachineData) (i : Nat) : Nat := (word m.dmem (clm m i + BitVec.ofNat 64 16)).toNat
def offC (m : MachineData) (i : Nat) : Nat := (word m.dmem (clm m i + BitVec.ofNat 64 24)).toNat
/-- `gamma`'s length `2^(lane_vars - 6)`, its entries, the slice's coordinates `mid - 6`. -/
def G (m : MachineData) : Nat := 2 ^ (lv m - 6)
def gam (m : MachineData) (i : Nat) : Nat → El := resA m.dmem (ptP m i) (plen m i) (offC m i) 6 (lv m)
def kq (m : MachineData) (i : Nat) : Nat := midN (plen m i) 6 (lv m) - 6
/-- Output slot `i`, its capacity and pointer in `d`. -/
def outE (m : MachineData) (i : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (40 * i)
def capS (m : MachineData) (d : DataMem) (i : Nat) : Nat := (word d (outE m i)).toNat
def ptrS (m : MachineData) (d : DataMem) (i : Nat) : BitVec 64 := word d (outE m i + BitVec.ofNat 64 8)

/-- The caller's words in the frame `R 80 m`: the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, reg m .rbx), (40, reg m .r12), (48, reg m .r13), (56, reg m .r14), (64, reg m .r15), (72, reg m .rbp),
    (80, word m.dmem (rspOf m))]

section
variable [XHostV] [AllocModel]

/-- What a run up to claim `b` may change: the outputs `s..b`, the registry, the stack, bytes that were no data. -/
def XT (m : MachineData) (b : Nat) (a : BitVec 64) : Prop :=
  InRange (outE m (sOf m)) (40 * (b - sOf m)) a ∨ InRange base size a ∨ InRange (W 488 m) (stack + 488) a ∨
    m.dmem.get? a = none

/-- A read-only input: data memory, not wrapping, apart from the stack, the outputs and the registry. -/
structure Ro (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  w : Apart a n (W 488 m) (stack + 496)
  o : Apart a n (outE m (sOf m)) (40 * (eOf m - sOf m))
  g : Apart a n base size

/-- The precondition: the stack (`eq_part`'s window up to the return address), aligned as at a call; the range inside
`claims` (the bounds check's trap excluded); `6 ≤ lane_vars < 64`; the outputs, the closure, the claims (apart from
each other), the slices `eq_part` reads and `lanes::x86::mul`'s table (`eq_table_serial` reads it) as `eq_part`
needs them. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 488 m
  al : (rspOf m).toNat % 16 = 8
  se : sOf m ≤ eOf m
  en : eOf m ≤ nC m
  l6 : 6 ≤ lv m
  l63 : lv m < 64
  oMap : Mapped m.dmem (outE m (sOf m)) (40 * (eOf m - sOf m))
  oNw : NoWrap (outE m (sOf m)) (40 * (eOf m - sOf m))
  oW : Apart (outE m (sOf m)) (40 * (eOf m - sOf m)) (W 488 m) (stack + 496)
  oG : Apart (outE m (sOf m)) (40 * (eOf m - sOf m)) base size
  cl : Ro m (clOf m) 40
  cA : Ro m (cP m) (8 * eOf m)
  lvR : Ro m (lvP m) 8
  cs : ∀ i, sOf m ≤ i → i < eOf m → Ro m (clm m i) 32
  cl_lv : Apart (cP m) (8 * eOf m) (lvP m) 8
  cs_c : ∀ i, sOf m ≤ i → i < eOf m → Apart (clm m i) 32 (cP m) (8 * eOf m)
  cs_lv : ∀ i, sOf m ≤ i → i < eOf m → Apart (clm m i) 32 (lvP m) 8
  pt : ∀ i, sOf m ≤ i → i < eOf m → 6 ≤ plen m i → Ro m (ptP m i + BitVec.ofNat 64 96) (16 * kq m i)
  e8 : Apart 8#64 0 base size
  t : Ro m FieldMul.tableAddr 16
  tAl : FieldMul.tableAddr.toNat % 16 = 0
  t0 : word m.dmem FieldMul.tableAddr = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  t1 : word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1

/-- A block of `n` bytes allocated since the entry, live. -/
structure Blk (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  nw : NoWrap p n
  map : Mapped d p n
  rg : Apart p n base size
  fresh : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none
  lv : live d p = some n

/-- Output slot `i`: `ClaimBlocks { gamma: Vec { cap, ptr, len: 2^(lane_vars - 6) }, range }`, the buffer a block of
its capacity holding `gam m i`, the range `firstNZ..lastE` of it. -/
structure Slot (m : MachineData) (d : DataMem) (i : Nat) : Prop where
  cap : G m ≤ capS m d i
  c63 : capS m d i * 16 < 2 ^ 63
  blk : Blk m d (ptrS m d i) (capS m d i * 16)
  len : word d (outE m i + BitVec.ofNat 64 16) = BitVec.ofNat 64 (G m)
  tbl : TblAt d (ptrS m d i) (gam m i) (G m)
  fst : word d (outE m i + BitVec.ofNat 64 24) = BitVec.ofNat 64 (firstNZ (gam m i) (G m))
  lst : word d (outE m i + BitVec.ofNat 64 32) = BitVec.ofNat 64 (lastE (gam m i) (G m))

/-- Slots `s..b` done, their blocks apart. -/
structure Done (m : MachineData) (d : DataMem) (b : Nat) : Prop where
  slot : ∀ i, sOf m ≤ i → i < b → Slot m d i
  ap : ∀ i1 i2, sOf m ≤ i1 → i1 < i2 → i2 < b →
    Apart (ptrS m d i1) (capS m d i1 * 16) (ptrS m d i2) (capS m d i2 * 16)

/-- The postcondition: every slot of the range done; every byte outside `XT` as it was; the registry kept at the
entry's data memory; the callee-saved registers and data memory kept. -/
def Post (m m' : MachineData) : Prop :=
  Done m m'.dmem (eOf m) ∧ SameOutside m.dmem m'.dmem (XT m (eOf m)) ∧
    (∀ a, (m.dmem.get? a).isSome → live m'.dmem a = live m.dmem a) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## Places as numbers -/

theorem geo {m : MachineData} (hpre : Pre m) :
    stack + 488 ≤ (rspOf m).toNat ∧ (W 488 m).toNat = (rspOf m).toNat - (stack + 488) ∧
      (R 80 m).toNat = (rspOf m).toNat - 80 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have hs := hpre.stk
  have hs0 := hs.sp
  have hw := hs.wNw
  unfold NoWrap at hw
  have e1 : (W 488 m).toNat = (rspOf m).toNat - (stack + 488) := toNat_below hs0
  exact ⟨hs0, e1, toNat_below (by omega), by omega⟩

/-- A part of the window, the frame and the return address. -/
theorem win_part {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 488) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped d b n ∧ NoWrap b n := by
  obtain ⟨g0, g1, -, -⟩ := geo hpre
  exact part_ok hpre.stk.wMap hpre.stk.wNw hk (by omega) (by omega)

theorem frame_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (R 80 m) 88 ∧ NoWrap (R 80 m) 88 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  exact win_part hpre hk (by omega) (by omega)

theorem apartRG {m : MachineData} (hpre : Pre m) : Apart (R 80 m) 88 base size := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have wG := hpre.stk.wG
  unfold Apart at wG ⊢
  rw [g2]
  rw [g1] at wG
  omega

/-- A byte of a range inside the window's first `L` bytes is a byte of them. -/
theorem inW_sub {m : MachineData} (hpre : Pre m) {L : Nat} (hL : L ≤ stack + 496) {b a : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 488) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat - (stack + 488) + L)
    (h : InRange b n a) : InRange (W 488 m) L a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by omega), g1]
  omega

/-- The output slots as numbers. -/
theorem outE_nat {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    (outE m i).toNat = (outE m (sOf m)).toNat + 40 * (i - sOf m) := by
  have hn := hpre.oNw
  unfold NoWrap at hn
  have e : outE m i = outE m (sOf m) + BitVec.ofNat 64 (40 * (i - sOf m)) := by
    unfold outE
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  rw [e, toNat_add_ofNat _ _ (by
    have : 40 * (i - sOf m + 1) ≤ 40 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
    omega)]

end

end

end X86.Pilot.NC36Model
