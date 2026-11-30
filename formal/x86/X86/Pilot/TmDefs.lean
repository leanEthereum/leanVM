module

public import X86.Pilot.MsoDefs
public import X86.Pilot.TmWalks
public import X86.Cfg.Tac2

/-!
# `[&[Block]; 3]::map(layout)`: the contract and the points between calls

`blocks.map(layout)` (`crates/stable_prover/lean_vm_core/src/leaf.rs`), into `out` (RDI): for each of the three
slices (`&[Block]` at RSI, pointer then length), the blocks' `kappa` (at 64 in an 80-byte `Block`) collected into a
temporary `Vec<usize>`, `stack_offsets` of it (`Mso`), the temporary freed, the `Layout { offsets, mu }` kept (as
`offsets`' capacity, pointer, length, then `mu`). The frame: region 0's base `B` is the callees' RSP; the slices'
layouts at `B + 64 + 32 t`, `stack_offsets`' output at `B + 32`, the temporary's capacity at `B + 24`.
-/

namespace X86.Pilot.TryMap

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.Mso
open X86.Pilot.TmWalks (K)

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def arrOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- Slice `t`'s pointer and length. -/
def bpT (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (arrOf m + BitVec.ofNat 64 (16 * t))
def nW (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (arrOf m + BitVec.ofNat 64 (16 * t + 8))
def nT (m : MachineData) (t : Nat) : Nat := (nW m t).toNat
/-- Block `j`'s `kappa` in slice `t`. -/
def kap (m : MachineData) (t j : Nat) : BitVec 64 := word m.dmem (bpT m t + BitVec.ofNat 64 (80 * j + 64))
/-- `stack_offsets` of slice `t`'s kappas. -/
def soT (m : MachineData) (t : Nat) : OSt := stackOffsets (kap m t) (nT m t)

/-! ## Bytes that were not data memory -/

theorem inR_ex {p x : BitVec 64} {n : Nat} (h : InRange p n x) : ∃ j < n, x = p + BitVec.ofNat 64 j :=
  ⟨(x - p).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem freshApart {d : DataMem} {p a : BitVec 64} {n k : Nat} (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hp : NoWrap p n) (hm : Mapped d a k) (hn : 0 < n) (hk : 0 < k) : Apart p n a k := by
  have hno : ∀ i < k, ¬InRange p n (a + BitVec.ofNat 64 i) := fun i hi h => by
    obtain ⟨j, hj, e⟩ := inR_ex h
    have := hm i hi
    rw [e, hf j hj] at this
    exact absurd this (by decide)
  unfold NoWrap at hp
  unfold Apart
  by_cases h1 : p.toNat + n ≤ a.toNat
  · exact .inl h1
  by_cases h2 : a.toNat + k ≤ p.toNat
  · exact .inr h2
  exfalso
  by_cases hab : p.toNat ≤ a.toNat
  · have := hno 0 hk
    rw [inRange_iff hp, toNat_add_ofNat _ _ (by omega)] at this
    omega
  · have := hno (p.toNat - a.toNat) (by omega)
    rw [inRange_iff hp, toNat_add_ofNat _ _ (by omega)] at this
    omega

theorem noneOfKept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hq : d.get? q with
  | none => rfl
  | some x =>
    have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

/-! ## `stack_offsets` reads only the first `n` sizes -/

theorem maxTo_congr {s s' : Nat → BitVec 64} : ∀ {j : Nat}, (∀ i < j, s i = s' i) → maxTo s j = maxTo s' j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [maxTo]
    rw [maxTo_congr (j := j) fun i hi => h i (by omega), h j (by omega)]

theorem pass_congr {s s' : Nat → BitVec 64} {lv : BitVec 64} {a : OSt} :
    ∀ {j : Nat}, (∀ i < j, s i = s' i) → pass s lv a j = pass s' lv a j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [pass, stepJ]
    rw [pass_congr (j := j) fun i hi => h i (by omega), h j (by omega)]

theorem levels_congr {s s' : Nat → BitVec 64} {n mx : Nat} (h : ∀ i < n, s i = s' i) :
    ∀ kk, levels s n mx kk = levels s' n mx kk
  | 0 => rfl
  | kk + 1 => by
    simp only [levels]
    rw [levels_congr h kk, pass_congr h]

theorem stackOffsets_congr {s s' : Nat → BitVec 64} {n : Nat} (h : ∀ i < n, s i = s' i) :
    stackOffsets s n = stackOffsets s' n := by
  unfold stackOffsets mxN
  rw [maxTo_congr h, levels_congr h]

section
variable [AllocModel]

/-- Region 0's base (the callees' RSP), and the window: the callees' stack, the frame and the return address. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 208
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 376)

/-- The caller's words: `out`, the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, outOf m), (160, reg m .rbx), (168, reg m .r12), (176, reg m .r13), (184, reg m .r14), (192, reg m .r15),
    (200, reg m .rbp), (208, word m.dmem (rspOf m))]

/-- The precondition: the window, `out`'s 96 bytes, the slices and their blocks data memory, not wrapping, apart
from the window and the registry; the stack aligned and DF clear, as at a call; each slice's `8 n` at most
`isize::MAX - 7` (a slice of `usize`s that size exists). -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 376 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) (stack + 384)
  wNw : NoWrap (W m) (stack + 384)
  wG : Apart (W m) (stack + 384) base size
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 96
  oNw : NoWrap (outOf m) 96
  oW : Apart (outOf m) 96 (W m) (stack + 384)
  oG : Apart (outOf m) 96 base size
  aMap : Mapped m.dmem (arrOf m) 48
  aNw : NoWrap (arrOf m) 48
  aW : Apart (arrOf m) 48 (W m) (stack + 384)
  aG : Apart (arrOf m) 48 base size
  n8 : ∀ t < 3, 8 * nT m t ≤ K
  bMap : ∀ t < 3, Mapped m.dmem (bpT m t) (80 * nT m t)
  bNw : ∀ t < 3, NoWrap (bpT m t) (80 * nT m t)
  bW : ∀ t < 3, nT m t ≠ 0 → Apart (bpT m t) (80 * nT m t) (W m) (stack + 384)
  bG : ∀ t < 3, nT m t ≠ 0 → Apart (bpT m t) (80 * nT m t) base size

/-- Slice `t`'s offsets at `p`: the dangling 8 for an empty slice, else a block new since the entry, data memory,
aligned, apart from the registry; its words `stack_offsets`' offsets. -/
def BlkOk (m : MachineData) (d : DataMem) (t : Nat) (p : BitVec 64) : Prop :=
  (nT m t = 0 → p = BitVec.ofNat 64 8) ∧
    (nT m t ≠ 0 → p ≠ 0 ∧ p.toNat % 8 = 0 ∧ NoWrap p (8 * nT m t) ∧ Mapped d p (8 * nT m t) ∧
      Apart p (8 * nT m t) base size ∧ ∀ i < 8 * nT m t, m.dmem.get? (p + BitVec.ofNat 64 i) = none) ∧
    ∀ j < nT m t, word d (p + BitVec.ofNat 64 (8 * j)) = (soT m t).offs j

/-- Slice `t`'s `Layout` at `a`: `offsets` (capacity and length `n`, its pointer), then `mu`. -/
def LayAt (m : MachineData) (d : DataMem) (a : BitVec 64) (t : Nat) : Prop :=
  word d a = nW m t ∧ word d (a + BitVec.ofNat 64 16) = nW m t ∧
    word d (a + BitVec.ofNat 64 24) = log2Ceil (soT m t).tot ∧ BlkOk m d t (word d (a + BitVec.ofNat 64 8))

/-- The postcondition: `out` the three layouts; every byte outside `out`, the window below the return address, the
registry and the bytes that were not data memory as at the entry; the callee-saved registers and data memory kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ t < 3, LayAt m m'.dmem (outOf m + BitVec.ofNat 64 (32 * t)) t) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 96 q ∨ InRange (W m) (stack + 376) q ∨
      InRange base size q ∨ m.dmem.get? q = none) ∧ Saved m m'

/-- What may change before the return. -/
def Xf (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (W m) (stack + 376) q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- **What every point of turn `i` keeps**: the caller's words, every byte outside `Xf`, the earlier layouts. -/
structure Inv (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  cf : CallFrame m (B m) (ws m) d
  fr : SameOutside m.dmem d.dmem (Xf m)
  lay : ∀ t < i, LayAt m d.dmem (B m + BitVec.ofNat 64 (64 + 32 * t)) t

/-- What the precondition gives as numbers. -/
structure Geo (m : MachineData) : Prop where
  hB : (B m).toNat = (rspOf m).toNat - 208
  hW : (W m).toNat = (rspOf m).toNat - (stack + 376)
  h0 : stack + 376 ≤ (rspOf m).toNat
  w0 : (W m).toNat + (stack + 384) ≤ 2 ^ 64
  wG : (W m).toNat + (stack + 384) ≤ base.toNat ∨ base.toNat + size ≤ (W m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64
  o0 : (outOf m).toNat + 96 ≤ 2 ^ 64
  oW : (outOf m).toNat + 96 ≤ (W m).toNat ∨ (W m).toNat + (stack + 384) ≤ (outOf m).toNat
  oG : (outOf m).toNat + 96 ≤ base.toNat ∨ base.toNat + size ≤ (outOf m).toNat
  a0 : (arrOf m).toNat + 48 ≤ 2 ^ 64
  aW : (arrOf m).toNat + 48 ≤ (W m).toNat ∨ (W m).toNat + (stack + 384) ≤ (arrOf m).toNat
  aG : (arrOf m).toNat + 48 ≤ base.toNat ∨ base.toNat + size ≤ (arrOf m).toNat

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have h0 := hpre.sp
  have w0 := hpre.wNw
  have wG := hpre.wG
  have o0 := hpre.oNw
  have oW := hpre.oW
  have oG := hpre.oG
  have a0 := hpre.aNw
  have aW := hpre.aW
  have aG := hpre.aG
  unfold NoWrap at w0 o0 a0
  unfold Apart at wG oW oG aW aG
  have hW : (W m).toNat = (rspOf m).toNat - (stack + 376) := toNat_below h0
  have hB : (B m).toNat = (rspOf m).toNat - 208 := toNat_below (by omega_only [h0])
  exact ⟨hB, hW, h0, w0, wG, base_nw, o0, oW, oG, a0, aW, aG⟩

/-- The frame within the window. -/
theorem frame_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 216 ∧ NoWrap (B m) 216 := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -⟩ := geo hpre
  exact part_ok hpre.wMap hpre.wNw hk (by omega_only [hB, hW, h0]) (by omega_only [hB, hW, h0])

/-- A byte of the window, as numbers. -/
theorem inW {m : MachineData} (hpre : Pre m) {q : BitVec 64} {n : Nat} (hn : n ≤ stack + 384) :
    InRange (W m) n q ↔ (W m).toNat ≤ q.toNat ∧ q.toNat < (W m).toNat + n := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  exact inRange_iff (by omega)

/-- A byte data memory at the entry, outside the window and the registry, is not in `Xf`. -/
theorem not_xf {m : MachineData} {q : BitVec 64} (hq : (m.dmem.get? q).isSome)
    (hW : ¬InRange (W m) (stack + 376) q) (hG : ¬InRange base size q) : ¬Xf m q := by
  rintro (h | h | h)
  · exact hW h
  · exact hG h
  · rw [h] at hq; exact absurd hq (by decide)

/-- A new block's byte is outside the window (data memory at the entry). -/
theorem fresh_notW {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : m.dmem.get? q = none) {n : Nat}
    (hn : n ≤ stack + 384) : ¬InRange (W m) n q := fun h => by
  obtain ⟨j, hj, rfl⟩ : ∃ j < n, q = W m + BitVec.ofNat 64 j := ⟨(q - W m).toNat, h, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  have := hpre.wMap j (by omega)
  rw [hq] at this
  exact absurd this (by decide)

/-- **A layout kept** through a change outside its words that touches only the window, the registry and bytes that
were not data memory. -/
theorem LayAt.keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {a : BitVec 64} {t : Nat}
    (h : LayAt m d a t) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hA : ∀ j < 32, ¬X (a + BitVec.ofNat 64 j))
    (hX : ∀ q, X q → InRange (W m) (stack + 384) q ∨ InRange base size q ∨ d.get? q = none)
    (hk : Kept d d') : LayAt m d' a t := by
  obtain ⟨h0, h16, h24, hz, hnz, hw⟩ := h
  have wd : ∀ o, o + 8 ≤ 32 → word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun i hi => by rw [← add_ofNat_add]; exact hA _ (by omega)
  have hp : word d' (a + BitVec.ofNat 64 8) = word d (a + BitVec.ofNat 64 8) := wd 8 (by decide)
  have h0' : word d' a = word d a := by
    have := wd 0 (by decide)
    rwa [BitVec.add_zero] at this
  refine ⟨h0'.trans h0, (wd 16 (by decide)).trans h16, (wd 24 (by decide)).trans h24, ?_⟩
  rw [hp]
  generalize word d (a + BitVec.ofNat 64 8) = p at hz hnz hw ⊢
  by_cases hn : nT m t = 0
  · exact ⟨hz, fun h => absurd hn h, fun j hj => absurd hj (by omega)⟩
  · obtain ⟨p0, p8, pN, pM, pG, pF⟩ := hnz hn
    have hin : ∀ i < 8 * nT m t, ¬X (p + BitVec.ofNat 64 i) := fun i hi hx => by
      rcases hX _ hx with h | h | h
      · exact fresh_notW hpre (pF i hi) (Nat.le_refl _) h
      · exact (show Apart base size p (8 * nT m t) from pG.elim Or.inr Or.inl).notIn0 base_nw pN
          (Nat.le_refl _) hi h
      · have := pM i hi
        rw [h] at this
        exact absurd this (by decide)
    refine ⟨hz, fun _ => ⟨p0, p8, pN, pM.of_kept hk, pG, pF⟩, fun j hj => ?_⟩
    rw [hf.word fun i hi => by rw [← add_ofNat_add]; exact hin _ (by omega)]
    exact hw j hj

end

end

end X86.Pilot.TryMap
