module

public import X86.Pilot.DropCoord

/-!
# `<Vec<(String, Vec<Vec<E>>)> as Drop>::drop`: the model and the contract

The slice drop (pointer in RDI, count in RSI) of 48-byte elements: each element's `String` (capacity at 0, pointer at
8), then its `Vec<Vec<E>>` at 24 (each 24-byte inner vector's buffer, then its own buffer). `blks`: the blocks it
frees, in order; `Good`: each `Vec<Vec<E>>`'s length within its buffer. What both read is the elements and the blocks
(`congr`), so the drop is a `DropCall.Callee` (`d5C`).
-/

namespace X86.Pilot.Drop5

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf)

@[expose] public section

/-- Element `i`. -/
def eAt (p : BitVec 64) (i : Nat) : BitVec 64 := p + BitVec.ofNat 64 (48 * i)
/-- An element's `Vec<Vec<E>>`. -/
def vv (e : BitVec 64) : BitVec 64 := e + BitVec.ofNat 64 24
/-- Its inner vector `j`. -/
def iAt (d : DataMem) (e : BitVec 64) (j : Nat) : BitVec 64 := ptrOf d (vv e) + BitVec.ofNat 64 (24 * j)

theorem same_word {d d' : DataMem} {a : BitVec 64} {n o : Nat} (h : SameB d d' a n) (ho : o + 8 ≤ n) :
    word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) :=
  word_congr (same_off h (w := 8) ho)

theorem same_cap {d d' : DataMem} {s : BitVec 64} {n : Nat} (h : SameB d d' s n) (ho : 8 ≤ n) :
    capOf d' s = capOf d s := by
  have := same_word h (o := 0) ho
  rwa [BitVec.add_zero] at this

theorem same_ptr {d d' : DataMem} {s : BitVec 64} {n : Nat} (h : SameB d d' s n) (ho : 16 ≤ n) :
    ptrOf d' s = ptrOf d s := same_word h (o := 8) ho

theorem same_len {d d' : DataMem} {s : BitVec 64} {n : Nat} (h : SameB d d' s n) (ho : 24 ≤ n) :
    lenOf d' s = lenOf d s := by unfold lenOf; rw [same_word h (o := 16) ho]

section
variable [AllocModel]

/-- The first `J` inner vectors' buffers. -/
def ins (d : DataMem) (e : BitVec 64) (J : Nat) : List (BitVec 64 × Nat) :=
  ((List.range J).map fun j => bufB d (iAt d e j)).flatten

/-- An element's blocks: the string's, the inner vectors', the outer buffer. -/
def eblk (d : DataMem) (e : BitVec 64) : List (BitVec 64 × Nat) :=
  bufB d e ++ (ins d e (lenOf d (vv e)) ++ bufB d (vv e))

/-- The first `I` elements' blocks. -/
def blks (d : DataMem) (p : BitVec 64) (I : Nat) : List (BitVec 64 × Nat) :=
  ((List.range I).map fun i => eblk d (eAt p i)).flatten

def GoodE (d : DataMem) (e : BitVec 64) : Prop :=
  (capOf d (vv e) = 0 → lenOf d (vv e) = 0) ∧ (capOf d (vv e) ≠ 0 → 24 * lenOf d (vv e) ≤ szOf d (ptrOf d (vv e)))

def Good (d : DataMem) (p : BitVec 64) (n : Nat) : Prop := ∀ i < n, GoodE d (eAt p i)

theorem ins_succ (d : DataMem) (e : BitVec 64) (J : Nat) : ins d e (J + 1) = ins d e J ++ bufB d (iAt d e J) := by
  simp only [ins, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem blks_succ (d : DataMem) (p : BitVec 64) (I : Nat) : blks d p (I + 1) = blks d p I ++ eblk d (eAt p I) := by
  simp only [blks, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem mem_ins {d : DataMem} {e : BitVec 64} {j J : Nat} (hj : j < J) {b : BitVec 64 × Nat}
    (hb : b ∈ bufB d (iAt d e j)) : b ∈ ins d e J :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, hb⟩

theorem mem_blks {d : DataMem} {p : BitVec 64} {i I : Nat} (hi : i < I) {b : BitVec 64 × Nat}
    (hb : b ∈ eblk d (eAt p i)) : b ∈ blks d p I :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hb⟩

theorem ins_le (d : DataMem) (e : BitVec 64) {j J : Nat} (h : j ≤ J) : ∃ r, ins d e J = ins d e j ++ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact ⟨[], by rw [Nat.add_zero, List.append_nil]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih (by omega)
    exact ⟨r ++ bufB d (iAt d e (j + k)), by rw [← Nat.add_assoc, ins_succ, hr, List.append_assoc]⟩

theorem blks_le (d : DataMem) (p : BitVec 64) {i I : Nat} (h : i ≤ I) : ∃ r, blks d p I = blks d p i ++ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact ⟨[], by rw [Nat.add_zero, List.append_nil]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih (by omega)
    exact ⟨r ++ eblk d (eAt p (i + k)), by rw [← Nat.add_assoc, blks_succ, hr, List.append_assoc]⟩

theorem bufB_congr {d d' : DataMem} {s : BitVec 64} (hc : capOf d' s = capOf d s) (hp : ptrOf d' s = ptrOf d s)
    (hl : capOf d s ≠ 0 → live d' (ptrOf d s) = live d (ptrOf d s)) : bufB d' s = bufB d s := by
  unfold bufB
  rw [hc, hp]
  by_cases h0 : capOf d s = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte, szOf, hl h0]

/-- **What an element's facts and blocks read**: the element and its blocks' bytes and registry entries. -/
theorem congrE {d d' : DataMem} {e : BitVec 64} (hg : GoodE d e) (hs : SameB d d' e 48)
    (hb : ∀ b ∈ eblk d e, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1) : GoodE d' e ∧ eblk d' e = eblk d e := by
  have hsv : SameB d d' (vv e) 24 := same_off hs (o := 24) (by omega)
  have hcv := same_cap hsv (by omega)
  have hpv := same_ptr hsv (by omega)
  have hlv := same_len hsv (by omega)
  have hbv : capOf d (vv e) ≠ 0 → SameB d d' (ptrOf d (vv e)) (szOf d (ptrOf d (vv e))) ∧
      live d' (ptrOf d (vv e)) = live d (ptrOf d (vv e)) := fun h0 =>
    hb _ (List.mem_append_right _ (List.mem_append_right _ (mem_buf h0)))
  have hszv : capOf d (vv e) ≠ 0 → szOf d' (ptrOf d (vv e)) = szOf d (ptrOf d (vv e)) := fun h0 => by
    unfold szOf; rw [(hbv h0).2]
  have hia : ∀ j, iAt d' e j = iAt d e j := fun j => by unfold iAt; rw [hpv]
  have hin : ∀ j < lenOf d (vv e), bufB d' (iAt d e j) = bufB d (iAt d e j) := by
    intro j hj
    have h0 : capOf d (vv e) ≠ 0 := fun h => by rw [hg.1 h] at hj; omega
    have h1 := hg.2 h0
    have hsi : SameB d d' (iAt d e j) 24 := same_off (hbv h0).1 (by omega)
    exact bufB_congr (same_cap hsi (by omega)) (same_ptr hsi (by omega)) fun hc =>
      (hb _ (List.mem_append_right _ (List.mem_append_left _ (mem_ins hj (mem_buf hc))))).2
  have hins : ins d' e (lenOf d (vv e)) = ins d e (lenOf d (vv e)) := by
    unfold ins
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [hia]
    exact hin j (List.mem_range.mp hj)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rw [hlv]; exact hg.1 (hcv ▸ h)
  · rw [hcv] at h; rw [hlv, hpv, hszv h]; exact hg.2 h
  · unfold eblk
    rw [hlv, hins, bufB_congr (same_cap hs (by omega)) (same_ptr hs (by omega)) fun h0 =>
      (hb _ (List.mem_append_left _ (mem_buf h0))).2, bufB_congr hcv hpv fun h0 => (hbv h0).2]

theorem congr {d d' : DataMem} {p : BitVec 64} {n : Nat} (hg : Good d p n) (hs : SameB d d' p (48 * n))
    (hb : ∀ b ∈ blks d p n, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1) :
    Good d' p n ∧ blks d' p n = blks d p n := by
  have hE : ∀ i < n, GoodE d' (eAt p i) ∧ eblk d' (eAt p i) = eblk d (eAt p i) := fun i hi =>
    congrE (hg i hi) (same_off hs (o := 48 * i) (by omega)) fun b hb' => hb b (mem_blks hi hb')
  refine ⟨fun i hi => (hE i hi).1, ?_⟩
  unfold blks
  congr 1
  exact List.map_congr_left fun i hi => (hE i (List.mem_range.mp hi)).2

/-! ## The contract -/

/-- The stack: seven pushes and `free`'s return address, `free`'s below. -/
def K : Nat := stack + 64

def pM (m : MachineData) : BitVec 64 := reg m .rdi
def nM (m : MachineData) : Nat := (reg m .rsi).toNat
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 K
def blkM (m : MachineData) : List (BitVec 64 × Nat) := blks m.dmem (pM m) (nM m)

/-- A block the slice owns: nonnull, live, data memory, apart from the registry, the stack and the elements. -/
def OwnB (m : MachineData) (b : BitVec 64 × Nat) : Prop :=
  b.1 ≠ 0 ∧ live m.dmem b.1 = some b.2 ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size ∧
    Apart b.1 b.2 (W m) (K + 8) ∧ Apart b.1 b.2 (pM m) (48 * nM m)

/-- The precondition: the elements and the stack data memory, not wrapping, apart from each other and the registry;
DF clear; each `Vec<Vec<E>>` within its buffer; the blocks owned, distinct and apart. -/
structure Pre (m : MachineData) : Prop where
  sp : K ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W m) (K + 8)
  wNw : NoWrap (W m) (K + 8)
  wG : Apart (W m) (K + 8) base size
  tMap : Mapped m.dmem (pM m) (48 * nM m)
  tNw : NoWrap (pM m) (48 * nM m)
  tW : Apart (pM m) (48 * nM m) (W m) (K + 8)
  tG : Apart (pM m) (48 * nM m) base size
  df : m.df = false
  good : Good m.dmem (pM m) (nM m)
  own : ∀ b ∈ blkM m, OwnB m b
  dist : (blkM m).Pairwise fun b b' => b.1 ≠ b'.1 ∧ Apart b.1 b.2 b'.1 b'.2

/-- The postcondition: every block freed, the stack the only other change, the callee-saved registers kept. -/
def Post : MachineData → MachineData → Prop := CPost K blkM

/-- What the precondition reads. -/
def foot (m : MachineData) : List (BitVec 64 × Nat) := (pM m, 48 * nM m) :: blkM m

theorem stable {d d' : MachineData} (hq : Pre d) (hr : rspOf d' = rspOf d)
    (ha : ∀ r ∈ [Reg64.rdi, Reg64.rsi], reg d' r = reg d r) (hdf : d'.df = d.df)
    (hf : ∀ x ∈ foot d, ∀ i < x.2, d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ blkM d, live d'.dmem b.1 = live d.dmem b.1)
    (hw : Mapped d'.dmem (rspOf d - BitVec.ofNat 64 K) (K + 8)) :
    Pre d' ∧ blkM d' = blkM d ∧ foot d' = foot d := by
  have hp : pM d' = pM d := ha .rdi (by simp)
  have hn : nM d' = nM d := by unfold nM; rw [ha .rsi (by simp)]
  have hS : SameB d.dmem d'.dmem (pM d) (48 * nM d) := hf _ (List.mem_cons_self ..)
  have hB : ∀ b ∈ blkM d, SameB d.dmem d'.dmem b.1 b.2 := fun b hb => hf b (List.mem_cons_of_mem _ hb)
  obtain ⟨hg, hbl⟩ := congr hq.good hS fun b hb => ⟨hB b hb, hl b hb⟩
  have hbl' : blkM d' = blkM d := by unfold blkM; rw [hp, hn]; exact hbl
  have hW : W d' = W d := by unfold W; rw [hr]
  refine ⟨⟨hr ▸ hq.sp, hW ▸ hw, hW ▸ hq.wNw, hW ▸ hq.wG, fun i hi => ?_, hp ▸ hn ▸ hq.tNw, hp ▸ hn ▸ hW ▸ hq.tW,
    hp ▸ hn ▸ hq.tG, hdf.trans hq.df, hp ▸ hn ▸ hg, fun b hb => ?_, hbl' ▸ hq.dist⟩, hbl',
    by unfold foot; rw [hp, hn, hbl']⟩
  · rw [hn] at hi; rw [hp, hS i hi]; exact hq.tMap i hi
  · rw [hbl'] at hb
    obtain ⟨h0, hlv, hm, hnw, hg', hwb, hsb⟩ := hq.own b hb
    exact ⟨h0, (hl b hb).trans hlv, fun i hi => by rw [hB b hb i hi]; exact hm i hi, hnw, hg', hW ▸ hwb,
      hp ▸ hn ▸ hsb⟩

/-- **`<Vec<(String, Vec<Vec<E>>)> as Drop>::drop` as a callee.** -/
def d5C : Callee where
  K := K
  args := [.rdi, .rsi]
  Q := Pre
  blk := blkM
  foot := foot
  stable := fun hq hr ha hdf hf hl hw => stable hq hr ha hdf hf hl hw

end

end

end X86.Pilot.Drop5
