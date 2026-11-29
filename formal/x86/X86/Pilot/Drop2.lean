module

public import X86.Pilot.Drop5

/-!
# `<Vec<Result<(F128, Hints), AggregateError>> as Drop>::drop`: the model and the contract

The slice drop (pointer in RDI, count in RSI) of 48-byte elements. An element whose word at 0 is `2 ^ 64 - 1` (the
niche, no capacity takes it) owns nothing; another owns a `String` (capacity at 0, pointer at 8) and a
`Vec<(String, Vec<Vec<E>>)>` at 24, dropped by `Drop5` then its buffer freed. `blks`: the blocks freed, in order;
`Good`: each inner vector within its buffer, its elements `Drop5.Good`. The precondition also places each inner
slice apart from the stack and the registry (a capacity-zero vector's dangling pointer included). The drop is a
`DropCall.Callee` (`d2C`).
-/

namespace X86.Pilot.Drop2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf)
open X86.Pilot.Drop5 (eAt vv same_word same_cap same_ptr same_len bufB_congr pM nM)

@[expose] public section

/-- The niche. -/
def NV : BitVec 64 := BitVec.ofNat 64 18446744073709551615

section
variable [AllocModel]

/-- An element's blocks: none for the niche, else the string's, the inner slice's, the inner buffer. -/
def eblk (d : DataMem) (e : BitVec 64) : List (BitVec 64 × Nat) :=
  if word d e = NV then [] else
    bufB d e ++ (Drop5.blks d (ptrOf d (vv e)) (lenOf d (vv e)) ++ bufB d (vv e))

def blks (d : DataMem) (p : BitVec 64) (I : Nat) : List (BitVec 64 × Nat) :=
  ((List.range I).map fun i => eblk d (eAt p i)).flatten

def GoodE (d : DataMem) (e : BitVec 64) : Prop :=
  word d e ≠ NV → (capOf d (vv e) = 0 → lenOf d (vv e) = 0) ∧
    (capOf d (vv e) ≠ 0 → 48 * lenOf d (vv e) ≤ szOf d (ptrOf d (vv e))) ∧
    Drop5.Good d (ptrOf d (vv e)) (lenOf d (vv e))

def Good (d : DataMem) (p : BitVec 64) (n : Nat) : Prop := ∀ i < n, GoodE d (eAt p i)

theorem blks_succ (d : DataMem) (p : BitVec 64) (I : Nat) : blks d p (I + 1) = blks d p I ++ eblk d (eAt p I) := by
  simp only [blks, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem mem_blks {d : DataMem} {p : BitVec 64} {i I : Nat} (hi : i < I) {b : BitVec 64 × Nat}
    (hb : b ∈ eblk d (eAt p i)) : b ∈ blks d p I :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hb⟩

theorem blks_le (d : DataMem) (p : BitVec 64) {i I : Nat} (h : i ≤ I) : ∃ r, blks d p I = blks d p i ++ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact ⟨[], by rw [Nat.add_zero, List.append_nil]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih (by omega)
    exact ⟨r ++ eblk d (eAt p (i + k)), by rw [← Nat.add_assoc, blks_succ, hr, List.append_assoc]⟩

theorem congrE {d d' : DataMem} {e : BitVec 64} (hg : GoodE d e) (hs : SameB d d' e 48)
    (hb : ∀ b ∈ eblk d e, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1) : GoodE d' e ∧ eblk d' e = eblk d e := by
  have hw : word d' e = word d e := by have := same_word hs (o := 0) (by omega); rwa [BitVec.add_zero] at this
  by_cases hn : word d e = NV
  · refine ⟨fun h => absurd (hw ▸ hn) h, ?_⟩
    unfold eblk; rw [hw]; simp only [hn, ↓reduceIte]
  have hb' : ∀ b ∈ bufB d e ++ (Drop5.blks d (ptrOf d (vv e)) (lenOf d (vv e)) ++ bufB d (vv e)),
      SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1 := fun b h =>
    hb b (by unfold eblk; simp only [hn, ↓reduceIte]; exact h)
  obtain ⟨g0, g1, g2⟩ := hg hn
  have hsv : SameB d d' (vv e) 24 := same_off hs (o := 24) (by omega)
  have hcv := same_cap hsv (by omega)
  have hpv := same_ptr hsv (by omega)
  have hlv := same_len hsv (by omega)
  have hbv : capOf d (vv e) ≠ 0 → SameB d d' (ptrOf d (vv e)) (szOf d (ptrOf d (vv e))) ∧
      live d' (ptrOf d (vv e)) = live d (ptrOf d (vv e)) := fun h0 =>
    hb' _ (List.mem_append_right _ (List.mem_append_right _ (mem_buf h0)))
  have hszv : capOf d (vv e) ≠ 0 → szOf d' (ptrOf d (vv e)) = szOf d (ptrOf d (vv e)) := fun h0 => by
    unfold szOf; rw [(hbv h0).2]
  have hin : SameB d d' (ptrOf d (vv e)) (48 * lenOf d (vv e)) := by
    by_cases h0 : capOf d (vv e) = 0
    · rw [g0 h0]; exact fun i hi => absurd hi (by omega)
    · exact fun i hi => (hbv h0).1 i (by have := g1 h0; omega)
  obtain ⟨hg5, hbl5⟩ := Drop5.congr g2 hin fun b h =>
    hb' b (List.mem_append_right _ (List.mem_append_left _ h))
  refine ⟨fun _ => ⟨fun h => ?_, fun h => ?_, ?_⟩, ?_⟩
  · rw [hlv]; exact g0 (hcv ▸ h)
  · rw [hcv] at h; rw [hlv, hpv, hszv h]; exact g1 h
  · rw [hlv, hpv]; exact hg5
  · unfold eblk
    rw [hw]
    simp only [hn, ↓reduceIte]
    rw [hlv, hpv, hbl5, bufB_congr (same_cap hs (by omega)) (same_ptr hs (by omega)) fun h0 =>
      (hb' _ (List.mem_append_left _ (mem_buf h0))).2, bufB_congr hcv hpv fun h0 => (hbv h0).2]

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

/-- The stack: three pushes and a call's return address, `Drop5`'s below. -/
def K : Nat := stack + 96

def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 K
def blkM (m : MachineData) : List (BitVec 64 × Nat) := blks m.dmem (pM m) (nM m)
/-- Element `i`'s inner slice: pointer and count. -/
def ip (m : MachineData) (i : Nat) : BitVec 64 := ptrOf m.dmem (vv (eAt (pM m) i))
def il (m : MachineData) (i : Nat) : Nat := lenOf m.dmem (vv (eAt (pM m) i))

def OwnB (m : MachineData) (b : BitVec 64 × Nat) : Prop :=
  b.1 ≠ 0 ∧ live m.dmem b.1 = some b.2 ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size ∧
    Apart b.1 b.2 (W m) (K + 8) ∧ Apart b.1 b.2 (pM m) (48 * nM m)

/-- The precondition: `Drop5`'s, each element's inner slice apart from the stack and the registry. -/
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
  sub : ∀ i < nM m, word m.dmem (eAt (pM m) i) ≠ NV →
    NoWrap (ip m i) (48 * il m i) ∧ Apart (ip m i) (48 * il m i) (W m) (K + 8) ∧ Apart (ip m i) (48 * il m i) base size
  own : ∀ b ∈ blkM m, OwnB m b
  dist : (blkM m).Pairwise fun b b' => b.1 ≠ b'.1 ∧ Apart b.1 b.2 b'.1 b'.2

def Post : MachineData → MachineData → Prop := CPost K blkM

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
  have hes : ∀ i < nM d, SameB d.dmem d'.dmem (eAt (pM d) i) 48 := fun i hi => same_off hS (o := 48 * i) (by omega)
  have hip : ∀ i < nM d, ip d' i = ip d i ∧ il d' i = il d i := fun i hi => by
    have hsv : SameB d.dmem d'.dmem (vv (eAt (pM d) i)) 24 := same_off (hes i hi) (o := 24) (by omega)
    unfold ip il; rw [hp]; exact ⟨same_ptr hsv (by omega), same_len hsv (by omega)⟩
  refine ⟨⟨hr ▸ hq.sp, hW ▸ hw, hW ▸ hq.wNw, hW ▸ hq.wG, fun i hi => ?_, hp ▸ hn ▸ hq.tNw, hp ▸ hn ▸ hW ▸ hq.tW,
    hp ▸ hn ▸ hq.tG, hdf.trans hq.df, hp ▸ hn ▸ hg, fun i hi hni => ?_, fun b hb => ?_, hbl' ▸ hq.dist⟩, hbl',
    by unfold foot; rw [hp, hn, hbl']⟩
  · rw [hn] at hi; rw [hp, hS i hi]; exact hq.tMap i hi
  · rw [hn] at hi
    have hw0 : word d'.dmem (eAt (pM d') i) = word d.dmem (eAt (pM d) i) := by
      rw [hp]; have := same_word (hes i hi) (o := 0) (by omega); rwa [BitVec.add_zero] at this
    rw [hw0] at hni
    rw [(hip i hi).1, (hip i hi).2, hW]
    exact hq.sub i hi hni
  · rw [hbl'] at hb
    obtain ⟨h0, hlv, hm, hnw, hg', hwb, hsb⟩ := hq.own b hb
    exact ⟨h0, (hl b hb).trans hlv, fun i hi => by rw [hB b hb i hi]; exact hm i hi, hnw, hg', hW ▸ hwb,
      hp ▸ hn ▸ hsb⟩

/-- **The slice drop as a callee.** -/
def d2C : Callee where
  K := K
  args := [.rdi, .rsi]
  Q := Pre
  blk := blkM
  foot := foot
  stable := fun hq hr ha hdf hf hl hw => stable hq hr ha hdf hf hl hw

end

end

end X86.Pilot.Drop2
