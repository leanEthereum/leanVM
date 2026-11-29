module

public import X86.Pilot.DropCall

/-!
# The drop glue of `Vec<Coord>`: the model

`leaf::Coord` is 32 bytes, its tag the `u32` at 0; a tag of 6 or more (`Coord::Sum`) owns a `Vec<Coord>` at 8. The
drop glue of `Vec<Coord>` at `s` drops each `Sum` element's vector (calling itself), then frees its buffer. `blk n`:
the blocks it frees, depth first, with fuel `n`; `Good n`: the vectors' invariants down to depth `n` (none at `0`).
The precondition `Pre n` owns every block of `blk n`; the stack `K n` grows by 48 bytes a level. What `Good` and `blk`
read is `self` and the blocks (`congr`), so the drop glue is a `DropCall.Callee` (`coordC n`).
-/

namespace X86.Pilot.DropCoord

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall

@[expose] public section

def capOf (d : DataMem) (s : BitVec 64) : BitVec 64 := word d s
def ptrOf (d : DataMem) (s : BitVec 64) : BitVec 64 := word d (s + BitVec.ofNat 64 8)
def lenOf (d : DataMem) (s : BitVec 64) : Nat := (word d (s + BitVec.ofNat 64 16)).toNat
def elemOf (d : DataMem) (s : BitVec 64) (i : Nat) : BitVec 64 := ptrOf d s + BitVec.ofNat 64 (32 * i)
/-- The element at `e` owns nothing: its tag below 6. -/
def small (d : DataMem) (e : BitVec 64) : Bool := CmpOp.apply .ult .W32 (wordN d e 4) (BitVec.ofNat 64 6)
/-- The vector of a `Sum` element. -/
def kidOf (e : BitVec 64) : BitVec 64 := e + BitVec.ofNat 64 8

/-- `d'` agrees with `d` on `n` bytes from `a`. -/
def SameB (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

theorem same_off {d d' : DataMem} {a : BitVec 64} {n o w : Nat} (h : SameB d d' a n) (hw : o + w ≤ n) :
    SameB d d' (a + BitVec.ofNat 64 o) w := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)

section
variable [AllocModel]

def szOf (d : DataMem) (p : BitVec 64) : Nat := (live d p).getD 0

def bufB (d : DataMem) (s : BitVec 64) : List (BitVec 64 × Nat) :=
  if capOf d s = 0 then [] else [(ptrOf d s, szOf d (ptrOf d s))]

def blk : Nat → DataMem → BitVec 64 → List (BitVec 64 × Nat)
  | 0, _, _ => []
  | n + 1, d, s => ((List.range (lenOf d s)).map fun i =>
      if small d (elemOf d s i) then [] else blk n d (kidOf (elemOf d s i))).flatten ++ bufB d s

/-- Element `i`'s blocks. -/
def kid (n : Nat) (d : DataMem) (s : BitVec 64) (i : Nat) : List (BitVec 64 × Nat) :=
  if small d (elemOf d s i) then [] else blk n d (kidOf (elemOf d s i))

/-- The first `j` elements' blocks. -/
def kids (n : Nat) (d : DataMem) (s : BitVec 64) (j : Nat) : List (BitVec 64 × Nat) :=
  ((List.range j).map (kid n d s)).flatten

theorem blk_succ (n : Nat) (d : DataMem) (s : BitVec 64) : blk (n + 1) d s = kids n d s (lenOf d s) ++ bufB d s :=
  rfl

theorem kids_succ (n : Nat) (d : DataMem) (s : BitVec 64) (j : Nat) :
    kids n d s (j + 1) = kids n d s j ++ kid n d s j := by
  simp only [kids, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem kids_le (n : Nat) (d : DataMem) (s : BitVec 64) {j j' : Nat} (h : j ≤ j') :
    ∃ r, kids n d s j' = kids n d s j ++ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact ⟨[], by rw [Nat.add_zero, List.append_nil]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih (by omega)
    exact ⟨r ++ kid n d s (j + k), by rw [← Nat.add_assoc, kids_succ, hr, List.append_assoc]⟩

theorem mem_kid {n : Nat} {d : DataMem} {s : BitVec 64} {i : Nat} (hs : small d (elemOf d s i) = false)
    {b : BitVec 64 × Nat} (hb : b ∈ blk n d (kidOf (elemOf d s i))) : b ∈ kid n d s i := by
  unfold kid; rw [hs]; exact hb

theorem kid_small {n : Nat} {d : DataMem} {s : BitVec 64} {i : Nat} (hs : small d (elemOf d s i) = true) :
    kid n d s i = [] := by
  unfold kid; rw [hs]; rfl

theorem kid_big {n : Nat} {d : DataMem} {s : BitVec 64} {i : Nat} (hs : small d (elemOf d s i) = false) :
    kid n d s i = blk n d (kidOf (elemOf d s i)) := by
  unfold kid; rw [hs]; rfl

theorem mem_kids {n : Nat} {d : DataMem} {s : BitVec 64} {i j : Nat} (hi : i < j) {b : BitVec 64 × Nat}
    (hb : b ∈ kid n d s i) : b ∈ kids n d s j :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hb⟩

theorem mem_buf {d : DataMem} {s : BitVec 64} (hc : capOf d s ≠ 0) :
    (ptrOf d s, szOf d (ptrOf d s)) ∈ bufB d s := by
  unfold bufB; simp only [hc, ↓reduceIte, List.mem_singleton]

def Good : Nat → DataMem → BitVec 64 → Prop
  | 0, _, _ => False
  | n + 1, d, s => (capOf d s = 0 → lenOf d s = 0) ∧ (capOf d s ≠ 0 → 32 * lenOf d s ≤ szOf d (ptrOf d s)) ∧
      ∀ i < lenOf d s, small d (elemOf d s i) = false → Good n d (kidOf (elemOf d s i))

/-- **What `Good` and `blk` read**: `self` and the blocks' bytes and registry entries. -/
theorem congr : ∀ n {d d' : DataMem} {s : BitVec 64}, Good n d s → SameB d d' s 24 →
    (∀ b ∈ blk n d s, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1) → Good n d' s ∧ blk n d' s = blk n d s
  | 0, _, _, _, h, _, _ => h.elim
  | n + 1, d, d', s, ⟨h0, hsz, hk⟩, hs, hb => by
    have hc : capOf d' s = capOf d s := word_congr fun i hi => hs i (by omega)
    have hp : ptrOf d' s = ptrOf d s := word_congr (same_off hs (o := 8) (by omega))
    have hl : lenOf d' s = lenOf d s := by unfold lenOf; rw [word_congr (same_off hs (o := 16) (by omega))]
    have hbm : capOf d s ≠ 0 → SameB d d' (ptrOf d s) (szOf d (ptrOf d s)) ∧
        live d' (ptrOf d s) = live d (ptrOf d s) := fun hc0 =>
      hb _ (by rw [blk_succ]; exact List.mem_append_right _ (mem_buf hc0))
    have hszE : capOf d s ≠ 0 → szOf d' (ptrOf d s) = szOf d (ptrOf d s) := fun hc0 => by
      unfold szOf; rw [(hbm hc0).2]
    have hbuf : bufB d' s = bufB d s := by
      unfold bufB; rw [hc, hp]
      by_cases hc0 : capOf d s = 0
      · simp only [hc0, ↓reduceIte]
      · simp only [hc0, ↓reduceIte, hszE hc0]
    have he : ∀ i, elemOf d' s i = elemOf d s i := fun i => by unfold elemOf; rw [hp]
    have hel : ∀ i < lenOf d s, SameB d d' (elemOf d s i) 32 := by
      intro i hi
      have hc0 : capOf d s ≠ 0 := fun h => by rw [h0 h] at hi; omega
      have h1 := hsz hc0
      exact same_off (hbm hc0).1 (by omega)
    have hsm : ∀ i < lenOf d s, small d' (elemOf d s i) = small d (elemOf d s i) := fun i hi => by
      unfold small; rw [wordN_congr fun j hj => hel i hi j (by omega)]
    have hkid : ∀ i < lenOf d s, small d (elemOf d s i) = false →
        Good n d' (kidOf (elemOf d s i)) ∧ blk n d' (kidOf (elemOf d s i)) = blk n d (kidOf (elemOf d s i)) :=
      fun i hi hsi => congr n (hk i hi hsi) (same_off (hel i hi) (by omega)) fun b hbm' =>
        hb b (by rw [blk_succ]; exact List.mem_append_left _ (mem_kids hi (mem_kid hsi hbm')))
    refine ⟨⟨fun h => ?_, fun h => ?_, fun i hi hs' => ?_⟩, ?_⟩
    · rw [hl]; exact h0 (hc ▸ h)
    · rw [hc] at h; rw [hl, hp, hszE h]; exact hsz h
    · rw [hl] at hi
      rw [he] at hs' ⊢
      rw [hsm i hi] at hs'
      exact (hkid i hi hs').1
    · rw [blk_succ, blk_succ, hl, hbuf]
      congr 1
      unfold kids
      congr 1
      refine List.map_congr_left fun i hi => ?_
      have hi' := List.mem_range.mp hi
      unfold kid
      rw [he, hsm i hi']
      cases hsi : small d (elemOf d s i)
      · exact (hkid i hi' hsi).2
      · rfl

/-! ## The contract -/

/-- The stack at depth `n`: 48 bytes a level (five pushes, the return address), `free`'s below. -/
def K (n : Nat) : Nat := stack + 48 * n + 48

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- The stack range, below RSP. -/
def W (n : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (K n)
def blkM (n : Nat) (m : MachineData) : List (BitVec 64 × Nat) := blk n m.dmem (selfOf m)

/-- A block the value owns: nonnull, live, data memory, apart from the registry, the stack and `self`. -/
def OwnB (n : Nat) (m : MachineData) (b : BitVec 64 × Nat) : Prop :=
  b.1 ≠ 0 ∧ live m.dmem b.1 = some b.2 ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size ∧
    Apart b.1 b.2 (W n m) (K n + 8) ∧ Apart b.1 b.2 (selfOf m) 24

/-- The precondition: `self` and the stack data memory, not wrapping, apart from each other and the registry; DF
clear; the vectors well formed to depth `n`, their blocks owned, distinct and apart. -/
structure Pre (n : Nat) (m : MachineData) : Prop where
  sMap : Mapped m.dmem (selfOf m) 24
  sNw : NoWrap (selfOf m) 24
  sp : K n ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W n m) (K n + 8)
  wNw : NoWrap (W n m) (K n + 8)
  wG : Apart (W n m) (K n + 8) base size
  sW : Apart (selfOf m) 24 (W n m) (K n + 8)
  sG : Apart (selfOf m) 24 base size
  df : m.df = false
  good : Good n m.dmem (selfOf m)
  own : ∀ b ∈ blkM n m, OwnB n m b
  dist : (blkM n m).Pairwise fun b b' => b.1 ≠ b'.1 ∧ Apart b.1 b.2 b'.1 b'.2

/-- The postcondition: every block freed, the stack the only other change, the callee-saved registers kept. -/
def Post (n : Nat) : MachineData → MachineData → Prop := CPost (K n) (blkM n)

/-- What the precondition reads. -/
def foot (n : Nat) (m : MachineData) : List (BitVec 64 × Nat) := (selfOf m, 24) :: blkM n m

theorem stable (n : Nat) {d d' : MachineData} (hq : Pre n d) (hr : rspOf d' = rspOf d)
    (ha : ∀ r ∈ [Reg64.rdi], reg d' r = reg d r) (hdf : d'.df = d.df)
    (hf : ∀ x ∈ foot n d, ∀ i < x.2, d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ blkM n d, live d'.dmem b.1 = live d.dmem b.1)
    (hw : Mapped d'.dmem (rspOf d - BitVec.ofNat 64 (K n)) (K n + 8)) :
    Pre n d' ∧ blkM n d' = blkM n d ∧ foot n d' = foot n d := by
  have hs : selfOf d' = selfOf d := ha .rdi (List.mem_singleton_self _)
  have hS : SameB d.dmem d'.dmem (selfOf d) 24 := hf _ (List.mem_cons_self ..)
  have hB : ∀ b ∈ blkM n d, SameB d.dmem d'.dmem b.1 b.2 := fun b hb => hf b (List.mem_cons_of_mem _ hb)
  obtain ⟨hg, hbl⟩ := congr n hq.good hS fun b hb => ⟨hB b hb, hl b hb⟩
  have hbl' : blkM n d' = blkM n d := by unfold blkM; rw [hs]; exact hbl
  have hW : W n d' = W n d := by unfold W; rw [hr]
  refine ⟨⟨fun i hi => ?_, hs ▸ hq.sNw, hr ▸ hq.sp, hW ▸ hw, hW ▸ hq.wNw, hW ▸ hq.wG, hs ▸ hW ▸ hq.sW, hs ▸ hq.sG,
    hdf.trans hq.df, hs ▸ hg, fun b hb => ?_, hbl' ▸ hq.dist⟩, hbl', by unfold foot; rw [hs, hbl']⟩
  · rw [hs, hS i hi]; exact hq.sMap i hi
  · rw [hbl'] at hb
    obtain ⟨h0, hlv, hm, hnw, hg', hwb, hsb⟩ := hq.own b hb
    exact ⟨h0, (hl b hb).trans hlv, fun i hi => by rw [hB b hb i hi]; exact hm i hi, hnw, hg', hW ▸ hwb, hs ▸ hsb⟩

/-- **The drop glue of `Vec<Coord>` as a callee**, at depth `n`. -/
def coordC (n : Nat) : Callee where
  K := K n
  args := [.rdi]
  Q := Pre n
  blk := blkM n
  foot := foot n
  stable := fun hq hr ha hdf hf hl hw => stable n hq hr ha hdf hf hl hw

end

end

end X86.Pilot.DropCoord
