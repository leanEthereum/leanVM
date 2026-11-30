module

public import X86.Pilot.Drop5
public import X86.Pilot.DropSeqKit

/-!
# `<Vec<(u32, Vec<RHint>)> as Drop>::drop`: the model and the contract

The slice drop (pointer in RDI, count in RSI) of 32-byte elements, each a `Vec<RHint>` at 8 (capacity at 8, pointer at
16, length at 24): each 40-byte `RHint`'s owned buffer by its `u32` tag (`cls`: a vector at 16 for tags 4, 6 and 7, at
8 for tag 15, none for the others), then the outer buffer. The dispatch is `.LJTI92_0` (`jtLab`), in the
precondition. `blks`: the blocks it frees, in order; `Good`: each `Vec<RHint>` within its buffer, its tags below 16.
What both read is the elements, the table and the blocks (`congr`), so the drop is a `DropCall.Callee` (`d4C`).
-/

namespace X86.Pilot.Drop4

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf)
open X86.Pilot.Drop5 (same_word same_cap same_ptr same_len bufB_congr)
open X86.Pilot.DropSeq (K pM nM W OwnB Core)

@[expose] public section

/-- Element `i`. -/
def eAt (p : BitVec 64) (i : Nat) : BitVec 64 := p + BitVec.ofNat 64 (32 * i)
/-- An element's `Vec<RHint>`. -/
def vv (e : BitVec 64) : BitVec 64 := e + BitVec.ofNat 64 8
/-- Its `RHint` `j`. -/
def rAt (d : DataMem) (e : BitVec 64) (j : Nat) : BitVec 64 := ptrOf d (vv e) + BitVec.ofNat 64 (40 * j)
/-- An `RHint`'s tag. -/
def tg (d : DataMem) (h : BitVec 64) : Nat := (wordN d h 4).toNat
/-- Where a tag's owned vector lies in the `RHint`, if it has one. -/
def cls (t : Nat) : Option Nat := if t = 4 ∨ t = 6 ∨ t = 7 then some 16 else if t = 15 then some 8 else none

/-- `.LJTI92_0`'s entries. -/
def jtLab (t : Nat) : Label :=
  match cls t with
  | some 16 => ".LDrop_41d1754b_6"
  | some _ => ".LDrop_41d1754b_5"
  | none => ".LDrop_41d1754b_8"

def jtL : Label := ".LJTI.Drop_41d1754b.0"

theorem cls_cases (t : Nat) : cls t = none ∨ cls t = some 16 ∨ cls t = some 8 := by
  unfold cls; by_cases h1 : t = 4 ∨ t = 6 ∨ t = 7 <;> by_cases h2 : t = 15 <;> simp [h1, h2]

section
variable [AllocModel]

/-- An `RHint`'s blocks. -/
def rblk (d : DataMem) (h : BitVec 64) : List (BitVec 64 × Nat) :=
  match cls (tg d h) with
  | none => []
  | some o => bufB d (h + BitVec.ofNat 64 o)

/-- The first `J` `RHint`s' blocks. -/
def ins (d : DataMem) (e : BitVec 64) (J : Nat) : List (BitVec 64 × Nat) :=
  ((List.range J).map fun j => rblk d (rAt d e j)).flatten

/-- An element's blocks: the `RHint`s', the outer buffer. -/
def eblk (d : DataMem) (e : BitVec 64) : List (BitVec 64 × Nat) := ins d e (lenOf d (vv e)) ++ bufB d (vv e)

/-- The first `I` elements' blocks. -/
def blks (d : DataMem) (p : BitVec 64) (I : Nat) : List (BitVec 64 × Nat) :=
  ((List.range I).map fun i => eblk d (eAt p i)).flatten

def GoodE (d : DataMem) (e : BitVec 64) : Prop :=
  (capOf d (vv e) = 0 → lenOf d (vv e) = 0) ∧ (capOf d (vv e) ≠ 0 → 40 * lenOf d (vv e) ≤ szOf d (ptrOf d (vv e))) ∧
    ∀ j < lenOf d (vv e), tg d (rAt d e j) < 16

def Good (d : DataMem) (p : BitVec 64) (n : Nat) : Prop := ∀ i < n, GoodE d (eAt p i)

theorem ins_succ (d : DataMem) (e : BitVec 64) (J : Nat) : ins d e (J + 1) = ins d e J ++ rblk d (rAt d e J) := by
  simp only [ins, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem blks_succ (d : DataMem) (p : BitVec 64) (I : Nat) : blks d p (I + 1) = blks d p I ++ eblk d (eAt p I) := by
  simp only [blks, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem mem_ins {d : DataMem} {e : BitVec 64} {j J : Nat} (hj : j < J) {b : BitVec 64 × Nat}
    (hb : b ∈ rblk d (rAt d e j)) : b ∈ ins d e J :=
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
    exact ⟨r ++ rblk d (rAt d e (j + k)), by rw [← Nat.add_assoc, ins_succ, hr, List.append_assoc]⟩

theorem blks_le (d : DataMem) (p : BitVec 64) {i I : Nat} (h : i ≤ I) : ∃ r, blks d p I = blks d p i ++ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact ⟨[], by rw [Nat.add_zero, List.append_nil]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih (by omega)
    exact ⟨r ++ eblk d (eAt p (i + k)), by rw [← Nat.add_assoc, blks_succ, hr, List.append_assoc]⟩

/-- **What an `RHint`'s blocks read**: its bytes and its block's registry entry. -/
theorem congrR {d d' : DataMem} {h : BitVec 64} (hs : SameB d d' h 40)
    (hb : ∀ b ∈ rblk d h, live d' b.1 = live d b.1) : rblk d' h = rblk d h := by
  have ht : tg d' h = tg d h := by
    unfold tg; rw [wordN_congr fun i hi => hs i (by omega)]
  unfold rblk at hb ⊢
  rw [ht]
  rcases cls_cases (tg d h) with hc | hc | hc <;> simp only [hc] at hb ⊢
  · have hs' : SameB d d' (h + BitVec.ofNat 64 16) 16 := same_off hs (by omega)
    exact bufB_congr (same_cap hs' (by omega)) (same_ptr hs' (by omega)) fun h0 => hb _ (mem_buf h0)
  · have hs' : SameB d d' (h + BitVec.ofNat 64 8) 16 := same_off hs (by omega)
    exact bufB_congr (same_cap hs' (by omega)) (same_ptr hs' (by omega)) fun h0 => hb _ (mem_buf h0)

/-- **What an element's facts and blocks read**: the element and its blocks' bytes and registry entries. -/
theorem congrE {d d' : DataMem} {e : BitVec 64} (hg : GoodE d e) (hs : SameB d d' e 32)
    (hb : ∀ b ∈ eblk d e, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1) : GoodE d' e ∧ eblk d' e = eblk d e := by
  have hsv : SameB d d' (vv e) 24 := same_off hs (o := 8) (by omega)
  have hcv := same_cap hsv (by omega)
  have hpv := same_ptr hsv (by omega)
  have hlv := same_len hsv (by omega)
  have hbv : capOf d (vv e) ≠ 0 → SameB d d' (ptrOf d (vv e)) (szOf d (ptrOf d (vv e))) ∧
      live d' (ptrOf d (vv e)) = live d (ptrOf d (vv e)) := fun h0 =>
    hb _ (List.mem_append_right _ (mem_buf h0))
  have hszv : capOf d (vv e) ≠ 0 → szOf d' (ptrOf d (vv e)) = szOf d (ptrOf d (vv e)) := fun h0 => by
    unfold szOf; rw [(hbv h0).2]
  have hia : ∀ j, rAt d' e j = rAt d e j := fun j => by unfold rAt; rw [hpv]
  have hsr : ∀ j < lenOf d (vv e), SameB d d' (rAt d e j) 40 := by
    intro j hj
    have h0 : capOf d (vv e) ≠ 0 := fun h => by rw [hg.1 h] at hj; omega
    have h1 := hg.2.1 h0
    exact same_off (hbv h0).1 (by omega)
  have hin : ∀ j < lenOf d (vv e), rblk d' (rAt d e j) = rblk d (rAt d e j) := fun j hj =>
    congrR (hsr j hj) fun b hb' => (hb b (List.mem_append_left _ (mem_ins hj hb'))).2
  have hins : ins d' e (lenOf d (vv e)) = ins d e (lenOf d (vv e)) := by
    unfold ins
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [hia]
    exact hin j (List.mem_range.mp hj)
  refine ⟨⟨fun h => ?_, fun h => ?_, fun j hj => ?_⟩, ?_⟩
  · rw [hlv]; exact hg.1 (hcv ▸ h)
  · rw [hcv] at h; rw [hlv, hpv, hszv h]; exact hg.2.1 h
  · rw [hlv] at hj
    rw [hia]
    unfold tg; rw [wordN_congr fun i hi => hsr j hj i (by omega)]
    exact hg.2.2 j hj
  · unfold eblk
    rw [hlv, hins, bufB_congr hcv hpv fun h0 => (hbv h0).2]

theorem congr {d d' : DataMem} {p : BitVec 64} {n : Nat} (hg : Good d p n) (hs : SameB d d' p (32 * n))
    (hb : ∀ b ∈ blks d p n, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1) :
    Good d' p n ∧ blks d' p n = blks d p n := by
  have hE : ∀ i < n, GoodE d' (eAt p i) ∧ eblk d' (eAt p i) = eblk d (eAt p i) := fun i hi =>
    congrE (hg i hi) (same_off hs (o := 32 * i) (by omega)) fun b hb' => hb b (mem_blks hi hb')
  refine ⟨fun i hi => (hE i hi).1, ?_⟩
  unfold blks
  congr 1
  exact List.map_congr_left fun i hi => (hE i (List.mem_range.mp hi)).2

/-! ## The contract -/

def N (m : MachineData) : Nat := 32 * nM m
def blkM (m : MachineData) : List (BitVec 64 × Nat) := blks m.dmem (pM m) (nM m)

section
variable [Labels]

def jtT : BitVec 64 := (Labels.label jtL).toBitVec

/-- The precondition: `Core` over the elements' blocks; each `Vec<RHint>` within its buffer, its tags below 16;
`.LJTI92_0` data memory, apart from the stack, the registry and the blocks. -/
structure Pre (m : MachineData) : Prop where
  core : Core N blkM m
  good : Good m.dmem (pM m) (nM m)
  jMap : Mapped m.dmem jtT 128
  jNw : NoWrap jtT 128
  jt : ∀ t < 16, word m.dmem (jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (jtLab t)).toBitVec
  jW : Apart jtT 128 (W m) (K + 8)
  jG : Apart jtT 128 base size
  jB : ∀ b ∈ blkM m, Apart jtT 128 b.1 b.2

/-- What the precondition reads. -/
def foot (m : MachineData) : List (BitVec 64 × Nat) := (pM m, N m) :: (jtT, 128) :: blkM m

theorem stable {d d' : MachineData} (hq : Pre d) (hr : rspOf d' = rspOf d)
    (ha : ∀ r ∈ [Reg64.rdi, Reg64.rsi], reg d' r = reg d r) (hdf : d'.df = d.df)
    (hf : ∀ x ∈ foot d, ∀ i < x.2, d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ blkM d, live d'.dmem b.1 = live d.dmem b.1)
    (hw : Mapped d'.dmem (rspOf d - BitVec.ofNat 64 K) (K + 8)) :
    Pre d' ∧ blkM d' = blkM d ∧ foot d' = foot d := by
  have hp : pM d' = pM d := ha .rdi (by simp)
  have hn : nM d' = nM d := by unfold nM; rw [ha .rsi (by simp)]
  have hN : N d' = N d := by unfold N; rw [hn]
  have hS : SameB d.dmem d'.dmem (pM d) (32 * nM d) := hf _ (List.mem_cons_self ..)
  have hJ : SameB d.dmem d'.dmem jtT 128 := hf _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hB : ∀ b ∈ blkM d, SameB d.dmem d'.dmem b.1 b.2 := fun b hb =>
    hf b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  obtain ⟨hg, hbl⟩ := congr hq.good hS fun b hb => ⟨hB b hb, hl b hb⟩
  have hbl' : blkM d' = blkM d := by unfold blkM; rw [hp, hn]; exact hbl
  have hW : W d' = W d := by unfold W; rw [hr]
  have c := hq.core
  refine ⟨⟨⟨hr ▸ c.sp, hW ▸ hw, hW ▸ c.wNw, hW ▸ c.wG, fun i hi => ?_, hp ▸ hN ▸ c.tNw, hp ▸ hN ▸ hW ▸ c.tW,
    hp ▸ hN ▸ c.tG, hdf.trans c.df, fun b hb => ?_, hbl' ▸ c.dist⟩, hp ▸ hn ▸ hg, fun i hi => ?_, hq.jNw,
    fun t ht => ?_, hW ▸ hq.jW, hq.jG, hbl' ▸ hq.jB⟩, hbl', by unfold foot; rw [hp, hN, hbl']⟩
  · rw [hN] at hi; rw [hp, hS i hi]; exact c.tMap i hi
  · rw [hbl'] at hb
    obtain ⟨h0, hlv, hm, hnw, hg', hwb, hsb⟩ := c.own b hb
    exact ⟨h0, (hl b hb).trans hlv, fun i hi => by rw [hB b hb i hi]; exact hm i hi, hnw, hg', hW ▸ hwb,
      hp ▸ hN ▸ hsb⟩
  · rw [hJ i hi]; exact hq.jMap i hi
  · rw [word_congr (same_off hJ (o := 8 * t) (w := 8) (by omega))]; exact hq.jt t ht

/-- **`<Vec<(u32, Vec<RHint>)> as Drop>::drop` as a callee.** -/
def d4C : Callee where
  K := K
  args := [.rdi, .rsi]
  Q := Pre
  blk := blkM
  foot := foot
  stable := fun hq hr ha hdf hf hl hw => stable hq hr ha hdf hf hl hw

end

/-- The postcondition: every block freed, the stack the only other change, the callee-saved registers kept. -/
def Post : MachineData → MachineData → Prop := CPost K blkM

end

end

end X86.Pilot.Drop4
