module

public import X86.Pilot.NonVacuity
public import X86.Pilot.T0AllocViews
public import X86.Cfg.EndStatementMT
public import X86.Cfg.EndConcLibcKit

/-!
# An allocator model whose registry holds every user-space registry

`slots`: the registry lies above user space, from `2^47`, and holds one 8-byte little-endian slot per address below
`2^47`: zero (no block there) or `n + 1` (a live block of `n` bytes, above the null page and ending below `2^47`). It
meets `AssumptionsMT` (`slots_assumptionsMT`), `T0AllocViews.RegEnc` (`slots_regEnc`: every slot written from the
registry asked for, `fillF`) and the registry facts of `T0End.endMT_of`, and libc's `free` returns from its
precondition (`slots_freeOk`: the block dropped, its slot zeroed).
-/

namespace X86.Pilot.EndMTGateModel

open Std X86 X86.Alloc X86.AllocModel X86.EndMT X86.NonVacuity

@[expose] public section

local instance (a : BitVec 64) (n : Nat) (q : BitVec 64) : Decidable (InRange a n q) := Nat.decLt _ _

/-- The registry's first byte. -/
def regBase : BitVec 64 := BitVec.ofNat 64 (2 ^ 47)

/-- The registry's size: an 8-byte slot per address below `2^47`. -/
def regSize : Nat := 2 ^ 50

/-- The slot of the block at `p`. -/
def slot (p : BitVec 64) : BitVec 64 := regBase + BitVec.ofNat 64 (8 * p.toNat)

/-- The entry a slot's word `w` gives at `p`. -/
def dec (p w : BitVec 64) : Option Nat :=
  if 4096 ≤ p.toNat ∧ 0 < w.toNat ∧ p.toNat + (w.toNat - 1) < 2 ^ 47 then some (w.toNat - 1) else none

theorem dec_some {p w : BitVec 64} {n : Nat} (h : dec p w = some n) : 4096 ≤ p.toNat ∧ p.toNat + n < 2 ^ 47 := by
  unfold dec at h
  by_cases hc : 4096 ≤ p.toNat ∧ 0 < w.toNat ∧ p.toNat + (w.toNat - 1) < 2 ^ 47
  · rw [ite_eq_left hc] at h
    cases h
    exact ⟨hc.1, hc.2.2⟩
  · rw [ite_eq_right hc] at h
    cases h

theorem dec_hi {p w : BitVec 64} (h : 2 ^ 47 ≤ p.toNat) : dec p w = none :=
  ite_eq_right fun hc ↦ by omega

theorem dec_zero (p : BitVec 64) : dec p 0#64 = none :=
  ite_eq_right fun hc ↦ by simp at hc

theorem dec_enc {p : BitVec 64} {n : Nat} (h1 : 4096 ≤ p.toNat) (h2 : p.toNat + n < 2 ^ 47) :
    dec p (BitVec.ofNat 64 (n + 1)) = some n := by
  have e : (BitVec.ofNat 64 (n + 1)).toNat = n + 1 := by rw [BitVec.toNat_ofNat]; omega
  unfold dec
  rw [e, ite_eq_left ⟨h1, by omega, by omega⟩]
  rfl

/-- A slot's bytes lie in the registry. -/
theorem slot_reg {p q : BitVec 64} (hp : p.toNat < 2 ^ 47) (hq : InRange (slot p) 8 q) : InRange regBase regSize q := by
  unfold InRange slot regBase regSize at *
  bv_omega

/-- Two blocks' slots are apart. -/
theorem slot_ne {p q : BitVec 64} (hp : p.toNat < 2 ^ 47) (hq : q.toNat < 2 ^ 47) (hne : q ≠ p) {k : Nat}
    (hk : k < 8) : ¬ InRange (slot p) 8 (slot q + BitVec.ofNat 64 k) := by
  unfold InRange slot regBase
  bv_omega

/-- **The allocator model**: the registry from `2^47`, a slot per address below `2^47`; no stack. -/
@[instance_reducible] def slots : AllocModel where
  base := regBase
  size := regSize
  base_nw := by unfold NoWrap regBase regSize; decide
  live d p := dec p (word d (slot p))
  live_congr {d d'} h := funext fun p ↦ by
    by_cases hp : p.toNat < 2 ^ 47
    · have hw : word d' (slot p) = word d (slot p) := by
        unfold word
        rw [X86.Conc.loadInt_congr' fun k hk ↦ ?_]
        have e : slot p + BitVec.ofNat 64 k = regBase + BitVec.ofNat 64 (8 * p.toNat + k) := by
          unfold slot regBase; bv_omega
        rw [e]
        exact h _ (by unfold regSize; omega)
      show dec p (word d' (slot p)) = dec p (word d (slot p))
      rw [hw]
    · show dec p _ = dec p _
      rw [dec_hi (by omega), dec_hi (by omega)]
  stack := 0
  live_null _ := ite_eq_right fun hc ↦ by simp at hc

section
attribute [local instance] slots

theorem live_eq (d : DataMem) (p : BitVec 64) : AllocModel.live d p = dec p (word d (slot p)) := rfl

theorem base_eq : (AllocModel.base : BitVec 64) = regBase := rfl

theorem size_eq : AllocModel.size = regSize := rfl

/-- **The multithreaded statement's assumptions** of the model. -/
theorem slots_assumptionsMT : AssumptionsMT :=
  ⟨Nat.zero_le _, fun _ _ _ h ↦ (dec_some h).2, fun _ _ _ h ↦ (dec_some h).1, by decide,
    by rw [base_eq]; unfold regBase; decide⟩

/-- **The registry above user space.** -/
theorem slots_base : 2 ^ 47 ≤ AllocModel.base.toNat := by
  rw [base_eq]; unfold regBase; decide

end

/-! ## Writing the registry -/

/-- `d` with the `k` bytes from `a` written, byte `i` being `f i`. -/
def fillF (d : DataMem) (a : BitVec 64) (f : Nat → UInt8) : Nat → DataMem
  | 0 => d
  | k + 1 => (fillF d a f k).insert (a + BitVec.ofNat 64 k) (f k)

theorem fillF_get (d : DataMem) (a : BitVec 64) (f : Nat → UInt8) (q : BitVec 64) :
    ∀ k, k < 2 ^ 64 → (fillF d a f k).get? q = if InRange a k q then some (f (q - a).toNat) else d.get? q
  | 0, _ => by simp [fillF, InRange]
  | k + 1, hk => by
    rw [fillF, ExtHashMap.get?_eq_getElem?, ExtHashMap.getElem?_insert, ← ExtHashMap.get?_eq_getElem?,
      fillF_get d a f q k (by omega)]
    by_cases he : a + BitVec.ofNat 64 k = q
    · have hq : (q - a).toNat = k := by
        subst he; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
      simp [he, (inRange_succ (q := q) (a := a) (by omega)).mpr (.inr he), hq]
    · have : InRange a (k + 1) q ↔ InRange a k q := by
        rw [inRange_succ (by omega)]
        exact ⟨fun h ↦ h.resolve_right he, .inl⟩
      simp only [beq_iff_eq, he, ite_false, this]

/-- The slot value of an entry: zero for none, `n + 1` for a block of `n` bytes. -/
def enc : Option Nat → Nat
  | none => 0
  | some n => n + 1

/-- Byte `i` of the registry holding `L`. -/
def regByte (L : BitVec 64 → Option Nat) (i : Nat) : UInt8 :=
  (Int.toBytes 8 ((BitVec.ofNat 64 (enc (L (BitVec.ofNat 64 (i / 8))))).toNat : Int))[i % 8]!

/-- `d` with the registry holding `L`. -/
def withReg (d : DataMem) (L : BitVec 64 → Option Nat) : DataMem := fillF d regBase (regByte L) regSize

theorem withReg_get (d : DataMem) (L : BitVec 64 → Option Nat) (q : BitVec 64) :
    (withReg d L).get? q = if InRange regBase regSize q then some (regByte L (q - regBase).toNat) else d.get? q :=
  fillF_get d regBase _ q regSize (by unfold regSize; decide)

theorem withReg_word (d : DataMem) (L : BitVec 64 → Option Nat) {p : BitVec 64} (hp : p.toNat < 2 ^ 47) :
    word (withReg d L) (slot p) = BitVec.ofNat 64 (enc (L p)) := by
  refine X86.Conc.word_of_bytesAt fun i hi ↦ ?_
  have hi8 : i < 8 := by rwa [Int.toBytes_length] at hi
  have hin : InRange regBase regSize (slot p + BitVec.ofNat 64 i) := by
    unfold InRange slot regBase regSize; bv_omega
  have ho : (slot p + BitVec.ofNat 64 i - regBase).toNat = 8 * p.toNat + i := by
    unfold slot regBase; bv_omega
  rw [withReg_get, ite_eq_left hin, ho]
  unfold regByte
  have e1 : (8 * p.toNat + i) / 8 = p.toNat := by omega
  have e2 : (8 * p.toNat + i) % 8 = i := by omega
  rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq, getElem!_pos]

section
attribute [local instance] slots

/-- **The registry holds every registry an allocator call makes.** -/
theorem slots_regEnc : T0AllocViews.RegEnc := by
  intro d L hL
  have hv : ∀ q n, L q = some n → 4096 ≤ q.toNat ∧ q.toNat + n < 2 ^ 47 := fun q n h ↦ by
    by_cases hd : AllocModel.live d q = some n
    · exact dec_some hd
    · exact hL q n h hd
  refine ⟨withReg d L, fun p hr ↦ ?_, fun p hr _ ↦ ?_, fun q ↦ ?_⟩
  · exact (withReg_get d L p).trans (ite_eq_right hr)
  · rw [withReg_get d L p, ite_eq_left (show InRange regBase regSize p from hr)]; rfl
  · rw [live_eq]
    by_cases hq : q.toNat < 2 ^ 47
    · rw [withReg_word d L hq]
      cases h : L q with
      | none => exact dec_zero q
      | some n => exact dec_enc (hv q n h).1 (hv q n h).2
    · rw [dec_hi (by omega)]
      cases h : L q with
      | none => rfl
      | some n => exact absurd (hv q n h).2 (by omega)

/-! ## `free` -/

theorem get?_filter (d : DataMem) (P : BitVec 64 → Bool) (q : BitVec 64) :
    (d.filter fun p _ => P p).get? q = if P q = true then d.get? q else none := by
  simp only [ExtHashMap.get?_eq_getElem?, ExtHashMap.getElem?_filter']
  cases d[q]? <;> cases P q <;> rfl

theorem inR_add {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- **`free` returns** from its precondition: null, or the block's bytes dropped and its slot zeroed. -/
theorem slots_freeOk : ∀ m, FreePre m → ∃ d, FsKept FreePost m d ∧ rspOf d = rspOf m + 8#64 := by
  intro m ⟨_, hp⟩
  by_cases h0 : reg m .rdi = 0
  · exact ⟨ret m 0 m.dmem, ⟨⟨fun _ => ⟨fun _ => rfl, fun _ _ => rfl, ret_saved m 0 _, fun _ _ h => h, rfl⟩,
      fun _ _ hne => absurd h0 hne⟩, rfl⟩, ret_rsp m 0 _⟩
  obtain ⟨n, hl, -, hnw, hap, -⟩ := hp.resolve_left h0
  have hl' : dec (reg m .rdi) (word m.dmem (slot (reg m .rdi))) = some n := hl
  have hr47 : (reg m .rdi).toNat < 2 ^ 47 := by have := (dec_some hl').2; omega
  have hblk : ∀ x, InRange (reg m .rdi) n x → ¬ InRange regBase regSize x := fun x hx ↦ X86.Conc.notReg hap hnw hx
  let d2 : DataMem := fill (m.dmem.filter fun p _ => !decide (InRange (reg m .rdi) n p)) (slot (reg m .rdi)) 8
  have hd : ∀ q, d2.get? q = if InRange (slot (reg m .rdi)) 8 q then some 0
      else if InRange (reg m .rdi) n q then none else m.dmem.get? q := fun q ↦ by
    rw [fill_get _ _ _ 8 (by decide), get?_filter]
    by_cases h1 : InRange (slot (reg m .rdi)) 8 q
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : InRange (reg m .rdi) n q <;> simp [h2]
  have hslot : ∀ q, ¬ InRange (slot (reg m .rdi)) 8 q → ¬ InRange (reg m .rdi) n q → d2.get? q = m.dmem.get? q :=
    fun q h1 h2 ↦ by rw [hd, ite_eq_right h1, ite_eq_right h2]
  have hz : word d2 (slot (reg m .rdi)) = 0#64 := X86.Conc.word_of_bytesAt fun i hi ↦ by
    have hi8 : i < 8 := by rwa [Int.toBytes_length] at hi
    rw [hd, ite_eq_left (inR_add hi8)]
    have e : Int.toBytes 8 ((0#64 : BitVec 64).toNat : Int) = List.replicate 8 0 := by decide
    simp only [e, List.getElem_replicate]
  refine ⟨ret m 0 d2, ⟨⟨fun h => absurd h h0, fun n' hn' _ => ?_⟩, rfl⟩, ret_rsp m 0 _⟩
  obtain rfl : n' = n := Option.some.inj (hn'.symm.trans hl)
  refine ⟨fun i hi => ?_, ?_, fun q hq => ?_, fun q hq => ?_, ret_saved m 0 _, fun q hq hs => ?_, rfl⟩
  · show d2.get? _ = none
    have hin := inR_add (a := reg m .rdi) hi
    rw [hd, ite_eq_right fun h ↦ hblk _ hin (slot_reg hr47 h), ite_eq_left hin]
  · show dec _ (word d2 _) = none
    rw [hz]
    exact dec_zero _
  · show dec q (word d2 (slot q)) = dec q (word m.dmem (slot q))
    by_cases hq47 : q.toNat < 2 ^ 47
    · have hw : word d2 (slot q) = word m.dmem (slot q) := by
        unfold word
        rw [X86.Conc.loadInt_congr' fun k hk ↦ hslot _ (slot_ne hr47 hq47 hq hk)
          fun h ↦ hblk _ h (slot_reg hq47 (inR_add hk))]
      rw [hw]
    · rw [dec_hi (by omega), dec_hi (by omega)]
  · show d2.get? q = m.dmem.get? q
    exact hslot q (fun h ↦ hq (.inr (.inl (slot_reg hr47 h)))) fun h ↦ hq (.inl h)
  · show (d2.get? q).isSome
    rw [hd]
    by_cases h1 : InRange (slot (reg m .rdi)) 8 q
    · rw [ite_eq_left h1]; rfl
    · rw [ite_eq_right h1, ite_eq_right hq]; exact hs

end

end

end X86.Pilot.EndMTGateModel
