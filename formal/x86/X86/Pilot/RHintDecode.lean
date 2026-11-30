module

public import X86.Pilot.RHintView
public import X86.Pilot.FvPHdCnt

/-!
# Decoding: a stored hint reads back as the model's

`Stored d h w`: the hint record's words `w` (the ten after its pc, the tag first) stored as the decode stores them,
the tag at 0 and each field of the record's variant at its offset (`lay`), whatever the other bytes hold.
`VecHolds`: the variant's vector (`rhVec`) holds the sizes' `u32`s or the name (`vecBytes`). **`decode`**: then the
`RHint` at `h` means, by `rhintOf`, the hint `FvPModel.hintR` reads from `w`. `hintR_eq`: what `hintR` keeps.
-/

namespace X86.Pilot.RHint

open X86 X86.Sym X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.FvPModel
open X86.Pilot.ADCallees (bytesAt)
open X86.Pilot.FvPHd (run_bind run_pure wordsR_lt getD_lt)

@[expose] public section

/-- **The record `w`'s variant stored at `h`**: the tag's `u32` at 0, each field's at its offset. -/
def Stored (d : DataMem) (h : BitVec 64) (w : List Nat) : Prop :=
  ∀ p ∈ (0, 0) :: lay (w.getD 0 0) (w.getD 8 0 = 1), ∀ i < 4,
    d.get? (h + BitVec.ofNat 64 (p.2 + i)) = some (byteOf (BitVec.ofNat 64 (w.getD p.1 0)) i)

/-- **Its vector holds `bs`**: where tag `t` owns one, the bytes at its pointer, its length elements long. -/
def VecHolds (d : DataMem) (h : BitVec 64) (t : Nat) (bs : List UInt8) : Prop :=
  ∀ o e, rhVec t = some (o, e) →
    bytesAt d (word d (h + BitVec.ofNat 64 (o + 8))) (e * (word d (h + BitVec.ofNat 64 (o + 16))).toNat) = bs

/-- What a hint's vector holds: an `AllocArm`'s sizes as `u32`s, else its name. -/
def vecBytes (t : Nat) (hv : HintV) : List UInt8 := if t = 4 then hv.sizes.flatMap le4 else hv.name

/-! ## The model -/

theorem hintOk_lt {w : List Nat} (h : hintOk w = true) : w.getD 0 0 < 16 := by
  unfold hintOk at h
  generalize w.getD 0 0 = t at h ⊢
  split at h
  all_goals first | decide | simpa using h

theorem loopR_all {α : Type} (P : α → Prop) (f : Rd α) (hf : ∀ s a s', f.run s = some (a, s') → P a) :
    ∀ n acc s xs r, (∀ x ∈ acc, P x) → (loopR f n acc).run s = some (xs, r) → ∀ x ∈ xs, P x
  | 0, acc, s, xs, r, ha, h => by
    obtain ⟨rfl, -⟩ := run_pure.mp h
    exact ha
  | n + 1, acc, s, xs, r, ha, h => by
    obtain ⟨a, s', h1, h2⟩ := run_bind.mp h
    exact loopR_all P f hf n _ _ _ _ (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact ha x hx
      · rw [List.mem_singleton.mp hx]
        exact hf _ _ _ h1) h2

theorem hintLen_eq {w : List Nat} (ht : w.getD 0 0 < 16) (h4 : w.getD 0 0 ≠ 4) (h6 : w.getD 0 0 ≠ 6)
    (h7 : w.getD 0 0 ≠ 7) (h15 : w.getD 0 0 ≠ 15) :
    hintLen w = 1 + (lay (w.getD 0 0) (w.getD 8 0 = 1)).length := by
  unfold hintLen
  generalize w.getD 0 0 = t at *
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨
    t = 14 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (show (if w.getD 8 0 = 1 then 10 else 9) = 1 + (lay 11 (decide (w.getD 8 0 = 1))).length
       split
       · rename_i hf
         rw [decide_eq_true hf]
         rfl
       · rename_i hf
         rw [decide_eq_false hf]
         rfl)

/-- **What `hintR` keeps**: the tag below 16, the record's first words by the layout, sizes only for tag 4, a name
only for tags 6, 7, 15, each size a `u32`. -/
theorem hintR_eq {w : List Nat} {g g' : List UInt8} {hv : HintV} (hr : (hintR w).run g = some (hv, g')) :
    w.getD 0 0 < 16 ∧ hv.w = w.take (1 + (lay (w.getD 0 0) (w.getD 8 0 = 1)).length) ∧
      (w.getD 0 0 ≠ 4 → hv.sizes = []) ∧ (¬(w.getD 0 0 = 6 ∨ w.getD 0 0 = 7 ∨ w.getD 0 0 = 15) → hv.name = []) ∧
      ∀ x ∈ hv.sizes, x < 2 ^ 32 := by
  unfold hintR at hr
  split at hr
  · rename_i hok
    have ht := hintOk_lt hok
    refine ⟨ht, ?_⟩
    split at hr
    · rename_i heq
      obtain ⟨xs, s1, hl, hp⟩ := run_bind.mp hr
      obtain ⟨rfl, -⟩ := run_pure.mp hp
      refine ⟨by rw [heq]; rfl, fun h => absurd heq h, fun _ => rfl, ?_⟩
      refine loopR_all (· < 2 ^ 32) _ (fun s a s' h1 => ?_) _ _ _ _ _ (fun _ hx => by cases hx) hl
      obtain ⟨ws, s2, h2, h3⟩ := run_bind.mp h1
      obtain ⟨rfl, -⟩ := run_pure.mp h3
      exact getD_lt (wordsR_lt h2) 0
    all_goals first
      | (rename_i heq
         obtain ⟨xs, s1, -, hp⟩ := run_bind.mp hr
         obtain ⟨rfl, -⟩ := run_pure.mp hp
         refine ⟨by rw [heq]; rfl, fun _ => rfl, fun h => absurd (by omega) h, fun _ hx => by cases hx⟩)
      | (obtain ⟨rfl, -⟩ := run_pure.mp hr
         rename_i h4 h6 h7 h15
         refine ⟨by rw [hintLen_eq ht (h4 ·) (h6 ·) (h7 ·) (h15 ·)], fun _ => rfl, fun _ => rfl,
           fun _ hx => by cases hx⟩)
  · exact nomatch (show (none : Option (HintV × List UInt8)) = some (hv, g') from hr)

/-! ## Decoding -/

theorem take_range {w : List Nat} {n : Nat} (hn : n ≤ w.length) : w.take n = (List.range n).map (w.getD · 0) := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_take] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < w.length by omega)]

theorem kept_eq {w : List Nat} (hl : w.length = 10) (ht : w.getD 0 0 < 16) (f : Bool) :
    w.getD 0 0 :: (lay (w.getD 0 0) f).map (fun p => w.getD p.1 0) = w.take (1 + (lay (w.getD 0 0) f).length) := by
  have := lay_len _ ht f
  rw [take_range (by omega), Nat.add_comm, List.range_succ_eq_map, List.map_cons, List.map_map]
  have e : (lay (w.getD 0 0) f).map (fun p => w.getD p.1 0) =
      ((lay (w.getD 0 0) f).map (·.1)).map (w.getD · 0) := by
    rw [List.map_map]
    rfl
  rw [e, lay_idx _ ht f, List.map_map]

/-- **Decoding**: the record `w`'s variant stored at `h` (`Stored`) with its vector holding the sizes or the name
`hintR` read (`VecHolds`) means, by `rhintOf`, that hint. -/
theorem decode {d : DataMem} {h : BitVec 64} {w : List Nat} {g g' : List UInt8} {hv : HintV}
    (hr : (hintR w).run g = some (hv, g')) (hl : w.length = 10) (hlt : ∀ x ∈ w, x < 2 ^ 32) (hs : Stored d h w)
    (hvec : VecHolds d h (w.getD 0 0) (vecBytes (w.getD 0 0) hv)) :
    rhintOf (rhView d h).1 (rhView d h).2 = (hv.w, hv.sizes, hv.name) := by
  obtain ⟨ht, hw, hsz, hnm, hszl⟩ := hintR_eq hr
  have h0 : ∀ i < 4, d.get? (h + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 (w.getD 0 0)) i) :=
    fun i hi => by simpa using hs (0, 0) List.mem_cons_self i hi
  have hm : Mapped d h 4 := fun i hi => by rw [h0 i hi]; rfl
  have htg : Drop4.tg d h = w.getD 0 0 := by
    rw [show Drop4.tg d h = (wordN d h 4).toNat from rfl, ← u32M_wordN hm]
    exact u32M_stored (getD_lt hlt 0) h0
  have hf : ∀ p ∈ lay (w.getD 0 0) (w.getD 8 0 = 1), u32M d (h + BitVec.ofNat 64 p.2) = w.getD p.1 0 :=
    fun p hp => u32M_stored (getD_lt hlt _) fun i hi => by
      rw [← addr]
      exact hs p (List.mem_cons_of_mem _ hp) i hi
  have hfl : lay (w.getD 0 0) (u32M d (h + BitVec.ofNat 64 32) = 1) = lay (w.getD 0 0) (w.getD 8 0 = 1) := by
    by_cases h11 : w.getD 0 0 = 11
    · rw [hf (8, 32) (by rw [h11]; exact lay_11 _)]
    · exact (lay_flag _ ht _ h11).trans (lay_flag _ ht _ h11).symm
  have hsnd := rhintOf_snd hm
  rw [htg] at hsnd
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [rhintOf_fst hm (htg ▸ ht), htg, hfl, List.map_congr_left hf, kept_eq hl ht, hw]
  · rw [hsnd]
    by_cases h4 : w.getD 0 0 = 4
    · have hb := hvec 16 4 (by rw [h4]; rfl)
      simp only [vecBytes, h4, ite_true] at hb
      simp only [h4, ite_true]
      rw [view_snd (o := 16) (e := 4) (by rw [htg, h4]; rfl), hb, u32s_le4 _ hszl]
    · simp only [h4, ite_false]
      exact (hsz h4).symm
  · rw [hsnd]
    by_cases hn : w.getD 0 0 = 6 ∨ w.getD 0 0 = 7 ∨ w.getD 0 0 = 15
    · obtain ⟨o, hv'⟩ : ∃ o, rhVec (w.getD 0 0) = some (o, 1) := by
        rcases hn with hn | hn | hn <;> rw [hn] <;> exact ⟨_, rfl⟩
      have hb := hvec o 1 hv'
      simp only [vecBytes, show w.getD 0 0 ≠ 4 by omega, ite_false] at hb
      simp only [hn, ite_true]
      rw [view_snd (by rw [htg]; exact hv'), hb]
    · simp only [hn, ite_false]
      exact (hnm hn).symm

end

end X86.Pilot.RHint
