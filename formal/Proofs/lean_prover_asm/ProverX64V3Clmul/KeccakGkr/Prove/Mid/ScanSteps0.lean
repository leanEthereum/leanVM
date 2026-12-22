module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanWalks0
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1State

/-!
# `Witness::prove`'s scan of table `0`: the steps (x86-64)

## The new regions

A scan's cut (`scanCut`) adds two regions to the entry's: `realloc`'s GOT slot (region `8`, read
only) and region `9`, which is one of:

- a slot of `committed_weights` (a block of the run, so born; read only);
- a slot of the output's `block_weights` (read bytes at the entry; read only);
- `malloc`'s block or a pushed entry (a block of the run; born, written).

`fresh_scan` proves an edge's `Fresh2` from these facts. `RunAt.sub_owned` gives the facts of a
range inside a block of the run, and `slice_rd` those of a range inside a slice of read bytes.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

public section

variable [Kraken.Labels] {c : Call}

/-- **A range the run owns** (each byte outer memory, or not data memory at the entry) is apart
from a clean range. -/
theorem apart_owned_clean {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (hb : ∀ i < n, Out c (b + BitVec.ofNat 64 i) ∨ c.m0.dmem.get? (b + BitVec.ofNat 64 i) = none)
    (hc : Clean c b2 n2) : Apart b n b2 n2 :=
  apart_of_bytes hn hn2 fun i hi hin ↦ by
    obtain ⟨j, hj, hje⟩ := eq_add_of_inRange hin
    rcases hb j hj with h | h
    · exact hc.2.2 i hi (by rw [hje]; exact h)
    · have hm := hc.2.1 i hi
      rw [hje, h] at hm
      exact absurd hm (by decide)

/-- An entry region's size is positive. -/
theorem entry_pos {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entryC.regions (gE c))[r]? = some (b, n)) : 0 < n := by
  rw [entry_regions] at h
  match r, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h => cases h; decide
  | _ + 8, h => simp at h

/-- **Read bytes are apart from the entry's written regions** (the frame, the opening, the
transcript). -/
theorem rd_apart_entry (he : Entry c) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hrd : ∀ i < n, c.Rd (b + BitVec.ofNat 64 i)) {r : Nat} (hro : r ∉ entryC.ro)
    {b2 : BitVec 64} {n2 : Nat} (h2 : (entryC.regions (gE c))[r]? = some (b2, n2)) :
    Apart b n b2 n2 := by
  have hn2 := entry_pos h2
  have hro' : r ∉ ([2, 4, 5, 6, 7] : List Nat) := hro
  have key : ∀ i < n2, ¬c.Rd (b2 + BitVec.ofNat 64 i) := by
    rw [entry_regions] at h2
    match r, h2 with
    | 0, h2 => cases h2; exact fun i hi hr ↦ (he.rd _ hr).2.1 (he.frame_stack hi)
    | 1, h2 => cases h2; exact fun i hi hr ↦ (he.rd _ hr).2.2.1 (inRange_of_lt _ hi)
    | 3, h2 => cases h2; exact fun i hi hr ↦ (he.rd _ hr).2.2.2.1 (inRange_of_lt _ hi)
    | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact absurd (by decide) hro'
    | _ + 8, h2 => simp at h2
  refine apart_of_bytes hn hn2 fun i hi hin ↦ ?_
  obtain ⟨j, hj, hje⟩ := eq_add_of_inRange hin
  exact key i hi (by rw [hje]; exact hrd j hj)

/-- **A runtime symbol's GOT slot is apart from the entry's written regions.** -/
theorem got_apart_entry (he : Entry c) {l : Label} (hl : l ∈ runtimeSyms) {r : Nat}
    (hro : r ∉ entryC.ro) {b2 : BitVec 64} {n2 : Nat}
    (h2 : (entryC.regions (gE c))[r]? = some (b2, n2)) : Apart (gotAddr l) 8 b2 n2 := by
  have hro' : r ∉ ([2, 4, 5, 6, 7] : List Nat) := hro
  rw [entry_regions] at h2
  refine Apart.symm' ?_
  match r, h2 with
  | 0, h2 =>
    cases h2
    exact apart_of_bytes (by decide) (by decide) fun i hi h ↦
      he.rt.2.2.2.2.2 l hl i hi (he.stack_of_frame h)
  | 1, h2 =>
    cases h2
    exact apart_of_bytes (by decide) (by decide) fun i hi h ↦ he.gotApart.1 l hl i hi h
  | 3, h2 =>
    cases h2
    exact apart_of_bytes (by decide) (by decide) fun i hi h ↦ he.gotApart.2 l hl i hi h
  | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact absurd (by decide) hro'
  | _ + 8, h2 => simp at h2

/-- **A scan's new regions** (`8`, `realloc`'s GOT slot, and `9`), from `p ≥ 8` on: `Fresh2`. The
regions below `8` are the entry's, region `8` is read only and not born; region `9` is born and
owned by the run, or read only, not born and read bytes. -/
theorem fresh_scan (he : Entry c) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {p : Nat}
    (hp : 8 ≤ p) (hk : Kept c.m0.dmem d.dmem)
    (hE : ∀ r < 8, (B.regions g')[r]? = (entryC.regions (gE c))[r]?)
    (hro : ∀ r ∈ entryC.ro, r ∈ B.ro) (hlen : (B.regions g').length = 10)
    (h8 : (B.regions g')[8]? = some (gotAddr "realloc", 8)) (h8ro : 8 ∈ B.ro) (h8b : 8 ∉ B.born)
    {b9 : BitVec 64} {n9 : Nat} (h9 : (B.regions g')[9]? = some (b9, n9)) (hn9 : 0 < n9)
    (hm9 : Mapped d.dmem b9 n9) (hnw9 : NoWrap b9 n9)
    (hk9 : (9 ∈ B.born ∧ ∀ i < n9, Out c (b9 + BitVec.ofNat 64 i) ∨
        c.m0.dmem.get? (b9 + BitVec.ofNat 64 i) = none) ∨
      (9 ∉ B.born ∧ 9 ∈ B.ro ∧ ∀ i < n9, c.Rd (b9 + BitVec.ofNat 64 i))) :
    Fresh2 c.m0 d (Out c) B g' p := by
  have hgot : Clean c (gotAddr "realloc") 8 := he.got_clean (by simp [runtimeSyms])
  -- The regions below `8`: the entry's, clean.
  have hold : ∀ r b n, r < 8 → (B.regions g')[r]? = some (b, n) →
      (entryC.regions (gE c))[r]? = some (b, n) := fun r b n hr h ↦ by rw [← hE r hr]; exact h
  have hnot : ∀ r, r ∈ B.ro → r ∉ B.ro → False := fun _ h h' ↦ h' h
  intro r hr b n hb
  have hr89 : r = 8 ∨ r = 9 := by
    by_contra hne
    rw [List.getElem?_eq_none (by omega)] at hb
    cases hb
  rcases hr89 with rfl | rfl
  · rw [h8] at hb
    cases hb
    refine ⟨fun i hi ↦ hk _ (hgot.2.1 i hi), hgot.1, fun r2 b2 n2 hne hb2 hro2 ↦ ?_,
      fun _ ↦ hgot.2.2, fun h ↦ absurd h h8b⟩
    have hr2 : r2 < 8 ∨ r2 = 9 := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hb2
      cases hb2
    rcases hr2 with hr2 | rfl
    · have hro2' : r2 ∉ entryC.ro := fun h ↦ hro2.elim (hnot _ h8ro) (hnot _ (hro _ h))
      exact got_apart_entry he (by simp [runtimeSyms]) hro2' (hold _ _ _ hr2 hb2)
    · rw [h9] at hb2
      cases hb2
      rcases hk9 with ⟨-, hown⟩ | ⟨-, h9ro, -⟩
      · exact Apart.symm' (apart_owned_clean hn9 (by decide) hown hgot)
      · exact hro2.elim (hnot _ h8ro) (hnot _ h9ro) |>.elim
  · rw [h9] at hb
    cases hb
    refine ⟨hm9, hnw9, fun r2 b2 n2 hne hb2 hro2 ↦ ?_, fun hnb i hi ↦ ?_, fun hb9 i hi ↦ ?_⟩
    · have hr2 : r2 < 8 ∨ r2 = 8 := by
        by_contra h
        rw [List.getElem?_eq_none (by omega)] at hb2
        cases hb2
      rcases hr2 with hr2 | rfl
      · have he2 := hold _ _ _ hr2 hb2
        rcases hk9 with ⟨-, hown⟩ | ⟨-, h9ro, hrd⟩
        · exact apart_owned_clean hn9 (entry_pos he2) hown (he.regions_clean he2)
        · have hro2' : r2 ∉ entryC.ro := fun h ↦ hro2.elim (hnot _ h9ro) (hnot _ (hro _ h))
          exact rd_apart_entry he hn9 hrd hro2' he2
      · rw [h8] at hb2
        cases hb2
        rcases hk9 with ⟨-, hown⟩ | ⟨-, h9ro, -⟩
        · exact apart_owned_clean hn9 (by decide) hown hgot
        · exact hro2.elim (hnot _ h9ro) (hnot _ h8ro) |>.elim
    · rcases hk9 with ⟨h9b, -⟩ | ⟨-, -, hrd⟩
      · exact absurd h9b hnb
      · have h := hrd i hi
        exact he.notOut_of (he.rd _ h).2.1 (he.rd _ h).1 (he.rdX _ h).1
    · rcases hk9 with ⟨-, hown⟩ | ⟨h9b, -, -⟩
      · exact hown i hi
      · exact absurd hb9 h9b

/-- **A range inside a block of the run**: data memory, not wrapping, each byte outer memory or not
data memory at the entry. -/
theorem RunAt.sub_owned {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : LeanVM.Protocol.Compile.Sponge} {σc : RtState} {d : MachineData}
    (h : RunAt c lines bl sp σc d) {b0 : BitVec 64} {n0 : Nat} (hb : (b0, n0) ∈ bl) {o n : Nat}
    (hon : o + n ≤ n0) :
    Mapped d.dmem (b0 + BitVec.ofNat 64 o) n ∧ NoWrap (b0 + BitVec.ofNat 64 o) n ∧
      ∀ i < n, Out c (b0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
        c.m0.dmem.get? (b0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = none := by
  have hnw : b0.toNat + n0 ≤ 2 ^ 64 := h.blockNw hb
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [add_add_ofNat]
    exact (h.block_off hb (inRange_of_lt b0 (show o + i < n0 by omega))).2
  · show _ ≤ _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.le_of_lt (by simpa using (b0 + BitVec.ofNat 64 o).isLt)
    · rw [toNat_add_ofNat _ _ (by omega)]
      omega
  · rw [add_add_ofNat]
    rcases (h.blocks _ hb).2 _ (inRange_of_lt b0 (show o + i < n0 by omega)) with h' | h' | h'
    · exact .inl (.inl h')
    · exact .inr (Option.isNone_iff_eq_none.mp h')
    · exact .inl (.inr (.inr (.inr (.inr h'))))

omit [Kraken.Labels] in
/-- **A range inside a slice of read bytes** at the entry: data memory (kept), not wrapping, read
bytes. -/
theorem slice_rd {d : MachineData} (hk : Kept c.m0.dmem d.dmem) {ptr : Nat}
    {xs : List LeanVM.Parameters.E}
    (h : ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.F192At c.Rd) c.m0.dmem ptr xs)
    {o n : Nat} (hon : o + n ≤ 24 * xs.length) :
    Mapped d.dmem (BitVec.ofNat 64 ptr + BitVec.ofNat 64 o) n ∧
      NoWrap (BitVec.ofNat 64 ptr + BitVec.ofNat 64 o) n ∧
      ∀ i < n, c.Rd (BitVec.ofNat 64 ptr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hnw : ptr + 24 * xs.length ≤ 2 ^ 64 := h.2.2.1
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [add_add_ofNat]
    exact hk _ (sliceE_byte h (show o + i < 24 * xs.length by omega)).1
  · show _ ≤ _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.le_of_lt (by simpa using (BitVec.ofNat 64 ptr + BitVec.ofNat 64 o).isLt)
    · rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [add_add_ofNat]
    exact (sliceE_byte h (show o + i < 24 * xs.length by omega)).2

end

end ProverX64V3Clmul.KeccakGkr.Prove
