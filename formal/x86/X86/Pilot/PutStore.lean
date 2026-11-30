module

public import X86.Pilot.PutDefs
public import X86.Pilot.ExecScalarsCongr
import all Kraken.Mem

/-!
# `Mem::put`: `store`'s effect on the decoded memory

`memOf_ensure`: `at`'s growth (`Grown`, `used` raised to `cell + 1`, the rest of the footprint kept) is
`MemW.ensure` on the decoded memory: old pages keep their bytes, new pages are zero, which decodes to
`Cell::UNWRITTEN`.
-/

namespace X86.Pilot.PutStore

open X86 X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCongr

@[expose] public section

/-- The decoder's footprint but the pages' header, `used`, the array and the pages: the rest of the header, the
links' table and the elements of `chains`, `edges` and `unwritten_reads`, as `(base, length)`. -/
def restL (d : DataMem) (M : BitVec 64) : List (BitVec 64 × Nat) :=
  [(at' M 24, 104), (at' M 136, 8), (GPowX.mP d (at' M 24), 24 * GPowX.mN d (at' M 24)),
    (ptrAt d (at' M 56), 8 * lenAt d (at' M 56)), (ptrAt d (at' M 80), 8 * lenAt d (at' M 80)),
    (ptrAt d (at' M 104), 4 * lenAt d (at' M 104))]

/-- A byte of `restL`. -/
def Rest (d : DataMem) (M : BitVec 64) (q : BitVec 64) : Prop :=
  ∃ b ∈ restL d M, ∃ i < b.2, q = b.1 + BitVec.ofNat 64 i

/-- `n` zero bytes read as zero. -/
theorem wordN_zero {d : DataMem} {a : BitVec 64} {n : Nat} (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    wordN d a n = 0 := by
  unfold wordN Mem.loadInt Mem.loadBytes
  rw [List.map_congr_left fun i hi => h i (List.mem_range.mp hi)]
  have e1 : ∀ k, ((List.range k).map fun _ => (some (0 : UInt8))) = List.replicate k (some 0) := fun k => by
    rw [List.map_const', List.length_range]
  have e2 : ∀ k, (List.replicate k (some (0 : UInt8))).mapM id = some (List.replicate k 0) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, List.mapM_cons, ih]
  have e3 : ∀ k, Int.ofBytes (List.replicate k 0) = 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Int.ofBytes, List.replicate_succ, List.foldr_cons] at ih ⊢
      rw [ih]; rfl
  rw [e1, e2, Option.map_some, e3]
  rfl

theorem word_zero {d : DataMem} {a : BitVec 64} (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    word d a = 0 := wordN_zero h

/-- A cell of zero bytes decodes to `Cell::UNWRITTEN`. -/
theorem cellOf_zero {d : DataMem} {a : BitVec 64} (h : ∀ i < 24, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    cellOf d a = .unw := by
  have hs : ∀ o n, o + n ≤ 24 → ∀ i < n, d.get? (at' a o + BitVec.ofNat 64 i) = some 0 := fun o n hon i hi => by
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (by omega)
  unfold cellOf u32
  rw [word_zero fun i hi => h i (by omega), word_zero (hs 8 8 (by decide)), wordN_zero (hs 16 4 (by decide)),
    wordN_zero (hs 20 1 (by decide))]
  rfl

variable {d0 d : DataMem} {M : BitVec 64}

theorem rest_agree (hR : ∀ q, Rest d0 M q → d.get? q = d0.get? q) :
    Agree d0 d (at' M 24) 104 ∧ Agree d0 d (at' M 136) 8 ∧
      Agree d0 d (GPowX.mP d0 (at' M 24)) (24 * GPowX.mN d0 (at' M 24)) ∧
      Agree d0 d (ptrAt d0 (at' M 56)) (8 * lenAt d0 (at' M 56)) ∧
      Agree d0 d (ptrAt d0 (at' M 80)) (8 * lenAt d0 (at' M 80)) ∧
      Agree d0 d (ptrAt d0 (at' M 104)) (4 * lenAt d0 (at' M 104)) :=
  ⟨fun i hi => hR _ ⟨_, (.head _), i, hi, rfl⟩,
    fun i hi => hR _ ⟨_, (.tail _ (.head _)), i, hi, rfl⟩,
    fun i hi => hR _ ⟨_, (.tail _ (.tail _ (.head _))), i, hi, rfl⟩,
    fun i hi => hR _ ⟨_, (.tail _ (.tail _ (.tail _ (.head _)))), i, hi, rfl⟩,
    fun i hi => hR _ ⟨_, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), i, hi, rfl⟩,
    fun i hi => hR _ ⟨_, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), i, hi, rfl⟩⟩

theorem hdr_eqs (h : Agree d0 d (at' M 24) 104) :
    ptrAt d (at' M 56) = ptrAt d0 (at' M 56) ∧ lenAt d (at' M 56) = lenAt d0 (at' M 56) ∧
      ptrAt d (at' M 80) = ptrAt d0 (at' M 80) ∧ lenAt d (at' M 80) = lenAt d0 (at' M 80) ∧
      ptrAt d (at' M 104) = ptrAt d0 (at' M 104) ∧ lenAt d (at' M 104) = lenAt d0 (at' M 104) := by
  rw [← at_add M 24 32, ← at_add M 24 56, ← at_add M 24 80]
  exact ⟨ptr_eq h (by decide), len_eq h (by decide), ptr_eq h (by decide), len_eq h (by decide),
    ptr_eq h (by decide), len_eq h (by decide)⟩

variable [X86.AllocModel]

/-- A cell's decoding through `at`'s growth. -/
theorem cell_grown (hg : Grown d0 d M) (c : Nat) :
    (if c / 65536 < lenAt d M then cellOf d (cellAddr d M c) else .unw) =
      (if c / 65536 < lenAt d0 M then cellOf d0 (cellAddr d0 M c) else .unw) := by
  have hr : c % 65536 < 65536 := Nat.mod_lt _ (by decide)
  by_cases h0 : c / 65536 < lenAt d0 M
  · have h1 : c / 65536 < lenAt d M := Nat.lt_of_lt_of_le h0 hg.le
    simp only [h0, h1, ↓reduceIte]
    unfold cellAddr
    rw [hg.ptr _ h0]
    exact cellOf_congr (Agree.sub (fun i hi => hg.bytes _ h0 i hi) (o := 24 * (c % 65536)) (k := 24) (by omega))
  · simp only [h0, ↓reduceIte]
    by_cases h1 : c / 65536 < lenAt d M
    · simp only [h1, ↓reduceIte]
      refine cellOf_zero fun i hi => ?_
      unfold cellAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hg.zero _ (by omega) h1 _ (by omega)
    · simp only [h1, ↓reduceIte]

/-- **`at`'s growth is `MemW.ensure`** on the decoded memory. -/
theorem memOf_ensure (hg : Grown d0 d M) {c : Nat} (hu : usedAt d M = max (usedAt d0 M) (c + 1))
    (hR : ∀ q, Rest d0 M q → d.get? q = d0.get? q) : memOf d M = (memOf d0 M).ensure c := by
  obtain ⟨a24, a136, aT, a56, a80, a104⟩ := rest_agree hR
  obtain ⟨p56, l56, p80, l80, p104, l104⟩ := hdr_eqs a24
  have hk := mapOf_congr (fun i hi => a24 i (by omega)) aT
  have hc : ExecScalarsDec.u32 d (at' M 136) = ExecScalarsDec.u32 d0 (at' M 136) := by
    unfold ExecScalarsDec.u32
    rw [Agree.wdN a136 (by decide)]
  unfold memOf MemW.ensure
  rw [hu, hc, hk, p56, l56, p80, l80, p104, l104, u32s_congr a104]
  congr 1
  · funext c'
    exact cell_grown hg c'
  · funext i
    exact pairAt_congr a56 i
  · funext i
    exact pairAt_congr a80 i

end

end X86.Pilot.PutStore
