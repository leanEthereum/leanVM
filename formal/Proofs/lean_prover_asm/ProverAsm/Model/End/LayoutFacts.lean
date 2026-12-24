module

public import ProverAsm.Model.End.Layout
public import ProverAsm.Runtime.Bytes

/-!
# A `Program`'s blocks in other memory

`programBlocks_congr`: the blocks a `Program` owns (`programBlocks`) and its well-formedness
(`ProgramOk`) read only its 216 bytes and memory inside those blocks; in memory that agrees with
these (`Agree`), at another address holding the same 216 bytes, they are the same.
-/

namespace ProverAsm.Model.End

open NativeRustcX64

@[expose] public section

/-- `d'` agrees with `d` on the blocks `B`. -/
def Agree (d d' : DataMem) (B : List HeapBlock) : Prop :=
  ∀ b ∈ B, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)

theorem addr3 (b : BitVec 64) (o i : Nat) :
    b + BitVec.ofNat 64 o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- A word read from `a'` in `d'` and from `a` in `d`, its bytes the same. -/
theorem wordOf_shift {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (h : ∀ t < n, d'.get? (a' + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) :
    ProverAsm.Runtime.wordOf d' a' n = ProverAsm.Runtime.wordOf d a n := by
  unfold ProverAsm.Runtime.wordOf
  congr 1
  exact List.map_congr_left fun t ht ↦ by rw [h t (List.mem_range.mp ht)]

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

theorem arrayBlocks_congr {size ptr n : Nat} {f g : BitVec 64 → List HeapBlock}
    (h : ∀ j < n, f (BitVec.ofNat 64 ptr + BitVec.ofNat 64 (size * j)) =
      g (BitVec.ofNat 64 ptr + BitVec.ofNat 64 (size * j))) :
    arrayBlocks size ptr n f = arrayBlocks size ptr n g :=
  flatMap_congr' fun j hj ↦ h j (List.mem_range.mp hj)

theorem mem_arrayBlocks {size ptr n : Nat} {f : BitVec 64 → List HeapBlock} {j : Nat} (hj : j < n)
    {b : HeapBlock} (hb : b ∈ f (BitVec.ofNat 64 ptr + BitVec.ofNat 64 (size * j))) :
    b ∈ arrayBlocks size ptr n f :=
  List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hb⟩

theorem vecBlock_mem {size cap ptr : Nat} (h : cap ≠ 0) :
    (BitVec.ofNat 64 ptr, size * cap) ∈ vecBlock size cap ptr := by
  simp [vecBlock, h]

section
variable {d d' : DataMem} {B : List HeapBlock}

/-- A word at offset `8 k` of the value at `b.1 + o`, inside a block `b` the memories agree on. -/
theorem Agree.field (h : Agree d d' B) {b : HeapBlock} (hb : b ∈ B) {o k : Nat}
    (hk : o + 8 * k + 8 ≤ b.2) :
    fieldOf d' (b.1 + BitVec.ofNat 64 o) k = fieldOf d (b.1 + BitVec.ofNat 64 o) k := by
  unfold ProverAsm.Model.End.fieldOf
  refine ProverAsm.Runtime.wordOf_congr fun t ht ↦ ?_
  rw [addr3, addr3]
  exact h b hb _ (by omega)

/-- **A word of element `j` of a `Vec`'s buffer the memories agree on**, `j` below its capacity. -/
theorem Agree.efield (h : Agree d d' B) {size cap ptr : Nat} (hm : vecBlock size cap ptr ⊆ B)
    {j : Nat} (hj : j < cap) {k : Nat} (hk : 8 * k + 8 ≤ size) :
    fieldOf d' (BitVec.ofNat 64 ptr + BitVec.ofNat 64 (size * j)) k =
      fieldOf d (BitVec.ofNat 64 ptr + BitVec.ofNat 64 (size * j)) k := by
  have hle := Nat.mul_le_mul_left size (show j + 1 ≤ cap by omega)
  rw [Nat.mul_succ] at hle
  exact Agree.field h (b := (BitVec.ofNat 64 ptr, size * cap)) (hm (vecBlock_mem (by omega)))
    (by dsimp only; omega)

/-- The `u32` at the start of element `j` of a `Vec`'s buffer the memories agree on. -/
theorem Agree.eword4 (h : Agree d d' B) {size cap ptr : Nat} (hm : vecBlock size cap ptr ⊆ B)
    {j : Nat} (hj : j < cap) (hs : 4 ≤ size) :
    ProverAsm.Runtime.wordOf d' (BitVec.ofNat 64 ptr + BitVec.ofNat 64 (size * j)) 4 =
      ProverAsm.Runtime.wordOf d (BitVec.ofNat 64 ptr + BitVec.ofNat 64 (size * j)) 4 := by
  have hle := Nat.mul_le_mul_left size (show j + 1 ≤ cap by omega)
  rw [Nat.mul_succ] at hle
  refine ProverAsm.Runtime.wordOf_congr fun t ht ↦ ?_
  rw [addr3]
  exact h _ (hm (vecBlock_mem (by omega))) _ (by dsimp only; omega)

end

/-- The bucket `i` of `mask + 1` from the table's block. -/
theorem bucket_addr (ctrl : BitVec 64) {i m : Nat} (hi : i ≤ m) :
    ctrl - BitVec.ofNat 64 (32 * (i + 1)) =
      (ctrl - BitVec.ofNat 64 (32 * (m + 1))) + BitVec.ofNat 64 (32 * (m + 1) - 32 * (i + 1)) := by
  have h : BitVec.ofNat 64 (32 * (m + 1)) =
      BitVec.ofNat 64 (32 * (i + 1)) + BitVec.ofNat 64 (32 * (m + 1) - 32 * (i + 1)) := by
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Control byte `i` from the table's block. -/
theorem ctrl_addr (ctrl : BitVec 64) (m i : Nat) :
    ctrl + BitVec.ofNat 64 i =
      (ctrl - BitVec.ofNat 64 (32 * (m + 1))) + BitVec.ofNat 64 (32 * (m + 1) + i) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- **The hint map's blocks and well-formedness in other memory**: its four words the same, the
memories agreeing on its blocks. -/
theorem hints_congr {d d' : DataMem} {B : List HeapBlock} (hag : Agree d d' B)
    {h h' : BitVec 64} (hsub : hintsBlocks d h ⊆ B)
    (hf : ∀ k < 4, fieldOf d' h' k = fieldOf d h k) (hok : HintsTableOk d h) :
    hintsBlocks d' h' = hintsBlocks d h ∧ HintsTableOk d' h' := by
  have hf0 := hf 0 (by decide)
  have hf1 := hf 1 (by decide)
  have hf3 := hf 3 (by decide)
  unfold hintsBlocks HintsTableOk
  unfold HintsTableOk at hok
  rw [hf0, hf1, hf3]
  by_cases hm : fieldOf d h 1 = 0
  · exact ⟨by simp only [hm, ↓reduceIte], fun h ↦ absurd hm h⟩
  obtain ⟨hpow, hal, hcnt, hlen⟩ := hok hm
  simp only [hm, ↓reduceIte]
  -- The table's block.
  have hsub' : ∀ x, x ∈ (fullBuckets d (BitVec.ofNat 64 (fieldOf d h 0)) (fieldOf d h 1)
      (fieldOf d h 3)).flatMap (fun i ↦ bucketBlocks d (BitVec.ofNat 64 (fieldOf d h 0) -
        BitVec.ofNat 64 (32 * (i + 1)))) ++
      [(BitVec.ofNat 64 (fieldOf d h 0) - BitVec.ofNat 64 (32 * (fieldOf d h 1 + 1)),
        33 * (fieldOf d h 1 + 1) + 16)] → x ∈ B := fun x hx ↦ hsub (by
    unfold hintsBlocks
    simp only [hm, ↓reduceIte]
    exact hx)
  generalize BitVec.ofNat 64 (fieldOf d h 0) = ctrl at hsub' hcnt hlen ⊢
  generalize fieldOf d h 1 = m at hsub' hm hpow hcnt hlen ⊢
  have hT : (ctrl - BitVec.ofNat 64 (32 * (m + 1)), 33 * (m + 1) + 16) ∈ B :=
    hsub' _ (List.mem_append_right _ List.mem_cons_self)
  have hfull : ∀ i < m + 1, bucketFull d' ctrl i = bucketFull d ctrl i := fun i hi ↦ by
    unfold bucketFull
    rw [ctrl_addr ctrl m i, hag _ hT _ (by dsimp only; omega)]
  have hfil : (List.range (m + 1)).filter (bucketFull d' ctrl) =
      (List.range (m + 1)).filter (bucketFull d ctrl) :=
    List.filter_congr fun i hi ↦ hfull i (List.mem_range.mp hi)
  have hfb : fullBuckets d' ctrl m (fieldOf d h 3) = fullBuckets d ctrl m (fieldOf d h 3) := by
    unfold fullBuckets
    rw [hfil]
  -- A full bucket's words, and its `Vec<RHint>`.
  have hbk : ∀ i ∈ fullBuckets d ctrl m (fieldOf d h 3), ∀ k < 4,
      fieldOf d' (ctrl - BitVec.ofNat 64 (32 * (i + 1))) k =
        fieldOf d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) k := fun i hi k hk ↦ by
    have him : i < m + 1 := List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hi)).1
    rw [bucket_addr ctrl (show i ≤ m by omega)]
    exact Agree.field hag hT (by dsimp only; omega)
  have hbucket : ∀ i ∈ fullBuckets d ctrl m (fieldOf d h 3),
      bucketBlocks d' (ctrl - BitVec.ofNat 64 (32 * (i + 1))) =
        bucketBlocks d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) := fun i hi ↦ by
    have hsubB : vecBlock 40 (fieldOf d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) 1)
        (fieldOf d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) 2) ⊆ B := fun x hx ↦
      hsub' _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi, by
        unfold bucketBlocks
        exact List.mem_append_right _ hx⟩))
    have hl := (hlen i hi).1
    unfold bucketBlocks
    rw [hbk i hi 1 (by decide), hbk i hi 2 (by decide), hbk i hi 3 (by decide)]
    refine congrArg (· ++ _) (arrayBlocks_congr fun j hj ↦ ?_)
    unfold rhintBlocks
    rw [Agree.eword4 hag hsubB (by omega) (by decide), Agree.efield hag hsubB (by omega) (k := 1) (by decide),
      Agree.efield hag hsubB (by omega) (k := 2) (by decide), Agree.efield hag hsubB (by omega) (k := 3)
        (by decide)]
  refine ⟨?_, fun _ ↦ ⟨hpow, hal, ?_, fun i hi ↦ ?_⟩⟩
  · rw [hfb, flatMap_congr' hbucket]
  · rw [hfil]
    exact hcnt
  · rw [hfb] at hi
    obtain ⟨hl, htag⟩ := hlen i hi
    have hsubB : vecBlock 40 (fieldOf d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) 1)
        (fieldOf d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) 2) ⊆ B := fun x hx ↦
      hsub' _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi, by
        unfold bucketBlocks
        exact List.mem_append_right _ hx⟩))
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [hbk i hi 3 (by decide), hbk i hi 1 (by decide)]
      exact hl
    · rw [hbk i hi 3 (by decide)] at hj
      rw [hbk i hi 2 (by decide), Agree.eword4 hag hsubB (by omega) (by decide)]
      exact htag j hj

/-- `bytecode.blocks`' blocks in other memory: its three words the same, the memories agreeing on
its blocks. -/
theorem bytecode_congr {d d' : DataMem} {B : List HeapBlock} (hag : Agree d d' B)
    {v v' : BitVec 64} (hsub : bytecodeBlocks d v ⊆ B)
    (hf : ∀ k < 3, fieldOf d' v' k = fieldOf d v k) (hlen : fieldOf d v 2 ≤ fieldOf d v 0)
    (hin : ∀ j < fieldOf d v 2,
      fieldOf d (BitVec.ofNat 64 (fieldOf d v 1) + BitVec.ofNat 64 (24 * j)) 2 ≤
        fieldOf d (BitVec.ofNat 64 (fieldOf d v 1) + BitVec.ofNat 64 (24 * j)) 0) :
    bytecodeBlocks d' v' = bytecodeBlocks d v ∧
      fieldOf d' v' 2 ≤ fieldOf d' v' 0 ∧
      ∀ j < fieldOf d' v' 2,
        fieldOf d' (BitVec.ofNat 64 (fieldOf d' v' 1) + BitVec.ofNat 64 (24 * j)) 2 ≤
          fieldOf d' (BitVec.ofNat 64 (fieldOf d' v' 1) + BitVec.ofNat 64 (24 * j)) 0 := by
  rw [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide)]
  have hout : vecBlock 24 (fieldOf d v 0) (fieldOf d v 1) ⊆ B := fun x hx ↦
    hsub (by unfold bytecodeBlocks; exact List.mem_append_right _ hx)
  have ho : ∀ j < fieldOf d v 2, ∀ k < 3,
      fieldOf d' (BitVec.ofNat 64 (fieldOf d v 1) + BitVec.ofNat 64 (24 * j)) k =
        fieldOf d (BitVec.ofNat 64 (fieldOf d v 1) + BitVec.ofNat 64 (24 * j)) k :=
    fun j hj k hk ↦ Agree.efield hag hout (by omega) (by omega)
  refine ⟨?_, hlen, fun j hj ↦ ?_⟩
  · unfold bytecodeBlocks
    rw [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide)]
    refine congrArg (· ++ _) (arrayBlocks_congr fun j hj ↦ ?_)
    have hinner : vecBlock 32
        (fieldOf d (BitVec.ofNat 64 (fieldOf d v 1) + BitVec.ofNat 64 (24 * j)) 0)
        (fieldOf d (BitVec.ofNat 64 (fieldOf d v 1) + BitVec.ofNat 64 (24 * j)) 1) ⊆ B :=
      fun x hx ↦ hsub (by
        unfold bytecodeBlocks
        exact List.mem_append_left _ (mem_arrayBlocks hj (List.mem_append_right _ hx)))
    have hl := hin j hj
    rw [ho j hj 0 (by decide), ho j hj 1 (by decide), ho j hj 2 (by decide)]
    refine congrArg (· ++ _) (arrayBlocks_congr fun i hi ↦ ?_)
    rw [Agree.efield hag hinner (by omega) (k := 1) (by decide),
      Agree.efield hag hinner (by omega) (k := 2) (by decide)]
  · rw [ho j hj 2 (by decide), ho j hj 0 (by decide)]
    exact hin j hj

/-- **A `Program`'s blocks and well-formedness at another address**, holding the same 216 bytes,
in memory that agrees on its blocks. -/
theorem programBlocks_congr {d d' : DataMem} {a a' : BitVec 64}
    (h216 : ∀ i < 216, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hok : ProgramOk d a) (hag : Agree d d' (programBlocks d a)) :
    programBlocks d' a' = programBlocks d a ∧ ProgramOk d' a' := by
  have hF : ∀ o k, o + 8 * k + 8 ≤ 216 →
      fieldOf d' (a' + BitVec.ofNat 64 o) k = fieldOf d (a + BitVec.ofNat 64 o) k :=
    fun o k hk ↦ by
      unfold fieldOf
      refine wordOf_shift fun t ht ↦ ?_
      rw [addr3, addr3, addr3, addr3]
      exact h216 _ (by omega)
  have hF0 : ∀ k, 8 * k + 8 ≤ 216 → fieldOf d' a' k = fieldOf d a k := fun k hk ↦ by
    unfold fieldOf
    refine wordOf_shift fun t ht ↦ ?_
    rw [addr3, addr3]
    exact h216 _ (by omega)
  obtain ⟨hhok, hfn, hbl, hbin⟩ := hok
  have hsubH : hintsBlocks d (a + BitVec.ofNat 64 72) ⊆ programBlocks d a := fun x hx ↦ by
    simp only [programBlocks, List.mem_append]
    simp [hx]
  have hsubC : bytecodeBlocks d (a + BitVec.ofNat 64 152) ⊆ programBlocks d a := fun x hx ↦ by
    simp only [programBlocks, List.mem_append]
    simp [hx]
  have hsubF : vecBlock 32 (fieldOf d a 3) (fieldOf d a 4) ⊆ programBlocks d a := fun x hx ↦ by
    simp only [programBlocks, List.mem_append]
    simp [hx]
  obtain ⟨hH, hHok⟩ := hints_congr hag hsubH (fun k hk ↦ hF 72 k (by omega)) hhok
  obtain ⟨hC, hC1, hC2⟩ := bytecode_congr hag hsubC (fun k hk ↦ hF 152 k (by omega)) hbl hbin
  refine ⟨?_, hHok, by rw [hF0 5 (by omega), hF0 3 (by omega)]; exact hfn, hC1, hC2⟩
  unfold programBlocks
  rw [hH, hC, hF0 0 (by omega), hF0 1 (by omega), hF0 3 (by omega), hF0 4 (by omega),
    hF0 5 (by omega), hF0 6 (by omega), hF0 7 (by omega), hF0 16 (by omega), hF0 17 (by omega)]
  rw [arrayBlocks_congr (g := fun e ↦ vecBlock 1 (fieldOf d e 0) (fieldOf d e 1)) fun j hj ↦ by
    rw [Agree.efield hag hsubF (by omega) (k := 0) (by decide),
      Agree.efield hag hsubF (by omega) (k := 1) (by decide)]]

end

end ProverAsm.Model.End
