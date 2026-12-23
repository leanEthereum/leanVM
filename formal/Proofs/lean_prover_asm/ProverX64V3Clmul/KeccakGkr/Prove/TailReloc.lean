module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailOpenStep

/-!
# Layouts moved to another address

The layer loop copies `prove_layer`'s result into the claim (`memcpy` of a `Claim`'s 456 bytes),
and before `open`'s call moves `eq`'s `Vec` and the `AtInstance` within the frame. A `Vec<F192>`
whose header (24 bytes) moves keeps its elements, which lie in its block (`vecEAt_reloc`); a
`Claim` whose 456 bytes move keeps its point and its weights, in its blocks (`claimAt_reloc`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement (VecEAt SliceAt KAt F192At NatAt at')

@[expose] public section

variable {R R' : BitVec 64 → Prop} {d d' : DataMem}

/-- A number whose own bytes moved from `x` to `x'`. -/
theorem natAt_shift {x x' : BitVec 64} {n v : Nat} (h : NatAt R d x n v)
    (hm : ∀ i < n, R' (at' x' i) ∧ d'.get? (at' x' i) = d.get? (at' x i)) : NatAt R' d' x' n v := by
  have hl : (ProverAsm.Statement.leBytes n v).length = n := by
    simp [ProverAsm.Statement.leBytes]
  exact ⟨h.1, fun i hi ↦ ((hm i (by omega)).2).trans (h.2.1 i hi), fun i hi ↦ (hm i (by omega)).1⟩

/-- A number whose own bytes are kept. -/
theorem natAt_on {x : BitVec 64} {n v : Nat} (h : NatAt R d x n v)
    (hm : ∀ i < n, R' (at' x i) ∧ d'.get? (at' x i) = d.get? (at' x i)) : NatAt R' d' x n v :=
  natAt_shift h hm

/-- `F192` whose own 24 bytes are kept. -/
theorem f192At_on {x : BitVec 64} {e : LeanVM.Parameters.E} (h : F192At R d x e)
    (hm : ∀ i < 24, R' (x + BitVec.ofNat 64 i) ∧
      d'.get? (x + BitVec.ofNat 64 i) = d.get? (x + BitVec.ofNat 64 i)) : F192At R' d' x e := by
  refine ⟨natAt_on h.1 fun i hi ↦ ?_, natAt_on h.2.1 fun i hi ↦ ?_, natAt_on h.2.2 fun i hi ↦ ?_⟩
  · exact hm i (by omega)
  · rw [at', at', add_add_ofNat]; exact hm _ (by omega)
  · rw [at', at', add_add_ofNat]; exact hm _ (by omega)

/-- `F192` whose 24 bytes moved from `x` to `x'`. -/
theorem f192At_shift {x x' : BitVec 64} {e : LeanVM.Parameters.E} (h : F192At R d x e)
    (hm : ∀ i < 24, R' (x' + BitVec.ofNat 64 i) ∧
      d'.get? (x' + BitVec.ofNat 64 i) = d.get? (x + BitVec.ofNat 64 i)) : F192At R' d' x' e := by
  refine ⟨natAt_shift h.1 fun i hi ↦ ?_, natAt_shift h.2.1 fun i hi ↦ ?_,
    natAt_shift h.2.2 fun i hi ↦ ?_⟩
  · exact hm i (by omega)
  · rw [at', at', at', at', add_add_ofNat, add_add_ofNat]; exact hm _ (by omega)
  · rw [at', at', at', at', add_add_ofNat, add_add_ofNat]; exact hm _ (by omega)

/-- A word whose bytes moved from `x` to `x'`. -/
theorem wordAt_shift {x x' : BitVec 64} {n v : Nat} (h : WordAt d x n v)
    (hm : ∀ i < n, d'.get? (x' + BitVec.ofNat 64 i) = d.get? (x + BitVec.ofNat 64 i)) :
    WordAt d' x' n v := by
  refine ⟨fun i hi ↦ by rw [hm i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [hm i (List.mem_range.mp hi)]

theorem ofNat_toNat_add (x : BitVec 64) (k : Nat) :
    BitVec.ofNat 64 (x.toNat + k) = x + BitVec.ofNat 64 k := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A `Vec<F192>` whose header moved** from `a` to `a'`: its elements lie in its block `b` (the
capacity and the buffer the header's words), kept. -/
theorem vecEAt_reloc {a a' : BitVec 64} {xs : List LeanVM.Parameters.E} {b : BitVec 64 × Nat}
    (h : VecEAt R d a xs) (h0 : WordAt d a 8 b.2) (h1 : WordAt d (a + 8#64) 8 b.1.toNat)
    (hhd : ∀ i < 24, R' (a' + BitVec.ofNat 64 i) ∧
      d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hblk : ∀ p, InRange b.1 (24 * b.2) p → R' p ∧ d'.get? p = d.get? p) :
    VecEAt R' d' a' xs := by
  obtain ⟨cap, ptr, hc, hp, hl, hlc, hcap, hne, hal, hnw, hel⟩ := h
  have hcb : cap = b.2 := (wordAt_of_natAt hc).2.symm.trans h0.2
  have hpb : ptr = b.1.toNat := (wordAt_of_natAt hp).2.symm.trans h1.2
  have hsh : ∀ o, o + 8 ≤ 24 → ∀ i < 8, R' (at' (at' a' o) i) ∧
      d'.get? (at' (at' a' o) i) = d.get? (at' (at' a o) i) := fun o ho i hi ↦ by
    simp only [at', add_add_ofNat]; exact hhd _ (by omega)
  refine ⟨cap, ptr, natAt_shift hc fun i hi ↦ ?_, natAt_shift hp (hsh 8 (by norm_num)),
    natAt_shift hl (hsh 16 (by norm_num)), hlc, hcap, hne, hal, hnw, fun i hi ↦ ?_⟩
  · simp only [at']; exact hhd _ (by omega)
  · refine f192At_on (hel i hi) fun j hj ↦ hblk _ ?_
    have hb1 : b.1 = BitVec.ofNat 64 ptr := by rw [hpb]; simp
    rw [hb1, BitVec.ofNat_add, add_add_ofNat]
    exact inRange_of_lt _ (by rw [← hcb]; nlinarith)

/-- **A `Vec<[F192; 2]>` whose header moved** from `a` to `a'`: its elements lie in its block `b`
(`48` bytes an entry), kept. -/
theorem pairVecEAt_reloc {a a' : BitVec 64} {xs : List LeanVM.Parameters.E} {b : BitVec 64 × Nat}
    (h : PairVecEAt R d a xs) (h0 : WordAt d a 8 b.2) (h1 : WordAt d (a + 8#64) 8 b.1.toNat)
    (hhd : ∀ i < 24, R' (a' + BitVec.ofNat 64 i) ∧
      d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hblk : ∀ p, InRange b.1 (48 * b.2) p → R' p ∧ d'.get? p = d.get? p) :
    PairVecEAt R' d' a' xs := by
  obtain ⟨cap, ptr, hc, hp, hl, hev, hlc, hcap, hne, hal, hnw, hel⟩ := h
  have hcb : cap = b.2 := (wordAt_of_natAt hc).2.symm.trans h0.2
  have hpb : ptr = b.1.toNat := (wordAt_of_natAt hp).2.symm.trans h1.2
  have hsh : ∀ o, o + 8 ≤ 24 → ∀ i < 8, R' (at' (at' a' o) i) ∧
      d'.get? (at' (at' a' o) i) = d.get? (at' (at' a o) i) := fun o ho i hi ↦ by
    simp only [at', add_add_ofNat]; exact hhd _ (by omega)
  refine ⟨cap, ptr, natAt_shift hc fun i hi ↦ ?_, natAt_shift hp (hsh 8 (by norm_num)),
    natAt_shift hl (hsh 16 (by norm_num)), hev, hlc, hcap, hne, hal, hnw, fun i hi ↦ ?_⟩
  · simp only [at']; exact hhd _ (by omega)
  · refine f192At_on (hel i hi) fun j hj ↦ hblk _ ?_
    have hb1 : b.1 = BitVec.ofNat 64 ptr := by rw [hpb]; simp
    rw [hb1, BitVec.ofNat_add, add_add_ofNat]
    exact inRange_of_lt _ (by rw [← hcb]; omega)

/-- The 456 bytes of a `Claim` and its blocks: its layouts' read set. -/
abbrev ClaimR (a : BitVec 64) (pb wb : BitVec 64 × Nat) (p : BitVec 64) : Prop :=
  InRange a 456 p ∨ InRegions (claimBlocks pb wb) p

theorem vecBlock_claim {pb wb : BitVec 64 × Nat} {p : BitVec 64}
    (h : InRange pb.1 (24 * pb.2) p) : InRegions (claimBlocks pb wb) p := by
  refine ⟨vecBlock pb, ?_, h⟩
  have : pb.2 ≠ 0 := fun h0 ↦ by simp [InRange, h0] at h
  simp [claimBlocks, this]

theorem vecBlock_claim' {pb wb : BitVec 64 × Nat} {p : BitVec 64}
    (h : InRange wb.1 (24 * wb.2) p) : InRegions (claimBlocks pb wb) p := by
  refine ⟨vecBlock wb, ?_, h⟩
  have : wb.2 ≠ 0 := fun h0 ↦ by simp [InRange, h0] at h
  simp [claimBlocks, this]

/-- **A `Claim` whose 456 bytes moved** from `a` to `a'` (aligned to `8`, not wrapping), its blocks
kept. -/
theorem claimAt_reloc {a a' : BitVec 64} {pb wb : BitVec 64 × Nat}
    {cl : LeanVM.Protocol.Verifier.KeccakClaim} (h : ClaimAt (ClaimR a pb wb) d a pb wb cl)
    (hal : a'.toNat % 8 = 0) (hnw : a'.toNat + 456 ≤ 2 ^ 64)
    (hhd : ∀ i < 456, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hblk : ∀ p, InRegions (claimBlocks pb wb) p → d'.get? p = d.get? p) :
    ClaimAt (ClaimR a' pb wb) d' a' pb wb cl := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hR : ∀ i < 456, ClaimR a' pb wb (a' + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (inRange_of_lt _ hi)
  have hsh : ∀ o, ∀ i, o + i < 456 → ClaimR a' pb wb (at' a' o + BitVec.ofNat 64 i) ∧
      d'.get? (at' a' o + BitVec.ofNat 64 i) = d.get? (at' a o + BitVec.ofNat 64 i) :=
    fun o i hi ↦ by simp only [at', add_add_ofNat]; exact ⟨hR _ hi, hhd _ hi⟩
  have h24 : ∀ x : BitVec 64, at' x 24 + 8#64 = at' x 32 := fun x ↦ by
    show x + BitVec.ofNat 64 24 + BitVec.ofNat 64 8 = x + BitVec.ofNat 64 32
    rw [add_add_ofNat]
  have h3' : WordAt d (at' a 24 + 8#64) 8 wb.1.toNat := by rw [h24]; exact h6
  have h72 : ∀ (x : BitVec 64) (i j : Nat), BitVec.ofNat 64 ((at' x 72).toNat + 24 * i) +
      BitVec.ofNat 64 j = x + BitVec.ofNat 64 (72 + 24 * i + j) := fun x i j ↦ by
    rw [ofNat_toNat_add, at', add_add_ofNat, add_add_ofNat, Nat.add_assoc]
  have ha72 : (at' a' 72).toNat = a'.toNat + 72 := by
    simp only [at', BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨vecEAt_reloc h1 h2 h3 (fun i hi ↦ ⟨hR i (by omega), hhd i (by omega)⟩)
      fun p hp ↦ ⟨.inr (vecBlock_claim hp), hblk p (vecBlock_claim hp)⟩,
    wordAt_shift h2 fun i hi ↦ hhd i (by omega),
    wordAt_shift h3 fun i hi ↦ by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat, add_add_ofNat]
      exact hhd _ (by omega),
    vecEAt_reloc h4 h5 h3' (fun i hi ↦ hsh 24 i (by omega))
      fun p hp ↦ ⟨.inr (vecBlock_claim' hp), hblk p (vecBlock_claim' hp)⟩,
    wordAt_shift h5 fun i hi ↦ (hsh 24 i (by omega)).2,
    wordAt_shift h6 fun i hi ↦ (hsh 32 i (by omega)).2,
    f192At_shift h7 fun i hi ↦ hsh 48 i (by omega), h8,
    ⟨by rw [ha72]; omega, by rw [ha72]; omega, by rw [ha72, h8]; omega, fun i hi ↦ ?_⟩⟩
  have hi16 : i < 16 := h8 ▸ hi
  refine f192At_shift (h9.2.2.2 i hi) fun j hj ↦ ?_
  rw [h72, h72]
  exact ⟨hR _ (by omega), hhd _ (by omega)⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
