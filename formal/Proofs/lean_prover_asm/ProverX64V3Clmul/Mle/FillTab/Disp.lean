module

public import ProverX64V3Clmul.Mle.FillTab.Contract
public import ProverAsm.Runtime.FirstDispatch

/-!
# The dispatch's shared memory across a change of memory

`DispAt X σ lines d` survives a change of memory that keeps the dispatch's shared bytes
(`Disp.Shared`) and mapped memory, to a runtime state `σ'` that owns none of them and keeps the
scratches' lines live (`DispAt.of_agree`). `Disp.W` and `Disp.Shared` read only the workers'
array: they are the same in memory that agrees there (`Disp.W_congr`, `Disp.shared_congr`).
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime

public section

variable [Kraken.Labels]

/-- `W` reads only the workers' array. -/
theorem Disp.W_congr {X : Disp} {lines : Nat → BitVec 64 × Nat} {d d' : DataMem}
    (h : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → d'.get? q = d.get? q)
    (q : BitVec 64) : X.W lines d' q ↔ X.W lines d q := by
  unfold Disp.W
  by_cases hT : 2 ≤ X.T
  · rw [poolMem_congr (h hT) q]
  · simp only [hT, false_and, false_or]

/-- `Shared` reads only the workers' array. -/
theorem Disp.shared_congr {X : Disp} {lines : Nat → BitVec 64 × Nat} {d d' : DataMem}
    (h : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → d'.get? q = d.get? q)
    (q : BitVec 64) : X.Shared lines d' q ↔ X.Shared lines d q := by
  unfold Disp.Shared
  rw [Disp.W_congr h q]

/-- The workers' array, with two threads, is shared. -/
theorem Disp.shared_of_array {X : Disp} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (hT : 2 ≤ X.T) {q : BitVec 64} (h : InRange X.wp (workerBytes * X.T) q) : X.Shared lines d q :=
  .inl (.inl ⟨hT, .inr (.inl h)⟩)

/-- **The dispatch's shared memory survives** a change of memory that keeps mapped memory mapped
and the shared bytes, to a runtime state that owns none of them and keeps the scratches' lines
live. -/
theorem DispAt.of_agree {X : Disp} {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat}
    {d d' : DataMem} (h : DispAt X σ lines d) (hk : Kept d d')
    (hag : ∀ q, X.Shared lines d q → d'.get? q = d.get? q)
    (hown : ∀ q, X.Shared lines d q → ¬ σ'.own q)
    (hlive : ∀ i < X.T, 0 < (lines i).2 → lineBlock (lines i) ∈ σ'.live) :
    DispAt X σ' lines d' := by
  -- The workers' array agrees, with two threads; with fewer it is empty or not read.
  have harr : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → d'.get? q = d.get? q :=
    fun hT q hq ↦ hag q (Disp.shared_of_array hT hq)
  have hsh : ∀ q, X.Shared lines d' q ↔ X.Shared lines d q := Disp.shared_congr harr
  have hw : ∀ q, X.W lines d' q ↔ X.W lines d q := Disp.W_congr harr
  have hpb : ∀ q, PubBytes X.it X.cell q → X.Shared lines d q := fun q hq ↦ .inr (.inl hq)
  refine ⟨h.pub.of_agree (fun q hq ↦ hag q (hpb q hq)) (hown _ (hpb _ (.inr (.inl
      (inRange_add (a := X.it) (n := 1) (i := 0) (by decide) (by decide) |> fun h ↦ by rwa [BitVec.add_zero] at h))))),
    fun hT ↦ (h.pool hT).of_agree (fun q hq ↦ hag q (hq.elim (fun h ↦ .inl (.inl ⟨hT, h⟩))
      fun h ↦ hpb q (.inl h))) fun q hq ↦ hown q (.inl (.inl ⟨hT, hq⟩)),
    fun i hi ↦ ?_, ?_, ?_, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, ?_⟩
  · obtain ⟨hs, hl, hd, hc⟩ := h.tls i hi
    have hcell : ∀ q, InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q → X.Shared lines d q :=
      fun q hq ↦ .inr (.inr (.inr (.inl ⟨i, hi, hq⟩)))
    refine ⟨hs.of_sameOutside hk (R := fun q ↦ ¬ X.Shared lines d q)
        (fun q hq ↦ hag q (Classical.not_not.mp hq)) fun j hj _ hR ↦
        hR (hcell _ (inRange_add (by decide) hj)),
      hlive i hi, hd, fun q hq ↦ hown q (hcell q hq)⟩
  · obtain ⟨h1, h2, h3⟩ := h.tlsIdx
    have hti : ∀ j < 16, X.Shared lines d (addrOf inTaskTlsIndex + BitVec.ofNat 64 j) :=
      fun j hj ↦ .inr (.inr (.inl (inRange_add (by decide) hj)))
    refine ⟨h1.of_agree fun j hj ↦ ?_, fun j hj ↦ hk _ (h2 j hj), h3⟩
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact hag _ (hti _ (by omega))
  · obtain ⟨⟨h0, h8, h16, h24, h32, h40⟩, hnw⟩ := h.vt
    have hv : ∀ (o : Nat) {v : Nat}, o + 8 ≤ 48 →
        WordAt d (addrOf vtLabel + BitVec.ofNat 64 o) 8 v →
        WordAt d' (addrOf vtLabel + BitVec.ofNat 64 o) 8 v := fun o _ ho hwd ↦
      hwd.of_agree fun j hj ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hag _ (.inr (.inr (.inr (.inr (.inl (inRange_add (by decide) (by omega)))))))
    refine ⟨⟨?_, hv 8 (by decide) h8, hv 16 (by decide) h16, hv 24 (by decide) h24,
      hv 32 (by decide) h32, hv 40 (by decide) h40⟩, hnw⟩
    have := hv 0 (by decide) (show WordAt d (addrOf vtLabel + BitVec.ofNat 64 0) 8 0 by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · obtain ⟨h1, h2, h3⟩ := h.const
    exact ⟨h1.of_agree fun j hj ↦ hag _ (.inr (.inr (.inr (.inr (.inr
      (inRange_add (by decide) hj)))))), h2, h3⟩
  · rw [hsh] at hq
    exact ⟨hown q hq, (h.own q hq).2⟩
  · rw [hsh] at hq
    exact hk q (h.mapped q hq)
  · rw [hw] at hq
    exact h.apart q hq
  · exact h.constCell

end

end ProverX64V3Clmul.Mle.FillTab
