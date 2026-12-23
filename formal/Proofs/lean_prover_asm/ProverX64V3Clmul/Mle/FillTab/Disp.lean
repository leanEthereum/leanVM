module

public import ProverX64V3Clmul.Mle.FillTab.Contract
public import ProverAsm.Runtime.FirstDispatch
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Mle.EqTabSer.Proof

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

/-- `Fixed` reads only the workers' array. -/
theorem Disp.fixed_congr {X : Disp} {d d' : DataMem}
    (h : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → d'.get? q = d.get? q)
    (q : BitVec 64) : X.Fixed d' q ↔ X.Fixed d q := by
  unfold Disp.Fixed
  by_cases hT : 2 ≤ X.T
  · rw [poolMem_congr (h hT) q]
  · simp only [hT, false_and, false_or]

/-- The shared bytes are the fixed ones and the scratches' lines. -/
theorem Disp.shared_iff {X : Disp} {lines : Nat → BitVec 64 × Nat} {d : DataMem} {q : BitVec 64} :
    X.Shared lines d q ↔ X.Fixed d q ∨
      ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := by
  unfold Disp.Shared Disp.W Disp.Fixed
  constructor
  · rintro ((h | h | h) | h | h | h | h | h)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr h
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr h))))))
  · rintro ((h | h | h | h | h | h | h) | h)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inl (.inr (.inr h))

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
    fun i hi ↦ ?_, ?_, ?_, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, ?_, ?_⟩
  · obtain ⟨hs, hl, hd, hc⟩ := h.tls i hi
    have hcell : ∀ q, InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q → X.Shared lines d q :=
      fun q hq ↦ .inr (.inr (.inr (.inl ⟨i, hi, hq⟩)))
    refine ⟨hs.of_sameOutside hk (R := fun q ↦ ¬ X.Shared lines d q)
        (fun q hq ↦ hag q (Classical.not_not.mp hq)) fun j hj _ hR ↦
        hR (hcell _ (inRange_add (by decide) hj)),
      hlive i hi, hd, fun q hq ↦ ⟨hown q (hcell q hq), (hc q hq).2⟩⟩
  · obtain ⟨h1, h2, h3⟩ := h.tlsIdx
    have hti : ∀ j < 16, X.Shared lines d (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 j) :=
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
  · intro i hi q hq hf
    exact h.linesApart i hi q hq ((Disp.fixed_congr harr q).mp hf)
  · exact h.constCell

/-- A byte of a run apart from the GOT is apart from it. -/
theorem gotApart_byte {a : BitVec 64} {n j : Nat} (h : GotApart a n) (hnw : NoWrap a n)
    (hj : j < n) : GotApart (a + BitVec.ofNat 64 j) 1 := fun l hl i hi hin ↦
  h l hl i hi (by rw [eq_of_inRange_one hin]; exact EqTabSer.inRange_add hnw hj)

omit [Kraken.Labels] in
theorem inRange_self (x : BitVec 64) : InRange x 1 x := by
  unfold InRange
  simp

/-- **The dispatch's shared memory after a step of the runtime and a dispatch** that may regrow
the scratches' lines and rewrite the pool's memory: memory kept mapped, the fixed shared bytes but
the pool's memory kept, the workers' array kept, the pool between two dispatches again, the runtime
at `σ'` owning none of them, the scratches in place with lines `lines'` made of the memory the
runtime could change (`RtMem`), live and apart from the runtime's memory and its GOT slots. -/
theorem DispAt.of_step_pool {X : Disp} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
    {d d' : DataMem} (h : DispAt X σ lines d) (hk : Kept d d')
    (hag : ∀ q, X.Fixed d q → ¬ (2 ≤ X.T ∧ PoolMem X.p X.wp X.T d q) → d'.get? q = d.get? q)
    (harr : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → d'.get? q = d.get? q)
    (hpa : 2 ≤ X.T → PoolAt X.p X.wp X.T d')
    (hown : ∀ q, X.Fixed d q → ¬ σ'.own q)
    (htls : TlsScratch σ' X.T X.tbs X.off lines' d')
    (hnl : ∀ i < X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      RtMem σ X.T lines d q)
    (hla : LiveApart σ' d') (hgs : GotSlots σ' d') : DispAt X σ' lines' d' := by
  have hfix : ∀ q, X.Fixed d q → X.Shared lines d q := fun q hq ↦ Disp.shared_iff.mpr (.inl hq)
  -- The fixed bytes besides the pool's memory are none of it.
  have hap : ∀ q, (2 ≤ X.T ∧ PoolMem X.p X.wp X.T d q) → ¬ Statics q ∧ ¬ InRange X.cell 8 q ∧
      ¬ InRange (addrOf inTaskTlsIndexLabel) 16 q ∧ ¬ InRange (addrOf vtLabel) 48 q ∧
      ¬ InRange (addrOf fillConst) 32 q := fun q hm ↦
    have ha := h.apart q (.inl hm)
    ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2⟩
  have hfc : ∀ q, X.Fixed d' q ↔ X.Fixed d q := Disp.fixed_congr harr
  -- A new line's byte is none of the fixed bytes.
  have hnew : ∀ i < X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      ¬ X.Fixed d q := fun i hi q hq hf ↦ by
    rcases hnl i hi q hq with h' | h' | ⟨j, hj, h'⟩
    · exact (h.own q (hfix q hf)).1 h'
    · exact KeccakGkr.not_isNone_of_isSome (h.mapped q (hfix q hf)) h'
    · exact h.linesApart j hj q h' hf
  -- A new line's byte is a live block's.
  have hlive : ∀ i < X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      ¬ σ'.own q ∧ GotApart q 1 ∧ (d'.get? q).isSome := fun i hi q hq ↦ by
    have hpos : 0 < (lines' i).2 := by
      unfold InRange lineBlock lineBytes at hq; simp only at hq
      rcases Nat.eq_zero_or_pos (lines' i).2 with h0 | h0
      · rw [h0] at hq; omega
      · exact h0
    have hb := (htls i hi).2.1 hpos
    obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hq
    exact ⟨hla.1 _ hb j hj, gotApart_byte (hgs.2.1 _ hb) (hla.2.2 _ hb).2.1 hj, (hla.2.2 _ hb).1 j hj⟩
  have hpb : ∀ q, PubBytes X.it X.cell q → X.Fixed d q := fun q hq ↦ .inr (.inr (.inl hq))
  refine ⟨h.pub.of_agree (fun q hq ↦ hag q (hpb q hq) fun hm ↦ by
      rcases hq with hs | hi | hc
      · exact (hap q hm).1 hs
      · exact (h.pool hm.1).itApart (eq_of_inRange_one hi ▸ hm.2)
      · exact (hap q hm).2.1 hc) (hown _ (.inr (.inl (inRange_self _)))),
    fun hT ↦ (h.pool hT).of_pool (hpa hT) (harr hT) fun q hq ↦ hown q (.inl ⟨hT, hq⟩),
    htls, ?_, ?_, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun i hi q hq hf ↦ ?_, h.constCell⟩
  · obtain ⟨h1, h2, h3⟩ := h.tlsIdx
    refine ⟨h1.of_agree fun j hj ↦ ?_, fun j hj ↦ hk _ (h2 j hj), h3⟩
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact hag _ (.inr (.inr (.inr (.inl (inRange_add (by decide) (by omega)))))) fun hm ↦
      (hap _ hm).2.2.1 (inRange_add (by decide) (by omega))
  · obtain ⟨⟨h0, h8, h16, h24, h32, h40⟩, hnw⟩ := h.vt
    have hv : ∀ (o : Nat) {v : Nat}, o + 8 ≤ 48 →
        WordAt d (addrOf vtLabel + BitVec.ofNat 64 o) 8 v →
        WordAt d' (addrOf vtLabel + BitVec.ofNat 64 o) 8 v := fun o _ ho hwd ↦
      hwd.of_agree fun j hj ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hag _ (.inr (.inr (.inr (.inr (.inr (.inl (inRange_add (by decide) (by omega)))))))) fun hm ↦
          (hap _ hm).2.2.2.1 (inRange_add (by decide) (by omega))
    refine ⟨⟨?_, hv 8 (by decide) h8, hv 16 (by decide) h16, hv 24 (by decide) h24,
      hv 32 (by decide) h32, hv 40 (by decide) h40⟩, hnw⟩
    have := hv 0 (by decide) (show WordAt d (addrOf vtLabel + BitVec.ofNat 64 0) 8 0 by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · obtain ⟨h1, h2, h3⟩ := h.const
    exact ⟨h1.of_agree fun j hj ↦ hag _ (.inr (.inr (.inr (.inr (.inr (.inr
      (inRange_add (by decide) hj))))))) fun hm ↦ (hap _ hm).2.2.2.2 (inRange_add (by decide) hj), h2, h3⟩
  · rcases Disp.shared_iff.mp hq with hf | ⟨i, hi, hl⟩
    · rw [hfc] at hf
      exact ⟨hown q hf, (h.own q (hfix q hf)).2⟩
    · exact ⟨(hlive i hi q hl).1, (hlive i hi q hl).2.1⟩
  · rcases Disp.shared_iff.mp hq with hf | ⟨i, hi, hl⟩
    · rw [hfc] at hf
      exact hk q (h.mapped q (hfix q hf))
    · exact (hlive i hi q hl).2.2
  · -- What the dispatch writes is apart from the static bytes.
    have hW : X.W lines' d' q → X.W lines d q ∨ ∃ i < X.T,
        InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q := fun hq ↦ by
      rcases hq with ⟨hT, hp⟩ | hi | hl
      · exact .inl (.inl ⟨hT, (poolMem_congr (harr hT) q).mp hp⟩)
      · exact .inl (.inr (.inl hi))
      · exact .inr hl
    rcases hW hq with hw | ⟨i, hi, hl⟩
    · exact h.apart q hw
    · have hnf := hnew i hi q hl
      unfold Disp.Fixed at hnf
      simp only [not_or] at hnf
      exact ⟨fun hs ↦ hnf.2.2.1 (.inl hs), fun hc ↦ hnf.2.2.1 (.inr (.inr hc)), hnf.2.2.2.1,
        fun j hj hc ↦ hnf.2.2.2.2.1 ⟨j, hj, hc⟩, hnf.2.2.2.2.2.1, hnf.2.2.2.2.2.2⟩
  · exact hnew i hi q hq ((hfc q).mp hf)

/-- **The dispatch's shared memory after a step of the runtime** that may regrow the scratches'
lines: memory kept mapped and the fixed shared bytes kept, the runtime at `σ'` owning none of
them, the scratches in place with lines `lines'` made of the memory the runtime could change
(`RtMem`), live and apart from the runtime's memory and its GOT slots. -/
theorem DispAt.of_step {X : Disp} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
    {d d' : DataMem} (h : DispAt X σ lines d) (hk : Kept d d')
    (hag : ∀ q, X.Fixed d q → d'.get? q = d.get? q)
    (hown : ∀ q, X.Fixed d q → ¬ σ'.own q)
    (htls : TlsScratch σ' X.T X.tbs X.off lines' d')
    (hnl : ∀ i < X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      RtMem σ X.T lines d q)
    (hla : LiveApart σ' d') (hgs : GotSlots σ' d') : DispAt X σ' lines' d' :=
  h.of_step_pool hk (fun q hf _ ↦ hag q hf) (fun hT q hq ↦ hag q (.inl ⟨hT, .inr (.inl hq)⟩))
    (fun hT ↦ ((h.pool hT).of_agree (σ' := σ) (fun q hq ↦ hag q (hq.elim (fun h ↦ .inl ⟨hT, h⟩)
      fun h ↦ .inr (.inr (.inl (.inl h))))) (h.pool hT).own).pool) hown htls hnl hla hgs

end

end ProverX64V3Clmul.Mle.FillTab
