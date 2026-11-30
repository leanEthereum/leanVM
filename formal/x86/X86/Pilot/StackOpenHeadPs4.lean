module

public import X86.Pilot.StackOpenHeadPs3
public import X86.Pilot.SampleVec

/-!
# `stack_open::open`: `sample_vec` as moves of the prover state

`sample_vec(n)`'s state is `SampleVecModel.iter n` (the Keccak state, the held challenge, the pending count), the
challenges `chal`. `Corr f s`: `f` is `s`'s Fiat-Shamir part; every memory's `fsOf` and `psOf` correspond (`corr_of`).
From a corresponding state `Mv.sampleN n` runs to a state corresponding to `iter n`, drawing the `chal`s
(`runs_iter`), and a state is fixed by its correspondent, its stream and its hints (`corr_eq`): `sampleVec_runs`.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Model X86.Model.Keccak X86.Pilot.PushKit X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs
  X86.Pilot.StackOpenPs X86.Pilot.ProverTr X86.Pilot.StackOpenSpec

@[expose] public section

/-- `f` is the Fiat-Shamir part of `s`: the lanes, the held challenge, the count; the lanes past 25 zero. -/
def Corr (f : SampleVecModel.Fs) (s : PS) : Prop :=
  f.state = stT s.t ∧ f.ground = s.ground ∧ f.pend = BitVec.ofNat 64 s.t.n ∧ s.t.n < 2 ^ 64 ∧
    ∀ j, 25 ≤ j → s.t.ln j = 0

/-- A challenge as a value: the high limb second. -/
def chalV (f : SampleVecModel.Fs) (t : Nat) : V := pair (SampleVecModel.chal f t).2 (SampleVecModel.chal f t).1

theorem iter_succ' : ∀ (t : Nat) (f : SampleVecModel.Fs),
    SampleVecModel.iter (t + 1) f = SampleVecModel.iter t (SampleVecModel.sample f).1
  | 0, _ => rfl
  | t + 1, f => by
    show (SampleVecModel.sample (SampleVecModel.iter (t + 1) f)).1 = _
    rw [iter_succ' t f]
    rfl

theorem chal_succ (f : SampleVecModel.Fs) (t : Nat) :
    SampleVecModel.chal f (t + 1) = SampleVecModel.chal (SampleVecModel.sample f).1 t := by
  unfold SampleVecModel.chal
  rw [iter_succ']

theorem chalV_succ (f : SampleVecModel.Fs) (t : Nat) :
    chalV f (t + 1) = chalV (SampleVecModel.sample f).1 t := by
  unfold chalV
  rw [chal_succ]

/-- **One sample**: the run's next state corresponds to the model's, the value its challenge. -/
theorem corr_sample {f : SampleVecModel.Fs} {s : PS} (h : Corr f s) :
    ∃ s1, (∀ {α : Type} {k : V → Mv α} {a : α} {s' : PS}, Runs (k (chalV f 0)) s1 a s' → Runs (.sample k) s a s') ∧
      Corr (SampleVecModel.sample f).1 s1 ∧ s1.stream = s.stream ∧ s1.merkle = s.merkle := by
  obtain ⟨hs, hg, hp, hn, hz⟩ := h
  cases e : s.ground with
  | some v =>
    obtain ⟨c0, c1⟩ := v
    have hf : f.ground = some (c0, c1) := hg.trans e
    refine ⟨{ s with ground := none }, fun hr => .sampleHeld e ?_, ?_, rfl, rfl⟩
    · have : chalV f 0 = pair c1 c0 := by
        simp only [chalV, SampleVecModel.chal, SampleVecModel.iter, SampleVecModel.sample, hf]
      rwa [this] at hr
    · simp only [SampleVecModel.sample, hf]
      exact ⟨hs, rfl, hp, hn, hz⟩
  | none =>
    have hf : f.ground = none := hg.trans e
    refine ⟨{ s with t := (sampleT s.t).1 }, fun hr => .sampleNew e ?_, ?_, rfl, rfl⟩
    · have : chalV f 0 = (sampleT s.t).2 := by
        simp only [chalV, SampleVecModel.chal, SampleVecModel.iter, SampleVecModel.sample, hf, sampleT, hs]
      rwa [this] at hr
    · simp only [SampleVecModel.sample, hf]
      refine ⟨?_, e.symm, rfl, by simp [sampleT], fun j hj => ?_⟩
      · simp only [SampleVecModel.zeroRate, stT, sampleT, hs]
        congr 1
        funext j
        split
        · rfl
        · simp
      · simp only [sampleT, show ¬j < 16 by omega, ite_false, lane_big hj]
        rfl

/-- **`n` samples** from a corresponding state: the challenges `chalV`, a state corresponding to `iter n`, the stream
and the hints as before. -/
theorem runs_iter : ∀ (n : Nat) {f : SampleVecModel.Fs} {s : PS}, Corr f s →
    ∃ s', Runs (Mv.sampleN n) s ((List.range n).map (chalV f)) s' ∧ Corr (SampleVecModel.iter n f) s' ∧
      s'.stream = s.stream ∧ s'.merkle = s.merkle
  | 0, _, s, h => ⟨s, .ret, h, rfl, rfl⟩
  | n + 1, f, s, h => by
    obtain ⟨s1, hk, h1, e1, e2⟩ := corr_sample h
    obtain ⟨s', hr, h', e3, e4⟩ := runs_iter n h1
    have hl : (List.range (n + 1)).map (chalV f) =
        chalV f 0 :: (List.range n).map (chalV (SampleVecModel.sample f).1) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      exact congrArg (List.cons _) (List.map_congr_left fun t _ => chalV_succ f t)
    refine ⟨s', ?_, by rw [iter_succ']; exact h', e3.trans e1, e4.trans e2⟩
    rw [hl]
    exact hk (k := fun x => (Mv.sampleN n).bind fun xs => .ret (x :: xs)) (Runs.bind_of hr .ret)

/-- A state is fixed by its correspondent, its stream and its hints. -/
theorem corr_eq {f : SampleVecModel.Fs} {s1 s2 : PS} (h1 : Corr f s1) (h2 : Corr f s2)
    (hs : s1.stream = s2.stream) (hm : s1.merkle = s2.merkle) : s1 = s2 := by
  obtain ⟨⟨l1, n1⟩, g1, st1, mk1⟩ := s1
  obtain ⟨⟨l2, n2⟩, g2, st2, mk2⟩ := s2
  obtain ⟨a1, b1, c1, d1, z1⟩ := h1
  obtain ⟨a2, b2, c2, d2, z2⟩ := h2
  simp only at a1 b1 c1 d1 z1 a2 b2 c2 d2 z2 hs hm
  have hn : n1 = n2 := by
    have h := congrArg BitVec.toNat (c1.symm.trans c2)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt d1, Nat.mod_eq_of_lt d2] at h
  have hl : l1 = l2 := funext fun j => by
    by_cases hj : j < 25
    · have e : stT ⟨l1, n1⟩ = stT ⟨l2, n2⟩ := a1.symm.trans a2
      have h := congrArg (fun v : KeccakState => (v[j]'hj).toBitVec) e
      simp only [stT, Vector.getElem_ofFn, UInt64.toBitVec_ofBitVec] at h
      exact h
    · rw [z1 j (by omega), z2 j (by omega)]
  subst hn hl hs hm
  rw [← b1, b2]

/-- **Every memory's states correspond.** -/
theorem corr_of (d : DataMem) (p : BitVec 64) : Corr (SampleVecModel.fsOf d p) (psOf d p) := by
  refine ⟨?_, rfl, ?_, (word d _).isLt, fun j hj => by simp [psOf, show ¬j < 25 by omega]⟩
  · simp only [SampleVecModel.fsOf, KeccakF.lanesAt, stT, psOf]
    congr 1
    funext j
    simp only [j.isLt, ite_true, at']
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · simp only [SampleVecModel.fsOf, psOf, at', BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [AllocModel]

/-- **`sample_vec(n)` as a run of `sampleN n`**, the stream and the hints kept. -/
theorem sampleVec_runs {m m' : MachineData} {p : BitVec 64} (hp : SampleVec.sfOf m = p) (hq : SampleVec.Post m m')
    (hst : (psOf m'.dmem p).stream = (psOf m.dmem p).stream) (hmk : (psOf m'.dmem p).merkle = (psOf m.dmem p).merkle) :
    Runs (Mv.sampleN (SampleVec.nOf m)) (psOf m.dmem p)
      ((List.range (SampleVec.nOf m)).map (chalV (SampleVecModel.fsOf m.dmem p))) (psOf m'.dmem p) := by
  subst hp
  obtain ⟨s', hr, hc, e1, e2⟩ := runs_iter (SampleVec.nOf m) (corr_of m.dmem (SampleVec.sfOf m))
  have hc' := corr_of m'.dmem (SampleVec.sfOf m)
  rw [hq.2.2.1] at hc'
  rwa [corr_eq hc hc' (e1.trans hst.symm) (e2.trans hmk.symm)] at hr

/-- **`sample_vec(n)`'s values**: its block holds the challenges. -/
theorem sampleVec_vals {m m' : MachineData} (hq : SampleVec.Post m m') (hn : SampleVec.nOf m ≠ 0) :
    esAt m'.dmem (SampleVec.blk m m') (SampleVec.nOf m) =
      (List.range (SampleVec.nOf m)).map (chalV (SampleVec.s0 m)) := by
  obtain ⟨-, -, -, -, h, -⟩ := hq
  obtain ⟨-, -, -, hw, -⟩ := h hn
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨w0, w8⟩ := hw t (List.mem_range.mp ht)
  simp only [eAt, chalV]
  rw [w0, w8]

end

end

end X86.Pilot.StackOpenHead
