module

public import X86.Pilot.StackOpenSpec
public import X86.Pilot.SampleVec

/-!
# `sample_vec(n)` as `n` samples of the prover state

The prover state `psOf` is its Fiat-Shamir part `fsOf` (`SampleVecModel`) with the stream and the hints (`psOf_eq`,
`toPS`); `SampleVecModel.sample` is one `Mv.sampleE` of the state it gives (`runs_sample_k`), so `iter n` is
`Mv.sampleN n` with the challenges `chal` (`runs_sampleN_fs`). `sampleVec_runs`: `sample_vec`'s postcondition as a
run of `Mv.sampleN`, the vector it returns those challenges (`sampleVec_elems`).
-/

namespace X86.Pilot.WitPSmp

open X86 X86.Model X86.Model.Keccak X86.Pilot.PushKit X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs
  X86.Pilot.StackOpenSpec X86.Pilot.SampleVecModel X86.Pilot.ProverTr

@[expose] public section

/-- The prover state `s` with the Fiat-Shamir part `f`. -/
def toPS (f : Fs) (s : PS) : PS :=
  { s with t := ⟨fun j => if j < 25 then (lane f.state j).toBitVec else 0, f.pend.toNat⟩, ground := f.ground }

theorem toPS_congr (f : Fs) {s s' : PS} (h1 : s.stream = s'.stream) (h2 : s.merkle = s'.merkle) :
    toPS f s = toPS f s' := by
  unfold toPS
  rw [h1, h2]

/-- **The prover state is its Fiat-Shamir part** with the stream and the hints. -/
theorem psOf_eq (d : DataMem) (p : BitVec 64) : psOf d p = toPS (fsOf d p) (psOf d p) := by
  have e1 : (fun j => if j < 25 then word d (at' p (24 + 8 * j)) else 0) =
      (fun j => if j < 25 then (lane (fsOf d p).state j).toBitVec else 0) := by
    funext j
    by_cases hj : j < 25
    · simp only [hj, ite_true]
      unfold fsOf KeccakF.lanesAt
      rw [lane_ofFn hj, UInt64.toBitVec_ofBitVec]
      unfold at'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · simp only [hj, ite_false]
  have ht : (psOf d p).t = ⟨fun j => if j < 25 then (lane (fsOf d p).state j).toBitVec else 0,
      (fsOf d p).pend.toNat⟩ := congrArg (fun g => T.mk g (fsOf d p).pend.toNat) e1
  have hg : (psOf d p).ground = (fsOf d p).ground := rfl
  unfold toPS
  rw [← ht, ← hg]

/-- The state's lanes are `f`'s. -/
theorem stT_toPS (f : Fs) (s : PS) : stT (toPS f s).t = f.state := by
  apply Vector.ext
  intro j hj
  show (Vector.ofFn fun i : Fin 25 => UInt64.ofBitVec (if i.val < 25 then (lane f.state i.val).toBitVec else 0))[j] =
    f.state[j]
  rw [Vector.getElem_ofFn]
  simp only [hj, ite_true, UInt64.ofBitVec_toBitVec]
  unfold lane
  simp [Array.getD, hj]

/-- **One sample**: `SampleVecModel.sample` as `Mv.sample`'s step, its value `(c0, c1)` as `pair c1 c0`. -/
theorem runs_sample_k {α : Type} {k : V → Mv α} {f : Fs} {s s' : PS} {a : α}
    (h : Runs (k (pair (sample f).2.2 (sample f).2.1)) (toPS (sample f).1 s) a s') :
    Runs (.sample k) (toPS f s) a s' := by
  rcases hg : f.ground with _ | ⟨c0, c1⟩
  · have hs : sample f = (⟨zeroRate (keccakF1600 f.state), none, 0⟩,
        ((lane (keccakF1600 f.state) 0).toBitVec, (lane (keccakF1600 f.state) 1).toBitVec)) := by
      unfold sample
      rw [hg]
    have hT : sampleT (toPS f s).t =
        (⟨fun j => if j < 16 then 0 else (lane (keccakF1600 f.state) j).toBitVec, 0⟩,
          pair (lane (keccakF1600 f.state) 1).toBitVec (lane (keccakF1600 f.state) 0).toBitVec) := by
      unfold sampleT
      rw [stT_toPS]
    rw [hs] at h
    refine .sampleNew hg ?_
    rw [hT]
    generalize keccakF1600 f.state = Kc at h ⊢
    have e1 : (fun j => if j < 16 then 0 else (lane Kc j).toBitVec) =
        (fun j => if j < 25 then (lane (zeroRate Kc) j).toBitVec else 0) := by
      funext j
      by_cases hj : j < 25
      · simp only [hj, ite_true]
        unfold zeroRate
        rw [lane_ofFn hj]
        by_cases h16 : j < 16
        · simp only [h16, ite_true]
          rfl
        · simp only [h16, ite_false]
      · have hb : lane Kc j = 0 := by
          unfold lane
          simp [Array.getD, show ¬j < 25 from hj]
        simp only [hj, ite_false, show ¬j < 16 by omega, hb]
        rfl
    have ht : ({ toPS f s with t := ⟨fun j => if j < 16 then 0 else (lane Kc j).toBitVec, 0⟩ } : PS) =
        toPS ⟨zeroRate Kc, none, 0⟩ s := by
      show PS.mk _ f.ground s.stream s.merkle =
        PS.mk ⟨fun j => if j < 25 then (lane (zeroRate Kc) j).toBitVec else 0, (0 : BitVec 64).toNat⟩ none s.stream
          s.merkle
      rw [hg, e1]
      rfl
    rw [ht]
    exact h
  · have hs : sample f = ({ f with ground := none }, (c0, c1)) := by
      unfold sample
      rw [hg]
    rw [hs] at h
    exact .sampleHeld hg h

theorem iter_sample : ∀ (n : Nat) (f : Fs), iter n (sample f).1 = iter (n + 1) f
  | 0, _ => rfl
  | n + 1, f => by
    show (sample (iter n (sample f).1)).1 = (sample (iter (n + 1) f)).1
    rw [iter_sample n f]

theorem chal_sample (f : Fs) (t : Nat) : chal (sample f).1 t = chal f (t + 1) := by
  unfold chal
  rw [iter_sample]

/-- The challenges of `n` samples from `f`, as `Mv` values. -/
def chals (f : Fs) (n : Nat) : List V := (List.range n).map fun t => pair (chal f t).2 (chal f t).1

theorem chal_zero (f : Fs) : chal f 0 = (sample f).2 := rfl

/-- **`n` samples**: `iter n` as `Mv.sampleN n`. -/
theorem runs_sampleN_fs (n : Nat) : ∀ (f : Fs) (s : PS),
    Runs (Mv.sampleN n) (toPS f s) (chals f n) (toPS (iter n f) s) := by
  induction n with
  | zero => intro f s; exact .ret
  | succ n ih =>
    intro f s
    refine runs_sample_k (Runs.bind_of (ih (sample f).1 s) ?_)
    rw [iter_sample]
    have : pair (sample f).2.2 (sample f).2.1 :: chals (sample f).1 n = chals f (n + 1) := by
      unfold chals
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine List.cons_eq_cons.mpr ⟨by rw [chal_zero], List.map_congr_left fun t _ => ?_⟩
      simp only [Function.comp, chal_sample]
    rw [this]
    exact .ret

section
variable [AllocModel]

/-- **`sample_vec(n)` as `n` samples**: from the state at `self` before to the one after, given the stream and the
hints kept. -/
theorem sampleVec_runs {m m' : MachineData} {p : BitVec 64} (hp : SampleVec.sfOf m = p) (hq : SampleVec.Post m m')
    (hS : (psOf m'.dmem p).stream = (psOf m.dmem p).stream) (hM : (psOf m'.dmem p).merkle = (psOf m.dmem p).merkle) :
    Runs (Mv.sampleN (SampleVec.nOf m)) (psOf m.dmem p) (chals (fsOf m.dmem p) (SampleVec.nOf m))
      (psOf m'.dmem p) := by
  subst hp
  have hf := hq.2.2.1
  unfold SampleVec.s0 at hf
  have e1 := psOf_eq m.dmem (SampleVec.sfOf m)
  have e2 : psOf m'.dmem (SampleVec.sfOf m) =
      toPS (iter (SampleVec.nOf m) (fsOf m.dmem (SampleVec.sfOf m))) (psOf m.dmem (SampleVec.sfOf m)) := by
    refine (psOf_eq m'.dmem _).trans ?_
    rw [hf]
    exact toPS_congr _ hS hM
  have h := runs_sampleN_fs (SampleVec.nOf m) (fsOf m.dmem (SampleVec.sfOf m)) (psOf m.dmem (SampleVec.sfOf m))
  rw [← e2, ← e1] at h
  exact h

/-- **The vector `sample_vec(n)` returns** holds the challenges. -/
theorem sampleVec_elems {m m' : MachineData} (hq : SampleVec.Post m m') :
    esAt m'.dmem (ptrAt m'.dmem (SampleVec.outOf m)) (lenAt m'.dmem (SampleVec.outOf m)) =
      chals (fsOf m.dmem (SampleVec.sfOf m)) (SampleVec.nOf m) := by
  obtain ⟨-, hl, -, h0, hn, -⟩ := hq
  have hlen : lenAt m'.dmem (SampleVec.outOf m) = SampleVec.nOf m := by
    unfold lenAt SampleVec.nOf
    rw [hl]
  rw [hlen]
  rcases Nat.eq_zero_or_pos (SampleVec.nOf m) with h | h
  · rw [h]
    simp only [esAt, chals, List.range_zero, List.map_nil]
  · obtain ⟨-, -, -, hw, -⟩ := hn (by omega)
    unfold esAt chals
    refine List.map_congr_left fun t ht => ?_
    have ht := List.mem_range.mp ht
    obtain ⟨w0, w1⟩ := hw t ht
    unfold eAt
    show pair (word m'.dmem (SampleVec.blk m m' + _)) (word m'.dmem (SampleVec.blk m m' + _)) = _
    rw [w0, w1]
    rfl

end

end

end X86.Pilot.WitPSmp
