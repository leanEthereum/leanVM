module

public import X86.Pilot.ADLow9
public import X86.Spec.Kit
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Sym
public import X86.Pilot.ADWalks

/-!
# `aggregate_deferred_claims`'s rounds: the model's rounds one at a time, `round`'s contract as the loops need it

`roundsM_succ`: `j + 1` rounds are `j` rounds and one more. The tables halve each round, the messages grow by two
words and the challenges by one; the transcript holds no challenge and at most four scalars after every round.

`PostZ`: `round`'s postcondition (`ADRound.Post`) with what a next round needs and `DRd.Post` does not state yet: the
held-challenge word zero, every registry entry at a byte of data memory outside the old blocks kept.
-/

namespace X86.Pilot.ADHigh

open X86 X86.Model X86.Model.Keccak X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel

@[expose] public section

/-! ## The model -/

section
variable (g : V)

/-- One round on a state, messages, challenges and tables. -/
def step1 (r : List V × List V × Fs × List V × List V) : List V × List V × Fs × List V × List V :=
  let gm := roundMsg g r.2.2.2.1 r.2.2.2.2
  let s := sampleV (obs (obs r.2.2.1 gm.1) gm.2)
  (r.1 ++ [gm.1, gm.2], r.2.1 ++ [s.2], s.1, foldT g r.2.2.2.1 s.2, foldT g r.2.2.2.2 s.2)

theorem roundsM_succ (j : Nat) : ∀ (f : Fs) (u w : List V),
    roundsM g (j + 1) f u w = step1 g (roundsM g j f u w) := by
  induction j with
  | zero => intro f u w; rfl
  | succ j ih =>
    intro f u w
    rw [roundsM, ih]
    simp only [roundsM, step1, List.cons_append]

theorem foldT_length (t : List V) (c : V) : (foldT g t c).length = t.length / 2 := by
  simp [foldT]

theorem rounds_len (j : Nat) : ∀ (f : Fs) (u w : List V),
    (roundsM g j f u w).1.length = 2 * j ∧ (roundsM g j f u w).2.1.length = j ∧
      (roundsM g j f u w).2.2.2.1.length = u.length / 2 ^ j ∧
      (roundsM g j f u w).2.2.2.2.length = w.length / 2 ^ j := by
  induction j with
  | zero => intro f u w; simp [roundsM]
  | succ j ih =>
    intro f u w
    rw [roundsM_succ]
    obtain ⟨h1, h2, h3, h4⟩ := ih f u w
    generalize roundsM g j f u w = r at h1 h2 h3 h4
    simp only [step1, List.length_append, List.length_cons, List.length_nil, foldT_length]
    rw [h1, h2, h3, h4, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    exact ⟨by omega, by omega, rfl, rfl⟩

theorem obs_ground (f : Fs) (x : V) : (obs f x).ground = f.ground := by
  unfold obs ADModel.fsAbsorb; split <;> rfl

theorem sample_none {x : Fs} (h : x.ground = none) : (sampleV x).1.ground = none ∧ (sampleV x).1.pend.toNat ≤ 4 := by
  unfold sampleV SampleVecModel.sample
  rw [h]
  exact ⟨rfl, by simp⟩

theorem rounds_fs (j : Nat) : ∀ (f : Fs) (u w : List V), f.ground = none → f.pend.toNat ≤ 4 →
    (roundsM g j f u w).2.2.1.ground = none ∧ (roundsM g j f u w).2.2.1.pend.toNat ≤ 4 := by
  induction j with
  | zero => intro f u w h1 h2; exact ⟨h1, h2⟩
  | succ j ih =>
    intro f u w h1 h2
    rw [roundsM_succ]
    obtain ⟨e1, -⟩ := ih f u w h1 h2
    have hg : ∀ a b, (obs (obs (roundsM g j f u w).2.2.1 a) b).ground = none := fun a b => by
      rw [obs_ground, obs_ground, e1]
    exact sample_none (hg _ _)

theorem foldT_getD (t : List V) (c : V) (i : Nat) (h : i < t.length / 2) :
    (foldT g t c).getD i 0 = t.getD (2 * i) 0 ^^^ mulF128 g c (t.getD (2 * i) 0 ^^^ t.getD (2 * i + 1) 0) := by
  simp [foldT, h]

end

theorem gl_fs (I : In) (n : Nat) : (gl I n).1.ground = none ∧ (gl I n).1.pend.toNat ≤ 4 := by
  simp [gl, grindS]

theorem rlo_fs (g : V) (I : In) (n j : Nat) : (rlo g I n j).2.2.1.ground = none ∧ (rlo g I n j).2.2.1.pend.toNat ≤ 4 :=
  rounds_fs g j _ _ _ (gl_fs I n).1 (gl_fs I n).2

theorem rhi_fs (g : V) (I : In) (n j : Nat) : (rhi g I n j).2.2.1.ground = none ∧ (rhi g I n j).2.2.1.pend.toNat ≤ 4 :=
  rounds_fs g j _ _ _ (rlo_fs g I n 10).1 (rlo_fs g I n 10).2

theorem rows0_len (g : V) (I : In) (n : Nat) : (rows0 g I n).length = I.nW / blk := by
  simp [rows0, rowsV]

theorem wts_len (g : V) (I : In) (lw : List V) : (weights g I lw).length = I.nW / blk := by
  unfold weights
  generalize List.range I.nc = l
  suffices h : ∀ w : List V, (l.foldl (fun w i => (List.range w.length).map fun r =>
      w.getD r 0 ^^^ mulF128 g (lw.getD i 0) ((eqT g ((I.pt i).drop 10)).getD r 0)) w).length = w.length by
    rw [h]; simp
  induction l with
  | nil => intro w; rfl
  | cons a l ih => intro w; rw [List.foldl_cons, ih]; simp

theorem rhi_len (g : V) (I : In) (n j : Nat) :
    (rhi g I n j).1.length = 2 * j ∧ (rhi g I n j).2.1.length = j ∧
      (rhi g I n j).2.2.2.1.length = I.nW / blk / 2 ^ j ∧ (rhi g I n j).2.2.2.2.length = I.nW / blk / 2 ^ j := by
  obtain ⟨h1, h2, h3, h4⟩ := rounds_len g j (rlo g I n 10).2.2.1 (rows0 g I n) (weights g I (rlo g I n 10).2.2.2.2)
  refine ⟨h1, h2, ?_, ?_⟩
  · show (roundsM g j _ (rows0 g I n) _).2.2.2.1.length = _; rw [h3, rows0_len]
  · show (roundsM g j _ _ (weights g I _)).2.2.2.2.length = _; rw [h4, wts_len]

theorem rlo_len (g : V) (I : In) (n : Nat) : (rlo g I n 10).1.length = 20 ∧ (rlo g I n 10).2.1.length = 10 := by
  obtain ⟨h1, h2, -, -⟩ := rounds_len g 10 (gl I n).1 I.sums (lowW g I (gl I n).2)
  exact ⟨h1, h2⟩

/-! ## `round`'s contract as the loops need it -/

section
variable [XHostV] [AllocModel]

open X86.Pilot.ADCallees.RoundAD (selfOf hdrs blks)

/-- **`round`'s postcondition with the held-challenge word zero and every other registry entry kept.** -/
def PostZ (K : Nat) (m m' : MachineData) : Prop :=
  ADRound.Post K m m' ∧ word m'.dmem (selfOf m) = 0 ∧
    ∀ q, (m.dmem.get? q).isSome → ¬InAny (blks m) q → live m'.dmem q = live m.dmem q

/-- `round`'s contract as the rounds' loops take it. -/
def RdZ (Kc : Nat) : Prop := Spec (Labels.label rdL) (ADRound.Pre Kc) (PostZ Kc)

end

end

end X86.Pilot.ADHigh
