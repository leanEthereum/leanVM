module

public import X86Bridge.PinChildReplaySizes

/-!
# C2: the replay's head

`verifier::replay` starts by reading the eight announced scalars (`log_memory`, the six row counts, the rate), checks
their high limbs are zero and the rate is 1 to 4, computes `layout::sizes` and checks `stack_log` is 16 to 30. `hdX` is
that head of `NewCall0CModel.rpl` (its checks read on the stream's limbs), `hdF` that of `Replay.replay` (on the
values `next_scalars` returns). `hd_agr`: from `Transcript::new`'s sponge, both fail, or both return related states,
the same sizes (`SzRel`), and `formal/`'s row counts and rate are the model's (`rowsX`, `annLo`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry.Replay
open X86Bridge.Hash (toSponge eOf)
open X86.Pilot.NewCall0CModel (nsN annLo)
open X86.Pilot.RVKc (c0 c1)

/-- The announced row counts, as the model reads them. -/
def rowsX (z : X86.Pilot.RVKc.Strm) : List ℕ := (List.range 6).map fun k => annLo z (k + 1)

/-- **`replay`'s head in the model**: the eight scalars, the high limbs, the rate, `sizes`, `stack_log`. -/
def hdX (z : X86.Pilot.RVKc.Strm) (bl : ℕ) (s0 : X86.Model.Sponge.Sponge) : Option (WS × X86.Pilot.NewCall0CModel.Sz) :=
  (nsN z 8 (s0, 0, 0)).bind fun x =>
    if ¬(∀ k ∈ List.range 8, c1 z k = 0) then none
    else if ¬(1 ≤ annLo z 7 ∧ annLo z 7 ≤ 4) then none
    else (X86.Pilot.NewCall0CModel.sizes bl (annLo z 0) (rowsX z)).bind fun s =>
      if ¬(16 ≤ s.sl ∧ s.sl ≤ 30) then none else some (x, s)

/-- **`replay`'s head in `formal/`**: the row counts, the rate and the sizes. -/
def hdF (bytecodeLen : ℕ) : ReplayM (List ℕ × ℕ × Sizes) := do
  let announced ← nextScalars (2 + nTables)
  require (announced.all fun value ↦ value.limb 1 == 0) .announcedHighLimb
  let logMemory := kToNat ((announced.headD 0).limb 0)
  let tableRows := ((announced.drop 1).take nTables).map fun value ↦ kToNat (value.limb 0)
  let logInverseRate := kToNat ((announced.getLastD 0).limb 0)
  require (1 ≤ logInverseRate && logInverseRate ≤ 4) .pcsInverseRate
  let sz ← sizes bytecodeLen logMemory tableRows
  require (Whir.minLogStack ≤ sz.stackLog && sz.stackLog ≤ Whir.maxLogStack) .committedSize
  pure (tableRows, logInverseRate, sz)

/-- A size record `sizes` returns, `stack_log` 16 to 30: what the replay's later steps may assume. -/
def SzOk (s : X86.Pilot.NewCall0CModel.Sz) : Prop :=
  (∃ bl lm rows, X86.Pilot.NewCall0CModel.sizes bl lm rows = some s) ∧ 16 ≤ s.sl ∧ s.sl ≤ 30

/-- **The heads agree**: related states, no challenge waiting, the same sizes, `formal/`'s row counts and rate the
model's, the rate 1 to 4. -/
structure HdRel (S : List E) (O : List (List Opening)) (z : X86.Pilot.RVKc.Strm) (a : WS × X86.Pilot.NewCall0CModel.Sz)
    (b : (List ℕ × ℕ × Sizes) × Transcript) : Prop where
  rel : RRel S O a.1 b.2
  ground : a.1.1.ground = none
  sz : SzRel a.2 b.1.2.2
  ok : SzOk a.2
  lm : a.2.lm = annLo z 0
  rows : b.1.1 = rowsX z
  rate : b.1.2.1 = annLo z 7
  rateOk : 1 ≤ annLo z 7 ∧ annLo z 7 ≤ 4

theorem limb1_beq (a b : BitVec 64) : ((eOf a b).limb 1 == 0) = decide (b = 0) := by
  by_cases h : b = 0
  · subst h
    rfl
  · rw [decide_eq_false h]
    exact Bool.eq_false_iff.mpr fun h' => h (congrArg (fun k : K => k.toBitVec) (beq_iff_eq.mp h'))

/-- The eight announced scalars `next_scalars` returns are the stream's first eight. -/
theorem announced_eq {z : X86.Pilot.RVKc.Strm} {S : List E} (hz : ZRel z S) (h8 : 8 ≤ S.length) :
    (S.drop 0).take 8 = [eOf (c0 z 0) (c1 z 0), eOf (c0 z 1) (c1 z 1), eOf (c0 z 2) (c1 z 2),
      eOf (c0 z 3) (c1 z 3), eOf (c0 z 4) (c1 z 4), eOf (c0 z 5) (c1 z 5), eOf (c0 z 6) (c1 z 6),
      eOf (c0 z 7) (c1 z 7)] := by
  have e : (S.drop 0).take 8 = (List.range 8).map fun k => eOf (c0 z k) (c1 z k) := by
    apply List.ext_getElem
    · simp only [List.drop_zero, List.length_take, List.length_map, List.length_range]
      omega
    · intro k h1 _
      simp only [List.drop_zero, List.getElem_take, List.getElem_map, List.getElem_range]
      exact (hz.el k (by simp at h1; omega)).symm
  rw [e]
  rfl

/-- **C2: the replay's head agrees**, from `Transcript::new`'s sponge `s0`. -/
theorem hd_agr {z : X86.Pilot.RVKc.Strm} {S : List E} (O : List (List Opening)) (hz : ZRel z S)
    {s0 : X86.Model.Sponge.Sponge} (hg : s0.ground = none) (bl : ℕ) :
    Agr (HdRel S O z) (hdX z bl s0) ((hdF bl).run ⟨toSponge s0, S, 0, O⟩) := by
  have h0 : RRel S O (s0, 0, 0) ⟨toSponge s0, S, 0, O⟩ :=
    ⟨rfl, rfl, Nat.zero_le _, rfl, Nat.zero_le _, rfl⟩
  simp only [hdF, StateT.run_bind, require_run, liftM, StateT.run_monadLift, lift_self, StateT.run_pure]
  refine (nsN_agr hz 8 h0 hg).bind fun x q ⟨hv, hr, hgx, hx⟩ => ?_
  have h8 : 8 ≤ S.length := by have := hr.le; rw [hx] at this; exact this
  rw [hv, announced_eq hz h8]
  generalize hL : [eOf (c0 z 0) (c1 z 0), eOf (c0 z 1) (c1 z 1), eOf (c0 z 2) (c1 z 2), eOf (c0 z 3) (c1 z 3),
    eOf (c0 z 4) (c1 z 4), eOf (c0 z 5) (c1 z 5), eOf (c0 z 6) (c1 z 6), eOf (c0 z 7) (c1 z 7)] = L
  have hlast : kToNat ((L.getLastD 0).limb 0) = annLo z 7 := by rw [← hL]; rfl
  have hhead : kToNat ((L.headD 0).limb 0) = annLo z 0 := by rw [← hL]; rfl
  have hrows : List.map (fun value => kToNat (value.limb 0)) (List.take nTables (List.drop 1 L)) =
      [annLo z 1, annLo z 2, annLo z 3, annLo z 4, annLo z 5, annLo z 6] := by rw [← hL]; rfl
  have hrx : rowsX z = [annLo z 1, annLo z 2, annLo z 3, annLo z 4, annLo z 5, annLo z 6] := rfl
  have hall : (L.all fun v => v.limb 1 == 0) = decide (∀ k ∈ List.range 8, c1 z k = 0) := by
    rw [← hL, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.all_cons, List.all_nil, limb1_beq, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true, Bool.and_true, Bool.decide_and]
  rw [hlast, hhead, hrows, hrx, hall]
  by_cases hc : ∀ k ∈ List.range 8, c1 z k = 0
  · rw [ite_eq_right (not_not_intro hc), decide_eq_true hc]
    simp only [↓reduceIte, ok_bind]
    by_cases hra : 1 ≤ annLo z 7 ∧ annLo z 7 ≤ 4
    · rw [ite_eq_right (not_not_intro hra)]
      simp only [hra, decide_true, Bool.and_self, ↓reduceIte, ok_bind, bind_assoc, pure_bind]
      refine (sizes_agr bl (annLo z 0) _ _ _ _ _ _).with_eq.bind fun s sz ⟨⟨hs, hlm⟩, hse⟩ => ?_
      by_cases hsl : 16 ≤ s.sl ∧ s.sl ≤ 30
      · rw [ite_eq_right (not_not_intro hsl)]
        have hsl' : Whir.minLogStack ≤ sz.stackLog ∧ sz.stackLog ≤ Whir.maxLogStack := by
          rw [← hs.sl]
          exact hsl
        simp only [hsl', decide_true, Bool.and_self, ↓reduceIte, ok_bind]
        exact ⟨hr, hgx, hs, ⟨⟨_, _, _, hse⟩, hsl⟩, hlm, rfl, rfl, hra⟩
      · rw [ite_eq_left hsl]
        have hsl' : ¬ (Whir.minLogStack ≤ sz.stackLog ∧ sz.stackLog ≤ Whir.maxLogStack) := by
          rw [← hs.sl]
          exact hsl
        simp only [Bool.and_eq_true, decide_eq_true_eq, hsl', ↓reduceIte, error_bind]
        trivial
    · rw [ite_eq_left hra]
      simp only [Bool.and_eq_true, decide_eq_true_eq, hra, ↓reduceIte, error_bind]
      trivial
  · rw [ite_eq_left hc, decide_eq_false hc]
    simp only [Bool.false_eq_true, ↓reduceIte, error_bind]
    trivial

end X86Bridge.Pin

end
