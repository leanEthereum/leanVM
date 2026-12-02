module

public import X86Bridge.PinChildBusRs

/-!
# C4: the bus (`bus::replay_bus`)

`NewCall0CModel.bus` and `Replay.replayBus` agree on related states (`bus_agr : BusAgr z S O`, `PinChildReplaySpine`'s
statement): the depth (`busDepth_eq`, the same `log2_ceil` below `2 ^ 128`), the bus grind, the GKR layers
(`layers_agr`, a layer `layer1_agr`; `formal/`'s loop is the recursion `glF`, `gkrLayers_eq`), the bytecode sumcheck
appended to the truncated point, the last scalar. Every grind inside a layer has zero bits.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry.Replay
open X86Bridge.Hash (toSponge eOf)
open X86.Pilot.NewCall0CModel (skS rsc smps gr ns stp layer1 layers Sz)

/-! ## Grinding bits -/

theorem gbX_eq {n : ℕ} (h : n ≤ 2 ^ 128) : X86.Pilot.RVKc.grindingBits n = grindingBits n := by
  unfold X86.Pilot.RVKc.grindingBits grindingBits X86.Pilot.RVKc.bitLen
  rw [X86.Pilot.NewCall0CCuts.bitLenF_eq 128 (n - 1) (by omega)]
  by_cases h1 : n ≤ 1
  · simp [h1]
  · simp only [h1, ↓reduceIte, securityBits]
    rw [ite_eq_right (by omega)]

theorem gbX_small : ∀ n, n ≤ 8 → X86.Pilot.RVKc.grindingBits n = 0 := by decide

theorem gb_small : ∀ n, n ≤ 8 → grindingBits n = 0 := by decide

theorem stp_le (l : ℕ) : 1 ≤ stp l ∧ stp l ≤ 2 := by
  unfold stp
  split <;> omega

theorem gr_zero_eq {z : X86.Pilot.RVKc.Strm} (hc : z.chk = false) (x : WS) : gr z 0 x = some x := by
  rw [gr_eq z hc]
  rfl

/-! ## The GKR loop as a recursion -/

/-- `gkrLayers`' loop: `n` iterations from the layer `layer` and the point `pt`. -/
def glF : ℕ → ℕ → List E → ReplayM (ℕ × List E)
  | 0, layer, pt => pure (layer, pt)
  | n + 1, layer, pt =>
    if 0 < layer then
      LeanVM.FvEntry.Replay.gkrStep (stp layer) (layer == stp layer) pt >>= fun p => glF n (layer - stp layer) p
    else glF n layer pt

theorem forIn_glF : ∀ (l : List ℕ) (layer : ℕ) (pt : List E),
    forIn l (layer, pt) (fun _ (s : ℕ × List E) =>
      if 0 < s.1 then
        LeanVM.FvEntry.Replay.gkrStep (if s.1 % 2 = 1 then 1 else 2) (s.1 == if s.1 % 2 = 1 then 1 else 2) s.2 >>=
          fun p =>
          pure (ForInStep.yield (s.1 - (if s.1 % 2 = 1 then 1 else 2), p))
      else pure (ForInStep.yield (s.1, s.2))) = glF l.length layer pt
  | [], _, _ => rfl
  | a :: l, layer, pt => by
    rw [List.forIn_cons, List.length_cons, glF]
    by_cases h : 0 < layer
    · simp only [h, ↓reduceIte, bind_assoc, pure_bind, forIn_glF l]
      rfl
    · simp only [h, ↓reduceIte, pure_bind, forIn_glF l]

theorem gkrLayers_eq (d : ℕ) : LeanVM.FvEntry.Replay.gkrLayers d = glF d d [] >>= fun p => pure p.2 := by
  simp only [LeanVM.FvEntry.Replay.gkrLayers, Std.Legacy.Range.forIn_eq_forIn_range', forIn_glF,
    List.length_range']
  simp [Std.Legacy.Range.size]

theorem glF_zero : ∀ (n : ℕ) (pt : List E), glF n 0 pt = pure (0, pt)
  | 0, _ => rfl
  | n + 1, pt => by
    rw [glF, ite_eq_right (Nat.lt_irrefl 0), glF_zero n pt]

/-! ## A layer -/

theorem agr_some_inv {α β : Type} {R : α → β → Prop} {a : α} {g : Except ReplayError β} (h : Agr R (some a) g) :
    ∃ b, g = .ok b ∧ R a b := by
  cases g with
  | error e => exact h.elim
  | ok b => exact ⟨b, rfl, h⟩

theorem gkrStep_run (step : ℕ) (last : Bool) (pt : List E) (t : Transcript) :
    (LeanVM.FvEntry.Replay.gkrStep step last pt).run t = ((grindCheck (grindingBits (nTrees - 1))).run t >>= fun p =>
      sample.run p.2 >>= fun p => (replaySumcheck (2 ^ step + 1) true pt.length []).run p.2 >>= fun p =>
        (skipScalars (nTrees * 2 ^ step)).run p.2 >>= fun p' =>
          (grindCheck (grindingBits (if last then 2 * step else step))).run p'.2 >>= fun p'' =>
            (samples step).run p''.2 >>= fun q => pure (q.1 ++ p.1, q.2)) := by
  simp only [LeanVM.FvEntry.Replay.gkrStep, StateT.run_bind, StateT.run_pure]

/-- **A GKR layer** at `layer > 0`: the challenges `samples(step) ++ x` and related states. -/
theorem layer1_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} (hz : ZRel z S) (layer : ℕ)
    (pt : List (BitVec 64 × BitVec 64)) {x : WS} {t : Transcript} (h : RRel S O x t) :
    Agr (fun r q => ptE r.1 = q.1 ∧ RRel S O r.2 q.2 ∧ r.2.1.ground = none) (layer1 z layer pt x)
      ((LeanVM.FvEntry.Replay.gkrStep (stp layer) (layer == stp layer) (ptE pt)).run t) := by
  have hs := stp_le layer
  have e1 : X86.Pilot.RVKc.grindingBits 2 = 0 := gbX_small 2 (by omega)
  have e2 : X86.Pilot.RVKc.grindingBits (stp layer * if layer = stp layer then 2 else 1) = 0 :=
    gbX_small _ (by split <;> omega)
  have f1 : grindingBits (nTrees - 1) = 0 := gb_small _ (by decide)
  have f2 : grindingBits (if (layer == stp layer) = true then 2 * stp layer else stp layer) = 0 :=
    gb_small _ (by split <;> omega)
  have f3 : grindingBits (2 ^ stp layer + 1 - 1 + if true = true then 1 else 0) = 0 := by
    refine gb_small _ ?_
    rcases (show stp layer = 1 ∨ stp layer = 2 by omega) with e | e <;> rw [e] <;> decide
  rw [gkrStep_run, f1, f2, grindCheck_zero_run, ok_bind]
  simp only [layer1, Option.bind_eq_bind, e1, e2, gr_zero_eq hz.chk, Option.bind_some, grindCheck_zero_run,
    ok_bind]
  obtain ⟨q, hq, -, hy, hgy, -⟩ := agr_some_inv (smp_agr h)
  rw [hq, ok_bind, show (ptE pt).length = pt.length from List.length_map _,
    show nTrees * 2 ^ stp layer = 3 * 2 ^ stp layer from rfl]
  refine (rsc_agr hz hy hgy f3 pt.length []).bind fun r q' ⟨h1, h2, h3, _⟩ => ?_
  obtain ⟨xs, w⟩ := r
  refine (skS_agr hz _ h2 h3).bind fun v q'' ⟨hv, hgv, _⟩ => ?_
  obtain ⟨b, hb, g1, g2, g3, -⟩ := agr_some_inv (smps_agr (stp layer) hv hgv)
  rw [hb, ok_bind]
  refine ⟨?_, g2, g3⟩
  show ptE ((smps (stp layer) v).1 ++ xs) = b.1 ++ q'.1
  rw [ptE, List.map_append, ← ptE, ← ptE, g1, h1, List.nil_append]

/-- **The GKR layers**: from `layer` with fuel at least `layer` on both sides, the points agree. -/
theorem layers_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} (hz : ZRel z S) :
    ∀ (f n layer : ℕ) (pt : List (BitVec 64 × BitVec 64)) (x : WS) (t : Transcript), layer ≤ f → layer ≤ n →
      RRel S O x t → x.1.ground = none →
      Agr (fun r q => ptE r.1 = q.1.2 ∧ RRel S O r.2 q.2 ∧ r.2.1.ground = none) (layers z f layer pt x)
        ((glF n layer (ptE pt)).run t)
  | 0, n, layer, pt, x, t, hf, _, h, hg => by
    obtain rfl : layer = 0 := by omega
    rw [glF_zero]
    exact ⟨rfl, h, hg⟩
  | f + 1, n, layer, pt, x, t, hf, hn, h, hg => by
    by_cases h0 : layer = 0
    · subst h0
      rw [glF_zero]
      exact ⟨rfl, h, hg⟩
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hs := stp_le layer
      rw [layers, glF, ite_eq_right h0, ite_eq_left (by omega), StateT.run_bind]
      exact (layer1_agr hz layer pt h).bind fun r q ⟨h1, h2, h3⟩ => by
        rw [← h1]
        exact layers_agr hz f n (layer - stp layer) r.1 r.2 q.2 (by omega) (by omega) h2 h3

/-! ## The depth -/

theorem sum_le_len (l : List ℕ) (b : ℕ) (h : ∀ v ∈ l, v ≤ b) : l.sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h a List.mem_cons_self
    have := ih fun v hv => h v (List.mem_cons_of_mem a hv)
    omega

/-- A size record the model computed: `log_memory` and `log_bytecode` at most 30, every height at most 30. -/
theorem szOk_bounds {s : Sz} (h : SzOk s) : s.lm ≤ 30 ∧ s.lb ≤ 30 ∧ s.hs.length ≤ 6 ∧ ∀ v ∈ s.hs, v ≤ 30 := by
  obtain ⟨⟨bl, lm, rows, hs⟩, _⟩ := h
  unfold X86.Pilot.NewCall0CModel.sizes at hs
  by_cases h1 : bl ≠ 0 ∧ 2 ^ Nat.log2 bl = bl
  · rw [ite_eq_right (not_not_intro h1)] at hs
    by_cases h2 : 1 ≤ lm ∧ lm ≤ 30 ∧ rows.all (· ≤ 2 ^ 30) = true ∧ 4 ≤ Nat.log2 bl ∧ Nat.log2 bl ≤ 34
    · rw [ite_eq_right (not_not_intro h2)] at hs
      obtain rfl := (Option.some.inj hs).symm
      refine ⟨h2.2.1, by show Nat.log2 bl - 4 ≤ 30; omega, ?_, ?_⟩
      · simp only [List.length_map, List.length_zip, X86.Pilot.NewCall0CModel.floors, List.length_cons,
          List.length_nil]
        omega
      · intro v hv
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        have hr : p.1 ≤ 2 ^ 30 := by
          have := List.all_eq_true.mp h2.2.2.1 p.1 (List.of_mem_zip hp).1
          simpa using this
        have hf : p.2 ≤ 9 := by
          have := (List.of_mem_zip hp).2
          simp only [X86.Pilot.NewCall0CModel.floors, List.mem_cons, List.not_mem_nil, or_false] at this
          omega
        have : X86.Pilot.NewCall0CModel.lc p.1 ≤ 30 := by
          rw [lc_eq (Nat.le_trans hr (Nat.pow_le_pow_right (by decide) (by decide)))]
          exact log2Ceil_le hr
        show max _ _ ≤ 30
        omega
    · rw [ite_eq_left h2] at hs
      exact absurd hs (by simp)
  · rw [ite_eq_left h1] at hs
    exact absurd hs (by simp)

theorem busRows_le {s : Sz} (h : SzOk s) : X86.Pilot.NewCall0CModel.busRows s ≤ 2 ^ 128 := by
  obtain ⟨hlm, hlb, hlen, hhv⟩ := szOk_bounds h
  have hsum : ((X86.Pilot.NewCall0CModel.pushB.zip s.hs).map fun p => p.1 * 2 ^ p.2).sum ≤ 6 * (28 * 2 ^ 30) := by
    refine Nat.le_trans (sum_le_len _ (28 * 2 ^ 30) fun v hv => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      have h1 := (List.of_mem_zip hp).1
      have h2 := hhv p.2 (List.of_mem_zip hp).2
      simp only [X86.Pilot.NewCall0CModel.pushB, List.mem_cons, List.not_mem_nil, or_false] at h1
      have : 2 ^ p.2 ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) h2
      exact Nat.mul_le_mul (by omega) this
    · simp only [List.length_map, List.length_zip, X86.Pilot.NewCall0CModel.pushB, List.length_cons,
        List.length_nil]
      exact Nat.mul_le_mul_right _ (by omega)
  have a1 : 2 ^ s.lm ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hlm
  have a2 : 2 ^ s.lb ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hlb
  unfold X86.Pilot.NewCall0CModel.busRows
  omega

theorem pushB_eq : X86.Pilot.NewCall0CModel.pushB = pushBlocks := rfl

/-- **The depths agree** on a size record the model computed. -/
theorem busDepth_eq {s : Sz} {sz : Sizes} (hr : SzRel s sz) (h : SzOk s) :
    X86.Pilot.NewCall0CModel.busDepth s = LeanVM.FvEntry.Replay.busDepth sz := by
  unfold X86.Pilot.NewCall0CModel.busDepth
  rw [lc_eq (busRows_le h)]
  unfold X86.Pilot.NewCall0CModel.busRows LeanVM.FvEntry.Replay.busDepth
  rw [hr.lm, hr.lb, hr.hs, pushB_eq, List.map_zip_eq_zipWith]
  rfl

/-! ## The bus -/

/-- **C4, the bus**: `BusAgr` for a stream the model reads as `S`. -/
theorem bus_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} (hz : ZRel z S) : BusAgr z S O := by
  intro s sz x t hr hok h hg
  have hd := busDepth_eq hr hok
  unfold X86.Pilot.NewCall0CModel.bus
  simp only [replayBus, StateT.run_bind, require_run, ← hd]
  by_cases h64 : X86.Pilot.NewCall0CModel.busDepth s < 64
  · rw [ite_eq_right (not_not_intro h64)]
    simp only [h64, decide_true, ↓reduceIte, ok_bind, Option.bind_eq_bind]
    have hb : 2 ^ X86.Pilot.NewCall0CModel.busDepth s ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [gbX_eq hb]
    refine (gr_agr hz h hg _).bind fun y q ⟨hy, _⟩ => ?_
    obtain ⟨q1, hq1, hq1r, hq1e⟩ := agr_some_inv (skip_agr (S := S) (O := O) 17 hy)
    rw [show 2 ^ busBits + 1 = 17 from rfl, hq1, ok_bind]
    have hg1 : (X86.Model.Sponge.skip 17 y.1).ground = none := ground_skip _ _ (by decide)
    refine (skS_agr hz 2 hq1r hg1).bind fun w q2 ⟨hw, hgw, _⟩ => ?_
    rw [gkrLayers_eq, StateT.run_bind]
    simp only [StateT.run_pure, bind_assoc, pure_bind]
    refine (layers_agr hz 64 _ _ [] w q2.2 (by omega) (Nat.le_refl _) hw hgw).bind fun a q3 ⟨ha, har, hag⟩ => ?_
    obtain ⟨pt, v⟩ := a
    refine (skS_agr hz 5 har hag).bind fun u q4 ⟨hu, hgu, _⟩ => ?_
    have f3 : grindingBits (3 - 1 + if false = true then 1 else 0) = 0 := gb_small _ (by decide)
    refine (rsc_agr hz hu hgu f3 busBits (q3.1.2.take sz.logBytecode)).bind fun r q5 ⟨r1, r2, r3, _⟩ => ?_
    obtain ⟨cs, u'⟩ := r
    refine (ns_agr hz r2 r3).bind fun a b ⟨_, b2, b3, _⟩ => ⟨?_, b2, b3⟩
    show ptE (pt.take s.lb ++ cs) = q5.1
    rw [r1, ← ha, ptE, List.map_append, List.map_take, ← ptE, ← ptE, hr.lb]
  · rw [ite_eq_left h64]
    simp only [h64, decide_false, Bool.false_eq_true, ↓reduceIte]
    trivial

end X86Bridge.Pin

end
