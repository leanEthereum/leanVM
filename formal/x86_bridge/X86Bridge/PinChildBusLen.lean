module

public import X86Bridge.PinChildBus

/-!
# The bus's point has the bytecode's variables (`formal/` alone)

Where `formal/`'s replay returns, its `bytecodePoint` has `log2(bytecode_len)` coordinates (`replay_len`): the GKR
layers leave `depth` of them (`glF_len`), `depth > log_bytecode - BUS_BITS` (`busDepth_gt`), the point is truncated to
`log_bytecode - BUS_BITS` and the bytecode sumcheck appends `BUS_BITS` (`replayBus_len`); `sizes` returns
`log2(bytecode_len) - BUS_BITS` (`sizes_lb`). `childOf_len`: an accepted child's fresh point has `log2(table.size)`
coordinates, `ChildRet`'s length fact.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry
open LeanVM.FvEntry.Replay LeanVM.Node

theorem bind_ok_inv {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact absurd h (by simp [bind, Except.bind])
  | ok a => exact ⟨a, rfl, h⟩

theorem rsF_len (c : ℕ) (e : Bool) : ∀ (n : ℕ) (ch : List E) (t : Transcript) {r : List E × Transcript},
    (rsF c e n ch).run t = .ok r → r.1.length = ch.length + n
  | 0, ch, t, r, h => by
    simp only [rsF, StateT.run_pure] at h
    cases h
    rfl
  | n + 1, ch, t, r, h => by
    simp only [rsF, StateT.run_bind] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [rsF_len c e n _ _ h, List.length_append, List.length_singleton]
    omega

theorem repV_len {α : Type} (b : ReplayM α) : ∀ (k : ℕ) (t : Transcript) {r : List α × Transcript},
    (repV b k).run t = .ok r → r.1.length = k
  | 0, t, r, h => by
    simp only [repV, StateT.run_pure] at h
    cases h
    rfl
  | k + 1, t, r, h => by
    rw [repV_succ_run] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨q, hq, h⟩ := bind_ok_inv h
    cases h
    rw [List.length_cons, repV_len b k _ hq]

theorem gkrStep_len (step : ℕ) (last : Bool) (pt : List E) (t : Transcript) {r : List E × Transcript}
    (h : (LeanVM.FvEntry.Replay.gkrStep step last pt).run t = .ok r) : r.1.length = step + pt.length := by
  rw [gkrStep_run] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨q, hq, h⟩ := bind_ok_inv h
  cases h
  rw [replaySumcheck_eq] at hp
  rw [samples_eq] at hq
  rw [List.length_append, repV_len _ _ _ hq, rsF_len _ _ _ _ _ hp, List.length_nil, Nat.zero_add]

theorem glF_len : ∀ (n layer : ℕ) (pt : List E) (t : Transcript) {r : (ℕ × List E) × Transcript}, layer ≤ n →
    (glF n layer pt).run t = .ok r → r.1.2.length = pt.length + layer
  | 0, layer, pt, t, r, hn, h => by
    obtain rfl : layer = 0 := by omega
    simp only [glF, StateT.run_pure] at h
    cases h
    rfl
  | n + 1, layer, pt, t, r, hn, h => by
    by_cases h0 : layer = 0
    · subst h0
      rw [glF_zero, StateT.run_pure] at h
      cases h
      rfl
    · have hs := X86Bridge.Pin.stp_le layer
      have hs' : X86.Pilot.NewCall0CModel.stp layer ≤ layer := by
        unfold X86.Pilot.NewCall0CModel.stp
        split <;> omega
      rw [glF, ite_eq_left (by omega), StateT.run_bind] at h
      obtain ⟨p, hp, h⟩ := bind_ok_inv h
      rw [glF_len n _ _ _ (by omega) h, gkrStep_len _ _ _ _ hp]
      omega

theorem busDepth_gt (sz : Sizes) : sz.logBytecode < LeanVM.FvEntry.Replay.busDepth sz := by
  unfold LeanVM.FvEntry.Replay.busDepth log2Ceil bitLength
  have hp := Nat.two_pow_pos sz.logBytecode
  have hm := Nat.two_pow_pos sz.logMemory
  rw [ite_eq_right (by omega)]
  have : sz.logBytecode ≤ Nat.log2 (1 + 2 ^ sz.logMemory + 2 ^ sz.logBytecode +
      (List.zipWith (fun blocks height => blocks * 2 ^ height) pushBlocks sz.tableLogHeights).sum - 1) :=
    (Nat.le_log2 (by omega)).mpr (by omega)
  omega

/-- **The bus's point** has `log_bytecode` coordinates. -/
theorem replayBus_len (sz : Sizes) (t : Transcript) {r : List E × Transcript} (h : (replayBus sz).run t = .ok r) :
    r.1.length = sz.logBytecode + busBits := by
  simp only [replayBus, StateT.run_bind, gkrLayers_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨q, hq, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  cases h
  obtain ⟨g, hg, hp⟩ := bind_ok_inv hp
  simp only [StateT.run_pure] at hp
  cases hp
  rw [replaySumcheck_eq] at hq
  rw [rsF_len _ _ _ _ _ hq, List.length_take, glF_len _ _ _ _ (Nat.le_refl _) hg, List.length_nil, Nat.zero_add]
  have := busDepth_gt sz
  omega

/-- **`sizes` returns `log2(bytecode_len) - BUS_BITS`**, at least `BUS_BITS` below it. -/
theorem sizes_lb {bl lm : ℕ} {rows : List ℕ} {sz : Sizes} (h : LeanVM.FvEntry.Replay.sizes bl lm rows = .ok sz) :
    sz.logBytecode + busBits = Nat.log2 bl := by
  unfold LeanVM.FvEntry.Replay.sizes at h
  rw [log2Strict_x] at h
  by_cases hp : bl ≠ 0 ∧ 2 ^ Nat.log2 bl = bl
  · rw [ite_eq_left hp] at h
    by_cases hr : 1 ≤ lm ∧ lm ≤ 30 ∧ rows.all (· ≤ 2 ^ 30) = true ∧ busBits ≤ Nat.log2 bl ∧
        Nat.log2 bl ≤ 30 + busBits
    · simp only [hr, and_self, ↓reduceIte] at h
      cases h
      show Nat.log2 bl - busBits + busBits = _
      omega
    · simp only [hr, ↓reduceIte] at h
      cases h
  · rw [ite_eq_right hp] at h
    cases h

/-- **`replay`'s head returned the sizes `sizes` computed** for `bytecode_len`. -/
theorem hdF_sizes {bl : ℕ} {t : Transcript} {a : (List ℕ × ℕ × Sizes) × Transcript} (h : (hdF bl).run t = .ok a) :
    ∃ lm rows, LeanVM.FvEntry.Replay.sizes bl lm rows = .ok a.1.2.2 := by
  simp only [hdF, StateT.run_bind, liftM, StateT.run_monadLift, lift_self, StateT.run_pure] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨sz, hsz, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  cases h
  obtain ⟨sz', hsz', hp⟩ := bind_ok_inv hsz
  cases hp
  exact ⟨_, _, hsz'⟩

/-- **The replay's point has `log2(bytecode_len)` coordinates.** -/
theorem replay_len {bl : ℕ} {t : Transcript} {su : Summary} (h : (replay bl).run' t = .ok su) :
    su.bytecodePoint.length = Nat.log2 bl := by
  rw [replay_eq, StateT.run'_eq] at h
  simp only [StateT.run_bind, StateT.run_pure, map_bind] at h
  obtain ⟨a, ha, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨c, hc, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  cases h
  obtain ⟨_, _, hs⟩ := hdF_sizes ha
  rw [replayBus_len _ _ hc, sizes_lb hs]

/-- **An accepted child's fresh point has `log2(table.size)` coordinates** (`ChildRet`'s length fact). -/
theorem childOf_len {table : Array K} {seed : Digest} {c : AggregateClaims × AggregateProof}
    {x : Child × Array E × Array E} (h : childOf table.toList table seed c = .ok x) :
    x.1.freshClaim.bytecodePoint.length = Nat.log2 table.size := by
  obtain ⟨cl, proof⟩ := c
  obtain ⟨_, su, hsu, hpt⟩ := childOf_replay h
  rw [hpt, replay_len hsu, Array.length_toList]

/-- **The model's point has `log2(table.size)` coordinates** where its cells are an accepted child's fresh point. -/
theorem childRet_len {table : Array K} {seed : Digest} {c : AggregateClaims × AggregateProof}
    {x : Child × Array E × Array E} (h : childOf table.toList table seed c = .ok x) {pt : List (BitVec 64 × BitVec 64)}
    (hpt : (pt.map fun e => e.2 ++ e.1).map X86Bridge.BatchAD.vE = x.1.freshClaim.bytecodePoint) :
    pt.length = Nat.log2 table.size := by
  rw [← childOf_len h, ← hpt, List.length_map, List.length_map]

end X86Bridge.Pin

end
