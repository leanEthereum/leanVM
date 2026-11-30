module

public import X86.Pilot.WhirCommitPDTNum

/-!
# `top_layers`' runs tile the codeword

Run `e = (b n_runs + u) 2^g + s` (`rOff e`, `rLen e`): block `b`, slab `s`, past `u` runs. `run_dec`: its first word
and length. `run_of`: every word of the codeword lies in one run (`cover`), and a word of a run names the run
(`eOf`), so distinct runs are apart (`run_inj`). `run_task`: run `j` of task `t` (`e = 2^g t + j`) as `cwT_col` reads
it.
-/

namespace X86.Pilot.WhirCommit

@[expose] public section

theorem divmod {x k r : Nat} (hr : r < k) : (x * k + r) / k = x ∧ (x * k + r) % k = r := by
  have hk : 0 < k := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

variable {a : Args}

/-- A slab's first `u < n_runs` runs: `u run` words, below the slab. -/
theorem TNum.tk_lt (tn : TNum a) {u : Nat} (hu : u < a.nr) : a.tk u = u * a.run ∧ u * a.run < a.slab := by
  have h1 : u * a.run + a.run ≤ a.nr * a.run := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hu
  have := tn.nrLo
  unfold Args.tk
  omega

theorem TNum.run0 (tn : TNum a) : 0 < a.run := by rw [tn.run]; exact Nat.two_pow_pos _

/-- Run `(b n_runs + u) 2^g + s`: first word and length. -/
theorem TNum.run_dec (tn : TNum a) {b u s : Nat} (hu : u < a.nr) (hs : s < 2 ^ a.tg) :
    a.rOff ((b * a.nr + u) * 2 ^ a.tg + s) = b * a.blk + s * a.slab + u * a.run ∧
      a.rLen ((b * a.nr + u) * 2 ^ a.tg + s) = min ((u + 1) * a.run) a.slab - u * a.run := by
  obtain ⟨d1, m1⟩ := divmod (x := b * a.nr + u) hs
  obtain ⟨d2, m2⟩ := divmod (x := b) hu
  have ht := tn.tk_lt hu
  unfold Args.rOff Args.rLen
  rw [d1, m1, d2, m2, ht.1]
  exact ⟨rfl, rfl⟩

/-- The run's length: positive, at most `run`. -/
theorem TNum.rLen_lt (tn : TNum a) {u : Nat} (hu : u < a.nr) :
    0 < min ((u + 1) * a.run) a.slab - u * a.run ∧ min ((u + 1) * a.run) a.slab - u * a.run ≤ a.run := by
  have ht := tn.tk_lt hu
  have e : (u + 1) * a.run = u * a.run + a.run := Nat.succ_mul _ _
  have := tn.run0
  omega

/-- The run's index from a word of it. -/
def Args.eOf (a : Args) (i : Nat) : Nat :=
  (i / a.blk * a.nr + i % a.blk % a.slab / a.run) * 2 ^ a.tg + i % a.blk / a.slab

/-- The decomposition of run `e`. -/
theorem TNum.split_e (tn : TNum a) {e : Nat} (he : e < a.rc) :
    ∃ b u s, b < a.nb ∧ u < a.nr ∧ s < 2 ^ a.tg ∧ e = (b * a.nr + u) * 2 ^ a.tg + s := by
  have hg := Nat.two_pow_pos a.tg
  have hn := tn.nr1
  refine ⟨e / 2 ^ a.tg / a.nr, e / 2 ^ a.tg % a.nr, e % 2 ^ a.tg, ?_, Nat.mod_lt _ (by omega), Nat.mod_lt _ hg, ?_⟩
  · rw [tn.nb, Nat.div_lt_iff_lt_mul (by omega), Nat.div_lt_iff_lt_mul hg]
    rw [tn.rc] at he
    rwa [Nat.mul_assoc, Nat.mul_comm (2 ^ a.tg), ← Nat.mul_assoc] at he
  · rw [Nat.mul_comm _ a.nr, Nat.div_add_mod, Nat.mul_comm, Nat.div_add_mod]

/-- A word of run `e < rc`: block `b`, slab `s`, `u run + w` within the slab. -/
theorem TNum.word_dec (tn : TNum a) {b u s w : Nat} (hu : u < a.nr) (hs : s < 2 ^ a.tg)
    (hw : w < min ((u + 1) * a.run) a.slab - u * a.run) :
    u * a.run + w < a.slab ∧ w < a.run ∧ s * a.slab + (u * a.run + w) < a.blk ∧
      b * a.blk + s * a.slab + u * a.run + w = b * a.blk + (s * a.slab + (u * a.run + w)) := by
  have hl := tn.rLen_lt hu
  have h1 : (s + 1) * a.slab ≤ a.slab * 2 ^ a.tg := by rw [Nat.mul_comm a.slab]; exact Nat.mul_le_mul_right _ hs
  have e1 : (s + 1) * a.slab = s * a.slab + a.slab := Nat.succ_mul _ _
  have := tn.blk
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **The run from a word of it.** -/
theorem TNum.eOf_eq (tn : TNum a) {b u s w : Nat} (hu : u < a.nr) (hs : s < 2 ^ a.tg)
    (hw : w < min ((u + 1) * a.run) a.slab - u * a.run) :
    a.eOf (b * a.blk + (s * a.slab + (u * a.run + w))) = (b * a.nr + u) * 2 ^ a.tg + s := by
  obtain ⟨h1, h2, h3, -⟩ := tn.word_dec (b := b) hu hs hw
  obtain ⟨d1, m1⟩ := divmod (x := b) h3
  obtain ⟨d2, m2⟩ := divmod (x := s) h1
  obtain ⟨d3, -⟩ := divmod (x := u) h2
  unfold Args.eOf
  rw [d1, m1, d2, m2, d3]

/-- Distinct runs' words differ. -/
theorem TNum.run_inj (tn : TNum a) {e e' w w' : Nat} (he : e < a.rc) (he' : e' < a.rc) (hw : w < a.rLen e)
    (hw' : w' < a.rLen e') (h : a.rOff e + w = a.rOff e' + w') : e = e' := by
  obtain ⟨b, u, s, -, hu, hs, rfl⟩ := tn.split_e he
  obtain ⟨b', u', s', -, hu', hs', rfl⟩ := tn.split_e he'
  obtain ⟨o1, l1⟩ := tn.run_dec (b := b) hu hs
  obtain ⟨o2, l2⟩ := tn.run_dec (b := b') hu' hs'
  rw [l1] at hw
  rw [l2] at hw'
  rw [o1, o2, (tn.word_dec hu hs hw).2.2.2, (tn.word_dec hu' hs' hw').2.2.2] at h
  rw [← tn.eOf_eq hu hs hw, ← tn.eOf_eq hu' hs' hw', h]

/-- **Every word of the codeword lies in a run.** -/
theorem TNum.cover (tn : TNum a) {i : Nat} (hi : i < a.cwLen) :
    ∃ b u s w, b < a.nb ∧ u < a.nr ∧ s < 2 ^ a.tg ∧ w < min ((u + 1) * a.run) a.slab - u * a.run ∧
      i = b * a.blk + (s * a.slab + (u * a.run + w)) := by
  have hg := Nat.two_pow_pos a.tg
  have hr0 := tn.run0
  have hs0 := tn.sl0
  have hbk := tn.blk
  have hb0 : 0 < a.blk := by rw [← hbk]; exact Nat.mul_pos hs0 hg
  have d1 := Nat.div_add_mod i a.blk
  have d2 := Nat.div_add_mod (i % a.blk) a.slab
  have d3 := Nat.div_add_mod (i % a.blk % a.slab) a.run
  have l1 := Nat.mod_lt i hb0
  have l2 := Nat.mod_lt (i % a.blk) hs0
  have l3 := Nat.mod_lt (i % a.blk % a.slab) hr0
  have hu : i % a.blk % a.slab / a.run < a.nr := by
    rw [Nat.div_lt_iff_lt_mul hr0]; have := tn.nrHi; omega
  refine ⟨i / a.blk, i % a.blk % a.slab / a.run, i % a.blk / a.slab, i % a.blk % a.slab % a.run, ?_, hu, ?_, ?_, ?_⟩
  · rw [tn.nb, Nat.div_lt_iff_lt_mul hb0, Nat.mul_comm, tn.cl]; exact hi
  · rw [Nat.div_lt_iff_lt_mul hs0, Nat.mul_comm, hbk]; exact l1
  · have ht := tn.tk_lt hu
    have e : (i % a.blk % a.slab / a.run + 1) * a.run = i % a.blk % a.slab / a.run * a.run + a.run :=
      Nat.succ_mul _ _
    rw [Nat.mul_comm a.run] at d3
    omega
  · rw [Nat.mul_comm a.run] at d3
    rw [Nat.mul_comm a.slab] at d2
    rw [Nat.mul_comm a.blk] at d1
    omega

/-- Run `j` of task `t`: block `t / n_runs`, slab `j`, past `t % n_runs` runs. -/
theorem TNum.run_task (tn : TNum a) {t j : Nat} (hj : j < 2 ^ a.tg) :
    a.rOff (2 ^ a.tg * t + j) = t / a.nr * a.blk + j * a.slab + t % a.nr * a.run ∧
      a.rLen (2 ^ a.tg * t + j) = min ((t % a.nr + 1) * a.run) a.slab - t % a.nr * a.run := by
  have hn := tn.nr1
  have e : 2 ^ a.tg * t + j = (t / a.nr * a.nr + t % a.nr) * 2 ^ a.tg + j := by
    rw [Nat.mul_comm (t / a.nr), Nat.div_add_mod, Nat.mul_comm]
  rw [e]
  exact tn.run_dec (Nat.mod_lt _ (by omega)) hj

/-- A task's runs equal in length. -/
theorem TNum.rLen_task (tn : TNum a) {t j : Nat} (hj : j < 2 ^ a.tg) :
    a.rLen (2 ^ a.tg * t + j) = a.rLen (2 ^ a.tg * t) := by
  rw [(tn.run_task hj).2, ← Nat.add_zero (2 ^ a.tg * t), (tn.run_task (Nat.two_pow_pos _)).2]

/-- Run `e < rc` within the codeword. -/
theorem TNum.run_end (tn : TNum a) {e : Nat} (he : e < a.rc) : a.rOff e + a.rLen e ≤ a.cwLen := by
  obtain ⟨b, u, s, hb, hu, hs, rfl⟩ := tn.split_e he
  obtain ⟨o, l⟩ := tn.run_dec (b := b) hu hs
  have hl := tn.rLen_lt hu
  have ht := tn.tk_lt hu
  have h1 : (s + 1) * a.slab ≤ a.slab * 2 ^ a.tg := by rw [Nat.mul_comm a.slab]; exact Nat.mul_le_mul_right _ hs
  have e1 : (s + 1) * a.slab = s * a.slab + a.slab := Nat.succ_mul _ _
  have h2 : (b + 1) * a.blk ≤ a.blk * 2 ^ a.lir := by
    rw [Nat.mul_comm a.blk, ← tn.nb]; exact Nat.mul_le_mul_right _ hb
  have e2 : (b + 1) * a.blk = b * a.blk + a.blk := Nat.succ_mul _ _
  have := tn.blk
  have := tn.cl
  rw [o, l]
  omega

end

end X86.Pilot.WhirCommit
