module

public import ProverAsm.Runtime.MerkleInst.SimSome
public import ProverAsm.Commit.X64.Complete.Model

/-!
# What a run gives `complete` at each of its steps

The machine's `complete` runs a task's climbs and arrivals one atomic step at a time, and between two steps
other claims step their own tasks. What it needs of the builder at each step holds of every configuration a
run of the absorbs' steps reaches (`Ctx.Run`), so of every memory the representation `Rep` relates to one, in
any interleaving:

- `GroupOk`: a task about to climb (`.node fuel L F n`) has its group's nodes written, every count its
  `complete` adds into below `2^64` (`CompleteOk`), fuel to the root (`Fuel`, so never `.node 0`), and the
  group an aligned power of two of a level from the cut up (`groupOk_of_run`, `groupOk_of_rep`);
- a task about to arrive (`.arrive fuel L F n`) adds into a counter memory holds, below `2^64`, and on the
  unit's last arrival the unit is a `GroupOk` group of the builder with that count (`arrive_of_rep`);
- the nodes the builder has written are the specification's digests in memory (`node_bytes_of_rep`).

`CompleteOk` follows the task's own steps from the configuration (`Ctx.Run.step`): the other tasks' steps
between them do not change what the run invariant `Inv` says of this task's group and units.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Complete (Fuel)

@[expose] public section

namespace MerkleInst

/-- **What `complete` needs of a group**: from `st` with `fuel`, safe (`CompleteOk`), with fuel to the root
(`Fuel`), on an aligned power-of-two group of a level from the cut up, of a tree of `N` leaves cut at `cut`;
and any more fuel the same `complete`, as safe (so a proof of `complete` at fuel `64` serves). -/
def GroupOk (π : KeccakState → KeccakState) (N cut fuel : Nat) (st : Builder) (L F n : Nat) : Prop :=
  CompleteOk π fuel st L F n ∧ Fuel (Nat.log2 N) L n fuel ∧ cut ≤ L ∧ (∃ k, n = 2 ^ k) ∧ F % n = 0 ∧
    F + n ≤ N >>> L ∧
    ∀ fuel', fuel ≤ fuel' → complete π fuel' st L F n = complete π fuel st L F n ∧ CompleteOk π fuel' st L F n

/-- An arrival's part of `CompleteOk` (`completeOk_succ_ne` after the climb): the count it adds below `2^64`,
and on the unit's last arrival the unit's `complete` safe. -/
def ArriveOk (π : KeccakState → KeccakState) (fuel : Nat) (st : Builder) (L F n : Nat) : Prop :=
  let unit := min unitNodes (st.width L)
  let count := st.units L (F / unit) + n
  count < 2 ^ 64 ∧
    (count = unit → CompleteOk π fuel
      { st with units := fun l u ↦ if l = L ∧ u = F / unit then count else st.units l u }
      L (F - F % unit) unit)

theorem pow_lt_eight {k : Nat} : 2 ^ k < 8 ↔ k < 3 := by
  show 2 ^ k < 2 ^ 3 ↔ k < 3
  exact Nat.pow_lt_pow_iff_right (by decide)

/-- **Stage `s`'s fuel `64 - s` reaches the root**: `s` plus the levels from stage `s`'s to the root, plus one
for a group under eight nodes, is at most `63`. After stage `1` each stage below the top climbs a level or
more, and a group under eight nodes is a top stage's, reached by a climb of nine levels or more. -/
theorem stage_fuel {sh : Shape} : ∀ {s : Nat}, sh.IsStage s →
    s + (sh.h - sh.L s) + (if sh.K s < 3 then 1 else 0) ≤ 63
  | 0, _ => by
    have := sh.h_le
    rw [Shape.L_zero]
    split <;> omega
  | 1, hs => by
    have := sh.h_le
    rw [Shape.L_succ, Shape.K_succ, Shape.L_zero]
    split <;> omega
  | s + 2, hs => by
    obtain ⟨hs', ht⟩ := Shape.isStage_succ.mp hs
    have ih := stage_fuel hs'
    have hK := Shape.K_ten hs' ht
    have hH := Shape.H_pos hs' ht
    have hlt := Shape.lt_h hs' ht
    rw [Shape.L_succ (s + 1), Shape.K_succ (s + 1)]
    rw [hK] at ih hlt
    split <;> split at ih <;> omega

/-- **From stage `s`, fuel `64 - s` is enough**: more fuel is the same `complete`, and keeps it safe. Each
recursive call is the next stage's (`Shape.unit_eq`, `Shape.arrive_unit`), and there are at most `64` stages
(`Shape.IsStage.le`). -/
theorem complete_fuel_stage {cx : Ctx} {π : KeccakState → KeccakState} :
    ∀ (f : Nat) {s g : Nat} {st : Builder}, cx.sh.IsStage s → g < cx.sh.G s → st.numLeaves = 2 ^ cx.sh.h →
      st.lanes = cx.sh.lanes → 64 - s ≤ f → ∀ f', f ≤ f' →
        complete π f' st (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) =
          complete π f st (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) ∧
        (CompleteOk π f st (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) →
          CompleteOk π f' st (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s))
  | 0, s, _, _, hs, _, _, _, hf, _, _ => absurd (Shape.IsStage.le hs) (by omega)
  | f + 1, s, g, st, hs, hg, hn, hl, hf, f', hle => by
    obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
    have hw' : 2 ^ cx.sh.K s = st.width (cx.sh.L s) ↔ cx.sh.Top s := by
      rw [Ctx.width_eq (cx := cx) hn]; exact Ctx.top_iff hs
    by_cases ht : cx.sh.Top s
    · have hw := hw'.mpr ht
      refine ⟨by rw [complete, complete, ite_eq_left hw, ite_eq_left hw], fun h ↦ ?_⟩
      rw [CompleteOk, ite_eq_left hw] at h ⊢
      exact h
    · have hw : 2 ^ cx.sh.K s ≠ st.width (cx.sh.L s) := fun h ↦ ht (hw'.mp h)
      rw [complete_succ_ne hw, complete_succ_ne hw, completeOk_succ_ne hw, completeOk_succ_ne hw]
      have hHle := (Shape.H_le (sh := cx.sh) s).1
      have hKH := (Shape.K_succ_ge hs ht).1
      have hH : climbHeight st.lanes (2 ^ cx.sh.K s) = cx.sh.H s := by rw [hl]; rfl
      have hF1 : (g * 2 ^ cx.sh.K s) >>> cx.sh.H s = g * 2 ^ (cx.sh.K s - cx.sh.H s) := by
        rw [Nat.shiftRight_eq_div_pow, pow_mul_div_pow hHle]
      have hn1 : (2 ^ cx.sh.K s) >>> cx.sh.H s = 2 ^ (cx.sh.K s - cx.sh.H s) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_div hHle (by decide)]
      have hu := Shape.arrive_unit hs ht g
      have hfirst : g * 2 ^ (cx.sh.K s - cx.sh.H s) - g * 2 ^ (cx.sh.K s - cx.sh.H s) % 2 ^ cx.sh.K (s + 1) =
          g / cx.sh.R s * 2 ^ cx.sh.K (s + 1) := by
        have := Nat.div_add_mod (g * 2 ^ (cx.sh.K s - cx.sh.H s)) (2 ^ cx.sh.K (s + 1))
        rw [hu] at this
        rw [Nat.mul_comm (g / cx.sh.R s)]
        omega
      have hs1 : cx.sh.IsStage (s + 1) := Shape.isStage_succ.mpr ⟨hs, ht⟩
      have hgu : g / cx.sh.R s < cx.sh.G (s + 1) :=
        (Nat.div_lt_iff_lt_mul (Shape.R_pos s)).mpr (by rw [← Shape.G_succ hs ht]; exact hg)
      simp only [hH, hF1, hn1, Builder.width, climb_numLeaves, hn, Shape.unit_eq hs ht, hu, hfirst]
      refine ⟨?_, fun h ↦ ⟨h.1, h.2.1, fun hc ↦
        (complete_fuel_stage f hs1 hgu (by rfl) (by simp [hl]) (by omega) f'' (by omega)).2 (h.2.2 hc)⟩⟩
      split
      · exact (complete_fuel_stage f hs1 hgu (by rfl) (by simp [hl]) (by omega) f'' (by omega)).1
      · rfl

/-! ## In a run -/

section Run

variable {cx : Ctx} {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool} {φ : Nat → Nat → GS}

/-- In a run, a task about to climb holds a group of a stage, at `complete`'s place. -/
theorem held_of_node (hR : cx.Run x B0 C B φ) {t fuel L F n : Nat} (hx : x.2 t = .node fuel L F n) :
    ∃ s g, φ s g = .held t ∧ fuel = 64 - s ∧ L = cx.sh.L s ∧ F = g * 2 ^ cx.sh.K s ∧
      n = 2 ^ cx.sh.K s := by
  have h0 : ¬ AtStart (x.2 t) := by rintro ⟨_, _, h⟩; rw [hx] at h; cases h
  obtain ⟨s, g, hh | hc⟩ := holder_of_run hR h0 (fun _ _ ↦ by rw [hx]; exact AbsorbPc.noConfusion)
    (by rw [hx]; exact AbsorbPc.noConfusion)
  · have h := hx.symm.trans (hR.inv.held s g t hh)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := AbsorbPc.node.inj h
    exact ⟨s, g, hh, rfl, rfl, rfl, rfl⟩
  · have h := hx.symm.trans (hR.inv.climbed s g t hc)
    cases h

/-- In a run, a task about to arrive has climbed a group of a stage below the top, at `complete`'s place. -/
theorem climbed_of_arrive (hR : cx.Run x B0 C B φ) {t fuel L F n : Nat} (hx : x.2 t = .arrive fuel L F n) :
    ∃ s g, φ s g = .climbed t ∧ fuel = 64 - (s + 1) ∧ L = cx.sh.L s + cx.sh.H s ∧
      F = g * 2 ^ (cx.sh.K s - cx.sh.H s) ∧ n = 2 ^ (cx.sh.K s - cx.sh.H s) := by
  have h0 : ¬ AtStart (x.2 t) := by rintro ⟨_, _, h⟩; rw [hx] at h; cases h
  obtain ⟨s, g, hh | hc⟩ := holder_of_run hR h0 (fun _ _ ↦ by rw [hx]; exact AbsorbPc.noConfusion)
    (by rw [hx]; exact AbsorbPc.noConfusion)
  · have h := hx.symm.trans (hR.inv.held s g t hh)
    cases h
  · have h := hx.symm.trans (hR.inv.climbed s g t hc)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := AbsorbPc.arrive.inj h
    exact ⟨s, g, hc, rfl, rfl, rfl, rfl⟩

/-- **Every unit's count is at most a unit**: a stage's count is its arrived groups' nodes, at most the unit's
`2^K (s + 1) ≤ UNIT`; a level no stage arrives at counts nothing. -/
theorem units_le_of_inv {J : Nat → Bool} (hI : cx.Inv x B φ J) (l u : Nat) : x.1.units l u ≤ unitNodes := by
  by_cases h : ∃ s, cx.sh.IsStage s ∧ ¬ cx.sh.Top s ∧ l = cx.sh.L s + cx.sh.H s
  · obtain ⟨s, hs, ht, rfl⟩ := h
    have hKH := (Shape.K_succ_ge hs ht).1
    rw [hI.count s u hs ht]
    calc 2 ^ (cx.sh.K s - cx.sh.H s) * cx.cnt φ s u
        ≤ 2 ^ (cx.sh.K s - cx.sh.H s) * cx.sh.R s := Nat.mul_le_mul_left _ (Ctx.cnt_le φ s u)
      _ = 2 ^ cx.sh.K (s + 1) := by unfold Shape.R; rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by rw [Shape.K_succ]; omega)
  · rw [hI.count0 l u fun s hs ht he ↦ h ⟨s, hs, ht, he⟩]
    exact Nat.zero_le _

/-- A task's arrival step, on the configuration. -/
theorem advStep_arrive {t fuel L F n : Nat} (hx : x.2 t = .arrive fuel L F n) :
    cx.advStep t x =
      ({ x.1 with units := fun l u ↦ if l = L ∧ u = F / min unitNodes (x.1.width L) then
          x.1.units L (F / min unitNodes (x.1.width L)) + n else x.1.units l u },
        upd x.2 t (if x.1.units L (F / min unitNodes (x.1.width L)) + n = min unitNodes (x.1.width L) then
          .node fuel L (F - F % min unitNodes (x.1.width L)) (min unitNodes (x.1.width L)) else .done)) := by
  show ((absorbStep cx.π (x.2 t) x.1).1, upd x.2 t (absorbStep cx.π (x.2 t) x.1).2) = _
  rw [hx]; rfl

/-- A task's climb below the whole level, on the configuration. -/
theorem advStep_node {t fuel L F n : Nat} (hx : x.2 t = .node (fuel + 1) L F n) (hw : n ≠ x.1.width L) :
    cx.advStep t x =
      (x.1.climb cx.π L F n (climbHeight x.1.lanes n),
        upd x.2 t (.arrive fuel (L + climbHeight x.1.lanes n) (F >>> climbHeight x.1.lanes n)
          (n >>> climbHeight x.1.lanes n))) := by
  show ((absorbStep cx.π (x.2 t) x.1).1, upd x.2 t (absorbStep cx.π (x.2 t) x.1).2) = _
  rw [hx]
  simp only [absorbStep, ite_eq_right hw]
  rfl

/-- An arrival's part of `CompleteOk`, from `CompleteOk` of the climbs a run's tasks stand at. -/
theorem arriveOk_of_run {fuel : Nat}
    (IH : ∀ {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool} {φ : Nat → Nat → GS},
      cx.Run x B0 C B φ → ∀ {t L F n : Nat}, x.2 t = .node fuel L F n → CompleteOk cx.π fuel x.1 L F n)
    (hR : cx.Run x B0 C B φ) {t L F n : Nat} (hx : x.2 t = .arrive fuel L F n) :
    ArriveOk cx.π fuel x.1 L F n := by
  obtain ⟨B1, φ1, hR1⟩ := hR.step t
  have hx1 := advStep_arrive (cx := cx) hx
  have hu := units_le_of_inv hR1.inv L (F / min unitNodes (x.1.width L))
  rw [hx1] at hu
  simp only [and_self, ite_true] at hu
  refine ⟨Nat.lt_of_le_of_lt hu (by decide), fun he ↦ ?_⟩
  have hpc : (cx.advStep t x).2 t =
      .node fuel L (F - F % min unitNodes (x.1.width L)) (min unitNodes (x.1.width L)) := by
    rw [hx1]; simp only [upd, ite_true]; exact ite_eq_left he
  have h := IH hR1 hpc
  rw [hx1] at h
  exact h

/-- **In a run, a task about to climb has its `complete` safe** (`CompleteOk`), by its own steps from there:
its group is written (`Inv.base`), its climb and arrival are the configuration's next steps (`Ctx.Run.step`),
whose counts are at most a unit (`units_le_of_inv`). -/
theorem completeOk_of_run : ∀ (fuel : Nat) {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool}
    {φ : Nat → Nat → GS}, cx.Run x B0 C B φ → ∀ {t L F n : Nat}, x.2 t = .node fuel L F n →
      CompleteOk cx.π fuel x.1 L F n
  | 0, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | fuel + 1, x, _, _, _, _, hR, t, L, F, n, hx => by
    have hin : ∀ i, F ≤ i → i < F + n → (x.1.nodes L i).isSome := by
      obtain ⟨s, g, hh, -, rfl, rfl, rfl⟩ := held_of_node hR hx
      exact hR.inv.base s g (by rw [hh]; exact GS.noConfusion)
    by_cases hw : n = x.1.width L
    · rw [CompleteOk, ite_eq_left hw]
      exact ⟨hin, trivial⟩
    · rw [completeOk_succ_ne hw]
      obtain ⟨B1, φ1, hR1⟩ := hR.step t
      have hx1 := advStep_node (cx := cx) hx hw
      have hpc : (cx.advStep t x).2 t = .arrive fuel (L + climbHeight x.1.lanes n)
          (F >>> climbHeight x.1.lanes n) (n >>> climbHeight x.1.lanes n) := by
        rw [hx1]; simp only [upd, ite_true]
      have h := arriveOk_of_run (fun hR' _ _ _ _ hx' ↦ completeOk_of_run fuel hR' hx') hR1 hpc
      rw [hx1] at h
      exact ⟨hin, h⟩

/-- A group of stage `s` whose `complete` with fuel `64 - s` is safe is `GroupOk` (`stage_fuel`). -/
theorem groupOk_stage {J : Nat → Bool} (hI : cx.Inv x B φ J) {s g : Nat} (hs : cx.sh.IsStage s)
    (hg : g < cx.sh.G s) (hok : CompleteOk cx.π (64 - s) x.1 (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s)) :
    GroupOk cx.π (2 ^ cx.sh.h) cx.sh.c (64 - s) x.1 (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) := by
  have hle := Shape.le_h hs
  have hfuel := stage_fuel hs
  have hs63 := Shape.IsStage.le hs
  unfold GroupOk
  refine ⟨hok, ?_, Shape.L_mono (sh := cx.sh) (Nat.zero_le s), ⟨_, rfl⟩, Nat.mul_mod_left _ _, ?_,
    fun fuel' hle' ↦ ?_⟩
  · unfold Fuel
    rw [Nat.log2_two_pow]
    by_cases hk : cx.sh.K s < 3
    · rw [ite_eq_left (pow_lt_eight.mpr hk)]; rw [ite_eq_left hk] at hfuel; omega
    · rw [ite_eq_right (fun h ↦ hk (pow_lt_eight.mp h))]; rw [ite_eq_right hk] at hfuel; omega
  · have hg' : g + 1 ≤ 2 ^ (cx.sh.h - cx.sh.L s - cx.sh.K s) := hg
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide)]
    calc g * 2 ^ cx.sh.K s + 2 ^ cx.sh.K s = (g + 1) * 2 ^ cx.sh.K s := by rw [Nat.succ_mul]
      _ ≤ 2 ^ (cx.sh.h - cx.sh.L s - cx.sh.K s) * 2 ^ cx.sh.K s := Nat.mul_le_mul_right _ hg'
      _ = 2 ^ (cx.sh.h - cx.sh.L s) := by rw [← Nat.pow_add]; congr 1; omega
  · have h := complete_fuel_stage (π := cx.π) (64 - s) hs hg hI.numLeaves hI.lanes (Nat.le_refl _)
      fuel' hle'
    exact ⟨h.1, h.2 hok⟩

/-- **In a run, a task about to climb stands at a `GroupOk` group**: `CompleteOk`, and its stage's group of
`2^K s` nodes of level `L s` from `g * 2^K s`, fuel `64 - s`. -/
theorem groupOk_of_run (hR : cx.Run x B0 C B φ) {t fuel L F n : Nat} (hx : x.2 t = .node fuel L F n) :
    GroupOk cx.π (2 ^ cx.sh.h) cx.sh.c fuel x.1 L F n := by
  have hok := completeOk_of_run fuel hR hx
  obtain ⟨s, g, hh, rfl, rfl, rfl, rfl⟩ := held_of_node hR hx
  obtain ⟨hs, hg, -⟩ := hR.inv.rng s g (by rw [hh]; exact GS.noConfusion)
  exact groupOk_stage hR.inv hs hg hok

/-- **A climb over a band already written is nothing**: a climb that writes no node the builder lacks, of a builder
whose nodes are the specification's. -/
theorem climb_idem {st : Builder} (hg : Good cx.π cx.word st) {level first n height : Nat}
    (hW : ∀ j i, (st.climb cx.π level first n height).Written j i ↔ st.Written j i) :
    st.climb cx.π level first n height = st := by
  have hg' := good_climb hg level first n height
  rw [climb_with]
  refine Ctx.builder_ext rfl rfl rfl rfl (funext fun j ↦ funext fun i ↦ ?_) rfl
  show (st.climb cx.π level first n height).nodes j i = st.nodes j i
  cases h : st.nodes j i with
  | none =>
    cases h' : (st.climb cx.π level first n height).nodes j i with
    | none => rfl
    | some v =>
      have := (hW j i).mp (by simp [Written, h'])
      simp [Written, h] at this
  | some v =>
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((hW j i).mpr (by simp [Written, h]))
    rw [hv', hg' j i v' hv', hg j i v h]

/-- **In a run, a task about to arrive stands after a climb of a `GroupOk` group** of the configuration's
builder: its stage's group, whose climb (`complete`'s height) is nothing now, its band written. -/
theorem arrive_group_of_run (hR : cx.Run x B0 C B φ) {t fuel L' F' n' : Nat} (hx : x.2 t = .arrive fuel L' F' n') :
    ∃ L F n, n ≠ x.1.width L ∧ L' = L + climbHeight x.1.lanes n ∧ F' = F >>> climbHeight x.1.lanes n ∧
      n' = n >>> climbHeight x.1.lanes n ∧ GroupOk cx.π (2 ^ cx.sh.h) cx.sh.c (fuel + 1) x.1 L F n ∧
      x.1.climb cx.π L F n (climbHeight x.1.lanes n) = x.1 := by
  obtain ⟨s, g, hc, rfl, rfl, rfl, rfl⟩ := climbed_of_arrive hR hx
  have hI := hR.inv
  obtain ⟨hs, hg, -⟩ := hI.rng s g (by rw [hc]; exact GS.noConfusion)
  have ht := hI.top s g t hc
  have hs63 := Shape.IsStage.le hs
  have hHle := (Shape.H_le (sh := cx.sh) s).1
  have hH : climbHeight x.1.lanes (2 ^ cx.sh.K s) = cx.sh.H s := by rw [hI.lanes]; rfl
  have hw : 2 ^ cx.sh.K s ≠ x.1.width (cx.sh.L s) := fun h ↦
    ht ((Ctx.top_iff hs).mp (h.trans (Ctx.width_eq hI.numLeaves _)))
  have hF1 : (g * 2 ^ cx.sh.K s) >>> cx.sh.H s = g * 2 ^ (cx.sh.K s - cx.sh.H s) := by
    rw [Nat.shiftRight_eq_div_pow, pow_mul_div_pow hHle]
  have hn1 : (2 ^ cx.sh.K s) >>> cx.sh.H s = 2 ^ (cx.sh.K s - cx.sh.H s) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_div hHle (by decide)]
  have hbase := hI.base s g (by rw [hc]; exact GS.noConfusion)
  -- the band is the climbed group's, written (`Inv.nodes`)
  have hidem : x.1.climb cx.π (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) (cx.sh.H s) = x.1 := by
    refine climb_idem hI.good fun j i ↦ ?_
    rw [climb_exact _ _ _ _ _ (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 hHle) _) (Nat.pow_dvd_pow 2 hHle)
      hbase]
    refine ⟨fun h ↦ h.elim id fun hb ↦ (hI.nodes j i).mpr (.inr ⟨s, g, by rw [hc]; trivial, ?_⟩), .inl⟩
    rw [Ctx.inBand, Shape.bandH_not_top ht]
    exact hb
  have hfuel : 64 - (s + 1) + 1 = 64 - s := by omega
  refine ⟨cx.sh.L s, g * 2 ^ cx.sh.K s, 2 ^ cx.sh.K s, hw, by rw [hH], by rw [hH, hF1],
    by rw [hH, hn1], ?_, by rw [hH, hidem]⟩
  rw [hfuel]
  refine groupOk_stage hI hs hg ?_
  rw [← hfuel, completeOk_succ_ne hw]
  refine ⟨hbase, ?_⟩
  have ha := arriveOk_of_run (fun hR' _ _ _ _ hx' ↦ completeOk_of_run _ hR' hx') hR hx
  simp only [hH, hidem, hF1, hn1]
  exact ha

/-- **In a run, a task about to arrive adds into a unit of the builder**, whose count stays below `2^64`; on the
unit's last arrival, the unit is a `GroupOk` group of the builder with that count. -/
theorem arrive_of_run (hR : cx.Run x B0 C B φ) {t fuel L F n : Nat} (hx : x.2 t = .arrive fuel L F n) :
    InUnits (2 ^ cx.sh.h) L (F / min unitNodes (x.1.width L)) ∧
      x.1.units L (F / min unitNodes (x.1.width L)) + n ≤ unitNodes ∧
      (x.1.units L (F / min unitNodes (x.1.width L)) + n = min unitNodes (x.1.width L) →
        GroupOk cx.π (2 ^ cx.sh.h) cx.sh.c fuel
          { x.1 with units := fun l u ↦ if l = L ∧ u = F / min unitNodes (x.1.width L) then
            x.1.units L (F / min unitNodes (x.1.width L)) + n else x.1.units l u }
          L (F - F % min unitNodes (x.1.width L)) (min unitNodes (x.1.width L))) := by
  obtain ⟨B1, φ1, hR1⟩ := hR.step t
  have hx1 := advStep_arrive (cx := cx) hx
  refine ⟨?_, ?_, fun he ↦ ?_⟩
  · obtain ⟨s, g, hc, -, rfl, rfl, rfl⟩ := climbed_of_arrive hR hx
    obtain ⟨hs, hg, -⟩ := hR.inv.rng s g (by rw [hc]; exact GS.noConfusion)
    have htop := hR.inv.top s g t hc
    have hN2 : x.1.numLeaves = 2 ^ cx.sh.h := hR.inv.numLeaves
    have hunit : min unitNodes (x.1.width (cx.sh.L s + cx.sh.H s)) = 2 ^ cx.sh.K (s + 1) := by
      rw [Builder.width, hN2]; exact Shape.unit_eq hs htop
    have hu : g * 2 ^ (cx.sh.K s - cx.sh.H s) / min unitNodes (x.1.width (cx.sh.L s + cx.sh.H s)) =
        g / cx.sh.R s := by rw [hunit]; exact Shape.arrive_unit hs htop g
    have hs1 : cx.sh.IsStage (s + 1) := Shape.isStage_succ.mpr ⟨hs, htop⟩
    have hle1 := Shape.le_h hs1
    have hL1 : cx.sh.L (s + 1) = cx.sh.L s + cx.sh.H s := Shape.L_succ s
    have hK1 : cx.sh.K (s + 1) = min 10 (cx.sh.h - cx.sh.L s - cx.sh.H s) := Shape.K_succ s
    have hgu : g / cx.sh.R s < cx.sh.G (s + 1) :=
      (Nat.div_lt_iff_lt_mul (Shape.R_pos s)).mpr (by rw [← Shape.G_succ hs htop]; exact hg)
    have hGmul : cx.sh.G (s + 1) * 2 ^ cx.sh.K (s + 1) = 2 ^ (cx.sh.h - cx.sh.L (s + 1)) := by
      unfold Shape.G; rw [← Nat.pow_add]; congr 1; omega
    have hG1024 : cx.sh.G (s + 1) * 1024 ≤ 2 ^ (cx.sh.h - cx.sh.L (s + 1)) + 1023 := by
      by_cases hk : cx.sh.K (s + 1) = 10
      · simp only [hk, Nat.reducePow] at hGmul; omega
      · have hG1 : cx.sh.G (s + 1) = 1 := by
          unfold Shape.G; rw [show cx.sh.h - cx.sh.L (s + 1) - cx.sh.K (s + 1) = 0 by omega]
        have := Nat.one_le_two_pow (n := cx.sh.h - cx.sh.L (s + 1))
        omega
    rw [hu]
    refine ⟨by rw [Nat.log2_two_pow]; omega, ?_⟩
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide), ← hL1]
    unfold unitSize
    exact Nat.lt_of_lt_of_le hgu ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega))
  · have hu := units_le_of_inv hR1.inv L (F / min unitNodes (x.1.width L))
    rw [hx1] at hu
    simp only [and_self, ite_true] at hu
    exact hu
  · have hpc : (cx.advStep t x).2 t =
        .node fuel L (F - F % min unitNodes (x.1.width L)) (min unitNodes (x.1.width L)) := by
      rw [hx1]; simp only [upd, ite_true]; exact ite_eq_left he
    have h := groupOk_of_run hR1 hpc
    rw [hx1] at h
    exact h

end Run

/-! ## Under the representation -/

section Rep

variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
  {Arena Free : BitVec 64 → Prop} {first : Nat} {m : DataMem × (Claim → MLoc)} {x : MerkleConf}

/-- The representation's tree is the run's: `2^h` leaves, cut at `c`. -/
theorem shape_of_rep (hR : Rep cx p base uptr N cut d0 Arena Free first m x) :
    N = 2 ^ cx.sh.h ∧ cut = cx.sh.c := by
  obtain ⟨B0, C, B, φ, hRun⟩ := hR.2.2.2.2.2
  exact ⟨hR.1.numLeaves_eq.symm.trans hRun.inv.numLeaves, hR.1.cut_eq.symm.trans hRun.inv.cut⟩

/-- **A task about to climb, under the representation, stands at a `GroupOk` group** of the builder memory
represents: `complete`'s inputs written, its counts below `2^64`, fuel to the root (so `fuel > 0`), an aligned
power-of-two group of a level from the cut up. Any claims' states, any interleaving the run reaches. -/
theorem groupOk_of_rep (hR : Rep cx p base uptr N cut d0 Arena Free first m x) {t fuel L F n : Nat}
    (hx : x.2 t = .node fuel L F n) : GroupOk cx.π N cut fuel x.1 L F n := by
  obtain ⟨B0, C, B, φ, hRun⟩ := hR.2.2.2.2.2
  obtain ⟨rfl, rfl⟩ := shape_of_rep hR
  exact groupOk_of_run hRun hx

/-- **A task about to arrive, under the representation**: its unit `F / min UNIT (N >> L)` is one memory holds
(`InUnits`), whose counter word is the builder's count; the count plus `n` stays below `2^64`; on the unit's last
arrival the unit is a `GroupOk` group of the builder with that count (`cstep_arrive`'s step). -/
theorem arrive_of_rep (hR : Rep cx p base uptr N cut d0 Arena Free first m x) {t fuel L F n : Nat}
    (hx : x.2 t = .arrive fuel L F n) :
    InUnits N L (F / min unitNodes (N >>> L)) ∧
      wordOf m.1 (unitAddr uptr L (F / min unitNodes (N >>> L))) 8 = x.1.units L (F / min unitNodes (N >>> L)) ∧
      x.1.units L (F / min unitNodes (N >>> L)) + n < 2 ^ 64 ∧
      (x.1.units L (F / min unitNodes (N >>> L)) + n = min unitNodes (N >>> L) →
        GroupOk cx.π N cut fuel
          { x.1 with units := fun l u ↦ if l = L ∧ u = F / min unitNodes (N >>> L) then
            x.1.units L (F / min unitNodes (N >>> L)) + n else x.1.units l u }
          L (F - F % min unitNodes (N >>> L)) (min unitNodes (N >>> L))) := by
  obtain ⟨B0, C, B, φ, hRun⟩ := hR.2.2.2.2.2
  have hM := hR.1
  obtain ⟨rfl, rfl⟩ := shape_of_rep hR
  have hw : x.1.width L = 2 ^ cx.sh.h >>> L := by rw [Builder.width, hRun.inv.numLeaves]
  have h := arrive_of_run hRun hx
  rw [hw] at h
  obtain ⟨hin, hle, hok⟩ := h
  have hbound : x.1.units L (F / min unitNodes (2 ^ cx.sh.h >>> L)) < 256 ^ 8 :=
    Nat.lt_of_le_of_lt (units_le_of_inv hRun.inv _ _) (by decide)
  exact ⟨hin, (wordAt_of_digits hbound (hM.units_eq _ _ hin)).2,
    Nat.lt_of_le_of_lt hle (by decide), hok⟩

/-- **A claimed task, under the representation, is a block of the tree claimed at its first row with its
rows** (`cstep_start`'s step then writes its nodes of the cut). -/
theorem claimed_of_rep (hR : Rep cx p base uptr N cut d0 Arena Free first m x) {t f : Nat}
    {rows : List (List UInt8)} (hx : x.2 t = .claimed f rows) :
    t < cx.G0 ∧ f = t * 2 ^ cx.sh.b ∧ rows = cx.rows t := by
  obtain ⟨B0, C, B, φ, hRun⟩ := hR.2.2.2.2.2
  obtain ⟨h1, -, h3, h4⟩ := claimed_of_run hRun hx
  exact ⟨h1, h3, h4⟩

/-- **Every node the builder holds is the specification's** (`Good`, which a climb keeps: `good_climb`). -/
theorem spec_of_rep (hR : Rep cx p base uptr N cut d0 Arena Free first m x) : Good cx.π cx.word x.1 := by
  obtain ⟨B0, C, B, φ, hRun⟩ := hR.2.2.2.2.2
  exact hRun.inv.good

/-- **The builder's written nodes are the specification's digests in memory.** -/
theorem node_bytes_of_rep (hR : Rep cx p base uptr N cut d0 Arena Free first m x) {j i : Nat}
    (hin : InTree N cut j i) (hw : (x.1.nodes j i).isSome) :
    ∀ k < 32, m.1.get? (nodeAddr base N cut j i + BitVec.ofNat 64 k) = some (nodeByte cx j i k) := by
  obtain ⟨B0, C, B, φ, hRun⟩ := hR.2.2.2.2.2
  intro k hk
  rw [nodesAt_of_rep hRun.inv.good hR.1 j i hin k hk]
  exact ite_eq_left hw

/-- **A task about to arrive, under the representation, stands after a climb of a `GroupOk` group** of the builder
memory represents, with one more fuel: the climb `complete` takes from it (height `climbHeight`) is nothing now,
so `complete`'s state before the climb is the builder itself. -/
theorem arrive_group_of_rep (hR : Rep cx p base uptr N cut d0 Arena Free first m x) {t fuel L' F' n' : Nat}
    (hx : x.2 t = .arrive fuel L' F' n') :
    ∃ L F n, n ≠ x.1.width L ∧ L' = L + climbHeight x.1.lanes n ∧ F' = F >>> climbHeight x.1.lanes n ∧
      n' = n >>> climbHeight x.1.lanes n ∧ GroupOk cx.π N cut (fuel + 1) x.1 L F n ∧
      x.1.climb cx.π L F n (climbHeight x.1.lanes n) = x.1 := by
  obtain ⟨B0, C, B, φ, hRun⟩ := hR.2.2.2.2.2
  obtain ⟨rfl, rfl⟩ := shape_of_rep hR
  exact arrive_group_of_run hRun hx

/-- **A task's fuel is at most `64`**: a climb's place holds `64 - s` at stage `s`, an arrival's `64 - (s + 1)`
(`held_of_node`, `climbed_of_arrive`). -/
theorem fuel_le_of_rep (hR : Rep cx p base uptr N cut d0 Arena Free first m x) {t fuel L F n : Nat}
    (hx : x.2 t = .node fuel L F n ∨ x.2 t = .arrive fuel L F n) : fuel ≤ 64 := by
  obtain ⟨B0, C, B, φ, hRun⟩ := hR.2.2.2.2.2
  rcases hx with hx | hx
  · obtain ⟨s, g, -, rfl, -⟩ := held_of_node hRun hx
    exact Nat.sub_le _ _
  · obtain ⟨s, g, -, rfl, -⟩ := climbed_of_arrive hRun hx
    exact Nat.sub_le _ _

end Rep

end MerkleInst

end

#guard_axioms MerkleInst.completeOk_of_run
#guard_axioms MerkleInst.groupOk_of_rep
#guard_axioms MerkleInst.arrive_of_rep
#guard_axioms MerkleInst.node_bytes_of_rep
#guard_axioms MerkleInst.fuel_le_of_rep
#guard_axioms MerkleInst.arrive_group_of_rep
#guard_axioms MerkleInst.spec_of_rep
#guard_axioms MerkleInst.claimed_of_rep

end ProverAsm.Runtime
