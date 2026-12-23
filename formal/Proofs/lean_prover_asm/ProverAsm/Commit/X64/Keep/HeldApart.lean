module

public import ProverAsm.Commit.X64.Keep.CompleteBand
public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Run

/-!
# Two held groups' climbs are apart, at any levels

`band_apart` separates two groups' climbs of one level. Two concurrent climbs may stand at different levels,
and then only the model separates them: in the concurrent absorbs' invariant (`Ctx.Inv`), a task that stands
at a group (`.node`) holds it (`run_held_of_node`), and a held group's band holds no node of another group's
band, nor of the nodes another group climbs from (`inv_held_apart`):

- one stage: the groups are aligned and apart (`inBand_inj`);
- a lower stage `s` below `s'`: its band ends at the level `L (s + 1) ≤ L s'` where `s'`'s bands begin; it
  meets the nodes a group of `s'` climbs from only at `s' = s + 1`, and then the group of `s` is in that unit,
  which is available only once every group of it arrived (`Inv.rng`), so not held.

On the machine (`band_held_apart`): `complete`'s climb of a held group writes its band (`climbBand`, at the
stage's first node and height, `climbOf_stage`), which holds no byte of another group's band or nodes
(`band_node`, `nodes_node`, `site_inj`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Commit.X64.Complete
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder

@[expose] public section

section
variable {cx : Ctx}

/-- Node `i` of level `j` is one of the nodes group `g` of stage `s` climbs from. -/
def InGroup (cx : Ctx) (s g j i : Nat) : Prop :=
  j = cx.sh.L s ∧ g * 2 ^ cx.sh.K s ≤ i ∧ i < g * 2 ^ cx.sh.K s + 2 ^ cx.sh.K s

/-- A node of group `g`'s band `d` levels up: `g · 2^(K - d) ≤ i < (g + 1) · 2^(K - d)`. -/
theorem inBand_bounds {s g j i : Nat} (h : cx.inBand s g j i) :
    ∃ d, 1 ≤ d ∧ d ≤ cx.sh.bandH s ∧ j = cx.sh.L s + d ∧ g * 2 ^ (cx.sh.K s - d) ≤ i ∧
      i < (g + 1) * 2 ^ (cx.sh.K s - d) := by
  obtain ⟨d, h1, h2, h3, h4, h5⟩ := h
  have hdK : d ≤ cx.sh.K s := Nat.le_trans h2 (Ctx.bandH_le (cx := cx) s)
  refine ⟨d, h1, h2, h3, ?_, ?_⟩
  · rwa [pow_mul_div_pow hdK] at h4
  · rwa [show g * 2 ^ cx.sh.K s + 2 ^ cx.sh.K s = (g + 1) * 2 ^ cx.sh.K s by
      rw [Nat.add_mul, Nat.one_mul], pow_mul_div_pow hdK] at h5

/-- A band's levels: above its stage's level, at most its height above. -/
theorem inBand_level {s g j i : Nat} (h : cx.inBand s g j i) :
    cx.sh.L s < j ∧ j ≤ cx.sh.L s + cx.sh.bandH s := by
  obtain ⟨d, h1, h2, rfl, -⟩ := h
  omega

/-- **One stage's bands are apart**: a node of two groups' bands of a stage is of one group. -/
theorem inBand_inj {s g g' j i : Nat} (h : cx.inBand s g j i) (h' : cx.inBand s g' j i) : g = g' := by
  obtain ⟨d, -, -, rfl, a1, a2⟩ := inBand_bounds h
  obtain ⟨d', -, -, hj, b1, b2⟩ := inBand_bounds h'
  obtain rfl : d' = d := by omega
  exact (Nat.div_eq_of_lt_le a1 a2).symm.trans (Nat.div_eq_of_lt_le b1 b2)

/-- **A held group's band is apart from every other group's band and nodes**, any stage: a group held by a task
(`hh`) and another that is not pending (`hne`). -/
theorem inv_held_apart {x : Conf} {B : Nat → Bool} {φ : Nat → Nat → GS} {J : Nat → Bool}
    (hI : cx.Inv x B φ J) {s g t s' g' : Nat} (hh : φ s g = .held t) (hne : φ s' g' ≠ .pend)
    (hsg : ¬ (s = s' ∧ g = g')) {j i : Nat} (hb : cx.inBand s g j i) :
    ¬ cx.inBand s' g' j i ∧ ¬ InGroup cx s' g' j i := by
  have hs := (hI.rng s g (by rw [hh]; exact GS.noConfusion)).1
  obtain ⟨hs', -, hav'⟩ := hI.rng s' g' hne
  obtain ⟨hl1, hl2⟩ := inBand_level hb
  rcases Nat.lt_trichotomy s s' with hlt | rfl | hlt
  · -- `s` below `s'`: its band ends at `L (s + 1) ≤ L s'`
    have hnt : ¬ cx.sh.Top s := hs' s hlt
    rw [Shape.bandH_not_top hnt] at hl2
    have hL1 : cx.sh.L (s + 1) ≤ cx.sh.L s' := Shape.L_mono hlt
    rw [Shape.L_succ] at hL1
    refine ⟨fun hb' ↦ ?_, fun ⟨hj, i1, i2⟩ ↦ ?_⟩
    · have := (inBand_level hb').1
      omega
    · -- the nodes of `s'` meet the band only at its top level, `s' = s + 1`
      obtain rfl : s' = s + 1 := by
        refine Decidable.byContradiction fun hne1 ↦ ?_
        have hH := Shape.H_pos (sh := cx.sh) (s := s) (fun s'' h'' ↦ hs' s'' (by omega)) (hs' (s + 1) (by omega))
        have hL2 : cx.sh.L (s + 2) ≤ cx.sh.L s' := Shape.L_mono (by omega)
        rw [Shape.L_succ, Shape.L_succ] at hL2
        omega
      obtain ⟨d, -, hd, rfl, a1, a2⟩ := inBand_bounds hb
      rw [Shape.bandH_not_top hnt] at hd
      rw [Shape.L_succ] at hj
      obtain rfl : d = cx.sh.H s := by omega
      -- the group of `s` is in the unit `g'` of `s + 1`
      have hK := (Shape.K_succ_ge hs hnt).1
      have hR : 2 ^ cx.sh.K (s + 1) = 2 ^ (cx.sh.K s - cx.sh.H s) * cx.sh.R s := by
        unfold Shape.R
        rw [← Nat.pow_add]
        congr 1
        omega
      have e1 : i / 2 ^ (cx.sh.K s - cx.sh.H s) = g := Nat.div_eq_of_lt_le a1 a2
      have e2 : i / 2 ^ cx.sh.K (s + 1) = g' :=
        Nat.div_eq_of_lt_le i1 (by rw [Nat.add_mul, Nat.one_mul]; exact i2)
      rw [hR, ← Nat.div_div_eq_div_mul, e1] at e2
      have hav2 : ∀ g'' < cx.sh.R s, φ s (g' * cx.sh.R s + g'') = .arr := hav'
      have ha := hav2 (g % cx.sh.R s) (Nat.mod_lt _ (Shape.R_pos s))
      rw [← e2, ← Ctx.unit_split, hh] at ha
      cases ha
  · -- one stage
    have hg : g ≠ g' := fun e ↦ hsg ⟨rfl, e⟩
    exact ⟨fun hb' ↦ hg (inBand_inj hb hb'), fun hG ↦ by have := hG.1; omega⟩
  · -- `s'` below `s`: its band and nodes end at `L (s' + 1) ≤ L s`
    have hnt : ¬ cx.sh.Top s' := hs s' hlt
    have hL1 : cx.sh.L (s' + 1) ≤ cx.sh.L s := Shape.L_mono hlt
    rw [Shape.L_succ] at hL1
    refine ⟨fun hb' ↦ ?_, fun hG ↦ ?_⟩
    · have := (inBand_level hb').2
      rw [Shape.bandH_not_top hnt] at this
      omega
    · have := (Shape.H_le (sh := cx.sh) s').1
      have := hG.1
      omega

/-- **A task that stands at a group holds it**: in a run of the absorbs, a task at `.node` holds a group `g` of
a stage `s` (`φ s g = .held t`), which fixes its place. -/
theorem run_held_of_node {x : Conf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool}
    {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ) {t fuel L F n : Nat} (h : x.2 t = .node fuel L F n) :
    ∃ s g, φ s g = .held t ∧ fuel = 64 - s ∧ L = cx.sh.L s ∧ F = g * 2 ^ cx.sh.K s ∧
      n = 2 ^ cx.sh.K s := by
  have hB : B t = true := by
    refine Decidable.byContradiction fun hB ↦ ?_
    rw [Bool.not_eq_true] at hB
    by_cases ht : t < cx.G0
    · rw [hR.fresh t ht hB] at h
      unfold Ctx.freshPc at h
      split at h <;> cases h
    · rw [hR.outside t (by omega)] at h
      cases h
  rcases hR.inv.done t rfl hB with ⟨s, g, hs⟩ | hd
  · cases hφ : φ s g with
    | pend => rw [hφ] at hs; exact hs.elim
    | arr => rw [hφ] at hs; exact hs.elim
    | held t' =>
      rw [hφ] at hs
      obtain rfl : t' = t := hs
      rw [hR.inv.held s g t' hφ] at h
      obtain ⟨h1, h2, h3, h4⟩ := AbsorbPc.node.inj h
      exact ⟨s, g, hφ, h1.symm, h2.symm, h3.symm, h4.symm⟩
    | climbed t' =>
      rw [hφ] at hs
      obtain rfl : t' = t := hs
      rw [hR.inv.climbed s g t' hφ] at h
      cases h
  · rw [hd] at h
    cases h

/-- A stage's group fits its level. -/
theorem group_fit {s g : Nat} (hs : cx.sh.IsStage s) (hg : g < cx.sh.G s) :
    g * 2 ^ cx.sh.K s + 2 ^ cx.sh.K s ≤ 2 ^ (cx.sh.h - cx.sh.L s) := by
  have hle := Shape.le_h hs
  unfold Shape.G at hg
  have e : 2 ^ (cx.sh.h - cx.sh.L s) = 2 ^ (cx.sh.h - cx.sh.L s - cx.sh.K s) * 2 ^ cx.sh.K s := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [e, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hg

/-- **`complete`'s climb of a stage's group** starts at the group's first node and climbs the stage's band: four
lanes, `2^h` leaves. -/
theorem climbOf_stage {c : Call} (hN : c.N = 2 ^ cx.sh.h) (hl : cx.sh.lanes = 4) {s g : Nat}
    (hs : cx.sh.IsStage s) (hg : g < cx.sh.G s) :
    c.climbOf (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) = (g * 2 ^ cx.sh.K s, cx.sh.bandH s) := by
  unfold Call.climbOf
  rw [hN]
  by_cases ht : cx.sh.Top s
  · obtain rfl := Ctx.G_top_zero ht hg
    rw [ite_eq_left ((Ctx.top_iff hs).mpr ht), Nat.log2_two_pow, Shape.bandH_top ht, Nat.zero_mul]
  · rw [ite_eq_right (fun h ↦ ht ((Ctx.top_iff hs).mp h)), Shape.bandH_not_top ht]
    show _ = (_, climbHeight cx.sh.lanes _)
    rw [hl]

/-- A byte of a stage's group's climb's band is a byte of a node of its band (`Ctx.inBand`) at its slot. -/
theorem band_node_stage {c : Call} (hN : c.N = 2 ^ cx.sh.h) (hcut : c.cut = cx.sh.c)
    (hnw : NoWrap c.np (32 * c.len)) (hl : cx.sh.lanes = 4) {s g : Nat} (hs : cx.sh.IsStage s)
    (hg : g < cx.sh.G s) {q : BitVec 64}
    (hq : climbBand c (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) q) :
    ∃ j i, cx.inBand s g j i ∧ InTree c.N c.cut j i ∧ InRange (nodeAddr c.np c.N c.cut j i) 32 q := by
  have hcL : c.cut ≤ cx.sh.L s := by
    have := Shape.L_mono (sh := cx.sh) (Nat.zero_le s)
    rw [Shape.L_zero] at this
    omega
  obtain ⟨⟨j, i⟩, hm, hT, hR⟩ := band_node hN hnw (climbOf_stage hN hl hs hg) hcL rfl (by simp)
    (group_fit hs hg) (Ctx.bandH_le s) hq
  exact ⟨j, i, mem_climbNodes.mp hm, hT, hR⟩

/-- **A held group's climb writes no byte another group's climb writes or reads**, at any levels: in the
concurrent absorbs' invariant, of a group held by a task and another not pending, `complete`'s band of the
first (`climbBand`) holds no byte of the second's band or nodes. -/
theorem band_held_apart {c : Call} (hN : c.N = 2 ^ cx.sh.h) (hcut : c.cut = cx.sh.c)
    (hnw : NoWrap c.np (32 * c.len)) (hl : cx.sh.lanes = 4) {x : Conf} {B : Nat → Bool}
    {φ : Nat → Nat → GS} {J : Nat → Bool} (hI : cx.Inv x B φ J) {s g t s' g' : Nat} (hh : φ s g = .held t)
    (hne : φ s' g' ≠ .pend) (hsg : ¬ (s = s' ∧ g = g')) {q : BitVec 64}
    (hq : climbBand c (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) q) :
    ¬ climbBand c (cx.sh.L s') (g' * 2 ^ cx.sh.K s') (2 ^ cx.sh.K s') q ∧
      ¬ InRange (c.nodeAddr (cx.sh.L s') (g' * 2 ^ cx.sh.K s')) (32 * 2 ^ cx.sh.K s') q := by
  obtain ⟨hs, hg, -⟩ := hI.rng s g (by rw [hh]; exact GS.noConfusion)
  obtain ⟨hs', hg', -⟩ := hI.rng s' g' hne
  obtain ⟨j, i, hb, hT, hR⟩ := band_node_stage hN hcut hnw hl hs hg hq
  have hap := inv_held_apart hI hh hne hsg hb
  refine ⟨fun hq' ↦ ?_, fun hq' ↦ ?_⟩
  · obtain ⟨j', i', hb', hT', hR'⟩ := band_node_stage hN hcut hnw hl hs' hg' hq'
    obtain ⟨rfl, rfl⟩ := site_inj hN hnw hT hT' hR hR'
    exact hap.1 hb'
  · have hcL : c.cut ≤ cx.sh.L s' := by
      have := Shape.L_mono (sh := cx.sh) (Nat.zero_le s')
      rw [Shape.L_zero] at this
      omega
    have hle := Shape.le_h hs'
    obtain ⟨⟨j', i'⟩, hm', hT', hR'⟩ := nodes_node hN hnw hcL (by omega) (group_fit hs' hg') hq'
    obtain ⟨rfl, rfl⟩ := site_inj hN hnw hT hT' hR hR'
    obtain ⟨h1, h2, h3⟩ := mem_levelNodes.mp hm'
    exact hap.2 ⟨h1, h2, h3⟩

/-- **Two held groups' climbs race on no node**, at any levels (`SinkCodeSteps.excl` between two calls of
`complete` on one builder, `c'` with `c`'s nodes' buffer, leaf count and cut): a byte of the first's band is
neither written nor read by the second during its group's climb (`completeWrG`, `completeRdG`), given that
`complete`'s own code's reads in `c'` hold no byte of the nodes' buffer (`hRd`). -/
theorem completeG_held_apart [Kraken.Labels] {c c' : Call} (hN : c.N = 2 ^ cx.sh.h) (hcut : c.cut = cx.sh.c)
    (hnw : NoWrap c.np (32 * c.len)) (hl : cx.sh.lanes = 4) (hnp : c'.np = c.np) (hN' : c'.N = c.N)
    (hcut' : c'.cut = c.cut) (hRd : ∀ q, InRange c.np (32 * c.len) q → ¬ completeRd c' q) {x : Conf}
    {B : Nat → Bool} {φ : Nat → Nat → GS} {J : Nat → Bool} (hI : cx.Inv x B φ J) {s g t s' g' : Nat}
    (hh : φ s g = .held t) (hne : φ s' g' ≠ .pend) (hsg : ¬ (s = s' ∧ g = g')) {q : BitVec 64}
    (hq : climbBand c (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) q) :
    ¬ completeRdG c' (cx.sh.L s') (g' * 2 ^ cx.sh.K s') (2 ^ cx.sh.K s') q ∧
      ¬ completeWrG c' (cx.sh.L s') (g' * 2 ^ cx.sh.K s') (2 ^ cx.sh.K s') q := by
  obtain ⟨hs, hg, -⟩ := hI.rng s g (by rw [hh]; exact GS.noConfusion)
  obtain ⟨hs', hg', -⟩ := hI.rng s' g' hne
  have hcL : c.cut ≤ cx.sh.L s := by
    have := Shape.L_mono (sh := cx.sh) (Nat.zero_le s)
    rw [Shape.L_zero] at this
    omega
  have hnpq : InRange c.np (32 * c.len) q :=
    band_np hN hnw (climbOf_stage hN hl hs hg) hcL rfl (by simp) (group_fit hs hg) (Ctx.bandH_le s) hq
  have hown : ¬ completeRd c' q := hRd q hnpq
  have hap := band_held_apart hN hcut hnw hl hI hh hne hsg hq
  have hcl' : c'.climbOf (cx.sh.L s') (g' * 2 ^ cx.sh.K s') (2 ^ cx.sh.K s') =
      (g' * 2 ^ cx.sh.K s', cx.sh.bandH s') := climbOf_stage (hN'.trans hN) hl hs' hg'
  have hband : climbBand c' (cx.sh.L s') (g' * 2 ^ cx.sh.K s') (2 ^ cx.sh.K s') =
      climbBand c (cx.sh.L s') (g' * 2 ^ cx.sh.K s') (2 ^ cx.sh.K s') := climbBand_congr hnp hN' hcut' _ _ _
  have haddr : c'.nodeAddr (cx.sh.L s') (g' * 2 ^ cx.sh.K s') = c.nodeAddr (cx.sh.L s') (g' * 2 ^ cx.sh.K s') := by
    unfold Call.nodeAddr
    rw [hnp, hN', hcut']
  have hwr : ¬ completeWrG c' (cx.sh.L s') (g' * 2 ^ cx.sh.K s') (2 ^ cx.sh.K s') q := by
    rintro (h | h)
    · exact hown (.inl h)
    · rw [hband] at h
      exact hap.1 h
  refine ⟨?_, hwr⟩
  rintro (h | h | h)
  · exact hown h
  · rw [hband] at h
    exact hap.1 h
  · rw [hcl', haddr] at h
    exact hap.2 h

end

end

#guard_axioms inv_held_apart
#guard_axioms run_held_of_node
#guard_axioms band_held_apart
#guard_axioms completeG_held_apart

end ProverAsm.Commit.X64.Keep
