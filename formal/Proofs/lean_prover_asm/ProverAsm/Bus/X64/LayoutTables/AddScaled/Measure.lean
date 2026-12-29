module

public import Init.Data.BitVec.Lemmas

/-!
# `Form::add_scaled`: the measure

`add_scaled`'s cuts end: each step goes to the return, a stop or a cut of smaller measure `μ`. The measure counts,
in order, `other`'s entries left (ghost 22), the phase of the entry's insertion (`rank`) and a counter within
the phase (`loc`): the descents of `other`'s tree and of `self`'s, the search's keys and words, the climb's
levels and each level's relinks. `Pos` names a cut with its parameter (the search's key `i`, the loops' unrolled
step `j`), as `rank` and `loc` need it.

`mu_rank`: a step to a later phase with ghost 22 kept; `mu_loc`: a step in the phase, its counter smaller;
`mu_entry`: the next entry.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

@[expose] public section

/-- A cut of `add_scaled`, with the parameter of its family. -/
inductive Pos where
  | o0 | o1 | ld | lx (j : Nat) | lt | ac | ed | ex (j : Nat) | kv
  | kc1 | kc2 | kc3 | k0 | er | er2
  | sn | sk (i : Nat) | sw (i : Nat) | sd | fd | ff
  | vac | lf1 | lf2 | lw | ls (j : Nat)
  | u | uf (j : Nat) | uh0 | uh1 | uq0 | uq (j : Nat) | uq4
  | us (j : Nat) | un0 | un (j : Nat) | un4 | un5 | un6 | ui (j : Nat) | uj0 | uj1 | uk0 | uk (j : Nat) | uk4
  | rp (j : Nat) | v | v2

/-- A phase's counters fit below `2^140`. -/
abbrev RB : Nat := 2 ^ 140

/-- An entry's phases fit below `2^147`. -/
abbrev EB : Nat := 2 ^ 147

/-- A climb level's steps (`2^68` each, 32 of them). -/
abbrev QB : Nat := 2 ^ 68

/-- A search node's keys (`2^66` each, 16 of them). -/
abbrev CB : Nat := 2 ^ 66

/-- The climb's place within a level, the steps of a parent with room, then of a full parent. -/
def climbAt : Pos → Nat
  | .u => 30 | .uf j => 29 - j | .uh0 | .uh1 => 23 | .uq0 | .uq _ | .uq4 => 22
  | .us j => 21 - j | .un0 | .un _ | .un4 => 12 | .un5 | .un6 => 11 | .ui j => 10 - j
  | .uj0 | .uj1 => 5 | .uk0 | .uk _ | .uk4 => 4
  | _ => 0

/-- **The phase**: later phases of an entry's insertion lower. -/
def rank : Pos → Nat
  | .o0 | .o1 => 100 | .ld => 99 | .lx _ => 98 | .lt => 97 | .ac => 96 | .ed => 95 | .ex _ => 94 | .kv => 93
  | .kc1 | .k0 => 92 | .kc2 => 91 | .kc3 => 90 | .er => 89 | .er2 => 88
  | .sn | .sk _ | .sw _ | .sd => 87 | .fd => 86 | .ff => 85
  | .vac => 84 | .lf1 => 83 | .lf2 => 82 | .lw => 81 | .ls j => 80 - j
  | .u | .uf _ | .uh0 | .uh1 | .uq0 | .uq _ | .uq4 | .us _ | .un0 | .un _ | .un4 | .un5 | .un6 | .ui _
  | .uj0 | .uj1 | .uk0 | .uk _ | .uk4 => 71
  | .rp j => 70 - j | .v => 2 | .v2 => 1

/-- `2^64` less a counter going up. -/
abbrev upC (x : BitVec 64) : Nat := 2 ^ 64 - x.toNat

/-- A climb step's counter: the levels left (`2^64` less the height 103), the place in the level, the relink's. -/
def climbM (p : Pos) (g : Nat → BitVec 64) (x : Nat) : Nat := upC (g 103) * (32 * QB) + climbAt p * QB + x

/-- **The counter within the phase**: the descents' steps (35), the climb's height (103) and relinks (121, 113,
146, 150), the search's height (31), key `i` and word (44); `sd` below its
node's keys, at the child's height (31) plus one. -/
def loc (p : Pos) (g : Nat → BitVec 64) : Nat :=
  match p with
  | .ld | .ac | .ed => upC (g 35)
  | .lx j | .ex j => 8 * (g 35).toNat + (7 - j)
  | .sn => (g 31).toNat * (16 * CB) + 15 * CB
  | .sk i => (g 31).toNat * (16 * CB) + (12 - i) * CB + 2 ^ 65
  | .sw i => (g 31).toNat * (16 * CB) + (12 - i) * CB + upC (g 44)
  | .sd => ((g 31).toNat + 1) * (16 * CB)
  | .uh0 => climb (2 * upC (g 121) + 1)
  | .uh1 => climb (2 * upC (g 121))
  | .uq0 => climb (5 * upC (g 113) + 4)
  | .uq j => climb (5 * upC (g 113) + (3 - j))
  | .uq4 => climb (5 * upC (g 113))
  | .un0 => climb (5 * upC (g 146) + 4)
  | .un j => climb (5 * upC (g 146) + (3 - j))
  | .un4 => climb (5 * upC (g 146))
  | .un5 => climb (2 * upC (g 146) + 1)
  | .un6 => climb (2 * upC (g 146))
  | .uj0 => climb (2 * upC (g 121) + 1)
  | .uj1 => climb (2 * upC (g 121))
  | .uk0 => climb (5 * upC (g 150) + 4)
  | .uk j => climb (5 * upC (g 150) + (3 - j))
  | .uk4 => climb (5 * upC (g 150))
  | .u | .uf _ | .us _ | .ui _ => climb 0
  | _ => 0
where
  /-- A climb step: the levels left (`2^64` less the height 103), the place in the level, the relink's counter. -/
  climb (x : Nat) : Nat := climbM p g x

/-- **The measure**: the entries left (22), the phase, the counter. -/
def μ (p : Pos) (g : Nat → BitVec 64) : Nat := (g 22).toNat * EB + rank p * RB + loc p g

/-- A position's parameter in its family's range. -/
def Pos.Ok : Pos → Prop
  | .lx j | .ex j => j ≤ 7
  | .sk i | .sw i => i ≤ 12
  | .uq j | .un j | .uk j => j ≤ 3
  | _ => True

/-- A climb step's measure fits its phase. -/
theorem climb_lt {p : Pos} {g : Nat → BitVec 64} {x : Nat} (hx : x < QB) : climbM p g x < RB := by
  have h103 := (g 103).isLt
  have hc : climbAt p ≤ 30 := by cases p <;> simp only [climbAt] <;> omega
  unfold climbM upC
  have h1 : (2 ^ 64 - (g 103).toNat) * (32 * QB) ≤ 2 ^ 64 * (32 * QB) := Nat.mul_le_mul_right _ (by omega)
  have h2 : climbAt p * QB ≤ 30 * QB := Nat.mul_le_mul_right _ hc
  simp only [RB, QB] at *
  omega

/-- **A position's counter fits its phase.** -/
theorem loc_lt {p : Pos} (hp : p.Ok) (g : Nat → BitVec 64) : loc p g < RB := by
  have h35 := (g 35).isLt; have h31 := (g 31).isLt; have h44 := (g 44).isLt
  have h121 := (g 121).isLt; have h113 := (g 113).isLt; have h146 := (g 146).isLt; have h150 := (g 150).isLt
  cases p <;> simp only [Pos.Ok] at hp <;> simp only [loc, loc.climb]
  all_goals first
    | (simp only [RB, CB, upC]; omega)
    | exact climb_lt (by simp only [QB, upC]; omega)

/-- **A step to a later phase**, the entries left (22) kept. -/
theorem mu_rank {p q : Pos} {g g' : Nat → BitVec 64} (h22 : g' 22 = g 22) (hq : q.Ok) (hr : rank q < rank p) :
    μ q g' < μ p g := by
  have := loc_lt hq g'
  have : (rank q + 1) * RB ≤ rank p * RB := Nat.mul_le_mul_right _ hr
  unfold μ
  rw [h22]
  rw [Nat.add_mul] at this
  omega

/-- **A step within a phase**, its counter smaller, the entries left (22) kept. -/
theorem mu_loc {p q : Pos} {g g' : Nat → BitVec 64} (h22 : g' 22 = g 22) (hr : rank q = rank p)
    (hl : loc q g' < loc p g) : μ q g' < μ p g := by
  unfold μ
  rw [h22, hr]
  omega

/-- **A climb step within its level** to a later place, the height (103) and the entries left (22) kept. -/
theorem mu_cl {p q : Pos} {g g' : Nat → BitVec 64} {x y : Nat} (h22 : g' 22 = g 22) (h103 : g' 103 = g 103)
    (hr : rank q = rank p) (hq : loc q g' = climbM q g' y) (hp : loc p g = climbM p g x)
    (hc : climbAt q < climbAt p) (hy : y < QB) : μ q g' < μ p g := by
  refine mu_loc h22 hr ?_
  rw [hq, hp]
  unfold climbM
  rw [h103]
  have : (climbAt q + 1) * QB ≤ climbAt p * QB := Nat.mul_le_mul_right _ hc
  rw [Nat.add_mul] at this
  omega

/-- **A climb step at its place**, its counter smaller, the height (103) and the entries left (22) kept. -/
theorem mu_clx {p q : Pos} {g g' : Nat → BitVec 64} {x y : Nat} (h22 : g' 22 = g 22) (h103 : g' 103 = g 103)
    (hr : rank q = rank p) (hq : loc q g' = climbM q g' y) (hp : loc p g = climbM p g x)
    (hc : climbAt q = climbAt p) (hy : y < x) : μ q g' < μ p g := by
  refine mu_loc h22 hr ?_
  rw [hq, hp]
  unfold climbM
  rw [h103, hc]
  omega

/-- **A climb step a level up**: the height (103) one more. -/
theorem mu_lvl {p q : Pos} {g g' : Nat → BitVec 64} {x y : Nat} (h22 : g' 22 = g 22)
    (h103 : (g' 103).toNat = (g 103).toNat + 1) (hr : rank q = rank p) (hq : loc q g' = climbM q g' y)
    (hp : loc p g = climbM p g x) (hy : y < QB) : μ q g' < μ p g := by
  refine mu_loc h22 hr ?_
  rw [hq, hp]
  have hc : climbAt q ≤ 30 := by cases q <;> simp only [climbAt] <;> omega
  have h1 := (g' 103).isLt
  unfold climbM upC
  rw [h103]
  have e : 2 ^ 64 - (g 103).toNat = (2 ^ 64 - ((g 103).toNat + 1)) + 1 := by omega
  rw [e, Nat.add_mul, Nat.one_mul]
  have : climbAt q * QB ≤ 30 * QB := Nat.mul_le_mul_right _ hc
  simp only [QB] at *
  omega

/-- A phase's measure fits an entry's. -/
theorem rank_lt (p : Pos) : rank p ≤ 100 := by cases p <;> simp only [rank] <;> omega

/-- **The next entry**: the entries left (22) one fewer. -/
theorem mu_entry {p q : Pos} {g g' : Nat → BitVec 64} (h22 : (g' 22).toNat + 1 = (g 22).toNat) (hq : q.Ok) :
    μ q g' < μ p g := by
  have := loc_lt hq g'
  have : rank q * RB ≤ 100 * RB := Nat.mul_le_mul_right _ (rank_lt q)
  have : (g 22).toNat * EB = (g' 22).toNat * EB + EB := by rw [← h22, Nat.add_mul, Nat.one_mul]
  unfold μ
  simp only [RB, EB] at *
  omega

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
