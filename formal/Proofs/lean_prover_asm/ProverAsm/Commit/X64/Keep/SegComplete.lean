module

public import ProverAsm.Commit.X64.Complete.Spec

/-!
# `complete`'s run cut at its `lock xadd`

A sink call's segments end at `complete`'s `lock xadd` (`Complete.cX`, the arrival's atomic access). From any
of `complete`'s cuts but the `lock xadd`, `complete`'s loop (`Complete.complete_step`, each step lowering its
measure) reaches the `lock xadd`, the return or a stop (`to_xadd`); from a group's cut the `lock xadd` it
reaches is that group's (`Keep`), and from the whole level's climb it reaches none.

`xadd_round`: from right after the `lock xadd` (`cXa`), the arrival's end (`cXa_step`) then the next group's
climb (`to_xadd`) reach the return, a stop, or the next `lock xadd` (`cX_xadd` takes it, one step), of the next group (the unit, its level and first node), with the
call pinned to the builders the arrival leaves (`Call.arrivePin`).

Each holds under any step relation that takes the steps within `complete`'s accesses (`to_xaddR`,
`xadd_roundR`); `to_xaddIn`, `cXa_stepIn` and `xadd_roundIn` are the runs confined to sets `Rd` and `Wr`
holding `complete`'s accesses (`completeRd`, `completeWr`), each step of `complete`'s own code one `step1In`
and `hash_many_from_state_uninit` within its confined contract (`HashManySpecIn`): a segment's steps
(`SegStepIn`). The `lock xadd` itself (`cX_xadd`) is the segment's atomic step, outside them.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Keccak ProverAsm.Keccak.X64
open ProverAsm.Commit.X64.Complete
open ProverX64V3Clmul.Commit.MerkleBuilderComplete

@[expose] public section

/-- The ghosts `Keep` keeps, kept twice. -/
theorem keep_trans {g g' g'' : Nat → BitVec 64} (h : Keep g g') (h' : Keep g' g'') : Keep g g'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

section
variable [Host] {k : Nat} {c : Call}

/-- **To the `lock xadd`**: from a cut `j` of `complete` other than its `lock xadd` (`node 5`), the machine
reaches the return, from the whole level's cuts (`6 ≤ j`) only, a stop, or the `lock xadd`, then from a group's
cut (`j ≤ 4`) with that group's ghosts; under any step relation that takes the steps within `complete`'s
accesses and in which `hash_many_from_state_uninit` meets its contract. -/
theorem to_xaddR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr) (hk : Placed code k)
    (hp : PreC c) (hHM : HashManyR c tr) {j : Nat} (hj : j ≠ 5)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx (node j) (fact c j) g st) :
    Eventually tr (fun s => (6 ≤ j ∧ c.Done s) ∨ AtStop s ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx cX c.PX g' s ∧ j ≤ 4 ∧ Keep g g') st := by
  refine Cfg.spec2R node (fun _ => c.Hx)
    (fun i g' d => (if i = 5 then False else fact c i g' d) ∧ (i ≤ 5 → j ≤ 4 ∧ Keep g g') ∧ (j ≤ 4 → i ≤ 4))
    (μ c) (fun i gi sti hA => ?_) (j := j)
    { hA with p := ⟨by rw [ite_eq_right hj]; exact hA.p, fun h => ⟨by omega, rfl, rfl, rfl, rfl⟩, id⟩ }
  obtain ⟨hf, hinv, hj4⟩ := hA.p
  by_cases h5 : i = 5
  · subst h5; simp at hf
  rw [ite_eq_right h5] at hf
  refine (complete_stepR hlift hk hp hHM i h5 gi sti { hA with p := hf }).monoR fun s h => ?_
  rcases h with (⟨hi5, h⟩ | h) | ⟨j', g', h, hlt, hK4, h6⟩
  · refine .inl (.inl ⟨?_, h⟩)
    rcases Nat.lt_or_ge j 5 with hj' | hj'
    · exact absurd (hj4 (by omega)) (by omega)
    · omega
  · exact .inl (.inr (.inl h))
  · have hi4 : j' ≤ 5 → i ≤ 4 := fun hj' => by
      rcases Nat.lt_or_ge i 6 with h' | h'
      · omega
      · have := h6 h'; omega
    by_cases h5' : j' = 5
    · subst h5'
      obtain ⟨hj4, hKg⟩ := hinv (by have := hi4 le_rfl; omega)
      exact .inl (.inr (.inr ⟨g', h, hj4, keep_trans hKg (hK4 (hi4 le_rfl)).2⟩))
    · refine .inr ⟨j', g', { h with p := ⟨by rw [ite_eq_right h5']; exact h.p, fun hj' => ?_, fun hj' => ?_⟩ },
        hlt⟩
      · obtain ⟨hj4, hKg⟩ := hinv (by have := hi4 hj'; omega)
        exact ⟨hj4, keep_trans hKg (hK4 (hi4 hj')).2⟩
      · have := (hK4 (hj4 hj')).1
        omega

/-- **To the `lock xadd`** (`to_xaddR`). -/
theorem to_xadd (hk : Placed code k) (hp : PreC c) (hHM : HashManySpec c.S0) {j : Nat} (hj : j ≠ 5)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx (node j) (fact c j) g st) :
    Eventually (step1 Host.exe) (fun s => (6 ≤ j ∧ c.Done s) ∨ AtStop s ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx cX c.PX g' s ∧ j ≤ 4 ∧ Keep g g') st :=
  to_xaddR lift_step1 hk hp hHM.toR hj hA

/-- **A round after the `lock xadd`**: from `cXa`, the arrival's end (`cXa_step`), then on the unit's last arrival
the unit's climb, reach the return, a stop, or the next `lock xadd`: of the unit (ghosts `20`, `21`, `22` the
unit, `level + h` and the unit's first node); under any step relation that takes the steps within `complete`'s
accesses and in which `hash_many_from_state_uninit` meets its contract. -/
theorem xadd_roundR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr)
    (hk : Placed code k) (hp : PreC c) (hHM : HashManyR c tr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx cXa c.PA g st) :
    Eventually tr (fun s => c.Done s ∨ AtStop s ∨ ∃ g',
      At2 k c.m0 fsz c.Out c.Hx cX c.PX g' s ∧
        g' 20 = g 31 ∧ g' 21 = g 24 ∧ g' 22 = BinOp.apply .sub .W64 (g 33) (g 41)) st := by
  refine Eventually.thenR (fun _ _ h => h) (cXa_stepR hlift hk hp hA) fun s h => ?_
  rcases h with ⟨h, -⟩ | ⟨g1, h, h21, h22, h20, -⟩ | ⟨g1, h, -⟩
  · exact .done _ (.inl h)
  · refine (to_xaddR hlift hk hp hHM (j := 0) (by decide) h).monoR fun s h => ?_
    rcases h with ⟨-, h⟩ | h | ⟨g', h, -, h20', h21', -, h22'⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨g', h, h20'.trans h20, h21'.trans h21, h22'.trans h22⟩)
  · refine (to_xaddR hlift hk hp hHM (j := 6) (by decide) h).monoR fun s h => ?_
    rcases h with ⟨-, h⟩ | h | ⟨g', -, h4, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd h4 (by decide)

/-- **A round after the `lock xadd`** (`xadd_roundR`). -/
theorem xadd_round (hk : Placed code k) (hp : PreC c) (hHM : HashManySpec c.S0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx cXa c.PA g st) :
    Eventually (step1 Host.exe) (fun s => c.Done s ∨ AtStop s ∨ ∃ g',
      At2 k c.m0 fsz c.Out c.Hx cX c.PX g' s ∧
        g' 20 = g 31 ∧ g' 21 = g 24 ∧ g' 22 = BinOp.apply .sub .W64 (g 33) (g 41)) st :=
  xadd_roundR lift_step1 hk hp hHM.toR hA

section
variable {rt : Runtime} {Rd Wr : BitVec 64 → Prop}

/-- **To the `lock xadd`, confined**: `to_xadd`, each step within `Rd` and `Wr`, which hold `complete`'s
accesses, `hash_many_from_state_uninit` within its confined contract. -/
theorem to_xaddIn (hRd : ∀ q, completeRd c q → Rd q) (hWr : ∀ q, completeWr c q → Wr q) (hk : Placed code k)
    (hp : PreC c) (hHM : rt.budget ≤ c.S0 ∧ HashManySpecIn c.S0) {j : Nat} (hj : j ≠ 5)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx (node j) (fact c j) g st) :
    Eventually (step0In Host.exe rt Rd Wr) (fun s => (6 ≤ j ∧ c.Done s) ∨ AtStop s ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx cX c.PX g' s ∧ j ≤ 4 ∧ Keep g g') st :=
  to_xaddR (lift_step0In hRd hWr) hk hp (hHM.2.toR hRd hWr hHM.1) hj hA

/-- **The unit's arrival after its `lock xadd`, confined**: `cXa_step`, each step within `Rd` and `Wr`, which
hold `complete`'s accesses. -/
theorem cXa_stepIn (hRd : ∀ q, completeRd c q → Rd q) (hWr : ∀ q, completeWr c q → Wr q)
    (hk : Placed code k) (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out c.Hx cXa c.PA g st) :
    Eventually (step0In Host.exe rt Rd Wr) (fun s => (c.Done s ∧ (g 44).toNat + (g 38).toNat ≠ (g 31).toNat) ∨
      (∃ g', At2 k c.m0 fsz c.Out c.Hx c8 c.P8 g' s ∧ g' 21 = g 24 ∧
        g' 22 = BinOp.apply .sub .W64 (g 33) (g 41) ∧ g' 20 = g 31 ∧ (g 31).toNat = 1024 ∧
        (g 44).toNat + (g 38).toNat = (g 31).toNat) ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx c2 c.P2 g' s ∧ g' 21 = g 24 ∧ g' 20 = g 31 ∧
        (g 44).toNat + (g 38).toNat = (g 31).toNat ∧ (g 31).toNat = c.N >>> (g 24).toNat) st :=
  cXa_stepR (lift_step0In hRd hWr) hk hp hA

/-- **A round after the `lock xadd`, confined**: `xadd_round`, each step within `Rd` and `Wr`, which hold
`complete`'s accesses, `hash_many_from_state_uninit` within its confined contract. -/
theorem xadd_roundIn (hRd : ∀ q, completeRd c q → Rd q) (hWr : ∀ q, completeWr c q → Wr q)
    (hk : Placed code k) (hp : PreC c) (hHM : rt.budget ≤ c.S0 ∧ HashManySpecIn c.S0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx cXa c.PA g st) :
    Eventually (step0In Host.exe rt Rd Wr) (fun s => c.Done s ∨ AtStop s ∨ ∃ g',
      At2 k c.m0 fsz c.Out c.Hx cX c.PX g' s ∧
        g' 20 = g 31 ∧ g' 21 = g 24 ∧ g' 22 = BinOp.apply .sub .W64 (g 33) (g 41)) st :=
  xadd_roundR (lift_step0In hRd hWr) hk hp (hHM.2.toR hRd hWr hHM.1) hA

end

end

end

end ProverAsm.Commit.X64.Keep
