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
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Keccak
open ProverAsm.Commit.X64.Complete
open ProverX64V3Clmul.Commit.MerkleBuilderComplete

@[expose] public section

theorem Complete.Keep.trans {g g' g'' : Nat → BitVec 64} (h : Keep g g') (h' : Keep g' g'') : Keep g g'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

/-- A call's precondition does not read its pin. -/
theorem PreC.repin [Kraken.Labels] {c : Call} (hp : PreC c) (q : Builder → Prop) :
    PreC { c with pin := q } :=
  ⟨hp.stackOk, hp.df, hp.b, hp.pmap, hp.nodesBound, hp.offRs, hp.pw, hp.tables, hp.apartTables, hp.got,
    hp.stack⟩

section
variable [Host] {k : Nat} {c : Call}

/-- **To the `lock xadd`**: from a cut `j` of `complete` other than its `lock xadd` (`node 5`), the machine
reaches the return, a stop, or the `lock xadd`, then from a group's cut (`j ≤ 4`) with that group's ghosts. -/
theorem to_xadd (hk : Placed code k) (hp : PreC c) (hHM : HashManySpec c.S0) {j : Nat} (hj : j ≠ 5)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx (node j) (fact c j) g st) :
    Eventually (step1 Host.exe) (fun s => c.Done s ∨ AtStop s ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx cX c.PX g' s ∧ j ≤ 4 ∧ Keep g g') st := by
  refine Cfg.spec2 node (fun _ => c.Hx)
    (fun i g' d => (if i = 5 then False else fact c i g' d) ∧ (i ≤ 5 → j ≤ 4 ∧ Keep g g')) (μ c)
    (fun i gi sti hA => ?_) (j := j)
    { hA with p := ⟨by rw [ite_eq_right hj]; exact hA.p, fun h => ⟨by omega, rfl, rfl, rfl, rfl⟩⟩ }
  obtain ⟨hf, hinv⟩ := hA.p
  by_cases h5 : i = 5
  · subst h5; exact (by simpa using hf : False).elim
  rw [ite_eq_right h5] at hf
  refine (complete_step hk hp hHM i gi sti (fun h => absurd h h5) { hA with p := hf }).mono fun s h => ?_
  rcases h with (h | h) | ⟨j', g', h, hlt, hK4, h6⟩
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · have hi4 : j' ≤ 5 → i ≤ 4 := fun hj' => by
      rcases Nat.lt_or_ge i 6 with h' | h'
      · omega
      · have := h6 h'; omega
    by_cases h5' : j' = 5
    · subst h5'
      obtain ⟨hj4, hKg⟩ := hinv (by have := hi4 le_rfl; omega)
      exact .inl (.inr (.inr ⟨g', h, hj4, hKg.trans (hK4 (hi4 le_rfl)).2⟩))
    · refine .inr ⟨j', g', { h with p := ⟨by rw [ite_eq_right h5']; exact h.p, fun hj' => ?_⟩ }, hlt⟩
      obtain ⟨hj4, hKg⟩ := hinv (by have := hi4 hj'; omega)
      exact ⟨hj4, hKg.trans (hK4 (hi4 hj')).2⟩

/-- **A round after the `lock xadd`**: from `cXa`, the arrival's end (`cXa_step`), then on the unit's last arrival
the unit's climb, reach the return, a stop, or the next `lock xadd`: of the unit (ghosts `20`, `21`, `22` the
unit, `level + h` and the unit's first node), the call pinned to the builders the arrival leaves. -/
theorem xadd_round (hk : Placed code k) (hp : PreC c) (hHM : HashManySpec c.S0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx cXa c.PXa g st) :
    Eventually (step1 Host.exe) (fun s => c.Done s ∨ AtStop s ∨ ∃ g',
      At2 k c.m0 fsz c.Out c.Hx cX ({ c with pin := c.arrivePin g } : Call).PX g' s ∧
        g' 20 = g 31 ∧ g' 21 = g 24 ∧ g' 22 = BinOp.apply .sub .W64 (g 33) (g 41)) st := by
  have hp' := hp.repin (c.arrivePin g)
  refine (cXa_step hk hp hA).bind fun s h => ?_
  rcases h with h | ⟨g1, h, -, h21, h22, h20⟩ | ⟨g1, h, -⟩
  · exact .done _ (.inl h)
  · refine (to_xadd hk hp' hHM (j := 0) (by decide) h).mono fun s h => ?_
    rcases h with h | h | ⟨g', h, -, h20', h21', -, h22'⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨g', h, h20'.trans h20, h21'.trans h21, h22'.trans h22⟩)
  · refine (to_xadd hk hp' hHM (j := 6) (by decide) h).mono fun s h => ?_
    rcases h with h | h | ⟨g', -, h4, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd h4 (by decide)

end

end

end ProverAsm.Commit.X64.Keep
