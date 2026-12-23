module

public import ProverAsm.Layout.X64.Build.S2BChkW
public import ProverAsm.Model.Witness.Columns.Order
public import ProverAsm.Layout.X64.Build.S2BScanB

/-!
# `split_stack` (S2), its placement loop: the model's facts at a pair

At pair `t` of `placedOrder` the placement loop runs `carve` on the pairs from `t` on, from the windows and the count
placed so far. `carve` succeeding (`BuildPre`'s `CarveOk`) gives the pair's index the count placed (the loop's
`assert_eq!`, 1275, does not panic) and its `2^variables` slots within `q` (`split_at_mut`, 1282, does not panic); the
pair's column is one of the layout's `210` (the windows' bounds check, 7526, does not panic).

- `carve_step`: `carve` at a pair;
- `placedOrder_col`: a pair of `placedOrder` is a placed column, below the placements' count;
- `carve_drop`: `carve` from pair `t` on;
- `shiftCount_lt`, `pow2_eval`: the loop's `1 << variables`;
- `cL2_noPanic`: at the loop's head the three panics' tests are false, so the walk goes on to `cW`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Model.Witness.Columns (Win carve placedOrder placedCols placedOrder_perm placedCols_eq_range)
open LeanVM.Protocol.Verifier (Placement)

@[expose] public section

/-- **`carve` at a pair** `(i, p)`: `p.index` the count placed, its `2^variables` slots within `q`, and `carve` on
from the window `i` set. -/
theorem carve_step {qLen i : Nat} {p : Placement} {rest : List (Nat × Placement)} {wins : Array Win} {placed : Nat}
    {r : Array Win × Nat} (h : carve qLen ((i, p) :: rest) wins placed = some r) :
    p.index = placed ∧ placed + 2 ^ p.variableCount ≤ qLen ∧
      carve qLen rest (wins.set! i ⟨.stack, placed, 2 ^ p.variableCount⟩) (placed + 2 ^ p.variableCount) = some r := by
  simp only [carve] at h
  split at h
  · rename_i hc
    exact ⟨hc.1, hc.2, h⟩
  · cases h

/-- **A pair of `placedOrder`** is a placed column: below the placements' count, at its placement. -/
theorem placedOrder_col {pl : List (Option Placement)} {x : Nat × Placement} (hx : x ∈ placedOrder pl) :
    x.1 < pl.length ∧ pl.getD x.1 none = some x.2 := by
  have hx' : x ∈ placedCols pl := (placedOrder_perm pl).mem_iff.mp hx
  rw [placedCols_eq_range, List.mem_filterMap] at hx'
  obtain ⟨i, hi, he⟩ := hx'
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp he
  exact ⟨List.mem_range.mp hi, hp⟩

/-- **`carve` from pair `t` on** of a list `carve` succeeds on: from some windows and count placed, to the same
result. -/
theorem carve_drop {qLen : Nat} : ∀ (l : List (Nat × Placement)) (wins : Array Win) (placed : Nat)
    {r : Array Win × Nat}, carve qLen l wins placed = some r → ∀ t ≤ l.length,
    ∃ wins' placed', carve qLen (l.drop t) wins' placed' = some r
  | l, wins, placed, _, h, 0, _ => ⟨wins, placed, h⟩
  | [], _, _, _, _, _ + 1, ht => absurd ht (by simp)
  | (i, p) :: rest, _, _, _, h, t + 1, ht => by
    obtain ⟨-, -, h'⟩ := carve_step h
    exact carve_drop rest _ _ h' t (by simp at ht; omega)


/-- A shift count below `64` is itself. -/
theorem shiftCount_lt : ∀ v < 64, shiftCount .W64 (BitVec.ofNat 64 v) = v := by
  decide +kernel

/-- **The loop's `1 << variables`**, `variables` below `64`: `2^variables`. -/
theorem pow2_eval {v : Nat} (hv : v < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 v) = BitVec.ofNat 64 (2 ^ v) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [shiftCount_lt v hv]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show 1 % 2 ^ Width.W64.bits = 1 from rfl, Nat.one_mul]

section
variable [Kraken.Labels]

/-- **The placement loop's head goes on to `cW`**: at pair `(i, p)`, `carve` succeeding from the count placed
(ghost 178) with `q`'s rest (ghost 180) `qLen - placed`, the column `i` below `210` and `variables` below `64`, none of
the panics' tests holds (`p.index` is the count placed, its slots fit in the rest, the column is in bounds). -/
theorem cL2_noPanic {env : Env} {lf : Leaf} (hc : CondsOk env lf.conds) (hf : fL2 lf = true) {qLen placed i : Nat}
    {p : Placement} {rest : List (Nat × Placement)} {wins : Array Win} {r : Array Win × Nat}
    (hcv : carve qLen ((i, p) :: rest) wins placed = some r) (hq : qLen < 2 ^ 64) (hi : i < 210)
    (hv : p.variableCount < 64)
    (h0 : (Sym.load (rD + 4) 0 8).eval env = BitVec.ofNat 64 i)
    (h8 : (Sym.load (rD + 4) 8 8).eval env = BitVec.ofNat 64 p.variableCount)
    (h16 : (Sym.load (rD + 4) 16 8).eval env = BitVec.ofNat 64 p.index)
    (h178 : env.vars 178 = BitVec.ofNat 64 placed) (h180 : env.vars 180 = BitVec.ofNat 64 (qLen - placed)) :
    edgeTo cL2 tgtL2 lf 1016 [(175, .load (rD + 4) 0 8), (181, .bin .shl .W64 (.lit 1) (.load (rD + 4) 8 8)),
        (176, .ptr (rD + 4) 0), (180, .bin .sub .W64 (.var 180) (.bin .shl .W64 (.lit 1) (.load (rD + 4) 8 8)))]
        (rD + 4) = true := by
  obtain ⟨hidx, hfit, -⟩ := carve_step hcv
  have hpl : placed < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hfit) hq
  have hql : qLen - placed < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hq
  have hidxF : plIdxC.eval env = false := by
    simp only [plIdxC, SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    show (!(Sym.eval env (.load (rD + 4) 16 8) == env.vars 178)) = false
    rw [h16, h178, hidx]
    simp
  have hroomF : plRoomC.eval env = false := by
    simp only [plRoomC, SBool.eval, CmpOp.apply, low_W64]
    show ((env.vars 180).ult (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (Sym.eval env (.load (rD + 4) 8 8)))) = false
    rw [h8, pow2_eval hv, h180]
    have h2 : 2 ^ p.variableCount < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hv
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hql, decide_eq_false_iff_not]
    generalize 2 ^ p.variableCount = e at hfit ⊢
    omega
  have hcolF : plColC.eval env = false := by
    simp only [plColC, SBool.eval, CmpOp.apply, low_W64]
    show (!((Sym.eval env (.load (rD + 4) 0 8)).ult (Sym.eval env (.lit 210)))) = false
    rw [h0]
    simp only [Sym.eval, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi (by decide) : i < 2 ^ 64)]
    simp [hi]
  have hno : ∀ {c : SBool} {b : Bool}, c.eval env = false → (c, b) ∈ lf.conds → b = false := fun he hm => by
    have := allOf_mem hc hm
    rw [he] at this
    exact this.symm
  have hin : ∀ {l : List (SBool × Bool)}, hasC lf.conds l = true → ∀ q ∈ l, q ∈ lf.conds := fun h q hq => by
    unfold hasC at h
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
  unfold fL2 at hf
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hf
  rcases hf with ((⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩) | ⟨h, -⟩
  · exact absurd (hno hidxF (hin h _ (List.mem_singleton_self _))) (by decide)
  · exact absurd (hno hroomF (hin h (plRoomC, true) (by simp))) (by decide)
  · exact absurd (hno hcolF (hin h (plColC, true) (by simp))) (by decide)
  · exact h

end

end

end ProverAsm.Layout.X64.Build
