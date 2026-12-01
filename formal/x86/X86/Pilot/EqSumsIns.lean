module

public import X86.Pilot.NC39Defs

/-!
# `multilinear::eq_sums`: the block sums over abstract inputs

`NC39Model.slotV` (a block's sum for one column, as the pool task computes it) reads its inputs from memory at the
task's entry: the closure's numbers, the columns, `lo`, `hi` and `field::mul`'s table. `Ins` names those inputs and
`Ins.slotV` is the same computation over them (`slotV_ins`, by `rfl`); `slotV_congr` gives equal sums from inputs that
agree where the computation reads them (`Agree`), so the task's sums are `eq_sums`' entry's.
-/

namespace X86.Pilot.EqSums

open X86 X86.Model
open X86.Pilot.NC39Model (xv xs)

@[expose] public section

/-- The inputs of a block's sums: the task count, the block count, the rows per task, `hi.len()` (all as words),
`lo_bits` (mod 64), the columns' count and lengths, the slots, their words, `lo.len()`, `lo`'s limbs, `hi`'s entries,
the reduction table. -/
structure Ins where
  nt : BitVec 64
  bk : BitVec 64
  rows : BitVec 64
  hiL : BitVec 64
  lbS : Nat
  colL : Nat
  nA : Nat
  clt : Nat → Nat
  cwd : Nat → Nat → BitVec 64
  loL : Nat
  loW : Nat → Nat → BitVec 64
  hiV : Nat → V
  tb : V

namespace Ins

variable (I : Ins)

def loB (b : Nat) : Nat := (I.nt * BitVec.ofNat 64 b / I.bk).toNat
def hiB (b : Nat) : Nat := (I.nt * (BitVec.ofNat 64 b + 1) / I.bk).toNat
def h0 (i : Nat) : Nat := (I.rows * BitVec.ofNat 64 i).toNat
def h1 (i : Nat) : Nat :=
  (if I.hiL < I.rows * (BitVec.ofNat 64 i + 1) then I.hiL else I.rows * (BitVec.ofNat 64 i + 1)).toNat
def z0 (h : Nat) : Nat := (BitVec.ofNat 64 h <<< I.lbS).toNat
def nz : Nat := min I.colL I.nA
def cnt (h t : Nat) : Nat := min I.loL (I.clt t - I.z0 h)
def uw (h t n e q : Nat) : BitVec 64 :=
  xs n fun j => (BitVec.clmul (I.loW j e) (I.cwd t (I.z0 h + j))).extractLsb' (64 * q) 64
def rowV (h t : Nat) : V :=
  pair (ReduceMap.red64 (I.uw h t (I.cnt h t) 1 0) (I.uw h t (I.cnt h t) 1 1))
    (ReduceMap.red64 (I.uw h t (I.cnt h t) 0 0) (I.uw h t (I.cnt h t) 0 1))
def prod (h t : Nat) : V := mulF128 I.tb (I.hiV h) (I.rowV h t)
def term (h t : Nat) : V := if t < I.nz ∧ I.z0 h < I.clt t then I.prod h t else 0
def hs (i hE t : Nat) : V := xv (hE - I.h0 i) fun k => I.term (I.h0 i + k) t
def isv (b iE t : Nat) : V := xv (iE - I.loB b) fun k => I.hs (I.loB b + k) (I.h1 (I.loB b + k)) t
/-- Slot `t` of block `b`'s vector. -/
def slotV (b t : Nat) : V := I.isv b (I.hiB b) t

end Ins

section
variable [XHostV]

/-- The inputs the task reads at its entry `m`. -/
def ins39 (m : MachineData) : Ins :=
  ⟨NC39Model.ntW m, NC39Model.bkW m, NC39Model.rowsW m, NC39Model.hiLW m, NC39Model.lbS m, NC39Model.colL m,
    NC39Model.nA m, NC39Model.clt m, NC39Model.cwd m, NC39Model.loL m, NC39Model.loW m, NC39Model.hiV m,
    word128 m.dmem FieldMul.tableAddr⟩

/-- **The task's sums are `Ins.slotV` of what it reads.** -/
theorem slotV_ins (m : MachineData) (b t : Nat) : NC39Model.slotV m b t = (ins39 m).slotV b t := rfl

end

/-! ## Congruence -/

theorem xv_congr : ∀ {n : Nat} {f g : Nat → V}, (∀ k < n, f k = g k) → xv n f = xv n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show xv n f ^^^ f n = xv n g ^^^ g n
    rw [xv_congr fun k hk => h k (by omega), h n (by omega)]

theorem xs_congr : ∀ {n : Nat} {f g : Nat → BitVec 64}, (∀ k < n, f k = g k) → xs n f = xs n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show xs n f ^^^ f n = xs n g ^^^ g n
    rw [xs_congr fun k hk => h k (by omega), h n (by omega)]

/-- Two inputs that agree where the sums read them. -/
structure Agree (I J : Ins) : Prop where
  nt : I.nt = J.nt
  bk : I.bk = J.bk
  rows : I.rows = J.rows
  hiL : I.hiL = J.hiL
  lbS : I.lbS = J.lbS
  colL : I.colL = J.colL
  nA : I.nA = J.nA
  loL : I.loL = J.loL
  tb : I.tb = J.tb
  clt : ∀ t, t < I.nz → I.clt t = J.clt t
  cwd : ∀ t j, t < I.nz → j < I.clt t → I.cwd t j = J.cwd t j
  loW : ∀ j e, j < I.loL → e < 2 → I.loW j e = J.loW j e
  hiV : ∀ h, h < I.hiL.toNat → I.hiV h = J.hiV h

namespace Agree

variable {I J : Ins} (A : Agree I J)
include A

theorem nz_eq : I.nz = J.nz := by unfold Ins.nz; rw [A.colL, A.nA]

theorem z0_eq (h : Nat) : I.z0 h = J.z0 h := by unfold Ins.z0; rw [A.lbS]

theorem uw_eq {h t n : Nat} (ht : t < I.nz) (hn : n ≤ I.cnt h t) {e : Nat} (he : e < 2) (q : Nat) :
    I.uw h t n e q = J.uw h t n e q := by
  unfold Ins.uw
  refine xs_congr fun j hj => ?_
  have h1 : j < I.loL := by unfold Ins.cnt at hn; omega
  have h2 : I.z0 h + j < I.clt t := by unfold Ins.cnt at hn; omega
  rw [A.loW j e h1 he, A.cwd t _ ht h2, A.z0_eq]

theorem cnt_eq {h t : Nat} (ht : t < I.nz) : I.cnt h t = J.cnt h t := by
  unfold Ins.cnt; rw [A.loL, A.clt t ht, A.z0_eq]

theorem term_eq {h t : Nat} (hh : h < I.hiL.toNat) : I.term h t = J.term h t := by
  unfold Ins.term
  by_cases ht : t < I.nz
  · have hc : I.clt t = J.clt t := A.clt t ht
    rw [← A.nz_eq, ← A.z0_eq, ← hc]
    by_cases hz : I.z0 h < I.clt t
    · simp only [ht, hz, and_self, ↓reduceIte]
      unfold Ins.prod Ins.rowV
      rw [A.tb, A.hiV h hh, ← A.cnt_eq ht, A.uw_eq ht (Nat.le_refl _) (e := 0) (by decide),
        A.uw_eq ht (Nat.le_refl _) (e := 1) (by decide), A.uw_eq ht (Nat.le_refl _) (e := 0) (by decide),
        A.uw_eq ht (Nat.le_refl _) (e := 1) (by decide)]
    · simp only [ht, hz, and_false, ↓reduceIte]
  · rw [← A.nz_eq]
    simp only [ht, false_and, ↓reduceIte]

omit A in
theorem h1_le (i : Nat) : I.h1 i ≤ I.hiL.toNat := by
  unfold Ins.h1
  split
  · exact Nat.le_refl _
  · rename_i hn
    exact Nat.le_of_not_lt (fun h => hn (BitVec.lt_def.mpr h))

theorem hs_eq (i t : Nat) : I.hs i (I.h1 i) t = J.hs i (J.h1 i) t := by
  have e1 : I.h1 i = J.h1 i := by unfold Ins.h1; rw [A.hiL, A.rows]
  have e0 : I.h0 i = J.h0 i := by unfold Ins.h0; rw [A.rows]
  unfold Ins.hs
  rw [← e1, ← e0]
  exact xv_congr fun k hk => A.term_eq (Nat.lt_of_lt_of_le (by omega) (Agree.h1_le i))

/-- **Equal block sums from agreeing inputs.** -/
theorem slotV_eq (b t : Nat) : I.slotV b t = J.slotV b t := by
  have eL : I.loB b = J.loB b := by unfold Ins.loB; rw [A.nt, A.bk]
  have eH : I.hiB b = J.hiB b := by unfold Ins.hiB; rw [A.nt, A.bk]
  unfold Ins.slotV Ins.isv
  rw [← eL, ← eH]
  exact xv_congr fun k _ => A.hs_eq _ t

end Agree

end

end X86.Pilot.EqSums
