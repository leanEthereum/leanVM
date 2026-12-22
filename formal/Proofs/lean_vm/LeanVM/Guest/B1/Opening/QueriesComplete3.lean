/-
  LeanVM.Guest.B1.Opening.QueriesComplete3

  The honest values of a walk (`walk_path`, `walk_link`, inline in a query's opening), and their
  cells in a frame.
-/

module

public import LeanVM.Guest.B1.Opening.Interface

/-!
# A walk's honest values

`runV pd cd w f`: the cells of a path's run (`walk_run`), the path's nodes and siblings level by
level, the cap leaf's node, the position's windows, its query's fold `f`. `RunAt rd p pd cd w f`:
the memory holds them at `p`.

`WV` is what an honest walk is made of: the shape, the path `w`, the path before it `pw`, the tie
class, its query's fold, the run's address, the windows' pointer, the previous run's pointer, the
tables', the cap's and the flags' pointers, and the words its range checks read. `WV.val pad o` is
its value `o` cells after the run's address, as `oqWalkT` numbers them: the address, the run's
cells, the windows' pointer, the fold, the previous run's pointer, the tie's bound and range check,
the padding run when emitted, the windows' dispatches
(every constant `0x80`, each result the node its window reaches), the tie's `0x80` constant and
the tie's dispatch.

`WV.At W σ pad A At d0 pr prevV`: the valuation holds these, the run's cells and the windows'
pointer from `A`, the previous run's pointer at `prevV`, the rest from `At`, the leaf's digest at
`d0` and the padding run at `pr`; its fields read by cell (`At.node`, `At.sib`, `At.win`, …).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## A path's run -/

/-- Cell `c` of a digest's two. -/
def halfOf (d : Digest256) (c : ℕ) : E := if c = 0 then (digestHalves d).1 else (digestHalves d).2

/-- **A path's run's cell `off`** (`walk_run`): the node at level `l ≤ pd` at `4l, 4l + 1`, the
sibling at level `l < pd` at `4l + 2, 4l + 3`, window `j ≤ pd / 6` at `4·pd + 2 + j`, then its
query's fold `f`. -/
def runV (pd cd : ℕ) (w : QW) (f : E) (off : ℕ) : E :=
  if off < 4 * pd + 2 then
    (if off % 4 < 2 then halfOf (qwNode w (off / 4)) (off % 4)
      else halfOf (w.2.2.getD (off / 4) default) (off % 4 - 2))
  else if off < 4 * pd + pd / 6 + 3 then gen ^ qwVal (pd + cd) cd w.1 (off - (4 * pd + 2))
  else f

theorem runV_node {pd cd : ℕ} {w : QW} {f : E} {l c : ℕ} (hl : l ≤ pd) (hc : c < 2) :
    runV pd cd w f (4 * l + c) = halfOf (qwNode w l) c := by
  rw [runV, ite_pos' (by omega), ite_pos' (by omega), show (4 * l + c) / 4 = l by omega,
    show (4 * l + c) % 4 = c by omega]

theorem runV_sib {pd cd : ℕ} {w : QW} {f : E} {l c : ℕ} (hl : l < pd) (hc : c < 2) :
    runV pd cd w f (4 * l + 2 + c) = halfOf (w.2.2.getD l default) c := by
  rw [runV, ite_pos' (by omega), ite_neg' (by omega), show (4 * l + 2 + c) / 4 = l by omega,
    show (4 * l + 2 + c) % 4 - 2 = c by omega]

theorem runV_win {pd cd : ℕ} {w : QW} {f : E} {j : ℕ} (hj : j ≤ pd / 6) :
    runV pd cd w f (4 * pd + 2 + j) = gen ^ qwVal (pd + cd) cd w.1 j := by
  rw [runV, ite_neg' (by omega), ite_pos' (by omega), Nat.add_sub_cancel_left]

theorem runV_fold {pd cd : ℕ} {w : QW} {f : E} : runV pd cd w f (4 * pd + pd / 6 + 3) = f := by
  rw [runV, ite_neg' (by omega), ite_neg' (by omega)]

/-- **The memory holds a path's run at `p`.** -/
def RunAt (rd : Reader) (p : E) (pd cd : ℕ) (w : QW) (f : E) : Prop :=
  ∀ off < 4 * pd + pd / 6 + 4, LoadHolds rd p off (runV pd cd w f off)

/-! ## A walk's values -/

/-- The padding run's cells, when a walk emits it. -/
def padN : Bool → ℕ
  | true => 5
  | false => 0

/-- **An honest walk** of the path `w` after the path `pw`, tied by the class `tie`, its query's fold
`f`: the run's address `ra`, the windows' pointer `bp`, the previous run's pointer `prev`, the
tables', the cap's and the flags' pointers, the words the tie's range check reads (`t1`, `t2`) and
those of the cap leaves' comparison (`u1`, `u2`). -/
structure WV where
  s : Oq
  cd : ℕ
  w : QW
  pw : QW
  tie : ℕ
  f : E
  ra : E
  bp : E
  prev : E
  tabs : E
  cap : E
  flags : E
  t1 : E
  t2 : E
  u1 : E
  u2 : E

namespace WV

variable (W : WV)

/-- The path's cap leaf. -/
def P : ℕ := W.w.1 / 2 ^ W.s.pd

/-- The cap leaf's index window. -/
def idx : E := gen ^ W.P

/-- The path's window `j`. -/
def win (j : ℕ) : ℕ := qwVal (W.s.pd + W.cd) W.cd W.w.1 j

/-- The previous path's window `j`. -/
def pwin (j : ℕ) : ℕ := qwVal (W.s.pd + W.cd) W.cd W.pw.1 j

/-- The first cell after the run's: the windows' pointer. -/
def mid : ℕ := 4 * W.s.pd + oqNpw W.s + 3

/-- The hoisted constant before the windows' dispatches. -/
def hoAt (pad : Bool) : ℕ := W.mid + 7 + padN pad

/-- The tie dispatch's `0x80` constant, after the windows' dispatches. -/
def tieAt (pad : Bool) : ℕ := W.hoAt pad + 385 * oqNpw W.s + 1

/-- The walk's cells. -/
def len (pad : Bool) : ℕ := W.tieAt pad + 17 + 4 * W.s.pd

/-- The run's address, then its cells after the leaf's digest. -/
def valRun (o : ℕ) : E := if o = 0 then W.ra else runV W.s.pd W.cd W.w W.f (o + 1)

/-- The windows' pointer, the fold, the previous run's pointer, the tie's bound and range check,
the padding run. -/
def valMid (k : ℕ) : E :=
  [W.bp, W.f, W.prev, word (2 ^ (W.s.pd + 2)) 0, gen ^ (W.s.pd + 2 - W.tie), W.t1, W.t2, word 1 0,
    word 0 0, word 0 0, word 0 0, word 0 0].getD k 0

/-- The windows' dispatches and the tie's constant: every constant `0x80`, a window's result the
node it reaches. -/
def valWin (k : ℕ) : E :=
  if k % 385 = 7 then halfOf (qwNode W.w (6 * (k / 385 + 1))) 0 else word (2 ^ 63) 0

/-- The tie's dispatch, from `1`: the first path's `0`, a cap leaf's four values, the
index window, the comparison of two cap leaves, a cap leaf's values again, then four values a
parting level. -/
def valTie (k : ℕ) : E :=
  if k < 17 then
    [word 0 0, W.flags * W.idx, word 1 0, W.cap * W.idx, W.cap * W.idx * W.idx,
      W.idx, oqGInv, W.idx * oqGInv, gen ^ (W.pw.1 / 2 ^ W.s.pd),
      gen ^ (W.P - 1 - W.pw.1 / 2 ^ W.s.pd), W.u1, W.u2, W.flags * W.idx, word 1 0,
      W.cap * W.idx, W.cap * W.idx * W.idx].getD (k - 1) 0
  else
    [gen ^ W.pwin ((k - 17) / 4 / 6), W.tabs * gen ^ W.pwin ((k - 17) / 4 / 6),
      W.tabs * gen ^ W.win ((k - 17) / 4 / 6),
      splitLo ((k - 17) / 4 % 6) (W.pwin ((k - 17) / 4 / 6))].getD ((k - 17) % 4) 0

/-- **The walk's value `o` cells after its run's address.** -/
def val (pad : Bool) (o : ℕ) : E :=
  if o < W.mid then W.valRun o
  else if o < W.hoAt pad then W.valMid (o - W.mid)
  else if o ≤ W.tieAt pad then W.valWin (o - W.hoAt pad)
  else W.valTie (o - W.tieAt pad)

/-- **The valuation holds an honest walk**, its run's address at `A`: its values up to the fold
from `A`, the previous run's pointer at `prevV`, its values from the tie's bound on from `Ta`
(`oqAt`: `A`, or one lower when the pointer is not loaded), the leaf's digest at `d0`, the padding
run at `pr`. -/
structure At (W : WV) (σ : Val) (pad : Bool) (A Ta d0 pr : ℕ) (prevV : V) : Prop where
  front : ∀ o ≤ W.mid + 1, σ (.n (A + o)) = W.val pad o
  tail : ∀ o, W.mid + 3 ≤ o → o < W.len pad → σ (.n (Ta + o)) = W.val pad o
  prevv : σ prevV = W.prev
  leaf0 : σ (.n d0) = halfOf (qwNode W.w 0) 0
  leaf1 : σ (.n (d0 + 1)) = halfOf (qwNode W.w 0) 1
  pad1 : σ (.n pr) = word 1 0
  zeros : ∀ i < 4, σ (.n (pr + 1 + i)) = word 0 0

/-! ## The cells -/

theorem oqWp_eq (A : ℕ) : oqWp W.s A = A + W.mid := by
  simp only [oqWp, oqIdx, oqW, mid]; omega

theorem oqBd_eq (A : ℕ) : oqBd W.s A = A + W.mid + 3 := by
  simp only [oqBd, oqWp, oqIdx, oqW, mid]; omega

theorem oqHo_eq (A : ℕ) (pad : Bool) : oqHo W.s A pad = A + W.hoAt pad := by
  rw [oqHo, oqBd_eq, hoAt]
  cases pad
  · simp only [padN, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [padN, ↓reduceIte]; omega

theorem oqWk_eq (A : ℕ) (pad : Bool) (i : ℕ) :
    oqWk W.s A pad i = A + W.hoAt pad + 1 + 385 * i := by
  rw [oqWk, oqHo_eq, oqWinLen]

theorem oqTi_eq (A : ℕ) (pad : Bool) : oqTi W.s A pad = A + W.tieAt pad := by
  rw [oqTi, oqHo_eq, tieAt, oqWinLen]; omega

theorem oqEnd_eq (A : ℕ) (pad : Bool) : oqEnd W.s A pad = A + W.len pad := by
  rw [oqEnd, oqTi_eq, len]; omega

variable {W} {σ : Val} {pad : Bool} {A At d0 pr : ℕ} {prevV : V}

/-- **A walk loading the previous run's pointer** holds its values from `A`, the pointer in its
cell. -/
theorem At.of_vals (hv : ∀ o < W.len pad, σ (.n (A + o)) = W.val pad o)
    (h0 : σ (.n d0) = halfOf (qwNode W.w 0) 0) (h1 : σ (.n (d0 + 1)) = halfOf (qwNode W.w 0) 1)
    (hp : σ (.n pr) = word 1 0) (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = word 0 0) :
    W.At σ pad A A d0 pr (oqPv W.s A) where
  front := fun o ho ↦ hv o (by simp only [len, tieAt, hoAt]; omega)
  tail := fun o _ ho ↦ hv o ho
  prevv := by
    rw [oqPv, oqWp_eq, Nat.add_assoc, hv _ (by simp only [len, tieAt, hoAt]; omega), val,
      ite_neg' (by omega), ite_pos' (by simp only [hoAt]; omega), Nat.add_sub_cancel_left]
    rfl
  leaf0 := h0
  leaf1 := h1
  pad1 := hp
  zeros := hz

theorem At.ra (hat : W.At σ pad A At d0 pr prevV) : σ (.n A) = W.ra := by
  have := hat.front 0 (Nat.zero_le _)
  rwa [Nat.add_zero, val, ite_pos' (by simp only [mid]; omega), valRun, ite_pos' rfl] at this

/-- A run's cell past the leaf's digest. -/
theorem At.run (hat : W.At σ pad A At d0 pr prevV) {off : ℕ} (h2 : 2 ≤ off)
    (h : off < 4 * W.s.pd + oqNpw W.s + 4) :
    σ (.n (A + off - 1)) = runV W.s.pd W.cd W.w W.f off := by
  rw [show A + off - 1 = A + (off - 1) by omega, hat.front _ (by simp only [mid]; omega), val,
    ite_pos' (by simp only [mid]; omega), valRun, ite_neg' (by omega),
    show off - 1 + 1 = off by omega]

theorem At.node (hat : W.At σ pad A At d0 pr prevV) {l : ℕ} (hl : l ≤ W.s.pd) :
    σ (.n (oqNode A d0 l)) = halfOf (qwNode W.w l) 0 ∧
      σ (.n (oqNode A d0 l + 1)) = halfOf (qwNode W.w l) 1 := by
  rcases Nat.eq_zero_or_pos l with rfl | hpos
  · simp only [oqNode, ↓reduceIte]
    exact ⟨hat.leaf0, hat.leaf1⟩
  · rw [oqNode, ite_neg' (by omega)]
    refine ⟨?_, ?_⟩
    · rw [show A + 4 * l - 1 = A + (4 * l + 0) - 1 by omega, hat.run (by omega) (by omega),
        runV_node hl (by omega)]
    · rw [show A + 4 * l - 1 + 1 = A + (4 * l + 1) - 1 by omega, hat.run (by omega) (by omega),
        runV_node hl (by omega)]

theorem At.sib (hat : W.At σ pad A At d0 pr prevV) {l : ℕ} (hl : l < W.s.pd) :
    σ (.n (oqSib A l)) = halfOf (W.w.2.2.getD l default) 0 ∧
      σ (.n (oqSib A l + 1)) = halfOf (W.w.2.2.getD l default) 1 := by
  refine ⟨?_, ?_⟩
  · rw [show oqSib A l = A + (4 * l + 2 + 0) - 1 by simp only [oqSib]; omega,
      hat.run (by omega) (by omega), runV_sib hl (by omega)]
  · rw [show oqSib A l + 1 = A + (4 * l + 2 + 1) - 1 by simp only [oqSib]; omega,
      hat.run (by omega) (by omega), runV_sib hl (by omega)]

theorem At.win (hat : W.At σ pad A At d0 pr prevV) {j : ℕ} (hj : j ≤ oqNpw W.s) :
    σ (.n (oqW W.s A + j)) = gen ^ W.win j := by
  rw [show oqW W.s A + j = A + (4 * W.s.pd + 2 + j) - 1 by simp only [oqW]; omega,
    hat.run (by omega) (by omega), runV_win hj]
  rfl

/-- The run's fold cell. -/
theorem At.fc (hat : W.At σ pad A At d0 pr prevV) : σ (.n (oqFc W.s A)) = W.f := by
  rw [show oqFc W.s A = A + (4 * W.s.pd + W.s.pd / 6 + 3) - 1 by simp only [oqFc, oqIdx, oqW, oqNpw]; omega,
    hat.run (by omega) (by simp only [oqNpw]; omega), runV_fold]

/-- The windows' pointer. -/
theorem At.bp (hat : W.At σ pad A At d0 pr prevV) : σ (.n (oqWp W.s A)) = W.bp := by
  rw [oqWp_eq, hat.front _ (by omega), val, ite_neg' (by omega), ite_pos' (by simp only [hoAt]; omega),
    Nat.sub_self]
  rfl

/-- The fold loaded after the windows' pointer. -/
theorem At.fv (hat : W.At σ pad A At d0 pr prevV) : σ (.n (oqWp W.s A + 1)) = W.f := by
  rw [oqWp_eq, Nat.add_assoc, hat.front _ le_rfl, val, ite_neg' (by omega),
    ite_pos' (by simp only [hoAt]; omega), show W.mid + 1 - W.mid = 1 by omega]
  rfl

/-- The bound, its range check, the padding run when emitted. -/
theorem At.bdv (hat : W.At σ pad A At d0 pr prevV) {k : ℕ} (hk : k < 4 + padN pad) :
    σ (.n (oqBd W.s At + k)) = W.valMid (3 + k) := by
  rw [show oqBd W.s At + k = At + (W.mid + (3 + k)) by rw [oqBd_eq]; omega,
    hat.tail _ (by omega) (by simp only [len, tieAt, hoAt]; omega), val, ite_neg' (by omega),
    ite_pos' (by simp only [hoAt]; omega), Nat.add_sub_cancel_left]

theorem At.winv (hat : W.At σ pad A At d0 pr prevV) {k : ℕ} (hk : k < 2 + 385 * oqNpw W.s) :
    σ (.n (oqHo W.s At pad + k)) = W.valWin k := by
  rw [show oqHo W.s At pad + k = At + (W.hoAt pad + k) by rw [oqHo_eq]; omega,
    hat.tail _ (by simp only [hoAt]; omega) (by simp only [len, tieAt]; omega), val,
    ite_neg' (by simp only [hoAt]; omega), ite_neg' (by omega),
    ite_pos' (by simp only [tieAt]; omega), Nat.add_sub_cancel_left]

theorem At.tiev (hat : W.At σ pad A At d0 pr prevV) {k : ℕ} (hk : 1 ≤ k ∧ k < 17 + 4 * W.s.pd) :
    σ (.n (oqTi W.s At pad + k)) = W.valTie k := by
  rw [show oqTi W.s At pad + k = At + (W.tieAt pad + k) by rw [oqTi_eq]; omega,
    hat.tail _ (by simp only [tieAt, hoAt]; omega) (by simp only [len]; omega), val,
    ite_neg' (by simp only [tieAt, hoAt]; omega), ite_neg' (by simp only [tieAt]; omega),
    ite_neg' (by omega), Nat.add_sub_cancel_left]

/-- A window's arm's constants are `0x80`. -/
theorem At.armC (hat : W.At σ pad A At d0 pr prevV) {i a r : ℕ} (hi : i < oqNpw W.s) (ha : a < 64)
    (hr : r < 6) : σ (.n (oqArmC W.s At pad i a r)) = word (2 ^ 63) 0 := by
  have e : ∃ k, oqArmC W.s At pad i a r = oqHo W.s At pad + k ∧ k < 1 + 385 * oqNpw W.s ∧
      k % 385 ≠ 7 := by
    unfold oqArmC
    rw [oqWk_eq, oqHo_eq]
    split_ifs
    · exact ⟨1 + 385 * i + r, by omega, by omega, by omega⟩
    · refine ⟨385 * i + (8 + 6 * (a - 1) + r), by omega, by omega, ?_⟩
      rw [Nat.mul_add_mod]
      rcases (by omega : 8 + 6 * (a - 1) + r < 385 ∨ 8 + 6 * (a - 1) + r = 385) with h | h
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [h]; native_decide
  obtain ⟨k, e, hk, h7⟩ := e
  rw [e, hat.winv (by omega), valWin, ite_neg' h7]

/-- A window's result is the node it reaches. -/
theorem At.res (hat : W.At σ pad A At d0 pr prevV) {i : ℕ} (hi : i < oqNpw W.s) :
    σ (.n (oqWk W.s At pad i + 6)) = halfOf (qwNode W.w (6 * (i + 1))) 0 := by
  rw [show oqWk W.s At pad i + 6 = oqHo W.s At pad + (385 * i + 7) by
      rw [oqWk_eq, oqHo_eq]; omega,
    hat.winv (by omega), valWin, ite_pos' (by omega), show (385 * i + 7) / 385 = i by omega]

theorem At.ho (hat : W.At σ pad A At d0 pr prevV) : σ (.n (oqHo W.s At pad)) = word (2 ^ 63) 0 := by
  have := hat.winv (k := 0) (by omega)
  rwa [Nat.add_zero, valWin, ite_neg' (by omega)] at this

/-- The tie dispatch's constant is `0x80`. -/
theorem At.tic (hat : W.At σ pad A At d0 pr prevV) : σ (.n (oqTi W.s At pad)) = word (2 ^ 63) 0 := by
  have := hat.winv (k := 385 * oqNpw W.s + 1) (by omega)
  rwa [show oqHo W.s At pad + (385 * oqNpw W.s + 1) = oqTi W.s At pad by
      rw [oqHo_eq, oqTi_eq, tieAt]; omega,
    valWin, ite_neg' (by omega)] at this

end WV

end
end LeanVM.Guest.B1
