/-
  LeanVM.Guest.B1.Opening.WalkComplete

  The completeness of a walk (`walk_path`, `walk_link`, inline in an opened position): its
  statements hold at the honest values, its loads read where its caller says, and it pops its
  path's siblings.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesComplete3
import LeanVM.Core.StmtsAppend
import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.B1.Opening.WalkMatch
import LeanVM.Guest.B1.Merkle.Climb
import LeanVM.Guest.B1.Opening.WalkTie
import LeanVM.Guest.B1.Bits.QueryWindowsHonest
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# A walk, completeness

`oqWalkT` is its run's address (`frameAddr`), then a block `oqWalkR` of atoms and `match`es. At a
valuation holding an honest walk (`WV.At`):

* `At.addr_holds`: the run's address holds, the memory holding the run (`RunAt`);
* `At.arm`: a window's arm, the one the position's window names, hashes the path's nodes;
* `tied_wins`: two positions parting at level `t` have the same windows above `t`'s, and at `t`'s
  the split tables' words agree;
* `TieOk rd W`: what the tie's class needs of the memory: the first path's cap leaf and flag
  (`CapPinned`), with `0` for the previous run; a larger cap leaf than the previous path's, read
  through its run; or the previous path's run (`RunAt`), parting from this one at a level below
  the cap (`TiedAt`), and the split tables;
* `WalkQ Q W link query lo`: where the walk loads;
* **`At.walk_block`**: the block holds (`BlockOkQ`); `oqWalkR_pops`: it pops the siblings' cells,
  an entry a level.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **A walk but its run's address**: a block of atoms and `match`es. -/
def oqWalkR (s : Oq) (query link prev tie tabs cap flags : V) (ld : Bool) (lo d0 pr A : ℕ)
    (pad : Bool) : List Stmt :=
  [.atom (.load (.n A) link (lo + 1)), .atom (.load (.n (oqWp s A)) query qWins),
    .atom (.load (.n (oqWp s A + 1)) query qFold)] ⧺
    (if ld then [.atom (.load prev link lo)] else []) ⧺
    ((List.range (oqNpw s + 1)).map fun i ↦ Stmt.atom (.load (.n (oqW s A + i)) (.n (oqWp s A)) i)) ⧺
    [.atom (.copy (.n (oqFc s A)) (.n (oqWp s A + 1)))] ⧺
    ((List.range s.pd).map fun l ↦ Stmt.atom (.hint (.witness "merkle_children"
      (.stack [.n (oqSib A l), .n (oqSib A l + 1)])))) ⧺
    [.atom (.const (.n (oqBd s (oqAt A ld))) (word (2 ^ (s.pd + 2)) 0)),
      .atom (.rangeCheck tie (.n (oqBd s (oqAt A ld) + 1)) (.n (oqBd s (oqAt A ld) + 2))
        (.n (oqBd s (oqAt A ld) + 3)) (.n (oqBd s (oqAt A ld))))] ⧺
    (if pad then oqPadT (oqBd s (oqAt A ld) + 4) else []) ⧺
    [.atom (.const (.n (oqHo s (oqAt A ld) pad)) (word (2 ^ 63) 0))] ⧺
    ((List.range (oqNpw s)).map fun i ↦
      Stmt.match_ (.n (oqW s A + i)) ((List.range 64).map (oqArmT s A (oqAt A ld) pad d0 pr i))) ⧺
    [.atom (.const (.n (oqTi s (oqAt A ld) pad)) (word (2 ^ 63) 0)),
      .match_ tie ((List.range (s.pd + 3)).map (oqTieT s A (oqAt A ld) pad prev tabs cap flags d0))]

theorem oqWalkT_eq (s : Oq) (query link prev tie tabs cap flags : V) (ld : Bool) (lo d0 pr A : ℕ)
    (pad : Bool) :
    oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad =
      .atom (.frameAddr (.n A) (oqRun s A d0)) ::
        oqWalkR s query link prev tie tabs cap flags ld lo d0 pr A pad := rfl

/-! ## Positions parting at a level -/

/-- **Two positions parting at level `t`** have the same windows above `t`'s, the cap leaf's
included, and at `t`'s window the first split table's word of the lower position is the second's
of the upper one. -/
theorem tied_wins {pd cd t q q' : ℕ} (hpd : pd = 6 * (pd / 6)) (ht : t < pd)
    (hq : q < 2 ^ (pd + cd)) (hq' : q' < 2 ^ (pd + cd))
    (h1 : q' / 2 ^ (t + 1) = q / 2 ^ (t + 1)) (h0 : q' / 2 ^ t % 2 = 0) (hb : q / 2 ^ t % 2 = 1) :
    (∀ j, t / 6 < j → j ≤ pd / 6 → qwVal (pd + cd) cd q j = qwVal (pd + cd) cd q' j) ∧
      splitLo (t % 6) (qwVal (pd + cd) cd q' (t / 6)) =
        splitHi (t % 6) (qwVal (pd + cd) cd q (t / 6)) ∧
      qwVal (pd + cd) cd q (t / 6) < 64 ∧ qwVal (pd + cd) cd q' (t / 6) < 64 := by
  have hnp : qwNp (pd + cd) cd = pd / 6 := qwNp_add pd cd
  have hdiv : ∀ k, t + 1 ≤ k → q' / 2 ^ k = q / 2 ^ k := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1]
  have e64 : ∀ j, (64 : ℕ) ^ j = 2 ^ (6 * j) := fun j ↦ by rw [pow_mul]; norm_num
  refine ⟨fun j hj hjn ↦ ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le hjn with hlt | rfl
    · rw [qwVal_path (by rw [hnp]; exact hlt), qwVal_path (by rw [hnp]; exact hlt), e64,
        hdiv (6 * j) (by omega)]
    · rw [← hnp, qwVal_cap (by omega) hq, qwVal_cap (by omega) hq', Nat.add_sub_cancel,
        hdiv pd (by omega)]
  · have hi : t / 6 < qwNp (pd + cd) cd := by rw [hnp]; omega
    rw [qwVal_path hi, qwVal_path hi, e64]
    have hX : ∀ x n : ℕ, x / 2 ^ (6 * (t / 6)) / 2 ^ n = x / 2 ^ (6 * (t / 6) + n) := fun x n ↦ by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    have ht6 : 6 * (t / 6) + t % 6 = t := by omega
    have a1 : q' / 2 ^ (6 * (t / 6)) / 2 ^ (t % 6 + 1) = q / 2 ^ (6 * (t / 6)) / 2 ^ (t % 6 + 1) := by
      rw [hX, hX, ← Nat.add_assoc, ht6, h1]
    have a0 : q' / 2 ^ (6 * (t / 6)) / 2 ^ (t % 6) % 2 = 0 := by rw [hX, ht6]; exact h0
    have ab : q / 2 ^ (6 * (t / 6)) / 2 ^ (t % 6) % 2 = 1 := by rw [hX, ht6]; exact hb
    have hb6 : t % 6 < 6 := Nat.mod_lt _ (by norm_num)
    generalize q / 2 ^ (6 * (t / 6)) = X at a1 ab ⊢
    generalize q' / 2 ^ (6 * (t / 6)) = Y at a1 a0 ⊢
    generalize t % 6 = b at a1 a0 ab hb6 ⊢
    -- a window's shift is the position's, cut to the window
    have hdm : ∀ x k : ℕ, k ≤ 6 → x % 64 / 2 ^ k = x / 2 ^ k % 2 ^ (6 - k) := fun x k hk ↦ by
      rw [show (64 : ℕ) = 2 ^ k * 2 ^ (6 - k) by
        rw [← pow_add, show k + (6 - k) = 6 by omega]; norm_num,
        Nat.mod_mul_right_div_self]
    have hbit : ∀ x : ℕ, x % 64 / 2 ^ b % 2 = x / 2 ^ b % 2 := fun x ↦ by
      rw [hdm x b (by omega), Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
    have c0 : Y % 64 / 2 ^ b % 2 = 0 := by rw [hbit]; exact a0
    have c1 : ¬ X % 64 / 2 ^ b % 2 = 0 := by rw [hbit, ab]; decide
    have c2 : Y % 64 / 2 ^ (b + 1) = X % 64 / 2 ^ (b + 1) := by
      rw [hdm Y (b + 1) (by omega), hdm X (b + 1) (by omega), a1]
    unfold splitLo splitHi
    rw [ite_pos' c0, ite_neg' c1, c2]
    exact ⟨rfl, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩

theorem halfOf_zero (d : Digest256) : halfOf d 0 = (digestHalves d).1 := rfl

theorem halfOf_one (d : Digest256) : halfOf d 1 = (digestHalves d).2 := rfl

namespace WV

variable {W : WV} {rd : Reader} {σ : Val} {Q : E → ℕ → Prop} {pad : Bool} {A At d0 pr : ℕ}
  {prevV : V}

/-! ## The windows -/

theorem win_path {i : ℕ} (hi : i < oqNpw W.s) : W.win i = W.w.1 / 64 ^ i % 64 :=
  qwVal_path (by rw [qwNp_add]; exact hi) _

theorem win_lt {i : ℕ} (hi : i < oqNpw W.s) : W.win i < 64 := by
  rw [win_path hi]; exact Nat.mod_lt _ (by norm_num)

theorem win_cap (hq : W.w.1 < 2 ^ (W.s.pd + W.cd)) : W.win (oqNpw W.s) = W.P := by
  have := qwVal_cap (d := W.s.pd + W.cd) (cd := W.cd) (by omega) hq
  rwa [qwNp_add, Nat.add_sub_cancel] at this

theorem At.idx (hat : W.At σ pad A At d0 pr prevV) (hq : W.w.1 < 2 ^ (W.s.pd + W.cd)) :
    σ (.n (oqIdx W.s A)) = W.idx := by
  rw [show oqIdx W.s A = oqW W.s A + oqNpw W.s from rfl, hat.win le_rfl, win_cap hq]
  rfl

theorem At.sibH (hat : W.At σ pad A At d0 pr prevV) {l : ℕ} (hl : l < W.s.pd) {half : ℕ} (hh : half < 2) :
    σ (.n (oqSib A l + half)) = halfOf (W.w.2.2.getD l default) half := by
  interval_cases half
  · exact (hat.sib hl).1
  · exact (hat.sib hl).2

theorem At.nodeH (hat : W.At σ pad A At d0 pr prevV) {l : ℕ} (hl : l ≤ W.s.pd) {half : ℕ} (hh : half < 2) :
    σ (.n (oqNode A d0 l + half)) = halfOf (qwNode W.w l) half := by
  interval_cases half
  · exact (hat.node hl).1
  · exact (hat.node hl).2

/-! ## The run's address -/

/-- **The run's address holds**, the memory holding the run. -/
theorem At.addr_holds (hat : W.At σ pad A At d0 pr prevV)
    (hrun : RunAt rd W.ra W.s.pd W.cd W.w W.f) :
    (Atom.frameAddr (.n A) (oqRun W.s A d0)).Holds rd σ := by
  have h0 : LoadHolds rd W.ra 0 (runV W.s.pd W.cd W.w W.f 0) :=
    hrun 0 (by show 0 < 4 * W.s.pd + W.s.pd / 6 + 4; omega)
  refine ⟨by rw [hat.ra]; exact h0.1, fun k hk v hv ↦ ?_⟩
  rw [oqRun_length] at hk
  rw [hat.ra] at hv
  have hk' : k < 4 * W.s.pd + W.s.pd / 6 + 4 := hk
  have e := (hrun k hk').2
  rw [hv, Option.some.injEq] at e
  rw [e, oqRun_getElem]
  split_ifs with h0 h1
  · subst h0; rw [hat.leaf0]
    exact runV_node (pd := W.s.pd) (l := 0) (c := 0) (Nat.zero_le _) (by omega)
  · subst h1; rw [hat.leaf1]
    exact runV_node (pd := W.s.pd) (l := 0) (c := 1) (Nat.zero_le _) (by omega)
  · exact (hat.run (by omega) hk).symm

/-! ## A window's arm -/

/-- **One level of the path** hashes its node with its sibling, on the side the position's bit
names. -/
theorem At.step (hat : W.At σ pad A At d0 pr prevV) (hsl : W.w.2.2.length = W.s.pd) {l : ℕ}
    (hl : l < W.s.pd) {c : ℕ} (hc : σ (.n c) = word (2 ^ 63) 0) {bit : Bool}
    (hbit : bit = W.w.1.testBit l) :
    ∀ s ∈ oqStepT A d0 pr l c bit, ∃ a, s = .atom a ∧ AtomOkQ rd σ Q a ∧ a.pops rd σ = [] := by
  intro s hs
  simp only [oqStepT, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨_, rfl, atomOkQ_of_quiet hc rfl, rfl⟩
  refine ⟨_, rfl, atomOkQ_of_quiet ?_ rfl, rfl⟩
  obtain ⟨n0, n1⟩ := hat.node (Nat.le_of_lt hl)
  obtain ⟨s0, s1⟩ := hat.sib hl
  obtain ⟨m0, m1⟩ := hat.node (l := l + 1) hl
  rw [halfOf_zero] at n0 s0 m0
  rw [halfOf_one] at n1 s1 m1
  have hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0 := fun i hi ↦ by rw [hat.zeros i hi, word_zero]
  have hnext : qwNode W.w (l + 1) =
      if W.w.1 / 2 ^ l % 2 = 0 then hashPair (qwNode W.w l) (W.w.2.2.getD l default)
      else hashPair (W.w.2.2.getD l default) (qwNode W.w l) :=
    climbNode_succ (by rw [hsl]; exact hl)
  cases bit
  · have hb : W.w.1 / 2 ^ l % 2 = 0 := by
      have := hbit.symm
      rw [Nat.testBit_eq_decide_div_mod_eq] at this
      have := of_decide_eq_false this
      omega
    simp only [Bool.false_eq_true, ↓reduceIte, oqZeroSlots, List.cons_append, List.nil_append]
    refine (oqPair_holds_iff hat.pad1 hz hc (by rw [n0]; exact (digestHalves_limb2 _).1)
      (by rw [n1]; exact (digestHalves_limb2 _).2) (by rw [s0]; exact (digestHalves_limb2 _).1)
      (by rw [s1]; exact (digestHalves_limb2 _).2)).mpr ?_
    rw [n0, n1, s0, s1, m0, m1, hnext, ite_pos' hb]
    exact hashesPair_hashPair _ _
  · have hb : ¬ W.w.1 / 2 ^ l % 2 = 0 := by
      have := hbit.symm
      rw [Nat.testBit_eq_decide_div_mod_eq] at this
      have := of_decide_eq_true this
      omega
    simp only [↓reduceIte, oqZeroSlots, List.cons_append, List.nil_append]
    refine (oqPair_holds_iff hat.pad1 hz hc (by rw [s0]; exact (digestHalves_limb2 _).1)
      (by rw [s1]; exact (digestHalves_limb2 _).2) (by rw [n0]; exact (digestHalves_limb2 _).1)
      (by rw [n1]; exact (digestHalves_limb2 _).2)).mpr ?_
    rw [n0, n1, s0, s1, m0, m1, hnext, ite_neg' hb]
    exact hashesPair_hashPair _ _

/-- **The arm the position's window names**: its six levels, the node reached copied. -/
theorem At.arm (hat : W.At σ pad A At d0 pr prevV) (hpd : W.s.pd = 6 * oqNpw W.s)
    (hsl : W.w.2.2.length = W.s.pd) {i : ℕ} (hi : i < oqNpw W.s) :
    ∀ s ∈ oqArmT W.s A At pad d0 pr i (W.win i),
      ∃ a, s = .atom a ∧ AtomOkQ rd σ Q a ∧ a.pops rd σ = [] := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨blk, hb, hs⟩ := List.mem_flatten.mp hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    have hr := List.mem_range.mp hr
    exact hat.step hsl (l := 6 * i + r) (by omega) (hat.armC hi (win_lt hi) hr)
      (by rw [win_path hi, testBit_window _ _ _ hr]) s hs
  · rw [List.mem_singleton.mp hs]
    refine ⟨_, rfl, atomOkQ_of_quiet ?_ rfl, rfl⟩
    show σ _ = σ _
    rw [hat.res hi, (hat.node (l := 6 * (i + 1)) (by omega)).1]

/-! ## The tie -/

/-- A cap leaf's four values. -/
def capL (W : WV) : List E := [W.flags * W.idx, word 1 0, W.cap * W.idx, W.cap * W.idx * W.idx]

/-- **What the tie's class needs of the memory.** -/
def TieOk (rd : Reader) (W : WV) : Prop :=
  (W.tie = 0 ∧ W.prev = 0 ∧ CapPinned rd W.s.pd W.cap W.flags W.w) ∨
  (W.tie = 1 ∧ W.pw.1 / 2 ^ W.s.pd < W.P ∧ CapPinned rd W.s.pd W.cap W.flags W.w ∧
    LoadHolds rd W.prev (oqRunWin W.s (oqNpw W.s)) (gen ^ (W.pw.1 / 2 ^ W.s.pd)) ∧
    LoadHolds rd (gen ^ (W.pw.1 / 2 ^ W.s.pd)) 0 W.u1 ∧
    LoadHolds rd (gen ^ (W.P - 1 - W.pw.1 / 2 ^ W.s.pd)) 0 W.u2) ∨
  (∃ t < W.s.pd, W.tie = 2 + t ∧ (∃ f0, RunAt rd W.prev W.s.pd W.cd W.pw f0) ∧
    TiedAt W.s.pd t W.pw W.w ∧ SplitTabs rd W.tabs ∧ W.pw.1 < 2 ^ (W.s.pd + W.cd)) ∨
  (W.tie = W.s.pd + 2 ∧ W.pw = W.w ∧ RunAt rd W.prev W.s.pd W.cd W.w W.f)

/-- **Where a walk loads**: its link's two cells, the record's windows' pointer and fold, the windows, its
own run's index window; a cap leaf's flag and cells (tie class below `2`); the previous run
(class `1` up) and the split tables (class `2` up). -/
def WalkQ (Q : E → ℕ → Prop) (W : WV) (link query : E) (lo : ℕ) : Prop :=
  Q link lo ∧ Q link (lo + 1) ∧ Q query qWins ∧ Q query qFold ∧ (∀ i ≤ oqNpw W.s, Q W.bp i) ∧
    Q W.ra (oqRunWin W.s (oqNpw W.s)) ∧
    (W.tie < 2 → Q (W.flags * W.idx) 0 ∧ Q (W.cap * W.idx * W.idx) 0 ∧
      Q (W.cap * W.idx * W.idx) 1) ∧
    (1 ≤ W.tie → ∀ off < 4 * W.s.pd + oqNpw W.s + 4, Q W.prev off) ∧
    (2 ≤ W.tie → ∀ n < 64, ∀ b < 6, Q (W.tabs * gen ^ n) (splitTab + 64 * b) ∧
      Q (W.tabs * gen ^ n) (splitTab + splitTabLen + 64 * b))

theorem At.tieK (hat : W.At σ pad A At d0 pr prevV) {k : ℕ} (hk : 1 ≤ k ∧ k < 17) :
    σ (.n (oqTi W.s At pad + k)) =
      [word 0 0, W.flags * W.idx, word 1 0, W.cap * W.idx,
        W.cap * W.idx * W.idx, W.idx, oqGInv, W.idx * oqGInv, gen ^ (W.pw.1 / 2 ^ W.s.pd),
        gen ^ (W.P - 1 - W.pw.1 / 2 ^ W.s.pd), W.u1, W.u2, W.flags * W.idx, word 1 0,
        W.cap * W.idx, W.cap * W.idx * W.idx].getD (k - 1) 0 := by
  rw [hat.tiev ⟨hk.1, by omega⟩, valTie, ite_pos' hk.2]

theorem At.tieT (hat : W.At σ pad A At d0 pr prevV) {t c : ℕ} (ht : t < W.s.pd) (hc : c < 4) :
    σ (.n (oqTi W.s At pad + 17 + 4 * t + c)) =
      [gen ^ W.pwin (t / 6), W.tabs * gen ^ W.pwin (t / 6), W.tabs * gen ^ W.win (t / 6),
        splitLo (t % 6) (W.pwin (t / 6))].getD c 0 := by
  rw [show oqTi W.s At pad + 17 + 4 * t + c = oqTi W.s At pad + (17 + 4 * t + c) by omega,
    hat.tiev (by omega), valTie, ite_neg' (by omega),
    show (17 + 4 * t + c - 17) / 4 = t by omega, show (17 + 4 * t + c - 17) % 4 = c by omega]

theorem At.capK (hat : W.At σ pad A At d0 pr prevV) {k : ℕ} (hk : k = 2 ∨ k = 13) :
    ∀ c < 4, σ (.n (oqTi W.s At pad + k + c)) = W.capL.getD c 0 := by
  intro c hc
  rw [Nat.add_assoc, hat.tieK (by omega)]
  rcases hk with rfl | rfl <;> interval_cases c <;> simp [capL]

/-- **A cap leaf's tie**: the leaf flagged, the path's top node on its cells. -/
theorem At.capBlock (hat : W.At σ pad A At d0 pr prevV) {cap flags : V} (hcap : σ cap = W.cap)
    (hflags : σ flags = W.flags) (hq : W.w.1 < 2 ^ (W.s.pd + W.cd))
    (hpin : CapPinned rd W.s.pd W.cap W.flags W.w) {k : ℕ}
    (hk : ∀ c < 4, σ (.n (k + c)) = W.capL.getD c 0)
    (hQ : Q (W.flags * W.idx) 0 ∧ Q (W.cap * W.idx * W.idx) 0 ∧ Q (W.cap * W.idx * W.idx) 1) :
    ∀ s ∈ oqCapT W.s A cap flags d0 k,
      ∃ a, s = .atom a ∧ AtomOkQ rd σ Q a ∧ a.pops rd σ = [] := by
  have hidx := hat.idx hq
  have k0 : σ (.n k) = W.flags * W.idx := hk 0 (by omega)
  have k1 : σ (.n (k + 1)) = word 1 0 := hk 1 (by omega)
  have k2 : σ (.n (k + 2)) = W.cap * W.idx := hk 2 (by omega)
  have k3 : σ (.n (k + 3)) = W.cap * W.idx * W.idx := hk 3 (by omega)
  obtain ⟨n0, n1⟩ := hat.node (l := W.s.pd) le_rfl
  rw [halfOf_zero] at n0
  rw [halfOf_one] at n1
  obtain ⟨p0, p1, pf⟩ := hpin
  intro s hs
  simp only [oqCapT, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, rfl, atomOkQ_of_quiet (by show σ _ = σ _ * σ _; rw [k0, hflags, hidx]) rfl, rfl⟩
  · exact ⟨_, rfl, atomOkQ_of_quiet k1 rfl, rfl⟩
  · refine ⟨_, rfl, atomOkQ_load ?_ (by rw [k0]; exact hQ.1), rfl⟩
    rw [k0, k1, WV.idx, loadHolds_mul_gen_pow, word_one]
    exact pf
  · exact ⟨_, rfl, atomOkQ_of_quiet (by show σ _ = σ _ * σ _; rw [k2, hcap, hidx]) rfl, rfl⟩
  · exact ⟨_, rfl, atomOkQ_of_quiet (by show σ _ = σ _ * σ _; rw [k3, k2, hidx]) rfl, rfl⟩
  · refine ⟨_, rfl, atomOkQ_load ?_ (by rw [k3]; exact hQ.2.1), rfl⟩
    rw [k3, n0, WV.idx, loadHolds_mul_gen_pow, loadHolds_mul_gen_pow,
      show W.P + (W.P + 0) = 2 * (W.w.1 / 2 ^ W.s.pd) by simp only [WV.P]; omega]
    exact p0
  · refine ⟨_, rfl, atomOkQ_load ?_ (by rw [k3]; exact hQ.2.2), rfl⟩
    rw [k3, n1, WV.idx, loadHolds_mul_gen_pow, loadHolds_mul_gen_pow,
      show W.P + (W.P + 1) = 2 * (W.w.1 / 2 ^ W.s.pd) + 1 by simp only [WV.P]; omega]
    exact p1


/-- The loads of a tie at level `t` for one half of the digests. -/
theorem At.tieHalf (hat : W.At σ pad A At d0 pr prevV) {t : ℕ} (ht : t < W.s.pd)
    {f0 : E} (hrun : RunAt rd W.prev W.s.pd W.cd W.pw f0) (htied : TiedAt W.s.pd t W.pw W.w)
    (hQ : ∀ off < 4 * W.s.pd + oqNpw W.s + 4, Q W.prev off) {half : ℕ} (hh : half < 2) :
    ∀ s ∈ oqTieHalfT W.s A prevV d0 t half,
      ∃ a, s = .atom a ∧ AtomOkQ rd σ Q a ∧ a.pops rd σ = [] := by
  obtain ⟨-, -, -, hs', hs, hab⟩ := htied
  have hprev := hat.prevv
  have hrun' : ∀ off < 4 * W.s.pd + oqNpw W.s + 4,
      LoadHolds rd W.prev off (runV W.s.pd W.cd W.pw f0 off) := hrun
  intro s hmem
  rcases List.mem_append.mp hmem with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · refine ⟨_, rfl, atomOkQ_load ?_ (by rw [hprev]; exact hQ _ (by omega)), rfl⟩
      rw [hprev, hat.sibH ht hh, hs', ← runV_node (pd := W.s.pd) (cd := W.cd) (f := f0) (by omega) hh]
      exact hrun' _ (by omega)
    · refine ⟨_, rfl, atomOkQ_load ?_ (by rw [hprev]; exact hQ _ (by omega)), rfl⟩
      rw [hprev, hat.nodeH (by omega) hh, ← hs, ← runV_sib (pd := W.s.pd) (cd := W.cd) (f := f0) ht hh]
      exact hrun' _ (by omega)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    have hd := List.mem_range.mp hd
    refine ⟨_, rfl, atomOkQ_load ?_ (by rw [hprev]; exact hQ _ (by omega)), rfl⟩
    rw [hprev, hat.sibH (by omega) hh, hab _ (by omega) (by omega),
      ← runV_sib (pd := W.s.pd) (cd := W.cd) (f := f0) (by omega) hh]
    exact hrun' _ (by omega)

/-- The loads of the previous path's position for one half of the digests. -/
theorem At.sameHalf (hat : W.At σ pad A At d0 pr prevV) (hrun : RunAt rd W.prev W.s.pd W.cd W.w W.f)
    (hQ : ∀ off < 4 * W.s.pd + oqNpw W.s + 4, Q W.prev off) {half : ℕ} (hh : half < 2) :
    ∀ s ∈ oqSameHalfT W.s A prevV d0 half,
      ∃ a, s = .atom a ∧ AtomOkQ rd σ Q a ∧ a.pops rd σ = [] := by
  have hprev := hat.prevv
  intro s hmem
  rcases List.mem_cons.mp hmem with rfl | h
  · refine ⟨_, rfl, atomOkQ_load ?_ (by rw [hprev]; exact hQ _ (by omega)), rfl⟩
    have h := runV_node (pd := W.s.pd) (cd := W.cd) (w := W.w) (f := W.f) (l := 0) (Nat.zero_le _) hh
    rw [Nat.mul_zero, Nat.zero_add] at h
    rw [hprev, hat.nodeH (Nat.zero_le _) hh, ← h]
    exact hrun half (by omega)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    have hl := List.mem_range.mp hl
    refine ⟨_, rfl, atomOkQ_load ?_ (by rw [hprev]; exact hQ _ (by omega)), rfl⟩
    rw [hprev, hat.sibH hl hh, ← runV_sib (pd := W.s.pd) (cd := W.cd) (f := W.f) hl hh]
    exact hrun _ (by omega)

/-- **The tie's arm**, the one its class names. -/
theorem At.tieArm (hat : W.At σ pad A At d0 pr prevV) (hpd : W.s.pd = 6 * oqNpw W.s) {tabs cap flags : V}
    (htabs : σ tabs = W.tabs) (hcap : σ cap = W.cap) (hflags : σ flags = W.flags)
    (hq : W.w.1 < 2 ^ (W.s.pd + W.cd)) (hself : LoadHolds rd W.ra (oqRunWin W.s (oqNpw W.s)) W.idx)
    (hT : TieOk rd W) {link query : E} {lo : ℕ} (hQ : WalkQ Q W link query lo) :
    ∀ s ∈ oqTieT W.s A At pad prevV tabs cap flags d0 W.tie,
      ∃ a, s = .atom a ∧ AtomOkQ rd σ Q a ∧ a.pops rd σ = [] := by
  obtain ⟨-, -, -, -, -, qself, qcap, qprev, qtabs⟩ := hQ
  have hret : ∃ a, Stmt.atom (.load (.n (oqTi W.s At pad + 6)) (.n A) (oqRunWin W.s (oqNpw W.s))) =
      .atom a ∧ AtomOkQ rd σ Q a ∧ a.pops rd σ = [] := by
    refine ⟨_, rfl, atomOkQ_load ?_ (by rw [hat.ra]; exact qself), rfl⟩
    rw [hat.ra, show σ (.n (oqTi W.s At pad + 6)) = W.idx from hat.tieK (k := 6) (by omega)]
    exact hself
  have hprev := hat.prevv
  have hidx := hat.idx hq
  rcases hT with ⟨h0, hp0, hpin⟩ | ⟨h1, hlt, hpin, hpl, hu1, hu2⟩ |
    ⟨t, ht, h2, ⟨f0, hrun⟩, htied, hsplit, hpq⟩ | ⟨h3, hpw, hrun⟩
  · -- the first path
    rw [h0, oqTieT_zero]
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · have t1 : σ (.n (oqTi W.s At pad + 1)) = word 0 0 := hat.tieK (k := 1) (by omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact ⟨_, rfl, atomOkQ_of_quiet t1 rfl, rfl⟩
        · refine ⟨_, rfl, atomOkQ_of_quiet ?_ rfl, rfl⟩
          show σ _ + σ _ = 0
          rw [hprev, hp0, t1, word_zero, add_zero]
      · exact hat.capBlock hcap hflags hq hpin (hat.capK (Or.inl rfl)) (qcap (by omega)) s hs
    · rw [List.mem_singleton.mp hs]; exact hret
  · -- a larger cap leaf
    rw [h1, oqTieT_one]
    intro s hs
    have t7 : σ (.n (oqTi W.s At pad + 7)) = oqGInv := hat.tieK (k := 7) (by omega)
    have t8 : σ (.n (oqTi W.s At pad + 8)) = W.idx * oqGInv := hat.tieK (k := 8) (by omega)
    have t9 : σ (.n (oqTi W.s At pad + 9)) = gen ^ (W.pw.1 / 2 ^ W.s.pd) :=
      hat.tieK (k := 9) (by omega)
    have t10 : σ (.n (oqTi W.s At pad + 10)) = gen ^ (W.P - 1 - W.pw.1 / 2 ^ W.s.pd) :=
      hat.tieK (k := 10) (by omega)
    have t11 : σ (.n (oqTi W.s At pad + 11)) = W.u1 := hat.tieK (k := 11) (by omega)
    have t12 : σ (.n (oqTi W.s At pad + 12)) = W.u2 := hat.tieK (k := 12) (by omega)
    rcases List.mem_append.mp hs with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · exact ⟨_, rfl, atomOkQ_of_quiet t7 rfl, rfl⟩
        · exact ⟨_, rfl, atomOkQ_of_quiet (by show σ _ = σ _ * σ _; rw [t8, hidx, t7]) rfl, rfl⟩
        · refine ⟨_, rfl, atomOkQ_load ?_ (by
            rw [hprev]; exact qprev (by omega) _ (by simp only [oqRunWin]; omega)), rfl⟩
          rw [hprev, t9]; exact hpl
        · refine ⟨_, rfl, atomOkQ_of_quiet ⟨by rw [t9, t11]; exact hu1, ?_,
            by rw [t10, t12]; exact hu2⟩ rfl, rfl⟩
          rw [t8, t9, t10, ← pow_add, WV.idx,
            show W.P = W.pw.1 / 2 ^ W.s.pd + (W.P - 1 - W.pw.1 / 2 ^ W.s.pd) + 1 by omega,
            pow_succ, mul_assoc, mul_comm gen, oqGInv_mul_gen, mul_one]
          congr 1
          omega
      · exact hat.capBlock hcap hflags hq hpin (hat.capK (Or.inr rfl)) (qcap (by omega)) s hs
    · rw [List.mem_singleton.mp hs]; exact hret
  · -- parting at level `t`
    rw [h2, show 2 + t = t + 2 by omega, oqTieT_succ (by omega)]
    have hQp := qprev (by omega)
    obtain ⟨hwin, hsp, hw64, hpw64⟩ := tied_wins (cd := W.cd) hpd ht hq hpq htied.1 htied.2.1 htied.2.2.1
    have hrun' : ∀ off < 4 * W.s.pd + oqNpw W.s + 4,
        LoadHolds rd W.prev off (runV W.s.pd W.cd W.pw f0 off) := hrun
    have c0 : σ (.n (oqTi W.s At pad + 17 + 4 * t)) = gen ^ W.pwin (t / 6) :=
      hat.tieT (c := 0) ht (by omega)
    have c1 : σ (.n (oqTi W.s At pad + 17 + 4 * t + 1)) = W.tabs * gen ^ W.pwin (t / 6) :=
      hat.tieT (c := 1) ht (by omega)
    have c2 : σ (.n (oqTi W.s At pad + 17 + 4 * t + 2)) = W.tabs * gen ^ W.win (t / 6) :=
      hat.tieT (c := 2) ht (by omega)
    have c3 : σ (.n (oqTi W.s At pad + 17 + 4 * t + 3)) = splitLo (t % 6) (W.pwin (t / 6)) :=
      hat.tieT (c := 3) ht (by omega)
    have hb6 : t % 6 < 6 := Nat.mod_lt _ (by norm_num)
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · rcases List.mem_append.mp hs with hs | hs
        · rcases List.mem_append.mp hs with hs | hs
          · -- the windows above
            obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
            have hd := List.mem_range.mp hd
            refine ⟨_, rfl, atomOkQ_load ?_ (by
              rw [hprev]; exact hQp _ (by simp only [oqRunWin]; omega)), rfl⟩
            rw [hprev, hat.win (by omega), WV.win, hwin _ (by omega) (by unfold oqNpw at hd; omega),
              ← runV_win (pd := W.s.pd) (w := W.pw) (f := f0) (by unfold oqNpw at hd; omega)]
            exact hrun' _ (by simp only [oqRunWin]; omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl
            · refine ⟨_, rfl, atomOkQ_load ?_ (by
                rw [hprev]; exact hQp _ (by simp only [oqRunWin]; omega)), rfl⟩
              rw [hprev, c0, WV.pwin, ← runV_win (pd := W.s.pd) (w := W.pw) (f := f0) (by omega)]
              exact hrun' _ (by simp only [oqRunWin]; omega)
            · exact ⟨_, rfl, atomOkQ_of_quiet (by show σ _ = σ _ * σ _; rw [c1, htabs, c0]) rfl,
                rfl⟩
            · exact ⟨_, rfl, atomOkQ_of_quiet (by
                show σ _ = σ _ * σ _; rw [c2, htabs, hat.win (by omega)]) rfl, rfl⟩
            · refine ⟨_, rfl, atomOkQ_load ?_ (by
                rw [c1]; exact (qtabs (by omega) _ hpw64 _ hb6).1), rfl⟩
              rw [c1, c3, loadHolds_mul_gen_pow, Nat.add_comm]
              exact (hsplit _ hb6 _ hpw64).1
            · refine ⟨_, rfl, atomOkQ_load ?_ (by
                rw [c2]; exact (qtabs (by omega) _ hw64 _ hb6).2), rfl⟩
              rw [c2, c3, loadHolds_mul_gen_pow, Nat.add_comm, WV.pwin, hsp]
              exact (hsplit _ hb6 _ hw64).2
        · exact hat.tieHalf ht hrun htied hQp (half := 0) (by omega) s hs
      · exact hat.tieHalf ht hrun htied hQp (half := 1) (by omega) s hs
    · rw [List.mem_singleton.mp hs]; exact hret
  · -- the previous path's position
    rw [h3, oqTieT_same]
    have hQp := qprev (by omega)
    have hrun' : ∀ off < 4 * W.s.pd + oqNpw W.s + 4,
        LoadHolds rd W.prev off (runV W.s.pd W.cd W.w W.f off) := hrun
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · rcases List.mem_append.mp hs with hs | hs
        · -- the windows and the fold
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
          have hj := List.mem_range.mp hj
          refine ⟨_, rfl, atomOkQ_load ?_ (by
            rw [hprev]; exact hQp _ (by simp only [oqRunWin]; omega)), rfl⟩
          rw [hprev]
          rcases Nat.lt_or_ge j (oqNpw W.s + 1) with hj' | hj'
          · rw [hat.win (by omega), WV.win, ← runV_win (pd := W.s.pd) (w := W.w) (f := W.f)
              (by unfold oqNpw at hj'; omega)]
            exact hrun' _ (by simp only [oqRunWin]; omega)
          · rw [show oqW W.s A + j = oqFc W.s A by simp only [oqFc, oqIdx]; omega, hat.fc,
              ← runV_fold (pd := W.s.pd) (cd := W.cd) (w := W.w) (f := W.f),
              show oqRunWin W.s j = 4 * W.s.pd + W.s.pd / 6 + 3 by simp only [oqRunWin]; omega]
            exact hrun' _ (by unfold oqNpw; omega)
        · exact hat.sameHalf hrun hQp (half := 0) (by omega) s hs
      · exact hat.sameHalf hrun hQp (half := 1) (by omega) s hs
    · rw [List.mem_singleton.mp hs]; exact hret

/-! ## The walk -/

/-- **A walk's block holds at the honest values**: its link's cells hold the previous run's
pointer and its own, the record its windows' pointer and the query's fold, the pointer the position's windows; the
tie's class is in range, its range check's words read; the memory holds what the class needs
(`TieOk`) and the run's index window; the loads read where `Q` says (`WalkQ`). -/
theorem At.walk_block {ld : Bool} (hat : W.At σ pad A (oqAt A ld) d0 pr prevV)
    (hpd : W.s.pd = 6 * oqNpw W.s) (hsl : W.w.2.2.length = W.s.pd)
    (hq : W.w.1 < 2 ^ (W.s.pd + W.cd)) {query link tie tabs cap flags : V} {lo : ℕ}
    (hlra : LoadHolds rd (σ link) (lo + 1) W.ra) (hbp : LoadHolds rd (σ query) qWins W.bp)
    (hfold : LoadHolds rd (σ query) qFold W.f) (hlprev : LoadHolds rd (σ link) lo W.prev)
    (hwins : ∀ i ≤ oqNpw W.s, LoadHolds rd W.bp i (gen ^ W.win i))
    (htie : σ tie = gen ^ W.tie) (htl : W.tie < W.s.pd + 3) (hp64 : W.s.pd + 3 < 64)
    (ht1 : LoadHolds rd (gen ^ W.tie) 0 W.t1)
    (ht2 : LoadHolds rd (gen ^ (W.s.pd + 2 - W.tie)) 0 W.t2)
    (htabs : σ tabs = W.tabs) (hcap : σ cap = W.cap) (hflags : σ flags = W.flags)
    (hself : LoadHolds rd W.ra (oqRunWin W.s (oqNpw W.s)) W.idx) (hT : TieOk rd W)
    (hQ : WalkQ Q W (σ link) (σ query) lo) :
    BlockOkQ rd σ Q (oqWalkR W.s query link prevV tie tabs cap flags ld lo d0 pr A pad) := by
  have hQ' := hQ
  obtain ⟨q0, q1, q2, qf, q3, -, -, -, -⟩ := hQ'
  have mbp : σ (.n (oqWp W.s A)) = W.bp := hat.bp
  have b0 : σ (.n (oqBd W.s (oqAt A ld))) = word (2 ^ (W.s.pd + 2)) 0 :=
    hat.bdv (k := 0) (by omega)
  have b1 : σ (.n (oqBd W.s (oqAt A ld) + 1)) = gen ^ (W.s.pd + 2 - W.tie) :=
    hat.bdv (k := 1) (by omega)
  have b2 : σ (.n (oqBd W.s (oqAt A ld) + 2)) = W.t1 := hat.bdv (k := 2) (by omega)
  have b3 : σ (.n (oqBd W.s (oqAt A ld) + 3)) = W.t2 := hat.bdv (k := 3) (by omega)
  unfold oqWalkR
  refine blockOkQ_append.mpr ⟨blockOkQ_append.mpr ⟨blockOkQ_append.mpr ⟨blockOkQ_append.mpr
    ⟨blockOkQ_append.mpr ⟨blockOkQ_append.mpr ⟨blockOkQ_append.mpr ⟨blockOkQ_append.mpr
    ⟨blockOkQ_append.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the run's address stored, the windows' pointer, the fold
    exact blockOkQ_cons.mpr ⟨atomOkQ_load (by rw [hat.ra]; exact hlra) q1,
      blockOkQ_cons.mpr ⟨atomOkQ_load (by rw [mbp]; exact hbp) q2,
        blockOkQ_cons.mpr ⟨atomOkQ_load (by rw [hat.fv]; exact hfold) qf, blockOkQ_nil⟩⟩⟩
  · -- the previous run's pointer, when loaded
    cases ld
    · exact blockOkQ_nil
    · exact blockOkQ_cons.mpr ⟨atomOkQ_load (by rw [hat.prevv]; exact hlprev) q0, blockOkQ_nil⟩
  · -- the windows
    refine blockOkQ_map.mpr fun i hi ↦ ?_
    have hi := List.mem_range.mp hi
    exact atomOkQ_load (by rw [mbp, hat.win (by omega)]; exact hwins i (by omega))
      (by rw [mbp]; exact q3 i (by omega))
  · -- the fold copied into the run
    exact blockOkQ_cons.mpr ⟨atomOkQ_of_quiet (by show σ _ = σ _; rw [hat.fc, hat.fv]) rfl,
      blockOkQ_nil⟩
  · -- the siblings' hints
    exact blockOkQ_map.mpr fun l _ ↦ atomOkQ_of_quiet trivial rfl
  · -- the tie's range
    refine blockOkQ_cons.mpr ⟨atomOkQ_of_quiet b0 rfl, blockOkQ_cons.mpr
      ⟨atomOkQ_of_quiet ⟨by rw [htie, b2]; exact ht1, ?_, by rw [b1, b3]; exact ht2⟩ rfl,
        blockOkQ_nil⟩⟩
    rw [b0, htie, b1, ← pow_add, word_two_pow (by omega)]
    congr 1
    omega
  · -- the padding run
    cases pad
    · exact blockOkQ_nil
    · have p : ∀ k < 5, σ (.n (oqBd W.s (oqAt A ld) + 4 + k)) =
          [word 1 0, word 0 0, word 0 0, word 0 0, word 0 0].getD k 0 := fun k hk ↦ by
        rw [Nat.add_assoc, hat.bdv (by simp only [padN]; omega)]
        interval_cases k <;> rfl
      refine blockOkQ_of_quiet rfl fun a ha ↦ ?_
      simp only [↓reduceIte, oqPadT, List.mem_cons, List.not_mem_nil, or_false,
        Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact p 0 (by omega)
      · exact p 1 (by omega)
      · exact p 2 (by omega)
      · exact p 3 (by omega)
      · exact p 4 (by omega)
  · exact blockOkQ_cons.mpr ⟨atomOkQ_of_quiet hat.ho rfl, blockOkQ_nil⟩
  · -- the windows' dispatches
    refine blockOkQ_map.mpr fun i hi ↦ ?_
    have hi := List.mem_range.mp hi
    refine ⟨W.win i, by simpa using win_lt hi, by have := win_lt (W := W) hi; omega, ?_, ?_⟩
    · rw [hat.win (by omega), gen_pow_eq_ofK]
    · rw [List.getD_eq_getElem _ _ (by simpa using win_lt hi), List.getElem_map,
        List.getElem_range]
      exact hat.arm hpd hsl hi
  · -- the tie's constant and dispatch
    refine blockOkQ_cons.mpr ⟨atomOkQ_of_quiet hat.tic rfl, blockOkQ_cons.mpr
      ⟨⟨W.tie, by simpa using htl, by omega, ?_, ?_⟩, blockOkQ_nil⟩⟩
    · rw [htie, gen_pow_eq_ofK]
    · rw [List.getD_eq_getElem _ _ (by simpa using htl), List.getElem_map, List.getElem_range]
      exact hat.tieArm hpd htabs hcap hflags hq hself hT hQ

end WV

/-! ## The walk's entries -/

/-- **A walk's block pops its siblings' cells**, an entry a level. -/
theorem oqWalkR_pops (rd : Reader) (σ : Val) (s : Oq) (query link prev tie tabs cap flags : V)
    (ld : Bool) (lo d0 pr A : ℕ) (pad : Bool) :
    blockPops rd σ (oqWalkR s query link prev tie tabs cap flags ld lo d0 pr A pad) =
      (List.range s.pd).map fun l ↦
        ("merkle_children", [σ (.n (oqSib A l)), σ (.n (oqSib A l + 1))]) := by
  have hpad : blockPops rd σ (if pad then oqPadT (oqBd s (oqAt A ld) + 4) else []) = [] := by
    cases pad <;> rfl
  have hld : blockPops rd σ (if ld then [Stmt.atom (.load prev link lo)] else []) = [] := by
    cases ld <;> rfl
  have hw : blockPops rd σ ((List.range (oqNpw s + 1)).map fun i ↦
      Stmt.atom (.load (.n (oqW s A + i)) (.n (oqWp s A)) i)) = [] :=
    blockPops_nil_of fun x hx ↦ by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; rfl
  have hm : blockPops rd σ ((List.range (oqNpw s)).map fun i ↦
      Stmt.match_ (.n (oqW s A + i))
        ((List.range 64).map (oqArmT s A (oqAt A ld) pad d0 pr i))) = [] :=
    blockPops_nil_of fun x hx ↦ by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; rfl
  have hh : blockPops rd σ ((List.range s.pd).map fun l ↦ Stmt.atom (.hint (.witness
      "merkle_children" (.stack [.n (oqSib A l), .n (oqSib A l + 1)])))) =
      (List.range s.pd).map fun l ↦
        ("merkle_children", [σ (.n (oqSib A l)), σ (.n (oqSib A l + 1))]) := by
    rw [blockPops, List.flatMap_map]
    induction List.range s.pd with
    | nil => rfl
    | cons l ls ih => rw [List.flatMap_cons, ih]; rfl
  unfold oqWalkR
  simp only [blockPops_append, hpad, hld, hw, hm, hh]
  simp [blockPops, stmtPops, Atom.pops]

end
end LeanVM.Guest.B1
