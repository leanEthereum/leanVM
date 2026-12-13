/-
  LeanVM.Guest.B1.Opening.QueriesPlaced1

  An opened position of `opening_queries` at the honest data: what the memory holds of it, where
  its loads read, and its slot's and its walk's statements.
-/

module

public import LeanVM.Guest.B1.Opening.WalkComplete
public import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Opening.QueriesHonest
import LeanVM.Guest.B1.Opening.QueriesComplete2
import LeanVM.Guest.B1.Opening.QueriesComplete1
import LeanVM.Guest.B1.Opening.WalkPath
import LeanVM.Guest.B1.Bits.QueryWindowsHonest
import LeanVM.Guest.B1.Opening.FoldAlg
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# An opened position, at the honest data

* `InR R p off`: the word `p·g^off` lies in the region `R`;
* `PosOk`: what the memory holds of an opened position and where: its record (position, windows,
  mark, fold), its link's two cells (the previous run's pointer, its own), its run, what its tie
  reads (`CapPinned`, the previous path's run, the split tables);
* `posWV`: its honest walk, the range checks' words read off the memory; `slotV`: its slot's
  values but the mark's;
* `oqSlot_block`, `oqSlotG_block`, `oqSlotZ_block`: the slot's statements hold, its mark a value,
  that value times `g`, or `0`; `PosOk.walk`: the walk's run's address and block hold, loading
  from the region and the frame's own run;
* `oqGuard_block`: a loop's guard at its honest values;
* `QD.foldVal_eq`: the guest's fold of a deeper row is the specification's.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Regions -/

/-- The word at `p·g^off` lies in the region `R`. -/
def InR (R : ℕ → Prop) (p : E) (off : ℕ) : Prop :=
  ∃ i, p.limb 0 * Parameters.addressOfIndex off = Parameters.addressOfIndex i ∧ R i

theorem InR.mono {R R' : ℕ → Prop} {p : E} {off : ℕ} (h : InR R p off) (hR : ∀ i, R i → R' i) :
    InR R' p off :=
  let ⟨i, e, hi⟩ := h; ⟨i, e, hR i hi⟩

theorem inR_ofK {R : ℕ → Prop} {b off : ℕ} (h : R (b + off)) :
    InR R (ofK (Parameters.addressOfIndex b)) off := ⟨_, Main.addr_ofK b off, h⟩

/-- A pointer shifted by `g^j` reads `j` words further. -/
theorem inR_mul_gen {R : ℕ → Prop} {p : E} {j off : ℕ} (h : InR R p (j + off)) :
    InR R (p * gen ^ j) off := by
  obtain ⟨i, e, hi⟩ := h
  have e2 : Parameters.addressOfIndex j * Parameters.addressOfIndex off =
      Parameters.addressOfIndex (j + off) := by
    simp only [Parameters.addressOfIndex, pow_add]
  refine ⟨i, ?_, hi⟩
  rw [gen_pow_eq_ofK, B1.limb0_mul_ofK, mul_assoc, e2]
  exact e

/-! ## The range checks' words -/

/-- The word the memory holds at `g^a`, or `0`. -/
noncomputable def rdw (rd : Reader) (a : ℕ) : E := (rd (Parameters.addressOfIndex a)).getD 0

theorem loadHolds_rdw {κ : ℕ} {rd : Reader} (hl : LowDef κ rd) {a : ℕ} (ha : a < 2 ^ κ) :
    LoadHolds rd (gen ^ a) 0 (rdw rd a) := by
  rw [gen_pow_eq_ofK]; exact loadHolds_low hl ha

/-! ## An opened position -/

/-- **What the memory holds of an opened position**, the path `w` after the path `pw`, tied by the
class `tie`, and where (the region `R`): its record at `queries` (`slot`), marked `mk`, its windows
at `bp`, its link's cells (`link[lo]` the previous run's pointer `prev`, `link[lo + 1]` its own
`ra`), its run at `ra`; the first path's cap leaf and flag, or the previous path's run; the split
tables. -/
structure PosOk (rd : Reader) (R : ℕ → Prop) (s : Oq) (cd n : ℕ) (queries tabs cap flags link : E)
    (lo : ℕ) (rounds : List FoldRound) (slot tie : ℕ) (mk : E) (w pw : QW) (ra prev bp : E) :
    Prop where
  slot_lt : slot < n
  q_lt : w.1 < 2 ^ (s.pd + cd)
  sibs_len : w.2.2.length = s.pd
  pos : LoadHolds rd queries slot (eOfNat w.1)
  wptr : LoadHolds rd queries (qWins + slot) bp
  wins : ∀ i ≤ oqNpw s, LoadHolds rd bp i (gen ^ qwVal (s.pd + cd) cd w.1 i)
  mark : LoadHolds rd queries (qMark + slot) mk
  fold : LoadHolds rd queries (qFold + slot) (qwFold s.base rounds w)
  lprev : LoadHolds rd link lo prev
  lra : LoadHolds rd link (lo + 1) ra
  run : RunAt rd ra s.pd cd w (qwFold s.base rounds w)
  tied : (tie = 0 ∧ prev = 0 ∧ CapPinned rd s.pd cap flags w) ∨
    (tie = 1 ∧ pw.1 / 2 ^ s.pd < w.1 / 2 ^ s.pd ∧ CapPinned rd s.pd cap flags w ∧
      RunAt rd prev s.pd cd pw (qwFold s.base rounds pw) ∧ pw.1 < 2 ^ (s.pd + cd)) ∨
    (∃ t < s.pd, tie = 2 + t ∧ RunAt rd prev s.pd cd pw (qwFold s.base rounds pw) ∧
      TiedAt s.pd t pw w ∧ pw.1 < 2 ^ (s.pd + cd)) ∨
    (tie = s.pd + 2 ∧ pw = w ∧ RunAt rd prev s.pd cd w (qwFold s.base rounds w))
  split : SplitTabs rd tabs
  rq : ∀ off, off = slot ∨ off = qWins + slot ∨ off = qMark + slot ∨ off = qFold + slot →
    InR R queries off
  rw : ∀ i ≤ oqNpw s, InR R bp i
  rl : InR R link lo ∧ InR R link (lo + 1)
  rc : tie < 2 → InR R flags (w.1 / 2 ^ s.pd) ∧ InR R cap (2 * (w.1 / 2 ^ s.pd)) ∧
    InR R cap (2 * (w.1 / 2 ^ s.pd) + 1)
  rp : 1 ≤ tie → ∀ off < 4 * s.pd + oqNpw s + 4, InR R prev off
  rt : ∀ e < 2 * splitTabLen, InR R tabs (splitTab + e)

/-- **A position's honest walk**, its fold the row's, the range checks' words read off the
memory. -/
noncomputable def posWV (rd : Reader) (s : Oq) (cd : ℕ) (rounds : List FoldRound) (tabs cap flags : E)
    (tie : ℕ) (w pw : QW) (ra prev bp : E) : WV :=
  ⟨s, cd, w, pw, tie, qwFold s.base rounds w, ra, bp, prev, tabs, cap, flags, rdw rd tie,
    rdw rd (s.pd + 2 - tie), rdw rd (pw.1 / 2 ^ s.pd), rdw rd (w.1 / 2 ^ s.pd - 1 - pw.1 / 2 ^ s.pd)⟩

/-- **A slot's values but its mark's**: `g^slot`, `g^tie`, the range check's `g^(n - 1 - slot)`
and the two words it reads, the record's pointer. -/
noncomputable def slotV (rd : Reader) (queries : E) (n slot tie : ℕ) : List E :=
  [gen ^ slot, gen ^ tie, gen ^ (n - 1 - slot), rdw rd slot, rdw rd (n - 1 - slot),
    queries * gen ^ slot]

theorem slotV_length (rd : Reader) (queries : E) (n slot tie : ℕ) :
    (slotV rd queries n slot tie).length = 6 := rfl

variable {rd : Reader} {σ : Val} {Q : E → ℕ → Prop}

/-- **A slot's statements but its mark's hold at its values.** -/
theorem oqSlotA_block {κ : ℕ} (hl : LowDef κ rd) {n : ℕ} (hn : n ≤ 2 ^ κ) {slot tie : ℕ}
    (hslot : slot < n) {queries : E} {queriesV nLastV : V} (hqv : σ queriesV = queries)
    (hnl : σ nLastV = gen ^ (n - 1)) {k : ℕ}
    (hk : ∀ c < 6, σ (.n (k + c)) = (slotV rd queries n slot tie).getD c 0) :
    BlockOkQ rd σ Q (oqSlotA queriesV nLastV k) := by
  have k0 : σ (.n k) = gen ^ slot := hk 0 (by omega)
  have k2 : σ (.n (k + 2)) = gen ^ (n - 1 - slot) := hk 2 (by omega)
  have k3 : σ (.n (k + 3)) = rdw rd slot := hk 3 (by omega)
  have k4 : σ (.n (k + 4)) = rdw rd (n - 1 - slot) := hk 4 (by omega)
  have k5 : σ (.n (k + 5)) = queries * gen ^ slot := hk 5 (by omega)
  unfold oqSlotA
  refine blockOkQ_cons.mpr ⟨atomOkQ_of_quiet trivial rfl, blockOkQ_cons.mpr
    ⟨atomOkQ_of_quiet ⟨?_, ?_, ?_⟩ rfl, blockOkQ_cons.mpr ⟨atomOkQ_of_quiet ?_ rfl,
      blockOkQ_nil⟩⟩⟩
  · rw [k0, k3]; exact loadHolds_rdw hl (by omega)
  · rw [hnl, k0, k2, ← pow_add]
    congr 1
    omega
  · rw [k2, k4]; exact loadHolds_rdw hl (by omega)
  · show σ _ = σ _ * σ _
    rw [k5, hqv, k0]

/-- **A slot's statements hold at its values**, its mark `σ markV` the record's. -/
theorem oqSlot_block {κ : ℕ} (hl : LowDef κ rd) {n : ℕ} (hn : n ≤ 2 ^ κ) {slot tie : ℕ}
    (hslot : slot < n) {queries mk : E} (hmark : LoadHolds rd queries (qMark + slot) mk)
    (hQ : Q (queries * gen ^ slot) qMark) {queriesV nLastV markV : V} (hqv : σ queriesV = queries)
    (hnl : σ nLastV = gen ^ (n - 1)) (hmv : σ markV = mk) {k : ℕ}
    (hk : ∀ c < 6, σ (.n (k + c)) = (slotV rd queries n slot tie).getD c 0) :
    BlockOkQ rd σ Q (oqSlotT queriesV nLastV markV k) := by
  have k5 : σ (.n (k + 5)) = queries * gen ^ slot := hk 5 (by omega)
  refine blockOkQ_append.mpr ⟨oqSlotA_block hl hn hslot hqv hnl hk, blockOkQ_cons.mpr
    ⟨atomOkQ_load ?_ (by rw [k5]; exact hQ), blockOkQ_nil⟩⟩
  rw [k5, hmv, loadHolds_mul_gen_pow, Nat.add_comm]
  exact hmark

/-- **A slot marked `σ markV · g` holds at its values**, `g` at `k + 6`, the mark at `k + 7`. -/
theorem oqSlotG_block {κ : ℕ} (hl : LowDef κ rd) {n : ℕ} (hn : n ≤ 2 ^ κ) {slot tie : ℕ}
    (hslot : slot < n) {queries mk : E} (hmark : LoadHolds rd queries (qMark + slot) (mk * gen))
    (hQ : Q (queries * gen ^ slot) qMark) {queriesV nLastV markV : V} (hqv : σ queriesV = queries)
    (hnl : σ nLastV = gen ^ (n - 1)) (hmv : σ markV = mk) {k : ℕ}
    (hk : ∀ c < 6, σ (.n (k + c)) = (slotV rd queries n slot tie).getD c 0)
    (h6 : σ (.n (k + 6)) = word 2 0) (h7 : σ (.n (k + 7)) = mk * gen) :
    BlockOkQ rd σ Q (oqSlotGT queriesV nLastV markV k) := by
  have k5 : σ (.n (k + 5)) = queries * gen ^ slot := hk 5 (by omega)
  refine blockOkQ_append.mpr ⟨oqSlotA_block hl hn hslot hqv hnl hk, blockOkQ_cons.mpr
    ⟨atomOkQ_of_quiet h6 rfl, blockOkQ_cons.mpr ⟨atomOkQ_of_quiet ?_ rfl, blockOkQ_cons.mpr
      ⟨atomOkQ_load ?_ (by rw [k5]; exact hQ), blockOkQ_nil⟩⟩⟩⟩
  · show σ _ = σ _ * σ _
    rw [h7, hmv, h6, word_gen]
  · rw [k5, h7, loadHolds_mul_gen_pow, Nat.add_comm]
    exact hmark

/-- **A slot marked `0` holds at its values**, `0` at `k + 6`. -/
theorem oqSlotZ_block {κ : ℕ} (hl : LowDef κ rd) {n : ℕ} (hn : n ≤ 2 ^ κ) {slot tie : ℕ}
    (hslot : slot < n) {queries : E} (hmark : LoadHolds rd queries (qMark + slot) 0)
    (hQ : Q (queries * gen ^ slot) qMark) {queriesV nLastV : V} (hqv : σ queriesV = queries)
    (hnl : σ nLastV = gen ^ (n - 1)) {k : ℕ}
    (hk : ∀ c < 6, σ (.n (k + c)) = (slotV rd queries n slot tie).getD c 0)
    (h6 : σ (.n (k + 6)) = word 0 0) :
    BlockOkQ rd σ Q (oqSlotZT queriesV nLastV k) := by
  have k5 : σ (.n (k + 5)) = queries * gen ^ slot := hk 5 (by omega)
  refine blockOkQ_append.mpr ⟨oqSlotA_block hl hn hslot hqv hnl hk, blockOkQ_cons.mpr
    ⟨atomOkQ_of_quiet h6 rfl, blockOkQ_cons.mpr
      ⟨atomOkQ_load ?_ (by rw [k5]; exact hQ), blockOkQ_nil⟩⟩⟩
  rw [k5, h6, word_zero, loadHolds_mul_gen_pow, Nat.add_comm]
  exact hmark

/-- A slot pops `g^slot` and `g^tie`, one `merkle_slots` entry, whatever its mark. -/
theorem oqSlot_pops (queriesV nLastV markV : V) (k : ℕ) :
    blockPops rd σ (oqSlotT queriesV nLastV markV k) =
      [("merkle_slots", [σ (.n k), σ (.n (k + 1))])] :=
  rfl

theorem oqSlotG_pops (queriesV nLastV markV : V) (k : ℕ) :
    blockPops rd σ (oqSlotGT queriesV nLastV markV k) =
      [("merkle_slots", [σ (.n k), σ (.n (k + 1))])] :=
  rfl

theorem oqSlotZ_pops (queriesV nLastV : V) (k : ℕ) :
    blockPops rd σ (oqSlotZT queriesV nLastV k) = [("merkle_slots", [σ (.n k), σ (.n (k + 1))])] :=
  rfl

/-! ## The walk -/

section Walk

variable {R : ℕ → Prop} {s : Oq} {cd n : ℕ} {queries tabs cap flags link : E} {lo : ℕ}
  {rounds : List FoldRound} {slot tie : ℕ} {mk : E} {w pw : QW} {ra prev bp : E}

theorem PosOk.tie_lt (H : PosOk rd R s cd n queries tabs cap flags link lo rounds slot tie mk w pw
    ra prev bp) : tie < s.pd + 3 := by
  rcases H.tied with ⟨h, -⟩ | ⟨h, -⟩ | ⟨t, ht, h, -⟩ | ⟨h, -⟩ <;> omega

/-- The cap leaf of a position below `2^(pd + cd)`, `cd ≤ 8`, is below `2^8`. -/
theorem capLeaf_lt {pd cd q : ℕ} (hcd : cd ≤ 8) (hq : q < 2 ^ (pd + cd)) : q / 2 ^ pd < 2 ^ 8 := by
  have : q / 2 ^ pd < 2 ^ cd := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← pow_add]; exact hq
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hcd)

/-- A run's cap leaf's index window. -/
theorem RunAt.idx {p f : E} {pd cd : ℕ} {w : QW} (h : RunAt rd p pd cd w f)
    (hq : w.1 < 2 ^ (pd + cd)) : LoadHolds rd p (4 * pd + 2 + pd / 6) (gen ^ (w.1 / 2 ^ pd)) := by
  have := h (4 * pd + 2 + pd / 6) (by omega)
  rw [runV_win le_rfl, ← qwNp_add pd cd, qwVal_cap (by omega) hq, Nat.add_sub_cancel] at this
  rwa [qwNp_add] at this

/-- **The tie's class has what it needs.** -/
theorem PosOk.tieOk (H : PosOk rd R s cd n queries tabs cap flags link lo rounds slot tie mk w pw
    ra prev bp) {κ : ℕ} (hl : LowDef κ rd) (hκ : 8 ≤ κ) (hcd : cd ≤ 8) :
    WV.TieOk rd (posWV rd s cd rounds tabs cap flags tie w pw ra prev bp) := by
  have h8 : (2 : ℕ) ^ 8 ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ
  have hP := capLeaf_lt hcd H.q_lt
  rcases H.tied with ⟨h0, hp, hc⟩ | ⟨h1, hlt, hc, hrun, hpq⟩ | ⟨t, ht, h2, hrun, htd, hpq⟩ |
    ⟨h3, hpw, hrun⟩
  · exact Or.inl ⟨h0, hp, hc⟩
  · exact Or.inr (Or.inl ⟨h1, hlt, hc, hrun.idx hpq,
      loadHolds_rdw hl (lt_of_lt_of_le (capLeaf_lt hcd hpq) h8),
      loadHolds_rdw hl (lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
        (lt_of_lt_of_le hP h8))⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, h2, ⟨_, hrun⟩, htd, H.split, hpq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h3, hpw, hrun⟩))

/-- **Where the walk loads**: in the region and the frame's own run. -/
theorem PosOk.walkQ (H : PosOk rd R s cd n queries tabs cap flags link lo rounds slot tie mk w pw
    ra prev bp) (Own : ℕ → Prop) (hown : ∀ off < 4 * s.pd + oqNpw s + 4, InR Own ra off) :
    WV.WalkQ (InR fun i ↦ R i ∨ Own i) (posWV rd s cd rounds tabs cap flags tie w pw ra prev bp)
      link
      (queries * gen ^ slot) lo := by
  have inl : ∀ {p : E} {off : ℕ}, InR R p off → InR (fun i ↦ R i ∨ Own i) p off :=
    fun h ↦ h.mono fun _ ↦ Or.inl
  refine ⟨inl H.rl.1, inl H.rl.2, inl (inR_mul_gen ?_), inl (inR_mul_gen ?_),
    fun i hi ↦ inl (H.rw i hi),
    (hown _ (by show 4 * s.pd + 2 + oqNpw s < 4 * s.pd + oqNpw s + 4; omega)).mono
      fun _ ↦ Or.inr, fun ht ↦ ?_,
    fun ht off ho ↦ inl (H.rp ht off ho), fun _ m hm b hb ↦ ⟨inl (inR_mul_gen ?_),
      inl (inR_mul_gen ?_)⟩⟩
  · rw [Nat.add_comm]; exact H.rq _ (Or.inr (Or.inl rfl))
  · rw [Nat.add_comm]; exact H.rq _ (Or.inr (Or.inr (Or.inr rfl)))
  · obtain ⟨rf, rc0, rc1⟩ := H.rc ht
    refine ⟨inl (inR_mul_gen ?_), inl (inR_mul_gen (inR_mul_gen ?_)),
      inl (inR_mul_gen (inR_mul_gen ?_))⟩
    · exact rf
    · rw [show (posWV rd s cd rounds tabs cap flags tie w pw ra prev bp).P +
        ((posWV rd s cd rounds tabs cap flags tie w pw ra prev bp).P + 0) = 2 * (w.1 / 2 ^ s.pd) by
        simp only [WV.P, posWV]; omega]
      exact rc0
    · rw [show (posWV rd s cd rounds tabs cap flags tie w pw ra prev bp).P +
        ((posWV rd s cd rounds tabs cap flags tie w pw ra prev bp).P + 1) = 2 * (w.1 / 2 ^ s.pd) + 1 by
        simp only [WV.P, posWV]; omega]
      exact rc1
  · rw [show m + (splitTab + 64 * b) = splitTab + (64 * b + m) by omega]
    exact H.rt _ (by simp only [splitTabLen]; omega)
  · rw [show m + (splitTab + splitTabLen + 64 * b) = splitTab + (splitTabLen + 64 * b + m) by omega]
    exact H.rt _ (by simp only [splitTabLen]; omega)

/-- **A position's walk holds**: its run's address and its block, loading from the region and the
frame's own run. -/
theorem PosOk.walk (H : PosOk rd R s cd n queries tabs cap flags link lo rounds slot tie mk w pw
    ra prev bp) {κ : ℕ} (hl : LowDef κ rd) (hκ : 8 ≤ κ) (hcd : cd ≤ 8) (hpd : s.pd = 6 * oqNpw s)
    (hpd24 : s.pd ≤ 24) (Own : ℕ → Prop) (hown : ∀ off < 4 * s.pd + oqNpw s + 4, InR Own ra off)
    {pad ld : Bool} {A d0 pr : ℕ} {prevV : V}
    (hat : (posWV rd s cd rounds tabs cap flags tie w pw ra prev bp).At σ pad A (oqAt A ld) d0 pr
      prevV)
    {queryV linkV tieV tabsV capV flagsV : V} (hqv : σ queryV = queries * gen ^ slot)
    (hlv : σ linkV = link) (htv : σ tieV = gen ^ tie) (htabs : σ tabsV = tabs)
    (hcap : σ capV = cap) (hflags : σ flagsV = flags) :
    (Atom.frameAddr (.n A) (oqRun s A d0)).Holds rd σ ∧
      BlockOkQ rd σ (InR fun i ↦ R i ∨ Own i)
        (oqWalkR s queryV linkV prevV tieV tabsV capV flagsV ld lo d0 pr A pad) := by
  have h8 : (2 : ℕ) ^ 8 ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ
  have htl := H.tie_lt
  refine ⟨hat.addr_holds H.run, hat.walk_block hpd H.sibs_len H.q_lt ?_ ?_ ?_ ?_ H.wins htv htl
    (by show s.pd + 3 < 64; omega) (loadHolds_rdw hl (by show tie < 2 ^ κ; omega))
    (loadHolds_rdw hl (by show s.pd + 2 - tie < 2 ^ κ; omega)) htabs hcap hflags ?_
    (H.tieOk hl hκ hcd) ?_⟩
  · rw [hlv]; exact H.lra
  · rw [hqv, loadHolds_mul_gen_pow, Nat.add_comm]; exact H.wptr
  · rw [hqv, loadHolds_mul_gen_pow, Nat.add_comm]; exact H.fold
  · rw [hlv]; exact H.lprev
  · have := H.run.idx H.q_lt
    rwa [show 4 * s.pd + 2 + s.pd / 6 = oqRunWin s (oqNpw s) from rfl] at this
  · rw [hlv, hqv]; exact H.walkQ Own hown

end Walk

/-! ## The guard -/

/-- A loop's guard values: `2`, `x·2`, `x·2 + N`, `2`, `x·2`. -/
def oqGuardV (x N : E) : List E := [word 2 0, x * word 2 0, x * word 2 0 + N, word 2 0, x * word 2 0]

/-- **A loop's guard at its honest values.** -/
theorem oqGuard_block {g : ℕ} {x N : E} (h0 : σ (.n oqX) = x) (h1 : σ (.n oqN) = N)
    (hg : ∀ o < 5, σ (.n (g + o)) = (oqGuardV x N).getD o 0) :
    BlockOkQ rd σ Q (oqGuardA g) ∧ σ (.n (g + 2)) = x * gen + N ∧ σ (.n (g + 4)) = x * gen := by
  have g0 : σ (.n g) = word 2 0 := hg 0 (by omega)
  have g1 : σ (.n (g + 1)) = x * word 2 0 := hg 1 (by omega)
  have g2 : σ (.n (g + 2)) = x * word 2 0 + N := hg 2 (by omega)
  have g3 : σ (.n (g + 3)) = word 2 0 := hg 3 (by omega)
  have g4 : σ (.n (g + 4)) = x * word 2 0 := hg 4 (by omega)
  refine ⟨blockOkQ_of_quiet rfl fun a ha ↦ ?_, by rw [g2, word_gen], by rw [g4, word_gen]⟩
  simp only [oqGuardA, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact g0
  · show σ (.n (g + 1)) = σ (.n oqX) * σ (.n g)
    rw [g1, h0, g0]
  · show σ (.n (g + 2)) = σ (.n (g + 1)) + σ (.n oqN)
    rw [g2, g1, h1]
  · exact g3
  · show σ (.n (g + 4)) = σ (.n oqX) * σ (.n (g + 3))
    rw [g4, h0, g3]

/-! ## A deeper row's fold -/

theorem getD_extRow : ∀ (l : List K) (i : ℕ), 2 * i + 1 < l.length →
    (extRow l).getD i 0 = E.ofLimbs (l.getD (2 * i) 0) (l.getD (2 * i + 1) 0)
  | c0 :: c1 :: rest, 0, _ => by simp [extRow]
  | c0 :: c1 :: rest, i + 1, h => by
    rw [extRow, List.getD_cons_succ, getD_extRow rest i (by simp at h; omega)]
    simp only [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, List.getD_cons_succ]
  | [_], _, h => by simp at h
  | [], _, h => by simp at h

theorem length_extRow' : ∀ l : List K, (extRow l).length = l.length / 2
  | _ :: _ :: rest => by simp only [extRow, List.length_cons, length_extRow' rest]; omega
  | [_] => by simp [extRow]
  | [] => rfl

namespace QD

variable (d : QD)

/-- **The guest's fold of the honest values is the specification's.** -/
theorem foldVal_eq (hs : d.s.RowShape) (hb : d.s.base ≠ 1)
    (hrow : d.row.length = rowLen d.s.base d.s.folds) (hrl : d.rounds.length = d.s.folds) :
    d.foldVal = foldRow (lanesOf d.s.base d.row) (K.ofBits d.q) d.rounds := by
  have hf1 : 1 ≤ d.s.folds := by rcases hs with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hI : d.s.I = 2 ^ d.s.folds := rfl
  have h2 : 2 ^ d.s.folds = 2 * 2 ^ (d.s.folds - 1) := by rw [← pow_succ']; congr 1; omega
  rw [foldRow_eq, foldVal]
  refine guestFold_value hrl hf1 ?_ (acc := d.acc) (ts := d.t) (fun j _ ↦ rfl) (fun m hm ↦ ?_)
    (fun j _ m _ ↦ rfl)
  · unfold lanesOf; unfold rowLen at hrow
    simp only [hb, ↓reduceIte] at hrow ⊢
    rw [length_extRow', hrow]; omega
  · unfold acc lane0 lanesOf cell
    unfold rowLen at hrow
    simp only [hb, ↓reduceIte] at hrow ⊢
    rw [getD_extRow _ _ (by omega), getD_extRow _ _ (by omega)]

/-- The padding run a row emits. -/
theorem pad_of_emit {σ : Val} (he : d.emit = true) (hv : d.Hv σ) :
    σ (.n d.prV) = word 1 0 ∧ ∀ i < 4, σ (.n (d.prV + 1 + i)) = word 0 0 := by
  have hk1 := d.k1_eq
  have hkL := d.kL_eq
  have hc := d.ch_eq
  have hcv := d.ch_le_v
  have hpl : d.padVals.length = 5 := by rw [padVals_length, he]; rfl
  have hpr : d.prV = d.k1 := by simp only [prV, oqPr, he, ↓reduceIte]; rfl
  refine ⟨?_, fun i hi => ?_⟩
  · have := d.hv_of hv (i := d.k1 + 0) (by omega) (by omega)
    rw [val_pad d he (by omega)] at this
    simpa only [hpr, Nat.add_zero, List.getD_cons_zero] using this
  · have := d.hv_of hv (i := d.k1 + (i + 1)) (by omega) (by omega)
    rw [val_pad d he (by omega)] at this
    rw [hpr, show d.k1 + 1 + i = d.k1 + (i + 1) by omega, this]
    interval_cases i <;> rfl

theorem rowLen_eq (hs : d.s.RowShape) : rowLen d.s.base d.s.folds = 2 * d.s.ncells := by
  rcases shape_nums hs with ⟨hb, hI, hn, -⟩ | ⟨hb, hI, hn, -⟩ <;>
    simp [rowLen, hb, ← hI, Oq.I, hn]

end QD

end
end LeanVM.Guest.B1
