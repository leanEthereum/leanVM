/-
  LeanVM.Guest.B1.Main.World

  `main`'s run as the coverage table's writers: the segments of the marks, the running counts as
  their bases, the writers in their regions, and the bijection.
-/

module

public import LeanVM.Guest.B1.Main.Kids
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Linarith

/-!
# `main`'s coverage table, filled

From `MainFacts` and the children's records (`KidOk`): the segments (`segsOf`), the running
counts `written[c] = g^(a c)` (`written_eq`), the writers' slots (`slOf`: the raw checks'
chosen, `raw_slots`; a child's entries' its records'), the writers in their regions (`writers`).
The table's three regions are the leanXMSS slots, then the leanSPHINCS slots, then the leanPCS
slots (`LXS`, `LSS`, `LPS`): `sp_cover` and `pc_cover` are `cover` past the regions before
(`spcov_eq`, `pccov_eq`), and an entry of a child's list holds its writer's mark in its region
(`kidList_w`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

/-- The segments of `main`'s marks. -/
noncomputable def segsOf (σ : Val) (K : ℕ → KidRec) : Segs :=
  ⟨lg σ 2, lg σ 5, lg σ 8, lg σ 9, fun c => (K c).ex, fun c => (K c).es, fun c => (K c).ep,
    fun c => (K c).mx, fun c => (K c).ms, fun c => (K c).mp⟩

variable {rd : Reader} {σ : Val} {K : ℕ → KidRec}

theorem segsOf_RX : (segsOf σ K).RX = lg σ 2 := rfl
theorem segsOf_RS : (segsOf σ K).RS = lg σ 5 := rfl
theorem segsOf_RP : (segsOf σ K).RP = lg σ 8 := rfl
theorem segsOf_raws : (segsOf σ K).raws = lg σ 2 + lg σ 5 + lg σ 8 := rfl
theorem segsOf_NC : (segsOf σ K).NC = lg σ 9 := rfl
theorem segsOf_ex (c : ℕ) : (segsOf σ K).ex c = (K c).ex := rfl
theorem segsOf_es (c : ℕ) : (segsOf σ K).es c = (K c).es := rfl
theorem segsOf_ep (c : ℕ) : (segsOf σ K).ep c = (K c).ep := rfl
theorem segsOf_mx (c : ℕ) : (segsOf σ K).mx c = (K c).mx := rfl
theorem segsOf_ms (c : ℕ) : (segsOf σ K).ms c = (K c).ms := rfl
theorem segsOf_mp (c : ℕ) : (segsOf σ K).mp c = (K c).mp := rfl

/-- The region sizes: leanXMSS slots, leanSPHINCS slots, leanPCS slots. -/
noncomputable abbrev LXS (σ : Val) : ℕ := lg σ 0 + lg σ 1
noncomputable abbrev LSS (σ : Val) : ℕ := lg σ 3 + lg σ 4
noncomputable abbrev LPS (σ : Val) : ℕ := lg σ 6 + lg σ 7

/-- The region sizes, in the counts. -/
theorem regions_eq (σ : Val) :
    LXS σ = lg σ 0 + lg σ 1 ∧ LSS σ = lg σ 3 + lg σ 4 ∧ LPS σ = lg σ 6 + lg σ 7 :=
  ⟨rfl, rfl, rfl⟩

/-- The table's size is below `2^32`. -/
theorem total_lt (MF : MainFacts C rd σ) : LXS σ + LSS σ + LPS σ < 2 ^ 32 := MF.total.2

theorem a_le (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) :
    ∀ c ≤ lg σ 9, (segsOf σ K).a c ≤ 2 ^ 34 + c * 2 ^ 34 := by
  intro c
  induction c with
  | zero =>
    intro _
    have h2 := (MF.counts 2 (by simp)).2
    have h5 := (MF.counts 5 (by simp)).2
    have h8 := (MF.counts 8 (by simp)).2
    rw [Segs.a.eq_1, segsOf_raws]
    omega
  | succ c ih =>
    intro hc
    have := ih (by omega)
    obtain ⟨b1, b2, b3⟩ := (hK c (by omega)).bounds
    rw [Segs.a.eq_2, segsOf_ex, segsOf_es, segsOf_ep]
    nlinarith

/-- **The running counts**: `written[c] = g^(a c)`. -/
theorem written_eq (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) :
    ∀ c ≤ lg σ 9, LoadHolds rd (σ (.n (val% «main» "written"))) c (gen ^ (segsOf σ K).a c) := by
  intro c
  induction c with
  | zero => intro _; rw [Segs.a.eq_1, segsOf_raws]; exact MF.written0
  | succ c ih =>
    intro hc
    have hk := hK c (by omega)
    have hb := loadHolds_unique hk.base (ih (by omega))
    have := hk.next
    rw [hb, ← pow_add, ← pow_add, ← pow_add] at this
    rw [Segs.a.eq_2, segsOf_ex, segsOf_es, segsOf_ep]
    exact this

/-- **The last running count is the coverage table's size.** -/
theorem a_total (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) :
    (segsOf σ K).a (lg σ 9) = LXS σ + LSS σ + LPS σ := by
  have hT := total_lt MF
  have h2 := MF.writtenN
  rw [MF.total.1] at h2
  have := loadHolds_unique (written_eq MF hK (lg σ 9) le_rfl) h2
  have hb := a_le MF hK (lg σ 9) le_rfl
  have hk9 := MF.kids.2
  have hb' : (segsOf σ K).a (lg σ 9) < 2 ^ 64 - 1 := by
    have : lg σ 9 * 2 ^ 34 ≤ 32 * 2 ^ 34 := Nat.mul_le_mul_right _ hk9
    omega
  exact gen_pow_inj hb' (by omega) this

/-- **Every running count is below `2^32`**: at most the last. -/
theorem a_lt (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {c : ℕ}
    (hc : c ≤ lg σ 9) : (segsOf σ K).a c < 2 ^ 32 := by
  have h := (segsOf σ K).a_mono hc
  rw [a_total MF hK] at h
  have hT := total_lt MF
  omega

/-- `SlotBelow` against a known power: the slot is below. -/
theorem slotBelow_lt {b : E} {e M : ℕ} (hM : M < 2 ^ 34) (hb : b = gen ^ M) (h : SlotBelow b e) :
    e < M := by
  obtain ⟨L, hL, hbL, he⟩ := h
  have := gen_pow_inj' (by omega) (by omega) (hb.symm.trans hbL)
  omega

/-! ## The regions -/

/-- The leanSPHINCS region starts `LXS` slots into the table. -/
theorem spcov_eq (MF : MainFacts C rd σ) :
    σ (.n (val% «main» "sp_cover")) = σ (.n (val% «main» "cover")) * gen ^ LXS σ := by
  rw [MF.spcov, MF.lxs]

/-- The leanPCS region starts `LXS + LSS` slots into the table. -/
theorem pccov_eq (MF : MainFacts C rd σ) :
    σ (.n (val% «main» "pc_cover")) = σ (.n (val% «main» "cover")) * gen ^ (LXS σ + LSS σ) := by
  rw [MF.pccov, spcov_eq MF, MF.lss, mul_assoc, ← pow_add]

/-- **The raw checks' slots**: one slot of its region per raw signature or raw leanPCS statement,
holding its mark. -/
theorem raw_slots (MF : MainFacts C rd σ) :
    ∃ rx rs rp : ℕ → ℕ,
      (∀ i < lg σ 2, rx i < LXS σ ∧ LoadHolds rd (σ (.n (val% «main» "cover"))) (rx i) (gen ^ i)) ∧
      (∀ j < lg σ 5, rs j < LSS σ ∧
        LoadHolds rd (σ (.n (val% «main» "cover"))) (LXS σ + rs j) (gen ^ (lg σ 2 + j))) ∧
      ∀ j < lg σ 8, rp j < LPS σ ∧
        LoadHolds rd (σ (.n (val% «main» "cover"))) (LXS σ + LSS σ + rp j)
          (gen ^ (lg σ 2 + lg σ 5 + j)) := by
  have hT := total_lt MF
  have hc2 := (MF.counts 2 (by simp)).1
  have hc5 := (MF.counts 5 (by simp)).1
  have hx : ∀ i, i < lg σ 2 → ∃ s, s < LXS σ ∧ LoadHolds rd (σ (.n (val% «main» "cover"))) s (gen ^ i) := by
    intro i hi
    obtain ⟨-, s, hbl, hl⟩ := MF.rawx i hi
    exact ⟨s, belowLog_lt (by omega) MF.lxs hbl, hl⟩
  have hs : ∀ j, j < lg σ 5 → ∃ s, s < LSS σ ∧
      LoadHolds rd (σ (.n (val% «main» "cover"))) (LXS σ + s) (gen ^ (lg σ 2 + j)) := by
    intro j hj
    obtain ⟨-, s, hbl, hl⟩ := MF.raws j hj
    refine ⟨s, belowLog_lt (by omega) MF.lss hbl, ?_⟩
    rw [MF.lxs, hc2, ← pow_add, ← pow_add, loadHolds_gen_pow_iff, Nat.add_zero] at hl
    exact hl
  have hp : ∀ j, j < lg σ 8 → ∃ s, s < LPS σ ∧
      LoadHolds rd (σ (.n (val% «main» "cover"))) (LXS σ + LSS σ + s) (gen ^ (lg σ 2 + lg σ 5 + j)) := by
    intro j hj
    obtain ⟨s, -, -, hbl, hl, -⟩ := MF.rawp j hj
    refine ⟨s, belowLog_lt (by omega) MF.pcs hbl, ?_⟩
    rw [pccov_eq MF, hc2, hc5, mul_assoc, ← pow_add, ← pow_add, ← pow_add, loadHolds_gen_pow_iff,
      Nat.add_zero] at hl
    exact hl
  choose! rx hrx using hx
  choose! rs hrs using hs
  choose! rp hrp using hp
  exact ⟨rx, rs, rp, hrx, hrs, hrp⟩

/-- **The writers' slots**: the raw checks' at `rx`, `LXS + rs`, `LXS + LSS + rp`; child `c`'s
leanXMSS claim `j` at its slot `ox j`, its leanSPHINCS claim `j` at `LXS + os j`, its leanPCS
statement `j` at `LXS + LSS + op j`. -/
noncomputable def slOf (σ : Val) (K : ℕ → KidRec) (rx rs rp : ℕ → ℕ) (m : ℕ) : ℕ :=
  if m < lg σ 2 then rx m else if m < lg σ 2 + lg σ 5 then LXS σ + rs (m - lg σ 2) else
  if m < lg σ 2 + lg σ 5 + lg σ 8 then LXS σ + LSS σ + rp (m - lg σ 2 - lg σ 5) else
  if m - (segsOf σ K).a ((segsOf σ K).kid m) < (K ((segsOf σ K).kid m)).ex then
    (K ((segsOf σ K).kid m)).ox (m - (segsOf σ K).a ((segsOf σ K).kid m))
  else if m - (segsOf σ K).a ((segsOf σ K).kid m) <
      (K ((segsOf σ K).kid m)).ex + (K ((segsOf σ K).kid m)).es then
    LXS σ + (K ((segsOf σ K).kid m)).os
      (m - (segsOf σ K).a ((segsOf σ K).kid m) - (K ((segsOf σ K).kid m)).ex)
  else LXS σ + LSS σ + (K ((segsOf σ K).kid m)).op
    (m - (segsOf σ K).a ((segsOf σ K).kid m) - (K ((segsOf σ K).kid m)).ex -
      (K ((segsOf σ K).kid m)).es)

section Slots

variable {rx rs rp : ℕ → ℕ}

theorem slOf_rx {m : ℕ} (h : m < lg σ 2) : slOf σ K rx rs rp m = rx m := by
  unfold slOf; rw [ite_pos' h]

theorem slOf_rs {m : ℕ} (h1 : lg σ 2 ≤ m) (h2 : m < lg σ 2 + lg σ 5) :
    slOf σ K rx rs rp m = LXS σ + rs (m - lg σ 2) := by
  unfold slOf; rw [ite_neg' (by omega), ite_pos' h2]

theorem slOf_rp {m : ℕ} (h1 : lg σ 2 + lg σ 5 ≤ m) (h2 : m < lg σ 2 + lg σ 5 + lg σ 8) :
    slOf σ K rx rs rp m = LXS σ + LSS σ + rp (m - lg σ 2 - lg σ 5) := by
  unfold slOf; rw [ite_neg' (by omega), ite_neg' (by omega), ite_pos' h2]

/-- The child of a writer in child `c`'s segment, past the raw writers. -/
theorem kid_seg {c m : ℕ} (hc : c < lg σ 9) (h1 : (segsOf σ K).a c ≤ m)
    (h2 : m < (segsOf σ K).a c + ((K c).ex + (K c).es + (K c).ep)) :
    (segsOf σ K).kid m = c ∧ lg σ 2 + lg σ 5 + lg σ 8 ≤ m :=
  ⟨(segsOf σ K).kid_eq (by rw [segsOf_NC]; exact hc) h1 h2,
    le_trans ((segsOf σ K).a0_le c) h1⟩

/-- Child `c`'s leanXMSS claim `j`'s slot. -/
theorem slOf_x {c j : ℕ} (hc : c < lg σ 9) (hj : j < (K c).ex) :
    slOf σ K rx rs rp ((segsOf σ K).a c + j) = (K c).ox j := by
  obtain ⟨hk, h0⟩ := kid_seg (K := K) (m := (segsOf σ K).a c + j) hc (by omega) (by omega)
  unfold slOf
  rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), hk, ite_pos' (by omega),
    Nat.add_sub_cancel_left]

/-- Child `c`'s leanSPHINCS claim `j`'s slot. -/
theorem slOf_s {c j : ℕ} (hc : c < lg σ 9) (hj : j < (K c).es) :
    slOf σ K rx rs rp ((segsOf σ K).a c + (K c).ex + j) = LXS σ + (K c).os j := by
  obtain ⟨hk, h0⟩ := kid_seg (K := K) (m := (segsOf σ K).a c + (K c).ex + j) hc (by omega) (by omega)
  unfold slOf
  rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), hk, ite_neg' (by omega),
    ite_pos' (by omega)]
  congr 2; omega

/-- Child `c`'s leanPCS statement `j`'s slot. -/
theorem slOf_p {c j : ℕ} (hc : c < lg σ 9) (hj : j < (K c).ep) :
    slOf σ K rx rs rp ((segsOf σ K).a c + (K c).ex + (K c).es + j) =
      LXS σ + LSS σ + (K c).op j := by
  obtain ⟨hk, h0⟩ :=
    kid_seg (K := K) (m := (segsOf σ K).a c + (K c).ex + (K c).es + j) hc (by omega) (by omega)
  unfold slOf
  rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), hk, ite_neg' (by omega),
    ite_neg' (by omega)]
  congr 2; omega

end Slots

/-- A child's base is the running count before it. -/
theorem kid_base (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {c : ℕ}
    (hc : c < lg σ 9) : (K c).base = gen ^ (segsOf σ K).a c :=
  loadHolds_unique (hK c hc).base (written_eq MF hK c (by omega))

/-- **An entry of a child's list in its region**: the list's region starts `lo` slots into the
table at `cover`, has `L` slots, and its first mark is `b`. Entry `j`'s slot lies below `L`, and
its coverage slot holds the list's first mark along a gap walk, else `b + j`. -/
theorem kidList_w {nc : ℕ} {cover table region base limit d0 d1 : E} {n : ℕ} {mono : Bool}
    {o : ℕ → ℕ} {cells : List E}
    (hl : KidList nc rd table region base limit n mono o cells d0 d1) {L lo b : ℕ}
    (hL : L < 2 ^ 34) (hlim : limit = gen ^ L) (hreg : region = cover * gen ^ lo)
    (hbase : base = gen ^ b) {j : ℕ} (hj : j < n) :
    o j < L ∧ LoadHolds rd cover (lo + o j) (gen ^ (if mono then b else b + j)) := by
  obtain ⟨hbl, hld, -⟩ := hl.entry j hj
  refine ⟨slotBelow_lt hL hlim hbl, ?_⟩
  rw [hreg, hbase, ← pow_add, loadHolds_gen_pow_iff] at hld
  cases mono <;> simpa using hld

/-- **Child `c`'s leanXMSS claim `j`**: its slot below `LXS`, holding its writer's mark. -/
theorem kid_wx (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {c j : ℕ}
    (hc : c < lg σ 9) (hj : j < (K c).ex) :
    (K c).ox j < LXS σ ∧ LoadHolds rd (σ (.n (val% «main» "cover"))) ((K c).ox j)
      (gen ^ (segsOf σ K).wmark ((segsOf σ K).a c + j)) := by
  have hT := total_lt MF
  have h := kidList_w (cover := σ (.n (val% «main» "cover"))) (lo := 0) (hK c hc).xlist
    (show LXS σ < 2 ^ 34 by omega) MF.lxs (by rw [pow_zero, mul_one]) (kid_base MF hK hc) hj
  rw [Nat.zero_add] at h
  rw [(segsOf σ K).wmark_x (by rw [segsOf_NC]; exact hc) (by omega) (by rw [segsOf_ex]; omega),
    segsOf_mx]
  exact h

/-- **Child `c`'s leanSPHINCS claim `j`**: its slot below `LSS` past `LXS`, holding its writer's
mark. -/
theorem kid_ws (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {c j : ℕ}
    (hc : c < lg σ 9) (hj : j < (K c).es) :
    (K c).os j < LSS σ ∧ LoadHolds rd (σ (.n (val% «main» "cover"))) (LXS σ + (K c).os j)
      (gen ^ (segsOf σ K).wmark ((segsOf σ K).a c + (K c).ex + j)) := by
  have hT := total_lt MF
  have h := kidList_w (hK c hc).slist (show LSS σ < 2 ^ 34 by omega) MF.lss (spcov_eq MF)
    (by rw [kid_base MF hK hc, ← pow_add]) hj
  rw [(segsOf σ K).wmark_s (by rw [segsOf_NC]; exact hc) (by rw [segsOf_ex]; omega)
    (by rw [segsOf_ex, segsOf_es]; omega), segsOf_ms, segsOf_ex]
  exact h

/-- **Child `c`'s leanPCS statement `j`**: its slot below `LPS` past `LXS + LSS`, holding its
writer's mark. -/
theorem kid_wp (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {c j : ℕ}
    (hc : c < lg σ 9) (hj : j < (K c).ep) :
    (K c).op j < LPS σ ∧
      LoadHolds rd (σ (.n (val% «main» "cover"))) (LXS σ + LSS σ + (K c).op j)
        (gen ^ (segsOf σ K).wmark ((segsOf σ K).a c + (K c).ex + (K c).es + j)) := by
  have hT := total_lt MF
  have h := kidList_w (hK c hc).plist (show LPS σ < 2 ^ 34 by omega) MF.pcs (pccov_eq MF)
    (by rw [kid_base MF hK hc, ← pow_add, ← pow_add]) hj
  rw [(segsOf σ K).wmark_p (by rw [segsOf_NC]; exact hc) (by rw [segsOf_ex, segsOf_es]; omega)
    (by rw [Segs.a_succ, segsOf_ex, segsOf_es, segsOf_ep]; omega), segsOf_mp, segsOf_ex, segsOf_es]
  exact h

/-- **Every writer**: a raw leanXMSS signature, a raw leanSPHINCS signature, a raw leanPCS
statement, or an entry of one of a child's three lists. -/
theorem writer_cases (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {m : ℕ}
    (hm : m < LXS σ + LSS σ + LPS σ) :
    m < lg σ 2 ∨ (lg σ 2 ≤ m ∧ m < lg σ 2 + lg σ 5) ∨
      (lg σ 2 + lg σ 5 ≤ m ∧ m < lg σ 2 + lg σ 5 + lg σ 8) ∨
      ∃ c < lg σ 9, (∃ j < (K c).ex, m = (segsOf σ K).a c + j) ∨
        (∃ j < (K c).es, m = (segsOf σ K).a c + (K c).ex + j) ∨
        ∃ j < (K c).ep, m = (segsOf σ K).a c + (K c).ex + (K c).es + j := by
  by_cases h1 : m < lg σ 2
  · exact Or.inl h1
  by_cases h2 : m < lg σ 2 + lg σ 5
  · exact Or.inr (Or.inl ⟨by omega, h2⟩)
  by_cases h3 : m < lg σ 2 + lg σ 5 + lg σ 8
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3⟩))
  obtain ⟨hc, hc1, hc2⟩ := (segsOf σ K).kid_spec (m := m)
    (by rw [Segs.a.eq_1, segsOf_raws]; omega) (by rw [segsOf_NC, a_total MF hK]; exact hm)
  rw [Segs.a_succ, segsOf_ex, segsOf_es, segsOf_ep] at hc2
  rw [segsOf_NC] at hc
  refine Or.inr (Or.inr (Or.inr ⟨_, hc, ?_⟩))
  by_cases hx : m - (segsOf σ K).a ((segsOf σ K).kid m) < (K ((segsOf σ K).kid m)).ex
  · exact Or.inl ⟨_, hx, by omega⟩
  by_cases hy : m - (segsOf σ K).a ((segsOf σ K).kid m) <
      (K ((segsOf σ K).kid m)).ex + (K ((segsOf σ K).kid m)).es
  · exact Or.inr (Or.inl ⟨m - (segsOf σ K).a ((segsOf σ K).kid m) - (K ((segsOf σ K).kid m)).ex,
      by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨m - (segsOf σ K).a ((segsOf σ K).kid m) - (K ((segsOf σ K).kid m)).ex -
      (K ((segsOf σ K).kid m)).es, by omega, by omega⟩)

/-- **The writers of the coverage table.** -/
theorem writers (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {rx rs rp : ℕ → ℕ}
    (hrx : ∀ i < lg σ 2, rx i < LXS σ ∧ LoadHolds rd (σ (.n (val% «main» "cover"))) (rx i) (gen ^ i))
    (hrs : ∀ j < lg σ 5, rs j < LSS σ ∧
      LoadHolds rd (σ (.n (val% «main» "cover"))) (LXS σ + rs j) (gen ^ (lg σ 2 + j)))
    (hrp : ∀ j < lg σ 8, rp j < LPS σ ∧
      LoadHolds rd (σ (.n (val% «main» "cover"))) (LXS σ + LSS σ + rp j)
        (gen ^ (lg σ 2 + lg σ 5 + j))) :
    Writers rd (σ (.n (val% «main» "cover"))) (segsOf σ K) (LXS σ) (LSS σ) (LPS σ)
      (slOf σ K rx rs rp) := by
  have hT := total_lt MF
  have htot : (segsOf σ K).a (segsOf σ K).NC = LXS σ + LSS σ + LPS σ := by
    rw [segsOf_NC]; exact a_total MF hK
  have hraws : (segsOf σ K).raws = lg σ 2 + lg σ 5 + lg σ 8 := rfl
  have hRX : (segsOf σ K).RX = lg σ 2 := rfl
  have hRS : (segsOf σ K).RS = lg σ 5 := rfl
  have hNC : ∀ {c : ℕ}, c < lg σ 9 → c < (segsOf σ K).NC := fun h => h
  have hsucc : ∀ c, (segsOf σ K).a (c + 1) = (segsOf σ K).a c + ((K c).ex + (K c).es + (K c).ep) := fun _ => rfl
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m₁ m₂ h12 hm₂ heq => ?_, htot, by omega⟩
  · -- the marks
    rcases writer_cases MF hK hm with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨c, hc, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩⟩
    · rw [slOf_rx h, (segsOf σ K).wmark_raw (by omega)]; exact (hrx m h).2
    · rw [slOf_rs h1 h2, (segsOf σ K).wmark_raw (by omega)]
      have := (hrs (m - lg σ 2) (by omega)).2
      rwa [show lg σ 2 + (m - lg σ 2) = m by omega] at this
    · rw [slOf_rp h1 h2, (segsOf σ K).wmark_raw (by omega)]
      have := (hrp (m - lg σ 2 - lg σ 5) (by omega)).2
      rwa [show lg σ 2 + lg σ 5 + (m - lg σ 2 - lg σ 5) = m by omega] at this
    · rw [slOf_x hc hj]; exact (kid_wx MF hK hc hj).2
    · rw [slOf_s hc hj]; exact (kid_ws MF hK hc hj).2
    · rw [slOf_p hc hj]; exact (kid_wp MF hK hc hj).2
  · -- the regions
    obtain ⟨r0, r1, r2⟩ := (segsOf σ K).region_raw m
    rcases writer_cases MF hK hm with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨c, hc, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩⟩
    · rw [r0 (by omega), slOf_rx h]
      have := (hrx m h).1
      exact ⟨fun _ => this, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [r1 (by omega) (by omega), slOf_rs h1 h2]
      have := (hrs (m - lg σ 2) (by omega)).1
      exact ⟨fun h => absurd h (by decide), fun _ => ⟨by omega, by omega⟩,
        fun h => absurd h (by decide)⟩
    · rw [r2 (by omega) (by omega), slOf_rp h1 h2]
      have := (hrp (m - lg σ 2 - lg σ 5) (by omega)).1
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => ⟨by omega, by omega⟩⟩
    · have hr := ((segsOf σ K).region_kid (m := (segsOf σ K).a c + j) (hNC hc) (by omega)
        (by rw [hsucc]; omega)).1.mpr (by show _ < _ + (K c).ex; omega)
      rw [hr, slOf_x hc hj]
      have := (kid_wx MF hK hc hj).1
      exact ⟨fun _ => this, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · have hr := ((segsOf σ K).region_kid (m := (segsOf σ K).a c + (K c).ex + j) (hNC hc) (by omega)
        (by rw [hsucc]; omega)).2.1.mpr
          (by show _ + (K c).ex ≤ _ ∧ _ < _ + (K c).ex + (K c).es; omega)
      rw [hr, slOf_s hc hj]
      have := (kid_ws MF hK hc hj).1
      exact ⟨fun h => absurd h (by decide), fun _ => ⟨by omega, by omega⟩,
        fun h => absurd h (by decide)⟩
    · have hr := ((segsOf σ K).region_kid (m := (segsOf σ K).a c + (K c).ex + (K c).es + j) (hNC hc) (by omega)
        (by rw [hsucc]; omega)).2.2.mpr (by show _ + (K c).ex + (K c).es ≤ _; omega)
      rw [hr, slOf_p hc hj]
      have := (kid_wp MF hK hc hj).1
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => ⟨by omega, by omega⟩⟩
  · -- one mark, a gap-walked list: increasing slots
    have hle1 := ((segsOf σ K).wmark_range (m := m₁) (by rw [htot]; omega)).1
    rcases writer_cases MF hK hm₂ with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨c, hc, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩⟩
    · rw [(segsOf σ K).wmark_raw (m := m₂) (by omega)] at heq; omega
    · rw [(segsOf σ K).wmark_raw (m := m₂) (by omega)] at heq; omega
    · rw [(segsOf σ K).wmark_raw (m := m₂) (by omega)] at heq; omega
    · rw [(segsOf σ K).wmark_x (m := (segsOf σ K).a c + j) (hNC hc) (by omega) (by show _ < _ + (K c).ex; omega)] at heq
      have hmx : (segsOf σ K).mx c = (K c).mx := rfl
      rw [hmx] at heq
      cases hmono : (K c).mx
      · rw [hmono] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; omega
      · rw [hmono] at heq; simp only [↓reduceIte] at heq
        obtain ⟨i, rfl⟩ : ∃ i, m₁ = (segsOf σ K).a c + i := ⟨m₁ - (segsOf σ K).a c, by omega⟩
        rw [slOf_x hc (by omega), slOf_x hc hj]
        exact (hK c hc).xlist.mono hmono i j (by omega) hj
    · rw [(segsOf σ K).wmark_s (m := (segsOf σ K).a c + (K c).ex + j) (hNC hc) (by show _ + (K c).ex ≤ _; omega)
        (by show _ < _ + (K c).ex + (K c).es; omega)] at heq
      have hms : (segsOf σ K).ms c = (K c).ms := rfl
      have hex : (segsOf σ K).ex c = (K c).ex := rfl
      rw [hms, hex] at heq
      cases hmono : (K c).ms
      · rw [hmono] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; omega
      · rw [hmono] at heq; simp only [↓reduceIte] at heq
        obtain ⟨i, rfl⟩ : ∃ i, m₁ = (segsOf σ K).a c + (K c).ex + i := ⟨m₁ - (segsOf σ K).a c - (K c).ex, by omega⟩
        rw [slOf_s hc (by omega), slOf_s hc hj]
        have := (hK c hc).slist.mono hmono i j (by omega) hj
        omega
    · rw [(segsOf σ K).wmark_p (m := (segsOf σ K).a c + (K c).ex + (K c).es + j) (hNC hc)
        (by show _ + (K c).ex + (K c).es ≤ _; omega) (by rw [hsucc]; omega)] at heq
      have hmp : (segsOf σ K).mp c = (K c).mp := rfl
      have hex : (segsOf σ K).ex c = (K c).ex := rfl
      have hes : (segsOf σ K).es c = (K c).es := rfl
      rw [hmp, hex, hes] at heq
      cases hmono : (K c).mp
      · rw [hmono] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; omega
      · rw [hmono] at heq; simp only [↓reduceIte] at heq
        obtain ⟨i, rfl⟩ : ∃ i, m₁ = (segsOf σ K).a c + (K c).ex + (K c).es + i :=
          ⟨m₁ - (segsOf σ K).a c - (K c).ex - (K c).es, by omega⟩
        rw [slOf_p hc (by omega), slOf_p hc hj]
        have := (hK c hc).plist.mono hmono i j (by omega) hj
        omega

end
end LeanVM.Guest.B1.Main
