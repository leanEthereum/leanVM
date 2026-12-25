/-
  LeanVM.Guest.B1.Main.World

  `main`'s run as the claim tables' writers: the segments of the marks, the running counts as
  their bases, the writers in their regions, and the bijection.
-/

module

public import LeanVM.Guest.B1.Main.Kids
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.Linarith

/-!
# `main`'s claim tables, covered

From `MainFacts` and the children's records (`KidOk`): the segments (`segsOf`), the running
counts `written[c] = MARK · g^(a c)` (`written_eq`), the writers' offsets on the tables' line (`qOf`: the raw
signatures' chosen, `raw_slots`; a child's claims' its records'), their windows (`windows`), and their slots
(`slOf`, `writers`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

/-- The segments of `main`'s marks. -/
noncomputable def segsOf (σ : Val) (K : ℕ → KidRec) : Segs :=
  ⟨lg σ 2, lg σ 5, lg σ 6, fun c => (K c).ex, fun c => (K c).es, fun c => (K c).mx,
    fun c => (K c).ms⟩

variable {rd : Reader} {σ : Val} {K : ℕ → KidRec}

theorem segsOf_RX : (segsOf σ K).RX = lg σ 2 := rfl
theorem segsOf_RS : (segsOf σ K).RS = lg σ 5 := rfl
theorem segsOf_NC : (segsOf σ K).NC = lg σ 6 := rfl
theorem segsOf_ex (c : ℕ) : (segsOf σ K).ex c = (K c).ex := rfl
theorem segsOf_es (c : ℕ) : (segsOf σ K).es c = (K c).es := rfl
theorem segsOf_mx (c : ℕ) : (segsOf σ K).mx c = (K c).mx := rfl
theorem segsOf_ms (c : ℕ) : (segsOf σ K).ms c = (K c).ms := rfl

/-- The region sizes. -/
noncomputable abbrev LXS (σ : Val) : ℕ := lg σ 0 + lg σ 1
noncomputable abbrev LSS (σ : Val) : ℕ := lg σ 3 + lg σ 4

theorem a_le (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (K c)) :
    ∀ c ≤ lg σ 6, (segsOf σ K).a c ≤ 2 ^ 33 + c * 2 ^ 33 := by
  intro c
  induction c with
  | zero =>
    intro _
    have h2 := (MF.counts 2 (by simp)).2
    have h5 := (MF.counts 5 (by simp)).2
    rw [Segs.a.eq_1, segsOf_RX, segsOf_RS]
    omega
  | succ c ih =>
    intro hc
    have := ih (by omega)
    obtain ⟨b1, b2⟩ := (hK c (by omega)).bounds
    rw [Segs.a.eq_2, segsOf_ex, segsOf_es]
    nlinarith

/-- **The running counts**: `written[c] = MARK · g^(a c)`. -/
theorem written_eq (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (K c)) :
    ∀ c ≤ lg σ 6, LoadHolds rd (σ (.n (val% «main» "written"))) c (markE * gen ^ (segsOf σ K).a c) := by
  intro c
  induction c with
  | zero => intro _; rw [Segs.a.eq_1, segsOf_RX, segsOf_RS]; exact MF.written0
  | succ c ih =>
    intro hc
    have hk := hK c (by omega)
    have hb := loadHolds_unique hk.base (ih (by omega))
    have := hk.next
    rw [hb, ← pow_add, mul_assoc, ← pow_add] at this
    rw [Segs.a.eq_2, segsOf_ex, segsOf_es]
    exact this

/-- **The last running count is the number of slots.** -/
theorem a_total (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (K c)) :
    (segsOf σ K).a (lg σ 6) = LXS σ + LSS σ := by
  have hT := MF.total
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  have h2 := MF.writtenN
  rw [hT.1] at h2
  have := loadHolds_unique (written_eq MF hK (lg σ 6) le_rfl) h2
  have hb := a_le MF hK (lg σ 6) le_rfl
  have hk6 := MF.kids.2
  have hb' : (segsOf σ K).a (lg σ 6) < 2 ^ 64 - 1 := by
    have : lg σ 6 * 2 ^ 33 ≤ 32 * 2 ^ 33 := Nat.mul_le_mul_right _ hk6
    omega
  refine gen_pow_inj hb' (by omega) ?_
  rw [gen_pow_eq_ofK, gen_pow_eq_ofK, ← (markE_limb _).1, ← (markE_limb _).1, this]

/-- **Every running count is below `2^32`**: at most the last. -/
theorem a_lt (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (K c)) {c : ℕ}
    (hc : c ≤ lg σ 6) : (segsOf σ K).a c < 2 ^ 32 := by
  have h := (segsOf σ K).a_mono hc
  rw [a_total MF hK] at h
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  omega

/-- `SlotFits` against a known number of slots: the window is inside. -/
theorem slotFits_le {b : E} {e M : ℕ} (hM : M < 2 ^ 33) (hb : b = gen ^ M) (h : SlotFits b e) :
    e + slotCells ≤ slotCells * M := by
  obtain ⟨L, hL, hbL, he⟩ := h
  rw [hb, ← pow_mul, mul_comm] at hbL
  have := gen_pow_inj (by simp only [slotCells]; omega) (by omega) hbL
  omega

/-- `AtMostLog` against a region's last slot: the window is inside, and the region is not empty. -/
theorem atMostLog_le {b : E} {e M : ℕ} (hM : M < 2 ^ 36) (hb : b * gen ^ slotCells = gen ^ M) (h : AtMostLog b e) :
    e + slotCells ≤ M := by
  obtain ⟨e', he', he, hbe⟩ := h
  rw [hbe, ← pow_add] at hb
  have := gen_pow_inj (by simp only [slotCells]; omega) (by omega) hb
  omega

variable {wX : List E → LeanXmssClaim × LeanXmss.Signature} {wS : List E → LeanSphincsClaim × Sphincs.Signature}

/-- **The raw signatures' offsets** `rx`, `rs`: each inside its region, its mark after its claim's cells, the
claim and signature its check gives (`wX`, `wS`). -/
structure RawSlots (rd : Reader) (σ : Val) (wX : List E → LeanXmssClaim × LeanXmss.Signature)
    (wS : List E → LeanSphincsClaim × Sphincs.Signature) (rx rs : ℕ → ℕ) : Prop where
  x : ∀ i < lg σ 2, rx i + slotCells ≤ slotCells * LXS σ ∧
    LoadHolds rd (σ (.n (val% «main» "lx_table"))) (rx i + claimCells) (markE * gen ^ i) ∧
    Sig.XmssOut rd (σ (.n (val% «main» "lx_table")) * gen ^ rx i) (wX (gen ^ i :: l2Args σ)).1 (wX (gen ^ i :: l2Args σ)).2
  s : ∀ j < lg σ 5, rs j + slotCells ≤ slotCells * LSS σ ∧
    LoadHolds rd (σ (.n (val% «main» "lean_sphincs_table"))) (rs j + claimCells) (markE * gen ^ (lg σ 2 + j)) ∧
    Sig.SphincsOut rd (σ (.n (val% «main» "lean_sphincs_table")) * gen ^ rs j) (tabsW σ) (wS (gen ^ j :: l3Args σ)).1.1
      (wS (gen ^ j :: l3Args σ)).1.2 (wS (gen ^ j :: l3Args σ)).2

theorem raw_slots (hm : MemOk rd) (MF : MainFacts C rd σ)
    (hX : ∀ args, C fn_idx% «main_loop2» args [] → Loop2Out C rd args (wX args).1 (wX args).2)
    (hS : ∀ args, C fn_idx% «main_loop3» args [] → Loop3Out C rd args (wS args).1 (wS args).2) :
    ∃ rx rs : ℕ → ℕ, RawSlots rd σ wX wS rx rs := by
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  have hx : ∀ i, i < lg σ 2 → _ := fun i hi => rawX_of_out hm (hX _ (MF.rawx i hi)) _ _ _ rfl
  have hs : ∀ j, j < lg σ 5 → _ := fun j hj => rawS_of_out hm (hS _ (MF.raws j hj))
  choose! rx hrx using hx
  choose! rs hrs using hs
  refine ⟨rx, rs, fun i hi => ?_, fun j hj => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hrx i hi
    exact ⟨atMostLog_le (by simp only [slotCells]; omega) MF.lxl h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hrs j hj
    refine ⟨atMostLog_le (by simp only [slotCells]; omega) MF.lsl h1, ?_, h3⟩
    rwa [MF.spm, mul_assoc, ← pow_add] at h2

/-- **The writers' offsets on the tables' line**, in cells: raw signatures' at `rx`, `SLOT_CELLS LXS + rs`; child
`c`'s leanXMSS claim `j` at `px j`, its leanSPHINCS claim `j` at `SLOT_CELLS LXS + ps j`. -/
noncomputable def qOf (σ : Val) (K : ℕ → KidRec) (rx rs : ℕ → ℕ) (m : ℕ) : ℕ :=
  if m < lg σ 2 then rx m else if m < lg σ 2 + lg σ 5 then slotCells * LXS σ + rs (m - lg σ 2) else
  if m - (segsOf σ K).a ((segsOf σ K).kid m) < (K ((segsOf σ K).kid m)).ex then
    (K ((segsOf σ K).kid m)).px (m - (segsOf σ K).a ((segsOf σ K).kid m))
  else slotCells * LXS σ + (K ((segsOf σ K).kid m)).ps
    (m - (segsOf σ K).a ((segsOf σ K).kid m) - (K ((segsOf σ K).kid m)).ex)

/-- **The writers' slots.** -/
noncomputable def slOf (σ : Val) (K : ℕ → KidRec) (rx rs : ℕ → ℕ) (m : ℕ) : ℕ := qOf σ K rx rs m / slotCells

private theorem line_div (X p : ℕ) : (slotCells * X + p) / slotCells = X + p / slotCells := by
  simp only [slotCells]; omega

section Slots

variable {rx rs : ℕ → ℕ}

theorem qOf_rx {m : ℕ} (h : m < lg σ 2) : qOf σ K rx rs m = rx m := by
  unfold qOf; rw [ite_pos' h]

theorem qOf_rs {m : ℕ} (h1 : lg σ 2 ≤ m) (h2 : m < lg σ 2 + lg σ 5) :
    qOf σ K rx rs m = slotCells * LXS σ + rs (m - lg σ 2) := by
  unfold qOf; rw [ite_neg' (by omega), ite_pos' h2]

/-- Child `c`'s leanXMSS claim `j`'s offset. -/
theorem qOf_x {c j : ℕ} (hc : c < lg σ 6) (hj : j < (K c).ex) :
    qOf σ K rx rs ((segsOf σ K).a c + j) = (K c).px j := by
  have h0 := (segsOf σ K).a0_le c
  rw [segsOf_RX, segsOf_RS] at h0
  have hk := (segsOf σ K).kid_eq (m := (segsOf σ K).a c + j) (by rw [segsOf_NC]; exact hc)
    (by omega) (by rw [Segs.a_succ, segsOf_ex, segsOf_es]; omega)
  unfold qOf
  rw [ite_neg' (by omega), ite_neg' (by omega), hk, ite_pos' (by omega), Nat.add_sub_cancel_left]

/-- Child `c`'s leanSPHINCS claim `j`'s offset. -/
theorem qOf_s {c j : ℕ} (hc : c < lg σ 6) (hj : j < (K c).es) :
    qOf σ K rx rs ((segsOf σ K).a c + (K c).ex + j) = slotCells * LXS σ + (K c).ps j := by
  have h0 := (segsOf σ K).a0_le c
  rw [segsOf_RX, segsOf_RS] at h0
  have hk := (segsOf σ K).kid_eq (m := (segsOf σ K).a c + (K c).ex + j)
    (by rw [segsOf_NC]; exact hc) (by omega)
    (by rw [Segs.a_succ, segsOf_ex, segsOf_es]; omega)
  unfold qOf
  rw [ite_neg' (by omega), ite_neg' (by omega), hk, ite_neg' (by omega)]
  congr 2; omega

theorem slOf_rx {m : ℕ} (h : m < lg σ 2) : slOf σ K rx rs m = rx m / slotCells := by unfold slOf; rw [qOf_rx h]

theorem slOf_rs {m : ℕ} (h1 : lg σ 2 ≤ m) (h2 : m < lg σ 2 + lg σ 5) :
    slOf σ K rx rs m = LXS σ + rs (m - lg σ 2) / slotCells := by unfold slOf; rw [qOf_rs h1 h2, line_div]

/-- Child `c`'s leanXMSS claim `j`'s slot. -/
theorem slOf_x {c j : ℕ} (hc : c < lg σ 6) (hj : j < (K c).ex) :
    slOf σ K rx rs ((segsOf σ K).a c + j) = (K c).ox j := by unfold slOf; rw [qOf_x hc hj]; rfl

/-- Child `c`'s leanSPHINCS claim `j`'s slot. -/
theorem slOf_s {c j : ℕ} (hc : c < lg σ 6) (hj : j < (K c).es) :
    slOf σ K rx rs ((segsOf σ K).a c + (K c).ex + j) = LXS σ + (K c).os j := by
  unfold slOf; rw [qOf_s hc hj, line_div]; rfl

end Slots

/-- A child's base is the running count before it. -/
theorem kid_base (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (K c)) {c : ℕ}
    (hc : c < lg σ 6) : (K c).base = markE * gen ^ (segsOf σ K).a c :=
  loadHolds_unique (hK c hc).base (written_eq MF hK c (by omega))

/-- **Child `c`'s leanXMSS claim `j`**: its window inside the leanXMSS table, its writer's mark in it. -/
theorem kid_wx (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (K c)) {c j : ℕ}
    (hc : c < lg σ 6) (hj : j < (K c).ex) :
    (K c).px j + slotCells ≤ slotCells * LXS σ ∧ LoadHolds rd (σ (.n (val% «main» "lx_table"))) ((K c).px j + claimCells)
      (markE * gen ^ (segsOf σ K).wmark ((segsOf σ K).a c + j)) := by
  have hT := MF.total.2
  obtain ⟨hbl, hl, -⟩ := (hK c hc).xrec j hj
  refine ⟨slotFits_le (by unfold LXS; omega) MF.lxs hbl, ?_⟩
  rw [(segsOf σ K).wmark_x (by rw [segsOf_NC]; exact hc) (by omega) (by rw [segsOf_ex]; omega),
    segsOf_mx]
  rw [kid_base MF hK hc, mul_assoc, ← pow_add] at hl
  cases hm : (K c).mx <;> simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hl ⊢ <;>
    exact hl

/-- **Child `c`'s leanSPHINCS claim `j`**: its window inside the leanSPHINCS table, its writer's mark in it. -/
theorem kid_ws (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (K c)) {c j : ℕ}
    (hc : c < lg σ 6) (hj : j < (K c).es) :
    (K c).ps j + slotCells ≤ slotCells * LSS σ ∧ LoadHolds rd (σ (.n (val% «main» "lean_sphincs_table"))) ((K c).ps j + claimCells)
      (markE * gen ^ (segsOf σ K).wmark ((segsOf σ K).a c + (K c).ex + j)) := by
  have hT := MF.total.2
  obtain ⟨hbl, hl, -⟩ := (hK c hc).srec j hj
  refine ⟨slotFits_le (by unfold LSS; omega) MF.lss hbl, ?_⟩
  rw [(segsOf σ K).wmark_s (by rw [segsOf_NC]; exact hc) (by rw [segsOf_ex]; omega)
    (by rw [Segs.a_succ, segsOf_ex, segsOf_es]; omega), segsOf_ms, segsOf_ex]
  rw [kid_base MF hK hc, mul_assoc, mul_assoc, ← pow_add, ← pow_add, ← Nat.add_assoc] at hl
  cases hm : (K c).ms <;> simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hl ⊢ <;>
    exact hl

/-- A claim's cells have zero top limbs. -/
theorem claimAt_tops {p : E} {cl : Claim} (hc : Canonical cl) (h : Sig.ClaimAt rd p cl) :
    ∀ c < claimCells, ∃ w, LoadHolds rd p c w ∧ w.limb 2 = 0 := fun c hc' =>
  ⟨_, h c hc', by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hc'), Option.getD_some]
    simpa using hc ⟨c, hc'⟩⟩

/-- **The writers' windows on the claim tables.** -/
theorem windows (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (K c)) {rx rs : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS rx rs) :
    Windows rd (σ (.n (val% «main» "lx_table"))) (σ (.n (val% «main» "lean_sphincs_table"))) (segsOf σ K) (LXS σ)
      (LSS σ) (qOf σ K rx rs) := by
  have hT := MF.total
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  have hw := written_eq MF hK
  have htot : (segsOf σ K).a (segsOf σ K).NC = LXS σ + LSS σ := by
    rw [segsOf_NC]; exact a_total MF hK
  set S := segsOf σ K with hS
  have hRX : S.RX = lg σ 2 := rfl
  have hRS : S.RS = lg σ 5 := rfl
  -- every writer: raw leanXMSS, raw leanSPHINCS, a child's leanXMSS or leanSPHINCS claim
  have cases_m : ∀ m < LXS σ + LSS σ, m < lg σ 2 ∨ (lg σ 2 ≤ m ∧ m < lg σ 2 + lg σ 5) ∨
      ∃ c < lg σ 6, (∃ j < (K c).ex, m = S.a c + j) ∨
        ∃ j < (K c).es, m = S.a c + (K c).ex + j := by
    intro m hm
    by_cases h1 : m < lg σ 2
    · exact Or.inl h1
    by_cases h2 : m < lg σ 2 + lg σ 5
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    obtain ⟨hc, hc1, hc2⟩ := S.kid_spec (m := m) (by simp [Segs.a, hRX, hRS]; omega)
      (by rw [htot]; exact hm)
    rw [Segs.a_succ, hS, segsOf_ex, segsOf_es, segsOf_NC] at *
    refine Or.inr (Or.inr ⟨_, hc, ?_⟩)
    by_cases hx : m - (segsOf σ K).a ((segsOf σ K).kid m) < (K ((segsOf σ K).kid m)).ex
    · exact Or.inl ⟨_, hx, by omega⟩
    · exact Or.inr ⟨m - (segsOf σ K).a ((segsOf σ K).kid m) - (K ((segsOf σ K).kid m)).ex,
        by omega, by omega⟩
  -- a writer's region, and its window in its scheme's table
  have key : ∀ m < LXS σ + LSS σ,
      (S.region m = 0 ∧ qOf σ K rx rs m + slotCells ≤ slotCells * LXS σ ∧
        LoadHolds rd (σ (.n (val% «main» "lx_table"))) (qOf σ K rx rs m + claimCells) (markE * gen ^ S.wmark m) ∧
        ∀ c < claimCells, ∃ w, LoadHolds rd (σ (.n (val% «main» "lx_table"))) (qOf σ K rx rs m + c) w ∧ w.limb 2 = 0) ∨
      (S.region m = 1 ∧ ∃ p, qOf σ K rx rs m = slotCells * LXS σ + p ∧ p + slotCells ≤ slotCells * LSS σ ∧
        LoadHolds rd (σ (.n (val% «main» "lean_sphincs_table"))) (p + claimCells) (markE * gen ^ S.wmark m) ∧
        ∀ c < claimCells, ∃ w, LoadHolds rd (σ (.n (val% «main» "lean_sphincs_table"))) (p + c) w ∧ w.limb 2 = 0) := by
    intro m hm
    rcases cases_m m hm with h | ⟨h1, h2⟩ | ⟨c, hc, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩⟩
    · obtain ⟨hf, hmk, hout⟩ := hR.x m h
      refine Or.inl ⟨by unfold Segs.region; rw [hRX, ite_pos' h], ?_⟩
      rw [qOf_rx h, S.wmark_raw (by rw [hRX, hRS]; omega)]
      refine ⟨hf, hmk, fun c hc => ?_⟩
      obtain ⟨w, hw, h0⟩ := claimAt_tops (LeanXmssClaim.canonical_toClaim _) (claimAt_of_xmssOut hout) c hc
      exact ⟨w, (loadHolds_mul_gen_pow _ _ _ _ _).mp hw, h0⟩
    · obtain ⟨hf, hmk, hout⟩ := hR.s (m - lg σ 2) (by omega)
      refine Or.inr ⟨by unfold Segs.region; rw [hRX, hRS, ite_neg' (by omega), ite_pos' h2], _, qOf_rs h1 h2, hf, ?_,
        fun c hc => ?_⟩
      · rw [S.wmark_raw (by rw [hRX, hRS]; omega)]
        rwa [show lg σ 2 + (m - lg σ 2) = m by omega] at hmk
      · obtain ⟨w, hw, h0⟩ := claimAt_tops (LeanSphincsClaim.canonical_toClaim _) (claimAt_of_sphincsOut hout) c hc
        exact ⟨w, (loadHolds_mul_gen_pow _ _ _ _ _).mp hw, h0⟩
    · have h0 := S.a0_le c
      rw [hRX, hRS] at h0
      have hk := S.kid_eq (m := S.a c + j) (by rw [hS, segsOf_NC]; exact hc) (by omega)
        (by rw [Segs.a_succ, hS, segsOf_ex, segsOf_es]; omega)
      refine Or.inl ⟨?_, ?_⟩
      · unfold Segs.region
        rw [hRX, hRS, ite_neg' (by omega), ite_neg' (by omega), hk, hS, segsOf_ex,
          ite_pos' (by omega)]
      · rw [qOf_x hc hj]
        exact ⟨(kid_wx MF hK hc hj).1, (kid_wx MF hK hc hj).2, fun i hi =>
          ⟨_, ((hK c hc).xrec j hj).2.2 i hi, limb2_getD (hK c hc).xtops _⟩⟩
    · have h0 := S.a0_le c
      rw [hRX, hRS] at h0
      have hk := S.kid_eq (m := S.a c + (K c).ex + j) (by rw [hS, segsOf_NC]; exact hc)
        (by omega) (by rw [Segs.a_succ, hS, segsOf_ex, segsOf_es]; omega)
      refine Or.inr ⟨?_, _, qOf_s hc hj, (kid_ws MF hK hc hj).1, (kid_ws MF hK hc hj).2, fun i hi =>
          ⟨_, ((hK c hc).srec j hj).2.2 i hi, limb2_getD (hK c hc).stops _⟩⟩
      unfold Segs.region
      rw [hRX, hRS, ite_neg' (by omega), ite_neg' (by omega), hk, hS, segsOf_ex,
        ite_neg' (by omega)]
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm c hc => ?_, fun m₁ m₂ h12 hm₂ heq => ?_, htot, by omega⟩
  · -- the regions
    rcases key m hm with ⟨hr, hf, -⟩ | ⟨hr, p, hp, hf, -⟩
    · exact ⟨fun _ => hf, fun h => absurd (hr.symm.trans h) (by decide)⟩
    · exact ⟨fun h => absurd (hr.symm.trans h) (by decide), fun _ => by simp only [slotCells] at *; omega⟩
  · -- the marks
    rcases key m hm with ⟨-, hf, hmk, -⟩ | ⟨-, p, hp, -, hmk, -⟩
    · exact (lineHolds_x (by simp only [slotCells, claimCells] at *; omega)).mpr hmk
    · rw [hp, Nat.add_assoc]; exact lineHolds_s.mpr hmk
  · -- the claims' cells
    rcases key m hm with ⟨-, hf, -, ht⟩ | ⟨-, p, hp, -, -, ht⟩
    · obtain ⟨w, hw, h0⟩ := ht c hc
      exact ⟨w, (lineHolds_x (by simp only [slotCells, claimCells] at *; omega)).mpr hw, h0⟩
    · obtain ⟨w, hw, h0⟩ := ht c hc
      exact ⟨w, by rw [hp, Nat.add_assoc]; exact lineHolds_s.mpr hw, h0⟩
  · -- one mark, a gap-walked list: offsets a slot apart
    have hle1 := (S.wmark_range (m := m₁) (by rw [htot]; omega)).1
    rcases cases_m m₂ hm₂ with h | ⟨h1, h2⟩ | ⟨c, hc, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩⟩
    · rw [S.wmark_raw (m := m₂) (by rw [hRX, hRS]; omega)] at heq; omega
    · rw [S.wmark_raw (m := m₂) (by rw [hRX, hRS]; omega)] at heq; omega
    · have hcN : c < S.NC := by rw [hS, segsOf_NC]; exact hc
      have hex : S.ex c = (K c).ex := rfl
      have hmx : S.mx c = (K c).mx := rfl
      rw [S.wmark_x (m := S.a c + j) hcN (by omega) (by rw [hex]; omega), hmx] at heq
      cases hm : (K c).mx
      · rw [hm] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; omega
      · rw [hm] at heq; simp only [↓reduceIte] at heq
        obtain ⟨i, rfl⟩ : ∃ i, m₁ = S.a c + i := ⟨m₁ - S.a c, by omega⟩
        rw [qOf_x hc (by omega), qOf_x hc hj]
        exact (hK c hc).xmono hm i j (by omega) hj
    · have hcN : c < S.NC := by rw [hS, segsOf_NC]; exact hc
      have hex : S.ex c = (K c).ex := rfl
      have hes : S.es c = (K c).es := rfl
      have hms : S.ms c = (K c).ms := rfl
      rw [S.wmark_s (m := S.a c + (K c).ex + j) hcN (by rw [hex]; omega)
        (by rw [Segs.a_succ, hex, hes]; omega), hms, hex] at heq
      cases hm : (K c).ms
      · rw [hm] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; omega
      · rw [hm] at heq; simp only [↓reduceIte] at heq
        obtain ⟨i, rfl⟩ : ∃ i, m₁ = S.a c + (K c).ex + i := ⟨m₁ - S.a c - (K c).ex, by omega⟩
        rw [qOf_s hc (by omega), qOf_s hc hj]
        have := (hK c hc).smono hm i j (by omega) hj
        omega

/-- **The writers in slots.** -/
theorem writers (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (K c)) {rx rs : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS rx rs) :
    Writers rd (σ (.n (val% «main» "lx_table"))) (σ (.n (val% «main» "lean_sphincs_table"))) (segsOf σ K) (LXS σ)
      (LSS σ) (slOf σ K rx rs) :=
  (windows MF hK hR).writers

/-- **A child's leanXMSS claims in slots**: claim `j`'s offset is its slot's. -/
theorem kid_px (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (K c)) {rx rs : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS rx rs) {c j : ℕ} (hc : c < lg σ 6) (hj : j < (K c).ex) :
    slotCells * (K c).ox j = (K c).px j := by
  have hW := windows MF hK hR
  have := hW.dvd (m := (segsOf σ K).a c + j) (by
    have h := (segsOf σ K).a_mono (show c + 1 ≤ (segsOf σ K).NC by rw [segsOf_NC]; omega)
    rw [hW.total, Segs.a_succ, segsOf_ex, segsOf_es] at h; omega)
  rwa [qOf_x hc hj] at this

/-- **A child's leanSPHINCS claims in slots.** -/
theorem kid_ps (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (K c)) {rx rs : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS rx rs) {c j : ℕ} (hc : c < lg σ 6) (hj : j < (K c).es) :
    slotCells * (K c).os j = (K c).ps j := by
  have hW := windows MF hK hR
  have := hW.dvd (m := (segsOf σ K).a c + (K c).ex + j) (by
    have h := (segsOf σ K).a_mono (show c + 1 ≤ (segsOf σ K).NC by rw [segsOf_NC]; omega)
    rw [hW.total, Segs.a_succ, segsOf_ex, segsOf_es] at h; omega)
  rw [qOf_s hc hj] at this
  unfold KidRec.os
  simp only [slotCells] at *; omega

/-- **A raw leanXMSS signature's offset is its slot's.** -/
theorem raw_px (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (K c)) {rx rs : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS rx rs) {j : ℕ} (hj : j < lg σ 2) :
    slotCells * slOf σ K rx rs j = rx j := by
  have hW := windows MF hK hR
  have := hW.dvd (m := j) (by
    have h := (segsOf σ K).a_mono (Nat.zero_le (segsOf σ K).NC)
    rw [hW.total, Segs.a.eq_1, segsOf_RX] at h; omega)
  rwa [qOf_rx hj, ← slOf_rx (K := K) (rs := rs) hj] at this

/-- **A raw leanSPHINCS signature's offset is its slot's.** -/
theorem raw_ps (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (K c)) {rx rs : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS rx rs) {j : ℕ} (hj : j < lg σ 5) :
    slotCells * LXS σ + rs j = slotCells * slOf σ K rx rs (lg σ 2 + j) := by
  have hW := windows MF hK hR
  have := hW.dvd (m := lg σ 2 + j) (by
    have h := (segsOf σ K).a_mono (Nat.zero_le (segsOf σ K).NC)
    rw [hW.total, Segs.a.eq_1, segsOf_RX, segsOf_RS] at h; omega)
  rw [qOf_rs (by omega) (by omega), Nat.add_sub_cancel_left] at this
  rw [slOf_rs (by omega) (by omega), Nat.add_sub_cancel_left]
  simp only [slotCells] at *; omega

end
end LeanVM.Guest.B1.Main
