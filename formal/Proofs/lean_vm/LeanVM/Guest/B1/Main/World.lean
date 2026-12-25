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
counts `written[c] = MARK · g^(a c)` (`written_eq`), the writers' offsets, each in its region's table (`pOf`: the
raw checks' chosen, `raw_slots`; a child's entries' its records'), their windows (`windows`), and their slots on
the tables' line (`slOf`, `writers`). The three regions are the leanXMSS slots, then the leanSPHINCS slots, then
the leanPCS slots (`LXS`, `LSS`, `LPS`). A writer's window is one statement whatever its table (`WindowAt`): a
raw check's with what its check gives (`RawSlots`), an entry's of a child's list (`kidList_w`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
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

/-- The tables hold fewer than `2^32` slots. -/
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

/-- **The running counts**: `written[c] = MARK · g^(a c)`. -/
theorem written_eq (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) :
    ∀ c ≤ lg σ 9, LoadHolds rd (σ (.n (val% «main» "written"))) c (markE * gen ^ (segsOf σ K).a c) := by
  intro c
  induction c with
  | zero => intro _; rw [Segs.a.eq_1, segsOf_raws]; exact MF.written0
  | succ c ih =>
    intro hc
    have hk := hK c (by omega)
    have hb := loadHolds_unique hk.base (ih (by omega))
    have := hk.next
    rw [hb, ← pow_add, ← pow_add, mul_assoc, ← pow_add] at this
    rw [Segs.a.eq_2, segsOf_ex, segsOf_es, segsOf_ep]
    exact this

/-- **The last running count is the number of slots.** -/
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
  refine gen_pow_inj hb' (by omega) ?_
  rw [gen_pow_eq_ofK, gen_pow_eq_ofK, ← (markE_limb _).1, ← (markE_limb _).1, this]

/-- **Every running count is below `2^32`**: at most the last. -/
theorem a_lt (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {c : ℕ}
    (hc : c ≤ lg σ 9) : (segsOf σ K).a c < 2 ^ 32 := by
  have h := (segsOf σ K).a_mono hc
  rw [a_total MF hK] at h
  have hT := total_lt MF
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

/-! ## The raw checks' windows -/

/-- A claim's cells at the offset `o` of a table have zero top limbs. -/
theorem claimAt_tops {p : E} {o : ℕ} {cl : Claim} (hc : Canonical cl) (h : Sig.ClaimAt rd (p * gen ^ o) cl) :
    ∀ c < claimCells, ∃ w, LoadHolds rd p (o + c) w ∧ w.limb 2 = 0 := fun c hc' =>
  ⟨_, (loadHolds_mul_gen_pow _ _ _ _ _).mp (h c hc'), by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hc'), Option.getD_some]
    simpa using hc ⟨c, hc'⟩⟩

/-- The cells a raw leanPCS check writes are cells of bytes: their top limbs are zero. -/
theorem pcsWritten_tops (st : LeanPcs.Statement) : ∀ x ∈ Pcs.pcsWritten st, x.limb 2 = 0 := by
  rw [Pcs.pcsWritten_eq]
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  rfl

/-- **The five claim cells of a raw leanPCS statement's slot have zero top limbs**: the three its check
writes, and the two zeros its iteration writes. -/
theorem pcsOut_tops {p : E} {o : ℕ} {w : List (Bytes × Proof)} (h : Pcs.PcsStatementOut rd (p * gen ^ o) w)
    (h3 : LoadHolds rd p (o + 3) 0) (h4 : LoadHolds rd p (o + 4) 0) :
    ∀ c < claimCells, ∃ x, LoadHolds rd p (o + c) x ∧ x.limb 2 = 0 := by
  obtain ⟨st, -, hr, -⟩ := h
  have hl := Pcs.length_pcsWritten st
  intro c hc
  rcases (show c < 3 ∨ c = 3 ∨ c = 4 by simp only [claimCells] at hc; omega) with h | rfl | rfl
  · exact ⟨_, (loadHolds_mul_gen_pow _ _ _ _ _).mp (hr c (by omega)),
      pcsWritten_tops st _ (List.getElem_mem _)⟩
  · exact ⟨0, h3, limb_zero 2⟩
  · exact ⟨0, h4, limb_zero 2⟩

variable {wX : List E → LeanXmssClaim × LeanXmss.Signature} {wS : List E → LeanSphincsClaim × Sphincs.Signature}
  {wP : List E → List E → List (Bytes × Proof)}

/-- **What the raw leanPCS statement `j` gives at the offset `o` of the leanPCS table**: the first three cells
of the slot there hold the statement of the claims `wP` names at its check's words, every opening accepted
(`Pcs.PcsStatementOut`), the word `nc` its check returned is `g^(their number)`, and the chain `pcs_opened`'s
cells `j` and `j + 1` hold `base` and `base · nc`. -/
def RawPcsAt (rd : Reader) (σ : Val) (wP : List E → List E → List (Bytes × Proof)) (j o : ℕ) : Prop :=
  ∃ nc base : E,
    Pcs.PcsStatementOut rd (σ (.n (val% «main» "pc_table")) * gen ^ o)
      (wP [σ (.n (val% «main» "pc_table")) * gen ^ o, tabsW σ] [nc]) ∧
    nc = gen ^ (wP [σ (.n (val% «main» "pc_table")) * gen ^ o, tabsW σ] [nc]).length ∧
    LoadHolds rd (pcsOpened σ) j base ∧ LoadHolds rd (pcsOpened σ) (j + 1) (base * nc)

/-- **The raw checks' offsets** `rx`, `rs`, `rp`, each in its table: its window (`WindowAt`), holding its
mark, and what its check gives: the claim and signature (`wX`, `wS`), or the statement of the claims and
openings `wP` names (`RawPcsAt`). -/
structure RawSlots (rd : Reader) (σ : Val) (wX : List E → LeanXmssClaim × LeanXmss.Signature)
    (wS : List E → LeanSphincsClaim × Sphincs.Signature) (wP : List E → List E → List (Bytes × Proof))
    (rx rs rp : ℕ → ℕ) : Prop where
  x : ∀ i < lg σ 2, WindowAt rd (σ (.n (val% «main» "lx_table"))) (LXS σ) (rx i) (markE * gen ^ i) ∧
    Sig.XmssOut rd (σ (.n (val% «main» "lx_table")) * gen ^ rx i) (wX (gen ^ i :: rawXArgs σ)).1
      (wX (gen ^ i :: rawXArgs σ)).2
  s : ∀ j < lg σ 5, WindowAt rd (σ (.n (val% «main» "lean_sphincs_table"))) (LSS σ) (rs j)
      (markE * gen ^ (lg σ 2 + j)) ∧
    Sig.SphincsOut rd (σ (.n (val% «main» "lean_sphincs_table")) * gen ^ rs j) (tabsW σ) (wS (gen ^ j :: rawSArgs σ)).1.1
      (wS (gen ^ j :: rawSArgs σ)).1.2 (wS (gen ^ j :: rawSArgs σ)).2
  p : ∀ j < lg σ 8, WindowAt rd (σ (.n (val% «main» "pc_table"))) (LPS σ) (rp j)
      (markE * gen ^ (lg σ 2 + lg σ 5 + j)) ∧
    RawPcsAt rd σ wP j (rp j)

/-- **The raw checks' windows**, from the three raw loops' iterations and the checks' contracts. -/
theorem raw_slots (hm : MemOk rd) (MF : MainFacts C rd σ)
    (hX : ∀ args, C fn_idx% «main_loop3» args [] → RawXOut C rd args (wX args).1 (wX args).2)
    (hS : ∀ args, C fn_idx% «main_loop4» args [] → RawSOut C rd args (wS args).1 (wS args).2)
    (hP : ∀ slot rets, C fn_idx% «verify_lean_pcs_statement» [slot, tabsW σ] rets →
      Pcs.PcsPre rd [slot, tabsW σ] →
      rets = Pcs.pcsRets (wP [slot, tabsW σ] rets) ∧ Pcs.PcsStatementOut rd slot (wP [slot, tabsW σ] rets)) :
    ∃ rx rs rp : ℕ → ℕ, RawSlots rd σ wX wS wP rx rs rp := by
  have hT := total_lt MF
  obtain ⟨eX, eS, eP⟩ := regions_eq σ
  have hx : ∀ i, i < lg σ 2 → ∃ o,
      WindowAt rd (σ (.n (val% «main» "lx_table"))) (LXS σ) o (markE * gen ^ i) ∧
      Sig.XmssOut rd (σ (.n (val% «main» "lx_table")) * gen ^ o) (wX (gen ^ i :: rawXArgs σ)).1
        (wX (gen ^ i :: rawXArgs σ)).2 := fun i hi => by
    obtain ⟨o, h1, h2, h3⟩ := rawX_of_out hm (hX _ (MF.rawx i hi)) _ _ _ rfl
    exact ⟨o, ⟨atMostLog_le (by simp only [slotCells]; omega) MF.lxl h1, h2,
      claimAt_tops (LeanXmssClaim.canonical_toClaim _) (claimAt_of_xmssOut h3)⟩, h3⟩
  have hs : ∀ j, j < lg σ 5 → ∃ o,
      WindowAt rd (σ (.n (val% «main» "lean_sphincs_table"))) (LSS σ) o (markE * gen ^ (lg σ 2 + j)) ∧
      Sig.SphincsOut rd (σ (.n (val% «main» "lean_sphincs_table")) * gen ^ o) (tabsW σ)
        (wS (gen ^ j :: rawSArgs σ)).1.1 (wS (gen ^ j :: rawSArgs σ)).1.2 (wS (gen ^ j :: rawSArgs σ)).2 :=
      fun j hj => by
    obtain ⟨o, h1, h2, h3⟩ := rawS_of_out hm (hS _ (MF.raws j hj))
    rw [MF.spm, mul_assoc, ← pow_add] at h2
    exact ⟨o, ⟨atMostLog_le (by simp only [slotCells]; omega) MF.lsl h1, h2,
      claimAt_tops (LeanSphincsClaim.canonical_toClaim _) (claimAt_of_sphincsOut h3)⟩, h3⟩
  have hp : ∀ j, j < lg σ 8 → ∃ o,
      WindowAt rd (σ (.n (val% «main» "pc_table"))) (LPS σ) o (markE * gen ^ (lg σ 2 + lg σ 5 + j)) ∧
      RawPcsAt rd σ wP j o := fun j hj => by
    obtain ⟨o, nc, base, h1, h3, h4, hmk, hcall, hb0, hb1⟩ := MF.rawp j hj
    have hpre : Pcs.PcsPre rd [σ (.n (val% «main» "pc_table")) * gen ^ o, tabsW σ] := by
      rw [tabsW, word_winTab]; exact Pcs.pcsPre_of_exp MF.win MF.split
    obtain ⟨hr, hout⟩ := hP _ _ hcall hpre
    unfold Pcs.pcsRets at hr
    rw [MF.pcm, mul_assoc, ← pow_add] at hmk
    rw [loadHolds_gen_pow_iff, Nat.add_zero] at hb0
    rw [loadHolds_gen_pow_iff] at hb1
    exact ⟨o, ⟨atMostLog_le (by simp only [slotCells]; omega) MF.pcl h1, hmk, pcsOut_tops hout h3 h4⟩,
      nc, base, hout, (List.cons.inj hr).1, hb0, hb1⟩
  choose! rx hrx using hx
  choose! rs hrs using hs
  choose! rp hrp using hp
  exact ⟨rx, rs, rp, hrx, hrs, hrp⟩

/-! ## The writers' offsets and slots -/

/-- **The writers' offsets, each in its region's table**, in cells: the raw checks' at `rx`, `rs`, `rp`; child
`c`'s leanXMSS claim `j` at `px j`, its leanSPHINCS claim `j` at `ps j`, its leanPCS statement `j` at `pp j`. -/
noncomputable def pOf (σ : Val) (K : ℕ → KidRec) (rx rs rp : ℕ → ℕ) (m : ℕ) : ℕ :=
  if m < lg σ 2 then rx m else if m < lg σ 2 + lg σ 5 then rs (m - lg σ 2) else
  if m < lg σ 2 + lg σ 5 + lg σ 8 then rp (m - lg σ 2 - lg σ 5) else
  if m - (segsOf σ K).a ((segsOf σ K).kid m) < (K ((segsOf σ K).kid m)).ex then
    (K ((segsOf σ K).kid m)).px (m - (segsOf σ K).a ((segsOf σ K).kid m))
  else if m - (segsOf σ K).a ((segsOf σ K).kid m) <
      (K ((segsOf σ K).kid m)).ex + (K ((segsOf σ K).kid m)).es then
    (K ((segsOf σ K).kid m)).ps
      (m - (segsOf σ K).a ((segsOf σ K).kid m) - (K ((segsOf σ K).kid m)).ex)
  else (K ((segsOf σ K).kid m)).pp
    (m - (segsOf σ K).a ((segsOf σ K).kid m) - (K ((segsOf σ K).kid m)).ex -
      (K ((segsOf σ K).kid m)).es)

/-- **The writers' slots** on the tables' line. -/
noncomputable def slOf (σ : Val) (K : ℕ → KidRec) (rx rs rp : ℕ → ℕ) (m : ℕ) : ℕ :=
  lineSlot (segsOf σ K) (LXS σ) (LSS σ) (pOf σ K rx rs rp) m

section Slots

variable {rx rs rp : ℕ → ℕ}

theorem pOf_rx {m : ℕ} (h : m < lg σ 2) : pOf σ K rx rs rp m = rx m := by
  unfold pOf; rw [ite_pos' h]

theorem pOf_rs {m : ℕ} (h1 : lg σ 2 ≤ m) (h2 : m < lg σ 2 + lg σ 5) :
    pOf σ K rx rs rp m = rs (m - lg σ 2) := by
  unfold pOf; rw [ite_neg' (by omega), ite_pos' h2]

theorem pOf_rp {m : ℕ} (h1 : lg σ 2 + lg σ 5 ≤ m) (h2 : m < lg σ 2 + lg σ 5 + lg σ 8) :
    pOf σ K rx rs rp m = rp (m - lg σ 2 - lg σ 5) := by
  unfold pOf; rw [ite_neg' (by omega), ite_neg' (by omega), ite_pos' h2]

/-- The child of a writer in child `c`'s segment, past the raw writers. -/
theorem kid_seg {c m : ℕ} (hc : c < lg σ 9) (h1 : (segsOf σ K).a c ≤ m)
    (h2 : m < (segsOf σ K).a c + ((K c).ex + (K c).es + (K c).ep)) :
    (segsOf σ K).kid m = c ∧ lg σ 2 + lg σ 5 + lg σ 8 ≤ m :=
  ⟨(segsOf σ K).kid_eq (by rw [segsOf_NC]; exact hc) h1 h2,
    le_trans ((segsOf σ K).a0_le c) h1⟩

/-- Child `c`'s leanXMSS claim `j`'s offset. -/
theorem pOf_x {c j : ℕ} (hc : c < lg σ 9) (hj : j < (K c).ex) :
    pOf σ K rx rs rp ((segsOf σ K).a c + j) = (K c).px j := by
  obtain ⟨hk, h0⟩ := kid_seg (K := K) (m := (segsOf σ K).a c + j) hc (by omega) (by omega)
  unfold pOf
  rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), hk, ite_pos' (by omega),
    Nat.add_sub_cancel_left]

/-- Child `c`'s leanSPHINCS claim `j`'s offset. -/
theorem pOf_s {c j : ℕ} (hc : c < lg σ 9) (hj : j < (K c).es) :
    pOf σ K rx rs rp ((segsOf σ K).a c + (K c).ex + j) = (K c).ps j := by
  obtain ⟨hk, h0⟩ := kid_seg (K := K) (m := (segsOf σ K).a c + (K c).ex + j) hc (by omega) (by omega)
  unfold pOf
  rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), hk, ite_neg' (by omega),
    ite_pos' (by omega)]
  congr 1; omega

/-- Child `c`'s leanPCS statement `j`'s offset. -/
theorem pOf_p {c j : ℕ} (hc : c < lg σ 9) (hj : j < (K c).ep) :
    pOf σ K rx rs rp ((segsOf σ K).a c + (K c).ex + (K c).es + j) = (K c).pp j := by
  obtain ⟨hk, h0⟩ :=
    kid_seg (K := K) (m := (segsOf σ K).a c + (K c).ex + (K c).es + j) hc (by omega) (by omega)
  unfold pOf
  rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), hk, ite_neg' (by omega),
    ite_neg' (by omega)]
  congr 1; omega

/-- The regions of child `c`'s entries: its leanXMSS claims, its leanSPHINCS claims, its leanPCS
statements. -/
theorem region_entry {c j : ℕ} (hc : c < lg σ 9) :
    (j < (K c).ex → (segsOf σ K).region ((segsOf σ K).a c + j) = 0) ∧
      (j < (K c).es → (segsOf σ K).region ((segsOf σ K).a c + (K c).ex + j) = 1) ∧
      (j < (K c).ep → (segsOf σ K).region ((segsOf σ K).a c + (K c).ex + (K c).es + j) = 2) := by
  have hsucc : (segsOf σ K).a (c + 1) = (segsOf σ K).a c + ((K c).ex + (K c).es + (K c).ep) := rfl
  have hex : (segsOf σ K).ex c = (K c).ex := rfl
  have hes : (segsOf σ K).es c = (K c).es := rfl
  have hcN : c < (segsOf σ K).NC := hc
  refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
  · exact ((segsOf σ K).region_kid hcN (by omega) (by omega)).1.mpr (by omega)
  · exact ((segsOf σ K).region_kid hcN (by omega) (by omega)).2.1.mpr ⟨by omega, by omega⟩
  · exact ((segsOf σ K).region_kid hcN (by omega) (by omega)).2.2.mpr (by omega)

theorem slOf_rx {m : ℕ} (h : m < lg σ 2) : slOf σ K rx rs rp m = rx m / slotCells := by
  unfold slOf lineSlot
  rw [((segsOf σ K).region_raw m).1 h, pOf_rx h]
  exact Nat.zero_add _

theorem slOf_rs {m : ℕ} (h1 : lg σ 2 ≤ m) (h2 : m < lg σ 2 + lg σ 5) :
    slOf σ K rx rs rp m = LXS σ + rs (m - lg σ 2) / slotCells := by
  unfold slOf lineSlot
  rw [((segsOf σ K).region_raw m).2.1 h1 h2, pOf_rs h1 h2]
  rfl

theorem slOf_rp {m : ℕ} (h1 : lg σ 2 + lg σ 5 ≤ m) (h2 : m < lg σ 2 + lg σ 5 + lg σ 8) :
    slOf σ K rx rs rp m = LXS σ + LSS σ + rp (m - lg σ 2 - lg σ 5) / slotCells := by
  unfold slOf lineSlot
  rw [((segsOf σ K).region_raw m).2.2 h1 h2, pOf_rp h1 h2]
  rfl

/-- Child `c`'s leanXMSS claim `j`'s slot. -/
theorem slOf_x {c j : ℕ} (hc : c < lg σ 9) (hj : j < (K c).ex) :
    slOf σ K rx rs rp ((segsOf σ K).a c + j) = (K c).ox j := by
  unfold slOf lineSlot
  rw [(region_entry hc).1 hj, pOf_x hc hj]
  exact Nat.zero_add _

/-- Child `c`'s leanSPHINCS claim `j`'s slot. -/
theorem slOf_s {c j : ℕ} (hc : c < lg σ 9) (hj : j < (K c).es) :
    slOf σ K rx rs rp ((segsOf σ K).a c + (K c).ex + j) = LXS σ + (K c).os j := by
  unfold slOf lineSlot
  rw [(region_entry hc).2.1 hj, pOf_s hc hj]
  rfl

/-- Child `c`'s leanPCS statement `j`'s slot. -/
theorem slOf_p {c j : ℕ} (hc : c < lg σ 9) (hj : j < (K c).ep) :
    slOf σ K rx rs rp ((segsOf σ K).a c + (K c).ex + (K c).es + j) = LXS σ + LSS σ + (K c).op j := by
  unfold slOf lineSlot
  rw [(region_entry hc).2.2 hj, pOf_p hc hj]
  rfl

end Slots

/-! ## The children's windows -/

/-- A child's base is the running count before it. -/
theorem kid_base (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {c : ℕ}
    (hc : c < lg σ 9) : (K c).base = markE * gen ^ (segsOf σ K).a c :=
  loadHolds_unique (hK c hc).base (written_eq MF hK c (by omega))

/-- **An entry of a child's list is a window of its table**: the table has `L` slots and the list's first
mark is `MARK · g^b`. Entry `j`'s window holds the list's first mark along a gap walk, else `b + j`. -/
theorem kidList_w {table base limit d0 d1 : E} {n : ℕ} {mono : Bool} {o : ℕ → ℕ} {cells : List E}
    (hl : KidList rd table base limit n mono o cells d0 d1) {L b : ℕ}
    (hL : L < 2 ^ 33) (hlim : limit = gen ^ L) (hbase : base = markE * gen ^ b) {j : ℕ} (hj : j < n) :
    WindowAt rd table L (o j) (markE * gen ^ (if mono then b else b + j)) := by
  obtain ⟨hbl, hld, hc⟩ := hl.entry j hj
  refine ⟨slotFits_le hL hlim hbl, ?_, fun i hi => ⟨_, hc i hi, limb2_getD hl.tops _⟩⟩
  rw [hbase, mul_assoc, ← pow_add] at hld
  cases mono <;> simpa using hld

/-- **Child `c`'s leanXMSS claim `j`**: its window of the leanXMSS table, holding its writer's mark. -/
theorem kid_wx (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {c j : ℕ}
    (hc : c < lg σ 9) (hj : j < (K c).ex) :
    WindowAt rd (σ (.n (val% «main» "lx_table"))) (LXS σ) ((K c).px j)
      (markE * gen ^ (segsOf σ K).wmark ((segsOf σ K).a c + j)) := by
  have hT := total_lt MF
  obtain ⟨eX, eS, eP⟩ := regions_eq σ
  have h := kidList_w (hK c hc).xlist (show LXS σ < 2 ^ 33 by omega) MF.lxs (kid_base MF hK hc) hj
  rw [(segsOf σ K).wmark_x (by rw [segsOf_NC]; exact hc) (by omega) (by rw [segsOf_ex]; omega),
    segsOf_mx]
  exact h

/-- **Child `c`'s leanSPHINCS claim `j`**: its window of the leanSPHINCS table, holding its writer's mark. -/
theorem kid_ws (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {c j : ℕ}
    (hc : c < lg σ 9) (hj : j < (K c).es) :
    WindowAt rd (σ (.n (val% «main» "lean_sphincs_table"))) (LSS σ) ((K c).ps j)
      (markE * gen ^ (segsOf σ K).wmark ((segsOf σ K).a c + (K c).ex + j)) := by
  have hT := total_lt MF
  obtain ⟨eX, eS, eP⟩ := regions_eq σ
  have h := kidList_w (b := (segsOf σ K).a c + (K c).ex) (hK c hc).slist (show LSS σ < 2 ^ 33 by omega)
    MF.lss (by rw [kid_base MF hK hc, pow_add, mul_assoc]) hj
  rw [(segsOf σ K).wmark_s (by rw [segsOf_NC]; exact hc) (by rw [segsOf_ex]; omega)
    (by rw [segsOf_ex, segsOf_es]; omega), segsOf_ms, segsOf_ex]
  exact h

/-- **Child `c`'s leanPCS statement `j`**: its window of the leanPCS table, holding its writer's mark. -/
theorem kid_wp (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {c j : ℕ}
    (hc : c < lg σ 9) (hj : j < (K c).ep) :
    WindowAt rd (σ (.n (val% «main» "pc_table"))) (LPS σ) ((K c).pp j)
      (markE * gen ^ (segsOf σ K).wmark ((segsOf σ K).a c + (K c).ex + (K c).es + j)) := by
  have hT := total_lt MF
  obtain ⟨eX, eS, eP⟩ := regions_eq σ
  have h := kidList_w (b := (segsOf σ K).a c + (K c).ex + (K c).es) (hK c hc).plist
    (show LPS σ < 2 ^ 33 by omega) MF.pcs
    (by rw [kid_base MF hK hc, pow_add, pow_add]; simp only [mul_assoc]) hj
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

/-- **The writers' windows on the claim tables.** -/
theorem windows (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP rx rs rp) :
    Windows rd (σ (.n (val% «main» "lx_table"))) (σ (.n (val% «main» "lean_sphincs_table")))
      (σ (.n (val% «main» "pc_table"))) (segsOf σ K) (LXS σ) (LSS σ) (LPS σ) (pOf σ K rx rs rp) := by
  have hT := total_lt MF
  have htot : (segsOf σ K).a (segsOf σ K).NC = LXS σ + LSS σ + LPS σ := by
    rw [segsOf_NC]; exact a_total MF hK
  have hraws : (segsOf σ K).raws = lg σ 2 + lg σ 5 + lg σ 8 := rfl
  have hNC : ∀ {c : ℕ}, c < lg σ 9 → c < (segsOf σ K).NC := fun h => h
  have hsucc : ∀ c, (segsOf σ K).a (c + 1) = (segsOf σ K).a c + ((K c).ex + (K c).es + (K c).ep) := fun _ => rfl
  refine ⟨fun m hm => ?_, fun m₁ m₂ h12 hm₂ heq => ?_, htot, by omega⟩
  · -- each writer's window, in its region's table
    obtain ⟨r0, r1, r2⟩ := (segsOf σ K).region_raw m
    rcases writer_cases MF hK hm with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨c, hc, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩⟩
    · rw [r0 h, pOf_rx h, (segsOf σ K).wmark_raw (by omega)]
      exact (hR.x m h).1
    · rw [r1 h1 h2, pOf_rs h1 h2, (segsOf σ K).wmark_raw (by omega)]
      have := (hR.s (m - lg σ 2) (by omega)).1
      rwa [show lg σ 2 + (m - lg σ 2) = m by omega] at this
    · rw [r2 h1 h2, pOf_rp h1 h2, (segsOf σ K).wmark_raw (by omega)]
      have := (hR.p (m - lg σ 2 - lg σ 5) (by omega)).1
      rwa [show lg σ 2 + lg σ 5 + (m - lg σ 2 - lg σ 5) = m by omega] at this
    · rw [(region_entry hc).1 hj, pOf_x hc hj]; exact kid_wx MF hK hc hj
    · rw [(region_entry hc).2.1 hj, pOf_s hc hj]; exact kid_ws MF hK hc hj
    · rw [(region_entry hc).2.2 hj, pOf_p hc hj]; exact kid_wp MF hK hc hj
  · -- one mark, a gap-walked list: offsets a slot apart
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
        rw [pOf_x hc (by omega), pOf_x hc hj]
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
        rw [pOf_s hc (by omega), pOf_s hc hj]
        exact (hK c hc).slist.mono hmono i j (by omega) hj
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
        rw [pOf_p hc (by omega), pOf_p hc hj]
        exact (hK c hc).plist.mono hmono i j (by omega) hj

/-- The writers of `main`'s claim tables, in slots (`writers`). -/
abbrev MainWriters (rd : Reader) (σ : Val) (K : ℕ → KidRec) (rx rs rp : ℕ → ℕ) : Prop :=
  Writers rd (σ (.n (val% «main» "lx_table"))) (σ (.n (val% «main» "lean_sphincs_table")))
    (σ (.n (val% «main» "pc_table"))) (segsOf σ K) (LXS σ) (LSS σ) (LPS σ) (slOf σ K rx rs rp)

/-- **The writers in slots.** -/
theorem writers (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP rx rs rp) :
    MainWriters rd σ K rx rs rp :=
  (windows MF hK hR).writers

/-- A child's segment lies among the writers. -/
theorem kid_seg_lt (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {c : ℕ}
    (hc : c < lg σ 9) :
    (segsOf σ K).a c + ((K c).ex + (K c).es + (K c).ep) ≤ LXS σ + LSS σ + LPS σ := by
  have h := (segsOf σ K).a_mono (show c + 1 ≤ lg σ 9 by omega)
  rwa [a_total MF hK] at h

/-- The raw writers are among the writers. -/
theorem raws_le (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) :
    lg σ 2 + lg σ 5 + lg σ 8 ≤ LXS σ + LSS σ + LPS σ := by
  have h := (segsOf σ K).a_mono (Nat.zero_le (lg σ 9))
  rwa [a_total MF hK] at h

/-- **A child's leanXMSS claims in slots**: claim `j`'s offset is its slot's. -/
theorem kid_px (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP rx rs rp) {c j : ℕ} (hc : c < lg σ 9) (hj : j < (K c).ex) :
    slotCells * (K c).ox j = (K c).px j := by
  have := (windows MF hK hR).dvd (m := (segsOf σ K).a c + j) (by have := kid_seg_lt MF hK hc; omega)
  rwa [pOf_x hc hj] at this

/-- **A child's leanSPHINCS claims in slots.** -/
theorem kid_ps (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP rx rs rp) {c j : ℕ} (hc : c < lg σ 9) (hj : j < (K c).es) :
    slotCells * (K c).os j = (K c).ps j := by
  have := (windows MF hK hR).dvd (m := (segsOf σ K).a c + (K c).ex + j)
    (by have := kid_seg_lt MF hK hc; omega)
  rwa [pOf_s hc hj] at this

/-- **A child's leanPCS statements in slots.** -/
theorem kid_pp (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP rx rs rp) {c j : ℕ} (hc : c < lg σ 9) (hj : j < (K c).ep) :
    slotCells * (K c).op j = (K c).pp j := by
  have := (windows MF hK hR).dvd (m := (segsOf σ K).a c + (K c).ex + (K c).es + j)
    (by have := kid_seg_lt MF hK hc; omega)
  rwa [pOf_p hc hj] at this

/-- **A raw leanXMSS signature's offset is its slot's.** -/
theorem raw_px (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP rx rs rp) {j : ℕ} (hj : j < lg σ 2) :
    slotCells * slOf σ K rx rs rp j = rx j := by
  have := (windows MF hK hR).dvd (m := j) (by have := raws_le MF hK; omega)
  rwa [pOf_rx hj, ← slOf_rx (K := K) (rs := rs) (rp := rp) hj] at this

/-- **A raw leanSPHINCS signature's offset is its slot's**, past the leanXMSS region. -/
theorem raw_ps (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP rx rs rp) {j : ℕ} (hj : j < lg σ 5) :
    slotCells * (slOf σ K rx rs rp (lg σ 2 + j) - LXS σ) = rs j := by
  have := (windows MF hK hR).dvd (m := lg σ 2 + j) (by have := raws_le MF hK; omega)
  rw [pOf_rs (by omega) (by omega), Nat.add_sub_cancel_left] at this
  rwa [slOf_rs (by omega) (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

/-- **A raw leanPCS statement's offset is its slot's**, past the leanXMSS and leanSPHINCS regions. -/
theorem raw_pp (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 9, KidOk C rd σ c (K c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP rx rs rp) {j : ℕ} (hj : j < lg σ 8) :
    slotCells * (slOf σ K rx rs rp (lg σ 2 + lg σ 5 + j) - (LXS σ + LSS σ)) = rp j := by
  have := (windows MF hK hR).dvd (m := lg σ 2 + lg σ 5 + j) (by have := raws_le MF hK; omega)
  rw [pOf_rp (by omega) (by omega), show lg σ 2 + lg σ 5 + j - lg σ 2 - lg σ 5 = j by omega] at this
  rwa [slOf_rp (by omega) (by omega), show lg σ 2 + lg σ 5 + j - lg σ 2 - lg σ 5 = j by omega,
    Nat.add_sub_cancel_left]

end
end LeanVM.Guest.B1.Main
