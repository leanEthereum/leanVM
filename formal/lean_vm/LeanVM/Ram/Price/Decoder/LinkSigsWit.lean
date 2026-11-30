module

public import LeanVM.Ram.Price.Decoder.LinkSigsKids
public import LeanVM.Ram.Price.Decoder.LinkSigsSphincs
public import LeanVM.Ram.Price.Decoder.LinkSigsDa

/-!
# Compiled prices: `main`'s witness

The witness (`decWitR`, `Guest/DecodeR/Decode2.lean`): the children (`kids_le`), the raw leanXMSS
and leanSPHINCS signatures, each a claim and a signature off its frame (`rawXmss_le`,
`rawSphincs_le`), the direct DA check (`daOpt_le`), the batching's hints (`aggHints_le`):
**`decWit_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Verifier
open LeanVM.Cost (PrimitiveOperation)

@[expose] public section

variable {d : Dict} {κ : ℕ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {Dl : ℕ}

/-! ## The raw signatures -/

/-- **The raw leanXMSS signatures of the marks `j, j + 1, …`**, `n` of them: each its slot by
search, its claim, its signature off `main_loop2`'s frame (a key of `56` words). -/
theorem rawXmss_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : SmallTabs T) {lanes : List ℕ}
    (hl : ∀ x ∈ lanes, x < 2 ^ 64) (L : MemoryImage κ) {tx : Array ℕ × Array ℕ}
    (hx : Region tx) {la : List E} (hla : la.length = 55) (lx : K) :
    ∀ (n : ℕ) (x : E) (j : ℕ), j + n < 2 ^ 64 →
      rawXmssR.c0.price T lanes d L tx la lx n x j ≤ n * 7074053 + 76
  | 0, x, j, _ => by
    rw [rawXmssR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, x, j, hn => by
    have ih := rawXmss_le h hT hl L hx hla lx n (x * gen) (j + 1) (by omega)
    have hs := slotIn_lt hx j
    have := slotIn_le hx.marks tx.2 (e := j) (by omega)
    have := powSq_le g 42 (4 * LeanVM.Guest.Fast.slotIn tx.1 tx.2 j) (by omega) (by omega)
    have := xmssAt_le h L (lx * addressOfIndex (4 * LeanVM.Guest.Fast.slotIn tx.1 tx.2 j))
    have := fr_le h 41 (x :: la) [] (w := 56) (by simp [hla]) (by omega)
    have := xmssSig_le h hT hl L (frR d 41 (x :: la) [])
    rw [rawXmssR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.mul_succ]
    omega

/-- **The raw leanSPHINCS signatures of the marks `m + j, …`**, `n` of them: each its slot by
search, its claim, its signature off `verify_sig_lean_sphincs`' frame. -/
theorem rawSphincs_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : SmallTabs T)
    {lanes : List ℕ} (hl : ∀ x ∈ lanes, x < 2 ^ 64) (L : MemoryImage κ)
    {ts : Array ℕ × Array ℕ} (hs : Region ts) (ls bb : E) {m : ℕ} (hm : m < 2 ^ 62) :
    ∀ (n j : ℕ), j + n < 2 ^ 62 →
      rawSphincsR.c0.price T lanes d L ts ls bb m n j ≤ n * 19484821 + 76
  | 0, j, _ => by
    rw [rawSphincsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, j, hn => by
    have ih := rawSphincs_le h hT hl L hs ls bb hm n (j + 1) (by omega)
    have hs' := slotIn_lt hs (m + j)
    have := slotIn_le hs.marks ts.2 (e := m + j) (by omega)
    have := powSq_le g 42 (4 * LeanVM.Guest.Fast.slotIn ts.1 ts.2 (m + j)) (by omega) (by omega)
    have := powSqE_le gen 42 (4 * LeanVM.Guest.Fast.slotIn ts.1 ts.2 (m + j)) (by omega)
      (by omega)
    have := sphincsAt_le h L
      (ls.limb 0 * addressOfIndex (4 * LeanVM.Guest.Fast.slotIn ts.1 ts.2 (m + j)))
    have := fr_le h 21 [ls * gen ^ (4 * LeanVM.Guest.Fast.slotIn ts.1 ts.2 (m + j)), bb] []
      (w := 2) rfl (by omega)
    have := sphincsSig_le h hT hl L
      (frR d 21 [ls * gen ^ (4 * LeanVM.Guest.Fast.slotIn ts.1 ts.2 (m + j)), bb] [])
    rw [rawSphincsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.mul_succ]
    omega

/-! ## The direct DA check, the hints -/

/-- **The direct DA check**, if `main` asks for it: its claim, its matrix off `da_verify`'s
frame. -/
theorem daOpt_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : SmallTabs T)
    (L : MemoryImage κ) : daOptRC.price T d L dl₀ pdl₀ ≤ 7361961962 + 2 * Dl := by
  have hmw : ∀ k, k < 2 ^ 64 → mwC.price T d L k ≤ 12432 := fun k hk ↦ mw_le h hT.main L hk
  have := gLogR_le h (mw T d L 7)
  have := gLogR_lt d dl₀ (mw T d L 7)
  have := fr_le h 30 [mw T d L 61] [mw T d L 380, mw T d L 381, mw T d L 382] (w := 4) rfl
    (by omega)
  have := dvWit_le h hT L (frR d 30 [mw T d L 61] [mw T d L 380, mw T d L 381, mw T d L 382])
  have := digestOfCells_le (mw T d L 380) (mw T d L 381)
  have := op_le_word' (o := .equal) (a := gLogR d dl₀ (mw T d L 7)) (b := 1) (by omega)
    (by omega) (by decide)
  rw [daOptRC.price_eq]
  bound_by [hmw]
  generalize op .equal (gLogR d dl₀ (mw T d L 7)) 1 = y at *
  generalize gLogR d dl₀ (mw T d L 7) = g7 at *
  by_cases hg : g7 = 1
  · simp only [hg, ↓reduceIte]
    link_norm
    omega
  · simp only [hg, ↓reduceIte]
    link_norm
    omega

/-- The sumcheck's `23` rounds off the words. -/
theorem aggRounds_le (ws : Array E) : aggRoundsR.c0.price ws ≤ 23668 := by
  have hm : ∀ f : ℕ → E × E, List.map.c0.price f (fun k ↦ aggRoundsR.c0.lam0.price ws k + capture 1)
      (List.range 23) ≤ 23 * (139 + Ext.step) + (case + body) := fun f ↦ by
    simpa using map_le_mem f (fun k ↦ aggRoundsR.c0.lam0.price ws k + capture 1) (c := 139)
      (List.range 23) fun k hk ↦ by
        have := List.mem_range.1 hk
        rw [aggRoundsR.c0.lam0.price_eq]
        bound_ops
        link_norm
        omega
  rw [aggRoundsR.c0.price_eq]
  bound_by [hm, rangeLoop_le']
  link_norm
  omega

/-- **The batching's hints off `aggregate_claims`' frame**: `47` words, the rounds. -/
theorem aggHints_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : SmallTabs T)
    (L : MemoryImage κ) (fo : Option K) : aggHintsRC.price T d L fo ≤ 126706 := by
  have hfr : ∀ fo k, fwRC.price d L fo (siteAt T.aggWords k) ≤ 12062 := fun fo k ↦
    fwR_le h L fo (siteAt_lt T.aggWords k)
  have hs : ∀ k, k < 2 ^ 64 → siteAt.c0.price T.aggWords k ≤ 176 := fun k hk ↦
    siteAt_le hT.aggWords hk
  have := wordsFromR_le h L 47 ((fwR d L fo (siteAt T.aggWords 0)).limb 0) (by omega)
  rw [aggHintsRC.price_eq]
  bound_by [hfr, hs, aggRounds_le]
  have hlen : (wordsFromR d L ((fwR d L fo (siteAt T.aggWords 0)).limb 0) 47).length = 47 := by
    rw [wordsFromR_eq, LeanVM.Guest.Fast.wordsFrom_eq]; simp
  rw [hlen]
  link_norm
  omega

/-! ## The regions' tables -/

theorem arr_getD_lt {l : List ℕ} {b : ℕ} (hb : 0 < b) (h : ∀ x ∈ l, x < b) (i : ℕ) :
    l.toArray.getD i 0 < b := by
  unfold Array.getD
  split
  · exact h _ (List.getElem_mem (l := l) (by simpa using ‹_›))
  · exact hb

/-- **A region's coverage table**: its marks below `2^64`, fewer than `2^34`; its slots below
`2^34`. -/
theorem region_coverTable {mk : ℕ → ℕ} {len : ℕ} (hmk : ∀ s, mk s < 2 ^ 64) (hlen : len < 2 ^ 34) :
    Region (LeanVM.Guest.Fast.coverTable (LeanVM.Guest.Fast.regionPairs mk len)) := by
  have hp := LeanVM.Guest.Fast.coverKeys_perm mk len
  have hmem : ∀ p ∈ LeanVM.Guest.Fast.coverKeys (LeanVM.Guest.Fast.regionPairs mk len),
      p.1 < 2 ^ 64 ∧ p.2 < len := fun p hp' ↦ by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (hp.subset hp')
    exact ⟨hmk s, List.mem_range.1 hs⟩
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · refine arr_getD_lt (by positivity) (fun x hx ↦ ?_) i
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
    exact (hmem p hp').1
  · have := hp.length_eq
    simp only [LeanVM.Guest.Fast.coverTable, List.size_toArray, List.length_map,
      LeanVM.Guest.Fast.regionPairs, List.length_range] at this ⊢
    omega
  · refine arr_getD_lt (by positivity) (fun x hx ↦ ?_) i
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
    have := (hmem p hp').2
    omega

/-- **The regions' tables `regionsR` builds**, each a region. -/
theorem regionsR_region (T : CellTabs) {κ : ℕ} (L : MemoryImage κ) :
    Region (regionsR T d L dl₀).1 ∧ Region (regionsR T d L dl₀).2 := by
  have hms : ∀ (n i : ℕ), (marksR T d L dl₀ n).getD i 0 < 2 ^ 64 := fun n i ↦ by
    refine arr_getD_lt (by positivity) (fun x hx ↦ ?_) i
    rw [gLogList_eq] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    have := gLogR_lt d dl₀ y
    omega
  exact ⟨region_coverTable (fun s ↦ hms _ _) (gLogR_lt _ _ _),
    region_coverTable (fun s ↦ hms _ _) (gLogR_lt _ _ _)⟩

/-! ## The witness -/

@[simp] theorem length_l2ArgsR (T : CellTabs) {κ : ℕ} (L : MemoryImage κ) :
    (l2ArgsR T d L).length = 55 := by
  simp [l2ArgsR, mwList, length_fwList]

/-- `main_loop2`'s arguments after its counter: `55` of `main`'s words. -/
theorem l2Args_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : SmallTabs T)
    (L : MemoryImage κ) : l2ArgsR.c0.price T d L ≤ 754800 := by
  have hm : ∀ f : ℕ → ℕ, List.map.c0.price f (fun j ↦ l2ArgsR.c0.lam0.price j + capture 0)
      (List.range 51) ≤ 51 * (0 + Ext.step) + (case + body) := fun f ↦ by
    simpa using map_le_mem f (fun j ↦ l2ArgsR.c0.lam0.price j + capture 0) (c := 0)
      (List.range 51) fun j hj ↦ by
        have := List.mem_range.1 hj
        rw [l2ArgsR.c0.lam0.price_eq]
        bound_ops
        link_norm
        omega
  have := mwList_le h hT.main L ([2, 22, 59, 47] ++ (List.range 51).map fun j ↦ 318 + j)
    fun k hk ↦ by simp at hk; omega
  rw [l2ArgsR.c0.price_eq]
  bound_by [hm, rangeLoop_le', append_le]
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil] at *
  link_norm
  omega

@[simp] theorem length_kidsR (T : CellTabs) (W : LeanVM.Guest.Fast.WhirTabs) {κ : ℕ}
    (L : MemoryImage κ) (tx ts : Array ℕ × Array ℕ) :
    ∀ n c, (kidsR T W d L dl₀ tx ts n c).length = n
  | 0, _ => rfl
  | n + 1, c => congrArg (· + 1) (length_kidsR T W L tx ts n (c + 1))

@[simp] theorem length_rawXmssR (T : CellTabs) (lanes : List ℕ) {κ : ℕ} (L : MemoryImage κ)
    (tx : Array ℕ × Array ℕ) (la : List E) (lx : K) :
    ∀ n x j, (rawXmssR T lanes d L tx la lx n x j).length = n
  | 0, _, _ => rfl
  | n + 1, _, _ => congrArg (· + 1) (length_rawXmssR T lanes L tx la lx n _ _)

@[simp] theorem length_rawSphincsR (T : CellTabs) (lanes : List ℕ) {κ : ℕ}
    (L : MemoryImage κ) (ts : Array ℕ × Array ℕ) (ls bb : E) (m : ℕ) :
    ∀ n j, (rawSphincsR T lanes d L ts ls bb m n j).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg (· + 1) (length_rawSphincsR T lanes L ts ls bb m n _)

/-- **`main`'s witness**, off the regions' tables (`regionsR`, at most `Rg`) and the children's
proofs (`vsPiR`, at most `Vs`): linear in its children, their claims and its raw signatures. -/
theorem decWit_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : SmallTabs T)
    {W : LeanVM.Guest.Fast.WhirTabs} (hl : ∀ x ∈ W.lanes, x < 2 ^ 64) (L : MemoryImage κ)
    {Vs Rg : ℕ} (hvs : ∀ fo, vsPiRC.price T W d L dl₀ pdl₀ fo ≤ Vs)
    (hrg : regionsRC.price T d L dl₀ pdl₀ ≤ Rg) :
    decWitRC.price T W d L dl₀ pdl₀ ≤
      Rg + kidClaims (decWitR T W d L dl₀).children * 53463 +
        (decWitR T W d L dl₀).children.length * (875768 + 2 * Dl + Vs) +
        (decWitR T W d L dl₀).xmssSignatures.length * 7074053 +
        (decWitR T W d L dl₀).sphincsSignatures.length * 19484821 + 7363010238 + 5 * Dl := by
  obtain ⟨hrx, hrs⟩ := regionsR_region (d := d) (dl₀ := dl₀) T L
  have hmw : ∀ k, k < 2 ^ 64 → mwC.price T d L k ≤ 12432 := fun k hk ↦ mw_le h hT.main L hk
  have hgl : ∀ x, gLogRC.price d dl₀ pdl₀ x ≤ 520 + Dl := gLogR_le h
  have h6 := gLogR_lt d dl₀ (mw T d L 6)
  have h2 := gLogR_lt d dl₀ (mw T d L 2)
  have h5 := gLogR_lt d dl₀ (mw T d L 5)
  have := kids_le h hT L hvs hrx hrs (gLogR d dl₀ (mw T d L 6)) 0 (by omega)
  have := rawXmss_le h hT hl L hrx (length_l2ArgsR (d := d) T L) ((mw T d L 47).limb 0)
    (gLogR d dl₀ (mw T d L 2)) 1 0 (by omega)
  have := rawSphincs_le h hT hl L hrs (mw T d L 48) (mw T d L 61) (m := gLogR d dl₀ (mw T d L 2))
    (by omega) (gLogR d dl₀ (mw T d L 5)) 0 (by omega)
  have := daOpt_le h hT L
  have := l2Args_le h hT L
  have := mwList_le h hT.main L [6, 393, 394, 395, 416, 444] (by simp)
  have := fr_le h 38 (mwList T d L [6, 393, 394, 395, 416, 444]) [] (w := 6)
    (by simp [mwList, length_fwList]) (by omega)
  have := aggHints_le h hT L (frR d 38 (mwList T d L [6, 393, 394, 395, 416, 444]) [])
  rw [decWitRC.price_eq]
  bound_by [hmw, hgl]
  simp only [decWitR, length_kidsR, length_rawXmssR, length_rawSphincsR, List.length_cons,
    List.length_nil] at *
  generalize n6 : (gLogR d dl₀ (mw T d L 6)) * (875768 + 2 * Dl + Vs) = Y at *
  link_norm
  omega


/-- The witness's sizes, each at most `2^κ`: its children, their claims, its raw signatures. -/
structure WitSize (w : Node.NodeWitness) (κ : ℕ) : Prop where
  children : w.children.length ≤ 2 ^ κ
  claims : kidClaims w.children ≤ 2 ^ κ
  xmss : w.xmssSignatures.length ≤ 2 ^ κ
  sphincs : w.sphincsSignatures.length ≤ 2 ^ κ

/-- **`main`'s witness on the sites' cells**, its sizes at most `2^κ`: at most
`Rg + 7363010238 + (27488105 + Vs)·2^κ` and `Dl` for each of `5 + 2·2^κ` fallback logarithms. -/
theorem decWit_cellTabs_le (h : Reads d κ dl₀ pdl₀ Dl) (L : MemoryImage κ) {Vs Rg : ℕ}
    (hvs : ∀ fo, vsPiRC.price cellTabs LeanVM.Guest.Fast.whirTabs d L dl₀ pdl₀ fo ≤ Vs)
    (hrg : regionsRC.price cellTabs d L dl₀ pdl₀ ≤ Rg)
    (hw : WitSize (decWitR cellTabs LeanVM.Guest.Fast.whirTabs d L dl₀) κ) :
    decWitRC.price cellTabs LeanVM.Guest.Fast.whirTabs d L dl₀ pdl₀ ≤
      Rg + 7363010238 + (27488105 + Vs) * 2 ^ κ + Dl * (5 + 2 * 2 ^ κ) := by
  have := decWit_le h cellTabs_small (W := LeanVM.Guest.Fast.whirTabs) gLanes_lt L hvs hrg
  obtain ⟨h1, h2, h3, h4⟩ := hw
  generalize 2 ^ κ = N at *
  generalize (decWitR cellTabs LeanVM.Guest.Fast.whirTabs d L dl₀).children.length = a at *
  generalize kidClaims (decWitR cellTabs LeanVM.Guest.Fast.whirTabs d L dl₀).children = b at *
  generalize (decWitR cellTabs LeanVM.Guest.Fast.whirTabs d L dl₀).xmssSignatures.length = c at *
  generalize (decWitR cellTabs LeanVM.Guest.Fast.whirTabs d L dl₀).sphincsSignatures.length = e
    at *
  have := Nat.mul_le_mul_right (875768 + 2 * Dl + Vs) h1
  have := Nat.mul_le_mul_right 53463 h2
  have := Nat.mul_le_mul_right 7074053 h3
  have := Nat.mul_le_mul_right 19484821 h4
  nlinarith

end

end LeanVM.Ram.Price.Dec
