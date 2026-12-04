/-
  Guest.Functions.Opening.QueriesPlacedDP

  `opening_queries` is `CompleteAtEP`: its pops are its queries' rows and siblings, query by query.
-/

module

public import Guest.Functions.Opening.QueriesPlacedP3
public import Guest.Functions.Opening.QueriesPlacedD1
public import Guest.Functions.Main.CompleteP
public import Guest.Functions.Place.HelperAtP

/-!
# `opening_queries`, `CompleteAtEP`

From `oqMain1_placedP`, `oqMain0_placedP`, the call's honest data in the caller's words (`OqStatic`,
`OqLinReg`, `OqLinMem`) and its chain buffer its own layout (`oqChainVals`).

* `flatMap_range_pairs`: an odd first then pairs is the queries in order;
* `oqPops`: the call's entries, its queries' `oqQE` in order;
* `oqMain1_completeAtEP`, `oqMain0_completeAtEP`: the function pops `oqPops` on every memory, by a
  tree of exactly `fs name + (N + 1) + (N·fs loop + fs (tailKey loop))` words (`CompleteAtEP`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Pcs.Verifier Common Common.Parameters
open LeanVM.Guest.Functions.Main (MemL RegionL)

@[expose] public section

/-- **The call's entries**: its `Q` queries' in order. -/
def oqPops (s : Oq) (W : ℕ → QW) (Q : ℕ) : List Pop := (List.range Q).flatMap fun k => oqQE s (W k)

theorem flatMap_range_pairs {α : Type} (f : ℕ → List α) {odd : ℕ} (hodd : odd ≤ 1) : ∀ N : ℕ,
    (List.range (odd + 2 * N)).flatMap f =
      (if odd = 1 then f 0 else []) ++ (List.range N).flatMap fun j => f (odd + 2 * j) ++ f (odd + 2 * j + 1)
  | 0 => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hodd with rfl | rfl
    · rfl
    · simp
  | N + 1 => by
    rw [show odd + 2 * (N + 1) = odd + 2 * N + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.flatMap_append, List.flatMap_append, flatMap_range_pairs f hodd N, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- **`opening_queries` at level 0 is `CompleteAtEP`**: it pops its queries' entries in order, by a
tree of exactly its bound. -/
theorem oqMain1_completeAtEP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ)
    {s : Oq} (hs : s.RowShape) (hfin : s.FinOk) (hb1 : s.base = 1) {cd odd : ℕ} (hcd : 1 ≤ cd)
    (hodd : odd ≤ 1) {name loop : FnId} {fm fl : Fn}
    (hfm : coreProgram.find? name = some fm) (hpm : fm.params = oqMainParams)
    (hbm : fm.body = oqMainT s loop)
    (hfl : coreProgram.find? loop = some fl) (hpl : fl.params = oqLoopParams)
    (hbl : fl.body = oqLoop1T s loop) (hlp : coreProgram.loop loop = true)
    {Lin : Main.Layout} {N : ℕ} (hN : N + 1 < ordG) {ecap eflags ecoefs ehs epos eqp : ℕ}
    {lamInv : E} {rounds : List FoldRound} {hsv : List E} (hrl : rounds.length = s.folds)
    (hhl : s.final = 1 → hsv.length = s.nHs) {eb qs : ℕ → ℕ} {rows : ℕ → List K}
    {sibs : ℕ → List Digest256}
    (hst : OqStatic s cd rounds hsv qs rows sibs (odd + 2 * N))
    (hreg : OqLinReg (RegionL Lin) s cd ecap eflags ecoefs ehs epos eqp eb qs (odd + 2 * N))
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin →
      OqLinMem rd s cd (ofK (Common.Parameters.addressOfIndex ecap)) (ofK (Common.Parameters.addressOfIndex eflags))
        (ofK (Common.Parameters.addressOfIndex ecoefs)) (ofK (Common.Parameters.addressOfIndex ehs))
        (ofK (Common.Parameters.addressOfIndex epos)) (ofK (Common.Parameters.addressOfIndex eqp)) rounds hsv eb
        qs rows sibs (odd + 2 * N)) :
    CompleteAtEP fs cert κ name Lin
      [ofK (Common.Parameters.addressOfIndex ecap), ofK (Common.Parameters.addressOfIndex eflags), lamInv,
        ofK (Common.Parameters.addressOfIndex ecoefs), ofK (Common.Parameters.addressOfIndex ehs),
        ofK (Common.Parameters.addressOfIndex epos), ofK (Common.Parameters.addressOfIndex eqp), gen ^ N, gen ^ odd]
      (Returns [if s.final = 1 then 0 else
        oqChain odd s.base lamInv (fun k ↦ foldRow (lanesOf s.base (rows k)) (K.ofBits (qs k)) rounds) N])
      (fs name + (N + 1) + (N * fs loop + fs (tailKey loop)))
      (fun _ => oqPops s (oqW qs rows sibs) (odd + 2 * N)) := by
  refine CompleteAtEP.of_eq fun fp ↦ ?_
  set W := oqW qs rows sibs with hWd
  set ds : ℕ → E := fun k ↦ oqResV s rounds (W k) with hds
  obtain ⟨chainL, hchainL⟩ : ∃ L : Main.Layout,
      L = [(fp + fs name, oqChainVals odd s.base lamInv ds N)] := ⟨_, rfl⟩
  have wChain : Within chainL (fp + fs name) (N + 1) := by
    intro x hx
    simp only [hchainL, List.mem_singleton] at hx
    subst hx
    simp [oqChainVals]
  set n := fs name + (N + 1) + (N * fs loop + fs (tailKey loop)) with hn
  have wAll : Within chainL fp n := wChain.mono (by omega) (by omega)
  have dAll : DisjL chainL := by rw [hchainL]; exact List.pairwise_singleton _ _
  refine ⟨n, chainL, _, [], ⟨rfl, rfl⟩, by simpa using wAll, by simpa using dAll, rfl,
    fun rd hlow hm ↦ ?_⟩
  rw [List.nil_append, Main.memL_append] at hm
  obtain ⟨hmChain, hmLin⟩ := hm
  have hk := hmem rd hlow hmLin
  have hch : ∀ i ≤ N, LoadHolds rd (ofK (Common.Parameters.addressOfIndex (fp + fs name))) i
      (oqChain odd s.base lamInv ds i) := by
    intro i hi
    have := hmChain (fp + fs name, oqChainVals odd s.base lamInv ds N) (by rw [hchainL]; simp) i
      (by simp [oqChainVals]; omega)
    simpa [oqChainVals] using this
  refine RelAtInP.dmono (D := fun _ ↦ False) ?_ (fun i hi ↦ absurd hi (regionL_nil i))
  rw [← oqRet_eq s odd lamInv rounds qs rows sibs N]
  have hpe : oqMainPops s odd (W 0) ++
      (List.range N).flatMap (fun j => oqQE s (W (odd + 2 * j)) ++ oqQE s (W (odd + 2 * j + 1))) =
        oqPops s W (odd + 2 * N) := by
    rw [oqPops, flatMap_range_pairs _ hodd N, oqMainPops]
  rw [← hpe]
  refine oqMain1_placedP (rounds := rounds) (hsv := hsv) (w := W 0) (cd := cd)
    (bp := ofK (Common.Parameters.addressOfIndex (eb 0))) (hNv := oqChain odd s.base lamInv ds N)
    (w1 := fun j ↦ W (odd + 2 * j)) (w2 := fun j ↦ W (odd + 2 * j + 1))
    (bp1 := fun j ↦ ofK (Common.Parameters.addressOfIndex (eb (odd + 2 * j))))
    (bp2 := fun j ↦ ofK (Common.Parameters.addressOfIndex (eb (odd + 2 * j + 1))))
    (v := fun j ↦ oqChain odd s.base lamInv ds j)
    coreProgram_wf fs cert hs hfin hb1 hodd hfm hpm hbm hfl hpl hbl hlp hN
    (fun ho ↦ ?_) (fun ho ↦ ?_) (fun _ ↦ hch N le_rfl) (fun j hj ↦ ?_)
  · subst ho
    obtain ⟨x0, b0, -⟩ := hk.2.2 0 (by omega)
    refine ⟨x0, b0, qdOk_of_lin hcd hrl hhl hst hk (by omega) _ _ _, ?_,
      ⟨_, limb_addr _ _, (hreg.2.2 0 (by omega)).1⟩,
      ⟨_, limb_addr _ _, (hreg.2.2 0 (by omega)).2.1⟩, oqQReg_of hreg (by omega)⟩
    have := hch 0 (by omega)
    simpa [oqChain] using this
  · have := hch 0 (by omega)
    simpa [oqChain, ho] using this
  · obtain ⟨xa, ba, -⟩ := hk.2.2 (odd + 2 * j) (by omega)
    obtain ⟨xb, bb, -⟩ := hk.2.2 (odd + 2 * j + 1) (by omega)
    refine ⟨qdOk_of_lin hcd hrl hhl hst hk (by omega) _ _ _,
      qdOk_of_lin hcd hrl hhl hst hk (by omega) _ _ _,
      ?_, ?_, ?_, ?_, fun _ ↦ ⟨hch j (by omega), ?_⟩, fun e he ↦ ?_, fun e he ↦ ?_,
      (oqQReg_of hreg (by omega)).mono fun i hi ↦ Or.inl hi,
      (oqQReg_of hreg (by omega)).mono fun i hi ↦ Or.inl hi, fun _ e he ↦ ?_⟩
    · rw [loadHolds_mul_gen_pow, show odd + 2 * j = odd + 2 * j from rfl]; exact xa
    · rw [loadHolds_mul_gen_pow, show odd + (2 * j + 1) = odd + 2 * j + 1 by omega]; exact xb
    · rw [loadHolds_mul_gen_pow]; exact ba
    · rw [loadHolds_mul_gen_pow, show odd + (2 * j + 1) = odd + 2 * j + 1 by omega]; exact bb
    · have := hch (j + 1) (by omega)
      rw [oqChain_succ_one hb1] at this
      exact this
    · refine ⟨epos + (odd + 2 * j + e), ?_, Or.inl (hreg.2.2 _ (by omega)).1⟩
      rw [mul_assoc, ← pow_add, addr_gpow]
      congr 1; omega
    · refine ⟨eqp + (odd + 2 * j + e), ?_, Or.inl (hreg.2.2 _ (by omega)).2.1⟩
      rw [mul_assoc, ← pow_add, addr_gpow]
      congr 1; omega
    · refine ⟨fp + fs name + (j + e), ?_, Or.inr ⟨by omega, by omega⟩⟩
      rw [addr_gpow, Nat.add_assoc]

/-- **`opening_queries` deeper is `CompleteAtEP`**: it pops its queries' entries in order, by a
tree of exactly its bound. -/
theorem oqMain0_completeAtEP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ)
    {s : Oq} (hs : s.RowShape) (hfin : s.FinOk) (hb0 : s.base = 0) {cd : ℕ} (hcd : 1 ≤ cd)
    {name loop : FnId} {fm fl : Fn}
    (hfm : coreProgram.find? name = some fm) (hpm : fm.params = oqMainParams)
    (hbm : fm.body = oqMainT s loop)
    (hfl : coreProgram.find? loop = some fl) (hpl : fl.params = oqLoopParams)
    (hbl : fl.body = oqLoop0T s loop) (hlp : coreProgram.loop loop = true)
    {Lin : Main.Layout} {N : ℕ} (hN : N + 1 < ordG) {ecap eflags ecoefs ehs epos eqp : ℕ}
    {lamInv : E} {rounds : List FoldRound} {hsv : List E} (hrl : rounds.length = s.folds)
    (hhl : s.final = 1 → hsv.length = s.nHs) {eb qs : ℕ → ℕ} {rows : ℕ → List K}
    {sibs : ℕ → List Digest256}
    (hst : OqStatic s cd rounds hsv qs rows sibs N)
    (hreg : OqLinReg (RegionL Lin) s cd ecap eflags ecoefs ehs epos eqp eb qs N)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin →
      OqLinMem rd s cd (ofK (Common.Parameters.addressOfIndex ecap)) (ofK (Common.Parameters.addressOfIndex eflags))
        (ofK (Common.Parameters.addressOfIndex ecoefs)) (ofK (Common.Parameters.addressOfIndex ehs))
        (ofK (Common.Parameters.addressOfIndex epos)) (ofK (Common.Parameters.addressOfIndex eqp)) rounds hsv eb
        qs rows sibs N) :
    CompleteAtEP fs cert κ name Lin
      [ofK (Common.Parameters.addressOfIndex ecap), ofK (Common.Parameters.addressOfIndex eflags), lamInv,
        ofK (Common.Parameters.addressOfIndex ecoefs), ofK (Common.Parameters.addressOfIndex ehs),
        ofK (Common.Parameters.addressOfIndex epos), ofK (Common.Parameters.addressOfIndex eqp), gen ^ N, gen ^ 0]
      (Returns [if s.final = 1 then 0 else
        oqChain 0 s.base lamInv (fun k ↦ foldRow (lanesOf s.base (rows k)) (K.ofBits (qs k)) rounds) N])
      (fs name + (N + 1) + (N * fs loop + fs (tailKey loop)))
      (fun _ => oqPops s (oqW qs rows sibs) N) := by
  refine CompleteAtEP.of_eq fun fp ↦ ?_
  set W := oqW qs rows sibs with hWd
  set ds : ℕ → E := fun k ↦ oqResV s rounds (W k) with hds
  obtain ⟨chainL, hchainL⟩ : ∃ L : Main.Layout,
      L = [(fp + fs name, oqChainVals 0 s.base lamInv ds N)] := ⟨_, rfl⟩
  have wChain : Within chainL (fp + fs name) (N + 1) := by
    intro x hx
    simp only [hchainL, List.mem_singleton] at hx
    subst hx
    simp [oqChainVals]
  set n := fs name + (N + 1) + (N * fs loop + fs (tailKey loop)) with hn
  have wAll : Within chainL fp n := wChain.mono (by omega) (by omega)
  have dAll : DisjL chainL := by rw [hchainL]; exact List.pairwise_singleton _ _
  refine ⟨n, chainL, _, [], ⟨rfl, rfl⟩, by simpa using wAll, by simpa using dAll, rfl,
    fun rd hlow hm ↦ ?_⟩
  rw [List.nil_append, Main.memL_append] at hm
  obtain ⟨hmChain, hmLin⟩ := hm
  have hk := hmem rd hlow hmLin
  have hch : ∀ i ≤ N, LoadHolds rd (ofK (Common.Parameters.addressOfIndex (fp + fs name))) i
      (oqChain 0 s.base lamInv ds i) := by
    intro i hi
    have := hmChain (fp + fs name, oqChainVals 0 s.base lamInv ds N) (by rw [hchainL]; simp) i
      (by simp [oqChainVals]; omega)
    simpa [oqChainVals] using this
  refine RelAtInP.dmono (D := fun _ ↦ False) ?_ (fun i hi ↦ absurd hi (regionL_nil i))
  rw [← oqRet_eq s 0 lamInv rounds qs rows sibs N,
    show oqPops s W N = (List.range N).flatMap (fun j => oqQE s (W j)) from rfl]
  refine oqMain0_placedP (rounds := rounds) (hsv := hsv) (hNv := oqChain 0 s.base lamInv ds N)
    (w := W) (bp := fun j ↦ ofK (Common.Parameters.addressOfIndex (eb j))) (cd := cd)
    (v := fun j ↦ oqChain 0 s.base lamInv ds j)
    coreProgram_wf fs cert hs hfin hb0 hfm hpm hbm hfl hpl hbl hlp hN
    (by simpa [oqChain] using hch 0 (by omega)) (fun _ ↦ hch N le_rfl) (fun j hj ↦ ?_)
  obtain ⟨xa, ba, -⟩ := hk.2.2 j hj
  refine ⟨qdOk_of_lin hcd hrl hhl hst hk hj _ _ _, xa, ba, fun _ ↦ ⟨hch j (by omega), ?_⟩,
    ⟨epos + j, ?_, Or.inl (hreg.2.2 j hj).1⟩, ⟨eqp + j, ?_, Or.inl (hreg.2.2 j hj).2.1⟩,
    (oqQReg_of hreg hj).mono fun i hi ↦ Or.inl hi, fun _ e he ↦ ?_⟩
  · have := hch (j + 1) (by omega)
    rw [oqChain_succ_zero hb0] at this
    exact this
  · rw [addr_gpow, Nat.add_zero]
  · rw [addr_gpow, Nat.add_zero]
  · refine ⟨fp + fs name + (j + e), ?_, Or.inr ⟨by omega, by omega⟩⟩
    rw [addr_gpow, Nat.add_assoc]

end
end LeanVM.Guest.Functions
