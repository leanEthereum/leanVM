/-
  Guest.Functions.Opening.QueriesPlacedDPAll

  Every deployed specialization of `opening_queries` is `CompleteAtDP`, popping its queries' entries.
-/

module

public import Guest.Functions.Opening.QueriesPlacedDP
public import Guest.Functions.Opening.QueriesFns
public import Guest.Functions.Opening.QueriesPlacedD2

/-!
# `opening_queries`, `CompleteAtDP`, every specialization

`OqCompleteDEP`, `opening_queries_completeAtEP`: every entry of `openingQueriesLoops` complete, placed, popping `oqPops` of its `oqCount` queries, by a tree of exactly `oqBound` words.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Pcs.Verifier Common Common.Parameters
open LeanVM.Guest.Functions.Main (MemL RegionL)

@[expose] public section

/-- **`opening_queries`, the specialization `name` of the shape `s`, is `CompleteAtEP`** by a tree
of exactly `oqBound` words, popping its queries' rows and siblings in order. -/
def OqCompleteDEP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (name loop : FnId) (s : Oq) : Prop :=
  ∀ (κ : ℕ) (Lin : Main.Layout) (N cd odd : ℕ) (ecap eflags ecoefs ehs epos eqp : ℕ) (lamInv : E)
    (rounds : List FoldRound) (hsv : List E) (eb qs : ℕ → ℕ) (rows : ℕ → List K)
    (sibs : ℕ → List Digest256), 1 ≤ cd → odd ≤ s.base → N + 1 < ordG → rounds.length = s.folds →
    (s.final = 1 → hsv.length = s.nHs) →
    OqStatic s cd rounds hsv qs rows sibs (oqCount odd s.base N) →
    OqLinReg (RegionL Lin) s cd ecap eflags ecoefs ehs epos eqp eb qs (oqCount odd s.base N) →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      OqLinMem rd s cd (ofK (Common.Parameters.addressOfIndex ecap)) (ofK (Common.Parameters.addressOfIndex eflags))
        (ofK (Common.Parameters.addressOfIndex ecoefs)) (ofK (Common.Parameters.addressOfIndex ehs))
        (ofK (Common.Parameters.addressOfIndex epos)) (ofK (Common.Parameters.addressOfIndex eqp)) rounds hsv eb
        qs rows sibs (oqCount odd s.base N)) →
    CompleteAtEP fs cert κ name Lin
      [ofK (Common.Parameters.addressOfIndex ecap), ofK (Common.Parameters.addressOfIndex eflags), lamInv,
        ofK (Common.Parameters.addressOfIndex ecoefs), ofK (Common.Parameters.addressOfIndex ehs),
        ofK (Common.Parameters.addressOfIndex epos), ofK (Common.Parameters.addressOfIndex eqp), gen ^ N, gen ^ odd]
      (Returns [if s.final = 1 then 0 else
        oqChain odd s.base lamInv (fun k ↦ foldRow (lanesOf s.base (rows k)) (K.ofBits (qs k)) rounds) N])
      (oqBound fs name loop N) (fun _ => oqPops s (oqW qs rows sibs) (oqCount odd s.base N))

/-- **Every deployed `opening_queries` is `CompleteAtEP`.** -/
theorem opening_queries_completeAtEP (fs : FnId → ℕ) (cert : FnId → V → ℕ) :
    ∀ p ∈ openingQueriesLoops, OqCompleteDEP fs cert p.1 p.2.1 p.2.2.oq := by
  intro p hp
  obtain ⟨fm, fl, hfm, hpm, hbm, hfl, hpl, hbl⟩ := oqFns_all p hp
  obtain ⟨hs, hfin, hb⟩ := oqSide_all p hp
  intro κ Lin N cd odd ecap eflags ecoefs ehs epos eqp lamInv rounds hsv eb qs rows sibs hcd hodd hN hrl
    hhl hst hreg hmem
  unfold oqBound
  have hbb : p.2.2.oq.base = p.2.2.base := rfl
  rcases hb with hb0 | ⟨hb1, -⟩
  · obtain rfl : odd = 0 := by omega
    have hQ : oqCount 0 p.2.2.oq.base N = N := by
      unfold oqCount; rw [show p.2.2.oq.base = 0 from hb0]; rfl
    rw [hQ] at hst hreg hmem ⊢
    have hbl' := hbl.trans (oqLoopT_zero hb0 _)
    exact oqMain0_completeAtEP fs cert κ hs hfin hb0 hcd hfm hpm hbm hfl hpl hbl'
      (loop0_true hfl hbl') hN hrl hhl hst hreg hmem
  · have hQ : oqCount odd p.2.2.oq.base N = odd + 2 * N := by
      unfold oqCount; rw [show p.2.2.oq.base = 1 from hb1]; rfl
    rw [hQ] at hst hreg hmem ⊢
    have hbl' := hbl.trans (oqLoopT_one hb1 _)
    exact oqMain1_completeAtEP fs cert κ hs hfin hb1 hcd (by omega) hfm hpm hbm hfl hpl hbl'
      (loop1_true hfl hbl') hN hrl hhl hst hreg hmem

end
end LeanVM.Guest.Functions
