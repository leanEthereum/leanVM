/-
  Guest.Functions.Tables.VerifyTablesComplete.APKids

  `verify_tables`' prefix's callees complete within their bounds, by exact trees (`VtPureOk`).
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.APRel
public import Guest.Functions.Exact.Padding
public import Guest.Functions.Exact.SharedTables
import Mathlib.Data.List.GetD

/-!
# The prefix's callees

`vtPCallees_exact`: the dispatched callees are exact on every valid tree (`ExactOk`: exact for free, or a
padding weight). `kidsDem_pure`: callees of fixed calls with no demand from per-call completeness.
`vt_pure_call`: call `i` of the prefix at its valuation `σS`, on every memory holding `linP`, by a relation
loading from `linP` (`vtP_callRelIn` on the oracle `vtWb`, moved to `σS` by `vt_σS_agree`), within `vtBsW`'s
bound (`W.hKf`, `W.hsh` at the shared length) by an exact tree. `vt_pureOk'`: `VtPureOk`.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Main (MemL RegionL)
open LeanVM.Guest.Functions.VerifySub (ptr)
open Common.Parameters
open Common

@[expose] public section

/-! ## Exactness -/

/-- A callee of `verify_tables` exact for free, or a padding weight. -/
noncomputable def vtPCalleeOk (g : FnId) : Bool :=
  exactCallee idx% «verify_tables» g || (List.range 31).any fun τ => g == lName paddingWeightS τ

theorem vtPCallees_check : vtPCallees.all vtPCalleeOk = true := by decide +kernel

theorem vtPCallees_exact {g : FnId} (hg : g ∈ vtPCallees) : ExactOk g := by
  have h := List.all_eq_true.mp vtPCallees_check g hg
  simp only [vtPCalleeOk, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at h
  rcases h with h | ⟨τ, hτ, rfl⟩
  · exact .free (exactFreeG_of_callee h)
  · exact pw_exactOk hτ

/-! ## Callees of fixed calls -/

theorem le_foldr_max' : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.foldr max 0
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max' h).trans (le_max_right _ _)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem kidsDem_pure {κ : ℕ} {σ : Val} {L : Main.Layout} : ∀ (cs : List Call) (Bs : List ℕ),
    (∀ i (c : Call), cs[i]? = some c → c.taken = true →
      CompleteAtDem fs cert κ c.f (fun _ ↦ L) (c.args.map σ)
        (fun _ rets Lout Ldem ↦ (rets = c.rets.map σ ∧ Lout = []) ∧ Ldem = []) exT (Bs.getD i 0)) →
    KidsDem fs cert κ exT (cs.map (pureKidD σ L)) Bs
  | [], _, _ => trivial
  | c :: cs, Bs, h => by
    refine ⟨fun ht _ ↦ ?_, kidsDem_pure cs Bs.tail fun i c' hc ht ↦ ?_⟩
    · have := h 0 c rfl ht
      cases Bs <;> exact this
    · have := h (i + 1) c' (by simpa using hc) ht
      cases Bs <;> simpa using this

/-- A call's frame under `σ`, by its statement among the body's calls. -/
theorem flatCalls_getElem {σ : Val} : ∀ (pre : List Stmt) (i : ℕ) (c : Call),
    (flatCalls pre σ)[i]? = some c → ∃ s, (pre.filter callB)[i]? = some s ∧
      ∃ tup, Stmt.callSF σ s = some tup ∧ c = Main.mkCall σ tup
  | [], _, _, h => by simp [flatCalls] at h
  | s :: ss, i, c, h => by
    cases hs : callB s
    · have hn : Stmt.callSF σ s = none := by cases s <;> first | rfl | simp [callB] at hs
      have h' : (flatCalls ss σ)[i]? = some c := by simpa [flatCalls, List.filterMap_cons, hn] using h
      obtain ⟨s', h1, h2⟩ := flatCalls_getElem ss i c h'
      exact ⟨s', by simpa [List.filter_cons, hs] using h1, h2⟩
    · obtain ⟨tup, ht⟩ : ∃ tup, Stmt.callSF σ s = some tup := by
        cases s <;> first | exact ⟨_, rfl⟩ | simp [callB] at hs
      rcases i with _ | i
      · simp only [flatCalls, List.filterMap_cons, ht, List.map_cons, List.getElem?_cons_zero,
          Option.some.injEq] at h
        exact ⟨s, by simp [hs], tup, ht, h.symm⟩
      · have h' : (flatCalls ss σ)[i]? = some c := by simpa [flatCalls, List.filterMap_cons, ht] using h
        obtain ⟨s', h1, h2⟩ := flatCalls_getElem ss i c h'
        exact ⟨s', by simpa [List.filter_cons, hs] using h1, h2⟩

theorem vtPreA_filter_getElem {i : ℕ} {s : Stmt} (h : (vtPreA.filter callB)[i]? = some s) :
    (vtPre.filter callB)[i]? = some s := by
  have e : vtPre = vtPreA ++ vtPreB := by rw [vtPreA, vtPreB, List.take_append_drop]
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp h
  rw [e, List.filter_append, List.getElem?_append_left hi]
  exact h

/-! ## The prefix's calls -/

section
variable (H : VtHonest) (B : VtBases) (cert : FnId → V → ℕ) (fs : FnId → ℕ) (S₀ : KeccakState) (fp : ℕ)

set_option maxRecDepth 20000 in
/-- **The prefix's valuation agrees with the oracle's on the calls' values**, on a memory holding `linP`. -/
theorem vtP_agree {κ : ℕ} (hκ : 14 ≤ κ) (h : H.Ok) (hs : VtShape H) {rd : Reader} (hlow : LowDef κ rd)
    (hm : MemL rd (H.linP B fs S₀ fp)) :
    ∀ s ∈ vtPreA, callB s = true → ∀ v ∈ s.vals,
      vtσ rd (vtWb H cert fs fp) (H.args B) v = H.σS B cert fs κ S₀ fp v := by
  intro s hs' hc v hv
  have hok := List.all_eq_true.mp vtA_callVals s hs'
  simp only [hc, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hok
  obtain ⟨h1, h2⟩ := hok v hv
  exact vt_σS_agree H B cert fs S₀ fp hlow hm (fun _ _ ↦ rfl)
    (vt_prefix_loads H B cert fs hκ h hs S₀ fp hlow hm (fun _ _ ↦ rfl)) h1 h2

set_option maxRecDepth 20000 in
/-- **Call `i` of the prefix at its valuation**, complete within its bound by an exact tree. -/
theorem vt_pure_call {κ : ℕ} (hκ : 14 ≤ κ) (h : H.Ok) (hs : VtShape H) (W : VtWords fs) (n : ℕ) (i : ℕ)
    (c : Call) (hc : (flatCalls vtPreA (H.σS B cert fs κ S₀ fp))[i]? = some c) :
    CompleteAtDem fs cert κ c.f (fun _ ↦ H.linP B fs S₀ fp) (c.args.map (H.σS B cert fs κ S₀ fp))
      (fun _ rets Lout Ldem ↦ (rets = c.rets.map (H.σS B cert fs κ S₀ fp) ∧ Lout = []) ∧ Ldem = []) exT
      ((vtBsW W n).getD i 0) := by
  set σS := H.σS B cert fs κ S₀ fp with hσS
  set L := H.linP B fs S₀ fp with hL
  obtain ⟨s, hsi, tup, hst, rfl⟩ := flatCalls_getElem vtPreA i c hc
  have hsA : s ∈ vtPreA := List.mem_of_mem_filter (List.mem_of_getElem? hsi)
  have hcb : callB s = true := (List.mem_filter.mp (List.mem_of_getElem? hsi)).2
  have hk := List.all_eq_true.mp vtCallsA_kinds s (vtPreA_call_mem hsA hcb).1
  -- the bound
  have hBs : (vtBsW W n).getD i 0 = vtCallBnd W.Kf W.Ksh (vtRunB fs W.K10 n) s := by
    rw [vtBsW, vtBs, List.getD_eq_getElem?_getD, List.getElem?_map, vtPreA_filter_getElem hsi]
    rfl
  -- the relation on every memory holding `linP`
  have hrel : ∀ rd, LowDef κ rd → MemL rd L →
      coreProgram.RelIn rd (RegionL L) (Main.mkCall σS tup).f ((Main.mkCall σS tup).args.map σS)
        ((Main.mkCall σS tup).rets.map σS) := by
    intro rd hlow hm
    have hag := vtP_agree H B cert fs S₀ fp hκ h hs hlow hm
    rw [← hσS] at hag
    have hfc : flatCalls vtPreA (vtσ rd (vtWb H cert fs fp) (H.args B)) = flatCalls vtPreA σS :=
      flatCalls_congr fun s hs hc v hv ↦ hag s hs hc v hv
    have hmem : Main.mkCall σS tup ∈ flatCalls vtPreA (vtσ rd (vtWb H cert fs fp) (H.args B)) := by
      rw [hfc]; exact List.mem_of_getElem? hc
    obtain ⟨-, hr⟩ := vtP_callRelIn (cert := cert) (w := vtWb H cert fs fp) (S₀ := S₀) hκ h hs hlow hm (fun _ _ ↦ rfl) _ hmem
    obtain ⟨s', hs', hcb', hvals⟩ := flatCalls_vals (List.mem_of_getElem? hc)
    have e : ∀ l : List V, (∀ v ∈ l, v ∈ s'.vals) →
        l.map (vtσ rd (vtWb H cert fs fp) (H.args B)) = l.map σS := fun l hl ↦
      List.map_congr_left fun v hv ↦ hag s' hs' hcb' v (hl v hv)
    rwa [e _ fun v hv ↦ hvals v (List.mem_append_left _ hv),
      e _ fun v hv ↦ hvals v (List.mem_append_right _ hv)] at hr
  -- no memory holds `linP`: nothing to place
  by_cases hex0 : ∃ rd, LowDef κ rd ∧ MemL rd L
  swap
  · intro fp'
    refine ⟨0, [], (Main.mkCall σS tup).rets.map σS, [], [], Nat.zero_le _, ⟨⟨rfl, rfl⟩, rfl⟩,
      by simp [Within], disj_nil, fun rd hl hm ↦ absurd ⟨rd, hl, by simpa using hm⟩ hex0⟩
  obtain ⟨rd0, hl0, hm0⟩ := hex0
  -- the callee, its bound and exactness
  have hcall : ∃ g, (Main.mkCall σS tup).f = g ∧ (Main.mkCall σS tup).taken = true ∧ ExactOk g ∧ g ∈ vtPureKidS ∧
      ∀ rd, LowDef κ rd → MemL rd L → ∀ (t : Tree) (rets' : List E), t.name = g →
        t.Valid coreProgram rd ((Main.mkCall σS tup).args.map σS) rets' → t.BufsOk coreProgram →
        t.total fs ≤ vtCallBnd W.Kf W.Ksh (vtRunB fs W.K10 n) s := by
    cases s with
    | call f a r =>
      simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
      subst hst
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hk
      obtain ⟨⟨rfl, h6⟩, t, ht, ha⟩ := hk
      refine ⟨_, rfl, rfl, sst_exactOk, (show fn_idx% «shared_selector_tables» ∈ vtPureKidS by decide),
        fun rd hlow hm tr rets' hn hv hb ↦ ?_⟩
      simp only [vtCallBnd, ↓reduceIte]
      obtain ⟨-, -, -, -, sSh, -, -, -⟩ := vtP_secS H B cert fs S₀ fp hκ hs hlow hm (fun _ _ ↦ rfl)
      have hag := vtP_agree H B cert fs S₀ fp hκ h hs hlow hm
      rw [← hσS] at hag
      have h5 : 5 < a.length := by omega
      have hv5 : (a.map σS).getD 5 0 = gen ^ (H.point.length - H.τ t) := by
        rw [List.getD_eq_getElem _ _ (by simpa using h5), List.getElem_map]
        have e := List.getD_eq_getElem a (.n 0) h5
        rw [ha] at e
        rw [← e, ← hag _ hsA hcb _ (by rw [e]; simp [Stmt.vals, List.getElem_mem]), sSh t ht]
      exact W.hsh rd tr _ rets' hn ⟨_, by have := hs.hμ33; omega, hv5⟩ hv hb
    | dispatch x fs' a r =>
      simp only [Stmt.callSF, Option.some.injEq] at hst
      subst hst
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hk
      have hv0 := vtP_relIn (cert := cert) (w := vtWb H cert fs fp) (S₀ := S₀) hκ h hs hl0 hm0 (fun _ _ ↦ rfl) _ hsA hcb
      obtain ⟨j, hj, hx, -⟩ := (vsh_dispatch).mp hv0
      have hxS : σS x = ofK (addressOfIndex j) :=
        (hσS ▸ (vtP_agree H B cert fs S₀ fp hκ h hs hl0 hm0 _ hsA hcb x (by simp [Stmt.vals]))).symm.trans hx
      have hlog : logG (σS x) = j := by rw [hxS]; exact logG_spec (by omega)
      have hg : fs'[j] ∈ vtPCallees := hk.1 _ (List.getElem_mem hj)
      have hp := List.all_eq_true.mp vtPCallees_pure _ hg
      simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', decide_eq_false_iff_not] at hp
      obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := hp
      simp only [Main.mkCall, hlog, List.getD_eq_getElem _ _ hj]
      refine ⟨_, rfl, trivial, vtPCallees_exact hg, p1, fun rd hlow hm tr rets' hn hv hb ↦ ?_⟩
      have := W.hKf _ (List.mem_append_right _ p1) p4 p3 p2 rd tr _ rets' hn hv hb
      exact this.trans (le_foldr_max' (List.mem_map_of_mem (List.getElem_mem hj)))
    | _ => simp at hk
  obtain ⟨g, hgf, ht, hex, hpure, hB⟩ := hcall
  rw [hBs]
  have hD := completeAtDTB_of_relIn_onR (fs := fs) (cert := cert) vt_kids_pure hpure (κ := κ) (Lin := L)
    (args := (Main.mkCall σS tup).args.map σS) (rets := (Main.mkCall σS tup).rets.map σS)
    (R := RegionL L) (fun _ h ↦ h) (fun rd hl hm t r hn hv hb ↦ hB rd hl hm t r hn hv hb)
    (fun rd hl hm ↦ hgf ▸ hrel rd hl hm)
  rw [hgf]
  exact CompleteAtDem.ofFBT (VerifySub.CompleteAtFBT.toE (T := fun _ ↦ Tree.PlacedIn coreProgram fs cert (RegionL L))
    (Out := fun _ ↦ Returns ((Main.mkCall σS tup).rets.map σS)) (fun fp ↦ hD fp) hex)

end

end
end LeanVM.Guest.Functions.Tables
