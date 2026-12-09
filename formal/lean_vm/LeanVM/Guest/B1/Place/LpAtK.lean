/-
  LeanVM.Guest.B1.Place.LpAtK

  `level_positions` placed by a tree popping nothing, exact at every node, decorated on its rows' states from its
  parameter's state and owning its rows.
-/

module

public import LeanVM.Guest.B1.Place.LpKSpec
public import LeanVM.Guest.B1.Place.LpPlain
public import LeanVM.Guest.B1.Place.LpAtE
import LeanVM.Guest.B1.Place.LpBound
import LeanVM.Guest.B1.Bits.QueryWindowsAtAll

/-!
# `level_positions`, decorated

`LpK S0 S t`: the tree's spec states on its rows from the parameter's state `S0` to row `S`'s, and its cover
(`lp_kspec`). `CompleteAtPOT`: `CompleteAtPO` by a tree satisfying a predicate of the memory. `LpAtOK`: the
helper's placed statement (`LpAtOE`) from any state `S0` whose squeezes' challenges are the words `w (1 + t)`, by
a tree popping nothing, exact at every node, `LpK` and reading off its token cells (`LpPlain`).
`level_positions_completeAtK` (no bound), `level_positions_completeAtBK` (every words bound of its trees): every
entry of `lpTable`, by `lp_placedQ` at the node predicate `LpNQ` and `PlainNode`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-- **`level_positions`' decoration and cover**: spec states on its rows from the parameter's state `S0` to row
`S`'s, and its tree covered. -/
def LpK (S0 : KeccakState) (S : ℕ) (t : Tree) : Prop :=
  (∀ ins outs, ins 1 = S0 → outs 0 = lpR S0 (S - 1) → t.KSpecAcc coreProgram guestTk ins outs) ∧
    t.TokCover coreProgram guestTk

/-- **`CompleteAtPO` by a tree satisfying `T rd`.** -/
def CompleteAtPOT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) (f : FnId)
    (Lin : ℕ → Layout) (args rets : List E) (Lout : ℕ → Layout) (Bd : Option ℕ) (T : Reader → Tree → Prop) :
    Prop :=
  ∀ fp, ∃ (n : ℕ) (Lown : Layout), Within (Lout fp ++ Lown) fp n ∧ DisjL (Lout fp ++ Lown) ∧
    (∀ B ∈ Bd, n ≤ B) ∧ ∀ rd, LowDef k rd → MemL rd (Lout fp ++ Lown ++ Lin fp) →
      RelAtInT coreProgram fs cert rd (RegionL (Lin fp)) (RegionL (Lout fp)) fp n f args rets (T rd)

theorem CompleteAtPOT.toPOE {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId} {Lin : ℕ → Layout}
    {args rets : List E} {Lout : ℕ → Layout} {Bd : Option ℕ} {T : Reader → Tree → Prop}
    (h : CompleteAtPOT fs cert k f Lin args rets Lout Bd T)
    (hT : ∀ rd t, T rd t → t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) :
    CompleteAtPOE fs cert k f Lin args rets Lout Bd := fun fp =>
  let ⟨n, Lown, hW, hD, hB, hr⟩ := h fp
  ⟨n, Lown, hW, hD, hB, fun rd hl hm => let ⟨t, ht, hT'⟩ := hr rd hl hm; ⟨t, ht, hT rd t hT'⟩⟩

/-- **`level_positions` placed at an optional words bound, decorated**: `LpAtOE` from any state `S0` whose
squeezes' challenges are the words `w (1 + t)`, by a tree popping nothing, exact at every node, `LpK S0 S`, `LpPlain`. -/
def LpAtOK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name loop : FnId) (S d cd : ℕ)
    (Bd : Option ℕ) : Prop :=
  ∀ (w : ℕ → E) (t0 : E) (eq : ℕ) (tabs : E) (Lin : ℕ → Layout) (S0 : KeccakState),
    (∀ t < S - 1, w (1 + t) = challengeOf (⟨lpR S0 t, []⟩ : Fs).perm) →
    (∀ fp, ∀ k < S * (128 / d), RegionL (Lin fp) (eq + k) ∧ RegionL (Lin fp) (eq + (qWins + k))) →
    (∀ fp, ∀ t < 256, ∃ i, tabs.limb 0 * addressOfIndex t = addressOfIndex i ∧
      RegionL (Lin fp) i) →
    (∀ fp rd, LowDef κ rd → MemL rd (Lin fp) →
      LpMem cert S d cd (lpDecPos fs name loop S d cd fp) w (ofK (addressOfIndex eq)) tabs rd) →
    CompleteAtPOT fs cert κ name Lin [w 0, t0, ofK (addressOfIndex eq), tabs, gen ^ S] [t0]
      (lpRuns fs cert name loop S d cd w) Bd
      (fun rd t => (t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) ∧ LpK S0 S t ∧ LpPlain S d t)

theorem lp_names_ne : ∀ e ∈ lpTable, e.1 ≠ e.2.1 := by decide +kernel

/-- **One entry placed at `fp`, decorated**: `lp_placedQ` at the node predicate `LpNQ` and `PlainNode`, then
`lp_kspec` and `lp_plain`. -/
theorem lp_placedK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) {e : FnId × FnId × ℕ × ℕ} (he : e ∈ lpTable)
    {S : ℕ} (hS : 1 ≤ S) (hSo : S < ordG) (hSB : S ≤ 64)
    (hdec : QwDecodeAtDE fs cert κ e.2.2.1 e.2.2.2 (dqwName e.2.2.1 e.2.2.2))
    {w : ℕ → E} {t0 : E} {eq : ℕ} {tabs : E} {Lin : Layout} {S0 : KeccakState}
    (hw : ∀ t < S - 1, w (1 + t) = challengeOf (⟨lpR S0 t, []⟩ : Fs).perm) (fp : ℕ)
    (hreg : ∀ k < S * (128 / e.2.2.1), RegionL Lin (eq + k) ∧ RegionL Lin (eq + (qWins + k)))
    (hregt : ∀ t < 256, ∃ i, tabs.limb 0 * addressOfIndex t = addressOfIndex i ∧ RegionL Lin i)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin →
      LpMem cert S e.2.2.1 e.2.2.2 (lpDecPos fs e.1 e.2.1 S e.2.2.1 e.2.2.2 fp) w (ofK (addressOfIndex eq)) tabs
        rd) :
    ∃ Lown : Layout,
      Within (lpRuns fs cert e.1 e.2.1 S e.2.2.1 e.2.2.2 w fp ++ Lown) fp (lpN fs e.1 e.2.1 S e.2.2.1 e.2.2.2) ∧
      DisjL (lpRuns fs cert e.1 e.2.1 S e.2.2.1 e.2.2.2 w fp ++ Lown) ∧
      ∀ rd, LowDef κ rd → MemL rd (lpRuns fs cert e.1 e.2.1 S e.2.2.1 e.2.2.2 w fp ++ Lown ++ Lin) →
        RelAtInT coreProgram fs cert rd (RegionL Lin) (RegionL (lpRuns fs cert e.1 e.2.1 S e.2.2.1 e.2.2.2 w fp))
          fp (lpN fs e.1 e.2.1 S e.2.2.1 e.2.2.2) e.1 [w 0, t0, ofK (addressOfIndex eq), tabs, gen ^ S] [t0]
          (fun t => (t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) ∧ LpK S0 S t ∧
            LpPlain S e.2.2.1 t) := by
  obtain ⟨hlp, hl⟩ := lpTable_ok e he
  obtain ⟨fn0, hf0, -, hb0⟩ := id hlp
  obtain ⟨fnL, hfL, -, hbL⟩ := id hl
  have hnp := lpPlain_facts he
  obtain ⟨hpw, -⟩ := lpTable_facts e he
  have hne := lp_names_ne e he
  have hst := lpStatic he
  set qv : E := ofK (addressOfIndex eq) with hqv
  obtain ⟨Lown, hW, hD, hR⟩ := lp_placedQ fs cert κ hlp hl hS hSo hSB hpw hdec (t0 := t0) fp hreg hregt hmem
    (fun rd f σ ↦ LpNQ e S (fp + fs e.1) S0 (qv * gen ^ (lpLvP e.2.2.1 e.2.2.2).posOff) tabs rd f σ ∧
      PlainNode (lpCellsV qv tabs S e.2.2.1) f σ)
    (fun t ↦ powCell (⟨lpR S0 t, []⟩ : Fs).perm)
    (fun rd σ hO hX ↦ ⟨⟨hX, fun h ↦ absurd h hne, fun _ ↦ hO⟩,
      plainNode_of_body hf0 (hb0.trans (lpBody_split _ _ _)) (lpBodyA_straight _ _ _) hnp.1 _ σ⟩)
    (fun rd t σ ht hF hX ↦ ⟨⟨hX, fun _ ↦ ⟨t, ht, by rw [← hw t ht]; exact hF⟩, fun h ↦ absurd h.symm hne⟩,
      plainNode_of_body hfL (hbL.trans (sqLoopBody_pre _ _)) (sqLoopPre_straight _ _) hnp.2.1 _ σ⟩)
    (fun rd t args rets hn hv hP hE ↦ by
      have hd := (lp_dec he hn hv).1
      refine ((hE.and hd).and (dec_every he (fun i hi ↦ hi.2) hn hP)).mono
        fun f σ ⟨⟨hX, hT⟩, hN⟩ ↦ ⟨⟨hX, fun h ↦ ?_, fun h ↦ ?_⟩, hN⟩
      · subst h; exact absurd (hT (.n 6)) (by rw [(lp_kinds e he).2.1]; decide)
      · subst h
        have hm : V.n 1 ∈ (osParams 5).filter (guestTk e.1) := by rw [hst.1]; exact List.mem_singleton_self _
        exact absurd (hT (.n 1)) (by rw [(List.mem_filter.mp hm).2]; decide))
  refine ⟨Lown, hW, hD, fun rd hl hm ↦ ?_⟩
  obtain ⟨t, ⟨hn, hv, hb, hrest⟩, hp, hE⟩ := hR rd hl hm
  obtain ⟨hks, hkc, hrows⟩ := lp_kspec he hS hSB hv hb hn (hE.mono fun _ _ h ↦ h.1)
  exact ⟨t, ⟨hn, hv, hb, hrest⟩, ⟨hp, hE.mono fun _ _ h ↦ h.1.1⟩, ⟨hks, hkc⟩,
    lp_plain he hS hSB hv hb hn (hE.mono fun _ _ h ↦ h.1) (hE.mono fun _ _ h ↦ h.2) hrows⟩

/-- **`level_positions` is complete placed, exact and decorated at every specialization.** -/
theorem level_positions_completeAtK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ)
    (hfit : Lift.RunsFit fs cert) (hcons : RunsConsec cert) (hκ : 8 ≤ κ) :
    ∀ e ∈ lpTable, ∀ S, 1 ≤ S → S ≤ 64 → LpAtOK fs cert κ e.1 e.2.1 S e.2.2.1 e.2.2.2 none := by
  intro e he S hS hSB w t0 eq tabs Lin S0 hw hreg hregt hmemL fp
  obtain ⟨-, hmem⟩ := lpTable_facts e he
  have hSo : S < ordG := by rw [show ordG = 2 ^ 64 - 1 from rfl]; omega
  have hdec := qwDecodeAtDE_holds hfit hcons hκ _ hmem
  obtain ⟨Lown, hW, hD, hR⟩ := lp_placedK fs cert κ he hS hSo hSB hdec hw (t0 := t0) fp
    (fun k hk ↦ hreg fp k hk) (hregt fp) (fun rd hlow hm ↦ hmemL fp rd hlow hm)
  exact ⟨lpN fs e.1 e.2.1 S e.2.2.1 e.2.2.2, Lown, hW, hD, fun B hB ↦ absurd hB (by simp), hR⟩

/-- **`level_positions` placed, exact and decorated within every words bound of its trees**, frames below
`2^32`, its positions before the queries' windows' pointers. -/
theorem level_positions_completeAtBK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ)
    (hfit : Lift.RunsFit fs cert) (hcons : RunsConsec cert) (hκ : 8 ≤ κ)
    (hfs : ∀ f, fs f < 2 ^ 32) :
    ∀ e ∈ lpTable, ∀ S, 1 ≤ S → S ≤ 64 → S * (128 / e.2.2.1) ≤ qWins → ∀ B,
      TotalLeOn coreProgram fs e.1 (fun a ↦ a.getD 4 0 = ofK (addressOfIndex S)) (fun _ ↦ B) →
      LpAtOK fs cert κ e.1 e.2.1 S e.2.2.1 e.2.2.2 (some B) := by
  intro e he S hS hSB hSQ B hT w t0 eq tabs Lin S0 hw hreg hregt hmemL fp
  obtain ⟨hlp, hl⟩ := lpTable_ok e he
  obtain ⟨hpw, hmem⟩ := lpTable_facts e he
  have hSo : S < ordG := by rw [show ordG = 2 ^ 64 - 1 from rfl]; omega
  have hdec := qwDecodeAtDE_holds hfit hcons hκ _ hmem
  have hb := lp_bound κ hlp hl hS hSo hSB hSQ hpw hdec hfs hT
  obtain ⟨Lown, hW, hD, hR⟩ := lp_placedK fs cert κ he hS hSo hSB hdec hw (t0 := t0) fp
    (fun k hk ↦ hreg fp k hk) (hregt fp) (fun rd hlow hm ↦ hmemL fp rd hlow hm)
  exact ⟨lpN fs e.1 e.2.1 S e.2.2.1 e.2.2.2, Lown, hW, hD, fun B' hB' ↦ by cases hB'; exact hb, hR⟩

end
end LeanVM.Guest.B1
