/-
  Guest.Functions.Whir.Sound

  `open_stacked` is sound at every size and rate.
-/

module

public import Guest.Functions.Whir.FactsSound
import Guest.Functions.Opening.QueriesAllW
public import Guest.Functions.Whir.InterfaceAt
import Guest.Functions.Whir.RoundSound
import Guest.Functions.Bits.Grind
import Guest.Functions.Whir.IsZero
import Guest.Functions.Whir.SlowSound
import Guest.Functions.Whir.FactsAll
import Guest.Functions.Whir.DataAll
import Guest.Functions.Whir.HsScale
import Guest.Functions.Bits.QueryWindowsAll
import Guest.Functions.Merkle.CapLinksAll
import Guest.Functions.FiatShamir.MessageComplete
import Guest.Functions.FiatShamir.SqueezePoint
import Guest.Functions.FiatShamir.TailRound
import Guest.Functions.Whir.LanePin
import Guest.Functions.Eq.FoldFinal
import Guest.Functions.Whir.HelperAll
import Guest.Functions.Whir.RateFree

/-!
# `open_stacked`, soundly

`open_stacked_sound_w : open_stacked_sound_w_Spec open_stacked_osW`: for every stack log `20 ≤ μ ≤ 30` and rate
`1 ≤ r ≤ 4`, a call of `open_stacked__L{μ - 20}` on the rate's selector establishes `OpenOutW`
(at the witness's words and openings): the words it reads and the openings run the Spec's
`whirOpen μ r target` (the stacked WHIR opening up to its terminal check, `verifyWhir_split`), and
it returns the terminal's claim, point, glued weight and residual. From the size's core IR
(`osData_all`), its body at the rate's levels (`osBody_rate`), its checked facts at the rate
(`candB_all`), its semantic facts (`vanish_allR`, `hsScale_mid`, `hsScale_final`), the `Functions/Bits/` family's
callees, the helpers' tables and `open_generic`.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Guest.Functions LeanVM.Parameters Common.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest
  LeanVM.Guest.Functions Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

theorem openName_eq {μ : ℕ} (_h : μ - minOpenLog < ligNSizes) :
    openName μ = openStackedName (μ - minOpenLog) := rfl

theorem osCfgR_levels_length (m ri : ℕ) : (osCfgR m ri).levels.length = osNLevels m := by
  simp [osCfgR, osLevelsR]

theorem osCfgR_levels_getD {m ri l : ℕ} (h : l < osNLevels m) :
    (osCfgR m ri).levels.getD l default = osLvR m ri l := by
  simp [osCfgR, osLevelsR, List.getD_eq_getElem?_getD, h]

/-- The deployed callees' meanings under a call relation below `coreProgram.Rel`, on the reader of
a memory image of `2^κ` words. -/
theorem callees_of {κ : ℕ} (hκ : κ ≤ 32) (hw : winTabBits ≤ κ) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd = L.read) {C : CallRel}
    (hle : CallRel.Le C (coreProgram.Rel rd)) {σ : Val} : Callees rd C σ := by
  refine ⟨gcOk_of fun b hb σ o w tabs ht h ↦
      (gcInline_sound hκ (by have : winTabBits = 11 := rfl; omega) L hrd hb ht h).1,
    fun p hp a r hc ↦ (opening_message_holds p hp rd a r).mp (hle _ _ _ hc),
    fun n hn a r hc ↦ (squeeze_point_from_holds n hn rd a r).mp (hle _ _ _ hc),
    fun p hp a r ha hc ↦ by
      have := decode_query_windows_all_holds p hp hκ L rd hrd a r (by rw [← hrd]; exact ha) hc
      rwa [← hrd] at this,
    fun p hp a r hc ↦ (verify_merkle_cap_holds p hp rd a r).mp (hle _ _ _ hc),
    fun p hp V hU cd n h2 h8 h1 hn args hc h7 hrec hst ↦ by
      obtain ⟨fm, hfind, hpar, hhold⟩ := hU _ _ _ hc
      exact opening_queries_all_sound p hp cd n h2 h8 h1 hn hκ L rd hrd C V hU hle fm _ args []
        hfind hpar hhold h7 hrec hst,
    fun n h1 hn a r hc ↦ lrp_sound hκ L hrd lrp_fn.1 lrp_fn.2 h1
      (le_trans hn (Nat.pow_le_pow_right (by norm_num) (le_trans (by decide) hw))) (hle _ _ _ hc),
    fun e he h1 hb a r hc ↦ ff_sound (ffTable_ok e he).1 (ffTable_ok e he).2 h1 hb (hle _ _ _ hc),
    fun a r hc ↦ (opening_tail_round_holds rd a r).mp (hle _ _ _ hc),
    fun p hp a r hc ↦ (fold_final_msg_holds p hp rd a r).mp (hle _ _ _ hc),
    fun a r hc ↦ (is_zero_iff rd a r).mp (hle _ _ _ hc),
    fun e he a r hc Q h8 ho ↦ lrsTable_sound rd he (hle _ _ _ hc) h8 ho⟩

/-- Size `m`'s semantic facts at rate `ri`: the rate changes none of the columns they read. -/
theorem semOk_of {m ri μ r : ℕ} (hm : m < ligNSizes) {cfg : List Whir.Level}
    (hC : CandOk m ri μ r cfg) : SemOk (osCfgR m ri) := by
  obtain ⟨-, -, -, -, hn2, hyr, -⟩ := hC
  have hlen := osCfgR_levels_length m ri
  refine ⟨fun l hl ↦ ?_, fun l hl c' hc ↦ ?_, fun i hi ↦ ?_⟩
  · rw [osCfgR_levels_getD (by omega)]; exact vanish_allR hm (by omega)
  · rw [osCfgR_levels_getD (by omega)] at hc ⊢; exact hsScale_mid hm (by omega) hc
  · have hy : (osCfgR m ri).yrLevel < osNLevels m := by
      have := (osCfgR m ri).levels.length; omega
    rw [osCfgR_levels_getD hy] at hi ⊢
    exact hsScale_final hm hi

/-- **`open_stacked` is sound with its witness named**, at every size and rate. -/
theorem open_stacked_sound_w : open_stacked_sound_w_Spec open_stacked_osW := by
  intro κ hκ hwb L rd hrd C V hU hle μ r placed h1 h2 h3 h4 hpl root fs0 S target root0
    root1 cur tabs sq rets fn σ hfs hroot hwt hst hexp hfind hp hh
  set m := μ - minOpenLog with hmdef
  set ri := r - 1 with hridef
  have hm : m < ligNSizes := by simp only [m, minOpenLog, ligNSizes]; omega
  have hri : ri < 4 := by omega
  have hμ : μ = m + minOpenLog := by simp only [m, minOpenLog] at h1 ⊢; omega
  have hr : r = ri + 1 := by omega
  obtain ⟨cfg, hdc, hC⟩ := candB_sound (candB_all m ri hm hri)
  rw [← hμ, ← hr] at hdc hC
  have hd : FnIs (openStackedName m) (osParams 9) (osBody (osCfgR m ri)) := by
    have := osData_all m hm
    unfold OsData at this
    rwa [osBody_rate m ri] at this
  obtain ⟨fn', hf', hps, hbody⟩ := hd
  rw [openName_eq hm, hf'] at hfind
  cases hfind
  have hp' := hp
  rw [hps] at hp'
  have hgt : σ (.n osGTotal) = gen ^ placed := by
    have := congrArg (·.getD 5 0) hp'
    simpa [osParams] using this
  have hsq : σ (.n osGSq) = sq := by
    have := congrArg (·.getD 8 0) hp'
    simpa [osParams] using this
  have h0 : σ (.n osRate) = ofK (addressOfIndex ri) := by
    have := congrArg (·.getD 0 0) hp'
    simpa [osParams, rateSel] using this
  have hcal := callees_of hκ hwb L hrd hle (σ := σ)
  have hsem := semOk_of hm hC
  have hFS := finStatic_of hcal hsem hle hC (lsIn_all m hm ri hri)
  have hrate : ∀ i < (osCfgR m ri).levels.length,
      LvRate σ (osCfgR m ri) i ((osCfgR m ri).levels.getD i default) := fun i _ ↦
    ⟨ri, hri, h0, osCfgR_lvAt_length m ri i, osCfgR_lvAt_getD i hri⟩
  obtain ⟨hmu, hshape, hoff0, hlane, -, -, -, -, -, -, -, -, -, hlv, hw0, hll⟩ := hC
  have hLOk := levelsOk_of (logN := μ) hcal hsem hle hrate 0 _ cfg List.drop_zero hlv
  exact open_generic hU hdc hmu hshape hoff0 hlane hw0 hLOk hFS
    (osLanes_pin hκ (le_trans (by decide) hwb) L hrd hle hll h2 hpl hgt (by rw [hsq, ← hrd]; exact hexp))
    hps hbody hfs hroot hwt hst hp hh

end
end LeanVM.Guest.Functions.Whir
