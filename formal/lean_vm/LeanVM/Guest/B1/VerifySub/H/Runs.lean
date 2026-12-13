/-
  LeanVM.Guest.B1.VerifySub.H.Runs

  An honest child's segments read back: the sponges carried, the out-of-domain sample, the bus's
  challenges, the GKR's ends and the ring map's challenges are `H/Kids`' honest values.
-/

module

public import LeanVM.Guest.B1.VerifySub.H.Kids
public import LeanVM.Guest.B1.VerifySub.Sizes
import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.Gkr.Walk
import LeanVM.Guest.B1.Placement.Kappas
public import LeanVM.Guest.B1.Tables.Vt.SpecLayout
import LeanVM.Facts.Layout

/-!
The push side's and the stack's totals at the tables' heights: facts of the layout alone, apart
  from an honest child's segments.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-- The push side's total of the memory's log `m` and the heights `hs`. -/
def pushTot (m : ℕ) (hs : List ℕ) : ℕ := ((List.range nPush).map fun b ↦ 2 ^ pushKappa m hs b).sum

theorem heights_length6 (rowsN : List ℕ) (h : rowsN.length = 6) :
    (Tables.tableHeightsOf rowsN).length = 6 := by
  simp [Tables.tableHeightsOf, h, tableLogFloors]

/-- **The stack's total**, column by column. -/
theorem stackTotal_eq (lm h0 h1 h2 h3 h4 h5 : ℕ) :
    Tables.stackTotal (columnKappas lm 19 [h0, h1, h2, h3, h4, h5]) =
      4 * 2 ^ lm + 2 ^ 19 + 15 * 2 ^ h0 + 15 * 2 ^ h1 + 8 * 2 ^ h2 + 15 * 2 ^ h3 + 14 * 2 ^ h4 +
        97 * 2 ^ h5 := by
  unfold Tables.stackTotal Tables.committedKappas
  rw [Tables.columnKappas_length]
  unfold Tables.committedCols
  rw [Tables.nGlobalCols_eq, stackSum_columnKappas, pow_add]
  ring

/-- The push side's total over its log-sizes, the `19` of the bytecode's block a variable `t`: the
kernel then never meets the numeral `2 ^ 19` in a sum, which it adds in unary. -/
private theorem pushSum_eq (lm t h0 h1 h2 h3 h4 h5 : ℕ) :
    (([0, lm, t] ++ (List.replicate 5 h0 ++ List.replicate 5 h1 ++ List.replicate 3 h2 ++
        List.replicate 5 h3 ++ List.replicate 5 h4 ++ List.replicate 32 h5)).map (2 ^ ·)).sum =
      1 + 2 ^ lm + 2 ^ t + 5 * 2 ^ h0 + 5 * 2 ^ h1 + 3 * 2 ^ h2 + 5 * 2 ^ h3 + 5 * 2 ^ h4 +
        32 * 2 ^ h5 := by
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, smul_eq_mul]
  ring

/-- **The push side's total**, block by block. -/
theorem pushTot_eq (lm h0 h1 h2 h3 h4 h5 : ℕ) :
    pushTot lm [h0, h1, h2, h3, h4, h5] =
      1 + 2 ^ lm + 2 ^ 19 + 5 * 2 ^ h0 + 5 * 2 ^ h1 + 3 * 2 ^ h2 + 5 * 2 ^ h3 + 5 * 2 ^ h4 +
        32 * 2 ^ h5 := by
  unfold pushTot
  rw [show (List.range nPush).map (fun b ↦ 2 ^ pushKappa lm [h0, h1, h2, h3, h4, h5] b) =
    ((List.range nPush).map (pushKappa lm [h0, h1, h2, h3, h4, h5])).map (2 ^ ·) from
    (List.map_map ..).symm, pushKappas_eq]
  exact pushSum_eq lm 19 h0 h1 h2 h3 h4 h5

/-- **The push side fits the stack**: its total is at most the stack's plus one. -/
theorem pushTot_le_stack (lm : ℕ) {hs : List ℕ} (hl : hs.length = 6) :
    pushTot lm hs ≤ Tables.stackTotal (columnKappas lm 19 hs) + 1 := by
  match hs, hl with
  | [h0, h1, h2, h3, h4, h5], _ =>
    rw [pushTot_eq, stackTotal_eq]
    omega

theorem pushTot_ge (lm : ℕ) {hs : List ℕ} (hl : hs.length = 6) :
    2 ^ lm + 2 ^ 19 + 1 ≤ pushTot lm hs := by
  match hs, hl with
  | [h0, h1, h2, h3, h4, h5], _ =>
    rw [pushTot_eq]
    omega

/-- Each height is at most the push side's depth. -/
theorem height_le_depth (lm : ℕ) {hs : List ℕ} (hl : hs.length = 6) {t : ℕ} (ht : t < 6) :
    hs.getD t 0 ≤ log2Ceil (pushTot lm hs) := by
  match hs, hl with
  | [h0, h1, h2, h3, h4, h5], _ =>
    have hp := pushTot_eq lm h0 h1 h2 h3 h4 h5
    have := Nat.two_pow_pos lm
    refine Tables.tb_le_log2Ceil_of_two_pow_le ?_
    interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega

end
end LeanVM.Guest.B1.VerifySub

/-!
# The segments read back

On an honest child's segments `S`, each segment's end sponge known up to its capacity and queue
(`Fs.Sim`):

* `c1` .. `c7`, `cSR`: every segment starts from a carried sponge;
* `ood_inv`: the out-of-domain sample reads the value `oodV`, its point is `oodZ` and the sponge
  after it `spfFs` with the value absorbed;
* `bus_inv`: the bus reads nothing and squeezes the sixteen weights and `β` from the permutation
  `busSt`;
* `gkr_inv`: the GKR starts and ends with nothing waiting, its point of `d` coordinates, its three
  leaves;
* `ring_inv`: the ring map reads nothing and squeezes `rchs` from `ringSt`; the target is
  `ringTarget` of them and the batching challenge's sponge `s7` the squeezes' end;
* the bus depth's range (`d_bounds`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-! ## Read-back -/

theorem squeezeN_pend : ∀ (n : ℕ) (s : Fs), s.pend = [] → (s.squeezeN n).2.pend = []
  | 0, _, h => h
  | n + 1, s, _ => squeezeN_pend n s.squeeze.2 rfl

theorem fs_eq_of_pend_nil {s : Fs} (h : s.pend = []) : s = ⟨s.state, []⟩ := by
  cases s; simp only at h; simp [h]

/-- The iv's sponge is carried. -/
theorem seedFs_carries (iv pi : Digest256) : ∃ sp, (seedFs iv pi).Carries sp :=
  ⟨⟨keccakF1600 (seedInput iv pi), [], none⟩, rfl, rfl, rfl⟩

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-! ## The carried sponges -/

theorem c1 : ∃ sp, S.s1.Carries sp := Tables.RunsTo.carries S.runS (seedFs_carries _ _)

/-- **The announced sizes' run absorbs their words**: the sponge after it is the IV's with the
eight words absorbed. -/
theorem s1_eq : S.s1.Sim ((seedFs iv (Node.statementDigest iv c.statement)).absorbAll
    (sizeWords S.logMem S.rowsN S.rate) dsObserve) := by
  obtain ⟨s'', hsim, h⟩ := Tables.RunsTo.toT S.runS []
  rw [List.append_nil] at h
  generalize hp : readAnnouncedSizes bytecode = p at h
  unfold readAnnouncedSizes at hp
  subst hp
  obtain ⟨xs, st1, h1, h2⟩ := Tables.runT_bind_some h
  obtain ⟨rest, hl, hz, rfl⟩ := Tables.runT_readN_some _ _ _ _ _ _ _ h1
  have hsl : (sizeWords S.logMem S.rowsN S.rate).length = 8 := by simp [sizeWords, S.hrowsL]
  have hxl : xs.length = 8 := by rw [hl]; rfl
  have hrest : rest = [] := by
    have := congrArg List.length hz
    simp only [List.length_append, hsl, hxl] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hrest
  rw [List.append_nil] at hz
  subst hz
  obtain ⟨u, st2, h3, h4⟩ := Tables.runT_bind_some h2
  obtain ⟨-, rfl⟩ := Tables.runT_require_some h3
  obtain ⟨u, st3, h5, h6⟩ := Tables.runT_bind_some h4
  obtain ⟨-, rfl⟩ := Tables.runT_require_some h5
  obtain ⟨L, st4, h7, h8⟩ := Tables.runT_bind_some h6
  cases ho : buildLayout bytecode (kToNat (((sizeWords S.logMem S.rowsN S.rate).headD 0).limb 0))
      ((((sizeWords S.logMem S.rowsN S.rate).drop 1).take tables.length).map
        fun value ↦ kToNat (value.limb 0)) with
  | none => rw [ho] at h7; exact absurd h7 (by simp [Verifier.liftOption, Tables.runT])
  | some L' =>
    rw [ho] at h7
    obtain ⟨-, rfl⟩ := Tables.runT_pure_some h7
    obtain ⟨u, st5, h9, h10⟩ := Tables.runT_bind_some h8
    obtain ⟨-, rfl⟩ := Tables.runT_require_some h9
    obtain ⟨-, e⟩ := Tables.runT_pure_some h10
    simp only [Tables.TSt.mk.injEq] at e
    rw [← e.1]
    exact hsim.symm

theorem cSR : ∃ sp, S.sR.Carries sp := by
  obtain ⟨sp, h⟩ := S.c1
  exact ⟨_, carries_absorb (carries_absorb h _ _) _ _⟩

theorem c2 : ∃ sp, S.s2.Carries sp := Tables.RunsTo.carries S.runO S.cSR
theorem c3 : ∃ sp, S.s3.Carries sp := Tables.RunsTo.carries S.runB S.c2
theorem c4 : ∃ sp, S.s4.Carries sp := Tables.RunsTo.carries S.runG S.c3
theorem c5 : ∃ sp, S.s5.Carries sp := Tables.RunsTo.carries S.runT S.c4
theorem c6 : ∃ sp, S.s6.Carries sp := Tables.RunsTo.carries S.runK S.c5
/-! ## The bus depth -/

theorem d_eq (hbl : bytecode.length = 2 ^ 23) : S.d = log2Ceil S.pushT := by
  show busDepth S.layout = _
  rw [S.hlayout]
  exact pushDepth_eq hbl _ _ S.hrowsL

/-- **The bus depth**: at least `20`, at most `31`: the push side's total is at most the
stack's plus one. -/
theorem d_bounds (hbl : bytecode.length = 2 ^ 23) : 20 ≤ S.d ∧ S.d ≤ 31 := by
  rw [S.d_eq hbl]
  have hh := heights_length6 S.rowsN S.hrowsL
  have hpT : S.pushT = pushTot S.logMem (Tables.tableHeightsOf S.rowsN) := rfl
  refine ⟨lt_log2Ceil_iff.2 (by
    have := pushTot_ge S.logMem hh
    have := Nat.one_le_two_pow (n := S.logMem)
    omega), ?_⟩
  have h28 := S.hmu30
  rw [S.hlayout, stackLog_eq hbl] at h28
  have hst : Tables.stackTotal (columnKappas S.logMem 19 (Tables.tableHeightsOf S.rowsN)) ≤
      2 ^ 30 := log2Ceil_le_iff.mp (by omega)
  have hp := pushTot_le_stack S.logMem hh
  exact log2Ceil_le_iff.mpr (by
    calc S.pushT ≤ 2 ^ 30 + 1 := by
          rw [hpT]; omega
      _ ≤ 2 ^ 31 := by norm_num)

/-- The stack's total is at most `2^30`. -/
theorem stackTotal_le (hbl : bytecode.length = 2 ^ 23) : Tables.stackTotal S.kappas ≤ 2 ^ 30 := by
  have h28 := S.hmu30
  rw [S.hlayout, stackLog_eq hbl] at h28
  exact log2Ceil_le_iff.mp (by
    show log2Ceil (Tables.stackTotal (columnKappas S.logMem 19 (Tables.tableHeightsOf S.rowsN))) ≤ 30
    omega)

theorem pow_le_bound {a b k : ℕ} (hk : 0 < k) (h : k * 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  have : 2 ^ a ≤ 2 ^ b := le_trans (Nat.le_mul_of_pos_left _ hk) h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this

/-- **The tables' heights are below `31`, the `KECCAK` table's at most `24`.** -/
theorem hs_bounds (hbl : bytecode.length = 2 ^ 23) : (∀ h ∈ S.hs, h < 31) ∧ S.hs.getD 5 0 ≤ 24 := by
  have hst := S.stackTotal_le hbl
  have hh := heights_length6 S.rowsN S.hrowsL
  unfold ChildSegs.kappas at hst
  unfold ChildSegs.hs at hst ⊢
  generalize Tables.tableHeightsOf S.rowsN = l at hst hh ⊢
  match l, hh, hst with
  | [h0, h1, h2, h3, h4, h5], _, hst =>
    rw [show Tables.guestLogBytecode = 19 from rfl, stackTotal_eq] at hst
    have e0 := pow_le_bound (a := h0) (b := 30) (k := 15) (by norm_num) (by omega)
    have e1 := pow_le_bound (a := h1) (b := 30) (k := 15) (by norm_num) (by omega)
    have e2 := pow_le_bound (a := h2) (b := 30) (k := 8) (by norm_num) (by omega)
    have e3 := pow_le_bound (a := h3) (b := 30) (k := 15) (by norm_num) (by omega)
    have e4 := pow_le_bound (a := h4) (b := 30) (k := 14) (by norm_num) (by omega)
    have e5 : h5 ≤ 24 := pow_le_bound (a := h5) (b := 24) (k := 1) (by norm_num)
      (by rw [show (2 : ℕ) ^ 30 = 64 * 2 ^ 24 by norm_num] at hst; omega)
    refine ⟨fun h hm ↦ ?_, e5⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega

theorem hs_lt33 (hbl : bytecode.length = 2 ^ 23) : ∀ h ∈ S.hs, h < 33 :=
  fun h hm ↦ by have := (S.hs_bounds hbl).1 h hm; omega

/-! ## The out-of-domain sample -/

/-- **The out-of-domain sample, read back.** -/
theorem ood_inv : S.xsO = [S.oodV] ∧ S.ood = (fun x ↦ eqEval S.oodZ x, S.oodV) ∧
    S.s2.Sim (S.spfFs.absorb S.oodV dsObserve) := by
  obtain ⟨s'', hsim, h⟩ := Tables.RunsTo.toT S.runO []
  rw [List.append_nil] at h
  obtain ⟨m, hm⟩ : ∃ m, S.layout.stackLog = m + 1 :=
    ⟨S.layout.stackLog - 1, by have := S.hmu20; omega⟩
  have hμ : S.μs - 1 = m := by show S.layout.stackLog - 1 = m; omega
  generalize hp : readOod S.layout.stackLog = p at h
  rw [hm] at hp
  subst hp
  unfold readOod at h
  obtain ⟨z, st1, h1, h2⟩ := Tables.runT_bind_some h
  rw [Tables.runT_sampleN] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨v, st3, h5, h6⟩ := Tables.runT_bind_some h2
  obtain ⟨zs', hxs, rfl⟩ := Tables.runT_readE_some h5
  obtain ⟨e1, e2⟩ := Tables.runT_pure_some h6
  simp only [Tables.TSt.mk.injEq] at e2
  obtain ⟨e3, -, rfl, -, -⟩ := e2
  have hV : S.oodV = v := by show S.xsO.getD 0 0 = v; rw [hxs]; rfl
  have hZ : (S.sR.squeezeN (m + 1)).1 = S.oodZ := by
    show _ = challengeOf S.oodSt :: ((⟨S.oodSt, []⟩ : Fs).squeezeN (S.μs - 1)).1
    rw [hμ]; rfl
  have hZs : (S.sR.squeezeN (m + 1)).2 = S.spfFs := by
    show _ = ((⟨S.oodSt, []⟩ : Fs).squeezeN (S.μs - 1)).2
    rw [hμ]; rfl
  have h3 : S.s2.Sim ((S.sR.squeezeN (m + 1)).2.absorb v dsObserve) := by
    rw [e3] at hsim; exact hsim.symm
  rw [hZs, ← hV] at h3
  refine ⟨by rw [hxs, hV], ?_, h3⟩
  rw [e1]
  show ((fun x ↦ eqEval (S.sR.squeezeN (m + 1)).1 x, v) : StackClaim) = _
  rw [hZ, hV]

theorem spfFs_pend : S.spfFs.pend = [] := squeezeN_pend _ _ rfl

theorem oodZ_length : S.oodZ.length = S.μs := by
  show (challengeOf S.oodSt :: ((⟨S.oodSt, []⟩ : Fs).squeezeN (S.μs - 1)).1).length = _
  rw [List.length_cons, squeezeN_length]
  have := S.hmu20
  show S.layout.stackLog - 1 + 1 = S.layout.stackLog
  omega

/-! ## The bus's challenges -/

/-- The bus challenges' first permutation is the one of the sponge after the value. -/
theorem busSt_eq : S.busSt = S.s2.perm := by
  rw [S.ood_inv.2.2.perm]
  show (⟨S.spfFs.state, [(S.oodV, dsObserve)]⟩ : Fs).perm = _
  simp [Fs.absorb, S.spfFs_pend, rateScalars]

/-- **The bus's challenges, read back.** -/
theorem bus_inv : S.xsB = [] ∧
    S.wb = (challengeOf S.busSt :: ((⟨S.busSt, []⟩ : Fs).squeezeN 15).1,
      ((⟨S.busSt, []⟩ : Fs).squeezeN 15).2.squeeze.1) ∧
    S.s3.Sim ((⟨S.busSt, []⟩ : Fs).squeezeN 15).2.squeeze.2 := by
  obtain ⟨s'', hsim, h⟩ := Tables.RunsTo.toT S.runB []
  rw [List.append_nil] at h
  generalize hp : busChallenges = p at h
  unfold busChallenges at hp
  subst hp
  obtain ⟨w, st2, h3, h4⟩ := Tables.runT_bind_some h
  rw [Tables.runT_sampleN] at h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨b, st3, h5, h6⟩ := Tables.runT_bind_some h4
  rw [Tables.runT_sampleE] at h5
  simp only [Option.some.injEq, Prod.mk.injEq] at h5
  obtain ⟨rfl, rfl⟩ := h5
  obtain ⟨e1, e2⟩ := Tables.runT_pure_some h6
  simp only [Tables.TSt.mk.injEq] at e2
  obtain ⟨e3, -, hz, -, -⟩ := e2
  have hsq : S.s2.squeezeN (2 ^ busBits) =
      (challengeOf S.busSt :: ((⟨S.busSt, []⟩ : Fs).squeezeN 15).1, ((⟨S.busSt, []⟩ : Fs).squeezeN 15).2) := by
    rw [show 2 ^ busBits = 15 + 1 from rfl, Fs.squeezeN_succ, S.busSt_eq]
    rfl
  rw [hsq] at e1 e3
  exact ⟨hz.symm, e1, by rw [e3] at hsim; exact hsim.symm⟩

theorem s3_pend : S.s3.pend = [] := S.bus_inv.2.2.2.trans rfl

theorem wb_length : S.wb.1.length = 16 := by
  rw [S.bus_inv.2.1]
  simp [squeezeN_length]

/-! ## The GKR -/

/-- **The GKR, read back**: it starts and ends with nothing waiting; its point has `d` coordinates
and it has three leaves. -/
theorem gkr_inv (hbl : bytecode.length = 2 ^ 23) : S.s3 = ⟨S.s3.state, []⟩ ∧
    S.s4 = ⟨S.s4.state, []⟩ ∧ S.rG.2.1.length = S.d ∧ S.rG.2.2.length = 3 := by
  have hd := S.d_bounds hbl
  have h3 : S.s3 = ⟨S.s3.state, []⟩ := fs_eq_of_pend_nil S.s3_pend
  have hrun : RunsTo (Tables.gkrPhase S.d) ⟨S.s3.state, []⟩ S.xsG S.rG S.s4 := by
    rw [← h3]; exact S.runG
  obtain ⟨-, -, -, -, -, hsF, hr, hpl⟩ := Tables.gk_walk hrun
  obtain ⟨hvl, hpe⟩ := Tables.gkSl_inv S.s3.state S.xsG (S.d % 2) (S.d / 2)
  exact ⟨h3, fs_eq_of_pend_nil (hsF.2.symm.trans (hpe (Or.inr (by omega)))), by rw [hr]; exact hpl,
    by rw [hr]; exact hvl⟩

/-! ## The ring map -/

/-- **The ring map, read back.** -/
theorem ring_inv : S.xsR = [] ∧
    S.rs.1 = ringTarget S.kc.2.2 (S.rchs.take ringMapWidth) (S.rchs.drop ringMapWidth) ∧
    S.s7.Sim ((⟨S.ringSt, []⟩ : Fs).squeezeN 15).2 ∧
    S.rs.2 = fun r ↦ ringWeight S.kc.2.1 r
      (ringCoefficients (S.rchs.take ringMapWidth) (S.rchs.drop ringMapWidth)) := by
  obtain ⟨s'', hsim, h⟩ := Tables.RunsTo.toT S.runR []
  rw [List.append_nil] at h
  generalize hp : ringSwitch S.kc.2.1 S.kc.2.2 = p at h
  unfold ringSwitch at hp
  subst hp
  obtain ⟨w, st2, h3, h4⟩ := Tables.runT_bind_some h
  rw [Tables.runT_sampleN] at h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨e1, e2⟩ := Tables.runT_pure_some h4
  simp only [Tables.TSt.mk.injEq] at e2
  obtain ⟨e3, -, hz, -, -⟩ := e2
  have hsq : S.s6.squeezeN (2 * ringMapWidth) =
      (challengeOf S.ringSt :: ((⟨S.ringSt, []⟩ : Fs).squeezeN 15).1, ((⟨S.ringSt, []⟩ : Fs).squeezeN 15).2) := by
    rw [show 2 * ringMapWidth = 15 + 1 from rfl, Fs.squeezeN_succ]
    rfl
  rw [hsq] at e1 e3
  exact ⟨hz.symm, by rw [e1]; rfl, by rw [e3] at hsim; exact hsim.symm, by rw [e1]; rfl⟩

theorem rchs_length : S.rchs.length = 16 := by
  show (challengeOf S.ringSt :: ((⟨S.ringSt, []⟩ : Fs).squeezeN 15).1).length = 16
  simp [squeezeN_length]

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
