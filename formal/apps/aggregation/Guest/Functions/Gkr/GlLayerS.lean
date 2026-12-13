/-
  Guest.Functions.Gkr.GlLayerS

  `gkr_layer__L{p}_L{o}` is one step of two levels of the specification's GKR walk, between two
  layer slots.
-/

module

public import Guest.Functions.Gkr.GlLayerV
public import Guest.Functions.Gkr.Layer
import Guest.Functions.Gkr.Spec
import Guest.Functions.Common.Run
import Guest.Functions.Tables.Basic
import Guest.Value.Bits
import Guest.Value.FieldBits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# A radix-four layer, soundly

`gl_layer`: a call of `gkr_layer__L{p}_L{o}` (`glLayerName`) at `x_m = g^m`, `x_j = g^j`,
`j = 4m + p`, `start_g = g^(2 - o)` runs `gkrStep 2` from the slot of `L = 2j + 2 - o`, its point
in row `j + 1`, to the slot of `L + 2`, its point in row `j + 2` (`LyB`). Its `L` rounds are the
head's `2p` from the combiner's state, the loop's `8m` (`glLoop_sound`, `glIters_append`) and the
tail's `2 - o` from the pointer the last record holds, one run (`gkrRun_append3`); the children are
three blocks of four absorbed, then two squeezes (`kids_eq`).
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Transcript Iop
open Common Common.Parameters

@[expose] public section

/-- `gkr_layer__L{p}_L{o}`. -/
def glLayerName : ℕ → ℕ → FnId
  | 0, 0 => fn_idx% «gkr_layer__L0_L0»
  | 1, 0 => fn_idx% «gkr_layer__L1_L0»
  | 2, 0 => fn_idx% «gkr_layer__L2_L0»
  | 3, 0 => fn_idx% «gkr_layer__L3_L0»
  | 0, _ => fn_idx% «gkr_layer__L0_L1»
  | 1, _ => fn_idx% «gkr_layer__L1_L1»
  | 2, _ => fn_idx% «gkr_layer__L2_L1»
  | _, _ => fn_idx% «gkr_layer__L3_L1»

/-- **A layer's call is its condition.** -/
theorem glLayer_iff (p o : ℕ) (hp : p < 4) (ho : o < 2) (rd : Reader)
    (layers rounds pts xm xj start gmu tabs stream : E) :
    coreProgram.Rel rd (glLayerName p o) [layers, rounds, pts, xm, xj, start, gmu, tabs, stream] [] ↔
      GlLayerV rd p o (glLoopName p o) layers rounds pts xm xj start tabs :=
  match p, o, hp, ho with
  | 0, 0, _, _ => glLayer_iff00 rd layers rounds pts xm xj start gmu tabs stream
  | 1, 0, _, _ => glLayer_iff10 rd layers rounds pts xm xj start gmu tabs stream
  | 2, 0, _, _ => glLayer_iff20 rd layers rounds pts xm xj start gmu tabs stream
  | 3, 0, _, _ => glLayer_iff30 rd layers rounds pts xm xj start gmu tabs stream
  | 0, 1, _, _ => glLayer_iff01 rd layers rounds pts xm xj start gmu tabs stream
  | 1, 1, _, _ => glLayer_iff11 rd layers rounds pts xm xj start gmu tabs stream
  | 2, 1, _, _ => glLayer_iff21 rd layers rounds pts xm xj start gmu tabs stream
  | 3, 1, _, _ => glLayer_iff31 rd layers rounds pts xm xj start gmu tabs stream

/-! ## Words and sponges -/

theorem mulG_eq {k : ℕ} (hk : k < 64) (x : E) : mulG k x = x * gen ^ k := by
  cases k with
  | zero => simp [mulG]
  | succ k => exact congrArg (x * ·) (word_two_pow hk)

/-- Absorbing up to four scalars at a full queue: one permutation, then the scalars waiting. -/
theorem fs_absorbAll_full (s : Fs) (hs : s.pend.length = 4) (xs : List E) (h1 : 0 < xs.length)
    (hx : xs.length ≤ 4) (t : ℕ) : s.absorbAll xs t = ⟨s.perm, xs.map (·, t)⟩ := by
  match xs, h1 with
  | x :: rest, _ =>
    rw [Fs.absorbAll_cons]
    have h1 : s.absorb x t = ⟨s.perm, [(x, t)]⟩ := by simp [Fs.absorb, hs, rateScalars]
    rw [h1, absorbAll_short _ rest t (by simp at hx ⊢; omega)]
    simp

/-- Twelve words at `p·g^b`, as `vc` reads them. -/
theorem readsAt_twelve {rd : Reader} {p : E} {b : ℕ} {e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 : E}
    (h0 : LoadHolds rd p b e0) (h1 : LoadHolds rd p (b + 1) e1)
    (h2 : LoadHolds rd p (b + 2) e2) (h3 : LoadHolds rd p (b + 3) e3)
    (h4 : LoadHolds rd p (b + 4) e4) (h5 : LoadHolds rd p (b + 5) e5)
    (h6 : LoadHolds rd p (b + 6) e6) (h7 : LoadHolds rd p (b + 7) e7)
    (h8 : LoadHolds rd p (b + 8) e8) (h9 : LoadHolds rd p (b + 9) e9)
    (h10 : LoadHolds rd p (b + 10) e10) (h11 : LoadHolds rd p (b + 11) e11) :
    ReadsAt rd (p * gen ^ b) ([e0, e1, e2, e3] ++ ([e4, e5, e6, e7] ++ [e8, e9, e10, e11])) := by
  intro k hk
  rw [loadHolds_mul_gen_pow]
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hk ⊢
  interval_cases k
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- The four scalars `xs` waiting, each observed. -/
def obsPend (xs : List E) : List (E × ℕ) := xs.map (·, dsObserve)

/-- **A layer's children**: from a state `S`, nothing waiting, three blocks of four children
absorbed a permutation each, then two squeezes. -/
theorem kids_eq (S : KeccakState) (ch0 ch1 ch2 : List E) (h0 : ch0.length = 4)
    (h1 : ch1.length = 4) (h2 : ch2.length = 4) :
    ((((⟨S, []⟩ : Fs).absorbAll ch0 dsObserve).absorbAll ch1 dsObserve).absorbAll ch2
        dsObserve).squeezeN 2 =
      ([cellsOfState (⟨(⟨(⟨S, obsPend ch0⟩ : Fs).perm, obsPend ch1⟩ : Fs).perm, obsPend ch2⟩ : Fs).perm
          false 0,
        cellsOfState (⟨(⟨(⟨(⟨S, obsPend ch0⟩ : Fs).perm, obsPend ch1⟩ : Fs).perm, obsPend ch2⟩ :
          Fs).perm, []⟩ : Fs).perm false 0],
        ⟨(⟨(⟨(⟨(⟨S, obsPend ch0⟩ : Fs).perm, obsPend ch1⟩ : Fs).perm, obsPend ch2⟩ : Fs).perm, []⟩ :
          Fs).perm, []⟩) := by
  have a0 : (⟨S, []⟩ : Fs).absorbAll ch0 dsObserve = ⟨S, obsPend ch0⟩ := by
    rw [absorbAll_short _ _ _ (by simp [h0]), List.nil_append]
    rfl
  rw [a0, fs_absorbAll_full ⟨S, obsPend ch0⟩ (by simp [obsPend, h0]) ch1 (by omega) (by omega),
    fs_absorbAll_full ⟨_, ch1.map (·, dsObserve)⟩ (by simp [h1]) ch2 (by omega) (by omega)]
  simp only [Fs.squeezeN, Fs.squeeze, cellsOfState_zero, obsPend]

/-- **Three runs of rounds in sequence**, each from the last one's state with nothing waiting. -/
theorem gkrRun_append3 {c1 c2 c3 : List (List E)} {e1 e2 e3 : List E} (h1 : c1.length = e1.length)
    (h2 : c2.length = e2.length) (claim : E) (S : KeccakState) :
    gkrRun (c1 ++ c2 ++ c3) (e1 ++ e2 ++ e3) claim ⟨S, []⟩ =
      ((gkrRun c1 e1 claim ⟨S, []⟩).1 ++
          (gkrRun c2 e2 (gkrRun c1 e1 claim ⟨S, []⟩).2.1
            ⟨(gkrRun c1 e1 claim ⟨S, []⟩).2.2.state, []⟩).1 ++
          (gkrRun c3 e3 (gkrRun c2 e2 (gkrRun c1 e1 claim ⟨S, []⟩).2.1
            ⟨(gkrRun c1 e1 claim ⟨S, []⟩).2.2.state, []⟩).2.1
            ⟨(gkrRun c2 e2 (gkrRun c1 e1 claim ⟨S, []⟩).2.1
              ⟨(gkrRun c1 e1 claim ⟨S, []⟩).2.2.state, []⟩).2.2.state, []⟩).1,
        (gkrRun c3 e3 (gkrRun c2 e2 (gkrRun c1 e1 claim ⟨S, []⟩).2.1
            ⟨(gkrRun c1 e1 claim ⟨S, []⟩).2.2.state, []⟩).2.1
            ⟨(gkrRun c2 e2 (gkrRun c1 e1 claim ⟨S, []⟩).2.1
              ⟨(gkrRun c1 e1 claim ⟨S, []⟩).2.2.state, []⟩).2.2.state, []⟩).2) := by
  rw [gkrRun_append _ _ _ _ _ _ (by simp [h1, h2]), gkrRun_append _ _ _ _ _ _ h1]
  have p1 := fs_eta_nil (gkrRun_pend c1 e1 claim ⟨S, []⟩ rfl)
  generalize gkrRun c1 e1 claim ⟨S, []⟩ = r1 at p1 ⊢
  obtain ⟨x1, f1, s1⟩ := r1
  dsimp only at p1 ⊢
  rw [← p1]
  have p2 := fs_eta_nil (gkrRun_pend c2 e2 f1 s1 (by rw [p1]))
  generalize gkrRun c2 e2 f1 s1 = r2 at p2 ⊢
  obtain ⟨x2, f2, s2⟩ := r2
  dsimp only at p2 ⊢
  rw [← p2, List.append_assoc]

/-! ## The layer -/

theorem sqE_pow3 (x : E) : sqE x * x = x ^ 3 := by unfold sqE; ring

theorem sqE_pow6 (x : E) : sqE (sqE x * x) = x ^ 6 := by unfold sqE; ring

theorem sqE_pow8 (x : E) : sqE (sqE (sqE x)) = x ^ 8 := by unfold sqE; ring

theorem pow40_eq (x : E) : pow40 x = x ^ 40 := by unfold pow40 sqE; ring

/-- A tree's value from its four children is `multilinearEval` at the two coordinates. -/
theorem glVal_eq (e0 e1 e2 e3 y0 y1 : E) :
    glVal e0 e1 e2 e3 y0 y1 = multilinearEval [e0, e1, e2, e3] [y0, y1] := by
  simp only [glVal, multilinearEval, List.foldl, foldPairs, List.headD]
  ring

/-- At an odd `o`, the zero after the last challenges goes with the rest. -/
theorem oddPad_imp {rd : Reader} {o : ℕ} {n : E} {P : Prop} (h : oddPad rd o n P) : P := by
  unfold oddPad at h
  split at h
  · exact h.2
  · exact h

/-- **A radix-four layer, soundly**: a call of `gkr_layer__L{p}_L{o}` at `x_m = g^m`,
`x_j = g^(4m + p)`, `start_g = g^(2 - o)` is a step of two levels from the slot of `2j + 2 - o` to
the next. -/
theorem gl_layer {p o : ℕ} (hp : p < 4) (ho : o < 2) {rd : Reader}
    {layers rounds pts gmu tabs stream : E} {m : ℕ} (hj : 4 * m + p < 2 ^ 30)
    (hrel : coreProgram.Rel rd (glLayerName p o)
      [layers, rounds, pts, gen ^ m, gen ^ (4 * m + p), gen ^ (2 - o), gmu, tabs, stream] []) :
    LyB rd o layers pts (4 * m + p) := by
  intro S cur st pos hslot
  rw [glLayer_iff p o hp ho] at hrel
  obtain ⟨t, ht, cur', hcur, hperm⟩ := hrel
  rw [permFrom_iff (pend := []) (by simp)] at hperm
  obtain ⟨ws, hw, v0, hv0, v1, hv1, v2, hv2, pos', hpos, hloop⟩ := hperm
  set j := 4 * m + p with hjdef
  have eL : layers * sqE (sqE (gen ^ j * gen ^ j * gen ^ (2 - o)) *
      (gen ^ j * gen ^ j * gen ^ (2 - o))) = layers * gen ^ (6 * (2 * j + 2 - o)) := by
    rw [sqE_pow6, show 2 * j + 2 - o = j + j + (2 - o) by omega]; ring
  have erow : pts * pow40 (gen ^ j * gen) = pts * gen ^ (40 * (j + 1)) := by
    rw [pow40_eq]; ring
  rw [eL] at ht hcur hv0 hv1 hv2 hpos hloop
  rw [erow] at hloop
  generalize hLd : layers * gen ^ (6 * (2 * j + 2 - o)) = L at hloop
  generalize hrowd : pts * gen ^ (40 * (j + 1)) = row at hloop hslot
  rw [loadHolds_mul_gen_pow] at ht hcur hv0 hv1 hv2 hpos
  -- the slot
  obtain ⟨⟨t1, ht1, hptr⟩, hcur1, hvl, hvals, hpl, hpt, -⟩ := hslot
  obtain rfl := loadHolds_unique ht ht1
  obtain rfl := loadHolds_unique hcur1 hcur
  obtain rfl := hw.eq_capOf hptr
  obtain ⟨w0, w1, w2, hw3⟩ : ∃ a b c, st.values = [a, b, c] := by
    match h : st.values, hvl with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  rw [hw3] at hvals
  obtain rfl : v0 = w0 := loadHolds_unique hv0 (hvals 0 (by norm_num))
  obtain rfl : v1 = w1 := loadHolds_unique hv1 (hvals 1 (by norm_num))
  obtain rfl : v2 = w2 := loadHolds_unique hv2 (hvals 2 (by norm_num))
  -- the combiner: the state the slot's pointer names, squeezed
  rw [perm_congr_capOf (capOf_ofCap_capOf S) []] at hloop
  set s := (⟨S, []⟩ : Fs) with hsdef
  have hlam : cellsOfState s.perm false 0 = s.squeeze.1 := cellsOfState_zero _
  rw [hlam] at hloop
  have hclaim0 : v0 + s.squeeze.1 * (v1 + s.squeeze.1 * v2) = polyEval st.values s.squeeze.1 := by
    rw [hw3]
    simp only [polyEval, List.foldr]
    ring
  rw [hclaim0] at hloop
  -- the head's `2p` rounds, from the combiner's state
  obtain ⟨csH, esH, hlH, h4H, hcsH, helH, hesH, hrsH, hpostH⟩ :=
    (gkLoopV_some_iff rd t cur row row 42 _ (2 * p) 0 _ s.perm).mp hloop
  obtain ⟨hpH, hstH, hh0, hh1, hh2, -, hcall, tt, htt, tcur, htcur, tclaim, htcl, htail⟩ :=
    retRun_iff.mp hpostH
  simp only [Nat.mul_zero, pow_zero, mul_one, Nat.add_zero] at hcsH hesH hrsH
  rw [mulG_eq (by omega)] at hh1 hcall htail
  rw [word_two_pow (by omega)] at hcall htail
  rw [sqE_pow3, ← pow_mul, loadHolds_mul_gen_pow, Nat.mul_comm m 3] at htt htcur htcl
  rw [sqE_pow8, ← pow_mul] at htail
  -- the loop's `8m` rounds, between the head record and the tail's
  have LO : GkRoundsOut (8 * m) m rd (rounds * pos') (row * gen ^ (2 * p))
      (row * gen ^ (42 + 2 * p)) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hpos0
    · subst hm0
      exact gkRoundsOut_zero hh0 hh1 hh2
    have hne : 1 + gen ^ m ≠ 0 := by
      intro h0'
      have := gen_pow_inj (by omega) (by decide) ((e_add_eq_zero_iff.mp h0').symm.trans
        (pow_zero gen).symm)
      omega
    have hrun := hcall hne
    rw [← pow_zero gen] at hrun
    obtain ⟨m', -, hN, hall⟩ := glLoop_sound hp ho hrun
    have hmm : m ≤ m' := by
      by_contra hc
      have := gen_pow_inj (by omega) (by omega) hN
      omega
    have := glIters_append (k := 0) (m - 1) fun j _ hj => hall j (by omega) (by omega)
    simpa [show m - 1 + 1 = m by omega] using this
  obtain ⟨tL, curL, claimL, csL, esL, htL, hcurL, hclL, hlL, h4L, hcsL, helL, hesL, tL', htL',
    hcurL', hrunL⟩ := LO
  obtain rfl := loadHolds_unique htL hh0
  obtain rfl := loadHolds_unique hcurL hh1
  obtain rfl := loadHolds_unique hclL hh2
  obtain rfl := loadHolds_unique htt htL'
  obtain rfl := loadHolds_unique htcur hcurL'
  set rH := gkrRun csH esH (polyEval st.values s.squeeze.1) ⟨s.perm, []⟩ with hrH
  obtain ⟨hrsL, hfinL, hptrL⟩ := hrunL rH.2.2.state hstH.ptrOf
  obtain rfl := loadHolds_unique htcl hfinL
  set rL := gkrRun csL esL rH.2.1 ⟨rH.2.2.state, []⟩ with hrL
  -- the tail's `2 - o` rounds, from the pointer the last record holds
  rw [show 2 - o = (1 - o) + 1 by omega] at htail
  obtain ⟨csT, esT, hlT, h4T, hcsT, helT, hesT, wsT, hwT, hrsT, hpostT⟩ :=
    (gkLoopV_none_iff ..).mp htail
  obtain ⟨cT, csT', rfl⟩ : ∃ c cs', csT = c :: cs' :=
    match csT, hlT with
    | c :: cs', _ => ⟨c, cs', rfl⟩
  obtain ⟨fT, esT', rfl⟩ : ∃ f es', esT = f :: es' :=
    match esT, helT with
    | f :: es', _ => ⟨f, es', rfl⟩
  rw [gkrRun_ofWords hwT hptrL] at hrsT hpostT
  set rT := gkrRun (cT :: csT') (fT :: esT') rL.2.1 ⟨rL.2.2.state, []⟩ with hrT
  simp only [Nat.mul_zero, pow_zero, mul_one, Nat.add_zero] at hcsT hesT hrsT
  -- the children
  obtain ⟨e0, he0, e1, he1, e2, he2, e3, he3, hk⟩ := oddPad_imp hpostT
  rw [permFrom_iff (pend := [(e0, dsObserve), (e1, dsObserve), (e2, dsObserve), (e3, dsObserve)])
    (by simp), startOf_some] at hk
  obtain ⟨e4, he4, e5, he5, e6, he6, e7, he7, hk⟩ := hk
  rw [permFrom_iff (pend := [(e4, dsObserve), (e5, dsObserve), (e6, dsObserve), (e7, dsObserve)])
    (by simp), startOf_some] at hk
  obtain ⟨e8, he8, e9, he9, e10, he10, e11, he11, hchk, hk⟩ := hk
  rw [permFrom_iff (pend := [(e8, dsObserve), (e9, dsObserve), (e10, dsObserve), (e11, dsObserve)])
    (by simp), startOf_some, permFrom_iff (pend := []) (by simp), startOf_some] at hk
  obtain ⟨hy0, hy1, hret⟩ := hk
  obtain ⟨k11, hst11, hk11, hc13, hv14, hv15, hv16, hp17, -⟩ := retRun_iff.mp hret
  -- one run of `2j + 2 - o` rounds, its eq factors the slot's point
  have hlen : (csH ++ csL ++ (cT :: csT')).length = 2 * j + 2 - o := by
    simp only [List.length_append, hlH, hlL, hlT]; omega
  have h4 : ∀ c ∈ csH ++ csL ++ (cT :: csT'), c.length = 4 := by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (h | h) | h
    exacts [h4H c h, h4L c h, h4T c h]
  have hes : ReadsAt rd row (esH ++ esL ++ (fT :: esT')) := by
    rw [tbReadsAt_append, tbReadsAt_append, List.length_append, helH, helL,
      show row * gen ^ (2 * p + 8 * m) = row * gen ^ (2 * p) * gen ^ (m * 8) by ring]
    exact ⟨⟨hesH, hesL⟩, hesT⟩
  have hes_eq : esH ++ esL ++ (fT :: esT') = st.point :=
    tbReadsAt_unique hes hpt (by simp only [List.length_append, helH, helL, helT, hpl]; omega)
  have hrun := gkrRun_append3 (c3 := cT :: csT') (e3 := fT :: esT') (hlH.trans helH.symm)
    (hlL.trans helL.symm) (polyEval st.values s.squeeze.1) s.perm
  rw [hes_eq] at hrun
  -- the step
  have hsc := gkr_sumcheck_run (csH ++ csL ++ (cT :: csT')) st.point
    (polyEval st.values s.squeeze.1) s.squeeze.2 (hlen.trans hpl.symm) h4
  have hsq : s.squeeze.2 = ⟨s.perm, []⟩ := rfl
  rw [hsq, hrun] at hsc
  have hpT := fs_eta_nil (gkrRun_pend (cT :: csT') (fT :: esT') rL.2.1 ⟨rL.2.2.state, []⟩ rfl)
  have hcheck : rT.2.1 = polyEval [prodE [e0, e1, e2, e3], prodE [e4, e5, e6, e7],
      prodE [e8, e9, e10, e11]] s.squeeze.1 := by
    rw [e_add_eq_zero_iff.mp hchk]
    simp only [polyEval, prodE, List.foldr, List.foldl]
    ring
  have hstep := gkrStep_run (step := 2) le_rfl false (st := st) (s := s) hsc
    (ch0 := [e0, e1, e2, e3]) (ch1 := [e4, e5, e6, e7]) (ch2 := [e8, e9, e10, e11]) rfl rfl rfl
    hcheck
  rw [hpT, kids_eq _ _ _ _ rfl rfl rfl] at hstep
  dsimp only [obsPend, List.map] at hstep
  -- the next slot
  have hLk : ∀ k w, LoadHolds rd L (12 + k) w →
      LoadHolds rd layers (6 * (2 * j + 2 - o + 2) + k) w := fun k w h => by
    rw [← hLd, loadHolds_mul_gen_pow] at h
    rwa [show 6 * (2 * j + 2 - o + 2) + k = 6 * (2 * j + 2 - o) + (12 + k) by omega]
  have hrs4 : rH.1.length = 2 * p := (gkrRun_length _ _ _ _ (hlH.trans helH.symm)).trans hlH
  have hrsL4 : rL.1.length = 8 * m := (gkrRun_length _ _ _ _ (hlL.trans helL.symm)).trans hlL
  have hxl : ((csH ++ csL ++ (cT :: csT')).flatten ++ ([e0, e1, e2, e3] ++ ([e4, e5, e6, e7] ++
      [e8, e9, e10, e11]))).length = 8 * p + 4 * (8 * m) + (4 * (2 - o) + 12) := by
    simp only [List.length_append, flatten_length_four h4, hlen, List.length_cons,
      List.length_nil]
    omega
  refine ⟨_, _, _, pos' * (sqE (gen ^ m * gen) * (gen ^ m * gen)), hstep, ?_, ⟨⟨k11, ?_,
    hst11.ptrOf⟩, ?_, by simp, fun i hi => ?_, ?_, ?_, ?_⟩⟩
  · -- the words read
    rw [tbReadsAt_append, flatten_length_four h4, hlen]
    refine ⟨?_, ?_⟩
    · rw [List.flatten_append, List.flatten_append, tbReadsAt_append, tbReadsAt_append,
        List.length_append, flatten_length_four h4H, flatten_length_four h4L, hlH, hlL]
      refine ⟨⟨hcsH, ?_⟩, ?_⟩
      · rw [show cur * gen ^ (4 * (2 * p)) = cur * gen ^ (8 * p) by ring]
        exact hcsL
      · rw [show cur * gen ^ (4 * (2 * p) + 4 * (8 * m)) =
          cur * gen ^ (8 * p) * gen ^ (4 * (8 * m)) by ring]
        exact hcsT
    · rw [show 4 * (2 * j + 2 - o) = 8 * p + 4 * (8 * m) + 4 * (2 - o) by omega,
        show cur * gen ^ (8 * p + 4 * (8 * m) + 4 * (2 - o)) =
          cur * gen ^ (8 * p) * gen ^ (4 * (8 * m)) * gen ^ (4 * (2 - o)) by ring]
      exact readsAt_twelve he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11
  · exact hLk 0 k11 hk11
  · rw [word_two_pow (by omega)] at hc13
    convert hLk 1 _ hc13 using 1
    rw [hxl]
    ring
  · interval_cases i
    · exact hLk 2 _ (by rw [glVal_eq] at hv14; exact hv14)
    · exact hLk 3 _ (by rw [glVal_eq] at hv15; exact hv15)
    · exact hLk 4 _ (by rw [glVal_eq] at hv16; exact hv16)
  · simp only [List.length_append, List.length_cons, List.length_nil,
      gkrRun_length _ _ _ _ (hlH.trans helH.symm), gkrRun_length _ _ _ _ (hlL.trans helL.symm),
      gkrRun_length _ _ _ _ (hlT.trans helT.symm), hlH, hlL, hlT]
    omega
  · rw [show pts * gen ^ (40 * (j + 2)) = row * gen ^ 40 by rw [← hrowd]; ring,
      tbReadsAt_append]
    refine ⟨fun k hk => ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil] at hk
      rw [loadHolds_mul_gen_pow]
      interval_cases k
      · exact hy0
      · exact hy1
    · rw [tbReadsAt_append, tbReadsAt_append, List.length_append, hrs4, hrsL4]
      simp only [List.length_cons, List.length_nil]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [show row * gen ^ 40 * gen ^ 2 = row * gen ^ 42 by ring]
        exact hrsH
      · rw [show row * gen ^ 40 * gen ^ 2 * gen ^ (2 * p) = row * gen ^ (42 + 2 * p) by ring]
        exact hrsL
      · rw [show row * gen ^ 40 * gen ^ 2 * gen ^ (2 * p + 8 * m) =
          row * gen ^ (42 + 2 * p) * gen ^ (m * 8) by ring]
        exact hrsT
  · exact hLk 5 _ hp17

end
end LeanVM.Guest.Functions.Tables
