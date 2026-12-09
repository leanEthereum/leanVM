/-
  LeanVM.Guest.B1.Gkr.GlLayerS

  `gkr_layer__L{p}_L{o}` is one step of two levels of the specification's GKR walk, between two
  layer slots, on a table's reader.
-/

module

public import LeanVM.Guest.B1.Gkr.GlLayerV
public import LeanVM.Guest.B1.Gkr.Layer
import LeanVM.Guest.B1.Gkr.Spec
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.B1.Tables.Basic
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# A radix-four layer, soundly

`gl_layer`: a call of `gkr_layer__L{p}_L{o}` (`glLayerName`) at `x_m = g^m`, `x_j = g^j`,
`j = 4m + p`, `start_g = g^(2 - o)` runs `gkrStep 2` from the slot of `L = 2j + 2 - o`, its point
in row `j + 1`, to the slot of `L + 2`, its point in row `j + 2` (`LyB`). Its `L` rounds are the
head's `2p`, the loop's `8m` (`glLoop_sound`, `glIters_append`) and the tail's `2 - o`, one run
(`gkrRunR_append`) that `GkrRunR.sound` reads as `gkrRun`; the children are three blocks of four
absorbed, then two squeezes (`kids_sound`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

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
  | succ k => exact congrArg (x * ·) (B1.word_two_pow hk)

/-- A sponge with nothing waiting is its state. -/
theorem fs_eta_nil {s : Fs} (h : s.pend = []) : s = ⟨s.state, []⟩ := by
  cases s
  simp_all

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
    (h0 : LoadHolds rd.read p b e0) (h1 : LoadHolds rd.read p (b + 1) e1)
    (h2 : LoadHolds rd.read p (b + 2) e2) (h3 : LoadHolds rd.read p (b + 3) e3)
    (h4 : LoadHolds rd.read p (b + 4) e4) (h5 : LoadHolds rd.read p (b + 5) e5)
    (h6 : LoadHolds rd.read p (b + 6) e6) (h7 : LoadHolds rd.read p (b + 7) e7)
    (h8 : LoadHolds rd.read p (b + 8) e8) (h9 : LoadHolds rd.read p (b + 9) e9)
    (h10 : LoadHolds rd.read p (b + 10) e10) (h11 : LoadHolds rd.read p (b + 11) e11) :
    ReadsAt rd (p * gen ^ b) ([e0, e1, e2, e3] ++ ([e4, e5, e6, e7] ++ [e8, e9, e10, e11])) := by
  intro k hk
  rw [loadHolds_mul_gen_pow]
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hk ⊢
  interval_cases k
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- **A layer's children, soundly**: from a token naming `S`, nothing waiting, three blocks of four
children absorbed a permutation each, then two squeezes, are the specification's absorbs and
`squeezeN 2`. -/
theorem kids_sound {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30)
    {S : KeccakState} {t : E} (ht : rd.TokenOf t S) {ch0 ch1 ch2 : List E} (h0 : ch0.length = 4)
    (h1 : ch1.length = 4) (h2 : ch2.length = 4) {k0 k1 k2 k3 k4 k5 y0 k7 k8 y1 k10 k11 : E}
    (p0 : PermR rd t (obsMsgs ch0 dsObserve) k0 k1 k2)
    (p1 : PermR rd k2 (obsMsgs ch1 dsObserve) k3 k4 k5)
    (p2 : PermR rd k5 (obsMsgs ch2 dsObserve) y0 k7 k8)
    (p3 : PermR rd k8 (obsMsgs [] 0) y1 k10 k11) :
    ((((⟨S, []⟩ : Fs).absorbAll ch0 dsObserve).absorbAll ch1 dsObserve).absorbAll ch2
        dsObserve).squeezeN 2 =
      ([y0, y1], ⟨(((((⟨S, []⟩ : Fs).absorbAll ch0 dsObserve).absorbAll ch1 dsObserve).absorbAll
        ch2 dsObserve).squeezeN 2).2.state, []⟩) ∧
      rd.TokenOf k11 (((((⟨S, []⟩ : Fs).absorbAll ch0 dsObserve).absorbAll ch1 dsObserve).absorbAll
        ch2 dsObserve).squeezeN 2).2.state := by
  have a0 : (⟨S, []⟩ : Fs).absorbAll ch0 dsObserve = ⟨S, ch0.map (·, dsObserve)⟩ := by
    rw [absorbAll_short _ _ _ (by simp [h0]), List.nil_append]
  rw [obsMsgs_eq _ _ (by omega)] at p0 p1 p2
  rw [obsMsgs_eq _ _ (by simp)] at p3
  obtain ⟨-, -, t2⟩ := PermR.sound (s := ⟨S, ch0.map (·, dsObserve)⟩) hf hrows (by simp [h0]) p0 ht
  obtain ⟨-, -, t5⟩ := PermR.sound (s := ⟨_, ch1.map (·, dsObserve)⟩) hf hrows (by simp [h1]) p1 t2
  obtain ⟨c8, -, t8⟩ := PermR.sound (s := ⟨_, ch2.map (·, dsObserve)⟩) hf hrows (by simp [h2]) p2 t5
  obtain ⟨c11, -, t11⟩ := PermR.sound (s := ⟨_, []⟩) hf hrows (by simp) p3 t8
  rw [a0, fs_absorbAll_full ⟨S, ch0.map (·, dsObserve)⟩ (by simp [h0]) ch1 (by omega) (by omega),
    fs_absorbAll_full ⟨(⟨S, ch0.map (·, dsObserve)⟩ : Fs).perm, ch1.map (·, dsObserve)⟩
      (by simp [h1]) ch2 (by omega) (by omega)]
  subst c8 c11
  exact ⟨rfl, t11⟩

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

/-- **A radix-four layer, soundly**: on a table's reader, a call of `gkr_layer__L{p}_L{o}` at
`x_m = g^m`, `x_j = g^(4m + p)`, `start_g = g^(2 - o)` is a step of two levels from the slot of
`2j + 2 - o` to the next. -/
theorem gl_layer {p o : ℕ} (hp : p < 4) (ho : o < 2) {rd : Reader} (hf : rd.free = false)
    (hrows : rd.rows ≤ 2 ^ 30) {layers rounds pts gmu tabs stream : E} {m : ℕ}
    (hj : 4 * m + p < 2 ^ 30)
    (hrel : coreProgram.Rel rd (glLayerName p o)
      [layers, rounds, pts, gen ^ m, gen ^ (4 * m + p), gen ^ (2 - o), gmu, tabs, stream] []) :
    LyB rd o layers pts (4 * m + p) := by
  intro S cur st pos hslot
  rw [glLayer_iff p o hp ho] at hrel
  obtain ⟨t, ht, cur', hcur, -, lam, d0, t0, hperm, v0, hv0, v1, hv1, v2, hv2, pos', hpos,
    hloop⟩ := hrel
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
  obtain ⟨⟨t1, ht1, htok⟩, hcur1, hvl, hvals, hpl, hpt, -⟩ := hslot
  obtain rfl := loadHolds_unique ht ht1
  obtain rfl := loadHolds_unique hcur1 hcur
  obtain ⟨w0, w1, w2, hw⟩ : ∃ a b c, st.values = [a, b, c] := by
    match h : st.values, hvl with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  rw [hw] at hvals
  obtain rfl : v0 = w0 := loadHolds_unique hv0 (hvals 0 (by norm_num))
  obtain rfl : v1 = w1 := loadHolds_unique hv1 (hvals 1 (by norm_num))
  obtain rfl : v2 = w2 := loadHolds_unique hv2 (hvals 2 (by norm_num))
  -- the combiner
  rw [permV_iff rfl] at hperm
  obtain ⟨hlam, htok0, -⟩ := PermR.absorbSqueeze (xs := []) (tag := 0) hf hrows (by simp) hperm htok
  change lam = (⟨S, []⟩ : Fs).squeeze.1 at hlam
  change rd.TokenOf t0 (⟨S, []⟩ : Fs).squeeze.2.state at htok0
  -- the head's `2p` rounds
  obtain ⟨csH, esH, hlH, h4H, hcsH, helH, hesH, rsH, finH, tH, hrunH, hrsH, hh0, hh1, hh2, -,
    hcall, tt, htt, tcur, htcur, tclaim, htcl, htail⟩ := GkLoopV.sound hloop
  simp only [Nat.mul_zero, pow_zero, mul_one, Nat.add_zero] at hcsH hesH hrsH
  rw [mulG_eq (by omega)] at hh1 hcall htail
  rw [B1.word_two_pow (by omega)] at hcall htail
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
  obtain ⟨tL, curL, claimL, csL, esL, htL, hcurL, hclL, hlL, h4L, hcsL, helL, hesL, rsL, finL, tL',
    hrunL, hrsL, htL', hcurL', hfinL⟩ := LO
  obtain rfl := loadHolds_unique htL hh0
  obtain rfl := loadHolds_unique hcurL hh1
  obtain rfl := loadHolds_unique hclL hh2
  obtain rfl := loadHolds_unique htt htL'
  obtain rfl := loadHolds_unique htcur hcurL'
  obtain rfl := loadHolds_unique htcl hfinL
  -- the tail's `2 - o` rounds and the children
  obtain ⟨csT, esT, hlT, h4T, hcsT, helT, hesT, rsT, finT, tT, hrunT, hrsT, hpost⟩ :=
    GkLoopV.sound htail
  simp only [Nat.mul_zero, pow_zero, mul_one, Nat.add_zero] at hcsT hesT hrsT
  obtain ⟨e0, he0, e1, he1, e2, he2, e3, he3, -, k0, k1, k2, pk0, e4, he4, e5, he5, e6, he6, e7,
    he7, -, k3, k4, k5, pk1, e8, he8, e9, he9, e10, he10, e11, he11, hchk, -, y0, k7, k8, pk2, -,
    y1, k10, k11, pk3, hy0, hy1, hk11, hc13, hv14, hv15, hv16, hp17, -⟩ := oddPad_imp hpost
  rw [permV_gk] at pk0 pk1 pk2
  rw [permV_iff rfl] at pk3
  -- one run of `2j + 2 - o` rounds, its eq factors the slot's point
  have R := gkrRunR_append (by simp [hlH, helH, hlL, helL])
    (gkrRunR_append (hlH.trans helH.symm) hrunH hrunL) hrunT
  have hlen : (csH ++ csL ++ csT).length = 2 * j + 2 - o := by
    simp only [List.length_append, hlH, hlL, hlT]; omega
  have h4 : ∀ c ∈ csH ++ csL ++ csT, c.length = 4 := by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (h | h) | h
    exacts [h4H c h, h4L c h, h4T c h]
  have hes : ReadsAt rd row (esH ++ esL ++ esT) := by
    rw [tbReadsAt_append, tbReadsAt_append, List.length_append, helH, helL,
      show row * gen ^ (2 * p + 8 * m) = row * gen ^ (2 * p) * gen ^ (m * 8) by ring]
    exact ⟨⟨hesH, hesL⟩, hesT⟩
  have hes_eq : esH ++ esL ++ esT = st.point :=
    tbReadsAt_unique hes hpt (by simp only [List.length_append, helH, helL, helT, hpl]; omega)
  have hclaim0 : v0 + lam * (v1 + lam * v2) = polyEval st.values (⟨S, []⟩ : Fs).squeeze.1 := by
    rw [hw, ← hlam]
    simp only [polyEval, List.foldr]
    ring
  rw [hclaim0, hes_eq] at R
  obtain ⟨hrs, hfin, htokT, hpendT⟩ := GkrRunR.sound hf hrows (fun c hc => (h4 c hc).le) R htok0
  -- the step
  have hsc := gkr_sumcheck_run (csH ++ csL ++ csT) st.point
    (polyEval st.values (⟨S, []⟩ : Fs).squeeze.1) ⟨(⟨S, []⟩ : Fs).squeeze.2.state, []⟩
    (hlen.trans hpl.symm) h4
  have hcheck : (gkrRun (csH ++ csL ++ csT) st.point (polyEval st.values (⟨S, []⟩ : Fs).squeeze.1)
      ⟨(⟨S, []⟩ : Fs).squeeze.2.state, []⟩).2.1 = polyEval [prodE [e0, e1, e2, e3],
        prodE [e4, e5, e6, e7], prodE [e8, e9, e10, e11]] (⟨S, []⟩ : Fs).squeeze.1 := by
    rw [← hfin, e_add_eq_zero_iff.mp hchk, ← hlam]
    simp only [polyEval, prodE, List.foldr, List.foldl]
    ring
  have hstep := gkrStep_run (step := 2) le_rfl false (st := st) (s := ⟨S, []⟩) hsc
    (ch0 := [e0, e1, e2, e3]) (ch1 := [e4, e5, e6, e7]) (ch2 := [e8, e9, e10, e11]) rfl rfl rfl
    hcheck
  rw [fs_eta_nil hpendT] at hstep
  obtain ⟨hky, htokF⟩ := kids_sound hf hrows htokT rfl rfl rfl pk0 pk1 pk2 pk3
  rw [hky] at hstep
  dsimp only at hstep
  -- the next slot
  have hLk : ∀ k w, LoadHolds rd.read L (12 + k) w →
      LoadHolds rd layers (6 * (2 * j + 2 - o + 2) + k) w := fun k w h => by
    rw [← hLd, loadHolds_mul_gen_pow] at h
    rwa [show 6 * (2 * j + 2 - o + 2) + k = 6 * (2 * j + 2 - o) + (12 + k) by omega]
  have hrs4 : rsH.length = 2 * p := (gkrRunR_length (hlH.trans helH.symm) hrunH).trans hlH
  have hrsL4 : rsL.length = 8 * m := (gkrRunR_length (hlL.trans helL.symm) hrunL).trans hlL
  have hrsT4 : rsT.length = 2 - o := (gkrRunR_length (hlT.trans helT.symm) hrunT).trans hlT
  have hxl : ((csH ++ csL ++ csT).flatten ++ ([e0, e1, e2, e3] ++ ([e4, e5, e6, e7] ++
      [e8, e9, e10, e11]))).length = 8 * p + 4 * (8 * m) + (4 * (2 - o) + 12) := by
    simp only [List.length_append, flatten_length_four h4, hlen, List.length_cons,
      List.length_nil]
    omega
  refine ⟨_, _, _, pos' * (sqE (gen ^ m * gen) * (gen ^ m * gen)), hstep, ?_, ⟨⟨k11, ?_, htokF⟩,
    ?_, by simp, fun i hi => ?_, ?_, ?_, ?_⟩⟩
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
  · rw [B1.word_two_pow (by omega)] at hc13
    convert hLk 1 _ hc13 using 1
    rw [hxl]
    ring
  · interval_cases i
    · exact hLk 2 _ (by rw [glVal_eq] at hv14; exact hv14)
    · exact hLk 3 _ (by rw [glVal_eq] at hv15; exact hv15)
    · exact hLk 4 _ (by rw [glVal_eq] at hv16; exact hv16)
  · simp only [List.length_append, List.length_cons, List.length_nil, ← hrs,
      hrs4, hrsL4, hrsT4]
    omega
  · rw [← hrs, show pts * gen ^ (40 * (j + 2)) = row * gen ^ 40 by rw [← hrowd]; ring,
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
end LeanVM.Guest.B1.Tables
