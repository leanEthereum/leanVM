/-
  LeanVM.Guest.B1.VsC.VkInv

  `verify_keccak`'s honest run read back: the sumchecks' rounds and a layer's words from an
  accepting carried run.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerSpec
public import LeanVM.Guest.B1.KeccakGkr.VkSpec
public import LeanVM.Guest.B1.Tables.RunF
public import LeanVM.Guest.B1.KeccakGkr.LocalRounds

/-!
# Runs read back

An accepting run from a carried sponge is the carried run (`runsTo_toT`, `Tables.runTK`), which is
deterministic: the reads, samples and `require`s read back from it (`vi_readE`, `vi_readN`,
`vi_require`), a grind then a challenge (`vi_grindSample1`), the pack rounds (`vi_pack`:
`packRunF`), the position rounds (`vi_local`: `localRunF`), the plain rounds (`vi_plain`:
`plainRun`), each with its grinds, and a layer (`vi_layer`): its product, its nonces, its messages,
`t`, its grinds and two checks, the claim it returns (`layerClaim`) and the sponge after it; and
`verifyKeccak` (`vi_vk`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Tables

@[expose] public section

/-! ## The carried run -/

/-- **An accepting run is the carried run.** -/
theorem runsTo_toT {α : Type} {p : VerifierProgram α} {s s' : Fs} {xs : List E} {a : α}
    (hpf : PackedFree p) (h : RunsTo p s xs a s') {sp : Sponge} (hc : s.Carries sp) :
    runTK p ⟨s, none, xs, [], []⟩ = some (a, ⟨s', none, [], [], []⟩) := by
  obtain ⟨sp', hc', he⟩ := h sp hc [] [] []
  simp only [List.append_nil] at he
  rw [runT_of_runIdK p hpf ⟨s, none, xs, [], []⟩ sp (tcar_noneK.mpr hc) a _ he]
  obtain ⟨e1, e2⟩ := eq_fsOfTK (tcar_noneK.mpr hc')
  rw [← e1, ← e2]

theorem vi_bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β} {st st'' : TStK}
    {b : β}
    (h : runTK (p >>= f) st = some (b, st'')) :
    ∃ a st', runTK p st = some (a, st') ∧ runTK (f a) st' = some (b, st'') := by
  rw [prog_bind_eq, runT_bindK] at h
  obtain ⟨⟨a, st'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a, st', h1, h2⟩

theorem vi_pure {α : Type} {a b : α} {st st' : TStK}
    (h : runTK (pure a : VerifierProgram α) st = some (b, st')) : b = a ∧ st' = st := by
  change runTK (VerifierProgram.ret a) st = some (b, st') at h
  simp only [runTK, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem vi_ret {α : Type} {a b : α} {st st' : TStK}
    (h : runTK (VerifierProgram.ret a) st = some (b, st')) : b = a ∧ st' = st := vi_pure h

theorem vi_readE {s : Fs} {zs : List E} {os : List (List Opening)} {R : List (Digest × ℕ × ℕ)}
    {x : E} {st' : TStK} (h : runTK VerifierProgram.readScalar ⟨s, none, zs, os, R⟩ = some (x, st')) :
    ∃ zs', zs = x :: zs' ∧ st' = ⟨s.absorb x dsObserve, none, zs', os, R⟩ := by
  cases zs with
  | nil => simp [VerifierProgram.readScalar, runTK] at h
  | cons z zs' =>
    simp only [VerifierProgram.readScalar, runTK, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨zs', rfl, rfl⟩

theorem vi_sampleE (s : Fs) (zs : List E) (os : List (List Opening)) (R : List (Digest × ℕ × ℕ)) :
    runTK VerifierProgram.sampleChallenge ⟨s, none, zs, os, R⟩ =
      some (s.squeeze.1, ⟨s.squeeze.2, none, zs, os, R⟩) :=
  rfl

theorem vi_sampleE' {s : Fs} {zs : List E} {os : List (List Opening)} {R : List (Digest × ℕ × ℕ)}
    {st' : TStK} {x : E} (h : runTK VerifierProgram.sampleChallenge ⟨s, none, zs, os, R⟩ = some (x, st')) :
    x = s.squeeze.1 ∧ st' = ⟨s.squeeze.2, none, zs, os, R⟩ := by
  rw [vi_sampleE] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- `n` reads take the next `n` words, absorbed. -/
theorem vi_readN : ∀ (n : ℕ) (s : Fs) (zs : List E) (os : List (List Opening))
    (R : List (Digest × ℕ × ℕ)) (xs : List E) (st' : TStK),
    runTK (VerifierProgram.readScalars n) ⟨s, none, zs, os, R⟩ = some (xs, st') →
      ∃ rest, xs.length = n ∧ zs = xs ++ rest ∧ st' = ⟨s.absorbAll xs dsObserve, none, rest, os, R⟩
  | 0, s, zs, os, R, xs, st', h => by
    obtain ⟨rfl, rfl⟩ := vi_ret (a := ([] : List E)) h
    exact ⟨zs, rfl, rfl, rfl⟩
  | n + 1, s, zs, os, R, xs, st', h => by
    simp only [VerifierProgram.readScalars] at h
    obtain ⟨x, st1, h1, h2⟩ := vi_bind h
    obtain ⟨zs1, rfl, rfl⟩ := vi_readE h1
    obtain ⟨ys, st2, h3, h4⟩ := vi_bind h2
    obtain ⟨rest, hl, hz, hst⟩ := vi_readN n _ _ _ _ _ _ h3
    obtain ⟨rfl, rfl⟩ := vi_pure h4
    exact ⟨rest, by simp [hl], by rw [hz]; rfl, hst⟩

/-- `n` samples squeeze `n` challenges. -/
theorem vi_sampleN : ∀ (n : ℕ) (s : Fs) (zs : List E) (os : List (List Opening))
    (R : List (Digest × ℕ × ℕ)),
    runTK (VerifierProgram.sampleChallenges n) ⟨s, none, zs, os, R⟩ =
      some ((s.squeezeN n).1, ⟨(s.squeezeN n).2, none, zs, os, R⟩)
  | 0, s, zs, os, R => rfl
  | n + 1, s, zs, os, R => by
    simp only [VerifierProgram.sampleChallenges, prog_bind_eq, runT_bindK, vi_sampleE,
        Option.bind_some]
    rw [vi_sampleN n]
    rfl

theorem vi_sampleN' {n : ℕ} {s : Fs} {zs : List E} {os : List (List Opening)}
    {R : List (Digest × ℕ × ℕ)} {st' : TStK} {xs : List E}
    (h : runTK (VerifierProgram.sampleChallenges n) ⟨s, none, zs, os, R⟩ = some (xs, st')) :
    xs = (s.squeezeN n).1 ∧ st' = ⟨(s.squeezeN n).2, none, zs, os, R⟩ := by
  rw [vi_sampleN] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- **A grind of `bits ≠ 0` bits, then a sample, read back**: the nonce read, its proof of work,
and the sample is the grind's challenge (`grindSqueeze`). -/
theorem vi_grindSample {β : Type} {bits : ℕ} (hb : bits ≠ 0) {k : E → VerifierProgram β} {s : Fs}
    {zs : List E} {os : List (List Opening)} {R : List (Digest × ℕ × ℕ)} {b : β} {st' : TStK}
    (h : runTK (VerifierProgram.grindProofOfWork bits >>= fun _ ↦
      VerifierProgram.sampleChallenge >>= k) ⟨s, none, zs, os, R⟩ = some (b, st')) :
    ∃ n zs', zs = n :: zs' ∧ s.GrindOk bits n ∧
      runTK (k (s.grindSqueeze bits n).1) ⟨(s.grindSqueeze bits n).2, none, zs', os, R⟩ =
        some (b, st') := by
  obtain ⟨u, st1, h1, h2⟩ := vi_bind h
  unfold VerifierProgram.grindProofOfWork at h1
  simp only [hb, ↓reduceIte] at h1
  cases zs with
  | nil => simp [runTK] at h1
  | cons n zs' =>
    simp only [runTK] at h1
    split at h1
    · rename_i hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      obtain ⟨c, st2, h3, h4⟩ := vi_bind h2
      simp only [VerifierProgram.sampleChallenge, runTK, Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      refine ⟨n, zs', rfl, Or.inr hp, ?_⟩
      rw [Fs.grindSqueeze_pos _ hb]
      exact h4
    · simp at h1

theorem vi_require {c : Prop} [Decidable c] {st st' : TStK} {u : Unit}
    (h : runTK (VerifierProgram.require c) st = some (u, st')) : c ∧ st' = st := by
  unfold VerifierProgram.require at h
  split at h
  · rename_i hc
    simp only [runTK, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨hc, h.2.symm⟩
  · simp [runTK] at h

/-- **A grind of `bits ≠ 0` bits then a challenge (`grindSample`), read back.** -/
theorem vi_grindSample1 {bits : ℕ} (hb : bits ≠ 0) {s : Fs} {zs : List E}
    {os : List (List Opening)} {R : List (Digest × ℕ × ℕ)} {y : E} {st' : TStK}
    (h : runTK (grindSample bits) ⟨s, none, zs, os, R⟩ = some (y, st')) :
    ∃ n zs', zs = n :: zs' ∧ s.GrindOk bits n ∧ y = (s.grindSqueeze bits n).1 ∧
      st' = ⟨(s.grindSqueeze bits n).2, none, zs', os, R⟩ := by
  have h' : runTK (VerifierProgram.grindProofOfWork bits >>= fun _ ↦
      VerifierProgram.sampleChallenge >>= fun x ↦ (pure x : VerifierProgram E)) ⟨s, none, zs, os, R⟩ =
      some (y, st') := by
    simpa only [grindSample, bind_pure] using h
  obtain ⟨n, zs', rfl, hok, h2⟩ := vi_grindSample hb h'
  obtain ⟨rfl, rfl⟩ := vi_pure h2
  exact ⟨n, zs', rfl, hok, rfl, rfl⟩

/-! ## Sumchecks -/

/-- **The pack rounds, read back.** -/
theorem vi_pack : ∀ (rs : List E) (v : E) (s : Fs) (zs : List E) (os : List (List Opening))
    (R : List (Digest × ℕ × ℕ)) (res : E × List E) (st' : TStK),
    runTK (keccakPackRounds rs v) ⟨s, none, zs, os, R⟩ = some (res, st') →
      ∃ (ms : List (E × E × E)) (rest : List E), ms.length = rs.length ∧
        zs = ms.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++ rest ∧
        GrindsOk grindBits3 (grinds2 ms) s ∧ res = (packRunF rs ms v s).1 ∧
        st' = ⟨(packRunF rs ms v s).2, none, rest, os, R⟩
  | [], v, s, zs, os, R, res, st', h => by
    obtain ⟨rfl, rfl⟩ := vi_pure (a := ((v, []) : E × List E)) h
    exact ⟨[], zs, rfl, rfl, trivial, rfl, rfl⟩
  | r :: rs, v, s, zs, os, R, res, st', h => by
    rw [keccakPackRounds_cons_eq] at h
    obtain ⟨tail, st0, h3, h4⟩ := vi_bind h
    obtain ⟨rest0, hl, hz, rfl⟩ := vi_readN _ _ _ _ _ _ _ h3
    obtain ⟨y, st2, h5, h6⟩ := vi_bind h4
    obtain ⟨n, zs', rfl, hok, rfl, rfl⟩ := vi_grindSample1 (by rw [grindBits3_eq]; decide) h5
    obtain ⟨r', st3, h7, h8⟩ := vi_bind h6
    obtain ⟨ms, rest, hml, hz', hg, hr, hst⟩ := vi_pack rs _ _ _ _ _ _ _ h7
    obtain ⟨rfl, rfl⟩ := vi_ret h8
    have hl2 : tail.length = 2 := by simpa using hl
    obtain ⟨g1, g2, rfl⟩ := List.length_eq_two.mp hl2
    refine ⟨(g1, g2, n) :: ms, rest, by simp [hml], ?_, ⟨hok, hg⟩, ?_, ?_⟩
    · simp [hz, hz']
    · simp only [packRunF, hr]
    · simp only [packRunF]; exact hst

/-- **The position rounds, read back.** -/
theorem vi_local : ∀ (n : ℕ) (v : E) (s : Fs) (zs : List E) (os : List (List Opening))
    (R : List (Digest × ℕ × ℕ)) (res : List E × E) (st' : TStK),
    runTK (sumcheck v 4 (List.replicate n none)) ⟨s, none, zs, os, R⟩ = some (res, st') →
      ∃ (ms : List (E × E × E × E)) (rest : List E), ms.length = n ∧
        zs = ms.flatMap (fun m ↦ [m.1, m.2.1, m.2.2.1, m.2.2.2]) ++ rest ∧
        GrindsOk grindBits3 (grinds3 ms) s ∧ res = (localRunF ms v s).1 ∧
        st' = ⟨(localRunF ms v s).2, none, rest, os, R⟩
  | 0, v, s, zs, os, R, res, st', h => by
    obtain ⟨rfl, rfl⟩ := vi_pure (a := (([] : List E), v)) h
    exact ⟨[], zs, rfl, rfl, trivial, rfl, rfl⟩
  | n + 1, v, s, zs, os, R, res, st', h => by
    rw [sumcheck4_cons_eq] at h
    obtain ⟨c0, st0, h3, h4⟩ := vi_bind h
    obtain ⟨zs0, rfl, rfl⟩ := vi_readE h3
    obtain ⟨tail, st5, h9, h10⟩ := vi_bind h4
    obtain ⟨rest0, hl, hz, rfl⟩ := vi_readN _ _ _ _ _ _ _ h9
    obtain ⟨y, st2, h5, h6⟩ := vi_bind h10
    obtain ⟨nn, zs', rfl, hok, rfl, rfl⟩ := vi_grindSample1 (by rw [grindBits3_eq]; decide) h5
    obtain ⟨r', st3, h7, h8⟩ := vi_bind h6
    obtain ⟨ms, rest, hml, hz', hg, hr, hst⟩ := vi_local n _ _ _ _ _ _ _ h7
    obtain ⟨rfl, rfl⟩ := vi_ret h8
    have hl2 : tail.length = 2 := by simpa using hl
    obtain ⟨c2, c3, rfl⟩ := List.length_eq_two.mp hl2
    refine ⟨(c0, c2, c3, nn) :: ms, rest, by simp [hml], ?_, ⟨hok, hg⟩, ?_, ?_⟩
    · simp [hz, hz']
    · rw [localRunF_cons, hr]
      rfl
    · rw [localRunF_cons]; exact hst

/-- **The plain rounds, read back.** -/
theorem vi_plain : ∀ (n : ℕ) (v : E) (s : Fs) (zs : List E) (os : List (List Opening))
    (R : List (Digest × ℕ × ℕ)) (res : List E × E) (st' : TStK),
    runTK (sumcheck v 3 (List.replicate n none)) ⟨s, none, zs, os, R⟩ = some (res, st') →
      ∃ (ms : List (E × E × E)) (rest : List E), ms.length = n ∧
        zs = ms.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++ rest ∧
        GrindsOk grindBits2 (grinds2 ms) s ∧
        res = ((plainRun ms v s).1, (plainRun ms v s).2.1) ∧
        st' = ⟨(plainRun ms v s).2.2, none, rest, os, R⟩
  | 0, v, s, zs, os, R, res, st', h => by
    obtain ⟨rfl, rfl⟩ := vi_pure (a := (([] : List E), v)) h
    exact ⟨[], zs, rfl, rfl, trivial, rfl, rfl⟩
  | n + 1, v, s, zs, os, R, res, st', h => by
    rw [sumcheck3_cons_eq] at h
    obtain ⟨c0, st0, h3, h4⟩ := vi_bind h
    obtain ⟨zs0, rfl, rfl⟩ := vi_readE h3
    obtain ⟨tail, st5, h9, h10⟩ := vi_bind h4
    obtain ⟨rest0, hl, hz, rfl⟩ := vi_readN _ _ _ _ _ _ _ h9
    obtain ⟨y, st2, h5, h6⟩ := vi_bind h10
    obtain ⟨nn, zs', rfl, hok, rfl, rfl⟩ := vi_grindSample1 (by rw [grindBits2_eq]; decide) h5
    obtain ⟨r', st3, h7, h8⟩ := vi_bind h6
    obtain ⟨ms, rest, hml, hz', hg, hr, hst⟩ := vi_plain n _ _ _ _ _ _ _ h7
    obtain ⟨rfl, rfl⟩ := vi_ret h8
    have hl2 : tail.length = 1 := by simpa using hl
    obtain ⟨c2, rfl⟩ := List.length_eq_one_iff.mp hl2
    have hev : ∀ q : E, polyEval [c0, v + sumE [c2], c2] q = c0 + q * ((v + c2) + q * c2) := by
      intro q; simp [polyEval, sumE]; ring
    refine ⟨(c0, c2, nn) :: ms, rest, by simp [hml], ?_, ⟨hok, hg⟩, ?_, ?_⟩
    · simp [hz, hz']
    · simp only [plainRun, hr, hev]
      rfl
    · simp only [plainRun, hev] at hst ⊢; exact hst

/-! ## A layer -/

/-- **A layer, read back**: its product, the nonce of the grind before `s`, its pack and position
rounds' messages, `t`, `β`'s nonce, its grinds and two checks, the claim it returns and the sponge
after it. -/
theorem vi_layer {L step : ℕ} {c c' : KeccakClaim} {s : Fs} {zs : List E} {os : List (List Opening)}
    {R : List (Digest × ℕ × ℕ)} {st' : TStK}
    (h : runTK (verifyKeccakLayer L step c) ⟨s, none, zs, os, R⟩ = some (c', st')) :
    ∃ (product : List E) (n : E) (packMsgs : List (E × E × E)) (localMsgs : List (E × E × E × E))
      (t : E × E × E) (nb : E) (rest : List E), product.length = productBits ∧
      packMsgs.length = c.point.length ∧ localMsgs.length = keccakLocalBits ∧
      LayerGrinds c s product n packMsgs localMsgs t nb ∧
      zs = product ++ [n] ++ packMsgs.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++
        localMsgs.flatMap (fun m ↦ [m.1, m.2.1, m.2.2.1, m.2.2.2]) ++ [t.1, t.2.1, t.2.2] ++ [nb] ++
          rest ∧
      projectedOf c product + keccakIota L step c * sumE c.mu = c.value ∧
      LayerFinal c s product n packMsgs localMsgs t ∧
      c' = layerClaim c s product n packMsgs localMsgs t nb ∧
      st' = ⟨(layerBeta c s product n packMsgs localMsgs t nb).2, none, rest, os, R⟩ := by
  rw [verifyKeccakLayer_packed] at h
  unfold verifyKeccakLayerPacked at h
  obtain ⟨product, st1, h1, h2⟩ := vi_bind h
  obtain ⟨rest1, hpl, hz1, rfl⟩ := vi_readN _ _ _ _ _ _ _ h1
  obtain ⟨u, st2, h3, h4⟩ := vi_bind h2
  obtain ⟨hproj, rfl⟩ := vi_require h3
  obtain ⟨n, rest2, rfl, hgr, h6⟩ := vi_grindSample
    (by rw [show grindingBits (productBits - 1) = 6 from sGrindBits_eq]; decide) h4
  obtain ⟨res, st4, h7, h8⟩ := vi_bind h6
  obtain ⟨packMsgs, rest3, hpm, hz2, hgP, hr, rfl⟩ := vi_pack _ _ _ _ _ _ _ _ h7
  obtain ⟨vL, chs⟩ := res
  obtain ⟨res2, st5, h9, h10⟩ := vi_bind h8
  obtain ⟨localMsgs, rest4, hlm, hz3, hgL, hr2, rfl⟩ := vi_local _ _ _ _ _ _ _ _ h9
  obtain ⟨locPt, vR⟩ := res2
  obtain ⟨tl, st6, h11, h12⟩ := vi_bind h10
  obtain ⟨rest5, htl, hz4, rfl⟩ := vi_readN _ _ _ _ _ _ _ h11
  obtain ⟨t0, t1, t2, rfl⟩ := List.length_eq_three.mp htl
  obtain ⟨u2, st7, h13, h14⟩ := vi_bind h12
  obtain ⟨hfin, rfl⟩ := vi_require h13
  obtain ⟨nb, rest6, rfl, hgB, h16⟩ := vi_grindSample
    (by rw [show grindingBits 2 = 1 from grindBits2_eq]; decide) h14
  obtain ⟨rfl, rfl⟩ := vi_pure h16
  simp only [Prod.ext_iff] at hr hr2
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨rfl, rfl⟩ := hr2
  refine ⟨product, n, packMsgs, localMsgs, (t0, t1, t2), nb, rest6, hpl, hpm, hlm,
    ⟨hgr, hgP, hgL, hgB⟩, ?_, hproj, hfin, rfl, rfl⟩
  rw [hz1, hz2, hz3, hz4]; simp

/-! ## The layers -/

/-- A layer's words: the product, the nonce, the pack and position rounds' messages, `t`, `β`'s
nonce. -/
abbrev LT : Type := List E × E × List (E × E × E) × List (E × E × E × E) × (E × E × E) × E

/-- The words a layer reads. -/
def ltXs (T : LT) : List E :=
  T.1 ++ [T.2.1] ++ T.2.2.1.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++
    T.2.2.2.1.flatMap (fun m ↦ [m.1, m.2.1, m.2.2.1, m.2.2.2]) ++
    [T.2.2.2.2.1.1, T.2.2.2.2.1.2.1, T.2.2.2.2.1.2.2] ++ [T.2.2.2.2.2]

/-- The claim and the sponge after the layers. -/
def chainEnd : List ℕ → KeccakClaim → Fs → List LT → KeccakClaim × Fs
  | _ :: steps, c, s, T :: Ts =>
    chainEnd steps (layerClaim c s T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2)
      (layerBeta c s T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2).2 Ts
  | _, c, s, _ => (c, s)

/-- What the layers' words satisfy: their lengths, each layer's grinds and two checks. -/
def ChainOk (L : ℕ) : List ℕ → KeccakClaim → Fs → List LT → Prop
  | a :: steps, c, s, T :: Ts =>
    T.1.length = productBits ∧ T.2.2.1.length = c.point.length ∧
      T.2.2.2.1.length = keccakLocalBits ∧
      LayerGrinds c s T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2 ∧
      projectedOf c T.1 + keccakIota L a c * sumE c.mu = c.value ∧
      LayerFinal c s T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.1 ∧
      ChainOk L steps (layerClaim c s T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2)
        (layerBeta c s T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2).2 Ts
  | [], _, _, [] => True
  | _, _, _, _ => False

/-- **The layers, read back.** -/
theorem vi_layers {L : ℕ} : ∀ (steps : List ℕ) (c : KeccakClaim) (s : Fs) (zs : List E)
    (os : List (List Opening)) (R : List (Digest × ℕ × ℕ)) (c' : KeccakClaim) (st' : TStK),
    runTK (keccakLayers L steps c) ⟨s, none, zs, os, R⟩ = some (c', st') →
      ∃ (Ts : List LT) (rest : List E), ChainOk L steps c s Ts ∧
        zs = Ts.flatMap ltXs ++ rest ∧ c' = (chainEnd steps c s Ts).1 ∧
        st' = ⟨(chainEnd steps c s Ts).2, none, rest, os, R⟩
  | [], c, s, zs, os, R, c', st', h => by
    obtain ⟨rfl, rfl⟩ := vi_pure (a := c) h
    exact ⟨[], zs, trivial, rfl, rfl, rfl⟩
  | a :: steps, c, s, zs, os, R, c', st', h => by
    obtain ⟨c1, st1, h1, h2⟩ := vi_bind h
    obtain ⟨product, n, packMsgs, localMsgs, t, nb, rest1, hpl, hpm, hlm, hgr, hz, hproj, hfin, rfl,
      rfl⟩ := vi_layer h1
    obtain ⟨Ts, rest, hok, hz', rfl, rfl⟩ := vi_layers steps _ _ _ _ _ _ _ h2
    refine ⟨(product, n, packMsgs, localMsgs, t, nb) :: Ts, rest,
      ⟨hpl, hpm, hlm, hgr, hproj, hfin, hok⟩, ?_, rfl, rfl⟩
    rw [hz, hz']
    simp [ltXs]

/-! ## `verifyKeccak` -/

theorem sampleChallenges_one_bind {β : Type} (K : List E → VerifierProgram β) :
    (VerifierProgram.sampleChallenges 1 >>= K) =
      VerifierProgram.sampleChallenge >>= fun x ↦ K [x] := by
  simp only [VerifierProgram.sampleChallenges, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

set_option maxRecDepth 20000 in
/-- **`verifyKeccak`, read back**: the segment's nonce, the committed word, the layers' words, the
openings' rounds, the word, the slices; the grinds and the two opening checks; the results and the
sponge after the slices. -/
theorem vi_vk {τ : ℕ} {inst outs : List E} {f xs op point slices : List E} {word : E} {S' : Fs}
    (hshape : inst.length = τ ∧ outs.length = keccakStateLanes ∧ 4 ≤ τ)
    (h : runTK (verifyKeccak τ inst outs) ⟨⟨f, []⟩, none, xs, [], []⟩ =
      some (([⟨qkeccak, op, word⟩], point, slices), ⟨S', none, [], [], []⟩)) :
    ∃ (n committed : E) (Ts : List LT) (mO mI mS : List (E × E × E)),
      let s1 := (⟨f, []⟩ : Fs).grindSqueeze segGrindBits n
      let s2 := s1.2.squeezeN keccakLaneBits
      let c0 := vkFirst inst outs committed [s1.1] s2.1
      let L := chainEnd (List.range keccakDepth) c0 (s2.2.absorb committed dsObserve) Ts
      let O := plainRun mO committed L.2
      let I := plainRun mI L.1.value (O.2.2.absorb word dsObserve)
      let S := plainRun mS I.2.1 I.2.2
      (⟨f, []⟩ : Fs).GrindOk segGrindBits n ∧
      ChainOk τ (List.range keccakDepth) c0 (s2.2.absorb committed dsObserve) Ts ∧
      mO.length = 6 ∧ mI.length = 4 ∧ mS.length = 6 ∧ slices.length = 64 ∧
      GrindsOk grindBits2 (grinds2 mO) L.2 ∧
      GrindsOk grindBits2 (grinds2 mI) (O.2.2.absorb word dsObserve) ∧
      GrindsOk grindBits2 (grinds2 mS) I.2.2 ∧
      ((foldAll O.1 (keccakSlotWeights τ c0 1 1)).headD []).headD 0 * word = O.2.1 ∧
      multilinearEval L.1.mu I.1 * dot ((foldAll S.1 (keccakSlotWeights τ L.1 0 2)).headD [])
        slices = S.2.1 ∧
      S' = S.2.2.absorbAll slices dsObserve ∧
      xs = [n] ++ [committed] ++ Ts.flatMap ltXs ++ mO.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++
        [word] ++ mI.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++
        mS.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++ slices ∧
      op = inst.take 4 ++ inst.drop 4 ++ O.1 ∧
      point = I.1 ++ L.1.point.take (τ - 4) ++ S.1 := by
  rw [verifyKeccak_body τ inst outs hshape, sampleChallenges_one_bind] at h
  obtain ⟨n, zs0, hz0, hgS, a2⟩ := vi_grindSample (by rw [segGrindBits_eq]; decide) h
  obtain ⟨rl, sB, a3, a4⟩ := vi_bind a2
  obtain ⟨rfl, rfl⟩ := vi_sampleN' a3
  obtain ⟨committed, sC, a5, a6⟩ := vi_bind a4
  obtain ⟨zs1, hz1, rfl⟩ := vi_readE a5
  obtain ⟨claim, sD, a7, a8⟩ := vi_bind a6
  obtain ⟨Ts, rest1, hok, hz2, rfl, rfl⟩ := vi_layers _ _ _ _ _ _ _ _ a7
  obtain ⟨o, sE, a9, a10⟩ := vi_bind a8
  rw [keccakOpen_eq] at a9
  obtain ⟨x, sF, a11, a12⟩ := vi_bind a9
  obtain ⟨mO, rest2, hmO, hz3, hgO, rfl, rfl⟩ := vi_plain _ _ _ _ _ _ _ _ a11
  obtain ⟨rfl, rfl⟩ := vi_ret a12
  obtain ⟨wd, sG, a13, a14⟩ := vi_bind a10
  obtain ⟨zs2, hz4, rfl⟩ := vi_readE a13
  obtain ⟨u, sH, a15, a16⟩ := vi_bind a14
  obtain ⟨hchkO, rfl⟩ := vi_require a15
  obtain ⟨y, sI, a17, a18⟩ := vi_bind a16
  obtain ⟨mI, rest3, hmI, hz5, hgI, rfl, rfl⟩ := vi_plain _ _ _ _ _ _ _ _ a17
  obtain ⟨o2, sJ, a19, a20⟩ := vi_bind a18
  rw [keccakOpen_eq] at a19
  obtain ⟨x2, sK, a21, a22⟩ := vi_bind a19
  obtain ⟨mS, rest4, hmS, hz6, hgS', rfl, rfl⟩ := vi_plain _ _ _ _ _ _ _ _ a21
  obtain ⟨rfl, rfl⟩ := vi_ret a22
  obtain ⟨sl, sL, a23, a24⟩ := vi_bind a20
  obtain ⟨rest5, hsl, hz7, rfl⟩ := vi_readN _ _ _ _ _ _ _ a23
  obtain ⟨u2, sM, a25, a26⟩ := vi_bind a24
  obtain ⟨hchkI, rfl⟩ := vi_require a25
  obtain ⟨hr, hst⟩ := vi_pure a26
  simp only [qkeccakSlotBits_eq'] at hmO hmS
  simp only [Prod.mk.injEq, List.cons.injEq, ColumnClaim.mk.injEq, and_true, true_and] at hr
  simp only [TStK.mk.injEq] at hst
  simp only [and_assoc] at hr
  simp only at hchkO hchkI hok
  obtain ⟨hop, rfl, hpt, rfl⟩ := hr
  obtain ⟨hS, -, rfl, -, -⟩ := hst
  refine ⟨n, committed, Ts, mO, mI, mS, hgS, hok, hmO, hmI, hmS, hsl, hgO, hgI, hgS', hchkO, hchkI,
    hS, ?_, hop, hpt⟩
  rw [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]
  simp

end
end LeanVM.Guest.B1.VerifySub
