/-
  Guest.Functions.KeccakGkr.VkCHon

  `verify_keccak`'s honest run: its data, read back from the accepting run.
-/

module

public import Guest.Functions.KeccakGkr.LayerSpec
public import Guest.Functions.KeccakGkr.LayerCHon
public import Guest.Functions.KeccakGkr.VkSpec
public import Guest.Functions.Tables.RunF
import Guest.Functions.KeccakGkr.LocalRounds
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# Runs read back

An accepting run from a carried sponge is the carried run (`runsTo_toT`, `Tables.runT`), which is
deterministic: the reads, samples and `require`s read back from it (`vi_readE`, `vi_readN`,
`vi_require`), the pack rounds (`vi_pack`: `packRunF`), the position rounds (`vi_local`:
`localRunF`), the plain rounds (`vi_plain`: `plainRun`), a layer (`vi_layer`): its product, its
nonce, its messages, `t`, its two checks, the claim it returns (`layerClaim`) and the sponge after
it; the layers (`vi_layers`); and `verifyKeccak` (`vi_vk`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier Common
  Common.Grinding Common.Transcript
open LeanVM.Guest.Functions.Tables

@[expose] public section

/-! ## The carried run -/

/-- **An accepting run is the carried run**, to a sponge of the same capacity and queue. -/
theorem runsTo_toT {α : Type} {p : VerifierProgram α} {s s' : Fs} {xs : List E} {a : α}
    (h : RunsTo p s xs a s') :
    ∃ s'', s''.Sim s' ∧ runT p ⟨s, none, xs, [], []⟩ = some (a, ⟨s'', none, [], [], []⟩) := by
  obtain ⟨sp', hc', he⟩ := h ⟨s.state, s.pend, none⟩ ⟨rfl, rfl, rfl⟩ [] [] []
  simp only [List.append_nil] at he
  obtain ⟨s'', hr, hT⟩ := runT_of_runId p ⟨s, none, xs, [], []⟩ _ ⟨rfl, rfl, rfl⟩ a _ he
  rw [hc'.2.2] at hr hT
  exact ⟨s'', ⟨hT.1.symm.trans hc'.1, hT.2.1.symm.trans hc'.2.1⟩, hr⟩

theorem vi_bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β} {st st'' : TSt}
    {b : β}
    (h : runT (p >>= f) st = some (b, st'')) :
    ∃ a st', runT p st = some (a, st') ∧ runT (f a) st' = some (b, st'') := by
  rw [prog_bind_eq, runT_bind] at h
  obtain ⟨⟨a, st'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a, st', h1, h2⟩

theorem vi_pure {α : Type} {a b : α} {st st' : TSt}
    (h : runT (pure a : VerifierProgram α) st = some (b, st')) : b = a ∧ st' = st := by
  change runT (VerifierProgram.ret a) st = some (b, st') at h
  simp only [runT, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem vi_ret {α : Type} {a b : α} {st st' : TSt}
    (h : runT (VerifierProgram.ret a) st = some (b, st')) : b = a ∧ st' = st := vi_pure h

theorem vi_readE {s : Fs} {zs : List E} {os : List (List Opening)} {R : List (Digest256 × ℕ × ℕ × ℕ)}
    {x : E} {st' : TSt} (h : runT VerifierProgram.readScalar ⟨s, none, zs, os, R⟩ = some (x, st')) :
    ∃ zs', zs = x :: zs' ∧ st' = ⟨s.absorb x dsObserve, none, zs', os, R⟩ := by
  cases zs with
  | nil => simp [VerifierProgram.readScalar, runT] at h
  | cons z zs' =>
    simp only [VerifierProgram.readScalar, runT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨zs', rfl, rfl⟩

theorem vi_sampleE (s : Fs) (zs : List E) (os : List (List Opening)) (R : List (Digest256 × ℕ × ℕ × ℕ)) :
    runT VerifierProgram.sampleChallenge ⟨s, none, zs, os, R⟩ =
      some (s.squeeze.1, ⟨s.squeeze.2, none, zs, os, R⟩) :=
  rfl

theorem vi_sampleE' {s : Fs} {zs : List E} {os : List (List Opening)} {R : List (Digest256 × ℕ × ℕ × ℕ)}
    {st' : TSt} {x : E} (h : runT VerifierProgram.sampleChallenge ⟨s, none, zs, os, R⟩ = some (x, st')) :
    x = s.squeeze.1 ∧ st' = ⟨s.squeeze.2, none, zs, os, R⟩ := by
  rw [vi_sampleE] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- `n` reads take the next `n` words, absorbed. -/
theorem vi_readN : ∀ (n : ℕ) (s : Fs) (zs : List E) (os : List (List Opening))
    (R : List (Digest256 × ℕ × ℕ × ℕ)) (xs : List E) (st' : TSt),
    runT (VerifierProgram.readScalars n) ⟨s, none, zs, os, R⟩ = some (xs, st') →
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
    (R : List (Digest256 × ℕ × ℕ × ℕ)),
    runT (VerifierProgram.sampleChallenges n) ⟨s, none, zs, os, R⟩ =
      some ((s.squeezeN n).1, ⟨(s.squeezeN n).2, none, zs, os, R⟩)
  | 0, s, zs, os, R => rfl
  | n + 1, s, zs, os, R => by
    simp only [VerifierProgram.sampleChallenges, prog_bind_eq, runT_bind, vi_sampleE,
        Option.bind_some]
    rw [vi_sampleN n]
    rfl

theorem vi_sampleN' {n : ℕ} {s : Fs} {zs : List E} {os : List (List Opening)}
    {R : List (Digest256 × ℕ × ℕ × ℕ)} {st' : TSt} {xs : List E}
    (h : runT (VerifierProgram.sampleChallenges n) ⟨s, none, zs, os, R⟩ = some (xs, st')) :
    xs = (s.squeezeN n).1 ∧ st' = ⟨(s.squeezeN n).2, none, zs, os, R⟩ := by
  rw [vi_sampleN] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- **A grind of `bits ≠ 0` bits, then a sample, read back**: the nonce read, its proof of work,
and the sample is the grind's challenge (`grindSqueeze`). -/
theorem vi_grindSample {β : Type} {bits : ℕ} (hb : bits ≠ 0) {k : E → VerifierProgram β} {s : Fs}
    {zs : List E} {os : List (List Opening)} {R : List (Digest256 × ℕ × ℕ × ℕ)} {b : β} {st' : TSt}
    (h : runT (VerifierProgram.grindProofOfWork bits >>= fun _ ↦
      VerifierProgram.sampleChallenge >>= k) ⟨s, none, zs, os, R⟩ = some (b, st')) :
    ∃ n zs', zs = n :: zs' ∧ s.GrindOk bits n ∧
      runT (k (s.grindSqueeze bits n).1) ⟨(s.grindSqueeze bits n).2, none, zs', os, R⟩ =
        some (b, st') := by
  obtain ⟨u, st1, h1, h2⟩ := vi_bind h
  unfold VerifierProgram.grindProofOfWork at h1
  simp only [hb, ↓reduceIte] at h1
  cases zs with
  | nil => simp [runT] at h1
  | cons n zs' =>
    simp only [runT] at h1
    split at h1
    · rename_i hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      obtain ⟨c, st2, h3, h4⟩ := vi_bind h2
      simp only [VerifierProgram.sampleChallenge, runT, Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      refine ⟨n, zs', rfl, Or.inr hp, ?_⟩
      rw [Fs.grindSqueeze_pos _ hb]
      exact h4
    · simp at h1

theorem vi_require {c : Prop} [Decidable c] {st st' : TSt} {u : Unit}
    (h : runT (VerifierProgram.require c) st = some (u, st')) : c ∧ st' = st := by
  unfold VerifierProgram.require at h
  split at h
  · rename_i hc
    simp only [runT, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨hc, h.2.symm⟩
  · simp [runT] at h

/-! ## Sumchecks -/

/-- **The pack rounds, read back.** -/
theorem vi_pack : ∀ (rs : List E) (v : E) (s : Fs) (zs : List E) (os : List (List Opening))
    (R : List (Digest256 × ℕ × ℕ × ℕ)) (res : E × List E) (st' : TSt),
    runT (keccakPackRounds rs v) ⟨s, none, zs, os, R⟩ = some (res, st') →
      ∃ (ms : List (E × E)) (rest : List E), ms.length = rs.length ∧
        zs = ms.flatMap (fun m ↦ [m.1, m.2]) ++ rest ∧ res = (packRunF rs ms v s).1 ∧
        st' = ⟨(packRunF rs ms v s).2, none, rest, os, R⟩
  | [], v, s, zs, os, R, res, st', h => by
    obtain ⟨rfl, rfl⟩ := vi_pure (a := ((v, []) : E × List E)) h
    exact ⟨[], zs, rfl, rfl, rfl, rfl⟩
  | r :: rs, v, s, zs, os, R, res, st', h => by
    have key : keccakPackRounds (r :: rs) v = (sumcheckRoundPoly 3 v (some r) >>= fun message ↦
        VerifierProgram.sampleChallenge >>= fun challenge ↦
          keccakPackRounds rs (polyEval message challenge) >>= fun x ↦
            (pure (x.1, challenge :: x.2) : VerifierProgram (E × List E))) := rfl
    rw [key] at h
    obtain ⟨msg, st1, h1, h2⟩ := vi_bind h
    simp only [sumcheckRoundPoly] at h1
    obtain ⟨tail, st0, h3, h4⟩ := vi_bind h1
    obtain ⟨rest0, hl, hz, rfl⟩ := vi_readN _ _ _ _ _ _ _ h3
    obtain ⟨rfl, rfl⟩ := vi_pure h4
    obtain ⟨ch, st2, h5, h6⟩ := vi_bind h2
    obtain ⟨rfl, rfl⟩ := vi_sampleE' h5
    obtain ⟨r', st3, h7, h8⟩ := vi_bind h6
    obtain ⟨ms, rest, hml, hz', hr, hst⟩ := vi_pack rs _ _ _ _ _ _ _ h7
    obtain ⟨rfl, rfl⟩ := vi_pure h8
    have hl2 : tail.length = 2 := by simpa using hl
    obtain ⟨g1, g2, rfl⟩ := List.length_eq_two.mp hl2
    · refine ⟨(g1, g2) :: ms, rest, by simp [hml], ?_, ?_, ?_⟩
      · simp [hz, hz']
      · simp only [packRunF, hr]
      · simp only [packRunF]; exact hst

/-- **The position rounds, read back.** -/
theorem vi_local : ∀ (n : ℕ) (v : E) (s : Fs) (zs : List E) (os : List (List Opening))
    (R : List (Digest256 × ℕ × ℕ × ℕ)) (res : List E × E) (st' : TSt),
    runT (sumcheck v 4 (List.replicate n none)) ⟨s, none, zs, os, R⟩ = some (res, st') →
      ∃ (ms : List (E × E × E)) (rest : List E), ms.length = n ∧
        zs = ms.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++ rest ∧ res = (localRunF ms v s).1 ∧
        st' = ⟨(localRunF ms v s).2, none, rest, os, R⟩
  | 0, v, s, zs, os, R, res, st', h => by
    obtain ⟨rfl, rfl⟩ := vi_pure (a := (([] : List E), v)) h
    exact ⟨[], zs, rfl, rfl, rfl, rfl⟩
  | n + 1, v, s, zs, os, R, res, st', h => by
    have key : sumcheck v 4 (List.replicate (n + 1) none) =
        (sumcheckRoundPoly 4 v none >>= fun message ↦ VerifierProgram.sampleChallenge >>=
            fun challenge ↦
          sumcheck (polyEval message challenge) 4 (List.replicate n none) >>= fun x ↦
            (pure (challenge :: x.1, x.2) : VerifierProgram (List E × E))) := rfl
    rw [key] at h
    obtain ⟨msg, st1, h1, h2⟩ := vi_bind h
    simp only [sumcheckRoundPoly] at h1
    obtain ⟨c0, st0, h3, h4⟩ := vi_bind h1
    obtain ⟨zs0, rfl, rfl⟩ := vi_readE h3
    obtain ⟨tail, st5, h9, h10⟩ := vi_bind h4
    obtain ⟨rest0, hl, hz, rfl⟩ := vi_readN _ _ _ _ _ _ _ h9
    obtain ⟨rfl, rfl⟩ := vi_pure h10
    obtain ⟨ch, st2, h5, h6⟩ := vi_bind h2
    obtain ⟨rfl, rfl⟩ := vi_sampleE' h5
    obtain ⟨r', st3, h7, h8⟩ := vi_bind h6
    obtain ⟨ms, rest, hml, hz', hr, hst⟩ := vi_local n _ _ _ _ _ _ _ h7
    obtain ⟨rfl, rfl⟩ := vi_pure h8
    have hl2 : tail.length = 2 := by simpa using hl
    obtain ⟨c2, c3, rfl⟩ := List.length_eq_two.mp hl2
    · refine ⟨(c0, c2, c3) :: ms, rest, by simp [hml], ?_, ?_, ?_⟩
      · simp [hz, hz']
      · rw [localRunF_cons, hr]
        rfl
      · rw [localRunF_cons]; exact hst

/-- **The plain rounds, read back.** -/
theorem vi_plain : ∀ (n : ℕ) (v : E) (s : Fs) (zs : List E) (os : List (List Opening))
    (R : List (Digest256 × ℕ × ℕ × ℕ)) (res : List E × E) (st' : TSt),
    runT (sumcheck v 3 (List.replicate n none)) ⟨s, none, zs, os, R⟩ = some (res, st') →
      ∃ (ms : List (E × E)) (rest : List E), ms.length = n ∧
        zs = ms.flatMap (fun m ↦ [m.1, m.2]) ++ rest ∧
        res = ((plainRun ms v s).1, (plainRun ms v s).2.1) ∧
        st' = ⟨(plainRun ms v s).2.2, none, rest, os, R⟩
  | 0, v, s, zs, os, R, res, st', h => by
    obtain ⟨rfl, rfl⟩ := vi_pure (a := (([] : List E), v)) h
    exact ⟨[], zs, rfl, rfl, rfl, rfl⟩
  | n + 1, v, s, zs, os, R, res, st', h => by
    have key : sumcheck v 3 (List.replicate (n + 1) none) =
        (sumcheckRoundPoly 3 v none >>= fun message ↦ VerifierProgram.sampleChallenge >>=
            fun challenge ↦
          sumcheck (polyEval message challenge) 3 (List.replicate n none) >>= fun x ↦
            (pure (challenge :: x.1, x.2) : VerifierProgram (List E × E))) := rfl
    rw [key] at h
    obtain ⟨msg, st1, h1, h2⟩ := vi_bind h
    simp only [sumcheckRoundPoly] at h1
    obtain ⟨c0, st0, h3, h4⟩ := vi_bind h1
    obtain ⟨zs0, rfl, rfl⟩ := vi_readE h3
    obtain ⟨tail, st5, h9, h10⟩ := vi_bind h4
    obtain ⟨rest0, hl, hz, rfl⟩ := vi_readN _ _ _ _ _ _ _ h9
    obtain ⟨rfl, rfl⟩ := vi_pure h10
    obtain ⟨ch, st2, h5, h6⟩ := vi_bind h2
    obtain ⟨rfl, rfl⟩ := vi_sampleE' h5
    obtain ⟨r', st3, h7, h8⟩ := vi_bind h6
    obtain ⟨ms, rest, hml, hz', hr, hst⟩ := vi_plain n _ _ _ _ _ _ _ h7
    obtain ⟨rfl, rfl⟩ := vi_pure h8
    have hl2 : tail.length = 1 := by simpa using hl
    obtain ⟨c2, rfl⟩ := List.length_eq_one_iff.mp hl2
    · have hev : ∀ q : E, polyEval [c0, v + sumE [c2], c2] q = c0 + q * ((v + c2) + q * c2) := by
        intro q; simp [polyEval, sumE]; ring
      refine ⟨(c0, c2) :: ms, rest, by simp [hml], ?_, ?_, ?_⟩
      · simp [hz, hz']
      · simp only [plainRun, hr, hev]
        rfl
      · simp only [plainRun, hev] at hst ⊢; exact hst

/-! ## A layer -/

theorem grindPow_two : VerifierProgram.grindProofOfWork (grindingBits 2) = VerifierProgram.ret () := by
  simp [VerifierProgram.grindProofOfWork, show grindingBits 2 = 0 by decide]

/-- **A layer, read back**: its product, the nonce of the grind before `s`, its pack and position
rounds' messages, `t`, its two checks, the claim it returns and the sponge after it. -/
theorem vi_layer {L step : ℕ} {c c' : KeccakClaim} {s : Fs} {zs : List E} {os : List (List Opening)}
    {R : List (Digest256 × ℕ × ℕ × ℕ)} {st' : TSt}
    (h : runT (verifyKeccakLayer L step c) ⟨s, none, zs, os, R⟩ = some (c', st')) :
    ∃ (product : List E) (n : E) (packMsgs : List (E × E)) (localMsgs : List (E × E × E))
      (t : E × E × E) (rest : List E), product.length = productBits ∧
      (s.absorbAll product dsObserve).GrindOk sGrindBits n ∧ packMsgs.length = c.point.length ∧
      localMsgs.length = keccakLocalBits ∧
      zs = product ++ [n] ++ packMsgs.flatMap (fun m ↦ [m.1, m.2]) ++
        localMsgs.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++ [t.1, t.2.1, t.2.2] ++ rest ∧
      projectedOf c product + keccakIota L step c * sumE c.mu = c.value ∧
      LayerFinal c s product n packMsgs localMsgs t ∧
      c' = layerClaim c s product n packMsgs localMsgs t ∧
      st' = ⟨(layerBeta c s product n packMsgs localMsgs t).2, none, rest, os, R⟩ := by
  rw [verifyKeccakLayer_packed] at h
  unfold verifyKeccakLayerPacked at h
  obtain ⟨product, st1, h1, h2⟩ := vi_bind h
  obtain ⟨rest1, hpl, hz1, rfl⟩ := vi_readN _ _ _ _ _ _ _ h1
  obtain ⟨u, st2, h3, h4⟩ := vi_bind h2
  obtain ⟨hproj, rfl⟩ := vi_require h3
  obtain ⟨n, rest2, rfl, hgr, h6⟩ := vi_grindSample
    (by rw [show grindingBits (productBits - 1) = 3 from sGrindBits_eq]; decide) h4
  obtain ⟨res, st4, h7, h8⟩ := vi_bind h6
  obtain ⟨packMsgs, rest3, hpm, hz2, hr, rfl⟩ := vi_pack _ _ _ _ _ _ _ _ h7
  obtain ⟨vL, chs⟩ := res
  obtain ⟨res2, st5, h9, h10⟩ := vi_bind h8
  obtain ⟨localMsgs, rest4, hlm, hz3, hr2, rfl⟩ := vi_local _ _ _ _ _ _ _ _ h9
  obtain ⟨locPt, vR⟩ := res2
  obtain ⟨tl, st6, h11, h12⟩ := vi_bind h10
  obtain ⟨rest5, htl, hz4, rfl⟩ := vi_readN _ _ _ _ _ _ _ h11
  obtain ⟨t0, t1, t2, rfl⟩ := List.length_eq_three.mp htl
  obtain ⟨u2, st7, h13, h14⟩ := vi_bind h12
  obtain ⟨hfin, rfl⟩ := vi_require h13
  obtain ⟨u3, st7', h14a, h14b⟩ := vi_bind h14
  rw [grindPow_two] at h14a
  obtain ⟨-, rfl⟩ := vi_ret h14a
  obtain ⟨beta, st8, h15, h16⟩ := vi_bind h14b
  obtain ⟨rfl, rfl⟩ := vi_sampleE' h15
  obtain ⟨rfl, rfl⟩ := vi_pure h16
  simp only [Prod.ext_iff] at hr hr2
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨rfl, rfl⟩ := hr2
  refine ⟨product, n, packMsgs, localMsgs, (t0, t1, t2), rest5, hpl, hgr, hpm, hlm, ?_, hproj,
    hfin, rfl, rfl⟩
  rw [hz1, hz2, hz3, hz4]; simp

/-! ## The layers -/

/-- A layer's words: the product, the nonce, the pack and position rounds' messages, `t`. -/
abbrev LT : Type := List E × E × List (E × E) × List (E × E × E) × (E × E × E)

/-- The words a layer reads. -/
def ltXs (T : LT) : List E :=
  T.1 ++ [T.2.1] ++ T.2.2.1.flatMap (fun m ↦ [m.1, m.2]) ++
    T.2.2.2.1.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++
    [T.2.2.2.2.1, T.2.2.2.2.2.1, T.2.2.2.2.2.2]

/-- The claim and the sponge after the layers. -/
def chainEnd : List ℕ → KeccakClaim → Fs → List LT → KeccakClaim × Fs
  | _ :: steps, c, s, T :: Ts =>
    chainEnd steps (layerClaim c s T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2)
      (layerBeta c s T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2).2 Ts
  | _, c, s, _ => (c, s)

/-- What the layers' words satisfy: their lengths, each grind's proof of work and each layer's two
checks. -/
def ChainOk (L : ℕ) : List ℕ → KeccakClaim → Fs → List LT → Prop
  | a :: steps, c, s, T :: Ts =>
    T.1.length = productBits ∧ (s.absorbAll T.1 dsObserve).GrindOk sGrindBits T.2.1 ∧
      T.2.2.1.length = c.point.length ∧ T.2.2.2.1.length = keccakLocalBits ∧
      projectedOf c T.1 + keccakIota L a c * sumE c.mu = c.value ∧
      LayerFinal c s T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∧
      ChainOk L steps (layerClaim c s T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2)
        (layerBeta c s T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2).2 Ts
  | [], _, _, [] => True
  | _, _, _, _ => False

/-- **The layers, read back.** -/
theorem vi_layers {L : ℕ} : ∀ (steps : List ℕ) (c : KeccakClaim) (s : Fs) (zs : List E)
    (os : List (List Opening)) (R : List (Digest256 × ℕ × ℕ × ℕ)) (c' : KeccakClaim) (st' : TSt),
    runT (keccakLayers L steps c) ⟨s, none, zs, os, R⟩ = some (c', st') →
      ∃ (Ts : List LT) (rest : List E), ChainOk L steps c s Ts ∧
        zs = Ts.flatMap ltXs ++ rest ∧ c' = (chainEnd steps c s Ts).1 ∧
        st' = ⟨(chainEnd steps c s Ts).2, none, rest, os, R⟩
  | [], c, s, zs, os, R, c', st', h => by
    obtain ⟨rfl, rfl⟩ := vi_pure (a := c) h
    exact ⟨[], zs, trivial, rfl, rfl, rfl⟩
  | a :: steps, c, s, zs, os, R, c', st', h => by
    obtain ⟨c1, st1, h1, h2⟩ := vi_bind h
    obtain ⟨product, n, packMsgs, localMsgs, t, rest1, hpl, hgr, hpm, hlm, hz, hproj, hfin, rfl,
      rfl⟩ := vi_layer h1
    obtain ⟨Ts, rest, hok, hz', rfl, rfl⟩ := vi_layers steps _ _ _ _ _ _ _ h2
    refine ⟨(product, n, packMsgs, localMsgs, t) :: Ts, rest,
      ⟨hpl, hgr, hpm, hlm, hproj, hfin, hok⟩, ?_, rfl, rfl⟩
    rw [hz, hz']
    simp [ltXs]

/-! ## `verifyKeccak` -/
/-- **`verifyKeccak`, read back**: the committed word, the layers' words, the opening's rounds and
the slices; the opening's check; the point, and the sponge after the slices. -/
theorem vi_vk {τ : ℕ} {inst : List E} {output inputs : List E × E} {s0 S' : Fs}
    {xs pt slices : List E}
    (h : runT (verifyKeccak τ inst output inputs) ⟨s0, none, xs, [], []⟩ =
      some ((pt, slices), ⟨S', none, [], [], []⟩)) :
    ∃ (committed : E) (Ts : List LT) (ms : List (E × E)),
      let q := s0.squeezeN 1
      let c0 := keccakFirstClaim inst q.1 output committed
      let L := chainEnd (List.range keccakDepth) c0 (q.2.absorb committed dsObserve) Ts
      let g := L.2.squeeze
      let P := plainRun ms (L.1.value + g.1 * (committed + g.1 * inputs.2)) g.2
      ChainOk τ (List.range keccakDepth) c0 (q.2.absorb committed dsObserve) Ts ∧
      ms.length = τ + qkeccakSlotBits ∧ slices.length = kBits ∧
      dot (vkWeights τ inst inputs c0 L.1 g.1 P.1) slices = P.2.1 ∧
      S' = P.2.2.absorbAll slices dsObserve ∧
      xs = [committed] ++ Ts.flatMap ltXs ++ ms.flatMap (fun m ↦ [m.1, m.2]) ++ slices ∧
      pt = P.1 := by
  rw [verifyKeccak_eq] at h
  obtain ⟨seg, sA, a1, a2⟩ := vi_bind h
  obtain ⟨rfl, rfl⟩ := vi_sampleN' a1
  obtain ⟨committed, sC, a5, a6⟩ := vi_bind a2
  obtain ⟨zs1, hz1, rfl⟩ := vi_readE a5
  obtain ⟨claim, sD, a7, a8⟩ := vi_bind a6
  obtain ⟨Ts, rest1, hok, hz2, rfl, rfl⟩ := vi_layers _ _ _ _ _ _ _ _ a7
  obtain ⟨gamma, sE, a9, a10⟩ := vi_bind a8
  obtain ⟨rfl, rfl⟩ := vi_sampleE' a9
  obtain ⟨x, sF, a11, a12⟩ := vi_bind a10
  obtain ⟨ms, rest2, hms, hz3, rfl, rfl⟩ := vi_plain _ _ _ _ _ _ _ _ a11
  obtain ⟨sl, sG, a13, a14⟩ := vi_bind a12
  obtain ⟨rest3, hsl, hz4, rfl⟩ := vi_readN _ _ _ _ _ _ _ a13
  obtain ⟨u, sH, a15, a16⟩ := vi_bind a14
  obtain ⟨hchk, rfl⟩ := vi_require a15
  obtain ⟨hr, hst⟩ := vi_pure a16
  simp only [Prod.mk.injEq] at hr
  simp only [TSt.mk.injEq] at hst
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨hS, -, rfl, -, -⟩ := hst
  refine ⟨committed, Ts, ms, hok, hms, hsl, hchk, hS, ?_, rfl⟩
  rw [hz1, hz2, hz3, hz4]
  simp

end
end LeanVM.Guest.Functions.VerifySub
/-!
# `verify_keccak`'s honest run

`VkData`: `τ`, the sponge's state before the run (nothing waiting), the instance coordinates,
the output and input words with their claims, and the words the run reads (the committed word,
the layers' words `Ts`, the opening's rounds, the slices). From them:

* `s0`, `seg`, `c0`, `S0`: the sponge before the run, the segment, the first claim, the sponge the
  layers start from (the committed word waiting);
* `chain k`: the claim and the sponge before layer `k`; `L`: after the layers;
* `gamma`, `P`: the batch's challenge, the opening's rounds; `point`, `sF`: the results and the
  sponge after the slices.

`VkData.Ok`: what the honest run gives (`vi_vk`); `vkData_of_run`: an accepting run of
`verifyKeccak` from a carried sponge is a `VkData`'s.
-/

namespace LeanVM.Guest.Functions.VerifySub

open Common LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Transcript
open LeanVM.Guest.Functions.Tables

@[expose] public section

/-- **`verify_keccak`'s honest data.** -/
structure VkData where
  τ : ℕ
  S : KeccakState
  chis : List E
  cs : List E
  es : List E
  outv : E
  inv : E
  committed : E
  Ts : List LT
  ms : List (E × E)
  slices : List E

namespace VkData

variable (D : VkData)

/-- The instance coordinates. -/
def inst : List E := D.chis.take D.τ

/-- The output words' weights and their claim. -/
def output : List E × E := (keccakOutputWeights D.cs, D.outv)

/-- The input words' weights and their claim. -/
def inputs : List E × E := (D.es, D.inv)

/-- The sponge before the run, nothing waiting. -/
def s0 : Fs := ⟨D.S, []⟩

/-- The segment squeezed, and the sponge after it. -/
def q : List E × Fs := D.s0.squeezeN 1

/-- The first claim. -/
def c0 : KeccakClaim := keccakFirstClaim D.inst D.q.1 D.output D.committed

/-- The sponge the layers start from: the committed word waiting. -/
def S0 : Fs := D.q.2.absorb D.committed dsObserve

/-- The claim and the sponge before layer `k`. -/
def chain (k : ℕ) : KeccakClaim × Fs :=
  chainEnd ((List.range keccakDepth).take k) D.c0 D.S0 (D.Ts.take k)

/-- Layer `k`'s words. -/
def T (k : ℕ) : LT := D.Ts.getD k default

/-- The claim and the sponge after the layers. -/
def L : KeccakClaim × Fs := chainEnd (List.range keccakDepth) D.c0 D.S0 D.Ts

/-- The batch's challenge, and the sponge after it. -/
def g : E × Fs := D.L.2.squeeze

/-- The opening's rounds: the point, the value, the sponge. -/
def P : List E × E × Fs :=
  plainRun D.ms (D.L.1.value + D.g.1 * (D.committed + D.g.1 * D.inv)) D.g.2

/-- The opening's point. -/
def point : List E := D.P.1

/-- The sponge after the slices. -/
def sF : Fs := D.P.2.2.absorbAll D.slices dsObserve

/-- The words the run reads. -/
def xs : List E :=
  [D.committed] ++ D.Ts.flatMap ltXs ++ D.ms.flatMap (fun m ↦ [m.1, m.2]) ++ D.slices

/-- **What the honest run gives.** -/
def Ok : Prop :=
  9 ≤ D.τ ∧ D.τ ≤ 28 ∧ D.τ ≤ D.chis.length ∧ D.cs.length = keccakOutputWords ∧
    D.es.length = keccakInputWords ∧ ChainOk D.τ (List.range keccakDepth) D.c0 D.S0 D.Ts ∧
    D.ms.length = D.τ + qkeccakSlotBits ∧ D.slices.length = kBits ∧
    dot (vkWeights D.τ D.inst D.inputs D.c0 D.L.1 D.g.1 D.point) D.slices = D.P.2.1

end VkData

/-- **An accepting run of `verifyKeccak` is a `VkData`'s.** -/
theorem vkData_of_run {τ : ℕ} {S : KeccakState} {chis cs es xs pt slices : List E} {outv inv : E}
    {s' : Fs} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (hchis : τ ≤ chis.length)
    (hcs : cs.length = keccakOutputWords) (hes : es.length = keccakInputWords)
    (h : RunsTo (verifyKeccak τ (chis.take τ) (keccakOutputWeights cs, outv) (es, inv))
      ⟨S, []⟩ xs (pt, slices) s') :
    ∃ D : VkData, D.τ = τ ∧ D.S = S ∧ D.chis = chis ∧ D.cs = cs ∧ D.es = es ∧ D.outv = outv ∧
      D.inv = inv ∧ D.slices = slices ∧ D.Ok ∧ D.xs = xs ∧ D.point = pt ∧ D.sF.Sim s' := by
  obtain ⟨s'', hsim, hr⟩ := runsTo_toT h
  obtain ⟨committed, Ts, ms, hok, hms, hsl, hchk, hfin, hxs, hpt⟩ := vi_vk hr
  refine ⟨⟨τ, S, chis, cs, es, outv, inv, committed, Ts, ms, slices⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ⟨hτ1, hτ2, hchis, hcs, hes, hok, hms, hsl, hchk⟩, hxs.symm, hpt.symm, by rw [hfin] at hsim; exact hsim⟩

end
end LeanVM.Guest.Functions.VerifySub

/-!
# The layers' chain

From `ChainOk`, layer `k`'s words have their lengths and its two checks hold (`chainOk_at`), and
the claim and sponge after layer `k` are its `layerClaim` and `layerBeta`. For a `VkData` with its
run's facts: every claim's point has `τ - 3` coordinates (`chain_point`), the sponge before layer
`k` is `(layer k).s0` (`chain_s0`), layer `k`'s data is `Ok` (`layer_ok`) and the next layer
starts where it ends (`layer_succ`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop Common Common.Transcript

@[expose] public section

theorem chainOk_length {L : ℕ} : ∀ {steps : List ℕ} {c : KeccakClaim} {s : Fs} {Ts : List LT},
    ChainOk L steps c s Ts → Ts.length = steps.length
  | _ :: _, _, _, _ :: _, h => by simp [chainOk_length h.2.2.2.2.2.2]
  | [], _, _, [], _ => rfl
  | [], _, _, _ :: _, h => h.elim
  | _ :: _, _, _, [], h => h.elim

/-- **Layer `k` of a chain**: its lengths and its two checks, at the claim and the sponge before
it; and the claim and sponge after it. -/
theorem chainOk_at {L : ℕ} : ∀ {steps : List ℕ} {c : KeccakClaim} {s : Fs} {Ts : List LT},
    ChainOk L steps c s Ts → ∀ k < steps.length,
      let ck := (chainEnd (steps.take k) c s (Ts.take k)).1
      let sk := (chainEnd (steps.take k) c s (Ts.take k)).2
      let T := Ts.getD k default
      T.1.length = productBits ∧ (sk.absorbAll T.1 dsObserve).GrindOk sGrindBits T.2.1 ∧
        T.2.2.1.length = ck.point.length ∧ T.2.2.2.1.length = keccakLocalBits ∧
        projectedOf ck T.1 + keccakIota L (steps.getD k 0) ck * sumE ck.mu = ck.value ∧
        LayerFinal ck sk T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∧
        chainEnd (steps.take (k + 1)) c s (Ts.take (k + 1)) =
          (layerClaim ck sk T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2,
            (layerBeta ck sk T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2).2)
  | a :: steps, c, s, T :: Ts, h, 0, _ => by
    obtain ⟨h1, hg, h2, h3, h4, h5, -⟩ := h
    exact ⟨h1, hg, h2, h3, h4, h5, rfl⟩
  | a :: steps, c, s, T :: Ts, h, k + 1, hk => by
    have := chainOk_at h.2.2.2.2.2.2 k (by simpa using hk)
    simpa [chainEnd] using this
  | [], _, _, _, _, _, hk => absurd hk (by simp)
  | _ :: _, _, _, [], h, _, _ => h.elim

theorem chainOk_point {L : ℕ} : ∀ {steps : List ℕ} {c : KeccakClaim} {s : Fs} {Ts : List LT},
    ChainOk L steps c s Ts → ∀ k ≤ steps.length,
      (chainEnd (steps.take k) c s (Ts.take k)).1.point.length = c.point.length
  | _, _, _, _, _, 0, _ => by simp [chainEnd]
  | a :: steps, c, s, T :: Ts, h, k + 1, hk => by
    have ih := chainOk_point h.2.2.2.2.2.2 k (by simpa using hk)
    simp only [List.take_succ_cons, chainEnd]
    rw [ih]
    exact packRunF_chs_length _ _ _ _ h.2.2.1
  | [], _, _, _, _, k + 1, hk => absurd hk (by simp)
  | _ :: _, _, _, [], h, _ + 1, _ => h.elim

/-- The specialization layer `k` runs: the first (`keccak_layer__L1`), or a later one. -/
def firstOf (k : ℕ) : ℕ := if k = 0 then 1 else 0

namespace VkData

variable {D : VkData}

/-- **Layer `k`'s data**: the sponge's state before it, the committed word (waiting before the
first layer), its claim and words. -/
def layer (D : VkData) (k : ℕ) : LayerData :=
  ⟨(D.chain k).2.state, D.committed, (D.chain k).1, (D.T k).1, (D.T k).2.1, (D.T k).2.2.1,
    (D.T k).2.2.2.1, (D.T k).2.2.2.2⟩

theorem ok_Ts (h : D.Ok) : D.Ts.length = 12 := chainOk_length h.2.2.2.2.2.1

theorem chain_at (h : D.Ok) {k : ℕ} (hk : k < 12) :
    let T := D.T k
    T.1.length = productBits ∧ ((D.chain k).2.absorbAll T.1 dsObserve).GrindOk sGrindBits T.2.1 ∧
      T.2.2.1.length = (D.chain k).1.point.length ∧ T.2.2.2.1.length = keccakLocalBits ∧
      projectedOf (D.chain k).1 T.1 + keccakIota D.τ k (D.chain k).1 * sumE (D.chain k).1.mu =
        (D.chain k).1.value ∧
      LayerFinal (D.chain k).1 (D.chain k).2 T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∧
      D.chain (k + 1) = (layerClaim (D.chain k).1 (D.chain k).2 T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2,
        (layerBeta (D.chain k).1 (D.chain k).2 T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2).2) := by
  have := chainOk_at h.2.2.2.2.2.1 k (by simpa [keccakDepth] using hk)
  have hg : (List.range keccakDepth).getD k 0 = k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_range (by simpa [keccakDepth] using hk)]
    rfl
  rw [hg] at this
  exact this

theorem c0_point (h : D.Ok) : D.c0.point.length = D.τ - 3 := by
  have h1 := h.1
  have h2 := h.2.2.1
  have hq : D.q.1.length = 1 := by simp [q, Fs.squeezeN]
  simp only [c0, inst, keccakFirstClaim, List.length_append, List.length_drop, List.length_take, hq]
  omega

theorem chain_s0 (h : D.Ok) {k : ℕ} (hk : k < 12) :
    (D.chain k).2 = (D.layer k).s0 (firstOf k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [chain, List.take_zero, chainEnd, LayerData.s0, layer, firstOf, ↓reduceIte,
      plainStart, S0, q]
    simp [Fs.squeezeN, Fs.squeeze, Fs.absorb, rateScalars]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨-, -, -, -, -, -, he⟩ := D.chain_at h (k := j) (by omega)
    have hne : j + 1 ≠ 0 := by omega
    simp only [LayerData.s0, layer, firstOf, hne, ↓reduceIte, plainStart]
    rw [he]
    rfl

theorem chain_point (h : D.Ok) {k : ℕ} (hk : k ≤ 12) : (D.chain k).1.point.length = D.τ - 3 := by
  have := chainOk_point h.2.2.2.2.2.1 k (by simpa [keccakDepth] using hk)
  rw [chain, this, c0_point h]

theorem layer_y (h : D.Ok) {k : ℕ} (hk : k ≤ 12) : (D.layer k).y = D.τ - 3 :=
  D.chain_point h hk

/-- Layer `k`'s two waiting cells: the committed word's before the first layer, zeros after. -/
def cells (D : VkData) (k : ℕ) : E × E :=
  if k = 0 then Keccak.scalarCells D.committed dsObserve else (0, 0)

/-- **Layer `k`'s data is `Ok`**, at its `ι` term and waiting cells. -/
theorem layer_ok (h : D.Ok) {k : ℕ} (hk : k < 12) :
    (D.layer k).Ok (firstOf k) (keccakIota D.τ k (D.layer k).c) (D.cells k).1 (D.cells k).2 := by
  obtain ⟨h1, hg, h2, h3, h4, h5, -⟩ := D.chain_at h hk
  have hy := D.layer_y h (k := k) (by omega)
  have hτ1 := h.1
  have hτ2 := h.2.1
  refine ⟨fun hf ↦ ?_, by rw [hy]; omega, by rw [hy]; omega, h1, h2, h3, h4, ?_, ?_⟩
  · obtain rfl : k = 0 := by unfold firstOf at hf; split at hf <;> omega
    rfl
  · rw [← D.chain_s0 h hk]
    exact hg
  · rw [← D.chain_s0 h hk]
    exact h5

/-- Layer `k`'s grind holds. -/
theorem layer_grind (h : D.Ok) {k : ℕ} (hk : k < 12) :
    (((D.layer k).s0 (firstOf k)).absorbAll (D.layer k).product dsObserve).GrindOk sGrindBits
      (D.layer k).nonce := by
  obtain ⟨-, hg, -⟩ := D.chain_at h hk
  rw [← D.chain_s0 h hk]
  exact hg

/-- **The next layer starts where layer `k` ends.** -/
theorem layer_succ (h : D.Ok) {k : ℕ} (hk : k < 12) :
    D.chain (k + 1) = ((D.layer k).next (firstOf k),
      (layerBeta (D.layer k).c ((D.layer k).s0 (firstOf k)) (D.layer k).product (D.layer k).nonce
        (D.layer k).packMsgs (D.layer k).localMsgs (D.layer k).t).2) := by
  obtain ⟨-, -, -, -, -, -, he⟩ := D.chain_at h hk
  rw [he, D.chain_s0 h hk]
  rfl

end VkData

end
end LeanVM.Guest.Functions.VerifySub
