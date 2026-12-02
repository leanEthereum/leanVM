module

public import X86Bridge.PinMoves
public import X86.Model.KeccakGkr.GrindSample

/-!
# `grind_sample` beside a grind outside `K`

The step a `Match` case for `grind_sample` rests on (`PinKeccakStuck`: `Mv` has no such move yet). From a state
holding `σ` with nothing held, at `grind_sample`'s nonce `n` (`GrindSample.nonceS`: the least that passes with a
usable challenge), `formal/`'s grind with `outsideK` finds the same nonce and leaves `grindState σ n`, which the
Rust's state after the grind (`PS.grind n`, the challenge held for the sample that follows) holds (`grindK_some`);
where `grind_sample` has no nonce below `u64::MAX`, neither has `formal/` (`grindK_none`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.FvEntry.Phases (PState grind)
open X86Bridge.Hash (kf fsOfT eOf)
open X86Bridge.Transcript (PRel grindState passesB passesB_iff)
open X86.Pilot.ProverTr (T stT)
open X86.Pilot.StackOpenModel (PS)
open X86.Model.KeccakGkr.GrindSample (Usable IsNonceS nonceS nonceS_spec nonceS_none)

theorem kOf_ne_zero (b : BitVec 64) : BF64.ofBitVec b ≠ 0 ↔ b ≠ 0 := by
  constructor
  · intro h hb
    exact h (by rw [hb]; rfl)
  · intro h hb
    apply h
    have e := congrArg BF64.toBitVec hb
    rw [BF64.toBitVec_ofBitVec] at e
    exact e

/-- **The search's test outside `K` is `usable`.** -/
theorem usableB_iff (t : T) (j : Nat) :
    nonceUsable true (challengeOf (X86.Pilot.GrindN.permN t j)) = true ↔ Usable t j := by
  rw [X86Bridge.Hash.challengeOf_eq]
  unfold nonceUsable Usable eOf
  rw [limb_ofLimbs, Bool.not_true, Bool.false_or, bne_iff_ne]
  exact kOf_ne_zero _

theorem testK_iff (t : T) (bits j : Nat) :
    (passesB t bits j && nonceUsable true (challengeOf (X86.Pilot.GrindN.permN t j))) = true ↔
      X86.Pilot.GrindN.passes t bits j ∧ Usable t j := by
  rw [Bool.and_eq_true, passesB_iff, usableB_iff]

/-- **`grind_sample`'s nonce is `formal/`'s grind outside `K`**, and the state after it holds `grindState`. -/
theorem grindK_some {s : PS} {σ : PState} (h : Rel s σ) (hg : s.ground = none) {bits n fuel : Nat}
    (hfuel : fuel = fuelP) (hn : nonceS s.t bits = some n) :
    Id.run (grind kf bits true fuel σ) = some (nonceOf n, grindState σ n) ∧ Rel (s.grind n) (grindState σ n) := by
  obtain ⟨⟨-, hp, hu, hmin⟩, hn1⟩ := nonceS_spec hn
  have hfs : PRel (fsOfT s.t none) s.stream σ := hg ▸ h.1
  have hf' : fuel = 2 ^ 64 - 1 := hfuel
  have hfind : Id.run (findNonceM kf bits true σ.sponge fuel) = some (nonceOf n) := by
    have hsome := X86Bridge.Transcript.firstIn_eq_some (fun j => passesB s.t bits j &&
        nonceUsable true (challengeOf (X86.Pilot.GrindN.permN s.t j))) ((testK_iff s.t bits n).2 ⟨hp, hu⟩)
      (fuel - 0) 0 fuel rfl (Nat.zero_le _) (by omega) fun j _ hj => Bool.eq_false_iff.2 fun hj' =>
        hmin j hj ((testK_iff s.t bits j).1 hj').1 ((testK_iff s.t bits j).1 hj').2
    rw [X86Bridge.Transcript.findNonce_eq hfs.fs hfs.pend h.2, hsome]
    rfl
  refine ⟨by rw [X86Bridge.Transcript.grind_run, hfind]; rfl, ?_⟩
  have hs : (grindState σ n).sponge = ⟨X86.Pilot.GrindN.permN s.t n, [],
      some (challengeOf (X86.Pilot.GrindN.permN s.t n))⟩ := by
    show (Id.run (absorbNonce kf σ.sponge (nonceOf n))).2 = _
    rw [X86Bridge.Transcript.absorbNonce_perm hfs.fs hfs.pend h.2 n]
  have e2 : PRel (fsOfT (X86.Pilot.GrindN.grindT s.t n) (some ((X86.Model.Keccak.lane
      (X86.Pilot.GrindN.permN s.t n) 0).toBitVec, (X86.Model.Keccak.lane (X86.Pilot.GrindN.permN s.t n) 1).toBitVec)))
      (s.stream ++ [[BitVec.ofNat 64 n, 0]]) (grindState σ n) := by
    refine ⟨?_, by rw [hs]; exact Nat.zero_le _, ?_⟩
    · rw [hs]
      refine ⟨?_, rfl, ?_⟩
      · show stT (X86.Pilot.GrindN.grindT s.t n) = _
        rw [X86Bridge.Transcript.stT_grindT, X86Bridge.Hash.zeroRate_eq]
      · show some (eOf _ _) = some _
        rw [X86Bridge.Hash.challengeOf_eq]
    · show σ.stream ++ [nonceOf n] = _
      rw [hfs.stream, List.map_append, List.map_cons, List.map_nil, X86Bridge.Transcript.nonceOf_eq]
      rfl
  exact ⟨e2, Nat.zero_le _⟩

/-- **No `grind_sample` nonce below `u64::MAX`, none for `formal/`.** -/
theorem grindK_none {s : PS} {σ : PState} (h : Rel s σ) (hg : s.ground = none) {bits fuel : Nat}
    (hfuel : fuel = fuelP) (hn : nonceS s.t bits = none) : Id.run (grind kf bits true fuel σ) = none := by
  have hfs : PRel (fsOfT s.t none) s.stream σ := hg ▸ h.1
  have hf' : fuel = 2 ^ 64 - 1 := hfuel
  rw [X86Bridge.Transcript.grind_run, X86Bridge.Transcript.findNonce_eq hfs.fs hfs.pend h.2]
  cases e : X86Bridge.Transcript.firstIn (fun j => passesB s.t bits j &&
      nonceUsable true (challengeOf (X86.Pilot.GrindN.permN s.t j))) 0 fuel with
  | none => rfl
  | some n =>
    exfalso
    obtain ⟨-, h2, h3, h4⟩ := X86Bridge.Transcript.firstIn_some_spec _ _ 0 fuel rfl e
    obtain ⟨hp, hu⟩ := (testK_iff s.t bits n).1 h3
    refine nonceS_none hn ⟨n, ⟨by omega, hp, hu, fun j hj hpj huj => ?_⟩, by omega⟩
    have := h4 j (Nat.zero_le _) hj
    rw [show (passesB s.t bits j && nonceUsable true (challengeOf (X86.Pilot.GrindN.permN s.t j))) = true from
      (testK_iff s.t bits j).2 ⟨hpj, huj⟩] at this
    cases this

end X86Bridge.Pin

end
