/-
  Guest.Functions.VerifySub.Completeness.Sponge

  `verify_sub`'s sponge on its honest valuation: the runs and challenges its permutations compute
  are an honest child's.
-/

module

public import Guest.Functions.VerifySub.Completeness.Body
public import Guest.Functions.VerifySub.Honest.Kids
public import Guest.Functions.Gkr.SpecInv
public import Guest.Functions.VerifySub.Bus
public import Guest.Functions.VerifySub.Ctab
public import Guest.Functions.VerifySub.Front
public import Guest.Functions.Tables.Perms
import Snark.Sponge.KeccakHash
import Pcs.Verifier.Phases
import Guest.Functions.FiatShamir.Message
import Guest.Functions.Bits.BusGrind
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# The honest sponge

An honest child's segments (`ChildSegs`) fix each end sponge up to `Fs.Sim` (its capacity and its
queue): `sp_s1`, `sp_ood`, `sp_bus`, `sp_ring` read them back, `sp_s6` says `verify_keccak` leaves a
full queue. `ChildSegs.busEnd`: the state the bus challenges' last squeeze writes, which `S.s3`
carries (`sp_s3`); `ChildSegs.canon`: the same segments with `S.s3` that state (`canon_hs3`).

On the honest valuation `ς = vsσ rd w args` the body computes its `KECCAK`s' outputs. `vs_chain`:
from the arguments (the statement's and the IV's digests), the stream's first eleven words, the
states `opening_message` and `verify_keccak` return and the ring map's nonce (`VsSpongeIn`), the
runs of the out-of-domain grind (`302`), of `β` (`589`) and of `λ` (`1471`) hold `S.oodSt`,
`S.s3.state` and `S.s7.perm`, the slot weights are `S.wb.1`, the ring map's challenges `S.rchs`,
`c_table` their Frobenius coefficients (`VsChain`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Functions.ForwardEval LeanVM.Guest.Functions.Tables
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node
open Common.KeccakHash Common.Transcript Iop Pcs.Verifier Snark.KeccakHash
open Common Common.Parameters Common.Grinding

@[expose] public section

/-! ## The Spec's runs, read back -/

/-- **A grind of `bits ≠ 0`, read back**: the nonce, its proof of work, the challenge it grounds. -/
theorem sp_grind {bits : ℕ} (hb : bits ≠ 0) {s : Fs} {zs : List E} {os : List (List Opening)}
    {R : List (Digest256 × ℕ × ℕ × ℕ)} {u : Unit} {st' : TSt}
    (h : runT (VerifierProgram.grindProofOfWork bits) ⟨s, none, zs, os, R⟩ = some (u, st')) :
    ∃ n zs', zs = n :: zs' ∧ s.GrindOk bits n ∧
      st' = ⟨⟨(s.nonceState n), []⟩, some (challengeOf (s.nonceState n)), zs', os, R⟩ := by
  unfold VerifierProgram.grindProofOfWork at h
  simp only [hb, ↓reduceIte] at h
  cases zs with
  | nil => simp [runT] at h
  | cons n zs' =>
    simp only [runT] at h
    split at h
    · rename_i hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨n, zs', rfl, Or.inr hp, h.2.symm⟩
    · simp at h

/-- **`m + 1` samples after a grind**: the grounded challenge, then `m` squeezes. -/
theorem sp_sampleNG (m : ℕ) (s : Fs) (c : E) (zs : List E) (os : List (List Opening))
    (R : List (Digest256 × ℕ × ℕ × ℕ)) :
    runT (VerifierProgram.sampleChallenges (m + 1)) ⟨s, some c, zs, os, R⟩ =
      some (c :: (s.squeezeN m).1, ⟨(s.squeezeN m).2, none, zs, os, R⟩) := by
  simp only [VerifierProgram.sampleChallenges, prog_bind_eq, runT_bind]
  rw [show runT VerifierProgram.sampleChallenge ⟨s, some c, zs, os, R⟩ =
    some (c, ⟨s, none, zs, os, R⟩) from rfl, Option.bind_some]
  rw [runT_sampleN m, Option.bind_some]
  rfl

/-- **The queue's length after absorbing `xs`**: it fills to four, then starts over. -/
theorem sp_absorbAll_len (t : ℕ) : ∀ (xs : List E) (s : Fs), s.pend.length ≤ 4 →
    0 < s.pend.length + xs.length → (s.absorbAll xs t).pend.length = (s.pend.length + xs.length - 1) % 4 + 1
  | [], s, h4, h0 => by
    simp only [Fs.absorbAll, List.foldl_nil, List.length_nil, Nat.add_zero]
    simp only [List.length_nil, Nat.add_zero] at h0
    omega
  | x :: xs, s, h4, _ => by
    have hr : rateScalars = 4 := rfl
    have hl : (s.absorb x t).pend.length = if s.pend.length = 4 then 1 else s.pend.length + 1 := by
      unfold Fs.absorb
      by_cases h : s.pend.length = 4 <;> simp [hr, h]
    rw [Fs.absorbAll_cons, sp_absorbAll_len t xs _ (by rw [hl]; split_ifs <;> omega)
      (by rw [hl]; split_ifs <;> omega), hl, List.length_cons]
    split_ifs <;> omega

/-- **One plain round of a sumcheck**: its polynomial read, its challenge squeezed; the rest runs
from a sponge with nothing waiting. -/
theorem sp_round {claim : E} {l : List (Option E)} {st st' : TSt} {x : List E × E}
    (h : runT (sumcheck claim 3 (none :: l)) st = some (x, st')) :
    ∃ (c : E) (st2 : TSt) (x' : List E × E), (st2.sponge.pend = [] ∧ st2.ground = none) ∧
      runT (sumcheck c 3 l) st2 = some (x', st') := by
  simp only [sumcheck] at h
  obtain ⟨m, st1, h1, h⟩ := runT_bind_some h
  obtain ⟨ch, st2, h2, h⟩ := runT_bind_some h
  obtain ⟨⟨p, f⟩, st3, h3, h⟩ := runT_bind_some h
  obtain ⟨-, rfl⟩ := runT_pure_some h
  simp only [sumcheckRoundPoly] at h1
  obtain ⟨c0, sa, ha, h1⟩ := runT_bind_some h1
  obtain ⟨s, g, zs, os, R⟩ := st
  cases g with
  | some _ => cases zs <;> exact absurd ha (by simp [VerifierProgram.readScalar, runT])
  | none =>
  obtain ⟨zs', -, rfl⟩ := runT_readE_some ha
  obtain ⟨tl, sb, hb, h1⟩ := runT_bind_some h1
  obtain ⟨rest, -, -, rfl⟩ := runT_readN_some _ _ _ _ _ _ _ hb
  obtain ⟨u, sc, hc, h1⟩ := runT_bind_some h1
  rw [show grindingBits (3 - 1) = 0 by decide] at hc
  obtain ⟨-, rfl⟩ := runT_pure_some (a := ()) hc
  obtain ⟨-, rfl⟩ := runT_pure_some h1
  rw [runT_sampleE] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨-, rfl⟩ := h2
  exact ⟨_, _, _, ⟨rfl, rfl⟩, h3⟩

/-- **A plain sumcheck of at least one round** ends with nothing waiting: its last challenge
squeezed. -/
theorem sp_sumcheck_end : ∀ (n : ℕ) (claim : E) (st st' : TSt) (x : List E × E),
    runT (sumcheck claim 3 (List.replicate (n + 1) none)) st = some (x, st') →
      st'.sponge.pend = [] ∧ st'.ground = none := by
  intro n
  induction n with
  | zero =>
    intro claim st st' x h
    obtain ⟨c, st2, x', h2, h⟩ := sp_round h
    obtain ⟨-, rfl⟩ := runT_pure_some (a := (([] : List E), c)) h
    exact h2
  | succ n ih =>
    intro claim st st' x h
    obtain ⟨c, st2, x', -, h⟩ := sp_round h
    exact ih _ _ _ _ h

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **`verify_keccak` leaves a full queue**: its sixty-four slices read after a squeeze. -/
theorem sp_s6 : S.s6.pend.length = rateScalars := by
  obtain ⟨s'', hs, h⟩ := RunsTo.toT S.runKk []
  rw [List.append_nil] at h
  unfold verifyKeccak at h
  dsimp only at h
  obtain ⟨_, st0, -, h⟩ := runT_bind_some h
  obtain ⟨_, st1, -, h⟩ := runT_bind_some h
  obtain ⟨_, st2, -, h⟩ := runT_bind_some h
  obtain ⟨_, st3, -, h⟩ := runT_bind_some h
  obtain ⟨_, st4, -, h⟩ := runT_bind_some h
  obtain ⟨_, st5, -, h⟩ := runT_bind_some h
  obtain ⟨⟨pt, val⟩, st6, h6, h⟩ := runT_bind_some h
  obtain ⟨sl, st7, h7, h⟩ := runT_bind_some h
  obtain ⟨_, st8, h8, h⟩ := runT_bind_some h
  obtain ⟨-, rfl⟩ := runT_pure_some h
  obtain ⟨-, rfl⟩ := runT_require_some h8
  rw [show S.layout.tableLogHeights.getD opKeccak 0 + qkeccakSlotBits =
    S.layout.tableLogHeights.getD opKeccak 0 + 5 + 1 by rw [show qkeccakSlotBits = 6 by decide]] at h6
  obtain ⟨hp6, hg6⟩ := sp_sumcheck_end _ _ _ _ _ h6
  obtain ⟨s6', g6, zs6, os6, R6⟩ := st6
  dsimp only at hp6 hg6
  subst hg6
  obtain ⟨rest, hl, -, e⟩ := runT_readN_some _ _ _ _ _ _ _ h7
  simp only [TSt.mk.injEq] at e
  rw [← hs.2, e.1, sp_absorbAll_len _ _ _ (by rw [hp6]; simp) (by rw [hl]; simp [kBits]), hp6, hl]
  rfl

/-- **The announced sizes' run absorbs their words**, up to `Fs.Sim`. -/
theorem sp_s1 : S.s1.Sim ((seedFs iv (statementDigest iv c.statement)).absorbAll
    (sizeWords S.logMem S.rowsN S.rate) dsObserve) := by
  obtain ⟨s'', hs, h⟩ := RunsTo.toT S.runS []
  rw [List.append_nil, readAnnouncedSizes_eq] at h
  obtain ⟨xs, st1, h1, h2⟩ := runT_bind_some h
  obtain ⟨rest, hl, hz, rfl⟩ := runT_readN_some _ _ _ _ _ _ _ h1
  have hsl : (sizeWords S.logMem S.rowsN S.rate).length = 2 + tables.length := by
    simp [sizeWords, S.hrowsL]; rfl
  obtain rfl : rest = [] := by
    have := congrArg List.length hz
    simp only [List.length_append, hsl, hl] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [List.append_nil] at hz
  subst hz
  cases ho : sizesOf bytecode (sizeWords S.logMem S.rowsN S.rate) with
  | none => rw [ho] at h2; exact absurd h2 (by rintro ⟨⟩)
  | some x =>
    rw [ho] at h2
    obtain ⟨-, e⟩ := runT_pure_some (a := x) h2
    simp only [TSt.mk.injEq] at e
    rw [← e.1]
    exact hs.symm

/-- **The out-of-domain sample, read back.** -/
theorem sp_ood : S.xsO = [S.oodN, S.oodV] ∧ S.sR.GrindOk Pcs.Parameters.Whir.oodGrindingBits S.oodN ∧
    S.s2.Sim (S.spfFs.absorb S.oodV dsObserve) := by
  obtain ⟨s'', hs, h⟩ := RunsTo.toT S.runO []
  rw [List.append_nil] at h
  obtain ⟨m, hm⟩ : ∃ m, S.layout.stackLog = m + 1 :=
    ⟨S.layout.stackLog - 1, by have := S.hmu20; omega⟩
  have hμ : S.μs - 1 = m := by show S.layout.stackLog - 1 = m; omega
  generalize hp : readOod S.layout.stackLog = p at h
  rw [hm] at hp
  subst hp
  unfold readOod at h
  obtain ⟨u, st1, h1, h2⟩ := runT_bind_some h
  obtain ⟨n, zs, hxs, hok, rfl⟩ := sp_grind (by decide) h1
  obtain ⟨z, st2, h3, h4⟩ := runT_bind_some h2
  rw [sp_sampleNG] at h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨v, st3, h5, h6⟩ := runT_bind_some h4
  obtain ⟨zs', rfl, rfl⟩ := runT_readE_some h5
  obtain ⟨-, e2⟩ := runT_pure_some h6
  simp only [TSt.mk.injEq] at e2
  obtain ⟨e3, -, rfl, -, -⟩ := e2
  have hN : S.oodN = n := by show S.xsO.getD 0 0 = n; rw [hxs]; rfl
  have hV : S.oodV = v := by show S.xsO.getD 1 0 = v; rw [hxs]; rfl
  have hZs : S.spfFs = ((⟨S.sR.nonceState n, []⟩ : Fs).squeezeN m).2 := by
    show ((⟨S.oodSt, []⟩ : Fs).squeezeN (S.μs - 1)).2 = _
    rw [hμ, show S.oodSt = S.sR.nonceState n by show S.sR.nonceState S.oodN = _; rw [hN]]
  refine ⟨by rw [hxs, hN, hV], by rw [hN]; exact hok, ?_⟩
  rw [hZs, hV, show S.sR = (S.s1.absorb S.x0 dsObserve).absorb S.x1 dsObserve from rfl, ← e3]
  exact hs.symm

/-- **The bus's challenges, read back**, from the bus grind's permutation `S.s2.nonceState S.busN`. -/
theorem sp_bus (hd : 20 ≤ S.d) : S.xsB = [S.busN] ∧ S.s2.GrindOk (busGrindingBits S.d) S.busN ∧
    S.wb = (challengeOf (S.s2.nonceState S.busN) ::
      ((⟨S.s2.nonceState S.busN, []⟩ : Fs).squeezeN 15).1,
      ((⟨S.s2.nonceState S.busN, []⟩ : Fs).squeezeN 15).2.squeeze.1) ∧
    S.s3.Sim ((⟨S.s2.nonceState S.busN, []⟩ : Fs).squeezeN 15).2.squeeze.2 := by
  obtain ⟨s'', hs, h⟩ := RunsTo.toT S.runB []
  rw [List.append_nil] at h
  generalize hp : busChallenges (busDepth S.layout) = p at h
  unfold busChallenges at hp
  subst hp
  obtain ⟨u, st1, h1, h2⟩ := runT_bind_some h
  have hb0 : busGrindingBits (busDepth S.layout) ≠ 0 := by
    rw [busGrindingBits_of (show 4 ≤ busDepth S.layout from by show 4 ≤ S.d; omega)]
    show S.d - 3 ≠ 0; omega
  obtain ⟨n, zs, hxs, hok, rfl⟩ := sp_grind hb0 h1
  obtain ⟨w, st2, h3, h4⟩ := runT_bind_some h2
  rw [show (2 : ℕ) ^ busBits = 15 + 1 from rfl, sp_sampleNG] at h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨b, st3, h5, h6⟩ := runT_bind_some h4
  rw [runT_sampleE] at h5
  simp only [Option.some.injEq, Prod.mk.injEq] at h5
  obtain ⟨rfl, rfl⟩ := h5
  obtain ⟨e1, e2⟩ := runT_pure_some h6
  simp only [TSt.mk.injEq] at e2
  obtain ⟨e3, -, rfl, -, -⟩ := e2
  have hN : S.busN = n := by show S.xsB.getD 0 0 = n; rw [hxs]; rfl
  refine ⟨by rw [hxs, hN], by rw [hN]; exact hok, by rw [hN]; exact e1, ?_⟩
  rw [hN, ← e3]
  exact hs.symm

/-- **The ring map, read back**: its grind, and the sponge its fifteen squeezes leave. -/
theorem sp_ring : S.xsR = [S.ringN] ∧ S.s6.GrindOk Pcs.Parameters.Whir.batchGrindingBits S.ringN ∧
    S.s7.Sim ((⟨S.ringSt, []⟩ : Fs).squeezeN 15).2 := by
  obtain ⟨s'', hs, h⟩ := RunsTo.toT S.runR []
  rw [List.append_nil] at h
  generalize hp : ringSwitch S.kc.2.1 S.kc.2.2 = p at h
  unfold ringSwitch at hp
  subst hp
  obtain ⟨u, st1, h1, h2⟩ := runT_bind_some h
  obtain ⟨n, zs, hxs, hok, rfl⟩ := sp_grind (by decide) h1
  obtain ⟨w, st2, h3, h4⟩ := runT_bind_some h2
  rw [show 2 * ringMapWidth = 15 + 1 from rfl, sp_sampleNG] at h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨-, e2⟩ := runT_pure_some h4
  simp only [TSt.mk.injEq] at e2
  obtain ⟨e3, -, rfl, -, -⟩ := e2
  have hN : S.ringN = n := by show S.xsR.getD 0 0 = n; rw [hxs]; rfl
  have hS : S.ringSt = S.s6.nonceState n := by show S.s6.nonceState S.ringN = _; rw [hN]
  refine ⟨by rw [hxs, hN], by rw [hN]; exact hok, ?_⟩
  rw [hS, ← e3]
  exact hs.symm

/-- The out-of-domain grind's proof of work, as the inlined `grind_check` reads it. -/
theorem sp_oodPow : ((powCell S.oodSt).limb 0).lane.toNat % 2 ^ 15 = 0 :=
  (grindOk_iff (s := S.sR) (bits := Pcs.Parameters.Whir.oodGrindingBits) (by decide) S.oodN).1 S.sp_ood.2.1

/-- The ring map's grind's proof of work, as the inlined `grind_check` reads it. -/
theorem sp_ringPow : ((powCell S.ringSt).limb 0).lane.toNat % 2 ^ 13 = 0 :=
  (grindOk_iff (s := S.s6) (bits := Pcs.Parameters.Whir.batchGrindingBits) (by decide) S.ringN).1 S.sp_ring.2.1

/-- **The bus grind's permutation**, `opening_message`'s, is the Spec's. -/
theorem sp_busSt : S.busSt = S.s2.nonceState S.busN := by
  have hs := S.sp_ood.2.2
  have hp : S.spfFs.pend = [] := vs_squeezeN_pend _ _ rfl
  show omState ⟨S.spfFs.state, []⟩ [S.oodV] (some S.busN) = _
  rw [← vs_fs_eta hp]
  exact ((hs.absorb S.busN dsPowNonce).perm).symm

/-- The state the bus challenges' last squeeze (`β`'s) writes: the run `verify_bus_gkr` starts from. -/
def busEnd : KeccakState := ((⟨S.busSt, []⟩ : Fs).squeezeN 16).2.state

/-- **`S.s3` carries `busEnd`.** -/
theorem sp_s3 (hd : 20 ≤ S.d) : S.s3.Sim ⟨S.busEnd, []⟩ := by
  have h := (S.sp_bus hd).2.2.2
  rw [← S.sp_busSt] at h
  refine h.trans ?_
  show Fs.Sim _ ⟨((⟨S.busSt, []⟩ : Fs).squeezeN (15 + 1)).2.state, []⟩
  rw [squeezeN_succ']
  exact Fs.Sim.refl _

/-- **The segments with `busEnd` as the bus challenges' end sponge**: `S.s3` is fixed only up to
`Fs.Sim`, the guest computes `busEnd`. -/
def canon (hd : 20 ≤ S.d) : ChildSegs bytecode iv c :=
  { S with
    s3 := ⟨S.busEnd, []⟩
    runB := S.runB.congr_end (t0 := ⟨S.busEnd, []⟩) (S.sp_s3 hd).1 (S.sp_s3 hd).2
    runG := S.runG.congr_start (s0 := ⟨S.busEnd, []⟩) (S.sp_s3 hd).1.symm (S.sp_s3 hd).2.symm }

theorem canon_s3 (hd : 20 ≤ S.d) : (S.canon hd).s3 = ⟨S.busEnd, []⟩ := rfl

theorem canon_busEnd (hd : 20 ≤ S.d) : (S.canon hd).busEnd = S.busEnd := by
  simp only [busEnd, busSt, spfFs, oodSt, sR, busN, oodN, oodV, μs, canon]

/-- **`canon`'s bus end sponge is its `busEnd`** (`VsSpongeIn.hs3`). -/
theorem canon_hs3 (hd : 20 ≤ S.d) : (S.canon hd).s3.state = (S.canon hd).busEnd := by
  rw [canon_s3, canon_busEnd]

end ChildSegs

/-! ## Squeezes -/

theorem sp_sqGet : ∀ (n : ℕ) (s : Fs) (i : ℕ), i < n →
    (s.squeezeN n).1.getD i 0 = challengeOf (s.squeezeN (i + 1)).2.state
  | 0, _, _, h => absurd h (by omega)
  | n + 1, s, i, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [squeezeN_succ' n s, List.getD_append _ _ _ _ (by rw [vs_squeezeN_length]; exact h)]
      exact sp_sqGet n s i h
    · rw [squeezeN_succ' i s, List.getD_append_right _ _ _ _ (by rw [vs_squeezeN_length]),
        vs_squeezeN_length, Nat.sub_self]
      rfl

/-- **Squeezes from loaded words**: the permutations from the cells `c i` (the capacity of `N`, then
cells `8 .. 12` of the run before) write the runs `o i` of the squeezes' states. -/
theorem sp_sqLoop {σ : Val} (hz : vsZeroRate.map σ = rateOf []) {N : KeccakState} {c o : ℕ → ℕ}
    (hc0 : (vRun (c 0) 5).map σ = capOf N) (hco : ∀ i, c (i + 1) = o i + 8) (n : ℕ)
    (hp : ∀ i < n, PermHolds σ (vsZeroRate ++ vRun (c i) 5) (o i)) :
    ∀ i < n, RunOf σ (vRun (o i) 13) ((⟨N, []⟩ : Fs).squeezeN (i + 1)).2.state := by
  intro i
  induction i with
  | zero => intro h; exact permA_carried (by simp) (by rw [List.map_append, hz, hc0]) (hp 0 h)
  | succ i ih =>
    intro h
    have hr := ih (by omega)
    have hTp : ((⟨N, []⟩ : Fs).squeezeN (i + 1)).2 =
        ⟨((⟨N, []⟩ : Fs).squeezeN (i + 1)).2.state, []⟩ := vs_fs_eta (vs_squeezeN_pend _ _ rfl)
    have e : ((⟨N, []⟩ : Fs).squeezeN (i + 1 + 1)).2.state =
        (⟨((⟨N, []⟩ : Fs).squeezeN (i + 1)).2.state, []⟩ : Fs).perm := by
      rw [squeezeN_succ' (i + 1), ← hTp]
      rfl
    rw [e]
    refine permA_carried (by simp) ?_ (hp (i + 1) h)
    rw [List.map_append, hz, hco, ← vRun_drop8, hr.cap_eq (by simp)]

/-- A run's cells as `cellsList`. -/
theorem sp_runCells {σ : Val} {b : ℕ} {T : KeccakState} (h : RunOf σ (vRun b 13) T) :
    (List.range 13).map (fun k ↦ σ (.n (b + k))) = cellsList T := by
  apply List.ext_getElem (by simp [cellsList])
  intro k h1 h2
  have hk : k < 13 := by simpa using h1
  have e := h k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk), Option.getD_some,
    getElem_vRun] at e
  simp only [List.getElem_map, List.getElem_range, e]
  interval_cases k <;> rfl

/-- A run's second cell is its state's `powCell`. -/
theorem sp_runCell1 {σ : Val} {b : ℕ} {T : KeccakState} (h : RunOf σ (vRun b 13) T) :
    σ (.n (b + 1)) = powCell T := by
  have := h 1 (by omega)
  rw [show (⟨1, by omega⟩ : Fin 13) = 1 from rfl, cellsOfState_one] at this
  simpa [vRun] using this

/-! ## Statements that hold by their equations -/

/-- An atom whose side condition is automatic, or a `KECCAK` of `fs_perm`'s shape. -/
def spAutoB : Stmt → Bool
  | .atom a => !needsSide a || (isKeccakA a && vsKShapeB (.atom a))
  | _ => false

/-- **A list of such statements holds** on a valuation satisfying their equations, its padding
run's zeros zero. -/
theorem sp_holdsAuto {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}
    (h89 : σ (.n 8) = 0 ∧ σ (.n 9) = 0) {kret : List E → Prop} :
    ∀ (l : List Stmt), (∀ s ∈ l, GoodS rd S w σ s) → l.all spAutoB = true → ∀ {next : Prop}, next →
      Stmt.HoldsList C rd σ l next kret
  | [], _, _, _, hn => hn
  | s :: l, hg, ha, _, hn => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    rw [holds_cons1]
    cases s with
    | atom a =>
      refine holds_atom1.2 ⟨?_, sp_holdsAuto h89 l (fun s hs ↦ hg s (List.mem_cons_of_mem _ hs)) ha.2 hn⟩
      have hg0 := hg _ List.mem_cons_self
      cases hk : needsSide a
      · exact holds_of_good hg0 (vs_side_of_not_needs hk)
      · have ha1 := ha.1
        cases a with
        | keccak ins outs f =>
          simp only [spAutoB, hk, isKeccakA, vsKShapeB, Bool.not_true, Bool.false_or, Bool.true_and,
            Bool.and_eq_true, decide_eq_true_eq] at ha1
          obtain ⟨⟨hf, ho⟩, hd⟩ := ha1
          refine vs_keccak_holds (S := S) hg0 hf ho fun k hk ↦ ?_
          have e : (ins.map σ).getD (13 + k) 0 = ((ins.drop 13).map σ).getD k 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
          rw [e, hd]
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
            simp [h89.1, h89.2]
        | _ => simp [spAutoB, hk, isKeccakA] at ha1
    | _ => simp [spAutoB] at ha

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "ς" => vsσ rd w args

/-- A permutation of a section of the body holds. -/
theorem sp_perm (hl : args.length = 6) {sec : List Stmt} (hg : ∀ s ∈ sec, GoodS rd vsSL w ς s)
    {ins : List V} {o : ℕ} (hi : ins.length = 13) (hm : permA ins (vRun o 13) 8 ∈ sec) :
    PermHolds ς ins o := by
  have h := (sp_holdsAuto (C := fun _ _ _ ↦ True) (kret := fun _ ↦ True) (vs_zero hl) [permA ins (vRun o 13) 8]
    (fun s hs ↦ hg s (by rw [List.mem_singleton.1 hs]; exact hm))
    (by simp [spAutoB, permA, isKeccakA, vsKShapeB, zeroSlots, hi, fsFlags]) trivial)
  exact (permHolds_of hi h).1

/-- **Five loads through a pointer to a state's cells** read its capacity. -/
theorem sp_stLoad {sec : List Stmt} (hg : ∀ s ∈ sec, GoodS rd vsSL w ς s) {p b : ℕ}
    (hsub : ∀ s ∈ stLoadT (.n p) b, s ∈ sec) (hS : ∀ j < 5, Atom.load (.n (b + j)) (.n p) (8 + j) ∉ vsSL)
    {T : KeccakState} (hT : PtrAt rd (ς (.n p)) T) : (vRun b 5).map ς = capOf T := by
  refine stLoadT_capOf (p := .n p) (b := b) (fun j hj ↦ ?_) hT.ptrOf
  have hm : Stmt.atom (.load (.n (b + j)) (.n p) (8 + j)) ∈ stLoadT (.n p) b := by
    interval_cases j <;> simp [stLoadT]
  rw [vsg_rdAt (hg _ (hsub _ hm)) (hS j hj), rdAt_of_load (hT j hj)]
  exact hT j hj

/-- The stream's first eleven words, honest. -/
def spHead {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) : List E :=
  sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1, S.oodN]

/-- **The stream's first eleven words** are `spHead S`. -/
theorem sp_streamHead {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) {k : ℕ}
    (hk : k < 11) : (Coverage.childStream bytecode iv c).getD k 0 = (spHead S).getD k 0 := by
  have hl : (spHead S).length = 11 := by simp [spHead, sizeWords, S.hrowsL]
  have e : Coverage.childStream bytecode iv c = spHead S ++
      (S.oodV :: (S.xsB ++ S.xsG ++ S.xsT ++ S.xsK ++ S.xsR ++ S.xsW)) := by
    rw [S.hstream, S.sp_ood.1]
    simp [spHead]
  rw [e, List.getD_append _ _ _ _ (by rw [hl]; exact hk)]

/-- **What the honest sponge takes** of the memory and the oracle: the arguments' digests, the
stream's first eleven words, the states `opening_message` and `verify_keccak` return, the ring map's
nonce; of the Spec, the bus depth's bound and the bus challenges' end state (`ChildSegs.canon`). -/
structure VsSpongeIn {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (rd : Reader) (w : ℕ → E) (args : List E) : Prop where
  hl : args.length = 6
  hpi : (args.getD 0 0, args.getD 1 0) = digestHalves (statementDigest iv c.statement)
  hiv : (args.getD 2 0, args.getD 3 0) = digestHalves iv
  hws : ∀ k < 11, LoadHolds rd (w 25) k ((spHead S).getD k 0)
  h375 : w 375 = challengeOf S.busSt
  h377 : PtrAt rd (w 377) S.busSt
  h668 : ∃ T, capOf T = capOf S.s6.perm ∧ PtrAt rd (w 668) T
  h669 : LoadHolds rd (w 669) 0 S.ringN
  hd : 20 ≤ S.d
  hs3 : S.s3.state = S.busEnd

/-- **The honest sponge's runs and challenges** on a valuation `σ`. -/
structure VsChain {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (σ : Val) : Prop where
  ood : (List.range 13).map (fun k ↦ σ (.n (302 + k))) = cellsList S.oodSt
  bus : (List.range 13).map (fun k ↦ σ (.n (589 + k))) = cellsList S.s3.state
  lam : (List.range 13).map (fun k ↦ σ (.n (1471 + k))) = cellsList S.s7.perm
  fpw : (List.range 16).map (fun i ↦ σ (.n (vsFpwV i))) = S.wb.1
  ring : σ (.n 679) = powCell S.ringSt
  maps : (List.range 16).map (fun i ↦ σ (.n (vsCh i))) = S.rchs
  ctab : (List.range 64).map (fun j ↦ σ (.n (vsCtabV j))) =
    ringCoefficients (S.rchs.take ringMapWidth) (S.rchs.drop ringMapWidth)

variable {bytecode : List K} {iv : Digest256} {c : Child} {S : ChildSegs bytecode iv c}

theorem sp_padRun (hl : args.length = 6) : PadRunOk ς 7 :=
  (vsHeadT_holds (C := fun _ _ _ ↦ True) (kret := fun _ ↦ True) (sp_holdsAuto (vs_zero hl) vsHeadT
    (vsHeadT_good (rd := rd) (w := w) hl) (by decide +kernel) trivial)).1

/-- The stream's word `k < 11`. -/
theorem sp_word (H : VsSpongeIn S rd w args) {k : ℕ} (hk : k < 11) :
    ς (.n (vsWv k)) = (spHead S).getD k 0 := by
  rw [vs_ws H.hl hk, rdAt_of_load (H.hws k hk)]

/-- A word read through `fsNextT` from the stream, its cells packed. -/
theorem sp_wordAt (H : VsSpongeIn S rd w args) {sec : List Stmt}
    (hg : ∀ s ∈ sec, GoodS rd vsSL w ς s) {k : ℕ} (hk : k < 11)
    (hsub : ∀ s ∈ fsNextT (.n 25) k (vsWv k), s ∈ sec) : WordAt rd ς k (vsWv k) := by
  refine ⟨?_, ?_⟩
  · rw [vs_w H.hl (by decide), sp_word H hk]; exact H.hws k hk
  · exact ((holds_fsPackT (C := fun _ _ _ ↦ True) _ _ _ True (fun _ ↦ True)).1
      (sp_holdsAuto (vs_zero H.hl) _ (fun s hs ↦ hg s (hsub s (List.mem_cons_of_mem _ hs)))
        (by simp [fsPackT, spAutoB, needsSide]) trivial)).1

theorem sp_readMem {k : ℕ} (hk : k < 8) : ∀ s ∈ fsNextT (.n 25) k (vsWv k), s ∈ vsReadsT := by
  intro s hs
  have hv : vsWv k = vsRB k := by simp [vsWv, hk]
  rw [hv] at hs
  have hr : s ∈ vsRead k := List.mem_append_left _ hs
  rcases Nat.lt_or_ge k 4 with h4 | h4
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 h4, hr⟩))
  · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨k - 4, List.mem_range.2 (by omega), ?_⟩)
    rwa [show 4 + (k - 4) = k by omega]

/-- `sizeWords` has eight words. -/
theorem sp_sizeWords_length : (sizeWords S.logMem S.rowsN S.rate).length = 8 := by
  simp [sizeWords, S.hrowsL, Tables.nTables]

theorem sp_vsWords (H : VsSpongeIn S rd w args) : vsWords ς = sizeWords S.logMem S.rowsN S.rate := by
  apply List.ext_getElem (by simp [vsWords, sp_sizeWords_length])
  intro k h1 h2
  have hk : k < 8 := by simpa [vsWords] using h1
  have e := sp_word H (k := k) (by omega)
  rw [show vsWv k = vsRB k by simp [vsWv, hk], spHead,
    List.getD_append _ _ _ _ (by rw [sp_sizeWords_length]; exact hk)] at e
  simp only [vsWords, List.getElem_map, List.getElem_range, e, List.getD_eq_getElem _ _ h2]

/-- **The announced words' sponge**: the run `267` is `S.s1`'s permutation, and `S.s1` waits on
four words. -/
theorem sp_front (H : VsSpongeIn S rd w args) :
    RunOf ς (vRun 267 13) S.s1.perm ∧ S.s1.pend.length = 4 := by
  have hl := H.hl
  obtain ⟨-, hk, -⟩ := vsHeadT_holds (C := fun _ _ _ ↦ True) (kret := fun _ ↦ True)
    (sp_holdsAuto (vs_zero hl) vsHeadT (vsHeadT_good (rd := rd) (w := w) hl) (by decide +kernel) trivial)
  obtain ⟨iv', pi', hiv', hpi', hseed⟩ := vs_seed (sp_padRun hl) hk
  rw [vsC_param hl (by omega), vsC_param hl (by omega)] at hiv' hpi'
  have e1 : iv' = iv := by
    rw [← digestOfScalars_digestScalars iv', ← hiv', H.hiv, digestOfScalars_digestScalars]
  have e2 : pi' = statementDigest iv c.statement := by
    rw [← digestOfScalars_digestScalars pi', ← hpi', H.hpi, digestOfScalars_digestScalars]
  subst iv' pi'
  have hw : ∀ k < 8, WordAt rd ς k (vsRB k) := fun k hk ↦ by
    have := sp_wordAt H (vsReadsT_good hl) (k := k) (by omega) (sp_readMem hk)
    rwa [show vsWv k = vsRB k by simp [vsWv, hk]] at this
  have p0 : PermHolds ς (vsRateOf 0 ++ vRun 20 5) 39 :=
    sp_perm hl (vsReadsT_good hl) (by simp [vsRateOf])
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  obtain ⟨hr, hp⟩ := vs_reads hw p0 (S := keccakF1600 (seedInput iv (statementDigest iv c.statement))) hseed
  rw [sp_vsWords H] at hr hp
  have hs1 : S.s1.Sim ((⟨keccakF1600 (seedInput iv (statementDigest iv c.statement)), []⟩ : Fs).absorbAll
      (sizeWords S.logMem S.rowsN S.rate) dsObserve) := S.sp_s1
  have p1 : PermHolds ς (vsRateOf 1 ++ vRun 47 5) 267 :=
    sp_perm hl (vsRootsT_good hl) (by simp [vsRateOf]) List.mem_cons_self
  have r := perm_next_of (b := 39) (vsRateOf_eq hw (i := 1) (by omega)) hr p1
  rw [← hp, ← sp_vsWords H] at r
  refine ⟨?_, ?_⟩
  · rw [hs1.perm]
    rw [sp_vsWords H] at r
    exact r
  · rw [hs1.2, hp]
    simp [vsChunk, vsWords]

theorem sp_head8 : ∀ j < 3, (spHead S).getD (8 + j) 0 = [S.x0, S.x1, S.oodN].getD j 0 := by
  intro j hj
  rw [spHead, List.getD_append_right _ _ _ _ (by rw [sp_sizeWords_length]; omega), sp_sizeWords_length,
    show 8 + j - 8 = j by omega]

/-- **The out-of-domain grind's run** is `S.oodSt`'s. -/
theorem sp_oodRun (H : VsSpongeIn S rd w args) : RunOf ς (vRun 302 13) S.oodSt := by
  have hl := H.hl
  obtain ⟨ht, h4⟩ := sp_front H
  have hR := vsRootsT_good (rd := rd) (w := w) hl
  have hO := vsOodT_good (rd := rd) (w := w) hl
  have w8 : WordAt rd ς 8 280 :=
    sp_wordAt H hR (k := 8) (by omega) (fun s hs ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hs))
  have w9 : WordAt rd ς 9 283 :=
    sp_wordAt H hR (k := 9) (by omega) (fun s hs ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hs))
  have hn : FsPackOk ς (.n 295) 296 dsPowNonce :=
    ((holds_fsPackT (C := fun _ _ _ ↦ True) _ _ _ True (fun _ ↦ True)).1
      (sp_holdsAuto (vs_zero hl) _ (fun s hs ↦ hO s (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hs))))))
        (by simp [fsPackT, spAutoB, needsSide]) trivial)).1
  have ht3 : Tail3Ok ς (.n 296) (.n 297) 298 :=
    ((holds_tail3T (C := fun _ _ _ ↦ True) _ _ _ True (fun _ ↦ True)).1
      (sp_holdsAuto (vs_zero hl) _ (fun s hs ↦ hO s (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hs)))))
        (by simp [tail3T, spAutoB, needsSide]) trivial)).1
  have p := sp_perm hl hO (ins := rateIns 3 [.n 281, .n 282, .n 284, .n 285, .n 296, .n 297] 298 ++ vRun 275 5)
    (o := 302) (by simp [rateIns])
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))
  have r := perm_next_of (b := 267) (o := 302) (vs_oodRate w8 w9 hn ht3 S.s1.perm) ht p
  have e280 : ς (.n 280) = S.x0 := by rw [show (280 : ℕ) = vsWv 8 from rfl, sp_word H (by omega), sp_head8 0 (by omega)]; rfl
  have e283 : ς (.n 283) = S.x1 := by rw [show (283 : ℕ) = vsWv 9 from rfl, sp_word H (by omega), sp_head8 1 (by omega)]; rfl
  have e295 : ς (.n 295) = S.oodN := by
    rw [show (295 : ℕ) = vsWv 10 from rfl, sp_word H (by omega), sp_head8 2 (by omega)]; rfl
  have hsR : S.sR = vsOodFs S.s1.perm ς := by
    have h4' : S.s1.pend.length = rateScalars := h4
    simp [ChildSegs.sR, Fs.absorb, h4', rateScalars, e280, e283]
  have ha : (vsOodFs S.s1.perm ς).absorb (ς (.n 295)) dsPowNonce =
      ⟨S.s1.perm, ((vsOodFs S.s1.perm ς).absorb (ς (.n 295)) dsPowNonce).pend⟩ := by
    simp [Fs.absorb, rateScalars]
  have hoo : S.oodSt = (⟨S.s1.perm, ((vsOodFs S.s1.perm ς).absorb (ς (.n 295)) dsPowNonce).pend⟩ : Fs).perm := by
    show (S.sR.absorb S.oodN dsPowNonce).perm = _
    rw [hsR, ← e295, ← ha]
  rw [hoo]
  exact r

/-- **The bus challenges' runs**: squeeze `i` from `opening_message`'s state, at `394 + 13 i`. -/
theorem sp_busRuns (H : VsSpongeIn S rd w args) :
    ∀ i < 16, RunOf ς (vRun (394 + 13 * i) 13) ((⟨S.busSt, []⟩ : Fs).squeezeN (i + 1)).2.state := by
  have hl := H.hl
  have hF := vsFpwT_good (rd := rd) (w := w) hl
  have hc0 : (vRun 389 5).map ς = capOf S.busSt :=
    sp_stLoad hF (p := 377) (b := 389)
      (fun s hs ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))
      (by decide +kernel) (by rw [vs_w hl (by decide)]; exact H.h377)
  refine sp_sqLoop (vsZeroRate_map (sp_padRun hl)) (c := fun i ↦ 389 + 13 * i) (o := fun i ↦ 394 + 13 * i)
    hc0 (fun i ↦ by omega) 16 fun i hi ↦ ?_
  refine sp_perm hl hF (by simp [vsZeroRate, rateIns]) ?_
  rcases Nat.lt_or_ge i 15 with h | h
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨i, List.mem_range.2 h, List.mem_cons_self⟩))
  · obtain rfl : i = 15 := by omega
    exact List.mem_append_right _ List.mem_cons_self

theorem sp_fpw (H : VsSpongeIn S rd w args) : (List.range 16).map (fun i ↦ ς (.n (vsFpwV i))) = S.wb.1 := by
  have hb := (S.sp_bus H.hd).2.2.1
  rw [← S.sp_busSt] at hb
  rw [hb]
  apply List.ext_getElem (by simp [vs_squeezeN_length])
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  rcases i with _ | j
  · rw [List.getElem_cons_zero, show vsFpwV 0 = 375 from rfl, vs_w H.hl (by decide), H.h375]
  · rw [List.getElem_cons_succ, ← List.getD_eq_getElem _ 0, sp_sqGet 15 _ j (by omega),
      show vsFpwV (j + 1) = 394 + 13 * j by simp [vsFpwV], runOf_cell0 (sp_busRuns H j (by omega))]

/-- **The ring map grind's run** is `S.ringSt`'s. -/
theorem sp_ringRun (H : VsSpongeIn S rd w args) : RunOf ς (vRun 678 13) S.ringSt := by
  have hl := H.hl
  have hM := vsMapsT_good (rd := rd) (w := w) hl
  obtain ⟨T, hT, hP⟩ := H.h668
  have L6 : ∀ s ∈ fsNonceT (.n 669) 0 670, s ∈ vsMapsT := fun s hs ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hs)))))
  have hc : (vRun 673 5).map ς = capOf S.s6.perm := by
    rw [← hT]
    exact sp_stLoad hM (p := 668) (b := 673) (fun s hs ↦ List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs))))))
      (by decide +kernel) (by rw [vs_w hl (by decide)]; exact hP)
  have e670 : ς (.n 670) = S.ringN := by
    rw [vsg_rdAt (hM _ (L6 _ List.mem_cons_self)) (by decide +kernel), vs_w hl (by decide), rdAt_of_load H.h669]
  have pk : FsPackOk ς (.n 670) 671 dsPowNonce :=
    ((holds_fsPackT (C := fun _ _ _ ↦ True) _ _ _ True (fun _ ↦ True)).1
      (sp_holdsAuto (vs_zero hl) _ (fun s hs ↦ hM s (L6 s (List.mem_cons_of_mem _ hs)))
        (by simp [fsPackT, spAutoB, needsSide]) trivial)).1
  have hm : (rateIns 1 [.n 671, .n 672] 8).map ς = rateOf [(ς (.n 670), dsPowNonce)] := by
    refine rateIns_words (ps := [(ς (.n 670), dsPowNonce)]) (by simp) (by simp) (sp_padRun hl) (by omega) ?_
    obtain ⟨a, b⟩ := pk
    simp only [List.length_cons, List.length_nil, List.take, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [a, b]
  have p := sp_perm hl hM (ins := rateIns 1 [.n 671, .n 672] 8 ++ vRun 673 5) (o := 678) (by simp [rateIns])
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_singleton_self _))))))
  have r := permA_carried (by simp) (by rw [List.map_append, hm, hc]) p
  have e : S.ringSt = (⟨S.s6.perm, [(S.ringN, dsPowNonce)]⟩ : Fs).perm := by
    show (S.s6.absorb S.ringN dsPowNonce).perm = _
    simp [Fs.absorb, S.sp_s6]
  rw [e, ← e670]
  exact r

/-- **The ring map's challenges and `λ`'s run.** -/
theorem sp_maps (H : VsSpongeIn S rd w args) :
    (List.range 16).map (fun i ↦ ς (.n (vsCh i))) = S.rchs ∧ RunOf ς (vRun 1471 13) S.s7.perm := by
  have hl := H.hl
  have hM := vsMapsT_good (rd := rd) (w := w) hl
  have hr := sp_ringRun H
  obtain ⟨hr15, hv15, -⟩ := maps_loop (C := fun _ _ _ ↦ True) (rd := rd) (kret := fun _ ↦ True)
    (sp_padRun hl) hr 15 (nx := True) (sp_holdsAuto (vs_zero hl) _
      (fun s hs ↦ hM s (List.mem_append_left _ (List.mem_append_right _ hs))) (by decide +kernel) trivial)
  have e745 : ς (.n (vsCh 0)) = challengeOf S.ringSt := by
    rw [show vsCh 0 = 745 from rfl,
      vsg_copy (hM _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton_self _))))), runOf_cell0 hr]
  refine ⟨?_, ?_⟩
  · apply List.ext_getElem (by simp [ChildSegs.rchs, vs_squeezeN_length])
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, ChildSegs.rchs]
    rcases i with _ | j
    · rw [List.getElem_cons_zero, e745]
    · rw [List.getElem_cons_succ, ← List.getD_eq_getElem _ 0, hv15 j (by omega)]
  · have hLm := vsLamT_good (rd := rd) (w := w) hl
    have p := sp_perm hl hLm (ins := vsZeroRate ++ vRun 950 5) (o := 1471) (by simp [vsZeroRate, rateIns])
      List.mem_cons_self
    have r := perm_next_of (b := 942) (vsZeroRate_map (sp_padRun hl)) (by simpa [vsMapPrev] using hr15) p
    have e : S.s7.perm = (⟨((⟨S.ringSt, []⟩ : Fs).squeezeN 15).2.state, []⟩ : Fs).perm := by
      rw [S.sp_ring.2.2.perm, ← vs_fs_eta (vs_squeezeN_pend 15 _ rfl)]
    rw [e]
    exact r

/-- **`c_table`'s word `8 p + b`**: `f_p · g_b^(2^(8p))`. -/
theorem sp_ctabV (hl : args.length = 6) : ∀ p < 8, ∀ b < 8,
    ς (.n (vsCtabV (8 * p + b))) = ς (.n (vsCh p)) * ς (.n (vsCh (8 + b))) ^ 2 ^ (8 * p) := by
  intro p hp b hb
  have hC := vsCtabT_good (rd := rd) (w := w) hl
  have hB : ∀ s ∈ vsCtabBlock b, GoodS rd vsSL w ς s := fun s hs ↦
    hC s (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, hs⟩)))
  let X : ℕ → ℕ → ℕ := fun q k ↦ if k = 0 then (if q = 0 then vsCh (8 + b) else 958 + 64 * b + 1 + 9 * q - 2)
    else 958 + 64 * b + 1 + 9 * q + k - 1
  have hmk : ∀ q < 7, ∀ k < 8, vsMul (958 + 64 * b + 1 + 9 * q + k) (X q k) (X q k) ∈ vsCtabBlock b :=
    fun q hq k hk ↦ List.mem_append_right _ (List.mem_flatMap.2 ⟨q, List.mem_range.2 hq,
      List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)⟩)
  have hsq : ∀ q < 7, ∀ k < 8, ς (.n (958 + 64 * b + 1 + 9 * q + k)) = ς (.n (X q 0)) ^ 2 ^ (k + 1) := by
    intro q hq k
    induction k with
    | zero =>
      intro hk
      have hlt : X q 0 < 958 + 64 * b + 1 + 9 * q + 0 := by
        simp only [X, ite_true]
        split_ifs
        · simp only [vsCh]; omega
        · omega
      rw [vsg_mul hlt hlt (hB _ (hmk q hq 0 hk))]
      ring
    | succ k ih =>
      intro hk
      have e : X q (k + 1) = 958 + 64 * b + 1 + 9 * q + k := by
        simp only [X, Nat.add_one_ne_zero, ↓reduceIte]; omega
      have hlt : X q (k + 1) < 958 + 64 * b + 1 + 9 * q + (k + 1) := by rw [e]; omega
      rw [vsg_mul hlt hlt (hB _ (hmk q hq (k + 1) hk)), e, ih (by omega)]
      ring
  have hch : ∀ q ≤ 7, ς (.n (X q 0)) = ς (.n (vsCh (8 + b))) ^ 2 ^ (8 * q) := by
    intro q
    induction q with
    | zero => intro _; simp [X]
    | succ q ih =>
      intro hq
      have e : X (q + 1) 0 = 958 + 64 * b + 1 + 9 * q + 7 := by
        simp only [X, Nat.add_one_ne_zero, ↓reduceIte]; omega
      rw [e, hsq q (by omega) 7 (by omega), ih (by omega), ← pow_mul]
      congr 1
      ring
  rcases p with _ | q
  · have e : vsCtabV (8 * 0 + b) = 958 + 64 * b := by unfold vsCtabV; split_ifs <;> omega
    have hlt1 : vsCh 0 < 958 + 64 * b := by simp only [vsCh]; omega
    have hlt2 : vsCh (8 + b) < 958 + 64 * b := by simp only [vsCh]; omega
    rw [e, vsg_mul hlt1 hlt2 (hB _ (List.mem_append_left _ List.mem_cons_self))]
    simp
  · have e : vsCtabV (8 * (q + 1) + b) = 958 + 64 * b + 1 + 9 * q + 8 := by unfold vsCtabV; split_ifs <;> omega
    have hlt1 : vsCh (q + 1) < 958 + 64 * b + 1 + 9 * q + 8 := by simp only [vsCh]; omega
    have hm : vsMul (958 + 64 * b + 1 + 9 * q + 8) (vsCh (q + 1)) (958 + 64 * b + 1 + 9 * q + 7) ∈
        vsCtabBlock b := List.mem_append_right _ (List.mem_flatMap.2 ⟨q, List.mem_range.2 (by omega),
          List.mem_append_right _ List.mem_cons_self⟩)
    rw [e, vsg_mul hlt1 (by omega) (hB _ hm), hsq q (by omega) 7 (by omega), hch q (by omega), ← pow_mul]
    congr 2
    ring

theorem sp_range8 (F : ℕ → E) : ∀ n, (List.range (8 * n)).map F =
    (List.range n).flatMap fun p ↦ (List.range 8).map fun b ↦ F (8 * p + b)
  | 0 => rfl
  | n + 1 => by
    rw [show 8 * (n + 1) = 8 * n + 8 by ring, List.range_add, List.map_append, sp_range8 F n,
      List.range_succ (n := n), List.flatMap_append, List.flatMap_singleton, List.map_map]
    rfl

theorem sp_getD_range {α : Type} (f : ℕ → α) (d : α) {n p : ℕ} (hp : p < n) :
    ((List.range n).map f).getD p d = f p := by
  simp [List.getD_eq_getElem?_getD, hp]

theorem sp_split16 (f : ℕ → E) :
    (List.range 16).map f = (List.range 8).map f ++ (List.range 8).map fun b ↦ f (8 + b) := by
  rw [show (16 : ℕ) = 8 + 8 from rfl, List.range_add, List.map_append, List.map_map]
  rfl

theorem sp_ctab (hl : args.length = 6) :
    (List.range 64).map (fun j ↦ ς (.n (vsCtabV j))) =
      ringCoefficients (((List.range 16).map fun i ↦ ς (.n (vsCh i))).take ringMapWidth)
        (((List.range 16).map fun i ↦ ς (.n (vsCh i))).drop ringMapWidth) := by
  have h8 : ((List.range 8).map fun i ↦ ς (.n (vsCh i))).length = ringMapWidth := by
    simp [ringMapWidth]
  rw [sp_split16, List.take_left' h8, List.drop_left' h8, ringCoefficients_eq (by rw [h8]; rfl),
    show (64 : ℕ) = 8 * 8 from rfl, sp_range8]
  refine List.flatMap_congr fun p hp ↦ ?_
  rw [List.map_map]
  refine List.map_congr_left fun b hb ↦ ?_
  rw [List.mem_range] at hp hb
  have hf : ((List.range 8).map fun i ↦ ς (.n (vsCh i))).getD p 0 = ς (.n (vsCh p)) := sp_getD_range _ _ hp
  simp only [Function.comp, hf, zero_add]
  exact sp_ctabV hl p hp b hb

/-- **The honest sponge**: on the honest valuation, its runs and challenges are the child's. -/
theorem vs_chain (H : VsSpongeIn S rd w args) : VsChain S ς := by
  have hm := sp_maps H
  refine ⟨sp_runCells (sp_oodRun H), ?_, sp_runCells hm.2, sp_fpw H, ?_, hm.1, ?_⟩
  · rw [H.hs3]
    exact sp_runCells (b := 589) (sp_busRuns H 15 (by omega))
  · simpa using sp_runCell1 (sp_ringRun H)
  · rw [← hm.1]; exact sp_ctab H.hl

end
end
end LeanVM.Guest.Functions.VerifySub
