/-
  LeanVM.Guest.B1.VerifySub.H.KFacts

  An honest child's Keccak reduction's end sponge and its deferred claim: the reduction ends with
  a full queue, so the ring map's grind permutes it first; the fresh claim is `verify_tables`'
  bytecode point and value.
-/

module

import LeanVM.Guest.B1.VerifySub.H.Keccak
import LeanVM.Guest.B1.Tables.VtC.AHon
public import LeanVM.Guest.B1.VerifySub.H.Kids
import LeanVM.Guest.B1.VerifySub.H.Vt
import LeanVM.Guest.B1.VerifySub.H.Runs

/-!
# The Keccak reduction's end, the deferred claim

`ChildSegs.s6_pend`: the sponge after `verify_keccak` holds a full queue (its sixty-four slices
absorbed on an empty one). `ChildSegs.ringSt_eq`: the ring map's grind permutes it first, so its
permutation is the nonce's on the capacity `verify_keccak` returns. `ChildSegs.fresh_eq`: the
child's deferred claim is the bus point's first `19` coordinates and the slot point, with
`verify_tables`' bytecode value.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

theorem vs_pend_absorbAll : ∀ (xs : List E) (s : Fs) (t : ℕ), 1 ≤ s.pend.length →
    s.pend.length ≤ 4 → (s.absorbAll xs t).pend.length = (s.pend.length - 1 + xs.length) % 4 + 1
  | [], s, t, h1, h4 => by
    show s.pend.length = _
    simp only [List.length_nil]
    omega
  | x :: xs, s, t, h1, h4 => by
    show ((s.absorb x t).absorbAll xs t).pend.length = _
    by_cases hf : s.pend.length = 4
    · have e : s.absorb x t = ⟨capOf s.perm, [(x, t)]⟩ := by simp [Fs.absorb, hf, rateScalars]
      rw [e, vs_pend_absorbAll xs _ t (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil]
      omega
    · have e : s.absorb x t = ⟨s.cap, s.pend ++ [(x, t)]⟩ := by
        simp [Fs.absorb, hf, rateScalars]
      rw [e, vs_pend_absorbAll xs _ t (by simp) (by simp; omega)]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_cons]
      omega

/-- A read rejects while a grind's challenge waits. -/
theorem runsG_read_ground {α : Type} {k : E → VerifierProgram α} {s t : Fs} {c : E}
    {g' : Option E} {xs : List E} {a : α}
    (h : Tables.RunsG (VerifierProgram.read k) s (some c) xs a t g')
    (hc : ∃ sp, Tables.TCar s (some c) sp) : False := by
  obtain ⟨⟨st, p, gr⟩, hsp⟩ := hc
  obtain ⟨sp', -, e⟩ := h _ hsp [] [] []
  obtain ⟨-, -, hg⟩ := hsp
  simp only at hg
  subst hg
  rcases xs with _ | ⟨x, xs⟩ <;> simp [runTyped] at e

/-- **A Keccak reduction ends on a full queue**: its sixty-four slices absorbed on the empty queue
its last sumcheck leaves. -/
theorem verifyKeccak_pend {inst output point slices xs : List E} {s s' : Fs}
    (h : RunsTo (verifyKeccak inst output) s xs (point, slices) s') (hc : ∃ sp, s.Carries sp) :
    s'.pend.length = 4 := by
  unfold verifyKeccak at h
  obtain ⟨_, x0, y0, t0, g0, -, r0, k0⟩ := Tables.RunsG.unbind (Tables.RunsTo.toG h) hc
  have c0 := Tables.RunsG.carries r0 hc
  obtain ⟨_, x1, y1, t1, g1, -, r1, k1⟩ := Tables.RunsG.unbind k0 c0
  have c1 := Tables.RunsG.carries r1 c0
  obtain ⟨_, x2, y2, t2, g2, -, r2, k2⟩ := Tables.RunsG.unbind k1 c1
  have c2 := Tables.RunsG.carries r2 c1
  obtain ⟨⟨_, v1⟩, x3, y3, t3, g3, -, r3, k3⟩ := Tables.RunsG.unbind k2 c2
  have c3 := Tables.RunsG.carries r3 c2
  dsimp only at k3
  obtain ⟨⟨_, v2⟩, x4, y4, t4, g4, -, r4, k4⟩ := Tables.RunsG.unbind k3 c3
  -- the last sumcheck starts with a read: no challenge waits
  have hg3 : g3 = none := by
    cases g3 with
    | none => rfl
    | some c => exact (runsG_read_ground r4 c3).elim
  subst hg3
  obtain ⟨l10, -⟩ := Tables.runsG_total r4 c3 (k := 2 * keccakLaneBits) fun ys hy ↦
    ⟨_, _, Tables.bc_run _ _ hy⟩
  obtain ⟨-, rfl, rfl⟩ := Tables.runsG_on r4 (Tables.bc_run _ _ l10) c3
  have hp4 : (Tables.bcRec t3 v1 x4 keccakLaneBits).1.pend = [] := rfl
  have c4 := Tables.RunsG.carries r4 c3
  dsimp only at k4
  obtain ⟨sl, x5, y5, t5, g5, -, r5, k5⟩ := Tables.RunsG.unbind k4 c4
  obtain ⟨-, hsl, et5, eg5⟩ := Tables.runsG_readN_inv r5 c4
  subst et5 eg5
  have c5 := Tables.RunsG.carries r5 c4
  obtain ⟨_, x6, y6, t6, g6, -, r6, k6⟩ := Tables.RunsG.unbind k5 c5
  obtain ⟨-, rfl, rfl, rfl⟩ := Tables.runsG_require_inv' r6 c5
  obtain ⟨-, et, -, -⟩ := Tables.RunsG.ret_inv k6 c5
  rw [show s' = _ from et]
  have hk : kBits = 64 := rfl
  rw [hk] at hsl
  obtain ⟨x, xs', rfl⟩ : ∃ x xs', sl = x :: xs' := by
    cases sl with
    | nil => simp at hsl
    | cons x xs' => exact ⟨x, xs', rfl⟩
  have hxl : xs'.length = 63 := by simpa using hsl
  show ((Fs.absorb _ x dsObserve).absorbAll xs' dsObserve).pend.length = 4
  have h1 : (Fs.absorb (Tables.bcRec t3 v1 x4 keccakLaneBits).1 x dsObserve).pend.length = 1 := by
    simp [Fs.absorb, hp4, rateScalars]
  rw [vs_pend_absorbAll xs' _ _ (by omega) (by omega), h1, hxl]

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The sponge after the Keccak reduction holds a full queue.** -/
theorem s6_pend (hbl : bytecode.length = 2 ^ 23) : S.s6.pend.length = 4 := by
  obtain ⟨-, hrun⟩ := S.keccak_run hbl
  obtain ⟨-, -, h5⟩ := S.H_spec hbl
  exact verifyKeccak_pend hrun (by rw [← h5]; exact S.c5)

/-- **The ring map's grind permutes the full queue first**: its permutation is the nonce's on the
capacity `verify_keccak` returns. -/
theorem ringSt_eq (hbl : bytecode.length = 2 ^ 23) :
    S.ringSt = (⟨capOf S.s6.perm, []⟩ : Fs).nonceState S.ringN := by
  have hp := S.s6_pend hbl
  show (S.s6.absorb S.ringN dsPowNonce).perm = _
  simp [Fs.nonceState, Fs.absorb, hp, rateScalars]

/-- **The deferred claim**: the bus point's first `19` coordinates, then the slot point, and
`verify_tables`' bytecode value. -/
theorem fresh_eq (hbl : bytecode.length = 2 ^ 23) :
    c.freshClaim = ⟨S.rG.2.1.take 19 ++ S.H.slots, S.H.bv⟩ := by
  obtain ⟨hok, -, -, -⟩ := S.H_run hbl
  have h := hok.hbv ⟨⟨default, [], none⟩, [], [], []⟩
  have hlb : S.H.L.logBytecode = 19 := logBytecode_eq hbl _ _
  rw [hlb] at h
  simp only [ChildSegs.H, claimedBytecodeValue, VerifierProgram.require] at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2⟩ := hc
    have e1 : c.freshClaim.bytecodePoint = S.rG.2.1.take 19 ++ S.H.slots := h1.symm
    have e2 : c.freshClaim.bytecodeValue = S.H.bv := h2.symm
    rw [← e1, ← e2]
  · simp [Tables.tbRun, runTyped] at h

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
