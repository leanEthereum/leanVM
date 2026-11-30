module

public import X86Bridge.HashAbsorb
public import X86Bridge.FieldGPow
public import X86.Pilot.DaDigest
public import Statement.LeanDa

/-!
# `verifier::da::digest`: the x86 model is `formal/`'s DA digest

`DaDigest`'s contract states `digest(root)` (`crates/verifier/src/da.rs`) over `DaDigestModel`: the sponge `s0` seeded
with `keccak_hash(LABEL)` (`hashShort`) and the root, the smallest nonce `n` whose duplex passes (`okN`, `dN`), then
`hashShort` of the root's bytes, the challenge's limbs and sixteen zero bytes (`digestOf`). Here each piece is
`formal/`'s:

* `hashShort_eq`: `hashShort` of fewer than 136 bytes is Keccak-256 (`keccak256`);
* `toSponge_s0`: the seeded sponge is `Sponge::new(keccak256 membershipLabel, root)`;
* `grind_found`: with `n` the smallest passing nonce, `LeanDa.grindWith` returns the challenge of `dN s n`, so the
  root's challenge `LeanDa.membershipChallengeWith` is it (`membership_eq`);
* `digestOf_eq`: the digest is `daDigestOf root z`, the body of `formal/`'s `daClaimDigest ⟨root, z⟩`
  (`Statement/LeanVmGuest.lean`; `FvEntry.Node.daDigest (some root)` is it at `z = membershipChallengeOf root`).

`da_post_some` and `da_post_none` turn `DaDigest.Post` into these values.
-/

@[expose] public section

namespace X86Bridge.Hash

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Protocol (Digest)
open X86.Pilot.DaDigestModel

/-- Lanes `0..4` of a state, a digest. -/
def digestOfState (s : KeccakState) : Digest :=
  #v[X86.Model.Keccak.lane s 0, X86.Model.Keccak.lane s 1, X86.Model.Keccak.lane s 2, X86.Model.Keccak.lane s 3]

/-- `daClaimDigest ⟨root, z⟩`'s body (`Statement/LeanVmGuest.lean`). -/
def daDigestOf (root : Digest) (z : E) : Digest :=
  keccak256 (digestBytes root ++ E.toBytes z ++ List.replicate 16 0)

/-! ## Short hashes -/

theorem keccak256L_short (bs : List UInt8) (h : bs.length < 136) :
    X86.Pilot.HasherModel.keccak256L bs = hashShort bs := by
  have hu : X86.Pilot.HasherModel.updM X86.Pilot.HasherModel.zeroState [] bs =
      (X86.Pilot.HasherModel.zeroState, bs) := by
    unfold X86.Pilot.HasherModel.updM
    rw [List.nil_append, Nat.div_eq_of_lt h, X86.Pilot.HasherModel.absorbL.eq_1, Nat.mul_zero, List.drop_zero]
  have hz : X86.Pilot.HasherModel.zeroState = Vector.ofFn fun _ => 0 := by
    refine Vector.ext fun j hj => ?_
    simp [X86.Pilot.HasherModel.zeroState]
  unfold X86.Pilot.HasherModel.keccak256L X86.Pilot.HasherModel.finM hashShort
  rw [hu]
  exact congrArg X86.Model.Keccak.keccakF1600 (by rw [hz]; rfl)

/-- **`keccak_hash` of fewer than 136 bytes is Keccak-256.** -/
theorem hashShort_eq (bs : List UInt8) (h : bs.length < 136) : keccak256 bs = digestOfState (hashShort bs) := by
  rw [keccak256_eq, keccak256L_short bs h]
  rfl

theorem label_eq : label = LeanDa.membershipLabel := by
  unfold LeanDa.membershipLabel
  decide +kernel

/-! ## The seeded sponge -/

/-- **The seeded sponge is `Sponge::new(keccak256 membershipLabel, root)`**, `pu` the root's words. -/
theorem toSponge_s0 (pu : Nat → BitVec 64) (root : Digest) (hpu : ∀ j < 4, root[j]! = UInt64.ofBitVec (pu j)) :
    toSponge (s0 pu) = ⟨keccakF1600 (seedInput (keccak256 LeanDa.membershipLabel) root), [], none⟩ := by
  have hiv : ∀ j < 4, (keccak256 LeanDa.membershipLabel)[j]! = UInt64.ofBitVec (ivW j) := fun j hj => by
    rw [← label_eq, hashShort_eq label (by decide)]
    unfold ivW
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
      exact (UInt64.ofBitVec_toBitVec _).symm
  have h := seedW_eq ivW pu _ root hiv hpu
  rw [← h, ← keccakF1600_eq]
  rfl

/-! ## The nonce search -/

theorem eOf_nonce (n : Nat) : eOf (BitVec.ofNat 64 n) 0 = LeanVM.Protocol.Verifier.eOfNat n := by
  apply CompPoly.Extension.Ext.ext
  intro i
  fin_cases i <;> rfl

/-- Nonce `n`'s duplexed sponge. -/
theorem toSponge_dN (s : X86.Model.Sponge.Sponge) (n : Nat) :
    toSponge (dN s n) = Id.run (duplex kf (Id.run (absorb kf (toSponge s) (LeanVM.Protocol.Verifier.eOfNat n)
      dsPowNonce))) := by
  rw [dN, duplex_eq, absorb_eq, eOf_nonce]
  rfl

theorem absorbNonce_run (sp : LeanVM.Protocol.Compile.Sponge) (x : E) :
    Id.run (absorbNonce kf sp x) =
      (Keccak.lane (Id.run (duplex kf (Id.run (absorb kf sp x dsPowNonce)))).state 2,
        { Id.run (duplex kf (Id.run (absorb kf sp x dsPowNonce))) with
          ground := some (challengeOf (Id.run (duplex kf (Id.run (absorb kf sp x dsPowNonce)))).state) }) := rfl

/-- **`absorb_nonce` is `dN`**: its proof of work the third lane, its held challenge the first two. -/
theorem absorbNonce_eq (s : X86.Model.Sponge.Sponge) (n : Nat) :
    Id.run (absorbNonce kf (toSponge s) (LeanVM.Protocol.Verifier.eOfNat n)) =
      (X86.Model.Keccak.lane (dN s n).state 2,
        { toSponge (dN s n) with ground := some (challengeOf (dN s n).state) }) := by
  rw [absorbNonce_run, ← toSponge_dN, toSponge_state]
  rfl

theorem powValid_eq (s : X86.Model.Sponge.Sponge) (n : Nat) :
    LeanDa.powValid (X86.Model.Keccak.lane (dN s n).state 2) = okN s n := by
  unfold LeanDa.powValid okN LeanDa.membershipGrindingBits
  cases h : (X86.Model.Keccak.lane (dN s n).state 2).toNat % 1024 == 0 <;> simp_all

/-- One step of the search, over any permutation. -/
theorem grind_step (π : KeccakState → Id KeccakState) (sp : LeanVM.Protocol.Compile.Sponge) (t fuel : Nat) :
    Id.run (LeanDa.grindWith π sp t (fuel + 1)) =
      if LeanDa.powValid (Id.run (absorbNonce π sp (LeanVM.Protocol.Verifier.eOfNat t))).1 then
        some (Id.run (squeeze π (Id.run (absorbNonce π sp (LeanVM.Protocol.Verifier.eOfNat t))).2)).1
      else Id.run (LeanDa.grindWith π sp (t + 1) fuel) := by
  rw [LeanDa.grindWith.eq_2]
  rfl

/-- **The search returns the smallest passing nonce's challenge.** -/
theorem grind_found (s : X86.Model.Sponge.Sponge) (n : Nat) (hok : okN s n = true)
    (hfail : ∀ i < n, okN s i = false) : ∀ fuel t, t ≤ n → n < t + fuel →
    Id.run (LeanDa.grindWith kf (toSponge s) t fuel) = some (challengeOf (dN s n).state)
  | 0, _, h1, h2 => absurd h2 (by omega)
  | fuel + 1, t, h1, h2 => by
    rw [grind_step kf, absorbNonce_eq, powValid_eq]
    by_cases ht : t = n
    · subst ht
      rw [hok, ite_eq_left rfl]
      rfl
    · rw [hfail t (by omega)]
      exact grind_found s n hok hfail fuel (t + 1) (by omega) (by omega)

/-- **The root's membership challenge is the smallest passing nonce's.** -/
theorem membership_eq (pu : Nat → BitVec 64) (root : Digest) (hpu : ∀ j < 4, root[j]! = UInt64.ofBitVec (pu j))
    (n : Nat) (hn : n < 2 ^ 64) (hok : okN (s0 pu) n = true) (hfail : ∀ i < n, okN (s0 pu) i = false) :
    Id.run (LeanDa.membershipChallengeWith (m := Id) keccakF1600 root) = some (challengeOf (dN (s0 pu) n).state) := by
  have h := grind_found (s0 pu) n hok hfail LeanDa.nonceCount 0 (Nat.zero_le _) (by unfold LeanDa.nonceCount; omega)
  rw [toSponge_s0 pu root hpu] at h
  exact h

/-! ## The digest -/

/-- A word's little-endian bytes, as `to_le_bytes` and as `wordBytes`. -/
theorem le8_eq (w : UInt64) : le8 w.toBitVec = wordBytes w := by
  unfold le8 wordBytes
  refine List.map_congr_left fun k hk => ?_
  have hk8 := List.mem_range.mp hk
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    show (8 * k).toUInt64.toNat % 64 = 8 * k by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega,
    Nat.shiftRight_eq_div_pow, show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul]]
  rfl

theorem toBytes_challengeOf (st : KeccakState) :
    E.toBytes (challengeOf st) =
      le8 (X86.Model.Keccak.lane st 0).toBitVec ++ le8 (X86.Model.Keccak.lane st 1).toBitVec := by
  rw [le8_eq, le8_eq]
  rfl

theorem digestBytes_length (d : Digest) : (digestBytes d).length = 32 := by
  simp [digestBytes, wordBytes]

/-- **The digest is `daDigestOf`** of the root and its challenge. -/
theorem digestOf_eq (root : Digest) (s : X86.Model.Sponge.Sponge) (n : Nat) :
    daDigestOf root (challengeOf (dN s n).state) = digestOfState (digestOf (digestBytes root) s n) := by
  unfold daDigestOf digestOf
  rw [toBytes_challengeOf, ← List.append_assoc]
  exact hashShort_eq _ (by simp [digestBytes_length, le8])

/-! ## The contract -/

/-- The root's words, as a digest. -/
def rootD (m : MachineData) : Digest := Vector.ofFn fun j : Fin 4 => UInt64.ofBitVec (X86.Pilot.DaDigest.rootW m j)

theorem rootD_get (m : MachineData) {j : Nat} (hj : j < 4) :
    (rootD m)[j]! = UInt64.ofBitVec (X86.Pilot.DaDigest.rootW m j) := by
  rw [getElem!_pos _ j hj, rootD, Vector.getElem_ofFn]

section
variable {hHost : X86.XHost}

open X86 X86.Pilot.DaDigest

/-- The root's bytes are its words' bytes. -/
theorem rootB_eq {m : MachineData} (hpre : Pre m) : rootB m = digestBytes (rootD m) := by
  have hr := hpre.rMap
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < 32
  · obtain ⟨j, k, hk, rfl⟩ : ∃ j k, k < 8 ∧ i = 8 * j + k := ⟨i / 8, i % 8, Nat.mod_lt _ (by decide), by omega⟩
    have hj : j < 4 := by omega
    rw [rootB, bytesAt, List.getElem?_map, List.getElem?_range hi, Option.map_some, digestBytes,
      X86Bridge.Field.getElem?_flatMap_const 8 _ (fun _ => by simp [wordBytes]) _ j k hk, Vector.getElem?_toList,
      Vector.getElem?_eq_getElem hj, Option.bind_some, ← getElem!_pos (rootD m) j hj, rootD_get m hj, ← le8_eq,
      UInt64.toBitVec_ofBitVec]
    have hm : Mapped m.dmem (rtOf m + BitVec.ofNat 64 (1 + 8 * j)) 8 := by
      have := hr.shift (o := 1 + 8 * j) (n' := 8) (by omega)
      exact this
    have hb := byte_of_word hm rfl hk
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1 + 8 * j + k = 1 + (8 * j + k) by omega] at hb
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb]
    simp only [le8, List.getElem?_map, List.getElem?_range hk, Option.map_some, rootW]
  · rw [List.getElem?_eq_none (by rw [rootB, bytesAt_length]; omega),
      List.getElem?_eq_none (by rw [digestBytes_length]; omega)]

/-- **With a root, `digest` writes `daDigestOf` of the root and its membership challenge.** -/
theorem da_post_some {m m' : MachineData} (hpre : Pre m) (hq : Post m m') (hr : hasRoot m) :
    ∃ z, Id.run (LeanDa.membershipChallengeWith (m := Id) keccakF1600 (rootD m)) = some z ∧
      ∀ j < 4, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * j)) = ((daDigestOf (rootD m) z)[j]!).toBitVec := by
  obtain ⟨n, hn, hok, hfail, hout⟩ := hq.2.1 hr
  refine ⟨challengeOf (dN (S m) n).state, membership_eq (rootW m) (rootD m) (fun j hj => rootD_get m hj) n hn hok
    hfail, fun j hj => ?_⟩
  rw [hout j hj, digestOf_eq, ← rootB_eq hpre]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

/-- **Without a root, `digest` writes zeros**, `formal/`'s `zeroDigest`. -/
theorem da_post_none {m m' : MachineData} (hq : Post m m') (hr : ¬hasRoot m) :
    ∀ j < 4, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * j)) = ((Vector.replicate 4 (0 : UInt64))[j]!).toBitVec :=
  fun j hj => by
    rw [hq.1 hr j hj, getElem!_pos _ j hj, Vector.getElem_replicate]
    rfl

end

end X86Bridge.Hash

end
