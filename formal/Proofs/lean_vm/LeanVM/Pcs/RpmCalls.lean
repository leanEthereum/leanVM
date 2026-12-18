module

public import LeanVM.Pcs.RomCalls
public import LeanVM.Protocol.Rpm.KitTransfer
public import Common.Sponge320
import VCVio.EvalDist.Monad.Basic

/-!
# leanPCS's calls in the random-permutation model

leanPCS's calls (`PcsCalls`, `LeanVM.Pcs.RomCalls`) are one hash from byte strings, a message then
the suffix byte of its padding, to 320-bit digests, and the permutation. Here is what answers them
in the random-permutation model, and the transfer to the random-oracle model for any computation
over them:

* `pcsHashWith π`: the hash over a permutation `π`, the sponge of the input's padding
  (`Common.tagPadBytes`) read to 320 bits. On `x ++ [0x1F]` it is the statement's
  `shake256_320With π x` (`pcsHashWith_shake`), and the first 256 bits of its answer on
  `x ++ [0x01]` are `keccak256With π x` (`pcsHashWith_keccak`);
* `pcsCallsOverRandomPermutation`: the calls over the lazily sampled permutation;
* `pcsKit`: the transfer's reading of the hash (`LeanVM.RpmVcv.SpongeKit`), on states with a digest
  part of 40 bytes, with its laws (`pcsKit_laws`); `pcsCallsOverRandomPermutation` is its real world
  (`pcsCallsOverRandomPermutation_eq`);
* `pcsBlocks`: the permutation calls of a call; `pcsDetRun_le_rom`, `pcs_rpm_rom_close`: the
  transfer, at the cost `rpmError`;
* `pcsEvaluations`: the hash evaluations a transcript of permutation queries holds.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The hash over a permutation -/

section Hash

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- SHAKE256 absorbs as the sponge with the suffix byte `0x1F`. -/
theorem shakeAbsorbWith_eq : ∀ (n : Nat) (s : KeccakState) (data : Bytes),
    shakeAbsorbWith π n s data = absorbSuffixWith shakeTag π n s data
  | 0, _, _ => rfl
  | n + 1, s, data => by
    simp only [shakeAbsorbWith, absorbSuffixWith, shakeAbsorbWith_eq n]

/-- **The hash of leanPCS's calls over a permutation `π`**: the sponge of the input, its message
padded with its suffix byte (`Common.tagSplit`), read to 320 bits. -/
def pcsHashWith (x : Bytes) : m Digest320 := do
  let state ← absorbSuffixWith (Common.tagSplit x).2 π ((Common.tagSplit x).1.length / rate)
    (Vector.replicate 25 0) (Common.tagSplit x).1
  pure #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3,
    Keccak.lane state 4]

/-- **On `x ++ [0x1F]` the hash is SHAKE256-320 of `x`.** -/
theorem pcsHashWith_shake (x : Bytes) :
    pcsHashWith π (x ++ [shakeTag]) = shake256_320With π x := by
  rw [pcsHashWith, Common.tagSplit_concat (t := shakeTag) (by decide), shake256_320With,
    shakeAbsorbWith_eq]

/-- **The first 256 bits of the hash on `x ++ [0x01]` are Keccak-256 of `x`.** -/
theorem pcsHashWith_keccak [LawfulMonad m] (x : Bytes) :
    truncate256 <$> pcsHashWith π (x ++ [keccakTag]) = keccak256With π x := by
  rw [pcsHashWith, Common.tagSplit_concat (t := keccakTag) (by decide), keccak256With,
    absorbWith_eq_absorbSuffixWith, map_bind]
  refine bind_congr fun state ↦ ?_
  rw [map_pure]
  rfl

end Hash

/-- **leanPCS's calls (`PcsCalls`) in the random-permutation model**: the hash is the sponge of
the input's padding over the random permutation, read to 320 bits, and the permutation is the
random permutation. -/
noncomputable def pcsCallsOverRandomPermutation :
    QueryImpl PcsCalls (StateT (Common.PermutationEdges KeccakState) ProbComp)
  | .inl x => pcsHashWith lazyPermutationForward x
  | .inr s => lazyPermutationForward s

/-! ## The transfer's reading of the hash -/

/-- A 320-bit digest on lanes and its 40 bytes. -/
def digest320Equiv : Digest320 ≃ Common.DigestBytes320 := lanesEquiv (k := 40) (n := 5) rfl

theorem digest320Equiv_symm_apply (b : Common.DigestBytes320) :
    digest320Equiv.symm b = lanesOfBytes 5 b := rfl

/-- A state on lanes as a state with a digest part of 40 bytes. -/
def state320Equiv : KeccakState ≃ Common.KState320 := stateEquiv.trans Common.stateRegroup

/-- **The transfer's reading of leanPCS's hash**: the padding of the inputs with their suffix
byte, on states with a digest part of 40 bytes. -/
def pcsKit : SpongeKit Digest320 Common.DigestBytes320 Common.KRest320 where
  pad := Common.padding320
  state := state320Equiv
  digest := digest320Equiv
  iv := Common.KState320.zero
  NF := Common.keccakNF320

instance : pcsKit.pad.Lawful := inferInstanceAs Common.padding320.Lawful

instance : DecidablePred pcsKit.NF := inferInstanceAs (DecidablePred Common.keccakNF320)

/-- **The kit's laws**: the zero state, the final blocks of the paddings, and the duplexings that
keep lanes `16..24`. -/
theorem pcsKit_laws : pcsKit.Laws where
  state_zero := by
    change Common.stateRegroup (KState.toRpm (Vector.replicate 25 0)) = _
    rw [toRpm_zero, Common.stateRegroup_zero]
    rfl
  final := Common.not_keccakNF320_of_pad
  keep x y h := by
    obtain ⟨h1, h2⟩ := keccakNF_of_keep x y h
    refine ⟨h1, ?_⟩
    change Common.keccakNF320 (Common.blockTo (Common.SpState.mapRate Common.regroup _)
      (Common.SpState.mapRate Common.regroup _))
    rw [Common.blockTo_mapRate _ Common.regroup_rxor, Common.keccakNF320_regroup]
    exact h2

/-- Lane `i` of a state is a function of bytes `8 i` to `8 i + 7`. -/
theorem leLane_congr' {l l' : List UInt8} {i : Nat}
    (h : ∀ k < 8, l.getD (8 * i + k) 0 = l'.getD (8 * i + k) 0) :
    littleEndianLane l i = littleEndianLane l' i := by
  unfold littleEndianLane
  refine List.foldl_ext _ _ _ fun a k hk ↦ ?_
  simp only [List.mem_range] at hk
  rw [h k hk]

/-- The first 40 bytes of a state are its regrouped digest part. -/
theorem getD_toBytes_regroup (y : Common.KState) (j : Nat) (hj : j < 40) :
    y.toBytes.getD j 0 = (Common.stateRegroup y).1.1.toList.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
    Vector.getElem_toList]
  simp only [Common.KState.toBytes, Common.stateRegroup, Common.SpState.mapRate, Common.regroup,
    Equiv.prodCongr_apply, Equiv.coe_fn_mk, Prod.map, Vector.getElem_ofFn]
  split_ifs with h
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simpa using h),
      Vector.getElem_toList]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simpa using h),
      Vector.getElem_toList]
    simp

/-- The first five lanes of a state are its regrouped digest part, read on lanes. -/
theorem lanes_ofRpm (y : Common.KState) :
    (#v[Keccak.lane (KState.ofRpm y) 0, Keccak.lane (KState.ofRpm y) 1,
      Keccak.lane (KState.ofRpm y) 2, Keccak.lane (KState.ofRpm y) 3,
      Keccak.lane (KState.ofRpm y) 4] : Digest320) =
        digest320Equiv.symm (Common.stateRegroup y).1.1 := by
  have e : ∀ i (hi : i < 5), Keccak.lane (KState.ofRpm y) i =
      littleEndianLane (Common.stateRegroup y).1.1.toList i := by
    intro i hi
    have h : (KState.ofRpm y)[i] = littleEndianLane y.toBytes i := by simp [KState.ofRpm]
    rw [lane_eq_getElem _ _ (by omega), h]
    exact leLane_congr' fun k hk ↦ getD_toBytes_regroup y _ (by omega)
  rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num),
    e 4 (by norm_num)]
  generalize (Common.stateRegroup y).1.1 = b
  refine Vector.ext fun i hi ↦ ?_
  rw [digest320Equiv_symm_apply, lanesOfBytes, Vector.getElem_ofFn]
  interval_cases i <;> rfl

section Sponge

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **The hash over a permutation of the lanes is `common`'s sponge** of the padding
`Common.padding320` over the permutation read on states with a digest part of 40 bytes. -/
theorem pcsHashWith_lanePerm (π₀ : Common.KState → m Common.KState) (x : Bytes) :
    pcsHashWith (lanePerm π₀) x =
      digest320Equiv.symm <$> Common.spongeWith Common.padding320 Common.KState320.zero
        (fun y ↦ Common.stateRegroup <$> π₀ (Common.stateRegroup.symm y)) x := by
  have h := absorbSuffixWith_lanePerm π₀ (Common.tagSplit x).2
    ((Common.tagSplit x).1.length / rate) (Vector.replicate 25 0) (Common.tagSplit x).1 rfl
  rw [pcsHashWith, h, toRpm_zero, Common.spongeWith, Common.padding320_pad,
    ← Common.stateRegroup_zero,
    Common.absorbAll_mapRate Common.regroup Common.regroup_rxor π₀, bind_map_left,
    Functor.map_map, Functor.map_map, map_eq_bind_pure_comp]
  refine bind_congr fun y ↦ ?_
  simp only [Function.comp_apply, lanes_ofRpm]

/-- **The hash over a permutation is the kit's.** -/
theorem pcsHashWith_eq_kit (π : KeccakState → m KeccakState) (x : Bytes) :
    pcsHashWith π x = pcsKit.hashWith π x := by
  have hπ : π = lanePerm (fun y ↦ KState.toRpm <$> π (KState.ofRpm y)) := by
    funext s
    simp only [lanePerm, Functor.map_map, ofRpm_toRpm, id_map']
  conv_lhs => rw [hπ]
  rw [pcsHashWith_lanePerm]
  simp only [SpongeKit.hashWith, Functor.map_map]
  rfl

end Sponge

/-- **leanPCS's calls in the random-permutation model are the kit's real world.** -/
theorem pcsCallsOverRandomPermutation_eq : pcsCallsOverRandomPermutation = pcsKit.real := by
  funext t
  rcases t with x | s
  · exact pcsHashWith_eq_kit _ x
  · rfl

/-! ## The permutation calls of a call -/

/-- **The permutation calls of a call**: a hash costs the blocks of its input's padding, a
permutation one. -/
def pcsBlocks : PcsCalls.Domain → Nat := pcsKit.blocks

theorem pcsBlocks_inr (s : KeccakState) : pcsBlocks (.inr s) = 1 := rfl

theorem pcsBlocks_inl (x : Bytes) :
    pcsBlocks (.inl x) = (Common.tagSplit x).1.length / 136 + 1 :=
  Common.padding320_pad_length x

/-- A SHAKE256-320 hash of `n` bytes costs `⌊n / 136⌋ + 1` permutation calls. -/
theorem pcsBlocks_shake (x : Bytes) : pcsBlocks (.inl (x ++ [shakeTag])) = x.length / 136 + 1 := by
  rw [pcsBlocks_inl, Common.tagSplit_concat (t := shakeTag) (by decide)]

/-- A Keccak-256 hash of `n` bytes costs `⌊n / 136⌋ + 1` permutation calls. -/
theorem pcsBlocks_keccak (x : Bytes) :
    pcsBlocks (.inl (x ++ [keccakTag])) = x.length / 136 + 1 := by
  rw [pcsBlocks_inl, Common.tagSplit_concat (t := keccakTag) (by decide)]

/-- A hash of an input of `n` bytes costs at most `⌊n / 136⌋ + 1` permutation calls. -/
theorem pcsBlocks_inl_le (x : Bytes) : pcsBlocks (.inl x) ≤ x.length / 136 + 1 := by
  rw [pcsBlocks_inl]
  exact Nat.add_le_add_right (Nat.div_le_div_right (Common.length_tagSplit_le x)) 1

/-! ## The transfer -/

section Transfer

variable {α β : Type}

/-- **The experiment of a deterministic adversary and a computation over leanPCS's calls**: the
adversary against the lazily sampled permutation from no edge, then `V` on its output over
`pcsCallsOverRandomPermutation` on the same permutation. -/
noncomputable def pcsDetRun (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp PcsCalls β) : ProbComp (α × β) := do
  let (z, perms, _) ← (simulateQ loggedPermDet A).run ([], [])
  let v ← (simulateQ pcsCallsOverRandomPermutation (V z)).run' perms
  return (z, v)

theorem pcsDetRun_eq (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp PcsCalls β) : pcsDetRun A V = pcsKit.detRun A V := by
  rw [pcsDetRun, pcsCallsOverRandomPermutation_eq]
  rfl

/-- **The transfer for any verifier over leanPCS's calls.** For a deterministic adversary `A` of
at most `Q` queries to `π` and `π⁻¹`, and a computation `V` over the calls that follows the duplex
discipline (`DuplexVm`) with at most `QV` permutation calls (`pcsBlocks`), every event of
`pcsDetRun A V` has probability at most that of the same event for some adversary `A'` of at most
`Q` queries to the two random oracles followed by `V`, plus `rpmError (Q + QV)`. -/
theorem pcsDetRun_le_rom (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp PcsCalls β) (hV : ∀ a, DuplexVm (V a) []) {Q QV : Nat}
    (hA : A.IsTotalQueryBound Q) (hVw : ∀ a, Common.QueryCostAtMost (V a) pcsBlocks QV)
    (Ev : α × β → Prop) :
    ∃ A' : OracleComp PcsCalls α, A'.IsTotalQueryBound Q ∧
      Pr{let z ← pcsDetRun A V}[Ev z] ≤
        Pr{let z ← (simulateQ PcsCalls.randomOracle A').run ∅ >>= romStepOf V}[Ev z] +
          rpmError (Q + QV) := by
  rw [pcsDetRun_eq]
  exact pcsKit.detRun_le_rom pcsKit_laws A V hV hA hVw Ev

/-- **An honest computation over leanPCS's calls in the two models**: if it follows the duplex
discipline with at most `N` permutation calls, every event has probabilities in the
random-permutation model and against the two random oracles within `rpmError N`. -/
theorem pcs_rpm_rom_close (X : OracleComp PcsCalls β) {N : Nat} (hd : DuplexVm X [])
    (hN : Common.QueryCostAtMost X pcsBlocks N) (p : β → Prop) :
    Pr{let v ← (simulateQ pcsCallsOverRandomPermutation X).run' []}[p v] ≤
        Pr{let v ← (simulateQ PcsCalls.randomOracle X).run' ∅}[p v] + rpmError N ∧
      Pr{let v ← (simulateQ PcsCalls.randomOracle X).run' ∅}[p v] ≤
        Pr{let v ← (simulateQ pcsCallsOverRandomPermutation X).run' []}[p v] + rpmError N := by
  rw [pcsCallsOverRandomPermutation_eq]
  exact pcsKit.rpm_rom_close pcsKit_laws X hd hN p

end Transfer

/-- **The hash evaluations a transcript of permutation queries holds**: the inputs (a message,
then its suffix byte) whose whole padded sponge path the transcript contains as a chain of forward
queries from the zero state, each with the 320-bit digest of the path's last answer. -/
def pcsEvaluations (T : PermutationTranscript) : List (Bytes × Digest320) := pcsKit.evaluations T

end LeanPcs

end
