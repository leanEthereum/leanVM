module

public import LeanVM.Pcs.Zk.Step.RunIdealAnnounce
public import LeanVM.Pcs.Zk.Step.MerkleWalk

/-!
# The run against the ideal opening: the batching challenge

The step S3 of `run_le_ideal` (`sample_step_proved`): the script's first `sample`, at the start of
an opening from a seed that the simulator holds, is one call of `π` at the duplex input of the
seed with no scalar waiting, and with the invariant of the simulator after it the challenge is not
zero and the opening starts fresh.

* `sample_run`: the step is that call, the challenge and the opening's run read from its answer.
* `squeezeLike_duplexInput`, `duplexInput_keep`: the duplex input of a sponge with no scalar
  waiting is squeeze-like and keeps the last nine lanes of the state.
* `simKey_of_lastByte`: an input whose capacity only rooted states of its last byte of the rate
  share pads no message, so the simulator asks `F` at it.
* `samplePost_of_simInv`: what the invariant of the simulator gives after the call.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

namespace Sample

open Announce

/-! ## The step as one call of `π` -/

/-- **The script's first `sample` at the start of an opening is one call of `π`**, at the duplex
input of the seed with no scalar waiting: the challenge is that of the answer, and the opening's
run goes on from it (`sampledDriver`). -/
theorem sample_run (choice : ZeroKnowledgeChoice) (g : GameState choice.n)
    {levels : Array (Array Digest320)} {commitment : Commitment} {p : Vector E choice.n} {v : E}
    {z : List E} {seed : KeccakState}
    (hd : g.driver = openDriver choice.n choice.logInvRate levels commitment p v z seed) :
    (gameMove choice (.iop .sample)).run g =
      (fun state : KeccakState ↦ ((challengeOf state,
        { g with driver := sampledDriver g.driver (challengeOf state) state }) :
          GMove.Answer (GMove.iop (n := choice.n) .sample) × GameState choice.n)) <$>
        lazyOps.perm (duplexInput ⟨seed, [], none⟩) := by
  obtain ⟨k', hk⟩ : ∃ k', LeanPcs.verifyWhir (zkLevels choice.n choice.logInvRate) (choice.n + 2)
      (Zk.point p).toList v z commitment.oodValue = VerifierProgram.sample k' := ⟨_, rfl⟩
  show (fun y ↦ (y.1, { g with driver := y.2 })) <$>
    (driveLazy lazyOps proverFuel (fun _ ↦ (0, [])) .sample).run g.driver = _
  rw [hd, openDriver, hk, driveLazy_sample]
  simp only [squeeze, duplex, bind_pure_comp, Functor.map_map, sampledDriver]

/-! ## The duplex input of the seed -/

/-- The duplex input of a sponge keeps the last nine lanes of its state. -/
theorem duplexInput_keep (sp : Sponge) :
    ∀ i : Fin 25, 16 ≤ i.val → (duplexInput sp)[i] = sp.state[i] := by
  intro i hi
  rw [Fin.getElem_fin, duplexInput, Vector.getElem_ofFn]
  simp only [show ¬i.val < 16 by omega, ↓reduceIte]
  exact lane_eq_getElem _ _ i.isLt

/-- The duplex input of a sponge with no scalar waiting is squeeze-like. -/
theorem squeezeLike_duplexInput (seed : KeccakState) :
    SqueezeLike (state320Equiv (duplexInput ⟨seed, [], none⟩)) := by
  intro i hi
  rw [state320Equiv.symm_apply_apply, lane_eq_getElem _ _ (by omega), duplexInput,
    Vector.getElem_ofFn]
  simp [pendingLanes, hi]

/-- The duplex input of a sponge has the last rate lane of its state. -/
theorem lastRate_duplexInput (sp : Sponge) :
    lastRate (state320Equiv (duplexInput sp)) = lastRate (state320Equiv sp.state) := by
  rw [lastRate, lastRate, state320Equiv.symm_apply_apply, state320Equiv.symm_apply_apply,
    lane_eq_getElem _ _ (by norm_num), lane_eq_getElem _ _ (by norm_num)]
  exact duplexInput_keep sp ⟨16, by norm_num⟩ (by norm_num)

/-- Two states of the same last nine lanes, as `state320_keep` reads them. -/
theorem keep_of_lanes {a b : KeccakState}
    (h : ∀ i, 16 ≤ i → i < 25 → Keccak.lane a i = Keccak.lane b i) :
    ∀ i : Fin 25, 16 ≤ i.val → a[i] = b[i] := by
  intro i hi
  have h' := h i.val hi i.isLt
  rwa [lane_eq_getElem _ _ i.isLt, lane_eq_getElem _ _ i.isLt] at h'

/-! ## An input that pads no message -/

/-- Two states of one last rate lane have the same last byte of the rate. -/
theorem lastByte_of_lastRate {a b : Common.KState320} (h : lastRate a = lastRate b) :
    a.1.2[95] = b.1.2[95] := by
  have ha := state320_fst_snd (state320Equiv.symm a) 95 (by norm_num)
  have hb := state320_fst_snd (state320Equiv.symm b) 95 (by norm_num)
  rw [state320Equiv.apply_symm_apply] at ha hb
  rw [lastRate, lastRate, lane_eq_getElem _ _ (by norm_num),
    lane_eq_getElem _ _ (by norm_num)] at h
  rw [ha, hb]
  exact congrArg (fun w ↦ (wordBytes w).getD 7 0) h

/-- **An input whose capacity only rooted states of its last byte of the rate share pads no
message**: the last byte of the block from such a rooted state is zero, and that of a padded
message is not. So the simulator asks `F` at the input. -/
theorem simKey_of_lastByte {s : RomSim} {x : Common.KState320}
    (h : ∀ r ∈ s.chains, r.1.2 = x.2 → r.1.1.2[95] = x.1.2[95]) : simKey s x = .inr x := by
  refine simKey_of_unpad_none fun r β hch ↦ ?_
  have hch' : s.chains.find? (fun p ↦ decide (p.1.2 = x.2)) = some (r, β) := hch
  have hcap := List.find?_some hch'
  simp only [decide_eq_true_eq] at hcap
  have hb : x.1.2[95] = r.1.2[95] := (h (r, β) (List.mem_of_find?_eq_some hch') hcap).symm
  cases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with
  | none => rfl
  | some m =>
    exact absurd (Common.keccakNF320_blockTo r x hb) (Common.not_keccakNF320_of_pad m β _
      ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm))

/-! ## What the invariant gives after the call -/

/-- **After the call of the opening's first challenge, with the invariant of the simulator**: if
the simulator holds the seed and answers the duplex input of the seed by `y`, then the challenge
of `y` is not zero, and the opening starts fresh from `y` at every scalar that no edge has in the
first three lanes of its input. -/
theorem samplePost_of_simInv {s : RomSim} {c : RomCache} {seed : KeccakState} {y : Common.KState320}
    (hinv : SimInv s c) (hseed : SeedAt s seed)
    (hy : Common.forwardLookup s.edges (state320Equiv (duplexInput ⟨seed, [], none⟩)) = some y) :
    challengeOf (state320Equiv.symm y) ≠ 0 ∧
      ∀ g, (∀ e ∈ s.edges, headOf e.1 ≠ g) → FreshStartAt s c (state320Equiv.symm y) g := by
  obtain ⟨h1, h2, h3, h4⟩ := hinv
  obtain ⟨xs, hxs, hes⟩ := hseed
  have hsq := squeezeLike_duplexInput seed
  have hkeep := state320_keep (duplexInput ⟨seed, [], none⟩) seed
    (duplexInput_keep ⟨seed, [], none⟩)
  have hlast := lastRate_duplexInput ⟨seed, [], none⟩
  have hc : c (.inr (state320Equiv (duplexInput ⟨seed, [], none⟩))) = some y :=
    h3 _ y hy hsq fun r hr hcap ↦
      (h2 xs _ hes (Or.inr hxs) r hr (hcap.trans hkeep.1)).trans hlast.symm
  refine ⟨h4 _ y hc hsq, fun g hg x hlanes hhead ↦ ?_⟩
  have hnone : Common.forwardLookup s.edges x = none := by
    cases hl : Common.forwardLookup s.edges x with
    | none => rfl
    | some y' => exact absurd hhead (hg (x, y') (mem_of_forwardLookup _ _ _ hl))
  have hxy : x.2 = y.2 ∧ x.1.2[95] = y.1.2[95] := by
    have h := state320_keep (state320Equiv.symm x) (state320Equiv.symm y) (keep_of_lanes hlanes)
    rwa [state320Equiv.apply_symm_apply, state320Equiv.apply_symm_apply] at h
  have hkey : simKey s x = .inr x := simKey_of_lastByte fun r hr hcap ↦
    (lastByte_of_lastRate (h2 _ y hy (Or.inl hsq) r hr (hcap.trans hxy.1))).trans hxy.2.symm
  refine ⟨hnone, hkey, ?_⟩
  by_contra hne
  exact h1 x hne hnone

end Sample

open Announce Sample

/-! ## The batching challenge -/

/-- **The batching challenge.** From states of size `N` with the invariant of the simulator, the
opening's run at its start from a seed that the simulator holds, the script's first `sample`
leaves what `SamplePost` says but with probability `invErr N 1`. -/
theorem sample_step_proved {choice : ZeroKnowledgeChoice} {N : Nat} (st : GState choice.n)
    (levels : Array (Array Digest320)) (commitment : Commitment) (p : Vector E choice.n) (v : E)
    (z : List E) (seed : KeccakState)
    (hd : st.1.driver = openDriver choice.n choice.logInvRate levels commitment p v z seed)
    (hseed : SeedAt st.2.1 seed) (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2) :
    Pr{let w ← (gameEnv plainBase choice (.iop .sample)).run st}[¬SamplePost choice N st w] ≤
      ENNReal.ofReal (invErr N 1) := by
  have hcost := sampleMove_cost choice st.1
  have hsz := sized3_runS _ hcost hs
  have hsim := simInv_kept _ hcost hs hinv
  rw [gameEnv_run, prEvent_map]
  refine (prEvent_mono_of_support _ _ _ fun r hr hpost hinv' ↦ hpost ?_).trans hsim
  have hsize := hsz r hr
  rw [sample_run choice st.1 hd, runS_map] at hr
  simp only [support_map, Set.mem_image] at hr
  obtain ⟨u, hu, rfl⟩ := hr
  have hu' : u ∈ support (runR (lazyOps.perm (duplexInput ⟨seed, [], none⟩)) st.2.1 st.2.2) := hu
  obtain ⟨hle, -, y, hy, huy⟩ := mem_support_runR_perm hu'
  obtain ⟨xs, hxs, hes⟩ := hseed
  obtain ⟨h0, hfresh⟩ := samplePost_of_simInv hinv' ⟨xs, hxs, hle _ _ hes⟩ hy
  refine ⟨u.1.1, rfl, ?_, rfl, hsize, hinv', ?_⟩
  · rw [huy]
    exact h0
  · rw [huy]
    exact hfresh

end LeanPcs.Zk

end
