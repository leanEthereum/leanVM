/-
  LeanVM.Guest.B1.Shift.ShiftKSpec

  `verify_shift`'s tree, re-chosen, decorated over a heap holding the Spec's states at its round records.
-/

module

public import LeanVM.Guest.B1.Shift.ShiftKSpecL
public import LeanVM.Guest.B1.Shift.ShiftKNode
public import LeanVM.Guest.B1.Shift.Placed
public import LeanVM.Guest.B1.VerifySub.FamKinds
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.B1.Tables.Kids.Loop9
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.B1.Whir.Finish
import LeanVM.Guest.KernelLit
import LeanVM.Parameters.Generator
import LeanVM.KernelRfl
import LeanVM.Guest.Bridge.Pair

/-!
# `verify_shift`, decorated

The re-choice (`vshU`, `vshNu`): `verify_shift`'s permutations' second cells (`vshD`) as their Spec's words, a tail
round's second cell as its permutation's from the state of the round its cursor names (`vshTail`).

`verify_shift` squeezes seven times from its token parameter: its chain's states are `sqIt k S`
(`vshRs_eq`, `vshSw_eq`), its challenges the words it stores into `r_w`. Its decoration (`vshSp`) names its chain's
tokens from `S`, the token it reads back from the last record the state after the rounds.

`vsh_kspec`: on a heap whose round records hold the Spec's states (`vshSt`), the re-chosen tree of a node whose
buffers hold `vshLay`'s words is decorated, its token parameter of state `S`, its returned token of the state after
the rounds.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Tables (recCell recCell_gen_pow path_atoms_all tokPos_of chainsSp_head chainsSp_lastE
  chainEndState otr_outOnly MemLay)

@[expose] public section

/-! ## The squeezes -/

/-- The state after `n` squeezes from `S`, nothing waiting. -/
def sqIt : ℕ → KeccakState → KeccakState
  | 0, S => S
  | n + 1, S => sqIt n (⟨S, []⟩ : Fs).perm

theorem squeezeN_nil : ∀ (n : ℕ) (S : KeccakState), (⟨S, []⟩ : Fs).squeezeN n =
    ((List.range n).map fun i => challengeOf (sqIt (i + 1) S), ⟨sqIt n S, []⟩)
  | 0, _ => rfl
  | n + 1, S => by
    rw [Fs.squeezeN, show (⟨S, []⟩ : Fs).squeeze =
        (challengeOf (⟨S, []⟩ : Fs).perm, ⟨(⟨S, []⟩ : Fs).perm, []⟩) from rfl,
      squeezeN_nil n, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

theorem shiftWordBits_eq : shiftWordBits = 7 := by decide

theorem vshRs_eq (S : KeccakState) : vshRs S = (List.range 7).map fun i => challengeOf (sqIt (i + 1) S) := by
  rw [vshRs, shiftWordBits_eq, squeezeN_nil]

theorem vshSw_eq (S : KeccakState) : vshSw S = ⟨sqIt 7 S, []⟩ := by
  rw [vshSw, shiftWordBits_eq, squeezeN_nil]

/-! ## The re-choice -/

/-- `verify_shift`'s permutations' second cells. -/
def vshD : List V := [.n 13, .n 16, .n 19, .n 22, .n 25, .n 28, .n 31]

/-- **The values re-chosen in `verify_shift`'s tree**: its permutations' second cells, the tail rounds'. -/
def vshU (g : FnId) : List V :=
  if g = fn_idx% «verify_shift» then vshD else if g = fn_idx% «opening_tail_round» then [.n 14] else []

theorem vshD_outOnly : outOnly vshD (fn% «verify_shift») = true := by decide +kernel

theorem vshU_outOnly : ∀ g fn, coreProgram.find? g = some fn → outOnly (vshU g) fn = true := by
  intro g fn hf
  unfold vshU
  split_ifs with h1 h2
  · subst h1
    rw [vsh_find, Option.some.injEq] at hf
    subst hf
    exact vshD_outOnly
  · subst h2
    rw [find_opening_tail_round, Option.some.injEq] at hf
    subst hf
    exact otr_outOnly
  · exact outOnly_nil fn

/-- **The state of the round whose cursor is `x`**: round `i < τ` reads at `cur·g^(2i)`. -/
noncomputable def vshTail (S : KeccakState) (xs out input prev : List E) (τ : ℕ) (cur x : E) : KeccakState :=
  open Classical in
  if h : ∃ i < τ, x = cur * gen ^ (2 * i) then vshSt S xs out input prev h.choose else zeroState

/-- **The Spec's words of the re-chosen values**: `verify_shift`'s chain's, a tail round's permutation's from its
cursor's round. -/
noncomputable def vshNu (S : KeccakState) (xs out input prev : List E) (τ : ℕ) (cur : E) (g : FnId) (σ : Val)
    (v : V) : E :=
  if g = fn_idx% «verify_shift» then specOut σ (fun _ => S) vshChains v
  else powCell (otrS (vshTail S xs out input prev τ cur (σ (.n 1))) (σ (.n 4)) (σ (.n 7))).perm

variable {S : KeccakState} {xs out input prev : List E}

theorem vshTail_eq {τ : ℕ} (hτ : τ < 2 ^ 62) {cur : E} (hc : cur ≠ 0) {i : ℕ} (hi : i < τ) :
    vshTail S xs out input prev τ cur (cur * gen ^ (2 * i)) = vshSt S xs out input prev i := by
  have he : ∃ j < τ, cur * gen ^ (2 * i) = cur * gen ^ (2 * j) := ⟨i, hi, rfl⟩
  unfold vshTail
  rw [dite_eq_left_of_eq_true (eq_true he)]
  obtain ⟨hj, e⟩ := he.choose_spec
  have := gen_pow_inj (by omega) (by omega) (mul_left_cancel₀ hc e)
  rw [show he.choose = i by omega]

/-! ## `verify_shift`'s body -/

theorem vsh_body' : (fn% «verify_shift»).body = vshPre ⧺ [.ret [.n 592, .n 595, .n 596, .n 599]] := by
  kernel_rfl

theorem vsh_params' : (fn% «verify_shift»).params = (List.range 8).map V.n := by decide +kernel

theorem vsh_calls : vshPre.filterMap Main.Stmt.callS =
    [(some (.n 445), fn_idx% «verify_shift_loop0», [.n 446, .n 2, .n 440, .n 3, .n 5, .n 7], [])] := by
  decide +kernel

theorem vsh_noDisp : vshPre.all Tables.noDispB = true := by decide +kernel

/-- The atoms of `verify_shift` its decoration reads: the challenges' stores, the records' pointers, the loop's
guard and counter. -/
def vshAtoms : List Atom :=
  [.load (.n 12) (.n 8) 0, .load (.n 15) (.n 8) 1, .load (.n 18) (.n 8) 2, .load (.n 21) (.n 8) 3,
    .load (.n 24) (.n 8) 4, .load (.n 27) (.n 8) 5, .load (.n 30) (.n 8) 6,
    .const (.n 444) (word 1 0), .add (.n 445) (.n 444) (.n 2), .const (.n 446) (word 1 0),
    .mul (.n 447) (.n 2) (.n 2), .mul (.n 448) (.n 447) (.n 2), .mul (.n 449) (.n 448) (.n 448),
    .mul (.n 450) (.n 440) (.n 449)]

theorem vsh_spine : ∀ a ∈ vshAtoms, a ∈ Bridge.spine (fn% «verify_shift»).body := by decide +kernel

/-- Only parameter `0` is a token value. -/
theorem vsh_params_tokB : (List.range (fn% «verify_shift»).params.length).all (fun i =>
    !guestTk fn_idx% «verify_shift» ((fn% «verify_shift»).params.getD i default) ||
      (i == 0 && (fn% «verify_shift»).params.getD i default == .n 0)) = true := by decide +kernel

/-- Only returned value `0` is a token value. -/
theorem vsh_rets_tokB : (List.range [V.n 592, .n 595, .n 596, .n 599].length).all (fun i =>
    !guestTk fn_idx% «verify_shift» ([V.n 592, .n 595, .n 596, .n 599].getD i default) ||
      (i == 0 && [V.n 592, .n 595, .n 596, .n 599].getD i default == .n 592)) = true := by decide +kernel

/-- Its copies copy no token; its token loads are the first record's store and the last record's read. -/
theorem vsh_atoms_tok : (B2C.lAtoms (fn% «verify_shift»).body).all (fun a => match a with
    | .copy x _ => !guestTk fn_idx% «verify_shift» x
    | .load x p off => !guestTk fn_idx% «verify_shift» x || (x == .n 32 && p == .n 440 && off == 0) ||
        (x == .n 592 && p == .n 450 && off == 0)
    | _ => true) = true := by decide +kernel

/-- Its chain: from the token parameter to the token stored into the first record. -/
theorem vsh_chainEnds : (vshChains.getD 0 []).head?.map PermSpec.tok = some (.n 0) ∧
    (vshChains.getD 0 []).getLast?.map PermSpec.t' = some (.n 32) := by decide +kernel

theorem vsh_toks_nodup : ((List.range vshChains.length).flatMap fun k => chainToks (vshChains.getD k [])).Nodup := by
  decide +kernel

theorem vsh_off : V.n 592 ∉ (List.range vshChains.length).flatMap fun k => chainToks (vshChains.getD k []) := by
  decide +kernel

theorem vsh_dataOk : dataOk vshChains (vshU fn_idx% «verify_shift») = true := by decide +kernel

theorem vshChains_length : vshChains.length = 1 := by decide +kernel

/-- `verify_shift`'s chain: seven squeezes. -/
def vshP (tok c d t' : ℕ) : PermSpec :=
  ⟨[], [.n 10, .n 10, .n 10, .n 10, .n 10, .n 10, .n 10, .n 11, .n 10], .n tok, .n c, .n d, .n t'⟩

theorem vshChains_eq : vshChains = [[vshP 0 12 13 14, vshP 14 15 16 17, vshP 17 18 19 20, vshP 20 21 22 23,
    vshP 23 24 25 26, vshP 26 27 28 29, vshP 29 30 31 32]] := by decide +kernel

theorem vshP_out (σ : Val) (tok c d t' : ℕ) (S : KeccakState) :
    (vshP tok c d t').out σ S = sqIt 1 S := rfl

theorem vshP_c (tok c d t' : ℕ) : (vshP tok c d t').c = .n c := rfl

theorem vshP_d (tok c d t' : ℕ) : (vshP tok c d t').d = .n d := rfl

/-- **`verify_shift`'s decoration off its chain**: the token read from the last record the state after the rounds. -/
noncomputable def vshDflt (S' : KeccakState) (v : V) : KeccakState := if v = .n 592 then S' else zeroState

/-! ## `verify_shift`'s tree -/

/-- **`verify_shift`'s honest node, re-chosen, is decorated** over a heap whose round records hold the Spec's states:
on an accepting run, its node valid at its arguments, its buffers' pointers `g^eW` (`r_w`), `g^eR` (the records)
holding `vshLay`'s words, the stream at `g^curE` and the run's point at `g^rhoE`; its token parameter of state `S`,
its returned token of the state after the rounds. -/
theorem vsh_kspec {rd : Reader} (hfree : rd.free = true) {τ : ℕ} (h0 : 0 < τ) (h28 : τ ≤ 28) {chis point : List E}
    {oc ic : List E × E} {s' : Fs}
    (hrun : RunsTo (verifyShift (chis.take τ) out input prev) ⟨S, []⟩ xs (point, oc, ic) s') (hchl : τ ≤ chis.length)
    {curE rhoE eW eR : ℕ} {tr : ℕ → E} (hx : ReadsAt rd (ofK (addressOfIndex curE)) xs)
    (hrho : ReadsAt rd (ofK (addressOfIndex rhoE)) point)
    (hm : MemLay rd (vshLay S xs chis out input prev τ (ofK (addressOfIndex curE)) tr eW eR))
    {σ : Val} {bufs : List ℕ} {ks : List Memory.Tree} {tok chi wd ow tb : E} {rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_shift» σ bufs ks).Valid coreProgram rd
      [tok, ofK (addressOfIndex curE), gen ^ τ, chi, wd, ofK (addressOfIndex rhoE), ow, tb] rets)
    (h8 : σ (.n 8) = ofK (addressOfIndex eW)) (h440 : σ (.n 440) = ofK (addressOfIndex eR))
    {Hx : K → KeccakState}
    (hH : ∀ j ≤ τ, Hx (recCell (ofK (addressOfIndex eR)) (6 * j)) = vshSt S xs out input prev j) :
    ∃ d, ∀ ins outs, ins 0 = S ∧ outs 0 = vshSt S xs out input prev τ →
      ((Memory.Tree.node fn_idx% «verify_shift» σ bufs ks).reout vshU
        (vshNu S xs out input prev τ (ofK (addressOfIndex curE)))).KSpec coreProgram guestTk Hx d ins outs := by
  set cur := ofK (addressOfIndex curE) with hcur
  set R := ofK (addressOfIndex eR) with hR
  set ν := vshNu S xs out input prev τ cur with hν
  have hv' := valid_reout (ν := ν) vshU_outOnly hfree _ hv
  rw [reout_node'] at hv' ⊢
  set σ' := reoutVal vshU ν fn_idx% «verify_shift» σ with hσ'
  obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hkv⟩ := hv
  rw [vsh_find, Option.some.injEq] at hf
  subst hf
  have hO : outOnly (vshU fn_idx% «verify_shift») (fn% «verify_shift») = true := vshU_outOnly _ _ vsh_find
  rw [vsh_params'] at hp
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hp
  obtain ⟨-, -, p2, -, -, p5, -, -⟩ := hp
  -- the body's facts
  have A : ∀ a ∈ vshAtoms, a.Holds rd σ := fun a ha => hes (.atom a) (Bridge.spine_on_path _ hw a (vsh_spine a ha))
  have keep : ∀ v, v ∉ vshD → σ' v = σ v := fun v hv => reoutVal_eq (by simpa [vshU] using hv)
  -- the challenges stored into `r_w`
  have hRs := vshLay_rw hm
  have hs : ∀ i < 7, LoadHolds rd (σ (.n 8)) i (σ (.n (12 + 3 * i))) := by
    intro i hi
    interval_cases i
    · exact A (.load (.n 12) (.n 8) 0) (by simp [vshAtoms])
    · exact A (.load (.n 15) (.n 8) 1) (by simp [vshAtoms])
    · exact A (.load (.n 18) (.n 8) 2) (by simp [vshAtoms])
    · exact A (.load (.n 21) (.n 8) 3) (by simp [vshAtoms])
    · exact A (.load (.n 24) (.n 8) 4) (by simp [vshAtoms])
    · exact A (.load (.n 27) (.n 8) 5) (by simp [vshAtoms])
    · exact A (.load (.n 30) (.n 8) 6) (by simp [vshAtoms])
  have hc : ∀ i < 7, σ (.n (12 + 3 * i)) = challengeOf (sqIt (i + 1) S) := by
    intro i hi
    have hl : LoadHolds rd (ofK (addressOfIndex eW)) i ((vshRs S).getD i 0) := by
      rw [List.getD_eq_getElem _ _ (by rw [vshRs_length]; exact hi)]
      exact hRs i (by rw [vshRs_length]; exact hi)
    rw [vshRs_eq, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range] at hl
    have h' := hs i hi
    rw [h8] at h'
    exact loadHolds_unique h' hl
  -- the chain's words
  have hd : ChainsData σ' (fun _ => S) vshChains := by
    refine chainsData_reoutVal vsh_dataOk (fun v hv => by simp [hν, vshNu]) fun q hq hu => ?_
    rw [vshChains_eq] at hq
    simp only [specWords, specWordsFrom, chainSpecWords, vshP_out, vshP_c, vshP_d, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    simp only [vshU, ↓reduceIte, vshD, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (simp at hu; done)
      | exact hc 0 (by norm_num)
      | exact hc 1 (by norm_num)
      | exact hc 2 (by norm_num)
      | exact hc 3 (by norm_num)
      | exact hc 4 (by norm_num)
      | exact hc 5 (by norm_num)
      | exact hc 6 (by norm_num)
  set sp := chainsSpOf σ' (fun _ => S) vshChains (vshDflt (vshSt S xs out input prev τ)) with hsp_def
  have hsp : ChainsSp sp σ' (fun _ => S) vshChains := chainsSp_of _ vsh_toks_nodup
  obtain ⟨e0, l0⟩ := vsh_chainEnds
  have s0 : sp (.n 0) = S := chainsSp_head hsp (by rw [vshChains_length]; norm_num) e0
  have s32 : sp (.n 32) = vshSt S xs out input prev 0 := by
    rw [chainsSp_lastE hsp (by rw [vshChains_length]; norm_num) l0, vshChains_eq, vshSt_zero, vshSw_eq]
    simp only [List.getD_cons_zero, chainEndState, vshP_out]
    rfl
  have s592 : sp (.n 592) = vshSt S xs out input prev τ := by
    rw [hsp_def, chainsSpOf_off _ vsh_off]; simp [vshDflt]
  -- the decoration
  refine Tree.KSpec.of_nodeP hv' (verify_shift_knode vsh_keep_guest vsh_tok_guest hd hsp)
    (fun ins outs => ins 0 = S ∧ outs 0 = vshSt S xs out input prev τ) fun fn' es' vs' hf' hw' => ?_
  rw [vsh_find, Option.some.injEq] at hf'
  subst hf'
  rw [walk_reout hO, hw, Memory.Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  have hvs : vs = [.n 592, .n 595, .n 596, .n 599] := by
    rw [vsh_body', walk_flat σ _ vshPre vsh_flat (vsh_dispOk σ), Memory.Out.ret.injEq] at hw
    exact hw.2.symm
  have hat := path_atoms_all hw vsh_atoms_tok
  have m447 : σ (.n 447) = σ (.n 2) * σ (.n 2) := A (.mul (.n 447) (.n 2) (.n 2)) (by simp [vshAtoms])
  have m448 : σ (.n 448) = σ (.n 447) * σ (.n 2) := A (.mul (.n 448) (.n 447) (.n 2)) (by simp [vshAtoms])
  have m449 : σ (.n 449) = σ (.n 448) * σ (.n 448) := A (.mul (.n 449) (.n 448) (.n 448)) (by simp [vshAtoms])
  have m450 : σ (.n 450) = σ (.n 440) * σ (.n 449) := A (.mul (.n 450) (.n 440) (.n 449)) (by simp [vshAtoms])
  have e450 : σ (.n 450) = R * gen ^ (6 * τ) := by rw [m450, m449, m448, m447, p2, h440]; ring
  refine ⟨fun ins outs hio => ⟨fun i p hp ht => ?_, fun i p hp ht => ?_⟩, fun x y hx ht => ?_,
    fun x p off hx ht => ?_, fun ck k' hck htk => ?_⟩
  · obtain ⟨rfl, rfl⟩ := tokPos_of vsh_params_tokB hp ht
    rw [s0, hio.1]
  · rw [hvs] at hp
    obtain ⟨rfl, rfl⟩ := tokPos_of vsh_rets_tokB hp ht
    rw [s592, hio.2]
  · have := hat _ hx
    simp only [ht, Bool.not_true] at this
    exact absurd this Bool.false_ne_true
  · have := hat _ hx
    simp only [ht, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · rw [s32, keep _ (by decide), h440, ← hH 0 (Nat.zero_le _)]
      rfl
    · rw [s592, keep _ (by decide), e450, recCell_gen_pow, Nat.add_zero, hH τ le_rfl]
  · -- the loop
    rw [reoutKids_eq_map, List.zip_map_right] at hck
    obtain ⟨⟨c1, k0⟩, hmem, he⟩ := List.mem_map.mp hck
    simp only [Prod.map, id, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hkn, hkv0⟩ := kidsValid_zip hkv hmem htk
    have hc1 := (List.of_mem_zip hmem).1
    rw [calls_of_walk_flat vsh_find vsh_body' vsh_flat (vsh_dispOk σ) _ es _ vsh_find hw, flatCalls,
      Tables.filterMap_callSF vsh_noDisp, vsh_calls] at hc1
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc1
    subst hc1
    have c446 : σ (.n 446) = word 1 0 := A (.const (.n 446) (word 1 0)) (by simp [vshAtoms])
    simp only [Main.mkCall, List.map_cons, List.map_nil] at hkv0 hkn
    rw [c446, word_one, p2, h440, p5, ← pow_zero gen] at hkv0
    -- the rounds' memory
    obtain ⟨ms, I, hml, rfl, hpt, -, -⟩ := vsh_inv hrun
    have hτl : (chis.take τ).length = τ := by simp; omega
    rw [hτl] at hml
    have hfl : (ms.flatMap (fun m ↦ [m.1, m.2])).length = 2 * τ := by
      rw [show (ms.flatMap fun m ↦ [m.1, m.2]).length = 2 * ms.length from by
        induction ms with
        | nil => rfl
        | cons m ms _ => simp; ring, hml]
    have hMs : vshMs (ms.flatMap (fun m ↦ [m.1, m.2]) ++ [I]) τ = ms := by
      rw [vshMs_flat ms [I] (n := τ) (by omega), List.take_of_length_le (by omega)]
    set xs := ms.flatMap (fun m ↦ [m.1, m.2]) ++ [I] with hxs
    have hpt' : point = (vshRun S xs out input prev τ).1 := by unfold vshRun; rw [hMs]; exact hpt
    have hc0 : cur ≠ 0 := by rw [hcur]; exact Whir.ofK_ne_zero (pow_ne_zero _ g_ne_zero)
    have hν' : ∀ i < τ, ∀ σ1 : Val, σ1 (.n 1) = cur * gen ^ (2 * i) → σ1 (.n 4) = xs.getD (2 * i) 0 →
        σ1 (.n 7) = xs.getD (2 * i + 1) 0 → ν fn_idx% «opening_tail_round» σ1 (.n 14) =
          powCell (otrS (vshSt S xs out input prev i) (xs.getD (2 * i) 0) (xs.getD (2 * i + 1) 0)).perm := by
      intro i hi σ1 e1 e4 e7
      simp only [hν, vshNu, show fn_idx% «opening_tail_round» ≠ fn_idx% «verify_shift» from by decide,
        ↓reduceIte, e1, e4, e7, vshTail_eq (by omega) hc0 hi]
    have hcur' : ∀ i < τ, LoadHolds rd (R * gen ^ (6 * i)) 1 (cur * gen ^ (2 * i)) := by
      intro i hi
      have h := vshLay_rec hm (j := i) (by omega)
      have := h 1 (by simp [vshRecW])
      simpa [vshRecW] using this
    have hx' : ∀ i < 2 * τ, LoadHolds rd cur i (xs.getD i 0) := by
      intro i hi
      have hlen : i < xs.length := by
        rw [hxs, List.length_append, hfl, List.length_singleton]; omega
      rw [List.getD_eq_getElem _ _ hlen]
      exact hx i hlen
    have hr' : ∀ i < τ, LoadHolds rd (ofK (addressOfIndex rhoE) * gen ^ i) 0
        (otrS (vshSt S xs out input prev i) (xs.getD (2 * i) 0) (xs.getD (2 * i + 1) 0)).squeeze.1 := by
      intro i hi
      rw [loadHolds_mul_gen_pow, Nat.add_zero, ← vsh_rStep]
      have hlen : i < point.length := by rw [hpt', vshRun_length]; exact hi
      have hl : LoadHolds rd (ofK (addressOfIndex rhoE)) i (point.getD i 0) := by
        rw [List.getD_eq_getElem _ _ hlen]; exact hrho i hlen
      rwa [hpt', vshRun_getD S xs out input prev τ hi] at hl
    obtain ⟨dd, hdd⟩ := vl_kspec vshU_outOnly hfree (by simp [vshU]) (by simp [vshU]) (by simp [vshU])
      (w := fun i => xs.getD i 0) hν' hcur' hx' hr' (fun i _ => vsh_tStep i) hH (τ - 1) 0 k0 (by omega) hkn hkv0
    exact ⟨dd, hdd _ _⟩

end
end LeanVM.Guest.B1
