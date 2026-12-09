/-
  LeanVM.Guest.B1.Tables.VtLoopKSpec

  The table sumcheck's loop, re-chosen, decorated over a heap holding the Spec's sponge states at its round records.
-/

module

public import LeanVM.Guest.B1.Common.KSpecNode
public import LeanVM.Guest.B1.Tables.VtKNode
public import LeanVM.Guest.B1.Tables.VtLoopKeccakT
public import LeanVM.Guest.B1.VerifySub.FamKinds
public import LeanVM.Guest.CoreMode.Fam.RefKinds
import LeanVM.Guest.B1.Tables.Kids.Loop10
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.KernelLit
import LeanVM.Guest.Bridge.Pair
import LeanVM.Guest.Value.FieldBits

/-!
# The table sumcheck's loop over a heap

Round `j`'s iteration loads round record `j`'s token at `R·g^(3j)` (`recCell R (3j)`), permutes once and stores its
output's token into record `j + 1`. On a heap whose record cells hold the Spec's sponge states (`H.zcS`), every
iteration of the re-chosen loop is decorated on its own (`NodeKH`): its chain from the state of the record it loads,
its output the state of the next (`l10_out`).

* `VtL0K H rd R`: an iteration's node: its path on the memory, the Spec's challenge (`VtHonest.L0Q`), its records at
  `R`, its counter `g^j` below the round count, its output the state after round `j`. `l10_everyK`: every node of
  the loop's tree from round `j` on.
* `l0K_nodeKH`: such a node, re-chosen, is `NodeKH`. `vt_loop_kspec`: the loop's re-chosen tree is decorated over
  the heap, whatever the states of its parameters and returns.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec

@[expose] public section

/-! ## Cells -/

/-- **The cell a load through `R` at offset `i` reads.** -/
def recCell (R : E) (i : ℕ) : K := R.limb 0 * addressOfIndex i

theorem recCell_gen_pow (R : E) (j k : ℕ) : (R * gen ^ j).limb 0 * addressOfIndex k = recCell R (j + k) := by
  rw [gen_pow_eq_ofK, limb0_mul_ofK, recCell, mul_assoc, Parameters.addressOfIndex, Parameters.addressOfIndex,
    Parameters.addressOfIndex, ← pow_add]

/-! ## The loop's facts -/

variable {H : VtHonest} {rd : Reader} {R Kp cur0 : E}

/-- **An iteration's output is the state after its round**: at the counter `g^j`, its records at `R` and the stream
at `cur0` the honest ones. -/
theorem l10_out (hR : ReadsAt rd R (zcRoundsW (fun _ ↦ 0) H.Sz H.target cur0 H.xsR H.n))
    (hX : ReadsAt rd cur0 H.xsR) (hxl : H.xsR.length = 3 * H.n) {j : ℕ} (hj : j < H.n) {σ : Val}
    {es : List Memory.Ev} {vs : List V} (h0 : σ (.n 0) = gen ^ j) (h2 : σ (.n 2) = R)
    (hw : walk σ (fn% «verify_tables_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    vtL0P.out σ (H.zcS j) = H.zcS (j + 1) := by
  obtain ⟨l9, l13, l16, l19, -, -, -⟩ := l10_facts hw hes
  rw [h2, h0, ← pow_mul, mul_comm j 3] at l9
  have r := zcRoundsW_reads hR j hj.le
  have v9 := loadHolds_unique l9 (tb_load_of r (k := 1) (by simp [zcRecW_len]))
  simp only [zcRecW, List.getD_cons_succ, List.getD_cons_zero] at v9
  rw [v9] at l13 l16 l19
  have hx : ∀ k < 3, LoadHolds rd (cur0 * gen ^ (3 * j)) k (H.xsR.getD (3 * j + k) 0) := fun k hk => by
    rw [loadHolds_mul_gen_pow, List.getD_eq_getElem _ _ (by omega)]
    exact hX _ (by omega)
  have v13 := loadHolds_unique l13 (hx 0 (by norm_num))
  have v16 := loadHolds_unique l16 (hx 1 (by norm_num))
  have v19 := loadHolds_unique l19 (hx 2 (by norm_num))
  simp only [VtHonest.zcS, zcRec, absorb3_nil, Fs.squeeze, PermSpec.out, PermSpec.pend, vtL0P, List.map_cons,
    List.map_nil, v13, v16, v19, Nat.add_zero]
  rfl

/-- **What an iteration's node gives its decoration**: the loop's function, the Spec's challenge on a path on the
memory, its records at `R`, its counter `g^j` below the round count, its output the state after round `j`. -/
def VtL0K (H : VtHonest) (rd : Reader) (R : E) (g : FnId) (σ : Val) : Prop :=
  g = fn_idx% «verify_tables_loop0» ∧ H.L0Q rd g σ ∧ σ (.n 2) = R ∧
    ∃ j < H.n, σ (.n 0) = gen ^ j ∧ vtL0P.out σ (H.zcS j) = H.zcS (j + 1)

/-- **Every iteration gives its decoration its facts**: the loop's tree from round `j` on, `d + 1` rounds left
(`l10_every`). -/
theorem l10_everyK (hR : ReadsAt rd R (zcRoundsW (fun _ ↦ 0) H.Sz H.target cur0 H.xsR H.n))
    (hK : ReadsAt rd Kp (zcRkW H.Sz H.target H.xsR H.n)) (hX : ReadsAt rd cur0 H.xsR)
    (hxl : H.xsR.length = 3 * H.n) (hn : H.n < 2 ^ 64 - 1) {tabs P : E} :
    ∀ (d j : ℕ) (t : Memory.Tree) {rets : List E}, j + d + 1 = H.n → t.name = fn_idx% «verify_tables_loop0» →
      t.Valid coreProgram rd [gen ^ j, gen ^ H.n, R, tabs, Kp, P] rets → t.Every (VtL0K H rd R) := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn' hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hk⟩ := hv
    simp only [Memory.Tree.name] at hn'
    subst hn'
    rw [find_l10, Option.some.injEq] at hf
    subst hf
    rw [l10_fn.1] at hp
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
    have hq : VtL0K H rd R fn_idx% «verify_tables_loop0» σ :=
      ⟨rfl, fun _ => ⟨⟨es, vs, hw, hes⟩, l10_challenge hR hK hX hxl (j := j) (by omega) (by omega) p0 p2 p4 hw hes⟩,
        p2, j, by omega, p0, l10_out hR hX hxl (by omega) p0 p2 hw hes⟩
    obtain ⟨-, -, -, -, -, e44, e46⟩ := l10_facts hw hes
    rw [calls_of_walk_flat find_l10 (by rw [l10_fn.2, l10Body_eq]) l10_flat
      (fun s hs => dispOk_of_noDisp (List.all_eq_true.mp l10_noDisp s hs)) _ es vs find_l10 hw, flatCalls,
      filterMap_callSF l10_noDisp, l10_calls] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    rw [Memory.Tree.every_node]
    refine ⟨hq, ?_⟩
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Memory.Tree.EveryKids, Memory.Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases h44 : σ (.n 44) = 0
      · simp only [h44, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
        exact Memory.Tree.every_phantom
      · simp only [h44, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e46, p0, ← pow_succ, p1, p2, p3, p4, p5] at hkv
        first
          | exact ih (j + 1) k (by omega) hkn hkv
          | exact absurd (by
              rw [e44, p0, p1, ← pow_succ, show j + 1 = H.n by omega]; exact e_add_eq_zero_iff.mpr rfl) h44
    · exact hk.2.2.elim

/-! ## An iteration over a heap -/

/-- The loop's parameters are no token values. -/
theorem l10_params_tok : ∀ p ∈ (fn% «verify_tables_loop0»).params,
    guestTk fn_idx% «verify_tables_loop0» p = false := by decide +kernel

/-- The loop returns no token value. -/
theorem l10_rets_tok : ∀ i, guestTr fn_idx% «verify_tables_loop0» i = false := by
  have h : trS EndExec.sigOf fn_idx% «verify_tables_loop0» = 0 := by decide +kernel
  intro i
  simp only [trOf, h, Nat.zero_testBit]

/-- The loop's copies copy no token; its token loads are the record's two. -/
theorem l10_atoms_tok : (B2C.lAtoms (fn% «verify_tables_loop0»).body).all (fun a => match a with
    | .copy x _ => !guestTk fn_idx% «verify_tables_loop0» x
    | .load x p off => !guestTk fn_idx% «verify_tables_loop0» x || (x == .n 11 && p == .n 8 && off == 0) ||
        (x == .n 26 && p == .n 8 && off == 3)
    | _ => true) = true := by decide +kernel

/-- The atoms giving the record's pointer are on the loop's spine. -/
theorem l10_ptr_spine : ∀ a ∈ [Atom.mul (.n 6) (.n 0) (.n 0), .mul (.n 7) (.n 6) (.n 0), .mul (.n 8) (.n 2) (.n 7)],
    a ∈ Bridge.spine (fn% «verify_tables_loop0»).body := by decide +kernel

/-- Every atom of a path satisfies a predicate every atom of the body does. -/
theorem path_atoms_all {ss : List Stmt} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ ss = .ret es vs) {p : Atom → Bool} (h : (B2C.lAtoms ss).all p = true) :
    ∀ a, Memory.Ev.atom a ∈ es → p a = true := fun a ha =>
  List.all_eq_true.mp h a (B2C.walk_atoms ss (by rw [hw]; exact ha))

/-- The chain's two tokens are distinct. -/
theorem vtL0_toks_nodup : ((List.range vtLoop0Chains.length).flatMap fun k =>
    chainToks (vtLoop0Chains.getD k [])).Nodup := by decide +kernel

/-- **A re-choice agreeing with `vtL0U`, `H.l0Nu` at the loop.** -/
def L0Agree (H : VtHonest) (U : FnId → List V) (ν : FnId → Val → V → E) : Prop :=
  U fn_idx% «verify_tables_loop0» = vtL0U fn_idx% «verify_tables_loop0» ∧
    ∀ σ, ν fn_idx% «verify_tables_loop0» σ = H.l0Nu fn_idx% «verify_tables_loop0» σ

theorem reoutVal_l0 {U : FnId → List V} {ν : FnId → Val → V → E} (hA : L0Agree H U ν) (σ : Val) :
    reoutVal U ν fn_idx% «verify_tables_loop0» σ = reoutVal vtL0U H.l0Nu fn_idx% «verify_tables_loop0» σ := by
  funext v
  simp only [reoutVal, hA.1, hA.2]

/-- **An iteration, re-chosen, is decorated on its own over a heap** whose round records hold the Spec's states. -/
theorem l0K_nodeKH {Hx : K → KeccakState} {U : FnId → List V} {ν : FnId → Val → V → E} (hA : L0Agree H U ν)
    (hn : H.n < 2 ^ 64 - 1) (hH : ∀ j ≤ H.n, Hx (recCell R (3 * j)) = H.zcS j) {g : FnId} {σ : Val}
    (hq : VtL0K H rd R g σ) : NodeKH coreProgram guestTk Hx g (reoutVal U ν g σ) := by
  obtain ⟨rfl, hQ, h2, j, hj, h0, hout⟩ := hq
  rw [reoutVal_l0 hA]
  obtain ⟨⟨es, vs, hw, hes⟩, h24⟩ := hQ rfl
  have hO := vtL0U_outOnly _ _ find_l10
  set σ' := reoutVal vtL0U H.l0Nu fn_idx% «verify_tables_loop0» σ with hσ'
  have hkeep : ∀ v, v ≠ .n 25 → σ' v = σ v := fun v hv => reoutVal_eq (by simp [vtL0U, hv])
  have hS : H.l0S σ = fun _ => H.zcS j := by
    funext; simp only [VtHonest.l0S, h0, Memory.logG_gen_pow (by omega : j < 2 ^ 64 - 1)]
  have hd : ChainsData σ' (H.l0S σ) vtLoop0Chains :=
    chainsData_reoutVal vtL0_dataOk (fun _ _ => rfl) fun q hq hu => by
      rw [vtLoop0Chains_eq] at hq
      simp only [specWords, specWordsFrom, chainSpecWords, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl
      · exact h24
      · exact absurd (by simp [vtL0U, vtL0P]) hu
  set sp := chainsSpOf σ' (H.l0S σ) vtLoop0Chains (fun _ => zeroState) with hsp_def
  have hsp : ChainsSp sp σ' (H.l0S σ) vtLoop0Chains := chainsSp_of _ vtL0_toks_nodup
  have h11 : sp (.n 11) = H.zcS j := by
    have := (hsp 0 (by rw [vtLoop0Chains_eq]; simp)).1 vtL0P (by simp [vtLoop0Chains_eq])
    exact this.trans (by rw [hS])
  have h26 : sp (.n 26) = H.zcS (j + 1) := by
    have := (hsp 0 (by rw [vtLoop0Chains_eq]; simp)).2
    simp only [vtLoop0Chains_eq, List.getElem_cons_zero, ChainSp] at this
    rw [show (.n 26 : V) = vtL0P.t' from rfl, this.1, hS,
      PermSpec.out_eq_of_msgs fun v hv => hkeep v (by simp [vtL0P, PermSpec.msgs] at hv; rcases hv with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hout]
  refine ⟨sp, verify_tables_loop0_knode vtL0_keep_guest vtL0_tok_guest hd hsp, fun fn es' vs' hf hw' => ?_⟩
  rw [find_l10, Option.some.injEq] at hf
  subst hf
  rw [walk_reout hO, hw] at hw'
  obtain ⟨rfl, rfl⟩ := Memory.Out.ret.inj hw'
  have hat := path_atoms_all hw l10_atoms_tok
  have hp8 : σ (.n 8) = R * gen ^ (3 * j) := by
    have m := fun a ha => hes (.atom a) (Bridge.spine_on_path _ hw a (l10_ptr_spine a ha))
    have m6 : σ (.n 6) = σ (.n 0) * σ (.n 0) := m (.mul (.n 6) (.n 0) (.n 0)) (by simp)
    have m7 : σ (.n 7) = σ (.n 6) * σ (.n 0) := m (.mul (.n 7) (.n 6) (.n 0)) (by simp)
    have m8 : σ (.n 8) = σ (.n 2) * σ (.n 7) := m (.mul (.n 8) (.n 2) (.n 7)) (by simp)
    rw [m8, m7, m6, h2, h0, pow_mul]
    ring
  refine ⟨l10_params_tok, fun p hp => ?_, fun x y hx ht => ?_, fun x p off hx ht => ?_⟩
  · have hr := pathTyped_rets (coreProgram_tokTyped.path _ (List.mem_of_find?_eq_some find_l10) σ es vs hw)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have := congrArg (·[i]?) hr
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range (by simpa using hi),
      Option.map_some, Option.some.injEq] at this
    have hid : (fn% «verify_tables_loop0»).id = fn_idx% «verify_tables_loop0» := by decide +kernel
    rw [hid] at this
    rw [this, l10_rets_tok]
  · have := hat _ hx
    simp only [ht, Bool.not_true] at this
    exact absurd this Bool.false_ne_true
  · have := hat _ hx
    simp only [ht, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · rw [hkeep (.n 8) (by decide), hp8, h11, recCell_gen_pow, Nat.add_zero, hH j hj.le]
    · rw [hkeep (.n 8) (by decide), hp8, h26, recCell_gen_pow, show 3 * j + 3 = 3 * (j + 1) by ring,
        hH (j + 1) (by omega)]

/-- **The loop's re-chosen tree is decorated over a heap** whose round records hold the Spec's states, whatever
the states of its parameters and returns. -/
theorem vt_loop_kspec {Hx : K → KeccakState} {U : FnId → List V} {ν : FnId → Val → V → E}
    (hU : ∀ g fn, coreProgram.find? g = some fn → outOnly (U g) fn = true) (hA : L0Agree H U ν)
    (hfree : rd.free = true)
    (hR : ReadsAt rd R (zcRoundsW (fun _ ↦ 0) H.Sz H.target cur0 H.xsR H.n))
    (hK : ReadsAt rd Kp (zcRkW H.Sz H.target H.xsR H.n)) (hX : ReadsAt rd cur0 H.xsR)
    (hxl : H.xsR.length = 3 * H.n) (hn : H.n < 2 ^ 64 - 1) (hH : ∀ j ≤ H.n, Hx (recCell R (3 * j)) = H.zcS j)
    {tabs P : E} {t : Memory.Tree} {rets : List E} (hnn : 0 < H.n) (hname : t.name = fn_idx% «verify_tables_loop0»)
    (hv : t.Valid coreProgram rd [gen ^ 0, gen ^ H.n, R, tabs, Kp, P] rets) :
    ∃ d, ∀ ins outs, (t.reout U ν).KSpec coreProgram guestTk Hx d ins outs :=
  Tree.KSpec.of_localH _ (valid_reout hU hfree _ hv)
    (every_reout t (l10_everyK hR hK hX hxl hn (H.n - 1) 0 t (by omega) hname hv)
      fun _ _ hq => l0K_nodeKH hA hn hH hq)

end
end LeanVM.Guest.B1.Tables
