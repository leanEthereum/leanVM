/-
  LeanVM.Guest.B1.Tables.VtKSpec

  `verify_tables`' honest tree, re-chosen, decorated over a heap holding the Spec's states at its round records.
-/

module

public import LeanVM.Guest.B1.Tables.VtLoopKSpec
public import LeanVM.Guest.B1.Fs.TailRoundKNode
public import LeanVM.Guest.B1.Common.KSpecPlain
public import LeanVM.Guest.B1.Whir.WhKinds
public import LeanVM.Guest.B1.Tables.VtKeccakData
import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Guest.B1.Tables.VtC.Lift
import LeanVM.Guest.B1.Tables.VtC.AWeight
import LeanVM.Guest.B1.Tables.VtC.Calls
import LeanVM.Guest.B1.Tables.VtC.ARelIn
import LeanVM.Guest.B1.Tables.VtC.AMain
import LeanVM.Guest.B1.Tables.VtC.Hon
import LeanVM.Guest.B1.Whir.Finish
import LeanVM.Parameters.Generator
import LeanVM.Guest.B1.Tables.Kids.Loop10
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.KernelLit
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.IntervalCases

/-!
# `verify_tables`, decorated

The re-choice (`vtU`, `VtHonest.vtNu`): the table sumcheck's second cell (`vtL0U`) and `opening_tail_round`'s
(`.n 14`), as their permutations' `powCell`; a tail round's incoming state is the slot sumcheck's state its cursor
names (`VtHonest.tailIn`).

The decoration of `verify_tables`' node (`vtSp`): its chains from `H.vtS` (`chainsSpOf`), the tokens between its
three tail rounds the slot sumcheck's states after rounds `2` and `3`, its returned token the state after the run.
Its chains end at the slot sumcheck's state after round `1` (`vt_end0`), the table sumcheck's first record's
(`vt_end1`) and the state after the run (`vt_end2`).

`vt_kspec`: on a heap whose round records hold the table sumcheck's states, the re-chosen honest tree is decorated,
its token parameter of state `H.S`, its returned token of state `H.S'`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (Layout MemL)

@[expose] public section

/-! ## Chain ends -/

/-- **A chain's output** from the state `S`: its last permutation's. -/
def chainEndState (σ : Val) : KeccakState → List PermSpec → KeccakState
  | S, [] => S
  | S, p :: ps => chainEndState σ (p.out σ S) ps

/-- A chain's last token has its output's state in a decoration of the chain. -/
theorem chainSp_end {sp : V → KeccakState} {σ : Val} : ∀ {S : KeccakState} {ps : List PermSpec} {p : PermSpec},
    ChainSp sp σ S ps → ps.getLast? = some p → sp p.t' = chainEndState σ S ps
  | _, [], _, _, h => by simp at h
  | S, [q], p, ⟨hs, _⟩, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    rw [hs, chainEndState, chainEndState]
  | _, _ :: r :: rs, _, ⟨_, hsp⟩, h => by
    rw [List.getLast?_cons_cons] at h
    rw [chainEndState]
    exact chainSp_end hsp h

/-- **A chain absorbing a message in blocks of four ends at its last sponge's permutation.** -/
theorem chainEndState_msg {σ : Val} : ∀ {S : KeccakState} {ps : List PermSpec}, Blocks4 ps = true → ps ≠ [] →
    chainEndState σ S ps = (msgLast S (ps.flatMap (·.pend σ))).perm
  | _, [], _, h => absurd rfl h
  | S, [p], hb, _ => by
    simp only [Blocks4, Bool.and_eq_true, Nat.ble_eq] at hb
    rw [List.flatMap_singleton, msgLast_short S _ (by simp [PermSpec.pend]; omega), chainEndState, chainEndState,
      PermSpec.out]
  | S, p :: q :: ps, hb, _ => by
    simp only [Blocks4, Bool.and_eq_true, beq_iff_eq] at hb
    have hl4 : (p.pend σ).length = 4 := by simpa [PermSpec.pend] using hb.1
    obtain ⟨a, b, e, f, hp⟩ : ∃ a b e f, p.pend σ = [a, b, e, f] := by
      match p.pend σ, hl4 with
      | [a, b, e, f], _ => exact ⟨a, b, e, f, rfl⟩
    have hq := blocks4_head hb.2
    obtain ⟨g, r, hg⟩ : ∃ g r, q.pend σ = g :: r := by
      cases hc : q.pend σ with
      | nil =>
        have := congrArg List.length hc
        simp only [PermSpec.pend, List.length_map, List.length_nil] at this
        omega
      | cons g r => exact ⟨g, r, rfl⟩
    have hm : msgLast S ((p :: q :: ps).flatMap (·.pend σ)) =
        msgLast (p.out σ S) ((q :: ps).flatMap (·.pend σ)) := by
      simp only [List.flatMap_cons, hp, hg, List.cons_append, List.nil_append, PermSpec.out]
      rw [msgLast]
    rw [hm, chainEndState]
    exact chainEndState_msg (S := p.out σ S) hb.2 (List.cons_ne_nil _ _)

/-! ## The Spec's states -/

namespace VtHonest

variable (H : VtHonest)

/-- **The slot sumcheck's state after round `j`.** -/
noncomputable def vtT (j : ℕ) : KeccakState := (bcRec (bcS0 H.s1 H.bcW) H.share (bcWs H.bcW) j).1.state

/-- **The state a tail round reading at the cursor `x` starts from**: rounds `1`, `2`, `3` read at `c·g^7`,
`c·g^9`, `c·g^11`. -/
noncomputable def tailIn (c x : E) : KeccakState :=
  if x = c * gen ^ 7 then H.vtT 1 else if x = c * gen ^ 9 then H.vtT 2 else H.vtT 3

end VtHonest

variable {H : VtHonest}

theorem bcRec_succ_fst (s : Fs) (cl : E) (ws : List E) (j : ℕ) :
    (bcRec s cl ws (j + 1)).1 = ((bcRec s cl ws j).1.absorbAll [ws.getD (2 * j) 0, ws.getD (2 * j + 1) 0]
      dsObserve).squeeze.2 := rfl

/-- After a round nothing waits. -/
theorem bcRec_eta (s : Fs) (cl : E) (ws : List E) (j : ℕ) :
    (bcRec s cl ws (j + 1)).1 = ⟨(bcRec s cl ws (j + 1)).1.state, []⟩ := by
  rw [bcRec_succ_fst]
  rfl

theorem vt_tStep (j : ℕ) (hj : 1 ≤ j) :
    H.vtT (j + 1) =
      (otrS (H.vtT j) ((bcWs H.bcW).getD (2 * j) 0) ((bcWs H.bcW).getD (2 * j + 1) 0)).squeeze.2.state := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [VtHonest.vtT, bcRec_succ_fst, bcRec_eta, VtHonest.vtT, otrS]

theorem vt_slot (j : ℕ) (hj : 1 ≤ j) (hj4 : j < 4) :
    H.slots.getD j 0 =
      (otrS (H.vtT j) ((bcWs H.bcW).getD (2 * j) 0) ((bcWs H.bcW).getD (2 * j + 1) 0)).squeeze.1 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [VtHonest.slots, bcSlots, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simp only [busBits]; omega), Option.map_some, Option.getD_some, bcCh, bcRec_eta,
    VtHonest.vtT, otrS]
  rfl

theorem vt_end0 (h : H.Ok) : (msgLast (H.vtS 0) (H.vtMsg 0)).perm = H.vtT 1 := by
  obtain ⟨a0, a1, a2, a3, hxa⟩ : ∃ a0 a1 a2 a3, H.xs4 = [a0, a1, a2, a3] := by
    match H.xs4, h.hx4 with
    | [a0, a1, a2, a3], _ => exact ⟨a0, a1, a2, a3, rfl⟩
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, hb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, H.bcW = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
    match H.bcW, h.hbcW with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl⟩
  simp only [VtHonest.vtS, VtHonest.vtMsg, VtHonest.vtT, VtHonest.s1, VtHonest.s0, VtHonest.share, bcS0, bcWs, bcRec,
    hxa, hb, List.cons_append, List.nil_append, List.take, List.map, msgLast, Fs.absorbAll, List.foldl, Fs.absorb,
    rateScalars, Fs.squeeze, List.length_nil, List.drop, List.getD_cons_zero,
    List.getD_cons_succ]
  rfl

theorem vt_end1 : (msgLast (H.vtS 1) (H.vtMsg 1)).perm = H.zcS 0 := by
  have hb : vtXiBits ≠ 0 := by decide
  simp only [VtHonest.vtMsg, msgLast, VtHonest.zcS, zcRec, VtHonest.Sz, Fs.grindSqueeze_pos _ hb, Fs.nonceState,
    vt_nonceFs]

theorem vt_end2 (h : H.Ok) : (msgLast (H.vtS 2) (H.vtMsg 2)).perm = H.S' := by
  rw [show H.vtMsg 2 = H.sentW.map (·, dsObserve) from rfl, msgLast_perm, (vt_spec h).2.2.2.2.2, VtHonest.s3,
    ← absorbAll_pairs]
  rfl

/-! ## The re-choice -/

/-- **The values re-chosen in `verify_tables`' tree**: the table sumcheck's second cell, the tail round's. -/
def vtU (g : FnId) : List V := if g = fn_idx% «opening_tail_round» then [.n 14] else vtL0U g

/-- **Their Spec's words**: the table sumcheck's (`VtHonest.l0Nu`); a tail round's second cell its permutation's, from
the state its cursor names. -/
noncomputable def VtHonest.vtNu (H : VtHonest) (c : E) (g : FnId) (σ : Val) (v : V) : E :=
  if g = fn_idx% «opening_tail_round» then powCell (otrS (H.tailIn c (σ (.n 1))) (σ (.n 4)) (σ (.n 7))).perm
  else H.l0Nu g σ v

theorem otr_outOnly : outOnly [.n 14] (fn% «opening_tail_round») = true := by
  unfold outOnly
  rw [otr_params, otr_body]
  decide +kernel

theorem vtU_outOnly : ∀ g fn, coreProgram.find? g = some fn → outOnly (vtU g) fn = true := by
  intro g fn hf
  unfold vtU
  split_ifs with hg
  · subst hg
    rw [find_opening_tail_round, Option.some.injEq] at hf
    subst hf
    exact otr_outOnly
  · exact vtL0U_outOnly g fn hf

theorem vt_l0Agree (c : E) : L0Agree H vtU (H.vtNu c) :=
  ⟨by simp [vtU], fun σ => by funext v; simp [VtHonest.vtNu]⟩

/-! ## Kernel facts of `verify_tables`' body -/

/-- Only parameter `0` is a token value. -/
theorem vt_params_tokB : (List.range (fn% «verify_tables»).params.length).all (fun i =>
    !guestTk fn_idx% «verify_tables» ((fn% «verify_tables»).params.getD i default) ||
      (i == 0 && (fn% «verify_tables»).params.getD i default == .n 0)) = true := by decide +kernel

/-- Only returned value `0` is a token value. -/
theorem vt_rets_tokB : (List.range vtRets.length).all (fun i =>
    !guestTk fn_idx% «verify_tables» (vtRets.getD i default) ||
      (i == 0 && vtRets.getD i default == .n 5070)) = true := by decide +kernel

theorem tokPos_of {l : List V} {tkf : V → Bool} {i0 : ℕ} {p0 : V}
    (h : (List.range l.length).all (fun i => !tkf (l.getD i default) || (i == i0 && l.getD i default == p0)) = true)
    {i : ℕ} {p : V} (hp : l[i]? = some p) (ht : tkf p = true) : i = i0 ∧ p = p0 := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [List.getD_eq_getElem _ _ hi, ht] at this
  simpa using this

/-- Its copies of tokens and its loads of tokens. -/
theorem vt_atoms_tok : (B2C.lAtoms (fn% «verify_tables»).body).all (fun a => match a with
    | .copy x y => !guestTk fn_idx% «verify_tables» x || (x == .n 5070 && y == .n 5055)
    | .load x p off => !guestTk fn_idx% «verify_tables» x || (x == .n 1855 && p == .n 1939 && off == 0) ||
        (x == .n 1951 && p == .n 1950 && off == 0)
    | _ => true) = true := by decide +kernel

/-- Its chains' first and last tokens. -/
theorem vt_chainEnds : (vtChains.getD 0 []).head?.map PermSpec.tok = some (.n 0) ∧
    (vtChains.getD 1 []).head?.map PermSpec.tok = some (.n 1334) ∧
    (vtChains.getD 2 []).head?.map PermSpec.tok = some (.n 1951) ∧
    (vtChains.getD 0 []).getLast?.map PermSpec.t' = some (.n 1317) ∧
    (vtChains.getD 1 []).getLast?.map PermSpec.t' = some (.n 1855) ∧
    (vtChains.getD 2 []).getLast?.map PermSpec.t' = some (.n 5055) := by decide +kernel

theorem vt_toks_nodup : ((List.range vtChains.length).flatMap fun k => chainToks (vtChains.getD k [])).Nodup := by
  decide +kernel

theorem vt_off : ∀ v ∈ [V.n 1326, .n 1330, .n 5070],
    v ∉ (List.range vtChains.length).flatMap fun k => chainToks (vtChains.getD k []) := by decide +kernel

/-- The tail rounds' calls: their arguments and returned values. -/
def vtTailArgs : List (List V × List V) :=
  [([.n 1317, .n 1325, .n 1323, .n 15], [.n 1326, .n 1327, .n 1328, .n 1329]),
    ([.n 1326, .n 1327, .n 1328, .n 15], [.n 1330, .n 1331, .n 1332, .n 1333]),
    ([.n 1330, .n 1331, .n 1332, .n 15], [.n 1334, .n 1335, .n 1336, .n 1337])]

/-- A statement's tail round calls are among `vtTailArgs`. -/
def vtTailB : Stmt → Bool
  | .call f a r => f != fn_idx% «opening_tail_round» || vtTailArgs.contains (a, r)
  | .dispatch _ fs' _ _ => fs'.all (· != fn_idx% «opening_tail_round»)
  | .callIf _ f _ => f != fn_idx% «opening_tail_round»
  | _ => true

theorem vt_tailB : vtPre.all vtTailB = true := by decide +kernel

/-- **`verify_tables`' calls of the tail round** are three plain calls. -/
theorem vt_flatCalls_tail {σ : Val} {c : Call} (hc : c ∈ flatCalls vtPre σ)
    (hf : c.f = fn_idx% «opening_tail_round») : (c.args, c.rets) ∈ vtTailArgs ∧ c.taken = true := by
  unfold flatCalls at hc
  obtain ⟨tup, hm, rfl⟩ := List.mem_map.mp hc
  obtain ⟨s, hs, hst⟩ := List.mem_filterMap.mp hm
  have hkind := List.all_eq_true.mp vt_tailB s hs
  cases s with
  | call g a r =>
    simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
    subst hst
    simp only [Main.mkCall] at hf ⊢
    subst hf
    simp only [vtTailB, bne_self_eq_false, Bool.false_or, List.contains_iff_mem] at hkind
    exact ⟨hkind, trivial⟩
  | callIf cnd g a =>
    simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
    subst hst
    simp only [Main.mkCall] at hf
    subst hf
    simp [vtTailB] at hkind
  | dispatch x gs a r =>
    simp only [Stmt.callSF, Option.some.injEq] at hst
    subst hst
    simp only [Main.mkCall] at hf
    rw [List.getD_eq_getElem?_getD] at hf
    simp only [vtTailB, List.all_eq_true, bne_iff_ne, ne_eq] at hkind
    cases hg : gs[logG (σ x)]? with
    | none => rw [hg] at hf; exact absurd hf (by decide)
    | some g => rw [hg] at hf; exact absurd hf (hkind g (List.mem_of_getElem? hg))
  | _ => simp [Stmt.callSF, Main.Stmt.callS] at hst

/-- `verify_tables`' plain callees: those below it but the table sumcheck's loop and the tail round. -/
noncomputable def vtPlainL : List ℕ :=
  vtBelow.filter fun i => i + 1 != fn_idx% «verify_tables_loop0» && i + 1 != fn_idx% «opening_tail_round»

theorem vt_plainIn : plainIn vtPlainL = true := by decide +kernel

theorem vt_plainSub : subIn vtPlainL vtReach = true := by decide +kernel

theorem vt_calleesPlain : (Data.calleesJ idx% «verify_tables»).all (fun k => k + 1 == fn_idx% «verify_tables_loop0» ||
    k + 1 == fn_idx% «opening_tail_round» || inMask (Count.idxMask vtPlainL) k) = true := by decide +kernel

/-- `verify_tables`' callees are its loop, the tail round or plain. -/
theorem vt_callee_kinds {g : FnId} (hg : g ∈ Stmt.blockCallees (fn% «verify_tables»).body) :
    g = fn_idx% «verify_tables_loop0» ∨ g = fn_idx% «opening_tail_round» ∨ InL vtPlainL g := by
  have hget : coreProgram[idx% «verify_tables»]? = some fn% «verify_tables» := rfl
  have hc := (coverIn_sound vt_cover List.mem_cons_self).2 g (by rw [hget, Option.get!_some]; exact hg)
  have h := List.all_eq_true.mp vt_calleesPlain _ hc.2
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · obtain ⟨hk, hkl⟩ := inMask_sound h
    exact Or.inr (Or.inr ⟨g - 1, hk, hkl, by omega⟩)

/-! ## A chain's states -/

theorem chainsSp_head {sp : V → KeccakState} {σ : Val} {S : ℕ → KeccakState} {cs : List (List PermSpec)}
    (hsp : ChainsSp sp σ S cs) {k : ℕ} (hk : k < cs.length) {v : V}
    (hv : (cs.getD k []).head?.map PermSpec.tok = some v) : sp v = S k := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hv
  have e : cs.getD k [] = cs[k] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  exact (hsp k hk).1 p (by rw [← e]; exact hp)

theorem chainsSp_lastE {sp : V → KeccakState} {σ : Val} {S : ℕ → KeccakState} {cs : List (List PermSpec)}
    (hsp : ChainsSp sp σ S cs) {k : ℕ} (hk : k < cs.length) {v : V}
    (hv : (cs.getD k []).getLast?.map PermSpec.t' = some v) : sp v = chainEndState σ (S k) (cs.getD k []) := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hv
  have e : cs.getD k [] = cs[k] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  rw [e] at hp ⊢
  exact chainSp_end (hsp k hk).2 hp

/-! ## A tail round, re-chosen -/

/-- **A tail round's tree, its second cell re-chosen, is decorated**: valid at arguments whose cursor `x` holds `c0`,
`c2`, returning the challenge of the squeeze after absorbing them on `S`, its second cell re-chosen as the
permutation's; at states naming `S` for its token parameter and the state after the squeeze for its returned token. -/
theorem otr_kid_kspec {rd : Reader} {U : FnId → List V} {ν : FnId → Val → V → E}
    (hUt : U fn_idx% «opening_tail_round» = [.n 14]) {S : KeccakState} {c0 c2 x : E}
    (hν : ∀ σ : Val, σ (.n 1) = x → σ (.n 4) = c0 → σ (.n 7) = c2 →
      ν fn_idx% «opening_tail_round» σ (.n 14) = powCell (otrS S c0 c2).perm)
    {k : Memory.Tree} {a r : List E} (hk : k.Valid coreProgram rd a r) (hn : k.name = fn_idx% «opening_tail_round»)
    (ha : a.getD 1 0 = x) (h0 : LoadHolds rd x 0 c0) (h1 : LoadHolds rd x 1 c2)
    (hr : r.getD 3 0 = (otrS S c0 c2).squeeze.1) {Hx : K → KeccakState} {ins outs : ℕ → KeccakState}
    (hin : ins 0 = S) (hout : outs 0 = (otrS S c0 c2).squeeze.2.state) :
    ∃ d, (k.reout U ν).KSpec coreProgram guestTk Hx d ins outs := by
  cases k with
  | phantom => exact hk.elim
  | node f σ bufs kids =>
    simp only [Memory.Tree.name] at hn
    subst hn
    obtain ⟨fn, hf, hp, es, vs, hw, hr', hes, hkv⟩ := hk
    rw [find_opening_tail_round, Option.some.injEq] at hf
    subst hf
    rw [otr_walk σ, Memory.Out.ret.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hcalls : calls (otrList.map Memory.Ev.atom) = [] := calls_atoms otrList
    rw [hcalls] at hkv
    obtain rfl : kids = [] := by cases kids with | nil => rfl | cons _ _ => exact hkv.elim
    rw [otr_params] at hp
    have hx : σ (.n 1) = x := by rw [← ha, ← hp]; rfl
    have l4 : LoadHolds rd (σ (.n 1)) 0 (σ (.n 4)) := hes (.atom (.load (.n 4) (.n 1) 0)) (otr_mem (by simp [otrList]))
    have l7 : LoadHolds rd (σ (.n 1)) 1 (σ (.n 7)) := hes (.atom (.load (.n 7) (.n 1) 1)) (otr_mem (by simp [otrList]))
    rw [hx] at l4 l7
    have v4 := loadHolds_unique l4 h0
    have v7 := loadHolds_unique l7 h1
    have v26 : σ (.n 26) = (otrS S c0 c2).squeeze.1 := by rw [← hr, ← hr']; rfl
    rw [reout_node']
    refine ⟨.node (otrSp S c0 c2) [] [], ?_⟩
    have r4 : reoutVal U ν fn_idx% «opening_tail_round» σ (.n 4) = σ (.n 4) := reoutVal_eq (by rw [hUt]; decide)
    have r7 : reoutVal U ν fn_idx% «opening_tail_round» σ (.n 7) = σ (.n 7) := reoutVal_eq (by rw [hUt]; decide)
    have r26 : reoutVal U ν fn_idx% «opening_tail_round» σ (.n 26) = σ (.n 26) :=
      reoutVal_eq (by rw [hUt]; decide)
    have r14 : reoutVal U ν fn_idx% «opening_tail_round» σ (.n 14) = ν fn_idx% «opening_tail_round» σ (.n 14) :=
      ite_eq_left (by rw [hUt]; exact List.mem_singleton_self _)
    have hD : OtrD S c0 c2 (reoutVal U ν fn_idx% «opening_tail_round» σ) := by
      simp only [OtrD, otrKeep, List.map_cons, List.map_nil, r4, r7, r14, r26, hν σ hx v4 v7, v4, v7, v26]
    exact otr_kspec otr_kinds hD hin hout

/-! ## `verify_tables`' tree -/

/-- **`verify_tables`' decoration off its chains**: the tokens between its tail rounds the slot sumcheck's states
after rounds `2` and `3`, its returned token the state after the run. -/
noncomputable def VtHonest.vtDflt (H : VtHonest) (v : V) : KeccakState :=
  if v = .n 1326 then H.vtT 2 else if v = .n 1330 then H.vtT 3 else if v = .n 5070 then H.S' else zeroState

section Root

variable {rd : Reader} {o : ℕ} {B : VtBases}

local notation "σh" => vtσ rd (vtW H (B.at o)) (H.args B)


theorem vtChains_ne : ∀ k < 3, vtChains.getD k [] ≠ [] := by decide +kernel

/-- **The tail rounds' cursors and challenges** on the honest valuation: they read at `c·g^7`, `c·g^9`, `c·g^11`,
returning the slot sumcheck's challenges `1` to `3`. -/
theorem vt_tailVals :
    σh (.n 1325) = ofK (addressOfIndex B.cur) * gen ^ 7 ∧ σh (.n 1327) = ofK (addressOfIndex B.cur) * gen ^ 9 ∧
      σh (.n 1331) = ofK (addressOfIndex B.cur) * gen ^ 11 ∧ σh (.n 1329) = H.slots.getD 1 0 ∧
      σh (.n 1333) = H.slots.getD 2 0 ∧ σh (.n 1337) = H.slots.getD 3 0 := by
  have hl : (H.args B).length = 18 := rfl
  have pc : σh (.n 1) = ofK (addressOfIndex B.cur) := vt_param hl (by norm_num)
  have m1325 := vt_mulAt (rd := rd) (w := vtW H (B.at o)) hl 1351 (d := 1325) (x := 1) (y := 1324)
    (by norm_num) (by norm_num) (by decide +kernel)
  have c1324 := vt_constAt (rd := rd) (w := vtW H (B.at o)) hl 1350 (d := .n 1324) (e := word 128 0)
    (by decide +kernel)
  have g1 := vt_goodAt (rd := rd) (w := vtW H (B.at o)) hl 1352
    (.call fn_idx% «opening_tail_round» [.n 1317, .n 1325, .n 1323, .n 15] [.n 1326, .n 1327, .n 1328, .n 1329])
    (by decide +kernel)
  have g2 := vt_goodAt (rd := rd) (w := vtW H (B.at o)) hl 1354
    (.call fn_idx% «opening_tail_round» [.n 1326, .n 1327, .n 1328, .n 15] [.n 1330, .n 1331, .n 1332, .n 1333])
    (by decide +kernel)
  have g3 := vt_goodAt (rd := rd) (w := vtW H (B.at o)) hl 1356
    (.call fn_idx% «opening_tail_round» [.n 1330, .n 1331, .n 1332, .n 15] [.n 1334, .n 1335, .n 1336, .n 1337])
    (by decide +kernel)
  simp only [GoodS, fixNe] at g1 g2 g3
  obtain ⟨-, bc2, -, br1, bc3, -, br2, -, -, br3⟩ := vtW_bc H (B.at o)
  exact ⟨by rw [m1325, c1324, pc, show (128 : ℕ) = 2 ^ 7 by norm_num, word_two_pow (by norm_num)],
    (g1 _ (by simp)).trans bc2, (g2 _ (by simp)).trans bc3, (g1 _ (by simp)).trans br1,
    (g2 _ (by simp)).trans br2, (g3 _ (by simp)).trans br3⟩

/-- **`verify_tables`' honest tree, re-chosen, is decorated** over a heap whose round records hold the table
sumcheck's states, its token parameter of state `H.S`, its returned token of state `H.S'`. -/
theorem vt_kspec (h : H.Ok) (hs : VtShape H) (hfree : rd.free = true) (hlow : LowDef 14 rd)
    (hB : MemL rd (bufL o H.sizes (H.ownW B))) (hL : MemL rd (H.linL B)) {bufs : List ℕ} {ks : List Memory.Tree}
    {args rets : List E} (hv : (Memory.Tree.node fn_idx% «verify_tables» σh bufs ks).Valid coreProgram rd args rets)
    {Hx : K → KeccakState}
    (hH : ∀ j ≤ H.n, Hx (recCell (vtW H (B.at o) (val% «verify_tables» "zc_rounds")) (3 * j)) = H.zcS j) :
    ∃ d, ∀ ins outs, ins 0 = H.S ∧ outs 0 = H.S' →
      ((Memory.Tree.node fn_idx% «verify_tables» σh bufs ks).reout vtU
        (H.vtNu (ofK (addressOfIndex B.cur)))).KSpec coreProgram guestTk Hx d ins outs := by
  set c := ofK (addressOfIndex B.cur) with hc
  set R := vtW H (B.at o) (val% «verify_tables» "zc_rounds") with hR
  obtain ⟨hmsg, zR, zL, oR, mStr⟩ := vt_kvals h hs hB hL
  have hd := vt_chainsData h hs hB hL
  set sp := chainsSpOf σh H.vtS vtChains H.vtDflt with hsp_def
  have hsp : ChainsSp sp σh H.vtS vtChains := chainsSp_of _ vt_toks_nodup
  have hlen : vtChains.length = 3 := vtChains_length
  obtain ⟨e0, e1, e2, l0, l1, l2⟩ := vt_chainEnds
  have s0 : sp (.n 0) = H.S := chainsSp_head hsp (by omega) e0
  have s1334 : sp (.n 1334) = H.vtS 1 := chainsSp_head hsp (by omega) e1
  have s1951 : sp (.n 1951) = H.vtS 2 := chainsSp_head hsp (by omega) e2
  have hend : ∀ k < 3, chainEndState σh (H.vtS k) (vtChains.getD k []) = (msgLast (H.vtS k) (H.vtMsg k)).perm :=
    fun k hk => by rw [chainEndState_msg (vtChains_blocks k hk) (vtChains_ne k hk), hmsg k hk]
  have s1317 : sp (.n 1317) = H.vtT 1 := by rw [chainsSp_lastE hsp (by omega) l0, hend 0 (by norm_num), vt_end0 h]
  have s1855 : sp (.n 1855) = H.zcS 0 := by rw [chainsSp_lastE hsp (by omega) l1, hend 1 (by norm_num), vt_end1]
  have s5055 : sp (.n 5055) = H.S' := by rw [chainsSp_lastE hsp (by omega) l2, hend 2 (by norm_num), vt_end2 h]
  have soff : ∀ v ∈ [V.n 1326, .n 1330, .n 5070], sp v = H.vtDflt v := fun v hv => chainsSpOf_off _ (vt_off v hv)
  have s1326 : sp (.n 1326) = H.vtT 2 := by rw [soff _ (by simp)]; simp [VtHonest.vtDflt]
  have s1330 : sp (.n 1330) = H.vtT 3 := by rw [soff _ (by simp)]; simp [VtHonest.vtDflt]
  have s5070 : sp (.n 5070) = H.S' := by rw [soff _ (by simp)]; simp [VtHonest.vtDflt]
  -- the node, re-chosen: its own valuation kept
  have hroot : reoutVal vtU (H.vtNu c) fn_idx% «verify_tables» σh = σh := by
    funext v; exact reoutVal_eq (by simp [vtU, vtL0U])
  have hv' := valid_reout (ν := H.vtNu c) vtU_outOnly hfree _ hv
  rw [reout_node', hroot] at hv' ⊢
  refine Tree.KSpec.of_nodeP hv' (verify_tables_knode vt_keep_guest vt_tok_guest hd hsp)
    (fun ins outs => ins 0 = H.S ∧ outs 0 = H.S') fun fn es vs hf hw => ?_
  rw [find_vtT, Option.some.injEq] at hf
  subst hf
  -- the walk: flat
  have hl : (H.args B).length = 18 := rfl
  have hm : MemLay rd (H.linL (B.at o) ++ H.ownL (B.at o)) := fun q hq ↦ (List.mem_append.mp hq).elim (hL q) (hB q)
  have hvsh := (vt_rel_completeF h hs (B.at o) hlow hm).1.1
  have hdo : ∀ s ∈ vtPre, DispOk σh s := fun s hs' => by
    cases s with
    | dispatch x gs a r =>
      obtain ⟨jj, hj, hxj, -⟩ := hvsh _ hs'
      have hok := List.all_eq_true.mp vtFlat.hcall _ hs'
      simp only [callOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact ⟨jj, hj, by omega, hxj⟩
    | _ => trivial
  have hfn : vtFlat.fn = fn% «verify_tables» := by
    have := vtFlat.hf; rw [show vtFlat.name = fn_idx% «verify_tables» from rfl, find_vtT] at this
    exact (Option.some.inj this).symm
  have hb : (fn% «verify_tables»).body = vtPre ++ [.ret vtRets] := hfn ▸ vtFlat.hb
  have hw0 := hw
  rw [hb, walk_flat σh vtRets vtPre vtFlat.hflat hdo, Memory.Out.ret.injEq] at hw0
  obtain ⟨hes0, rfl⟩ := hw0
  have hcs : calls es = flatCalls vtPre σh :=
    calls_of_walk_flat vtFlat.hf vtFlat.hb vtFlat.hflat hdo _ es vtRets vtFlat.hf (hfn ▸ hw)
  have hat := path_atoms_all hw vt_atoms_tok
  refine ⟨fun ins outs hio => ⟨fun i p hp ht => ?_, fun i p hp ht => ?_⟩, fun x y hx ht => ?_,
    fun x p off hx ht => ?_, fun ck k' hck htk => ?_⟩
  · obtain ⟨rfl, rfl⟩ := tokPos_of vt_params_tokB hp ht
    rw [s0, hio.1]
  · obtain ⟨rfl, rfl⟩ := tokPos_of vt_rets_tokB hp ht
    rw [s5070, hio.2]
  · have := hat _ hx
    simp only [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [s5070, s5055]
  · have := hat _ hx
    simp only [ht, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · rw [s1855, zR, ← hH 0 (Nat.zero_le _)]
      rfl
    · rw [s1951, zL, recCell_gen_pow, Nat.add_zero, hH H.n le_rfl]
      rfl
  · -- the callees
    obtain ⟨fn0, hf0, -, es0, vs0, hw0, -, -, hkv0⟩ := hv
    rw [find_vtT, Option.some.injEq] at hf0
    subst hf0
    rw [hw, Memory.Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    rw [reoutKids_eq_map, List.zip_map_right] at hck
    obtain ⟨⟨c0, k0⟩, hmem, he⟩ := List.mem_map.mp hck
    simp only [Prod.map, id, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hkn, hkv⟩ := kidsValid_zip hkv0 hmem htk
    have hcc : c0 ∈ calls es := (List.of_mem_zip hmem).1
    have hcm : c0 ∈ flatCalls vtPre σh := hcs ▸ hcc
    have hcal : c0.f ∈ Stmt.blockCallees (fn% «verify_tables»).body :=
      walk_callees (σ := σh) _ (by rw [hw]; exact hcc)
    rcases vt_callee_kinds hcal with hl0 | htl | hpl
    · -- the table sumcheck's loop
      obtain ⟨ha, htk'⟩ := vt_flatCalls_l0 hcm hl0
      obtain ⟨v17, v20, v21⟩ := vt_loopVals H B (B.at o) rd
      obtain ⟨-, -, z2, -⟩ := vtAllocVars_Z
      have aK : σh (.n (val% «verify_tables» "zc_rk")) = vtW H (B.at o) (val% «verify_tables» "zc_rk") := by
        rw [← z2]; exact vt_allocJ (by norm_num)
      have hnn : H.n ≠ 0 := fun h0 => by
        rw [htk', decide_eq_true_eq, v20, h0, pow_zero] at htk
        exact htk (e_add_eq_zero_iff.mpr rfl)
      have hn31 : H.n < 31 := by
        obtain ⟨t, ht', e⟩ := vt_n_ex hs.hr
        rw [← e]; exact hs.hτ31 t ht'
      have hK : ReadsAt rd (vtW H (B.at o) (val% «verify_tables» "zc_rk")) (zcRkW H.Sz H.target H.xsR H.n) := by
        have e := ownW_getD_Z H (B.at o) (k := 2) (by norm_num)
        simp only [List.getD_cons_succ, List.getD_cons_zero] at e
        exact tbReads_unpad (vt_own_reads' hm (j := 93) (by norm_num) z2 e)
          (by simp only [zcRkW, List.length_map, List.length_range]; omega)
      have hX : ReadsAt rd (vtCurZ B) H.xsR := by
        have mW : ReadsAt rd (ofK (addressOfIndex B.cur)) H.curW :=
          vt_lin_reads (q := ((B.at o).cur, H.curW)) hm (by simp [VtHonest.linL])
        rw [VtHonest.curW, VtHonest.words, tbReadsAt_append, tbReadsAt_append, tbReadsAt_append,
          tbReadsAt_append] at mW
        obtain ⟨⟨⟨⟨-, -⟩, -⟩, mX⟩, -⟩ := mW
        simp only [List.length_append, h.hx4, h.hbcW, List.length_cons, List.length_nil] at mX
        rw [vtCurZ, mul_assoc, ← pow_add]
        exact mX
      rw [ha] at hkv
      simp only [List.map_cons, List.map_nil] at hkv
      rw [v21, v17, zR, aK, ← pow_zero gen] at hkv
      obtain ⟨d, hd⟩ := vt_loop_kspec vtU_outOnly (vt_l0Agree c) hfree oR hK hX h.hxR (by omega) hH
        (Nat.pos_of_ne_zero hnn) (hkn.trans hl0) hkv
      exact ⟨d, hd _ _⟩
    · -- a tail round
      obtain ⟨hargs, -⟩ := vt_flatCalls_tail hcm htl
      obtain ⟨x1, x2, x3, r1, r2, r3⟩ := vt_tailVals (H := H) (rd := rd) (o := o) (B := B)
      -- the stream's words the rounds read
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, hbw⟩ :
          ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, H.bcW = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
        match H.bcW, h.hbcW with
        | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl⟩
      obtain ⟨a0, a1, a2, a3, hxa⟩ : ∃ a0 a1 a2 a3, H.xs4 = [a0, a1, a2, a3] := by
        match H.xs4, h.hx4 with
        | [a0, a1, a2, a3], _ => exact ⟨a0, a1, a2, a3, rfl⟩
      rw [hxa, hbw] at mStr
      have hst : ∀ i < 8, LoadHolds rd c (5 + i) ((bcWs H.bcW).getD i 0) := fun i hi => by
        have := mStr (5 + i) (by simp; omega)
        rw [hbw]
        interval_cases i <;> simpa [bcWs] using this
      have hld : ∀ e k, LoadHolds rd c (e + k) ((bcWs H.bcW).getD (e - 5 + k) 0) → 5 ≤ e →
          LoadHolds rd (c * gen ^ e) k ((bcWs H.bcW).getD (e - 5 + k) 0) := fun e k h _ =>
        (loadHolds_mul_gen_pow _ _ _ _ _).mpr h
      have hc0 : c ≠ 0 := by rw [hc]; exact Whir.ofK_ne_zero (pow_ne_zero _ g_ne_zero)
      have hne : ∀ a b : ℕ, a < 64 → b < 64 → a ≠ b → c * gen ^ a ≠ c * gen ^ b := fun a b ha hb hab e =>
        hab (gen_pow_inj (by omega) (by omega) (mul_left_cancel₀ hc0 e))
      have hν : ∀ (j e : ℕ), (H.tailIn c (c * gen ^ e) = H.vtT j) → ∀ σ : Val, σ (.n 1) = c * gen ^ e →
          σ (.n 4) = (bcWs H.bcW).getD (2 * j) 0 → σ (.n 7) = (bcWs H.bcW).getD (2 * j + 1) 0 →
          H.vtNu c fn_idx% «opening_tail_round» σ (.n 14) =
            powCell (otrS (H.vtT j) ((bcWs H.bcW).getD (2 * j) 0) ((bcWs H.bcW).getD (2 * j + 1) 0)).perm := by
        intro j e hT σ h1 h4 h7
        simp only [VtHonest.vtNu, ↓reduceIte, h1, h4, h7, hT]
      have hUt : vtU fn_idx% «opening_tail_round» = [.n 14] := by simp [vtU]
      simp only [vtTailArgs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hargs
      rcases hargs with ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩
      · refine otr_kid_kspec hUt (hν 1 7 (by simp [VtHonest.tailIn])) hkv (hkn.trans htl)
          (x := c * gen ^ 7)
          (by rw [ha]; simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
              exact x1)
          (hld 7 0 (hst 2 (by norm_num)) (by norm_num))
          (hld 7 1 (hst 3 (by norm_num)) (by norm_num))
          (by rw [hr]; simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
              exact r1.trans (vt_slot 1 le_rfl (by norm_num)))
          (by rw [ha]; simp only [spAt, List.map_cons, List.map_nil, List.getD_cons_zero]
              exact s1317)
          (by rw [hr]; simp only [spAt, List.map_cons, List.map_nil, List.getD_cons_zero]
              rw [s1326, vt_tStep 1 le_rfl])
      · have n97 := hne 9 7 (by norm_num) (by norm_num) (by norm_num)
        refine otr_kid_kspec hUt (hν 2 9 (by simp [VtHonest.tailIn, n97])) hkv (hkn.trans htl)
          (x := c * gen ^ 9)
          (by rw [ha]; simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
              exact x2)
          (hld 9 0 (hst 4 (by norm_num)) (by norm_num))
          (hld 9 1 (hst 5 (by norm_num)) (by norm_num))
          (by rw [hr]; simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
              exact r2.trans (vt_slot 2 (by norm_num) (by norm_num)))
          (by rw [ha]; simp only [spAt, List.map_cons, List.map_nil, List.getD_cons_zero]
              exact s1326)
          (by rw [hr]; simp only [spAt, List.map_cons, List.map_nil, List.getD_cons_zero]
              rw [s1330, vt_tStep 2 (by norm_num)])
      · have n117 := hne 11 7 (by norm_num) (by norm_num) (by norm_num)
        have n119 := hne 11 9 (by norm_num) (by norm_num) (by norm_num)
        refine otr_kid_kspec hUt (hν 3 11 (by simp [VtHonest.tailIn, n117, n119])) hkv (hkn.trans htl)
          (x := c * gen ^ 11)
          (by rw [ha]; simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
              exact x3)
          (hld 11 0 (hst 6 (by norm_num)) (by norm_num))
          (hld 11 1 (hst 7 (by norm_num)) (by norm_num))
          (by rw [hr]; simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
              exact r3.trans (vt_slot 3 (by norm_num) (by norm_num)))
          (by rw [ha]; simp only [spAt, List.map_cons, List.map_nil, List.getD_cons_zero]
              exact s1330)
          (by rw [hr]; simp only [spAt, List.map_cons, List.map_nil, List.getD_cons_zero]
              rw [s1334, show H.vtS 1 = H.vtT 4 from rfl, vt_tStep 3 (by norm_num)])
    · -- a plain callee
      obtain ⟨d, hd⟩ := Tree.KSpecAll.of_plain vt_cover vt_plainSub vt_plainIn
        (valid_reout (ν := H.vtNu c) vtU_outOnly hfree _ hkv)
        (by rw [name_reout, hkn]; exact hpl) Hx
      exact ⟨d, hd _ _⟩

end Root

end
end LeanVM.Guest.B1.Tables
