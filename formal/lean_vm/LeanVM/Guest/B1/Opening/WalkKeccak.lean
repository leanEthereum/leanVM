/-
  LeanVM.Guest.B1.Opening.WalkKeccak

  The Merkle walks' `KECCAK`s are exact: each level's pair hash in the arm its window takes.
-/

module

public import LeanVM.Guest.B1.Common.PathArms
public import LeanVM.Guest.B1.Opening.LeafKeccak
public import LeanVM.Guest.B1.Opening.QueriesPath
import LeanVM.Guest.B1.Merkle.Climb

/-!
# A walk's pair hashes

A walk (`oqWalkT`, its run at `A`, its leaf digest at `d0`, the padding run at `pr`) hashes level
`l = 6i + r` in each arm of window `i`'s `match` (`oqStepT`): the node with the sibling on the side
the arm's bit `r` names, the arm's `0x80` constant its last message cell. `oqP s W L` holds of an
atom that is no `KECCAK`, an atom of `L` (a leaf hash), or such a step of a walk of `W` in an arm
enclosing it whose spine sets its constant (`oqStepOk`); the kernel checks it of a whole body
(`ctxBlock`), and `walk_ctx` gives it of each atom on the path, its arm taken.

`oqBody_keccakExact`: a body passing that check, its padding runs on its spine, whose walks climb
(`OqWalkSpec`: the windows' words are the query's bits, the run's nodes the Spec's `climbNode`),
has its `KECCAK`s exact when its leaf hashes' are. The arm taken has the query's bit
(`match_arm_of_gen_pow`), so its pair hash is the climb's step (`climbNode_succ`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-- Level `l`'s pair hash of a walk, its `0x80` constant at `c` (`oqStepT`'s `KECCAK`). -/
def oqStepAtom (A d0 pr l c : ℕ) (bit : Bool) : Atom :=
  .keccak ((if bit then [V.n (oqSib A l), .n (oqSib A l + 1), .n (oqNode A d0 l), .n (oqNode A d0 l + 1)]
      else [V.n (oqNode A d0 l), .n (oqNode A d0 l + 1), .n (oqSib A l), .n (oqSib A l + 1)]) ++
    [V.n pr, .n (pr + 1), .n (pr + 1), .n (pr + 2), .n c]) (.n c)
    [.n (oqNode A d0 (l + 1)), .n (oqNode A d0 (l + 1) + 1)] 0 { w0 := true, w1 := true }

/-- The step of the walk `w` the `KECCAK` writing the node at `o` is, in the arm `g` (window `i`, arm `j`): its
level `l` read off `o = oqNode A d0 (l + 1)`, `i = l / 6`, the bit `r = l % 6` of `j`, its constant `c` its
token, set on the arm's spine. -/
noncomputable def oqStepAt (s : Oq) (w : ℕ × ℕ × ℕ) (g : ArmCtx) (a : Atom) (c o : ℕ) : Bool :=
  Nat.blt ((o + 1 - w.1) / 4 - 1) (6 * oqNpw s) &&
    vEqb g.1 (.n (oqW s w.1 + ((o + 1 - w.1) / 4 - 1) / 6)) && Nat.blt g.2.1 64 &&
    atomEqb a (oqStepAtom w.1 w.2.1 w.2.2 ((o + 1 - w.1) / 4 - 1) c (g.2.1.testBit (((o + 1 - w.1) / 4 - 1) % 6))) &&
    (Bridge.spine g.2.2).any (atomEqb · (.const (.n c) (word (2 ^ 63) 0)))

/-- `a` is a pair hash of a walk of `W` in an arm of `gs` (`oqStepAt`). -/
noncomputable def oqStepOk (s : Oq) (W : List (ℕ × ℕ × ℕ)) (gs : List ArmCtx) (a : Atom) : Bool :=
  match a with
  | .keccak _ tok outs _ _ => gs.any fun g ↦ W.any fun w ↦ oqStepAt s w g a tok.idx (outs.headD (.n 0)).idx
  | _ => false

/-- The check of a body with walks `W` and leaf hashes `L`. -/
noncomputable def oqP (s : Oq) (W : List (ℕ × ℕ × ℕ)) (L : List Stmt) (gs : List ArmCtx) (a : Atom) : Bool :=
  !a.isKeccak || (stmtAtoms L).any (atomEqb a ·) || oqStepOk s W gs a

theorem oqStepOk_sound {s : Oq} {W : List (ℕ × ℕ × ℕ)} {gs : List ArmCtx} {a : Atom} (h : oqStepOk s W gs a = true) :
    ∃ g ∈ gs, ∃ w ∈ W, ∃ i < oqNpw s, ∃ r < 6, ∃ c, g.1 = .n (oqW s w.1 + i) ∧ g.2.1 < 64 ∧
      Atom.const (.n c) (word (2 ^ 63) 0) ∈ Bridge.spine g.2.2 ∧
      a = oqStepAtom w.1 w.2.1 w.2.2 (6 * i + r) c (g.2.1.testBit r) := by
  cases a with
  | keccak msgs tok outs imm flags =>
    simp only [oqStepOk, List.any_eq_true] at h
    obtain ⟨g, hg, w, hw, hs⟩ := h
    simp only [oqStepAt, Bool.and_eq_true, Nat.blt_eq, vEqb_iff] at hs
    obtain ⟨⟨⟨⟨hl, hx⟩, hj⟩, ha⟩, hc⟩ := hs
    obtain ⟨b, hb, he⟩ := List.any_eq_true.mp hc
    rw [atomEqb_sound he] at hb
    set l := (((outs.headD (.n 0)).idx) + 1 - w.1) / 4 - 1
    refine ⟨g, hg, w, hw, l / 6, by omega, l % 6, Nat.mod_lt _ (by norm_num), tok.idx, hx, hj, hb, ?_⟩
    rw [Nat.div_add_mod]
    exact atomEqb_sound ha
  | _ => simp [oqStepOk] at h

/-- **A walk climbs**: its windows' words are the query `q`'s bits, six a window, and its run's node cells
hold the Spec's climb of the leaf `leaf` by the hinted siblings. -/
def OqWalkSpec (σ : Val) (s : Oq) (w : ℕ × ℕ × ℕ) : Prop :=
  ∃ (q : ℕ) (leaf : Digest256),
    (∀ i < oqNpw s, ∃ v < 64, σ (.n (oqW s w.1 + i)) = gen ^ v ∧ ∀ r < 6, v.testBit r = q.testBit (6 * i + r)) ∧
    ∀ l ≤ s.pd, NodeAt σ (oqNode w.1 w.2.1 l) (climbNode leaf q (oqSibsOf s.pd w.1 σ) l)

/-- The padding run's constants. -/
def oqPadAtoms (pr : ℕ) : List Atom :=
  [.const (.n pr) (word 1 0), .const (.n (pr + 1)) (word 0 0), .const (.n (pr + 2)) (word 0 0)]

/-- The cells of two digests hash to their pair's. -/
private theorem hashesPair_digests' (dl dr : Digest256) :
    HashesPair (digestHalves dl).1 (digestHalves dl).2 (digestHalves dr).1 (digestHalves dr).2
      (digestHalves (hashPair dl dr)).1 (digestHalves (hashPair dl dr)).2 := by
  show _ = _
  rw [hashPair, ← cellsBytes_digestScalars, ← cellsBytes_digestScalars, ← cellsBytes_append]
  rfl

/-- **A pair hash of a climbing walk is exact**, its padding and constant set. -/
theorem oqStep_keccakExact {rdm rd : Reader} {σ : Val} {s : Oq} (hpd : s.pd = 6 * oqNpw s) {w : ℕ × ℕ × ℕ}
    (hW : OqWalkSpec σ s w) {i r j c : ℕ} (hi : i < oqNpw s) (hr : r < 6) (hj : j < 64)
    (hx : σ (.n (oqW s w.1 + i)) = ofK (addressOfIndex j)) (hc : σ (.n c) = word (2 ^ 63) 0)
    (hpad : ∀ a ∈ oqPadAtoms w.2.2, a.Holds rdm σ) :
    KeccakExact rd σ (oqStepAtom w.1 w.2.1 w.2.2 (6 * i + r) c (j.testBit r)) := by
  obtain ⟨q, leaf, hwin, hnodes⟩ := hW
  obtain ⟨v, hv, hgv, hbits⟩ := hwin i hi
  obtain rfl : j = v := match_arm_of_gen_pow (by omega) (by omega) hx hgv
  have hl : 6 * i + r < s.pd := by omega
  have hbit : j.testBit r = q.testBit (6 * i + r) := hbits r hr
  have hsib := nodeAt_oqSibsOf (A := w.1) hl σ
  have hn0 := hnodes (6 * i + r) hl.le
  have hn1 := hnodes (6 * i + r + 1) hl
  rw [climbNode_succ (by rw [oqSibsOf_length]; exact hl)] at hn1
  have hpads : ∀ a ∈ padConsts (.n w.2.2) (.n (w.2.2 + 1)) (.n (w.2.2 + 2)) (.n c), a.Holds rdm σ := by
    intro a ha
    simp only [padConsts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hpad _ (by simp [oqPadAtoms])
    · exact hpad _ (by simp [oqPadAtoms])
    · exact hpad _ (by simp [oqPadAtoms])
    · simp only [Atom.Holds]; rw [hc]; norm_num
  unfold NodeAt at hsib hn0 hn1
  unfold oqStepAtom
  rw [hbit, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hq : q / 2 ^ (6 * i + r) % 2 = 1
  · simp only [hq, decide_true, ↓reduceIte, show ¬ (1 = 0) by omega] at hn1 ⊢
    refine keccakExact_hash2 (pair_msgs hpads) ?_
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    have h := hashesPair_digests' ((oqSibsOf s.pd w.1 σ).getD (6 * i + r) default)
      (climbNode leaf q (oqSibsOf s.pd w.1 σ) (6 * i + r))
    rw [← hsib, ← hn0, ← hn1] at h
    exact h
  · have hq0 : q / 2 ^ (6 * i + r) % 2 = 0 := by omega
    simp only [hq0, ↓reduceIte] at hn1
    simp [hq0]
    refine keccakExact_hash2 (pair_msgs hpads) ?_
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    have h := hashesPair_digests' (climbNode leaf q (oqSibsOf s.pd w.1 σ) (6 * i + r))
      ((oqSibsOf s.pd w.1 σ).getD (6 * i + r) default)
    rw [← hsib, ← hn0, ← hn1] at h
    exact h

/-- **A body of walks is exact**: passing `oqP`, its walks' padding runs on its spine, its walks climbing,
its leaf hashes exact. -/
theorem oqBody_keccakExact {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {s : Oq}
    (hpd : s.pd = 6 * oqNpw s) {W : List (ℕ × ℕ × ℕ)} {L : List Stmt}
    (hok : ctxBlock (oqP s W L) [] fn.body = true)
    (hpad : ∀ w ∈ W, ∀ a ∈ oqPadAtoms w.2.2, a ∈ Bridge.spine fn.body)
    {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rdm σ) (hleaf : ∀ a, Stmt.atom a ∈ L → KeccakExact rd σ a)
    (hW : ∀ w ∈ W, OqWalkSpec σ s w) : KeccakExactAt coreProgram rd f σ := by
  unfold KeccakExactAt
  intro a ha
  rw [B1.events_node hf hw] at ha
  cases hk : a.isKeccak
  · exact keccakExact_of_not hk
  have ha' : Ev.atom a ∈ (walk σ fn.body).evs := by rw [hw]; exact ha
  obtain ⟨gs, hP, hg⟩ := walk_ctx fn.body [] hok a ha'
  simp only [oqP, hk, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true] at hP
  rcases hP with ⟨b, hb, he⟩ | hP
  · rw [atomEqb_sound he]
    exact hleaf b (mem_stmtAtoms hb)
  obtain ⟨g, hgm, w, hwm, i, hi, r, hr, c, hx, hj, hcs, rfl⟩ := oqStepOk_sound hP
  obtain ⟨hgx, hsp⟩ := (hg g hgm).resolve_left (List.not_mem_nil)
  rw [hx] at hgx
  have hc : σ (.n c) = word (2 ^ 63) 0 := by
    have := hes _ (by rw [hw] at hsp; exact hsp _ hcs)
    exact this
  exact oqStep_keccakExact hpd (hW w hwm) hi hr hj hgx hc fun p hp ↦
    hes (.atom p) (Bridge.spine_on_path fn.body hw p (hpad w hwm p hp))

end
end LeanVM.Guest.B1
