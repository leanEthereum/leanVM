/-
  LeanVM.Guest.B1.Fs.TailRoundKNode

  `opening_tail_round`'s node at every re-choice of its tokens and temporaries (`KNode`), decorated (`Tree.KSpec`),
  and complete by that node.
-/

module

public import LeanVM.Guest.B1.Fs.TailRoundKeccak
public import LeanVM.Guest.B1.Fs.LeafPlaced
public import LeanVM.Guest.B1.Common.KNodeStraight
public import LeanVM.Guest.B1.Common.KNodeKeep
import LeanVM.Guest.B1.Fs.SqueezePointKNode

/-!
# `opening_tail_round`, decorated

Its body (`otrList`): `c0`, `c2` loaded at the cursor into `4`, `7`, absorbed, the permutation from the token `0`
into `13` (the challenge), `14`, `15` (the next token), returning `16` (a copy of `15`), the cursor, the round's value
and `26` (a copy of `13`). Its token parameter has the incoming state `S`, its other tokens the state after the
squeeze (`otrSp`). Its `KECCAK` reads the loaded words, the second cell and the returned challenge (`otrKeep`), data
values a re-choice keeps: `otr_knode`, `otr_kspec`.

`otr_kidBK`: the callee complete within its bound by the node of the honest valuation (`otrVal`: the permutation
writing its sponge's words, the tokens `t'`), so decorated for any heap and any states the caller passes with the
parameter's `S`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- `opening_tail_round`'s atoms. -/
def otrList : List Atom :=
  [.load (.n 4) (.n 1) 0, .copy (.n 5) (.n 4), .const (.n 6) (word 0 1), .load (.n 7) (.n 1) 1, .copy (.n 8) (.n 7),
    .const (.n 9) (word 0 1), .const (.n 10) (word 1 0), .const (.n 11) (word 0 0), .const (.n 12) (word 0 0), otrPerm,
    .copy (.n 16) (.n 15), .const (.n 17) (word 4 0), .mul (.n 18) (.n 1) (.n 17), .copy (.n 19) (.n 18),
    .const (.n 20) (word 1 0), .add (.n 21) (.n 20) (.n 13), .mul (.n 22) (.n 21) (.n 7), .add (.n 23) (.n 2) (.n 22),
    .mul (.n 24) (.n 13) (.n 23), .add (.n 25) (.n 4) (.n 24), .copy (.n 26) (.n 13)]

/-- Its returned values: the token, the cursor, the round's value, the challenge. -/
def otrRetsV : List V := [.n 16, .n 19, .n 25, .n 26]

theorem otr_bodyB : stmtsEqb (fn% «opening_tail_round»).body (otrList.map .atom ++ [.ret otrRetsV]) = true := by
  decide +kernel

theorem otr_body : (fn% «opening_tail_round»).body = otrList.map .atom ++ [.ret otrRetsV] :=
  stmtsEqb_sound otr_bodyB

theorem otr_params : (fn% «opening_tail_round»).params = [.n 0, .n 1, .n 2, .n 3] := by decide +kernel

theorem otr_walk (σ : Val) : walk σ (fn% «opening_tail_round»).body = .ret (otrList.map Ev.atom) otrRetsV := by
  rw [otr_body]; exact walk_atoms_ret σ _ _

theorem otr_not_free : fn_idx% «opening_tail_round» ∉ freeFns := by decide +kernel

/-- The sponge after absorbing `c0`, `c2` on `S`. -/
def otrS (S : KeccakState) (c0 c2 : E) : Fs := (⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve

/-- **`opening_tail_round`'s decoration**: the parameter token `S`, its other tokens the state after the squeeze. -/
def otrSp (S : KeccakState) (c0 c2 : E) (v : V) : KeccakState :=
  if v.idx = 0 then S else (otrS S c0 c2).squeeze.2.state

/-- The values its `KECCAK` reads: the loaded words, the second cell, the returned challenge. -/
def otrKeep : List V := [.n 4, .n 7, .n 14, .n 26]

/-- Its data: the loaded words `c0`, `c2`, the second cell and the returned challenge the squeeze's. -/
def OtrD (S : KeccakState) (c0 c2 : E) (σ : Val) : Prop :=
  otrKeep.map σ = [c0, c2, powCell (otrS S c0 c2).perm, (otrS S c0 c2).squeeze.1]

/-- The kinds the node needs: its tokens `0`, `15`, `16` tokens, its other parameters, loaded words, copies' and
returned values data. -/
def OtrKinds (tk : FnId → V → Bool) : Prop :=
  tk fn_idx% «opening_tail_round» (.n 0) = true ∧ tk fn_idx% «opening_tail_round» (.n 15) = true ∧
    tk fn_idx% «opening_tail_round» (.n 16) = true ∧
    ∀ k ∈ [1, 2, 3, 4, 5, 7, 8, 14, 19, 25, 26], tk fn_idx% «opening_tail_round» (.n k) = false

theorem otr_mem {a : Atom} (ha : a ∈ otrList) : Ev.atom a ∈ otrList.map Ev.atom := List.mem_map_of_mem ha

/-- **`opening_tail_round` is `KNode`** on its decoration from `S`, its loaded words `c0`, `c2`, its second cell and
returned challenge the squeeze's. -/
theorem otr_knode {tk : FnId → V → Bool} {σ : Val} {S : KeccakState} {c0 c2 : E} (hK : OtrKinds tk)
    (hD : OtrD S c0 c2 σ) : KNode coreProgram tk fn_idx% «opening_tail_round» σ (otrSp S c0 c2) [] := by
  refine KNode.of_keep otr_not_free otrKeep (fun v hv => ⟨?_, ?_⟩) (· = _) hD
    fun σ' rdm rd fn es vs hf hw hes hd hnm => ?_
  · simp only [otrKeep, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact hK.2.2.2 _ (by simp)
  · simp only [otrKeep, List.mem_cons, List.not_mem_nil, or_false] at hv
    have hb : (fn% «opening_tail_round»).body = otrList.map .atom ++ [.ret otrRetsV] := otr_body
    rcases hv with rfl | rfl | rfl | rfl
    · exact not_mem_temps_of_atom find_opening_tail_round hb (a := .load (.n 4) (.n 1) 0) (by simp [otrList])
        (by simp [atomUses])
    · exact not_mem_temps_of_atom find_opening_tail_round hb (a := .load (.n 7) (.n 1) 1) (by simp [otrList])
        (by simp [atomUses])
    · exact not_mem_temps_of_atom find_opening_tail_round hb (a := otrPerm) (by simp [otrList])
        (by simp [otrPerm, atomUses])
    · exact not_mem_temps_of_atom find_opening_tail_round hb (a := .copy (.n 26) (.n 13)) (by simp [otrList])
        (by simp [atomUses])
  rw [find_opening_tail_round] at hf
  cases hf
  rw [otr_walk] at hw
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw
  simp only [otrKeep, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hd
  obtain ⟨h4, h7, h14, h26⟩ := hd
  have hld : ∀ d k, Atom.load d (.n 1) k ∈ otrList → LoadHolds rdm (σ' (.n 1)) k (σ' d) :=
    fun d k h => hes _ (otr_mem h)
  refine opening_tail_round_keccakExact (otr_walk σ') hes (S := S) (c0 := c0) (c2 := c2) (fun k hk => ?_) ?_ ?_ ?_ ?_
  · simp only [List.length_cons, List.length_nil] at hk
    rcases k with _ | _ | k
    · rw [← h4]; exact hld _ _ (by simp [otrList])
    · rw [← h7]; exact hld _ _ (by simp [otrList])
    · omega
  · simpa [otrRetsV, otrS] using h26
  · have h := hnm (.n 0) hK.1 (Or.inl (by rw [otr_params]; simp))
    rwa [otrSp, ite_eq_left rfl] at h
  · have h := hnm (.n 15) hK.2.1 (Or.inr ⟨.atom otrPerm, otr_mem (by simp [otrList]), by
      simp [Ev.uses, otrPerm, atomUses]⟩)
    rwa [otrSp, ite_eq_right (by decide)] at h
  · exact h14

/-- **`opening_tail_round`'s node decorated**: on its states from `S`, its parameter's state `S`, its returned
token's the squeeze's. -/
theorem otr_kspec {tk : FnId → V → Bool} {H : K → KeccakState} {σ : Val} {S : KeccakState} {c0 c2 : E}
    {ins outs : ℕ → KeccakState} (hK : OtrKinds tk) (hD : OtrD S c0 c2 σ) (hin : ins 0 = S)
    (hout : outs 0 = (otrS S c0 c2).squeeze.2.state) :
    (Memory.Tree.node fn_idx% «opening_tail_round» σ [] []).KSpec coreProgram tk H (.node (otrSp S c0 c2) [] [])
      ins outs := by
  have hf : ∀ k ∈ [1, 2, 3, 4, 5, 7, 8, 14, 19, 25, 26], tk fn_idx% «opening_tail_round» (.n k) = false :=
    hK.2.2.2
  refine kspec_straight (otr_knode hK hD) find_opening_tail_round (otr_walk σ) (fun i p hp ht => ?_)
    (fun i p hp ht => ?_) (fun x y hxy ht => ?_) fun x p off hx => ?_
  · rw [otr_params] at hp
    rcases i with _ | _ | _ | _ | i
    · obtain rfl : V.n 0 = p := by simpa using hp
      rw [otrSp, ite_eq_left rfl, hin]
    · obtain rfl : V.n 1 = p := by simpa using hp
      rw [hf 1 (by simp)] at ht; exact absurd ht Bool.false_ne_true
    · obtain rfl : V.n 2 = p := by simpa using hp
      rw [hf 2 (by simp)] at ht; exact absurd ht Bool.false_ne_true
    · obtain rfl : V.n 3 = p := by simpa using hp
      rw [hf 3 (by simp)] at ht; exact absurd ht Bool.false_ne_true
    · simp at hp
  · rcases i with _ | _ | _ | _ | i
    · obtain rfl : V.n 16 = p := by simpa [otrRetsV] using hp
      simp only [otrSp]
      exact hout.symm
    · obtain rfl : V.n 19 = p := by simpa [otrRetsV] using hp
      rw [hf 19 (by simp)] at ht; exact absurd ht Bool.false_ne_true
    · obtain rfl : V.n 25 = p := by simpa [otrRetsV] using hp
      rw [hf 25 (by simp)] at ht; exact absurd ht Bool.false_ne_true
    · obtain rfl : V.n 26 = p := by simpa [otrRetsV] using hp
      rw [hf 26 (by simp)] at ht; exact absurd ht Bool.false_ne_true
    · simp [otrRetsV] at hp
  · simp only [otrList, otrPerm, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
      Atom.copy.injEq] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hf 5 (by simp)] at ht; exact absurd ht Bool.false_ne_true
    · rw [hf 8 (by simp)] at ht; exact absurd ht Bool.false_ne_true
    · simp [otrSp]
    · rw [hf 19 (by simp)] at ht; exact absurd ht Bool.false_ne_true
    · rw [hf 26 (by simp)] at ht; exact absurd ht Bool.false_ne_true
  · simp only [otrList, otrPerm, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
      Atom.load.injEq] at hx
    rcases hx with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
    · exact hf 4 (by simp)
    · exact hf 7 (by simp)

/-! ## The honest node -/

/-- **The honest valuation** of `opening_tail_round` at the arguments `t`, `p`, `cl`, `x`, reading `c0`, `c2`: the
permutation writing its sponge's challenge and second cell, the tokens `t'`. -/
def otrVal (S : KeccakState) (t p cl x c0 c2 t' : E) (v : V) : E :=
  let r := (otrS S c0 c2).squeeze.1
  [t, p, cl, x, c0, c0, word 0 1, c2, c2, word 0 1, word 1 0, word 0 0, word 0 0, r,
    powCell (otrS S c0 c2).perm, t', t', word 4 0, p * word 4 0, p * word 4 0, word 1 0, word 1 0 + r,
    (word 1 0 + r) * c2, cl + (word 1 0 + r) * c2, r * (cl + (word 1 0 + r) * c2),
    c0 + r * (cl + (word 1 0 + r) * c2), r].getD v.idx 0

/-- Its returned words: the token `t'`, the cursor two words on (`word 4 0 = gen ^ 2`), the round's value, the
challenge (`word 1 0 = 1`). -/
def otrRetsE (S : KeccakState) (p cl c0 c2 t' : E) : List E :=
  let r := (otrS S c0 c2).squeeze.1
  [t', p * word 4 0, c0 + r * (cl + (word 1 0 + r) * c2), r]

theorem otrVal_d {S : KeccakState} {t p cl x c0 c2 t' : E} : OtrD S c0 c2 (otrVal S t p cl x c0 c2 t') := rfl

theorem otrVal_holds {S : KeccakState} {t p cl x c0 c2 t' : E} {rd : Reader} (hf : rd.free = true)
    (hr : ReadsAt rd p [c0, c2]) : ∀ a ∈ otrList, a.Holds rd (otrVal S t p cl x c0 c2 t') := by
  intro a ha
  simp only [otrList, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact hr 0 (by simp)
  all_goals first | exact hr 1 (by simp) | exact ⟨rfl, by simp, Or.inl hf⟩ | rfl

theorem otr_leafOk : Lift.Stmt.leafOkList Lift.anyAtom (fn% «opening_tail_round»).body = true := by
  decide +kernel

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`opening_tail_round` complete by its honest node, decorated**: `c0`, `c2` read at `p`; the tree the node of
`otrVal`, its loaded words, second cell and returned challenge the squeeze's (`OtrD`). -/
theorem otr_kidBK (κ : ℕ) {B : ℕ} (hT : TotalLe coreProgram fs fn_idx% «opening_tail_round» fun _ ↦ B)
    (S : KeccakState) (t p cl x c0 c2 t' : E) {Lin : Layout}
    (hR : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd p [c0, c2]) :
    CompleteAtDTB fs cert κ fn_idx% «opening_tail_round» Lin [t, p, cl, x] (Returns (otrRetsE S p cl c0 c2 t'))
      (fun tr => tr = .node fn_idx% «opening_tail_round» (otrVal S t p cl x c0 c2 t') [] [] ∧
        OtrD S c0 c2 (otrVal S t p cl x c0 c2 t')) B := by
  refine completeRelB_of_leafT find_opening_tail_round otr_leafOk κ hT (by rw [otr_params]; rfl) (otr_walk _) ?_
    (fun rd hl hL e he => ?_) otrVal_d
  · rfl
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact otrVal_holds hl.free_eq (hR rd hl hL) a ha

end
end LeanVM.Guest.B1
