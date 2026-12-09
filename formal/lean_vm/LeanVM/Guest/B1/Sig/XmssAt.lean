/-
  LeanVM.Guest.B1.Sig.XmssAt

  Each running slot of `verify_lean_xmss` at its `KECCAK` atom of `main_loop2`: where the atom is,
  and that its words are its command's.
-/

module

public import LeanVM.Guest.B1.Sig.LinkAt
public import LeanVM.Guest.B1.Sig.XmssLinks
public import LeanVM.Guest.Fast.Xmss
import LeanVM.Guest.B1.Sig.XmssLinks0
import LeanVM.Guest.B1.Sig.XmssLinks1
import LeanVM.Guest.B1.Sig.XmssLinks2
import LeanVM.Guest.B1.Sig.XmssLinks3
import LeanVM.Guest.B1.Sig.XmssLinks4
import LeanVM.Guest.B1.Sig.XmssLinks5
import Mathlib.Tactic.IntervalCases

/-!
# leanXMSS's slots at their atoms

The link of `xSeg` to `xmssRef` answers the segment's key statements with the commands' key
commands in order (`LinkAt.lean`): the digest's row (key command `1`), the digit groups' `match`es
(`2 + g`) and the windows' (`30 + w`); inside an arm, chain `j`'s first row is the arm's key command
`xChainN v j` (the rows of the chains before it), node `r` its `r`-th. So each running slot `s`
(`Fast.xSlotRuns`) has, at its arm `Fast.xSlotArm`, a `KECCAK` atom of `main_loop2` at the path
`xPathS s k` of the segment (`SlotStmt`: a top-level atom, or the atom of a top-level `match`'s arm
that held), whose immediate and flags are the slot's command's and whose words are its terms at the
names' words (`x_slot_atom`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## The commands' key commands -/

/-- A chain's rows: one per step from its digit to `3`. -/
theorem lxChain_length (g v t i d : ℕ) (hd : d < 4) : (lxChain g v t i d).length = 3 - d := by
  unfold lxChain
  split_ifs with h3 h2
  · simp [h3]
  · simp [h2]
  · simp only [List.length_cons, List.length_map, List.length_range']
    omega

theorem lxChain_key (g v t i d : ℕ) : (lxChain g v t i d).filter cmdKey = lxChain g v t i d := by
  apply List.filter_eq_self.mpr
  intro c hc
  unfold lxChain at hc
  split_ifs at hc
  · simp at hc
  · simp only [List.mem_singleton] at hc
    subst hc
    rfl
  · simp only [List.mem_cons, List.mem_map, List.mem_range'] at hc
    rcases hc with rfl | ⟨j, -, rfl⟩
    · rfl
    · split_ifs <;> rfl

/-- The key commands before chain `j`'s first row in arm `v`. -/
def xChainN (v j : ℕ) : ℕ := ((List.range j).map fun j' => 3 - byteDigit v j').sum

theorem lxGroup_key (g v : ℕ) : (lxGroup g v).filter cmdKey =
    (List.range 4).flatMap fun j => lxChain g v (tokStart v j) (4 * g + j) (byteDigit v j) := by
  simp only [lxGroup, unroll_def, List.filter_append, List.filter_flatMap, lxChain_key]
  simp [cmdKey, List.range_eq_range']

theorem sum_range_le (f : ℕ → ℕ) : ∀ n j, j < n → ((List.range j).map f).sum + f j ≤ ((List.range n).map f).sum
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, h => by
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with h | rfl
    · have := sum_range_le f n j h
      omega
    · omega

/-- **Entry `k` of block `j` of a concatenation** is after the blocks before it. -/
theorem flatMap_range_getElem? {α : Type} (F : ℕ → List α) : ∀ n j k, j < n → k < (F j).length →
    ((List.range n).flatMap F)[((List.range j).map fun j' => (F j').length).sum + k]? = (F j)[k]? := by
  intro n
  induction n with
  | zero => intro j k h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro j k h hk
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with h | rfl
    · have hb := sum_range_le (fun j' => (F j').length) n j h
      rw [List.getElem?_append_left (by rw [List.length_flatMap]; omega), ih j k h hk]
    · rw [List.getElem?_append_right (by rw [List.length_flatMap]; omega), List.length_flatMap,
        Nat.add_sub_cancel_left, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **Chain `j`'s first row** is the arm's key command `xChainN v j`. -/
theorem lxGroup_key_chain (g v j : ℕ) (hj : j < 4) (h3 : byteDigit v j ≠ 3) :
    ((lxGroup g v).filter cmdKey)[xChainN v j]? =
      (lxChain g v (tokStart v j) (4 * g + j) (byteDigit v j)).head? := by
  have hne : lxChain g v (tokStart v j) (4 * g + j) (byteDigit v j) ≠ [] := by
    rw [← List.length_pos_iff, lxChain_length _ _ _ _ _ (byteDigit_lt _ _)]
    have := byteDigit_lt v j
    omega
  rw [lxGroup_key, List.head?_eq_getElem?, ← Nat.add_zero (xChainN v j),
    ← flatMap_range_getElem? (fun j => lxChain g v (tokStart v j) (4 * g + j) (byteDigit v j)) 4 j 0 hj
      (List.length_pos_iff.mpr hne)]
  congr 3
  unfold xChainN
  congr 1
  exact List.map_congr_left fun j' _ =>
    (lxChain_length g v (tokStart v j') (4 * g + j') (byteDigit v j') (byteDigit_lt v j')).symm

theorem xWindowArm_key (w b : ℕ) : (xWindowArm w b).filter cmdKey = (List.range 8).map (xNode w b) := by
  simp only [xWindowArm, unroll_def, List.filter_append, List.filter_flatMap]
  have : ∀ r, [xNode w b r].filter cmdKey = [xNode w b r] := fun r => by
    unfold xNode; split_ifs <;> rfl
  simp only [this]
  simp [List.range'_succ, List.range_succ, cmdKey]

theorem flatMap_single {α β : Type} (f : α → β) (l : List α) : l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- The commands' key commands: the claim's hash and the digest's row, the digit groups'
`match`es, the one-time key's rows, the windows' `match`es. -/
theorem xmssRef_key : xmssRef.filter cmdKey =
    (xPrologue.filter cmdKey) ++
      (List.range' 0 18).map (fun g => .match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))) ++
      xLeaf ++ (List.range' 0 4).map (fun w => .match_ (.v (.win w)) ((List.range 256).map (xWindowArm w))) := by
  have hL : xLeaf.filter cmdKey = xLeaf := by
    apply List.filter_eq_self.mpr
    intro c hc
    simp only [xLeaf, List.mem_cons, List.mem_map, List.mem_range'] at hc
    rcases hc with rfl | ⟨b, -, rfl⟩ <;> rfl
  have hG : ∀ l : List ℕ, (l.map fun g => Cmd.match_ (.v (XName.grp g))
      ((List.range 256).map (lxGroup g))).filter cmdKey = l.map fun g => .match_ (.v (.grp g))
      ((List.range 256).map (lxGroup g)) := fun l => List.filter_eq_self.mpr (by simp [cmdKey])
  simp only [xmssRef, xGroups, xWindow, unroll_def, List.filter_append, List.filter_flatMap, hL,
    List.filter_cons, flatMap_single]
  simp [cmdKey, List.append_assoc, hG, flatMap_single]

theorem xPrologue_key_length : (xPrologue.filter cmdKey).length = 2 := by decide +kernel

theorem xPrologue_key_rand : (xPrologue.filter cmdKey)[1]? = some xDigCmd := rfl

theorem xmssRef_key_rand : (xmssRef.filter cmdKey)[1]? = some xDigCmd := by
  rw [xmssRef_key, List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by rw [xPrologue_key_length]; omega)]
  exact xPrologue_key_rand

theorem xmssRef_key_grp {g : ℕ} (hg : g < 18) :
    (xmssRef.filter cmdKey)[2 + g]? = some (.match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))) := by
  rw [xmssRef_key, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by rw [xPrologue_key_length]; omega), xPrologue_key_length,
    List.getElem?_append_left (by simp; omega)]
  simp [hg]

theorem xLeaf_length : xLeaf.length = 10 := rfl

theorem xmssRef_key_win {w : ℕ} (hw : w < 4) :
    (xmssRef.filter cmdKey)[30 + w]? = some (.match_ (.v (.win w)) ((List.range 256).map (xWindowArm w))) := by
  rw [xmssRef_key, List.getElem?_append_right (by simp [xPrologue_key_length, xLeaf_length]),
    List.length_append, List.length_append, xPrologue_key_length, xLeaf_length]
  simp [hw]

/-! ## Where a slot's atom is -/

/-- **The statement `st` at `(t, a, i)` of a block, on the path `σ` takes**: statement `t` itself
(`a = i = 0`), or statement `i` of arm `a` of the `match` at `t`, the arm its selector's word names. -/
def SlotStmt (ss : List Stmt) (σ : Val) (t a i : ℕ) (st : Stmt) : Prop :=
  (a = 0 ∧ i = 0 ∧ ss[t]? = some st) ∨
    ∃ x arms arm, ss[t]? = some (.match_ x arms) ∧ σ x = ofK (addressOfIndex a) ∧ arms[a]? = some arm ∧
      arm[i]? = some st

/-- Arm `k` of the `match` at `t`, `[]` if none. -/
def armOf (ss : List Stmt) (t k : ℕ) : List Stmt :=
  match ss[t]? with
  | some (.match_ _ arms) => arms.getD k []
  | _ => []

/-- Whether a statement is a `match`. -/
def isMatchS : Option Stmt → Bool
  | some (.match_ ..) => true
  | _ => false

/-- **A slot's path in `xSeg`, at arm `k`**: the digest's row; chain `i`'s first row in its group's
arm; node `z`'s row in its window's arm. -/
noncomputable def xPathS : XSlot → ℕ → ℕ × ℕ × ℕ
  | .rand, _ => (nthPos stmtKey xSeg 1, 0, 0)
  | .chain i, k =>
    let t := nthPos stmtKey xSeg (2 + i / 4)
    (t, k, nthPos stmtKey (armOf xSeg t k) (xChainN k (i % 4)))
  | .sib z, k =>
    let t := nthPos stmtKey xSeg (30 + z / 8)
    (t, k, nthPos stmtKey (armOf xSeg t k) (z % 8))

/-- The segment's key statements at the groups and the windows are `match`es. -/
theorem xSeg_key_matches : ((List.range 18).all fun g => isMatchS ((xSeg.filter stmtKey)[2 + g]?)) &&
    ((List.range 4).all fun w => isMatchS ((xSeg.filter stmtKey)[30 + w]?)) = true := by
  decide +kernel

/-! ## The link at the key statements -/

section

variable {X : Type} [DecidableEq X] {m : Map X} {C : CallRel} {rd : Reader} {σ : Val}
  {kret : List E → Prop}

theorem keyLink_keccak {s : Stmt} {tmsgs : List (Tm X)} {ttok : Tm X} {touts : List (Tm X)} {imm : ℕ}
    {flags : KeccakFlags} (h : KeyLink m C rd σ kret s (.keccak tmsgs ttok touts imm flags)) :
    ∃ msgs tok outs, s = .atom (.keccak msgs tok outs imm flags) ∧
      KeyLink m C rd σ kret (.atom (.keccak msgs tok outs imm flags)) (.keccak tmsgs ttok touts imm flags) := by
  rcases s with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨msgs, tok, outs, imm', flags'⟩ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ <;>
    try exact h.elim
  obtain ⟨rfl, rfl, hh⟩ := h
  exact ⟨msgs, tok, outs, rfl, rfl, rfl, hh⟩

theorem keyLink_match {s : Stmt} {tc : Tm X} {rarms : List (List (Cmd X))}
    (h : KeyLink m C rd σ kret s (.match_ tc rarms)) (hm : isMatchS (some s) = true) :
    ∃ x arms, s = .match_ x arms ∧ KeyLink m C rd σ kret (.match_ x arms) (.match_ tc rarms) := by
  rcases s with _ | _ | ⟨x, arms⟩ | _ | _ | _ | _ <;> simp only [isMatchS, reduceCtorEq] at hm
  exact ⟨x, arms, rfl, h⟩

/-- **A `match` key statement and its arm's key command `n`**: the arm that held, and the
statement there, at its path. -/
theorem slot_in_arm {ss : List Stmt} {N : ℕ} {tc : Tm X} {rarms : List (List (Cmd X))} {s : Stmt}
    (hs : (ss.filter stmtKey)[N]? = some s) (hm : isMatchS (some s) = true)
    (hl : KeyLink m C rd σ kret s (.match_ tc rarms)) :
    ∃ x arms, s = .match_ x arms ∧ σ x = tc.eval (m.rho σ) ∧ ∃ j, j < rarms.length ∧
      σ x = ofK (addressOfIndex j) ∧ ∀ (n : ℕ) (c : Cmd X), ((rarms.getD j []).filter cmdKey)[n]? = some c →
        ∃ st, SlotStmt ss σ (nthPos stmtKey ss N) j (nthPos stmtKey (armOf ss (nthPos stmtKey ss N) j) n) st ∧
          KeyLink m C rd σ kret st c := by
  obtain ⟨x, arms, rfl, hl⟩ := keyLink_match hl hm
  obtain ⟨hx, j, hj, hxj, hj', f⟩ := matchLink_arm hl
  refine ⟨x, arms, rfl, hx, j, hj', hxj, fun n c hn => ?_⟩
  have ht := getElem?_nthPos stmtKey ss N hs
  have harm : armOf ss (nthPos stmtKey ss N) j = arms[j] := by
    simp only [armOf, ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at hn
  obtain ⟨s1, hs1, hl1⟩ := linkAtN_of f n c hn
  refine ⟨s1, .inr ⟨x, arms, arms[j], ht, hxj, List.getElem?_eq_getElem hj, ?_⟩, hl1⟩
  rw [harm]
  exact getElem?_nthPos stmtKey _ n hs1

end

/-! ## leanXMSS's slots -/

theorem segsLink_of {X : Type} [DecidableEq X] {m : Map X} {Kc : ℕ} :
    ∀ (n K : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))), P.length = n → Q.length = n →
      (∀ i < n, m.segOk (if i = 0 then K else Kc) Kc (P.getD i []) (Q.getD i []) = true) →
      SegsLink m Kc K P Q
  | 0, _, [], [], _, _, _ => trivial
  | n + 1, K, p :: P, q :: Q, hP, hQ, hs =>
    ⟨by simpa using hs 0 (by omega), segsLink_of n Kc P Q (by simpa using hP) (by simpa using hQ)
      fun i hi => by simpa using hs (i + 1) (by omega)⟩

theorem x_piece_seg {i : ℕ} (hi : i < 23) :
    xMap.segOk (if i = 0 then xK0 else xKc) xKc ((cutAt xCuts xSeg).getD i []) ((cutAt xRefCuts xmssRef).getD i []) =
      true := by
  have h : xPiece i = true := by
    interval_cases i
    exacts [x_piece_0, x_piece_1, x_piece_2, x_piece_3, x_piece_4, x_piece_5, x_piece_6, x_piece_7,
      x_piece_8, x_piece_9, x_piece_10, x_piece_11, x_piece_12, x_piece_13, x_piece_14, x_piece_15,
      x_piece_16, x_piece_17, x_piece_18, x_piece_19, x_piece_20, x_piece_21, x_piece_22]
  exact ((Bool.and_eq_true _ _).mp h).1

/-- The segment's pieces, as the link checks them. -/
theorem x_segsLink : SegsLink xMap xKc xK0 (cutAt xCuts xSeg) (cutAt xRefCuts xmssRef) :=
  segsLink_of 23 _ _ _ (by rw [length_cutAt]; rfl) (by rw [length_cutAt]; rfl) fun _ hi => x_piece_seg hi

/-- **`xSeg`'s key statements answer `xmssRef`'s key commands**, wherever the segment holds. -/
theorem xSeg_link {C : CallRel} {rd : Reader} {σ : Val} {rest : List Stmt} {next : Prop}
    {kret : List E → Prop} (hb : Stmt.HoldsList C rd σ (xSeg ++ rest) next kret) :
    LinkAtN (KeyLink xMap C rd σ kret) (xSeg.filter stmtKey) (xmssRef.filter cmdKey) := by
  have hK0 : xMap.Known σ 0 := ⟨fun _ _ => Map.rho_owner (m := xMap) x_distinct σ, fun k hk => by simp at hk⟩
  obtain ⟨hK, -⟩ := Map.uses_fwd (m := xMap) x_pre.1 hK0
  rw [← flatten_cutAt xCuts xSeg] at hb
  have f := segs_link xK0 _ _ x_segsLink hK hb
  rw [flatten_cutAt, flatten_cutAt] at f
  exact linkAtN_of f

/-- **Each running slot of leanXMSS is at its path in `xSeg`**, at the slot's arm: the statement
there answers the slot's command. -/
theorem x_slot_atom {C : CallRel} {rd : Reader} {σ : Val} {rest : List Stmt} {next : Prop}
    {kret : List E → Prop} (hb : Stmt.HoldsList C rd σ (xSeg ++ rest) next kret) (s : XSlot)
    (hs : Fast.xSlotRuns (xMap.rho σ) s) :
    ∃ st, SlotStmt xSeg σ (xPathS s (Fast.xSlotArm (xMap.rho σ) s)).1
        (xPathS s (Fast.xSlotArm (xMap.rho σ) s)).2.1 (xPathS s (Fast.xSlotArm (xMap.rho σ) s)).2.2 st ∧
      KeyLink xMap C rd σ kret st (Fast.xSlotCmd (xMap.rho σ) s) := by
  have hL := xSeg_link hb
  have hkm := xSeg_key_matches
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hkm
  cases s with
  | rand =>
    obtain ⟨st, hst, hk⟩ := hL 1 _ xmssRef_key_rand
    exact ⟨st, .inl ⟨rfl, rfl, getElem?_nthPos stmtKey xSeg 1 hst⟩, hk⟩
  | chain i =>
    obtain ⟨hi, h3⟩ := hs
    have hg : i / 4 < 18 := by omega
    obtain ⟨s0, hs0, hk⟩ := hL _ _ (xmssRef_key_grp hg)
    have hm := hkm.1 (i / 4) hg
    rw [hs0] at hm
    obtain ⟨x, arms, rfl, hx, j, hj, hxj, H⟩ := slot_in_arm hs0 hm hk
    have hj256 : j < 256 := by simpa using hj
    have harm : xArm (xMap.rho σ) (i / 4) = j :=
      logG_eq hj256 (by norm_num) (by rw [← hxj, hx]; rfl)
    have hd : byteDigit j (i % 4) ≠ 3 := by rw [← harm]; exact h3
    have hc := lxGroup_key_chain (i / 4) j (i % 4) (Nat.mod_lt _ (by decide)) hd
    rw [show 4 * (i / 4) + i % 4 = i by omega] at hc
    have hne : (lxChain (i / 4) j (tokStart j (i % 4)) i (byteDigit j (i % 4))) ≠ [] := by
      rw [← List.length_pos_iff, lxChain_length _ _ _ _ _ (byteDigit_lt _ _)]
      have := byteDigit_lt j (i % 4); omega
    obtain ⟨c0, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
    rw [hcs, List.head?_cons] at hc
    have hr : ((List.range 256).map (lxGroup (i / 4))).getD j [] = lxGroup (i / 4) j := by
      simp [List.getD_eq_getElem?_getD, hj256]
    rw [← hr] at hc
    obtain ⟨st, hst, hk1⟩ := H _ _ hc
    refine ⟨st, ?_, ?_⟩
    · simpa only [xPathS, Fast.xSlotArm, harm] using hst
    · simp only [Fast.xSlotCmd, xChainCmd, harm, hcs, List.headD_cons]
      exact hk1
  | sib z =>
    have hz : z < 32 := hs
    have hw : z / 8 < 4 := by omega
    obtain ⟨s0, hs0, hk⟩ := hL _ _ (xmssRef_key_win hw)
    have hm := hkm.2 (z / 8) hw
    rw [hs0] at hm
    obtain ⟨x, arms, rfl, hx, j, hj, hxj, H⟩ := slot_in_arm hs0 hm hk
    have hj256 : j < 256 := by simpa using hj
    have hwin : xWin (xMap.rho σ) (z / 8) = j :=
      logG_eq hj256 (by norm_num) (by rw [← hxj, hx]; rfl)
    have hc : ((xWindowArm (z / 8) j).filter cmdKey)[z % 8]? = some (xNode (z / 8) j (z % 8)) := by
      rw [xWindowArm_key]
      simp [Nat.mod_lt z (show 8 > 0 by decide)]
    have hr : ((List.range 256).map (xWindowArm (z / 8))).getD j [] = xWindowArm (z / 8) j := by
      simp [List.getD_eq_getElem?_getD, hj256]
    rw [← hr] at hc
    obtain ⟨st, hst, hk1⟩ := H _ _ hc
    refine ⟨st, ?_, ?_⟩
    · simpa only [xPathS, Fast.xSlotArm, hwin] using hst
    · simp only [Fast.xSlotCmd, xNodeCmd, hwin]
      exact hk1

end
end LeanVM.Guest.B1.Sig
