/-
  LeanVM.Guest.B1.Whir.OsKeccak

  `open_stacked`'s `KECCAK`s are exact: each permutation of its template permutes the sponge the stacked opening's
  transcript carries there.
-/

module

public import LeanVM.Guest.B1.Whir.FinishSplit
public import LeanVM.Guest.B1.Whir.RoundComplete
public import LeanVM.Guest.B1.Whir.CRounds
public import LeanVM.Guest.B1.Fs.SqueezePointKeccak
import LeanVM.Guest.B1.Common.PathArms
import LeanVM.Guest.Memory.Tree

/-!
# `open_stacked`'s permutations

Every `KECCAK` of `osBody c` is a top-level `osKeccak` (`fs_perm`'s flags) of a fold round (three each: the four
scalars, the nonce, `β`), of a non-final level's next commitment (the OOD value and the query nonce) or of its
batching challenge (`λ`); the `match` arms of `level_rate` hold none.

* `OsSite`: a permutation of the template, its message cells, token, output values and the Spec's sponge it
  permutes. `osSites c A0 D`: the template's, in order, along `osLevels`: from the state `A0` the parameter token
  names, a level's rounds chained by `rdS1`, `rdS3` and `roundState`, the commitment's nonce permutation continuing
  the state `(D l).P` (after the OOD squeezes) over the OOD value and the nonce, `λ` the squeeze of `(D l).Q` (after
  the positions' squeezes), its permutation the next level's start.
* `os_keccakExact`: a node of the template whose permutations write their sponges' words (`PermD`), whose own tokens
  name their sponges' permutations, whose incoming tokens from outside (the parameter, `squeeze_point_from`'s and
  `level_positions`' returns: `OsSite.ext`) name their sponges' states, is exact. The other incoming tokens are the
  token the permutation before wrote (`osSites_chain`, `tok_of_chain`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec

@[expose] public section

/-! ## Atoms on a path -/

/-- An atom of a `match` arm that is no `KECCAK`. -/
def Stmt.armNoK : Stmt → Bool
  | .atom a => !a.isKeccak
  | _ => false

/-- **A statement whose `KECCAK`s on a path are itself**: no `ite`, a `match`'s arms atoms without `KECCAK`. -/
def Stmt.kTop : Stmt → Bool
  | .ite .. => false
  | .match_ _ arms => arms.all fun a ↦ a.all Stmt.armNoK
  | _ => true

/-- A statement without `KECCAK`, nor in its arms. -/
def Stmt.noK : Stmt → Bool
  | .atom a => !a.isKeccak
  | s => Stmt.kTop s

variable {σ : Val}

theorem walk_armNoK : ∀ (arm : List Stmt), arm.all Stmt.armNoK = true →
    ∀ a, Ev.atom a ∈ (walk σ arm).evs → a.isKeccak = false
  | [], _, a, ha => by simp [walk, Out.evs] at ha
  | t :: arm, h, a, ha => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases t with
    | atom b =>
      rw [walk, walk1, show (Out.fall [Ev.atom b]).seq (walk σ arm) = (walk σ arm).pre [Ev.atom b] from rfl] at ha
      rcases mem_evs_pre ha with h1 | ⟨h1, -⟩
      · rw [List.mem_singleton, Ev.atom.injEq] at h1
        subst h1
        simpa [Stmt.armNoK] using h.1
      · exact walk_armNoK arm h.2 a h1
    | _ => simp [Stmt.armNoK] at h

/-- **A `KECCAK` on the path of a block of `kTop` statements is one of its statements.** -/
theorem walk_kTop : ∀ (ss : List Stmt), ss.all Stmt.kTop = true →
    ∀ a, Ev.atom a ∈ (walk σ ss).evs → a.isKeccak = true → Stmt.atom a ∈ ss
  | [], _, a, ha, _ => by simp [walk, Out.evs] at ha
  | s :: ss, h, a, ha, hk => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [walk] at ha
    rcases mem_evs_seq ha with ⟨h1, -⟩ | ⟨h2, -⟩
    · cases s with
      | atom b =>
        simp only [walk1, Out.evs, List.mem_singleton, Ev.atom.injEq] at h1
        subst h1
        exact List.mem_cons_self
      | ite _ _ _ => simp [Stmt.kTop] at h
      | match_ x arms =>
        rw [walk1] at h1
        obtain ⟨k, arm, hka, -, hw⟩ := walkArms_taken x arms 0 (List.ne_nil_of_mem h1)
        rw [← hw] at h1
        have h1' : (arms.all fun a ↦ a.all Stmt.armNoK) = true := h.1
        have harm : arm.all Stmt.armNoK = true :=
          List.all_eq_true.mp h1' arm (List.mem_of_getElem? hka)
        rw [walk_armNoK arm harm a h1] at hk
        exact absurd hk Bool.false_ne_true
      | call _ _ _ => simp [walk1, Out.evs] at h1
      | callIf c f args =>
        rw [walk1] at h1
        simp only [Out.evs] at h1
        split at h1 <;> simp at h1
      | dispatch x fs args rets => exact absurd h1 (pick_noAtom fs 0)
      | ret _ => simp [walk1, Out.evs] at h1
    · exact List.mem_cons_of_mem _ (walk_kTop ss h.2 a h2 hk)

/-! ## Blocks' `KECCAK`s -/

/-- **The `KECCAK`s of a block are among `ks`**, its statements `kTop`. -/
def KIn (l ks : List Stmt) : Prop :=
  l.all Stmt.kTop = true ∧ ∀ a, Stmt.atom a ∈ l → a.isKeccak = true → Stmt.atom a ∈ ks

theorem KIn.append {l1 l2 ks : List Stmt} (h1 : KIn l1 ks) (h2 : KIn l2 ks) : KIn (l1 ++ l2) ks := by
  refine ⟨by simp only [List.all_append, h1.1, h2.1, Bool.and_self], fun a ha hk ↦ ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · exact h1.2 a ha hk
  · exact h2.2 a ha hk

theorem KIn.mono {l ks ks' : List Stmt} (h : KIn l ks) (hs : ks ⊆ ks') : KIn l ks' :=
  ⟨h.1, fun a ha hk ↦ hs (h.2 a ha hk)⟩

theorem KIn.flatten {L : List (List Stmt)} {ks : List Stmt} (h : ∀ l ∈ L, KIn l ks) : KIn L.flatten ks := by
  refine ⟨?_, fun a ha hk ↦ ?_⟩
  · simp only [List.all_flatten, List.all_eq_true]
    exact fun l hl ↦ List.all_eq_true.mp (h l hl).1
  · obtain ⟨l, hl, ha⟩ := List.mem_flatten.mp ha
    exact (h l hl).2 a ha hk

/-- A block without `KECCAK`. -/
abbrev NoK (l : List Stmt) : Prop := l.all Stmt.noK = true

theorem kTop_of_noK {s : Stmt} (h : Stmt.noK s = true) : Stmt.kTop s = true := by
  cases s <;> first | rfl | exact h

theorem NoK.kIn {l : List Stmt} (h : NoK l) (ks : List Stmt) : KIn l ks := by
  refine ⟨List.all_eq_true.mpr fun s hs ↦ kTop_of_noK (List.all_eq_true.mp h s hs), fun a ha hk ↦ ?_⟩
  have := List.all_eq_true.mp h _ ha
  simp [Stmt.noK, hk] at this

theorem noK_append {a b : List Stmt} (ha : NoK a) (hb : NoK b) : NoK (a ++ b) := by
  simp only [NoK, List.all_append, ha, hb, Bool.and_self]

theorem noK_cons {s : Stmt} {a : List Stmt} (hs : Stmt.noK s = true) (ha : NoK a) : NoK (s :: a) := by
  simp only [NoK, List.all_cons, hs, ha, Bool.and_self]

theorem noK_flatten {l : List (List Stmt)} (h : ∀ a ∈ l, NoK a) : NoK l.flatten := by
  simp only [NoK, List.all_flatten, List.all_eq_true] at h ⊢
  exact h

/-- A block whose statements are `kTop` and each among `ks` or without `KECCAK`. -/
theorem kIn_of {l ks : List Stmt} (h : ∀ s ∈ l, Stmt.kTop s = true ∧ (s ∈ ks ∨ Stmt.noK s = true)) :
    KIn l ks :=
  ⟨List.all_eq_true.mpr fun s hs ↦ (h s hs).1,
    fun a ha hk ↦ (h _ ha).2.resolve_right (by simp [Stmt.noK, hk])⟩

/-! ## The blocks without `KECCAK` -/

theorem atom_isKeccak_rename (r : V → V) (a : Atom) : (a.rename r).isKeccak = a.isKeccak := by
  cases a <;> rfl

theorem renameList_armNoK (r : V → V) : ∀ (ss : List Stmt), ss.all Stmt.armNoK = true →
    (Stmt.renameList r ss).all Stmt.armNoK = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Stmt.renameList, List.all_cons, renameList_armNoK r ss h.2, Bool.and_true]
    cases s with
    | atom a => simpa [Stmt.rename, Stmt.armNoK, atom_isKeccak_rename] using h.1
    | _ => simp [Stmt.armNoK] at h

theorem renameArms_armNoK (r : V → V) : ∀ (arms : List (List Stmt)),
    (arms.all fun a ↦ a.all Stmt.armNoK) = true → ((Stmt.renameArms r arms).all fun a ↦ a.all Stmt.armNoK) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Stmt.renameArms, List.all_cons, renameList_armNoK r a h.1, renameArms_armNoK r as h.2,
      Bool.and_self]

theorem renameList_noK (r : V → V) : ∀ (ss : List Stmt), NoK ss → NoK (Stmt.renameList r ss)
  | [], _ => rfl
  | s :: ss, h => by
    simp only [NoK, List.all_cons, Bool.and_eq_true] at h
    refine noK_cons ?_ (renameList_noK r ss h.2)
    cases s with
    | atom a => simpa [Stmt.rename, Stmt.noK, atom_isKeccak_rename] using h.1
    | match_ x arms => exact renameArms_armNoK r arms h.1
    | ite _ _ _ => simp [Stmt.noK, Stmt.kTop] at h
    | _ => rfl

theorem gcPre_noK (b : ℕ) : NoK (gcPre b) := by
  simp only [NoK, gcPre, gcHead, gcTailPre, List.all_append, List.all_cons, List.all_nil, Stmt.noK,
    Atom.isKeccak, Bool.not_false, Bool.and_true, Bool.true_and, List.all_eq_true, List.mem_flatten, List.mem_map,
    List.mem_range]
  rintro s ⟨l, ⟨i, -, rfl⟩, hs⟩
  simp only [gcIterAt, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem gcInlineT_noK (b o : ℕ) (w tabs : V) : NoK (gcInlineT b o w tabs) := renameList_noK _ _ (gcPre_noK b)

theorem osMat_noK (b o k : ℕ) : NoK (osMat b o k).1 := by
  unfold osMat; split_ifs <;> rfl

theorem osMatP_noK (P : List (ℕ × ℕ × ℕ)) (m : List OsMat) (b o k : ℕ) : NoK (osMatP P m b o k).1 := by
  unfold osMatP; split_ifs <;> rfl

theorem osMatS_noK (P : List (ℕ × ℕ × ℕ)) (b o : ℕ) (s : OsSt) : NoK (osMatS P b o s).1 :=
  osMatP_noK _ _ _ _ _

theorem osCurS_noK (s : OsSt) : NoK (osCurS s).1 := osMat_noK _ _ _

theorem osHeap_noK (e k : ℕ) : NoK (osHeap e k) := rfl

theorem osFinalMsg_noK (c : OsCfg) (lv : OsLv) (s : OsSt) : NoK (osFinalMsg c lv s).1 :=
  noK_append (osCurS_noK _) rfl

theorem osPositions_noK (c : OsCfg) (lvl : ℕ) (s : OsSt) : NoK (osPositions c lvl s).1 := rfl

theorem osQGrind_noK (s : OsSt) : NoK (osQGrind s).1 := gcInlineT_noK _ _ _ _

theorem osRates_noK (c : OsCfg) (lvl : ℕ) (s : OsSt) : NoK (osRates c lvl s).1 := by
  simp [osRates, NoK, Stmt.noK, Stmt.kTop, Stmt.armNoK, Atom.isKeccak, osCst, osCp, osMul]

theorem osHsCoefs_noK (src dst : ℕ) (sc : ℕ → ℕ) (si di : ℕ) :
    ∀ n i k, NoK (osHsCoefs src dst sc si di n i k).1
  | 0, _, _ => rfl
  | n + 1, i, k => by
    refine noK_append ?_ (osHsCoefs_noK src dst sc si di n (i + 1) _)
    unfold osHsCoef; split_ifs <;> rfl

theorem osHsMid_noK (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : NoK (osHsMid c lvl lv s).1 :=
  osHsCoefs_noK _ _ _ _ _ _ _ _

theorem osHsFinal_noK (c : OsCfg) (lv : OsLv) (s : OsSt) : NoK (osHsFinal c lv s).1 :=
  noK_append (osHeap_noK _ _) (osHsCoefs_noK _ _ _ _ _ _ _ _)

theorem osQueries_noK (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : NoK (osQueries c lvl lv s).1 := by
  have hm : ∀ P b o (s : OsSt), (osMatS P b o s).1.all Stmt.noK = true := osMatS_noK
  unfold osQueries
  dsimp only
  split_ifs <;> simp only [NoK, List.all_append, hm, List.all_cons, List.all_nil, Stmt.noK, Stmt.kTop,
    Atom.isKeccak, Bool.not_false, Bool.and_true, osCst, osLd]

theorem osGlue_noK (c : OsCfg) (lvl : ℕ) (s : OsSt) : NoK (osGlue c lvl s).1 := rfl

theorem osLanes_noK (c : OsCfg) : NoK (osLanes c) := by
  unfold osLanes
  refine noK_append (noK_append rfl ?_) rfl
  simp [NoK, Stmt.noK, Atom.isKeccak, osMul]

theorem osHead_noK (c : OsCfg) : NoK (osHead c).1 := by
  have hl := osLanes_noK c
  unfold NoK at hl ⊢
  simp only [osHead, List.all_append, hl, Bool.true_and]
  simp [osHeap, osLanesChk, Stmt.noK, Stmt.kTop, Atom.isKeccak, osCst, osLd, osMul, List.range_succ]

theorem osTailRounds_noK (tch : ℕ) : ∀ j n s, NoK (osTailRounds tch j n s).1
  | _, 0, _ => rfl
  | j, n + 1, _ => noK_append (noK_append (osCurS_noK _) (by
      by_cases hj : j = 0 <;> simp [NoK, hj, Stmt.noK, Stmt.kTop, Atom.isKeccak, osLd]))
      (osTailRounds_noK tch (j + 1) n _)

theorem osTail_noK (c : OsCfg) (s : OsSt) : NoK (osTail c s).1 := by
  unfold osTail
  refine noK_append (osHeap_noK _ _) (noK_append (osTailRounds_noK _ _ _ _) ?_)
  refine noK_flatten fun a ha ↦ ?_
  simp only [List.mem_map, List.mem_range] at ha
  obtain ⟨i, -, rfl⟩ := ha
  rfl

theorem osPtBlks_noK (c : OsCfg) (pt pt1 tch : ℕ) : ∀ i n k, NoK (osPtBlks c pt pt1 tch i n k).1
  | _, 0, _ => rfl
  | i, n + 1, k => by
    refine noK_append ?_ (osPtBlks_noK c pt pt1 tch (i + 1) n _)
    unfold osPtBlk; split <;> rfl

theorem osAfterRow_noK : ∀ srcs prev k, NoK (osAfterRow srcs prev k).1
  | [], _, _ => rfl
  | _ :: rest, none, _ => noK_cons rfl (osAfterRow_noK rest _ _)
  | _ :: rest, some _, _ => noK_cons rfl (noK_cons rfl (osAfterRow_noK rest _ _))

theorem osBasisRow_noK (bd : ℕ) : ∀ cs sc z nz k, NoK (osBasisRow bd cs sc z nz k).1
  | [], _, _, _, _ => rfl
  | (slot, src, inv) :: rest, sc, z, nz, k => by
    refine noK_append ?_ (osBasisRow_noK bd rest _ _ _ _)
    unfold osBasisBlk
    dsimp only
    split_ifs <;> simp [NoK, Stmt.noK, Atom.isKeccak, osCst, osLd, osMul, osAdd]

theorem osBasisLv_noK (c : OsCfg) (tch bd ls la lvl : ℕ) (lv : OsLv) (k : ℕ) :
    NoK (osBasisLv c tch bd ls la lvl lv k).1 :=
  noK_cons rfl (noK_append (osAfterRow_noK _ _ _) (noK_append rfl
    (noK_append (osBasisRow_noK _ _ _ _ _ _) rfl)))

theorem osBases_noK (c : OsCfg) (tch bd ls la : ℕ) : ∀ lvl lvs k, NoK (osBases c tch bd ls la lvl lvs k).1
  | _, [], _ => rfl
  | lvl, _ :: rest, _ => noK_append (osBasisLv_noK _ _ _ _ _ _ _ _)
      (osBases_noK c tch bd ls la (lvl + 1) rest _)

theorem osResidual_noK (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la lvl : ℕ) (lv : OsLv)
    (mats : List OsMat) (k : ℕ) : NoK (osResidual c rts tch ich bd ls la lvl lv mats k).1 := by
  unfold osResidual
  simp only [NoK, List.all_append]
  have hm : ∀ P ms b o k, (osMatP P ms b o k).1.all Stmt.noK = true := osMatP_noK
  simp [hm, Stmt.noK, Stmt.kTop, Atom.isKeccak, osLd, osMul, osAdd]

theorem osResiduals_noK (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la : ℕ) :
    ∀ lvl lvs mats k, NoK (osResiduals c rts tch ich bd ls la lvl lvs mats k).1
  | _, [], _, _ => rfl
  | lvl, _ :: rest, _, _ => noK_append (osResidual_noK _ _ _ _ _ _ _ _ _ _ _)
      (osResiduals_noK c rts tch ich bd ls la (lvl + 1) rest _ _)

theorem osOodFacs_noK (c : OsCfg) (sc : ℕ) : ∀ cs k, NoK (osOodFacs c sc cs k).1
  | [], _ => rfl
  | (_, _) :: rest, k => noK_append rfl (osOodFacs_noK c (k + 5) rest _)

theorem osOodWeight_noK (c : OsCfg) (tch prevCols ol : ℕ) (lv : OsLv) (k : ℕ) :
    NoK (osOodWeight c tch prevCols ol lv k).1 := noK_cons rfl (osOodFacs_noK _ _ _ _)

theorem osAcc_noK (acc : Option ℕ) (w k : ℕ) : NoK (osAcc acc w k).1 := by
  cases acc <;> rfl

theorem osOodWeights_noK (c : OsCfg) (tch : ℕ) :
    ∀ prevCols ol lvs acc k, NoK (osOodWeights c tch prevCols ol lvs acc k).1
  | _, _, [], _, _ => rfl
  | _, _, _ :: rest, _, _ => noK_append (osOodWeight_noK _ _ _ _ _ _)
      (noK_append (osAcc_noK _ _ _) (osOodWeights_noK c tch _ _ rest _ _))

theorem osFinishA_noK (c : OsCfg) (st : OsSt) (tch : ℕ) : NoK (osFinishA c st tch).1 := by
  unfold osFinishA
  dsimp only
  refine noK_append rfl (noK_append (osPtBlks_noK _ _ _ _ _ _ _) (noK_append (osHeap_noK _ _)
    (noK_append (osHeap_noK _ _) (noK_append (osHeap_noK _ _) (noK_append (osBases_noK _ _ _ _ _ _ _ _)
      (noK_append (osHeap_noK _ _) (noK_append rfl (noK_append (osResiduals_noK _ _ _ _ _ _ _ _ _ _ _)
        (noK_append (osOodWeights_noK _ _ _ _ _ _ _) rfl)))))))))

/-! ## The permutations -/

/-- **A permutation of the template**: its message cells, its token, its first output value (the challenge cell,
then the second cell and the token it writes), the Spec's sponge it permutes, and whether its token comes from
outside the chain of the body's permutations (a parameter or a callee's return). -/
structure OsSite where
  ins : List ℕ
  tok : ℕ
  out : ℕ
  s : Fs
  ext : Bool

/-- The site's statement. -/
def OsSite.stmt (x : OsSite) : Stmt := osKeccak x.ins x.tok x.out

/-- **The site's words are its sponge's**: its message cells the waiting scalars' (`permMsgs`), its challenge cell
and second cell the permutation's. -/
def PermD (σ : Val) (x : OsSite) : Prop :=
  (x.ins.map fun j ↦ σ (.n j)) = permMsgs x.s.pend ∧ σ (.n x.out) = challengeOf x.s.perm ∧
    σ (.n (x.out + 1)) = powCell x.s.perm

/-- **A level's Spec data the permutations read**: the rounds' words, five a round; the state the commitment's
nonce permutation continues (after the OOD point's squeezes), the OOD value and the query nonce it absorbs; the
state `λ`'s squeeze permutes (after the positions' squeezes). -/
structure OsLvSp where
  rw : List E
  P : KeccakState
  y0 : E
  nq : E
  Q : KeccakState

instance : Inhabited OsLvSp := ⟨⟨[], default, 0, 0, default⟩⟩

/-- A round's three permutations from the value `b`, the token `tok`, the state `A` and its words `xs`. -/
def osRoundSites (c : OsCfg) (b tok : ℕ) (ext : Bool) (A : KeccakState) (xs : List E) : List OsSite :=
  [⟨osMsg [b + 1, b + 2, b + 4, b + 5, b + 7, b + 8, b + 10, b + 11] (osZ c), tok, b + 12,
      ⟨A, [(xs.getD 0 0, dsObserve), (xs.getD 1 0, dsObserve), (xs.getD 2 0, dsObserve),
        (xs.getD 3 0, dsObserve)]⟩, ext⟩,
    ⟨osMsg [b + 16, b + 17] (osZ c), b + 14, b + 18, ⟨rdS1 A xs, [(xs.getD 4 0, dsPowNonce)]⟩, false⟩,
    ⟨osMsg [] (osZ c), b + 20, osRoundC b, ⟨rdS3 A xs, []⟩, false⟩]

/-- The rounds `i .. i + n - 1`'s permutations, from the state `A` and their words `xs`. -/
def osRoundsSites (c : OsCfg) : ℕ → ℕ → OsSt → Bool → KeccakState → List E → List OsSite
  | _, 0, _, _, _, _ => []
  | i, n + 1, s, ext, A, xs =>
    osRoundSites c s.k s.tok ext A (xs.take 5) ++
      osRoundsSites c (i + 1) n (osRound c i s).2 false (roundState A (xs.take 5)) (xs.drop 5)

/-- The state after `n` rounds from `A` over the words `xs`. -/
def osRoundsA : ℕ → KeccakState → List E → KeccakState
  | 0, A, _ => A
  | n + 1, A, xs => osRoundsA n (roundState A (xs.take 5)) (xs.drop 5)

/-- `squeeze_point_from`'s returned token in a non-final level's message (`osCommit`'s `q`). -/
def osCommitQ (c : OsCfg) (lvl : ℕ) (s : OsSt) : ℕ :=
  let cu := osCurS { s with k := s.k + 2 }
  let r := cu.2.2.k
  let g := r + 4 + gcLen levelOodGrind - 2
  (osMatS c.plan (osOodz c) ((lvl + 1) * ligColsCap) { cu.2.2 with k := g + 2 }).2.2.k

/-- A non-final level's next commitment's permutation: the OOD value and the query nonce on `P`. -/
def osCommitSite (c : OsCfg) (lvl : ℕ) (s : OsSt) (d : OsLvSp) : OsSite :=
  let q := osCommitQ c lvl s
  ⟨osMsg [q + 1 + 1, q + 1 + 2, q + 1 + 4, q + 1 + 5] (osZ c), q, q + 1 + 6,
    ⟨d.P, [(d.y0, dsObserve), (d.nq, dsPowNonce)]⟩, true⟩

/-- A non-final level's `λ`: the squeeze of `Q`, from `level_positions`' returned token. -/
def osLamSite (c : OsCfg) (s : OsSt) (d : OsLvSp) : OsSite := ⟨osMsg [] (osZ c), s.tok, s.k, ⟨d.Q, []⟩, true⟩

/-- The state entering a level's `λ`: after its message, the query grind and the positions. -/
def osLamSt (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : OsSt :=
  (osPositions c lvl (osQGrind (osCommit c lvl lv (osRounds c lv.foldsOff lv.folds (osRates c lvl s).2).2).2).2).2

/-- **A level's permutations**: its rounds', then, at a non-final level, its commitment's and `λ`'s. -/
def osLevelSites (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) (ext : Bool) (A : KeccakState) (d : OsLvSp) :
    List OsSite :=
  osRoundsSites c lv.foldsOff lv.folds (osRates c lvl s).2 ext A d.rw ++
    if lvl = c.yrLevel then []
    else [osCommitSite c lvl (osRounds c lv.foldsOff lv.folds (osRates c lvl s).2).2 d,
      osLamSite c (osLamSt c lvl lv s) d]

/-- The levels `lvl ..`'s permutations, from the state `A`; the next level starts at `λ`'s permutation. -/
def osLevelsSites (c : OsCfg) (D : ℕ → OsLvSp) : ℕ → List OsLv → OsSt → Bool → KeccakState → List OsSite
  | _, [], _, _, _ => []
  | lvl, lv :: rest, s, ext, A =>
    osLevelSites c lvl lv s ext A (D lvl) ++
      osLevelsSites c D (lvl + 1) rest (osLevel c lvl lv s).2 (decide (lvl = c.yrLevel)) (⟨(D lvl).Q, []⟩ : Fs).perm

/-- **The template's permutations**, from the state `A0` the parameter token names, the levels' data `D`. -/
def osSites (c : OsCfg) (A0 : KeccakState) (D : ℕ → OsLvSp) : List OsSite :=
  osLevelsSites c D 0 c.levels (osHead c).2 true A0

/-! ## The blocks' permutations are the sites' -/

theorem osRound_kIn (c : OsCfg) (i : ℕ) (s : OsSt) (ext : Bool) (A : KeccakState) (xs : List E) :
    KIn (osRound c i s).1 ((osRoundSites c s.k s.tok ext A xs).map OsSite.stmt) := by
  have hg := gcInlineT_noK foldGrind (s.k + 21) (.n (s.k + 19)) (.n osTabs)
  unfold osRound osRoundCore
  dsimp only
  refine KIn.append ?_ (KIn.append ?_ (KIn.append (hg.kIn _) ?_))
  · refine NoK.kIn ?_ _
    simp [NoK, Stmt.noK, Atom.isKeccak, osLd, osCp, osCst, List.range_succ]
  · exact kIn_of (by simp [osRoundSites, OsSite.stmt, Stmt.kTop, Stmt.noK, Atom.isKeccak, osKeccak, osLd, osCp, osCst])
  · exact kIn_of (by simp [osRoundSites, OsSite.stmt, Stmt.kTop, Stmt.noK, Atom.isKeccak, osKeccak, osLd, osMul,
      osAdd])

theorem osRounds_kIn (c : OsCfg) : ∀ (i n : ℕ) (s : OsSt) (ext : Bool) (A : KeccakState) (xs : List E),
    KIn (osRounds c i n s).1 ((osRoundsSites c i n s ext A xs).map OsSite.stmt)
  | _, 0, _, _, _, _ => NoK.kIn rfl _
  | i, n + 1, s, ext, A, xs => by
    simp only [osRounds, osRoundsSites, List.map_append]
    exact KIn.append ((osRound_kIn c i s ext A _).mono (List.subset_append_left _ _))
      ((osRounds_kIn c (i + 1) n _ false _ _).mono (List.subset_append_right _ _))

theorem osCommit_kIn (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) (d : OsLvSp) :
    KIn (osCommit c lvl lv s).1 [(osCommitSite c lvl s d).stmt] := by
  unfold osCommit
  dsimp only
  refine KIn.append (NoK.kIn (osHeap_noK _ _) _) (KIn.append (NoK.kIn (osCurS_noK _) _)
    (KIn.append (NoK.kIn rfl _) (KIn.append (NoK.kIn (gcInlineT_noK _ _ _ _) _)
      (KIn.append (NoK.kIn rfl _) (KIn.append (NoK.kIn (osMatS_noK _ _ _ _) _) ?_)))))
  exact kIn_of (by simp [osCommitSite, osCommitQ, OsSite.stmt, Stmt.kTop, Stmt.noK, Atom.isKeccak, osKeccak, osLd,
    osCp, osCst])

theorem osLam_kIn (c : OsCfg) (s : OsSt) (d : OsLvSp) : KIn (osLam c s).1 [(osLamSite c s d).stmt] := by
  unfold osLam
  exact kIn_of (by simp [osLamSite, OsSite.stmt, Stmt.kTop, Stmt.noK, Atom.isKeccak, osKeccak, osCst, osAdd, osMul])

theorem osLevel_kIn (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) (ext : Bool) (A : KeccakState) (d : OsLvSp) :
    KIn (osLevel c lvl lv s).1 ((osLevelSites c lvl lv s ext A d).map OsSite.stmt) := by
  have hR := (osRounds_kIn c lv.foldsOff lv.folds (osRates c lvl s).2 ext A d.rw).mono
    (show _ ⊆ (osLevelSites c lvl lv s ext A d).map OsSite.stmt by
      simp only [osLevelSites, List.map_append]; exact List.subset_append_left _ _)
  unfold osLevel
  dsimp only
  by_cases hfin : lvl = c.yrLevel
  · simp only [ite_eq_left hfin]
    refine KIn.append (NoK.kIn (osRates_noK _ _ _) _) (KIn.append hR (KIn.append
      (NoK.kIn (osFinalMsg_noK _ _ _) _) (KIn.append (NoK.kIn (osQGrind_noK _) _)
      (KIn.append (NoK.kIn (osPositions_noK _ _ _) _) (KIn.append (NoK.kIn rfl _)
      (KIn.append (NoK.kIn (osHsFinal_noK _ _ _) _) (KIn.append (NoK.kIn (osQueries_noK _ _ _ _) _)
      (NoK.kIn rfl _))))))))
  · simp only [ite_eq_right hfin]
    have hS : ∀ y ∈ [osCommitSite c lvl (osRounds c lv.foldsOff lv.folds (osRates c lvl s).2).2 d,
        osLamSite c (osLamSt c lvl lv s) d], y.stmt ∈ (osLevelSites c lvl lv s ext A d).map OsSite.stmt :=
      fun y hy ↦ List.mem_map_of_mem (by
        simp only [osLevelSites, ite_eq_right hfin]; exact List.mem_append_right _ hy)
    refine KIn.append (NoK.kIn (osRates_noK _ _ _) _) (KIn.append hR (KIn.append
      ((osCommit_kIn c lvl lv _ d).mono fun _ hy ↦ by
        rw [List.mem_singleton.mp hy]; exact hS _ List.mem_cons_self)
      (KIn.append (NoK.kIn (osQGrind_noK _) _)
      (KIn.append (NoK.kIn (osPositions_noK _ _ _) _) (KIn.append
        ((osLam_kIn c (osLamSt c lvl lv s) d).mono fun _ hy ↦ by
          rw [List.mem_singleton.mp hy]; exact hS _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (KIn.append (NoK.kIn (osHsMid_noK _ _ _ _) _) (KIn.append (NoK.kIn (osQueries_noK _ _ _ _) _)
      (NoK.kIn (osGlue_noK _ _ _) _))))))))

theorem osLevels_kIn (c : OsCfg) (D : ℕ → OsLvSp) : ∀ (lvl : ℕ) (lvs : List OsLv) (s : OsSt) (ext : Bool)
    (A : KeccakState), KIn (osLevels c lvl lvs s).1 ((osLevelsSites c D lvl lvs s ext A).map OsSite.stmt)
  | _, [], _, _, _ => NoK.kIn rfl _
  | lvl, lv :: rest, s, ext, A => by
    simp only [osLevels, osLevelsSites, List.map_append]
    exact KIn.append ((osLevel_kIn c lvl lv s ext A _).mono (List.subset_append_left _ _))
      ((osLevels_kIn c D (lvl + 1) rest _ _ _).mono (List.subset_append_right _ _))

/-- **The body's `KECCAK`s are the sites'.** -/
theorem osBody_kIn (c : OsCfg) (A0 : KeccakState) (D : ℕ → OsLvSp) :
    KIn (osBody c) ((osSites c A0 D).map OsSite.stmt) := by
  rw [osBody_eq]
  unfold osBodyA
  dsimp only
  exact KIn.append (KIn.append (NoK.kIn (osHead_noK c) _) (KIn.append (osLevels_kIn c D 0 c.levels _ true A0)
    (KIn.append (NoK.kIn (osTail_noK _ _) _) (NoK.kIn (osFinishA_noK _ _ _) _)))) (NoK.kIn rfl _)

/-! ## The sponges' chain -/

/-- **Each site whose token is from inside continues the one before it**: its token the one the site before wrote,
its state that site's permutation. -/
def OsChain : Option OsSite → List OsSite → Prop
  | _, [] => True
  | p, x :: xs =>
    (x.ext = false → ∃ y, p = some y ∧ x.tok = y.out + 2 ∧ x.s.state = y.s.perm) ∧ OsChain (some x) xs

/-- The last site of `l`, else `p`. -/
def lastOr (p : Option OsSite) (l : List OsSite) : Option OsSite := l.foldl (fun _ x ↦ some x) p

theorem osChain_append : ∀ (p : Option OsSite) (l1 l2 : List OsSite),
    OsChain p l1 → OsChain (lastOr p l1) l2 → OsChain p (l1 ++ l2)
  | _, [], _, _, h2 => h2
  | _, x :: xs, l2, ⟨hx, h1⟩, h2 => ⟨hx, osChain_append (some x) xs l2 h1 h2⟩

theorem lastOr_append (p : Option OsSite) (l1 l2 : List OsSite) : lastOr p (l1 ++ l2) = lastOr (lastOr p l1) l2 := by
  simp only [lastOr, List.foldl_append]

/-- **The site `p` ends where `tok` and `A` begin**: it writes the token `tok` naming its permutation `A`. -/
def Ends (p : Option OsSite) (tok : ℕ) (A : KeccakState) : Prop :=
  ∃ y, p = some y ∧ tok = y.out + 2 ∧ A = y.s.perm

/-- **A round leaves its `β` permutation's state.** -/
theorem roundState_rdS3 (A : KeccakState) (xs : List E) : roundState A xs = (⟨rdS3 A xs, []⟩ : Fs).perm := by
  have h := (rd_sponges A (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0) (xs.getD 4 0)).2.2
  have e : rdS4 A [xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0, xs.getD 4 0] = rdS4 A xs := by
    simp [rdS4, rdS3, rdS1]
  rw [roundState, h, e]
  rfl

theorem osRoundsSites_chain (c : OsCfg) : ∀ (i n : ℕ) (s : OsSt) (ext : Bool) (A : KeccakState) (xs : List E)
    (p : Option OsSite), (ext = false → Ends p s.tok A) →
      OsChain p (osRoundsSites c i n s ext A xs) ∧
        ((ext = false ∨ n ≠ 0) → Ends (lastOr p (osRoundsSites c i n s ext A xs)) (osRounds c i n s).2.tok
          (osRoundsA n A xs))
  | _, 0, _, _, _, _, _, h => ⟨trivial, fun h0 ↦ by
      rcases h0 with h0 | h0
      · exact h h0
      · exact absurd rfl h0⟩
  | i, n + 1, s, ext, A, xs, p, h => by
    have ih := osRoundsSites_chain c (i + 1) n (osRound c i s).2 false (roundState A (xs.take 5)) (xs.drop 5)
    simp only [osRoundsSites]
    set x5 := xs.take 5
    have hc : OsChain p (osRoundSites c s.k s.tok ext A x5) := by
      refine ⟨fun he ↦ ?_, fun _ ↦ ⟨_, rfl, rfl, rfl⟩, fun _ ↦ ⟨_, rfl, rfl, rfl⟩, trivial⟩
      obtain ⟨y, hy, ht, hA⟩ := h he
      exact ⟨y, hy, ht, hA⟩
    have hl : lastOr p (osRoundSites c s.k s.tok ext A x5) = some ⟨osMsg [] (osZ c), s.k + 20, osRoundC s.k,
        ⟨rdS3 A x5, []⟩, false⟩ := rfl
    have he : Ends (lastOr p (osRoundSites c s.k s.tok ext A x5)) (osRound c i s).2.tok (roundState A x5) :=
      ⟨_, hl, rfl, roundState_rdS3 A x5⟩
    obtain ⟨hc2, he2⟩ := ih (lastOr p (osRoundSites c s.k s.tok ext A x5)) fun _ ↦ he
    refine ⟨osChain_append _ _ _ hc hc2, fun _ ↦ ?_⟩
    rw [lastOr_append]
    have := he2 (.inl rfl)
    simpa only [osRounds, osRoundsA] using this

theorem osQueries_tok (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : (osQueries c lvl lv s).2.tok = s.tok := by
  unfold osQueries
  dsimp only
  split_ifs <;> rfl

theorem osLevel_tok_mid (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) (hfin : lvl ≠ c.yrLevel) :
    (osLevel c lvl lv s).2.tok = (osLamSt c lvl lv s).k + 2 := by
  simp only [osLevel, hfin, ↓reduceIte, osLamSt]
  exact osQueries_tok _ _ _ _

theorem osLevelsSites_chain (c : OsCfg) (D : ℕ → OsLvSp) : ∀ (lvl : ℕ) (lvs : List OsLv) (s : OsSt) (ext : Bool)
    (A : KeccakState) (p : Option OsSite), (ext = false → Ends p s.tok A) →
      OsChain p (osLevelsSites c D lvl lvs s ext A)
  | _, [], _, _, _, _, _ => trivial
  | lvl, lv :: rest, s, ext, A, p, h => by
    simp only [osLevelsSites]
    obtain ⟨hr, her⟩ := osRoundsSites_chain c lv.foldsOff lv.folds (osRates c lvl s).2 ext A (D lvl).rw p h
    by_cases hfin : lvl = c.yrLevel
    · have hL : osLevelSites c lvl lv s ext A (D lvl) =
          osRoundsSites c lv.foldsOff lv.folds (osRates c lvl s).2 ext A (D lvl).rw := by
        simp only [osLevelSites, ite_eq_left hfin, List.append_nil]
      rw [hL]
      exact osChain_append _ _ _ hr (osLevelsSites_chain c D (lvl + 1) rest _ _ _ _ fun h' ↦ by simp [hfin] at h')
    · have hL : osLevelSites c lvl lv s ext A (D lvl) =
          osRoundsSites c lv.foldsOff lv.folds (osRates c lvl s).2 ext A (D lvl).rw ++
            [osCommitSite c lvl (osRounds c lv.foldsOff lv.folds (osRates c lvl s).2).2 (D lvl),
              osLamSite c (osLamSt c lvl lv s) (D lvl)] := by
        simp only [osLevelSites, ite_eq_right hfin]
      rw [hL]
      refine osChain_append _ _ _ (osChain_append _ _ _ hr
        ⟨fun h' ↦ by simp [osCommitSite] at h', fun h' ↦ by simp [osLamSite] at h', trivial⟩)
        (osLevelsSites_chain c D (lvl + 1) rest _ _ _ _ fun _ ↦ ?_)
      rw [lastOr_append]
      exact ⟨_, rfl, osLevel_tok_mid c lvl lv s hfin, rfl⟩

theorem osSites_chain (c : OsCfg) (A0 : KeccakState) (D : ℕ → OsLvSp) : OsChain none (osSites c A0 D) :=
  osLevelsSites_chain c D 0 c.levels _ true A0 none fun h ↦ by cases h

/-- **Every token a site continues names its state**, from the own tokens and the outside ones. -/
theorem tok_of_chain {rd : Reader} : ∀ (p : Option OsSite) (l : List OsSite), OsChain p l →
    (∀ y, p = some y → rd.TokenOf (σ (.n (y.out + 2))) y.s.perm) →
    (∀ x ∈ l, rd.TokenOf (σ (.n (x.out + 2))) x.s.perm) →
    (∀ x ∈ l, x.ext = true → rd.TokenOf (σ (.n x.tok)) x.s.state) →
    ∀ x ∈ l, rd.TokenOf (σ (.n x.tok)) x.s.state
  | _, [], _, _, _, _ => fun _ h ↦ absurd h List.not_mem_nil
  | p, x :: xs, ⟨hx, hc⟩, hp, hown, hext => by
    have hx' : rd.TokenOf (σ (.n x.tok)) x.s.state := by
      cases he : x.ext
      · obtain ⟨y, rfl, ht, hs⟩ := hx he
        rw [ht, hs]
        exact hp y rfl
      · exact hext x List.mem_cons_self he
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx'
    · exact tok_of_chain (some x) xs hc (fun y hy ↦ by cases hy; exact hown x List.mem_cons_self)
        (fun z hz ↦ hown z (List.mem_cons_of_mem _ hz)) (fun z hz ↦ hext z (List.mem_cons_of_mem _ hz)) z hz

/-! ## The sites' sponges take at most four scalars -/

theorem osRoundsSites_pend (c : OsCfg) : ∀ (i n : ℕ) (s : OsSt) (ext : Bool) (A : KeccakState) (xs : List E),
    ∀ x ∈ osRoundsSites c i n s ext A xs, x.s.pend.length ≤ 4
  | _, 0, _, _, _, _ => fun _ h ↦ absurd h List.not_mem_nil
  | i, n + 1, s, ext, A, xs => fun x hx ↦ by
    simp only [osRoundsSites, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [osRoundSites, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    · exact osRoundsSites_pend c (i + 1) n _ false _ _ x hx

theorem osSites_pend (c : OsCfg) (A0 : KeccakState) (D : ℕ → OsLvSp) :
    ∀ x ∈ osSites c A0 D, x.s.pend.length ≤ 4 := by
  suffices h : ∀ lvl lvs s ext A, ∀ x ∈ osLevelsSites c D lvl lvs s ext A, x.s.pend.length ≤ 4 from h _ _ _ _ _
  intro lvl lvs
  induction lvs generalizing lvl with
  | nil => intro _ _ _ x hx; exact absurd hx List.not_mem_nil
  | cons lv rest ih =>
    intro s ext A x hx
    simp only [osLevelsSites, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [osLevelSites, List.mem_append] at hx
      rcases hx with hx | hx
      · exact osRoundsSites_pend c _ _ _ _ _ _ x hx
      · split_ifs at hx
        · exact absurd hx List.not_mem_nil
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> simp [osCommitSite, osLamSite]
    · exact ih _ _ _ _ x hx

/-! ## The node -/

/-- **A site is exact** when it writes its sponge's words and its tokens name its state and permutation. -/
theorem site_keccakExact {rd : Reader} {x : OsSite} (hp : x.s.pend.length ≤ 4) (hd : PermD σ x)
    (ht : rd.TokenOf (σ (.n x.tok)) x.s.state) (ht' : rd.TokenOf (σ (.n (x.out + 2))) x.s.perm) :
    KeccakExact rd σ (.keccak (x.ins.map V.n) (.n x.tok) (osRun x.out 3) 0 fsFlags) := by
  obtain ⟨hm, hc, hd⟩ := hd
  have e : osRun x.out 3 = [.n x.out, .n (x.out + 1), .n (x.out + 2)] := rfl
  rw [e]
  exact keccakExact_perm hp (by rw [List.map_map]; exact hm) ht hc hd ht'

/-- **`open_stacked`'s node is exact**: a node of a function whose body is the template at `c`, whose permutations
write their sponges' words, whose own tokens name their sponges' permutations and whose tokens from outside (the
parameter, `squeeze_point_from`'s and `level_positions`' returns) name their sponges' states. -/
theorem os_keccakExact {c : OsCfg} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hb : fn.body = osBody c) {rd : Reader} {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    {A0 : KeccakState} {D : ℕ → OsLvSp} (hd : ∀ x ∈ osSites c A0 D, PermD σ x)
    (hown : ∀ x ∈ osSites c A0 D, rd.TokenOf (σ (.n (x.out + 2))) x.s.perm)
    (hext : ∀ x ∈ osSites c A0 D, x.ext = true → rd.TokenOf (σ (.n x.tok)) x.s.state) :
    KeccakExactAt coreProgram rd f σ := by
  have hK := osBody_kIn c A0 D
  rw [← hb] at hK
  have htok := tok_of_chain none _ (osSites_chain c A0 D) (fun _ h ↦ by cases h) hown hext
  refine keccakExactAt_of_find hf hw fun a ha hk ↦ ?_
  have hm := hK.2 a (walk_kTop _ hK.1 a (by rw [hw]; exact ha) hk) hk
  obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
  simp only [OsSite.stmt, osKeccak, Stmt.atom.injEq] at he
  rw [← he]
  exact site_keccakExact (osSites_pend c A0 D x hx) (hd x hx) (htok x hx) (hown x hx)

/-- **The tokens a node of the template continues and writes**: its own tokens naming its sites' permutations,
those from outside naming their sites' states. -/
def OsTok (c : OsCfg) (A0 : KeccakState) (D : ℕ → OsLvSp) (rd : Reader) (σ : Val) : Prop :=
  (∀ x ∈ osSites c A0 D, rd.TokenOf (σ (.n (x.out + 2))) x.s.perm) ∧
    ∀ x ∈ osSites c A0 D, x.ext = true → rd.TokenOf (σ (.n x.tok)) x.s.state

end
end LeanVM.Guest.B1.Whir
