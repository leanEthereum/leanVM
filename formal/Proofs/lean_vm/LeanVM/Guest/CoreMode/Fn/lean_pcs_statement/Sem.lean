/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_statement.Sem

  `lean_pcs_statement`'s semantic obligations (`CoreMode.SemF`): the lanes `lean_pcs_pack` reads are its own
  strands' cells, and the message it hashes is written before `lean_pcs_shake`'s call. Its last
  lane's strand is not empty.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.HashSemDefs
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_statement.Data
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_statement.Fam
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Site
public import LeanVM.Guest.B1.LeanPcs.StatementPlaced
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.CoreMode.Fam.FoldDefs
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Core.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_statement»
import Mathlib.Data.List.TakeWhile

/-!
# `lean_pcs_statement`: the message's cells

`lean_pcs_statement` has no contract of its own. It owes `lean_pcs_pack` the lanes it reads (`packLanes`),
cells of its own five strands at `hl` (`stmtStrand`), and `lean_pcs_shake` the message's cells (`hashMsg`),
written before the call by its own stores and by `lean_pcs_pack`'s run (`packRun`). The body is a `match` on
`rsel` of constants, then a flat run: the kernel checks each of the `LEAN_PCS_PERIOD` arms' runs (`snArmB`). At
`ksel = g^(k - 1)`, `k - 1 = LEAN_PCS_PERIOD · m + r`, the arm `r`'s words times `g^m`'s powers are the shape
of `k` claims (`statement_arm_eq`).
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_statement

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
open LeanVM.Guest.B1 (flEvs atomsOf DispOk walk_flat word_gpowM)
open LeanVM.Guest.B1.Digest (notDisp dispOk_of)
open LeanVM.Guest.B1.LeanPcs (hashLast leanPcsTails leanPcsMaxClaims leanPcsPeriod statementHalf statementWhole
  statementSel statementShape_ok statement_arm_eq leanPcsPeriodCells leanPcsPeriodPairs snPre snSel snSelOk snSel_parts sn_body sn_arms walk_sel_ret)
open LeanVM.Guest.EndExec (prodIs prodIs_sound)
open LeanVM.Guest.CoreMode.Own.opening_queries (prefix_of_mem)
open LeanVM.Core.Value (gen_pow_eq_ofK gen_pow_inj)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- `lean_pcs_statement`'s values the obligations name. -/
abbrev vHl : V := .n (val% «lean_pcs_statement» "hl")
abbrev vKsel : V := .n (val% «lean_pcs_statement» "ksel")
abbrev vMsg : V := .n (val% «lean_pcs_statement» "msg")
abbrev vS6 : V := .n (val% «lean_pcs_statement» "s6#1")
abbrev vTail : V := .n (val% «lean_pcs_statement» "tail")
abbrev vHalf : V := .n (val% «lean_pcs_statement» "half_g")
abbrev vPairs : V := .n (val% «lean_pcs_statement» "pairs_g")
abbrev vSel : V := .n (val% «lean_pcs_statement» "sel")
abbrev vRsel : V := .n (val% «lean_pcs_statement» "rsel")
abbrev vPeriods : V := .n (val% «lean_pcs_statement» "periods")
abbrev vHalfArm : V := .n (val% «lean_pcs_statement» "half_arm")
abbrev vPairsArm : V := .n (val% «lean_pcs_statement» "pairs_arm")

/-- A statement that enters no call of `f`: an atom, a branch of atoms, a call of another function.
-/
def callFree (f : FnId) : Stmt → Bool
  | .atom _ => true
  | .ite .. => true
  | .call g _ _ => !Nat.beq g f
  | .callIf _ g _ => !Nat.beq g f
  | _ => false

/-- A store or load through `p` at `off`. -/
def isLoadS (p : V) (off : ℕ) : Stmt → Bool
  | .atom (.load _ p' off') => vBeq p' p && Nat.beq off' off
  | _ => false

/-- A statement's atom. -/
def atomS : Stmt → Option Atom
  | .atom a => some a
  | _ => none

/-- `x` is a copy of the constant `g^e`, `e < 2^20`, the constant by its bits (`Pow.gpowM`). -/
def powIs (atoms : List Atom) (x : V) (e : ℕ) : Bool :=
  Nat.blt e 1048576 && atoms.any fun
    | .copy d c => vBeq d x && atoms.any (B1.Digest.isConstAt c (Pow.gpowM e) 0)
    | _ => false

/-- **The check of the statements `A` before `lean_pcs_shake`'s call**, at the arm's shape `half = g^h`,
`pairs = g^p`, `sel = g^s`: the stores of the two tag cells, `pack`'s call on the lanes, the cells from `msg·g^2`
and `half_g`, a branch storing at `tail·g^2` on either side, `tail = msg·half_g`, the arm's
constants, `half_g` and `pairs_g` the arm's times `periods^LEAN_PCS_PERIOD_CELLS` and
`periods^LEAN_PCS_PERIOD_PAIRS`, and `ksel = rsel · periods^LEAN_PCS_PERIOD`. -/
noncomputable def snSemB (pack : FnId) (A : List Stmt) (h p s : ℕ) : Bool :=
  A.any (isLoadS vMsg 0) && A.any (isLoadS vMsg 1) &&
    A.any (fun st ↦ match st with
      | .call g args rets => Nat.beq g pack && decide (args = [vHl, vS6, vHalf]) && rets.isEmpty
      | _ => false) &&
    A.any (fun st ↦ match st with
      | .ite _ z n => z.any (isLoadS vTail 2) && n.any (isLoadS vTail 2)
      | _ => false) &&
    prodIs (A.filterMap atomS) vS6 vMsg vMsg 0 2 && decide (B1.Digest.mulOf (A.filterMap atomS) vTail = some (vMsg, vHalf)) &&
    powIs (A.filterMap atomS) vHalfArm h && powIs (A.filterMap atomS) vPairsArm p &&
    powIs (A.filterMap atomS) vSel s &&
    prodIs (A.filterMap atomS) vHalf vHalfArm vPeriods leanPcsPeriodCells 0 &&
    prodIs (A.filterMap atomS) vPairs vPairsArm vPeriods leanPcsPeriodPairs 0 &&
    prodIs (A.filterMap atomS) vKsel vRsel vPeriods leanPcsPeriod 0

/-- **The check of the run at arm `r`**, the shape of `r + 1` claims: its first statement that may enter
`lean_pcs_shake` is a call of it, and the statements before it are the message's (`snSemB`). -/
noncomputable def snArmB (r : ℕ) : Bool :=
  (match (snSel r).dropWhile (callFree fn_idx% «lean_pcs_shake») with
    | .call g _ _ :: _ => Nat.beq g fn_idx% «lean_pcs_shake»
    | _ => false) &&
    snSemB fn_idx% «lean_pcs_pack» ((snSel r).takeWhile (callFree fn_idx% «lean_pcs_shake»))
      (statementHalf (r + 1)) (statementWhole (r + 1) / 2) (statementSel (r + 1))

end

public section

variable {rd : Reader} {σ : Val}

/-- **The kernel's check of the arms.** -/
theorem snArm_all : (List.range leanPcsPeriod).all snArmB = true := by decide +kernel

/-- **The top-level range checks**: `ksel` below `LEAN_PCS_MAX_CLAIMS`, the hinted `periods` below
`LEAN_PCS_MAX_CLAIMS / LEAN_PCS_PERIOD + 1` and `rsel` below `LEAN_PCS_PERIOD`. -/
theorem sn_rc :
    Res.rcBound (Res.topAtoms (fn% «lean_pcs_statement»).body) vKsel = some leanPcsMaxClaims ∧
      Res.rcBound (Res.topAtoms (fn% «lean_pcs_statement»).body) vPeriods =
        some (leanPcsMaxClaims / leanPcsPeriod + 1) ∧
      Res.rcBound (Res.topAtoms (fn% «lean_pcs_statement»).body) vRsel = some leanPcsPeriod := by
  decide +kernel

/-- Its parameters `hl, out, ksel, tabs`. -/
theorem sn_params :
    (fn% «lean_pcs_statement»).params = [vHl, .n (val% «lean_pcs_statement» "out"), vKsel,
      .n (val% «lean_pcs_statement» "tabs")] := by
  decide +kernel

theorem powIs_sound {atoms : List Atom} {x : V} {e : ℕ} (h : powIs atoms x e = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : σ x = gen ^ e := by
  unfold powIs at h
  rw [Bool.and_eq_true] at h
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h.2
  cases a with
  | copy d c =>
    simp only [Bool.and_eq_true] at hp
    obtain rfl := vBeq_iff.mp hp.1
    rw [show σ d = σ c from hat _ ha, B1.Digest.const_sound hp.2 hat]
    exact word_gpowM (lt_of_lt_of_le (by simpa only [Nat.blt_eq] using h.1) (by decide))
  | _ => cases hp

/-- A statement that enters no call of `f` has no call event of `f`. -/
theorem callFree_evs {f : FnId} {st : Stmt} (h : callFree f st = true) (args rets : List V) :
    Ev.call f args rets ∉ flEvs σ st := by
  intro hm
  cases st with
  | atom a =>
    have hm' : Ev.call f args rets ∈ [Ev.atom a] := hm
    rw [List.mem_singleton] at hm'
    cases hm'
  | ite c z n =>
    have hm' : Ev.call f args rets ∈ Ev.inK c :: atomsOf (if σ c = 0 then z else n) := hm
    rcases List.mem_cons.mp hm' with e | hm''
    · cases e
    · unfold atomsOf at hm''
      obtain ⟨s, -, hs⟩ := List.mem_filterMap.mp hm''
      cases s <;> simp at hs
  | call g a r =>
    have hne : g ≠ f := fun e ↦ by
      subst e
      simp [callFree] at h
    have hm' : Ev.call f args rets ∈ [Ev.call g a r] := hm
    rw [List.mem_singleton, Ev.call.injEq] at hm'
    exact hne hm'.1.symm
  | callIf c g a =>
    have hne : g ≠ f := fun e ↦ by
      subst e
      simp [callFree] at h
    have hm' :
        Ev.call f args rets ∈ [Ev.inK c, if σ c = 0 then Ev.skip g a else Ev.call g a []] := hm
    rcases List.mem_cons.mp hm' with e | hm''
    · cases e
    · rw [List.mem_singleton] at hm''
      split_ifs at hm''
      rw [Ev.call.injEq] at hm''
      exact hne hm''.1.symm
  | _ => cases h

/-- The atoms of statements whose events hold. -/
theorem atoms_of_evs {A : List Stmt} (hev : ∀ e ∈ A.flatMap (flEvs σ), e.Holds rd σ) :
    ∀ a ∈ A.filterMap atomS, a.Holds rd σ := fun a ha ↦ by
  obtain ⟨st, hst, hsa⟩ := List.mem_filterMap.mp ha
  cases st with
  | atom a' =>
    obtain rfl : a' = a := Option.some.inj hsa
    exact hev _ (List.mem_flatMap.mpr
      ⟨_, hst, show Ev.atom a' ∈ [Ev.atom a'] from List.mem_singleton.mpr rfl⟩)
  | _ => cases hsa

/-- **The words of the shape** the statements before `lean_pcs_shake`'s call are checked at: `half_g`
and `pairs_g` the arm's times `periods^LEAN_PCS_PERIOD_CELLS` and `periods^LEAN_PCS_PERIOD_PAIRS`, `sel`
the arm's, and `ksel = rsel · periods^LEAN_PCS_PERIOD`. -/
theorem snSem_shape {pack : FnId} {A : List Stmt} {h p s : ℕ} (hchk : snSemB pack A h p s = true)
    (hev : ∀ e ∈ A.flatMap (flEvs σ), e.Holds rd σ) :
    σ vHalf = gen ^ h * σ vPeriods ^ leanPcsPeriodCells ∧
      σ vPairs = gen ^ p * σ vPeriods ^ leanPcsPeriodPairs ∧ σ vSel = gen ^ s ∧
      σ vKsel = σ vRsel * σ vPeriods ^ leanPcsPeriod ∧ σ vTail = σ vMsg * σ vHalf := by
  simp only [snSemB, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, ht⟩, hha⟩, hpa⟩, hs⟩, hh⟩, hp⟩, hk⟩ := hchk
  have hat := atoms_of_evs hev
  refine ⟨?_, ?_, powIs_sound hs hat, ?_, B1.Digest.mulOf_sound (of_decide_eq_true ht) hat⟩
  · rw [prodIs_sound hh hat, powIs_sound hha hat, pow_zero, mul_one]
  · rw [prodIs_sound hp hat, powIs_sound hpa hat, pow_zero, mul_one]
  · rw [prodIs_sound hk hat, pow_zero, mul_one]

/-- **A cell of a strand**: the lane `d + 5 j` at the slot `0`'s word, `j` at most the exponent `r`
of the slot `2`'s. -/
theorem strand_cell {w : ℕ → E} {d r j : ℕ} (hk : w 2 = gen ^ r) (hr : r + 1 < capE) (hj : j ≤ r) :
    (stmtStrand d).Set w ((w 0).limb 0 * addressOfIndex (d + 5 * j)) := by
  have ehi : CCell.valW w ⟨[(2, 1)], 1⟩ = ofK (addressOfIndex (r + 1)) := by
    show w 2 ^ 1 * 1 * ofK (addressOfIndex 1) = _
    rw [pow_one, mul_one, hk, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK, ← pow_add]
  refine ⟨0, r + 1, j, rep_const (by decide), ?_, Nat.zero_le _, by omega, ?_⟩
  · show rep (CCell.valW w ⟨[(2, 1)], 1⟩) = some (r + 1)
    rw [ehi, rep_of hr]
  · show _ = (CCell.valW w ⟨[(0, 1)], d⟩ * ofK (addressOfIndex (5 * j))).limb 0
    simp only [CCell.valW, prodW, pow_one, mul_one]
    rw [B1.limb0_mul_ofK, B1.limb0_mul_ofK, mul_assoc, addressOfIndex, addressOfIndex,
        addressOfIndex, ← pow_add]

/-- **The lanes `lean_pcs_pack` reads are written at entry**: where `half_g = g^h`, `2 h ≤ 5 (r + 1)`,
`ksel = g^r` and the heap signature has the five strands among its runs, a lane `packLanes` names,
`m < 2 h`, is cell `m / 5` of the strand `m % 5`. -/
theorem lanes_written {Cf : CFun} {h r : ℕ} {pre : List Ev} (ehalf : σ vHalf = gen ^ h)
    (hh : h < 2 ^ 20) (h2 : 2 * h ≤ 5 * (r + 1)) (hr : r < leanPcsMaxClaims) (hk : σ vKsel = gen ^ r)
    (hps : Cf.fn.params.map σ = [σ vHl, σ (.n (val% «lean_pcs_statement» "out")), σ vKsel,
      σ (.n (val% «lean_pcs_statement» "tabs"))])
    (hreq : ∀ d < 5, stmtStrand d ∈ Cf.H.sig.preR) {y : K} (hy : packLanes (σ vHl) (σ vHalf) y) :
    WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre y := by
  obtain ⟨n, m, hn, e1, hm, rfl⟩ := hy
  obtain rfl : n = h := gen_pow_inj (by omega) (by omega) (e1.symm.trans ehalf)
  have h255 : leanPcsMaxClaims = 255 := rfl
  have hw0 : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) 0 = σ vHl := by rw [hps]; rfl
  have hw2 : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) 2 = gen ^ r := by rw [hps]; exact hk
  have hc := strand_cell (d := m % 5) (j := m / 5) hw2 (by unfold capE; omega) (by omega)
  rw [hw0, Nat.mod_add_div] at hc
  exact .inl (.inr ⟨_, hreq _ (Nat.mod_lt _ (by decide)), hc⟩)

/-- A store of a list of statements is one of the events of its atoms. -/
theorem load_mem_atomsOf {l : List Stmt} {p : V} {off : ℕ} (h : l.any (isLoadS p off) = true) :
    ∃ d, Ev.atom (.load d p off) ∈ atomsOf l := by
  obtain ⟨st, hst, hp⟩ := List.any_eq_true.mp h
  cases st with
  | atom a =>
    cases a with
    | load d p' off' =>
      simp only [isLoadS, Bool.and_eq_true, Nat.beq_eq] at hp
      obtain rfl := vBeq_iff.mp hp.1
      obtain rfl := hp.2
      refine ⟨d, ?_⟩
      unfold atomsOf
      exact List.mem_filterMap.mpr ⟨_, hst, rfl⟩
    | _ => cases hp
  | _ => cases hp

/-- **The message's cells are written before `lean_pcs_shake`'s call**: where the statements `A` pass the
check at the shape `(h, p, s)`, `hashLast p s = h + 2`, and their events are among `pre` and hold, an
event of `pre` writes each address `hashMsg` names. -/
theorem msg_written {Cf : CFun} {pack : FnId} {A : List Stmt} {h p s h' p' s' : ℕ} {pre : List Ev}
    (hchk : snSemB pack A h' p' s' = true) (ehalf : σ vHalf = gen ^ h) (epairs : σ vPairs = gen ^ p)
    (esel : σ vSel = gen ^ s) (etail : σ vTail = σ vMsg * gen ^ h) (hh : h < 2 ^ 20) (hp : p < 64)
    (hs : s < 64)
    (hlast : hashLast p s = h + 2)
    (hpre : ∀ e ∈ A.flatMap (flEvs σ), e ∈ pre) (hev : ∀ e ∈ A.flatMap (flEvs σ), e.Holds rd σ)
    (hpk : packRun ∈ (Cf.sigOf pack).postR) {y : K} (hy : hashMsg (σ vMsg) (σ vPairs) (σ vSel) y) :
    WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre y := by
  simp only [snSemB, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hpack⟩, hite⟩, hs6⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hchk
  -- the atoms before the call hold
  have hin : ∀ {st : Stmt}, st ∈ A → ∀ e ∈ flEvs σ st, e ∈ A.flatMap (flEvs σ) :=
    fun hst e he ↦ List.mem_flatMap.mpr ⟨_, hst, he⟩
  have hat := atoms_of_evs hev
  have es6 : σ vS6 = σ vMsg * gen ^ 2 := by rw [prodIs_sound hs6 hat, pow_zero, mul_one]
  -- the cell named
  obtain ⟨p', s', i, hp', hs', e1, e2, hi, rfl⟩ := hy
  obtain rfl : p' = p := gen_pow_inj (by omega) (by omega) (e1.symm.trans epairs)
  obtain rfl : s' = s :=
    gen_pow_inj (lt_of_lt_of_le hs' (by decide)) (by omega) (e2.symm.trans esel)
  rw [hlast] at hi
  -- a store's cell
  have hstore : ∀ {l : List Stmt} {q : V} {off : ℕ}, l.any (isLoadS q off) = true →
      (∀ e ∈ atomsOf l, e ∈ pre) →
          WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre (cellAt σ q off) :=
    fun hl hsub ↦ by
      obtain ⟨d, hd⟩ := load_mem_atomsOf hl
      exact .inr ⟨_, hsub _ hd, rfl⟩
  have htop : ∀ e ∈ atomsOf A, e ∈ pre := fun e he ↦ by
    unfold atomsOf at he
    obtain ⟨st, hst, hse⟩ := List.mem_filterMap.mp he
    cases st with
    | atom a =>
      obtain rfl : Ev.atom a = e := Option.some.inj hse
      exact hpre _ (hin hst _ (show Ev.atom a ∈ [Ev.atom a] from List.mem_singleton.mpr rfl))
    | _ => cases hse
  by_cases hi0 : i = 0
  · subst hi0
    exact hstore h0 htop
  by_cases hi1 : i = 1
  · subst hi1
    exact hstore h1 htop
  by_cases hil : i = h + 2
  · -- the last cell: the branch's store at `tail·g^2`
    subst hil
    obtain ⟨st, hst, hb⟩ := List.any_eq_true.mp hite
    cases st with
    | ite c z n =>
      simp only [Bool.and_eq_true] at hb
      have hbr : (if σ c = 0 then z else n).any (isLoadS vTail 2) = true := by
        split_ifs
        · exact hb.1
        · exact hb.2
      have hw := hstore hbr fun e he ↦ hpre _ (hin hst _
        (show e ∈ Ev.inK c :: atomsOf (if σ c = 0 then z else n) from List.mem_cons_of_mem _ he))
      rw [cellAt, etail, limb_mul_gen_pow] at hw
      exact hw
    | _ => cases hb
  · -- a packed cell: `lean_pcs_pack`'s run from `msg·g^2`
    obtain ⟨st, hst, hb⟩ := List.any_eq_true.mp hpack
    cases st with
    | call g args rets =>
      simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, List.isEmpty_iff] at hb
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
      refine .of_callR (g := g) (args := [vHl, vS6, vHalf]) (rets := []) (hpre _ (hin hst _
        (show Ev.call g [vHl, vS6, vHalf] [] ∈
            [Ev.call g [vHl, vS6, vHalf] []] from List.mem_singleton.mpr rfl)))
        hpk ?_
      refine ⟨0, h, i - 2, ?_, ?_, Nat.zero_le _, by omega, ?_⟩
      · show rep (CCell.valW _ ⟨[], 0⟩) = some 0
        simp only [CCell.valW, prodW, one_mul]
        exact rep_of (by decide)
      · show rep (CCell.valW _ ⟨[(2, 1)], 0⟩) = some h
        simp only [CCell.valW, prodW, pow_one, mul_one]
        rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one]
        show rep (σ vHalf) = some h
        rw [ehalf, gen_pow_eq_ofK]
        exact rep_of (lt_trans hh (by decide))
      · show _ = (CCell.valW _ ⟨[(1, 1)], 0⟩ * ofK (addressOfIndex (1 * (i - 2)))).limb 0
        simp only [CCell.valW, prodW, pow_one, mul_one]
        show (σ vMsg).limb 0 * addressOfIndex i =
          (σ vS6 * ofK (addressOfIndex 0) * ofK (addressOfIndex (1 * (i - 2)))).limb 0
        rw [es6, B1.limb0_mul_ofK, B1.limb0_mul_ofK, show addressOfIndex 0 =
            1 from pow_zero _, mul_one,
          limb_mul_gen_pow, Nat.one_mul, show 2 + (i - 2) = i by omega]
    | _ => cases hb

/-- **`lean_pcs_statement`'s obligations**, at a valuation where `ksel` is `g^e`, `e < LEAN_PCS_MAX_CLAIMS`,
`rsel` is `g^r`, `r < LEAN_PCS_PERIOD`, and the hinted `periods` is `g^m`,
`m ≤ LEAN_PCS_MAX_CLAIMS / LEAN_PCS_PERIOD`: for core data of the deployed function with the contracts
`leanPcsShakeSem` and `leanPcsPackSem`, the five strands in its heap signature and `lean_pcs_pack`'s run in
its static contract. -/
theorem statement_semF {Cf : CFun} (hfn : Cf.fn = fn% «lean_pcs_statement»)
    (hsmK : Cf.sm fn_idx% «lean_pcs_shake» = some leanPcsShakeSem)
    (hsmP : Cf.sm fn_idx% «lean_pcs_pack» = some leanPcsPackSem)
    (hown : Cf.sm Cf.fn.id = none) (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = [])
    (hreq : ∀ d < 5, stmtStrand d ∈ Cf.H.sig.preR)
    (hpk : packRun ∈ (Cf.sigOf fn_idx% «lean_pcs_pack»).postR)
    (hksel : ∃ e < leanPcsMaxClaims, σ vKsel = gen ^ e)
    (hrsel : ∃ r < leanPcsPeriod, σ vRsel = gen ^ r) (hper : ∃ m < leanPcsMaxClaims / leanPcsPeriod + 1, σ vPeriods = gen ^ m)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) : SemF Cf rd σ := by
  obtain ⟨e, he, hke⟩ := hksel
  obtain ⟨r, hr, hrr⟩ := hrsel
  obtain ⟨m, hm, hpm⟩ := hper
  have hM : leanPcsMaxClaims = 255 := rfl
  have hP : leanPcsPeriod = 34 := rfl
  simp only [leanPcsMaxClaims, leanPcsPeriod] at hm
  obtain ⟨hflat, hnd, -, -, -, -, hcalls, -⟩ := snSel_parts hr
  have harm : snArmB r = true := List.all_eq_true.mp snArm_all r (List.mem_range.mpr hr)
  refine
    { own := fun S hS ↦ by rw [hown] at hS; cases hS
      call := fun t g _ _ pre args rets es vs S hwk hS ↦ ?_
      tail := fun pre args es vs S _ hS ↦ by rw [hown] at hS; cases hS
      ret := fun es vs S _ hS ↦ by rw [hown] at hS; cases hS
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  -- the path is the flat run at arm `r`
  have hall := hholds _ _ hwk
  rw [hfn, sn_body] at hwk
  have hes : pre ++ Ev.call g args rets :: es = (snSel r).flatMap (flEvs σ) :=
    walk_sel_ret (by rw [hrr, gen_pow_eq_ofK]) hr (by decide) sn_arms hflat (dispOk_of hnd) hwk
  -- the run splits at its call of `lean_pcs_shake`
  unfold snArmB at harm
  rw [Bool.and_eq_true] at harm
  obtain ⟨hhead, hchk⟩ := harm
  have hsplit := List.takeWhile_append_dropWhile (p := callFree fn_idx% «lean_pcs_shake») (l := snSel r)
  generalize hA : (snSel r).takeWhile (callFree fn_idx% «lean_pcs_shake») = A at hchk hsplit
  have hAfree : ∀ st ∈ A, callFree fn_idx% «lean_pcs_shake» st = true := fun st hst ↦ by
    rw [← hA] at hst
    exact List.mem_takeWhile_imp hst
  generalize (snSel r).dropWhile (callFree fn_idx% «lean_pcs_shake») = D at hhead hsplit
  cases D with
  | nil => cases hhead
  | cons d B =>
    cases d with
    | call f kargs krets =>
      obtain rfl : f = fn_idx% «lean_pcs_shake» := Nat.eq_of_beq_eq_true hhead
      -- the events before the call hold and are before any call of `lean_pcs_shake`
      have hevs : pre ++ Ev.call g args rets :: es =
          A.flatMap (flEvs σ) ++
              (Ev.call fn_idx% «lean_pcs_shake» kargs krets :: B.flatMap (flEvs σ)) := by
        rw [hes, ← hsplit, List.flatMap_append, List.flatMap_cons]
        rfl
      have hAev : ∀ e ∈ A.flatMap (flEvs σ), e.Holds rd σ := fun e' he' ↦
        hall e' (by rw [hevs]; exact List.mem_append_left _ he')
      -- the shape of `k = LEAN_PCS_PERIOD · m + r + 1` claims
      obtain ⟨ehalf0, epairs0, esel0, eksel, etail0⟩ := snSem_shape hchk hAev
      rw [hpm] at ehalf0 epairs0 eksel
      rw [hrr, hke, ← pow_mul, ← pow_add] at eksel
      have hek : e = leanPcsPeriod * m + r := by
        simp only [leanPcsPeriod] at eksel
        have := gen_pow_inj (by omega) (by omega) eksel
        rw [hP]; omega
      obtain ⟨ehs, eps, ess, -, -⟩ := statement_arm_eq r m
      rw [ehs] at ehalf0
      rw [ehalf0] at etail0
      rw [eps] at epairs0
      rw [ess] at esel0
      have hk1 : leanPcsPeriod * m + r + 1 ≤ leanPcsMaxClaims := by omega
      obtain ⟨hok, hlast, hs64, hh20⟩ := statementShape_ok (k := leanPcsPeriod * m + r + 1) (by omega) hk1
      -- the callee: `lean_pcs_pack` or `lean_pcs_shake`
      have hg : (none, g, args, rets) ∈ (snSel r).filterMap Stmt.callS := by
        have hm : Ev.call g args rets ∈ (snSel r).flatMap (flEvs σ) := by
          rw [← hes]
          exact List.mem_append_right _ List.mem_cons_self
        obtain ⟨st, hst, hse⟩ := List.mem_flatMap.mp hm
        have hf := List.all_eq_true.mp hflat st hst
        have hd := List.all_eq_true.mp hnd st hst
        refine List.mem_filterMap.mpr ⟨st, hst, ?_⟩
        cases st with
        | atom a =>
          have h' : Ev.call g args rets ∈ [Ev.atom a] := hse
          rw [List.mem_singleton] at h'
          cases h'
        | call f' a' r' =>
          have h' : Ev.call g args rets ∈ [Ev.call f' a' r'] := hse
          rw [List.mem_singleton, Ev.call.injEq] at h'
          obtain ⟨rfl, rfl, rfl⟩ := h'
          rfl
        | callIf c f' a' =>
          exfalso
          have hc : (some c, f', a', ([] : List V)) ∈ (snSel r).filterMap Stmt.callS :=
            List.mem_filterMap.mpr ⟨_, hst, rfl⟩
          rw [hcalls] at hc
          simp at hc
        | ite c z n =>
          exfalso
          have h' : Ev.call g args rets ∈ Ev.inK c :: atomsOf (if σ c = 0 then z else n) := hse
          rcases List.mem_cons.mp h' with e | h''
          · cases e
          · unfold atomsOf at h''
            obtain ⟨s, -, hs⟩ := List.mem_filterMap.mp h''
            cases s <;> simp at hs
        | dispatch _ _ _ _ => cases hd
        | _ => cases hf
      rw [hcalls] at hg
      simp only [List.mem_cons, Prod.mk.injEq, eq_self, true_and, List.not_mem_nil, or_false] at hg
      rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · -- `lean_pcs_pack`: the lanes it reads are cells of the own strands
        rw [hsmP, Option.some.injEq] at hS
        subst hS
        have hps : Cf.fn.params.map σ = [σ vHl, σ (.n (val% «lean_pcs_statement» "out")), σ vKsel,
            σ (.n (val% «lean_pcs_statement» "tabs"))] := by
          simp only [hfn, sn_params, List.map_cons, List.map_nil]
        exact ⟨rfl, rfl, fun y hy ↦ .inl (lanes_written (r := leanPcsPeriod * m + r) ehalf0 hh20
          (by unfold statementHalf; omega) (by rw [hM]; omega) (hke.trans (by rw [hek])) hps hreq hy)⟩
      · rw [hsmK, Option.some.injEq] at hS
        subst hS
        refine ⟨rfl, rfl, fun y hy ↦ .inl ?_⟩
        have hnot : ∀ a' r', Ev.call fn_idx% «lean_pcs_shake» a' r' ∉ A.flatMap (flEvs σ) :=
            fun a' r' hm ↦ by
          obtain ⟨st, hst, hse⟩ := List.mem_flatMap.mp hm
          exact callFree_evs (hAfree st hst) _ _ hse
        exact msg_written hchk ehalf0 epairs0 esel0 etail0 hh20 hok.2.1 hs64 hlast (prefix_of_mem hevs (hnot _ _)).1
          hAev hpk hy
    | _ => cases hhead

/-- **The last lane's strand is not empty** (`laneLt`): where `ksel` is `g^e`, `e < LEAN_PCS_MAX_CLAIMS`,
`ksel·g` is `g^(e + 1)`. -/
theorem lane_holds (hksel : ∃ e < leanPcsMaxClaims, σ vKsel = gen ^ e) : laneLt.Holds σ := by
  obtain ⟨e, he, hke⟩ := hksel
  have hM : leanPcsMaxClaims = 255 := rfl
  have hv : CCell.valW (vw σ) ⟨[(val% «lean_pcs_statement» "ksel", 1)], 1⟩ = ofK (addressOfIndex (e + 1)) := by
    show vw σ (val% «lean_pcs_statement» "ksel") ^ 1 * 1 * ofK (addressOfIndex 1) = _
    rw [pow_one, mul_one, show vw σ (val% «lean_pcs_statement» "ksel") = gen ^ e from hke,
      ← gen_pow_eq_ofK, ← gen_pow_eq_ofK, ← pow_add]
  refine ⟨0, e + 1, rep_const (by decide), ?_, Nat.succ_pos e⟩
  show rep (CCell.valW (vw σ) ⟨[(val% «lean_pcs_statement» "ksel", 1)], 1⟩) = some (e + 1)
  rw [hv, rep_of (by unfold capE; omega)]

/-- **A residual of the family holds** where the read of the last lane is in the last strand. -/
theorem laneFam_holds {x : CRes} (hx : laneFam x = true) (h : laneLt.Holds σ) : x.Holds σ := by
  unfold laneFam at hx
  split at hx
  · obtain rfl := of_decide_eq_true hx
    exact fun _ ↦ h
  · obtain rfl := of_decide_eq_true hx
    exact h

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_statement
