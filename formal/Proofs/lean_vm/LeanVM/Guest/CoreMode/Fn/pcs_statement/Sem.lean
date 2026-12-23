/-
  LeanVM.Guest.CoreMode.Fn.pcs_statement.Sem

  `pcs_statement`'s semantic obligations (`CoreMode.SemF`): the lanes `pcs_pack` reads are its own
  strands' cells, and the message it hashes is written before `pcs_keccak`'s call. Its read of the
  last lane is a cell of its last strand.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.HashSemDefs
public import LeanVM.Guest.CoreMode.Fn.pcs_statement.Data
public import LeanVM.Guest.CoreMode.Fn.pcs_statement.Fam
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.Site
public import LeanVM.Guest.B1.Pcs.StatementPlaced
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.CoreMode.Fam.FoldDefs
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_statement»
import LeanVM.Guest.StmtsAppend
import Mathlib.Data.List.TakeWhile

/-!
# `pcs_statement`: the message's cells

`pcs_statement` has no contract of its own. Its static contract states the `5 k` lanes it reads at
`hl`, at `k` claims, as five strands of stride five (`stmtStrand`, cited through the registry's
`semReqs`).

It calls `pcs_pack`, whose contract needs the lanes `0` to `2 h - 1` at entry (`packLanes`),
`h = statementHalf k` the whole cells: lane `m` is cell `m / 5` of the strand `m % 5`. On the odd
branch it reads the last lane, `5 k - 1`, at `hl·lane_g`: cell `k - 1` of the last strand
(`laneSub`).

It calls `pcs_keccak`, whose contract needs the message's cells at entry (`hashMsg`): cells `0` to
`statementHalf k + 2` of its own buffer `msg`. They are written before the call: the two tag cells
by its own stores, the cells `2` to `statementHalf k + 1` by `pcs_pack`, which its static contract
guarantees as a run (`packRun`, cited through the registry's `semPosts`), and the last cell by the
store of either side of the branch on `k`'s parity.

The body is a `match` on `ksel` of constants, then a flat run with that branch. Where `ksel = g^r`,
the path is the flat run at arm `r` (`B1.Pcs.snSel r`, `walk_sel_ret`), and the kernel checks each
arm's run before its call of `pcs_keccak` (`snArmB`): the stores, `pcs_pack`'s call, the branch, and
the constants that are the arm's shape.

* `snSemB`, `snArmB`, `snArm_all`: the check and its decision at the sixteen arms.
* `strand_cell`, `lanes_written`: the lanes `pcs_pack` reads are written at entry.
* `msg_written`: the message's cells are written before the call.
* `statement_semF`: the obligations.
* `lane_holds`, `laneFam_holds`: the read of the last lane, a residual of its family (`laneFam`).
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_statement

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1 (flEvs atomsOf DispOk walk_flat)
open LeanVM.Guest.B1.Digest (notDisp dispOk_of)
open LeanVM.Guest.B1.Pcs (hashLast pcsTails pcsMaxClaims statementHalf statementWhole statementSel
  statementShape_ok snPre snSel snSelOk snSel_parts sn_body sn_arms word_gpowM)
open LeanVM.Guest.EndExec (constIs constIs_sound)
open LeanVM.Guest.CoreMode.Own.opening_queries (prefix_of_mem)
open LeanVM.Guest.Value (gen_pow_eq_ofK gen_pow_inj)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- `pcs_statement`'s values the obligations name. -/
abbrev vHl : V := .n (val% «pcs_statement» "hl")
abbrev vKsel : V := .n (val% «pcs_statement» "ksel")
abbrev vMsg : V := .n (val% «pcs_statement» "msg")
abbrev vS6 : V := .n (val% «pcs_statement» "s6#1")
abbrev vTail : V := .n (val% «pcs_statement» "tail")
abbrev vHalf : V := .n (val% «pcs_statement» "half_g")
abbrev vLane : V := .n (val% «pcs_statement» "lane_g")
abbrev vPairs : V := .n (val% «pcs_statement» "pairs_g")
abbrev vSel : V := .n (val% «pcs_statement» "sel")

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

/-- `x` is a copy of the constant `g^e`, `e < 64`. -/
def powIs (atoms : List Atom) (x : V) (e : ℕ) : Bool := atoms.any fun
  | .copy d c => vBeq d x && constIs atoms c e
  | _ => false

/-- `x` is a copy of the constant `g^e`, `e < 2^20`, the constant by its bits (`Pow.gpowM`). -/
def powMIs (atoms : List Atom) (x : V) (e : ℕ) : Bool :=
  Nat.blt e 1048576 && atoms.any fun
    | .copy d c => vBeq d x && atoms.any (B1.Digest.isConstAt c (Pow.gpowM e) 0)
    | _ => false

/-- `x = a · g^e`, `g^e` a constant, `e < 64`. -/
def mulConstIs (atoms : List Atom) (x a : V) (e : ℕ) : Bool := atoms.any fun
  | .mul d a' c => vBeq d x && vBeq a' a && constIs atoms c e
  | _ => false

/-- `x = a · b`. -/
def mulIs (atoms : List Atom) (x a b : V) : Bool := atoms.any fun
  | .mul d a' b' => vBeq d x && vBeq a' a && vBeq b' b
  | _ => false

/-- **The check of the statements `A` before `pcs_keccak`'s call**, at the shape `half_g = g^h`,
`pairs_g = g^p`, `sel = g^s`: the stores of the two tag cells, `pack`'s call on the lanes, the cells
from `msg·g^2` and `half_g`, a branch storing at `tail·g^2` on either side, `tail = msg·half_g`, and
the shape's constants. -/
noncomputable def snSemB (pack : FnId) (A : List Stmt) (h p s : ℕ) : Bool :=
  A.any (isLoadS vMsg 0) && A.any (isLoadS vMsg 1) &&
    A.any (fun st ↦ match st with
      | .call g args rets => Nat.beq g pack && decide (args = [vHl, vS6, vHalf]) && rets.isEmpty
      | _ => false) &&
    A.any (fun st ↦ match st with
      | .ite _ z n => z.any (isLoadS vTail 2) && n.any (isLoadS vTail 2)
      | _ => false) &&
    mulConstIs (A.filterMap atomS) vS6 vMsg 2 && mulIs (A.filterMap atomS) vTail vMsg vHalf &&
    powIs (A.filterMap atomS) vHalf h && powIs (A.filterMap atomS) vPairs p && powIs
        (A.filterMap atomS) vSel s

/-- **The check of the run at arm `r`**, `k = r + 1` claims: its first statement that may enter
`pcs_keccak` is a call of it, the statements before it are the message's (`snSemB`, at the
statement's shape), and `lane_g` is the constant `g^(5 k - 1)`. -/
noncomputable def snArmB (r : ℕ) : Bool :=
  (match (snSel r).dropWhile (callFree fn_idx% «pcs_keccak») with
    | .call g _ _ :: _ => Nat.beq g fn_idx% «pcs_keccak»
    | _ => false) &&
    snSemB fn_idx% «pcs_pack» ((snSel r).takeWhile (callFree fn_idx% «pcs_keccak»))
        (statementHalf (r + 1))
      (statementWhole (r + 1) / 2) (statementSel (r + 1)) &&
    powMIs ((snSel r).filterMap atomS) vLane (5 * (r + 1) - 1)

end

public section

variable {rd : Reader} {σ : Val}

/-- **The kernel's check of the sixteen arms.** -/
theorem snArm_all : (List.range pcsMaxClaims).all snArmB = true := by decide +kernel

/-- **The top-level range check of `ksel`**: below `PCS_MAX_CLAIMS`. -/
theorem sn_rc :
    Res.rcBound (Res.topAtoms (fn% «pcs_statement»).body) vKsel = some pcsMaxClaims := by
  decide +kernel

/-- Its parameters `hl, slot, ksel`. -/
theorem sn_params :
    (fn% «pcs_statement»).params = [vHl, .n (val% «pcs_statement» "slot"), vKsel] := by
  decide +kernel

theorem powIs_sound {atoms : List Atom} {x : V} {e : ℕ} (h : powIs atoms x e = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : σ x = gen ^ e := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  cases a with
  | copy d c =>
    simp only [Bool.and_eq_true] at hp
    obtain rfl := vBeq_iff.mp hp.1
    rw [show σ d = σ c from hat _ ha, constIs_sound hp.2 hat]
  | _ => cases hp

theorem powMIs_sound {atoms : List Atom} {x : V} {e : ℕ} (h : powMIs atoms x e = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : σ x = gen ^ e := by
  unfold powMIs at h
  rw [Bool.and_eq_true] at h
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h.2
  cases a with
  | copy d c =>
    simp only [Bool.and_eq_true] at hp
    obtain rfl := vBeq_iff.mp hp.1
    rw [show σ d = σ c from hat _ ha, B1.Digest.const_sound hp.2 hat]
    exact word_gpowM (lt_of_lt_of_le (by simpa only [Nat.blt_eq] using h.1) (by decide))
  | _ => cases hp

theorem mulConstIs_sound {atoms : List Atom} {x a : V} {e : ℕ} (h : mulConstIs atoms x a e = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : σ x = σ a * gen ^ e := by
  obtain ⟨t, ht, hp⟩ := List.any_eq_true.mp h
  cases t with
  | mul d a' c =>
    simp only [Bool.and_eq_true] at hp
    obtain rfl := vBeq_iff.mp hp.1.1
    obtain rfl := vBeq_iff.mp hp.1.2
    rw [show σ d = σ a' * σ c from hat _ ht, constIs_sound hp.2 hat]
  | _ => cases hp

theorem mulIs_sound {atoms : List Atom} {x a b : V} (h : mulIs atoms x a b = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : σ x = σ a * σ b := by
  obtain ⟨t, ht, hp⟩ := List.any_eq_true.mp h
  cases t with
  | mul d a' b' =>
    simp only [Bool.and_eq_true] at hp
    obtain rfl := vBeq_iff.mp hp.1.1
    obtain rfl := vBeq_iff.mp hp.1.2
    obtain rfl := vBeq_iff.mp hp.2
    exact hat _ ht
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

/-- `half_g` at the shape the statements before `pcs_keccak`'s call are checked at. -/
theorem snSem_half {pack : FnId} {A : List Stmt} {h p s : ℕ} (hchk : snSemB pack A h p s = true)
    (hev : ∀ e ∈ A.flatMap (flEvs σ), e.Holds rd σ) : σ vHalf = gen ^ h := by
  simp only [snSemB, Bool.and_eq_true] at hchk
  exact powIs_sound hchk.1.1.2 (atoms_of_evs hev)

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

/-- **The lanes `pcs_pack` reads are written at entry**: where `half_g = g^h`, `2 h ≤ 5 (r + 1)`,
`ksel = g^r` and the heap signature has the five strands among its runs, a lane `packLanes` names,
`m < 2 h`, is cell `m / 5` of the strand `m % 5`. -/
theorem lanes_written {Cf : CFun} {h r : ℕ} {pre : List Ev} (ehalf : σ vHalf = gen ^ h)
    (hh : h < 64) (h2 : 2 * h ≤ 5 * (r + 1)) (hr : r < pcsMaxClaims) (hk : σ vKsel = gen ^ r)
    (hps : Cf.fn.params.map σ = [σ vHl, σ (.n (val% «pcs_statement» "slot")), σ vKsel])
    (hreq : ∀ d < 5, stmtStrand d ∈ Cf.H.sig.preR) {y : K} (hy : packLanes (σ vHl) (σ vHalf) y) :
    WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre y := by
  obtain ⟨n, m, hn, e1, hm, rfl⟩ := hy
  obtain rfl : n = h := gen_pow_inj (by omega) (by omega) (e1.symm.trans ehalf)
  have h16 : pcsMaxClaims = 16 := rfl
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

/-- **The message's cells are written before `pcs_keccak`'s call**: where the statements `A` of a
run pass the check at the shape `(h, p, s)` with `hashLast p s = h + 2`, their events are among
`pre` and hold, and `pack`'s static contract guarantees its run, an address of the message `hashMsg`
names is written by an event of `pre`. -/
theorem msg_written {Cf : CFun} {pack : FnId} {A : List Stmt} {h p s : ℕ} {pre : List Ev}
    (hchk : snSemB pack A h p s = true) (hh : h < 64) (hp : p < 64) (hs : s < 64)
    (hlast : hashLast p s = h + 2)
    (hpre : ∀ e ∈ A.flatMap (flEvs σ), e ∈ pre) (hev : ∀ e ∈ A.flatMap (flEvs σ), e.Holds rd σ)
    (hpk : packRun ∈ (Cf.sigOf pack).postR) {y : K} (hy : hashMsg (σ vMsg) (σ vPairs) (σ vSel) y) :
    WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre y := by
  simp only [snSemB, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hpack⟩, hite⟩, hs6⟩, htail⟩, hhalf⟩, hpairs⟩, hsel⟩ := hchk
  -- the atoms before the call hold
  have hin : ∀ {st : Stmt}, st ∈ A → ∀ e ∈ flEvs σ st, e ∈ A.flatMap (flEvs σ) :=
    fun hst e he ↦ List.mem_flatMap.mpr ⟨_, hst, he⟩
  have hat := atoms_of_evs hev
  have es6 : σ vS6 = σ vMsg * gen ^ 2 := mulConstIs_sound hs6 hat
  have etail : σ vTail = σ vMsg * gen ^ h := by rw [mulIs_sound htail hat, powIs_sound hhalf hat]
  have ehalf : σ vHalf = gen ^ h := powIs_sound hhalf hat
  have epairs : σ vPairs = gen ^ p := powIs_sound hpairs hat
  have esel : σ vSel = gen ^ s := powIs_sound hsel hat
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
  · -- a packed cell: `pcs_pack`'s run from `msg·g^2`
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

/-- **A body's path at its selector's arm**: where it returns with the selector's word `g^r`,
`r < n`, every `match` and `dispatch` on it of at most `n` arms and the body at arm `r` flat, its
events are the flat run's. -/
theorem walk_sel_ret {x r n : ℕ} (hx : σ (V.n x) = ofK (addressOfIndex r)) (hrn : r < n)
    (hn : n < 2 ^ 64 - 1) {body : List Stmt} {vs vs' : List V} {es : List Ev}
    (harm : armLeL x n body = true) (hflat : (selL x r body).all Core.Stmt.flat = true)
    (hdo : ∀ s ∈ selL x r body, DispOk σ s) (hw : walk σ (body ++ [.ret vs]) = .ret es vs') :
    es = (selL x r body).flatMap (flEvs σ) := by
  have hu : ∀ i < n, σ (V.n x) = ofK (addressOfIndex i) → i = r := fun i hi hxi ↦
    gen_pow_inj (by omega) (by omega) (by rw [gen_pow_eq_ofK, gen_pow_eq_ofK, ← hxi, hx])
  have ho := outAg_seq (walk_sel hu body harm) (outAg_refl (walk σ [.ret vs]))
  rw [← Memory.walk_append, ← Memory.walk_append] at ho
  have hw' := walk_flat σ vs (selL x r body) hflat hdo
  rcases ho with e | e
  · rw [← e, hw', Out.ret.injEq] at hw
    exact hw.1.symm
  · rw [e] at hw
    cases hw

/-- **`pcs_statement`'s obligations**: for core data of the deployed function, `pcs_keccak`'s
contract `pcsKeccakSem`, `pcs_pack`'s `pcsPackSem`, itself with none, no run exempt, its heap
signature with the five strands of the lanes, `pcs_pack`'s static contract guaranteeing its run; at
a valuation where `ksel` is `g^r`, `r < PCS_MAX_CLAIMS`, on a path whose events hold. -/
theorem statement_semF {Cf : CFun} (hfn : Cf.fn = fn% «pcs_statement»)
    (hsmK : Cf.sm fn_idx% «pcs_keccak» = some pcsKeccakSem)
    (hsmP : Cf.sm fn_idx% «pcs_pack» = some pcsPackSem)
    (hown : Cf.sm Cf.fn.id = none) (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = [])
    (hreq : ∀ d < 5, stmtStrand d ∈ Cf.H.sig.preR)
    (hpk : packRun ∈ (Cf.sigOf fn_idx% «pcs_pack»).postR)
    (hksel : ∃ r < pcsMaxClaims, σ vKsel = gen ^ r)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) : SemF Cf rd σ := by
  obtain ⟨r, hr, hkr⟩ := hksel
  have h16 : pcsMaxClaims = 16 := rfl
  obtain ⟨hflat, hnd, -, -, hcalls, -⟩ := snSel_parts hr
  have harm : snArmB r = true := List.all_eq_true.mp snArm_all r (List.mem_range.mpr hr)
  obtain ⟨hok, hlast, -, -, hs64, hh64⟩ := statementShape_ok (k := r + 1) (by omega) (by omega)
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
    walk_sel_ret (by rw [hkr, gen_pow_eq_ofK]) hr (by decide) sn_arms hflat (dispOk_of hnd) hwk
  -- the run splits at its call of `pcs_keccak`
  unfold snArmB at harm
  rw [Bool.and_eq_true, Bool.and_eq_true] at harm
  obtain ⟨⟨hhead, hchk⟩, -⟩ := harm
  have hsplit := List.takeWhile_append_dropWhile (p := callFree fn_idx% «pcs_keccak») (l := snSel r)
  generalize hA : (snSel r).takeWhile (callFree fn_idx% «pcs_keccak») = A at hchk hsplit
  have hAfree : ∀ st ∈ A, callFree fn_idx% «pcs_keccak» st = true := fun st hst ↦ by
    rw [← hA] at hst
    exact List.mem_takeWhile_imp hst
  generalize (snSel r).dropWhile (callFree fn_idx% «pcs_keccak») = D at hhead hsplit
  cases D with
  | nil => cases hhead
  | cons d B =>
    cases d with
    | call f kargs krets =>
      obtain rfl : f = fn_idx% «pcs_keccak» := Nat.eq_of_beq_eq_true hhead
      -- the events before the call hold and are before any call of `pcs_keccak`
      have hevs : pre ++ Ev.call g args rets :: es =
          A.flatMap (flEvs σ) ++
              (Ev.call fn_idx% «pcs_keccak» kargs krets :: B.flatMap (flEvs σ)) := by
        rw [hes, ← hsplit, List.flatMap_append, List.flatMap_cons]
        rfl
      have hAev : ∀ e ∈ A.flatMap (flEvs σ), e.Holds rd σ := fun e he ↦
        hall e (by rw [hevs]; exact List.mem_append_left _ he)
      -- the callee: `pcs_pack` or `pcs_keccak`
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
      · -- `pcs_pack`: the lanes it reads are cells of the own strands
        rw [hsmP, Option.some.injEq] at hS
        subst hS
        have hps : Cf.fn.params.map σ = [σ vHl, σ (.n (val% «pcs_statement» "slot")), σ vKsel] := by
          simp only [hfn, sn_params, List.map_cons, List.map_nil]
        exact ⟨rfl, rfl, fun y hy ↦ .inl (lanes_written (snSem_half hchk hAev) hh64
          (by unfold statementHalf; omega) hr hkr hps hreq hy)⟩
      · rw [hsmK, Option.some.injEq] at hS
        subst hS
        refine ⟨rfl, rfl, fun y hy ↦ .inl ?_⟩
        have hnot : ∀ a' r', Ev.call fn_idx% «pcs_keccak» a' r' ∉ A.flatMap (flEvs σ) :=
            fun a' r' hm ↦ by
          obtain ⟨st, hst, hse⟩ := List.mem_flatMap.mp hm
          exact callFree_evs (hAfree st hst) _ _ hse
        exact msg_written hchk hh64 hok.2.1 hs64 hlast (prefix_of_mem hevs (hnot _ _)).1 hAev hpk hy
    | _ => cases hhead

/-- **The read of the last lane is a cell of the last strand** (`laneSub`): on a returning path of
the body whose events hold, where `ksel` is `g^r`, `r < PCS_MAX_CLAIMS`, the arm `r` sets `lane_g`
to `g^(5 r + 4)`. -/
theorem lane_holds (hksel : ∃ r < pcsMaxClaims, σ vKsel = gen ^ r) {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «pcs_statement»).body = .ret es vs) (hall : ∀ e ∈ es, e.Holds rd σ) :
    laneSub.Holds σ := by
  obtain ⟨r, hr, hkr⟩ := hksel
  have h16 : pcsMaxClaims = 16 := rfl
  obtain ⟨hflat, hnd, -, -, -, -⟩ := snSel_parts hr
  have harm : snArmB r = true := List.all_eq_true.mp snArm_all r (List.mem_range.mpr hr)
  rw [sn_body] at hw
  have hes : es = (snSel r).flatMap (flEvs σ) :=
    walk_sel_ret (by rw [hkr, gen_pow_eq_ofK]) hr (by decide) sn_arms hflat (dispOk_of hnd) hw
  unfold snArmB at harm
  rw [Bool.and_eq_true] at harm
  have elane : σ vLane = gen ^ (5 * (r + 1) - 1) :=
    powMIs_sound harm.2 (atoms_of_evs (by rw [← hes]; exact hall))
  have hcell : CCell.addrW (vw σ)
      ⟨[(val% «pcs_statement» "hl", 1), (val% «pcs_statement» "lane_g", 1)], 0⟩ =
        (vw σ 0).limb 0 * addressOfIndex (4 + 5 * r) := by
    simp only [CCell.addrW, CCell.valW, prodW, pow_one, mul_one]
    rw [B1.limb0_mul_ofK, show vw σ (val% «pcs_statement» "lane_g") = gen ^
        (5 * (r + 1) - 1) from elane,
      limb_mul_gen_pow, show 5 * (r + 1) - 1 + 0 = 4 + 5 * r by omega]
  have hc := strand_cell (w := vw σ) (d := 4) (j := r) hkr (by unfold capE; omega) le_rfl
  rw [laneSub]
  show CRun.Set (vw σ) _ (CCell.addrW (vw σ) _)
  rw [hcell]
  exact hc

/-- **A residual of the family holds** where the read of the last lane is in the last strand. -/
theorem laneFam_holds {x : CRes} (hx : laneFam x = true) (h : laneSub.Holds σ) : x.Holds σ := by
  unfold laneFam at hx
  split at hx
  · obtain rfl := of_decide_eq_true hx
    exact fun _ ↦ h
  · obtain rfl := of_decide_eq_true hx
    exact h

end

end LeanVM.Guest.CoreMode.Own.pcs_statement
