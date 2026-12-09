/-
  LeanVM.Guest.B1.Sig.LinkKeccakF

  A linked body's free `KECCAK` atoms take, in order, the entries its reference's commands give them: the
  commands' exactness with their hinted values given, and its transfer along a link's walk.
-/

module

public import LeanVM.Guest.B1.Sig.LinkKeccak
public import LeanVM.Guest.CoreMode.Fam.RefKSpecDefs
import LeanVM.Parameters.Generator

/-!
# Free `KECCAK`s through a link

`KExactWV` is `KExactW` with its hinted value given (`KeccakExactV` on words, `keccakExactV_iff`), `KOkV` is `KOk`
with it; the steps taking a value give it (`kwv_fresh`, `kwv_start`, `kwv_enc`, `kwv_nodeL`, `kwv_nodeR`).

`KOkF rd ρ c es`: the entries `es` command `c` gives: one entry for a free `KECCAK` (`flags.free`), exact with that
entry's hinted value (`entryValue`), none for any other command. `COkF`: for a `match`, the entries of the commands
of the arm its selector takes, in order. The free atoms the walk of a flat block runs come from its key statements
in order, a `match`'s from the arm it takes (`freeOk_flat`); so a linked body's free atoms, in event order, are
exact with the hinted values of its key commands' entries, flattened (`freeOk_of_walk`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak
open LeanVM.Prover.Exec (hintedValue)

@[expose] public section

/-! ## Exactness with a hinted value -/

/-- **`KExactW` with the hinted value `v`.** -/
def KExactWV (rd : Reader) (ms : List E) (t : E) (os : List E) (imm : ℕ) (flags : KeccakFlags)
    (v : Vector UInt8 18) : Prop :=
  ∃ (prev : KeccakState) (input : KeccakState),
    (if flags.linked then rd.TokenOf t prev else prev = zeroState) ∧
    keccakInput flags (cellsOf flags ms) (K.ofBits imm) prev v.toList = some input ∧
    KOutOk rd flags (cellsOf flags ms 0) os (keccakF1600 input)

theorem keccakExactV_iff {rd : Reader} {σ : Val} {v : Vector UInt8 18} {msgs : List V} {tok : V} {outs : List V}
    {imm : ℕ} {flags : KeccakFlags} :
    KeccakExactV rd σ v (.keccak msgs tok outs imm flags) ↔
      KExactWV rd (msgs.map σ) (σ tok) (outs.map σ) imm flags v :=
  Iff.rfl

variable {rd : Reader} {ms : List E} {t : E} {os : List E} {imm : ℕ} {flags : KeccakFlags}

theorem KExactWV.exactW {v : Vector UInt8 18} (h : KExactWV rd ms t os imm flags v) : KExactW rd ms t os imm flags := by
  obtain ⟨prev, input, h⟩ := h
  exact ⟨prev, v, input, h⟩

/-- A step from its input, the hinted value `v` given. -/
theorem kwv_of (prev : KeccakState) (v : Vector UInt8 18) {input : KeccakState}
    (hprev : flags.linked = true → rd.TokenOf t prev) (hzero : flags.linked = false → prev = zeroState)
    (hin : keccakInput flags (cellsOf flags ms) (K.ofBits imm) prev v.toList = some input)
    (hout : KOutOk rd flags (cellsOf flags ms 0) os (keccakF1600 input)) : KExactWV rd ms t os imm flags v := by
  refine ⟨prev, input, ?_, hin, hout⟩
  cases hl : flags.linked
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hzero hl
  · simp only [↓reduceIte]; exact hprev hl

/-- A fresh step (`kw_fresh`). -/
theorem kwv_fresh (v : Vector UInt8 18) {input : KeccakState} (hl : flags.linked = false)
    (hin : keccakInput flags (cellsOf flags ms) (K.ofBits imm) zeroState v.toList = some input)
    (hout : KOutOk rd flags (cellsOf flags ms 0) os (keccakF1600 input)) : KExactWV rd ms t os imm flags v :=
  kwv_of zeroState v (fun h => by rw [hl] at h; cases h) (fun _ => rfl) hin hout

/-- A linked step. -/
theorem kwv_linked (prev : KeccakState) (v : Vector UInt8 18) {input : KeccakState} (hl : flags.linked = true)
    (hprev : rd.TokenOf t prev) (hin : keccakInput flags (cellsOf flags ms) (K.ofBits imm) prev v.toList = some input)
    (hout : KOutOk rd flags (cellsOf flags ms 0) os (keccakF1600 input)) : KExactWV rd ms t os imm flags v :=
  kwv_of prev v (fun _ => hprev) (fun h => by rw [hl] at h; cases h) hin hout

/-- A `start` row (`kw_start`). -/
theorem kwv_start (hs : flags.start = true) {pre : List UInt8}
    (hp : RowPrefix flags (cellsOf flags ms) (K.ofBits imm) pre) (ht : OddTail (cellsOf flags ms) (2 ^ 16) 0)
    (v : Vector UInt8 18)
    (hout : KOutOk rd flags (cellsOf flags ms 0) os (keccakF1600 (xorRate zeroState (padBlock (pre ++ v.toList))))) :
    KExactWV rd ms t os imm flags v := by
  obtain ⟨-, hc, hch, hl, hr, -⟩ := flags_of_start hs
  exact kwv_fresh v (by simp [KeccakFlagBits.linked, hc, hch, hl, hr]) (keccakInput_start hs hp ht _ (by simp)) hout

/-- An encoding's `chain` row (`kw_enc`). -/
theorem kwv_enc (hs : flags.chain = true) (he : flags.enc = true) {pre : List UInt8}
    (hp : RowPrefix flags (cellsOf flags ms) (K.ofBits imm) pre) (ht : OddTail (cellsOf flags ms) (2 ^ 48) 0)
    (prev : KeccakState) (hprev : rd.TokenOf t prev) (v : Vector UInt8 18)
    (hout : KOutOk rd flags (cellsOf flags ms 0) os
      (keccakF1600 (xorRate zeroState (padBlock (pre ++ (outputValue prev ++ v.toList.take 4)))))) :
    KExactWV rd ms t os imm flags v :=
  kwv_linked prev v (by simp [KeccakFlagBits.linked, hs]) hprev (keccakInput_enc hs he hp ht _ (by simp)) hout

/-- A left Merkle node (`kw_nodeL`). -/
theorem kwv_nodeL (hs : flags.nodeL = true) {pre : List UInt8}
    (hp : RowPrefix flags (cellsOf flags ms) (K.ofBits imm) pre) (ht : OddTail (cellsOf flags ms) 0 (2 ^ 32))
    (prev : KeccakState) (hprev : rd.TokenOf t prev) (v : Vector UInt8 18)
    (hout : KOutOk rd flags (cellsOf flags ms 0) os
      (keccakF1600 (xorRate zeroState (padBlock (pre ++ (outputValue prev ++ v.toList)))))) :
    KExactWV rd ms t os imm flags v :=
  kwv_linked prev v (by simp [KeccakFlagBits.linked, hs]) hprev (keccakInput_nodeL hs hp ht _ (by simp)) hout

/-- A right Merkle node (`kw_nodeR`). -/
theorem kwv_nodeR (hs : flags.nodeR = true) {pre : List UInt8}
    (hp : RowPrefix flags (cellsOf flags ms) (K.ofBits imm) pre) (ht : OddTail (cellsOf flags ms) 0 (2 ^ 32))
    (prev : KeccakState) (hprev : rd.TokenOf t prev) (v : Vector UInt8 18)
    (hout : KOutOk rd flags (cellsOf flags ms 0) os
      (keccakF1600 (xorRate zeroState (padBlock (pre ++ (v.toList ++ outputValue prev)))))) :
    KExactWV rd ms t os imm flags v :=
  kwv_linked prev v (by simp [KeccakFlagBits.linked, hs]) hprev (keccakInput_nodeR hs hp ht _ (by simp)) hout

/-! ## Commands -/

variable {X : Type} [DecidableEq X]

/-- **A command's `KECCAK` exact with the hinted value `v`**: `KOk` with its value given. -/
def KOkV (rd : Reader) (ρ : X → E) (v : Vector UInt8 18) : Cmd X → Prop
  | .keccak tm tt tos imm flags => KExactWV rd (tm.map (Tm.eval ρ)) (tt.eval ρ) (tos.map (Tm.eval ρ)) imm flags v
  | .hash2 .. => False
  | _ => True

omit [DecidableEq X] in
theorem KOkV.kOk {ρ : X → E} {v : Vector UInt8 18} {c : Cmd X} (h : KOkV rd ρ v c) : KOk rd ρ c := by
  cases c with
  | keccak => exact KExactWV.exactW h
  | hash2 => exact h.elim
  | _ => trivial

/-- **The entries a command gives its free `KECCAK`**: a free `KECCAK` one, whose hinted value it is exact with;
never a `hash2`; any other command none. -/
def KOkF (rd : Reader) (ρ : X → E) : Cmd X → List (List E) → Prop
  | .keccak tm tt tos imm flags, es =>
    if flags.free then ∃ e v, es = [e] ∧
      hintedValue (e.getD 0 0) (e.getD 1 0) (if flags.enc then 4 else 18) = some v ∧
      KExactWV rd (tm.map (Tm.eval ρ)) (tt.eval ρ) (tos.map (Tm.eval ρ)) imm flags v
    else es = []
  | .hash2 .., _ => False
  | _, es => es = []

/-- **The entries a key command gives**: a `match`'s, at the arm its selector takes, its commands' in order; any
other command's own. -/
def COkF (rd : Reader) (ρ : X → E) : Cmd X → List (List E) → Prop
  | .match_ tc arms, es => ∀ j (hj : j < arms.length), tc.eval ρ = ofK (addressOfIndex j) →
    ∃ ess, List.Forall₂ (KOkF rd ρ) (arms[j].filter cmdKey) ess ∧ es = ess.flatten
  | c, es => KOkF rd ρ c es

omit [DecidableEq X] in
/-- A free `KECCAK` exact with the hinted value of its entry `e`. -/
theorem kOkF_of_v {ρ : X → E} {tm : List (Tm X)} {tt : Tm X} {tos : List (Tm X)} {v : Vector UInt8 18}
    {e : List E} (hf : flags.free = true)
    (he : hintedValue (e.getD 0 0) (e.getD 1 0) (if flags.enc then 4 else 18) = some v)
    (h : KOkV rd ρ v (.keccak tm tt tos imm flags)) : KOkF rd ρ (.keccak tm tt tos imm flags) [e] := by
  simp only [KOkF, hf, ↓reduceIte]
  exact ⟨e, v, rfl, he, h⟩

omit [DecidableEq X] in
/-- A free `KECCAK` with no encoding counter, exact with the eighteen-byte value of its entry `e`. -/
theorem kOkF_of_v18 {ρ : X → E} {tm : List (Tm X)} {tt : Tm X} {tos : List (Tm X)} {v : Vector UInt8 18}
    {e : List E} (hf : flags.free = true) (hen : flags.enc = false)
    (he : hintedValue (e.getD 0 0) (e.getD 1 0) 18 = some v) (h : KOkV rd ρ v (.keccak tm tt tos imm flags)) :
    KOkF rd ρ (.keccak tm tt tos imm flags) [e] :=
  kOkF_of_v hf (by simp only [hen, Bool.false_eq_true, ↓reduceIte]; exact he) h

omit [DecidableEq X] in
/-- A `KECCAK` that is not free gives no entry. -/
theorem kOkF_nonfree {ρ : X → E} {tm : List (Tm X)} {tt : Tm X} {tos : List (Tm X)} (hf : flags.free = false) :
    KOkF rd ρ (.keccak tm tt tos imm flags) [] := by
  simp [KOkF, hf]

omit [DecidableEq X] in
theorem cOkF_of_kOkF {ρ : X → E} {c : Cmd X} {es : List (List E)} (hm : ∀ tc arms, c ≠ .match_ tc arms)
    (h : KOkF rd ρ c es) : COkF rd ρ c es := by
  cases c with
  | match_ tc arms => exact absurd rfl (hm tc arms)
  | _ => exact h

/-! ## Free atoms -/

/-- A free atom exact with the hinted value of the entry `e`: `KeccakExactAtF`'s relation. -/
def FreeOk (rd : Reader) (σ : Val) (a : Atom) (e : List E) : Prop :=
  ∃ v, entryValue a e = some v ∧ KeccakExactV rd σ v a

theorem freeAtoms_append (l l' : List Ev) : freeAtoms (l ++ l') = freeAtoms l ++ freeAtoms l' :=
  List.filterMap_append

theorem freeAtoms_atom (a : Atom) : freeAtoms [.atom a] = if a.isFree then [a] else [] := by
  unfold freeAtoms
  cases h : a.isFree <;> simp [h]

theorem freeAtoms_eq_nil {es : List Ev} (h : ∀ a, Ev.atom a ∈ es → a.isFree = false) : freeAtoms es = [] := by
  unfold freeAtoms
  refine List.filterMap_eq_nil_iff.mpr fun e he => ?_
  cases e with
  | atom a => simp [h a he]
  | _ => rfl

theorem isFree_of_not_keccak {a : Atom} (h : a.isKeccak = false) : a.isFree = false := by
  cases a <;> simp_all [Atom.isKeccak, Atom.isFree]

theorem stmtKey_atom (a : Atom) : stmtKey (.atom a) = a.isKeccak := by
  cases a <;> rfl

variable {m : Map X} {C : CallRel} {rdm : Reader} {σ : Val} {kret : List E → Prop}

/-- **A `KECCAK` atom answered by a command** takes the entries the command gives. -/
theorem freeOk_atom {a : Atom} {c : Cmd X} {es : List (List E)} (hk : a.isKeccak = true)
    (hl : KeyLink m C rdm σ kret (.atom a) c) (hc : KOkF rd (m.rho σ) c es) :
    List.Forall₂ (FreeOk rd σ) (freeAtoms [.atom a]) es := by
  cases a with
  | keccak msgs tok outs imm flags =>
    cases c with
    | keccak tm tt tos imm' flags' =>
      obtain ⟨rfl, rfl, hm, ht, ho⟩ := hl
      rw [freeAtoms_atom]
      by_cases hf : flags.free = true
      · simp only [KOkF, hf, ↓reduceIte] at hc
        obtain ⟨e, v, rfl, he, hv⟩ := hc
        simp only [Atom.isFree, hf, ↓reduceIte]
        refine .cons ⟨v, he, ?_⟩ .nil
        rw [keccakExactV_iff, hm, ht, ho]
        exact hv
      · simp only [KOkF, hf, Bool.false_eq_true, ↓reduceIte] at hc
        subst hc
        simp only [Atom.isFree, hf, Bool.false_eq_true, ↓reduceIte]
        exact .nil
    | hash2 => exact hc.elim
    | _ => exact hl.elim
  | _ => simp [Atom.isKeccak] at hk

/-- **The free atoms of a block of atoms**, its key ones answering the commands `cs`, take the entries the
commands give, in order. -/
theorem freeOk_arm : ∀ {ss : List Stmt} {cs : List (Cmd X)} {ess : List (List (List E))} {es : List Ev},
    ss.all isAtomS = true → walk σ ss = .fall es → List.Forall₂ (KeyLink m C rdm σ kret) (ss.filter stmtKey) cs →
    List.Forall₂ (KOkF rd (m.rho σ)) cs ess → List.Forall₂ (FreeOk rd σ) (freeAtoms es) ess.flatten
  | [], _, _, _, _, hw, hF, hok => by
    rw [walk, Out.fall.injEq] at hw
    subst hw
    simp only [List.filter_nil, List.forall₂_nil_left_iff] at hF
    subst hF
    simp only [List.forall₂_nil_left_iff] at hok
    subst hok
    exact .nil
  | s :: ss, cs, ess, es, hall, hw, hF, hok => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases s with
    | atom a =>
      rw [walk, walk1] at hw
      obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
      rw [Out.fall.injEq] at h1
      subst h1
      rw [freeAtoms_append]
      cases hk : a.isKeccak
      · simp only [List.filter_cons, stmtKey_atom, hk, Bool.false_eq_true, ↓reduceIte] at hF
        rw [freeAtoms_eq_nil (by simp [isFree_of_not_keccak hk]), List.nil_append]
        exact freeOk_arm hall.2 h2 hF hok
      · simp only [List.filter_cons, stmtKey_atom, hk, ↓reduceIte] at hF
        obtain ⟨c, cs', hl, hF', rfl⟩ := List.forall₂_cons_left_iff.mp hF
        obtain ⟨es, ess', hc, hok', rfl⟩ := List.forall₂_cons_left_iff.mp hok
        rw [List.flatten_cons]
        exact List.rel_append (freeOk_atom hk hl hc) (freeOk_arm hall.2 h2 hF' hok')
    | _ => simp [isAtomS] at hall

/-- A statement that is no `dispatch`. -/
def notDispatch : Stmt → Bool
  | .dispatch .. => false
  | _ => true

theorem walkArms_fall {x : V} {e : List Ev} : ∀ (arms : List (List Stmt)) (j0 : ℕ),
    walkArms σ x j0 arms = .fall e →
      ∃ i, ∃ hi : i < arms.length, σ x = ofK (addressOfIndex (j0 + i)) ∧ walk σ arms[i] = .fall e
  | [], _, h => by simp [walkArms] at h
  | a :: as, j0, h => by
    unfold walkArms at h
    split_ifs at h with hx
    · exact ⟨0, by simp, by simpa using hx, h⟩
    · obtain ⟨i, hi, hxi, he⟩ := walkArms_fall as (j0 + 1) h
      exact ⟨i + 1, by simpa using hi, by rw [hxi, show j0 + 1 + i = j0 + (i + 1) by omega], he⟩

/-- **A key statement answered by a key command** takes the entries the command gives: an atom's, or the free
atoms of the arm a `match` takes. -/
theorem freeOk_key {s : Stmt} {c : Cmd X} {es : List (List E)} {e1 : List Ev} (hflat : flatS s = true)
    (hd : notDispatch s = true) (hk : stmtKey s = true) (hw : walk1 σ s = .fall e1)
    (hl : KeyLink m C rdm σ kret s c) (hc : COkF rd (m.rho σ) c es) :
    List.Forall₂ (FreeOk rd σ) (freeAtoms e1) es := by
  cases s with
  | atom a =>
    rw [walk1, Out.fall.injEq] at hw
    subst hw
    rw [stmtKey_atom] at hk
    cases c with
    | match_ => cases a <;> exact hl.elim
    | _ => exact freeOk_atom hk hl hc
  | match_ x arms =>
    cases c with
    | match_ tc rarms =>
      simp only [flatS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hflat
      obtain ⟨hxe, j, hj, hxj, hj', hF'⟩ := matchLink_arm hl
      rw [walk1] at hw
      obtain ⟨i, hi, hxi, hwi⟩ := walkArms_fall arms 0 hw
      rw [Nat.zero_add] at hxi
      have e : i = j := gpow_injOn (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega))
        (ofK_injective (hxi.symm.trans hxj))
      subst e
      obtain ⟨ess, hok, rfl⟩ := hc i hj' (hxe.symm.trans hxi)
      exact freeOk_arm (List.all_eq_true.mpr (hflat.2 _ (List.getElem_mem hi))) hwi hF' hok
    | _ => exact hl.elim
  | call f args rets =>
    rw [walk1, Out.fall.injEq] at hw
    subst hw
    cases c with
    | call =>
      have hc' : es = [] := hc
      subst hc'
      rw [freeAtoms_eq_nil (by simp)]
      exact .nil
    | _ => exact hl.elim
  | dispatch => simp [notDispatch] at hd
  | ite => simp [flatS] at hflat
  | callIf => simp [stmtKey] at hk
  | ret => simp [walk1] at hw

/-- A statement that is not key runs no free atom. -/
theorem freeAtoms_nonkey {s : Stmt} {e1 : List Ev} (hflat : flatS s = true) (hk : stmtKey s = false)
    (hw : walk1 σ s = .fall e1) : freeAtoms e1 = [] := by
  cases s with
  | atom a =>
    rw [walk1, Out.fall.injEq] at hw
    subst hw
    rw [stmtKey_atom] at hk
    rw [freeAtoms_atom, isFree_of_not_keccak hk]
    rfl
  | callIf c f args =>
    rw [walk1, Out.fall.injEq] at hw
    subst hw
    refine freeAtoms_eq_nil fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | ha
    · cases ha
    · split at ha <;> cases ha
  | ret => simp [walk1] at hw
  | ite => simp [flatS] at hflat
  | _ => simp [stmtKey] at hk

/-- **The free atoms of a flat block that falls through**, its key statements answering the commands `cs`, take
the entries the commands give, in order. -/
theorem freeOk_flat : ∀ {ss : List Stmt} {cs : List (Cmd X)} {ess : List (List (List E))} {es : List Ev},
    ss.all flatS = true → ss.all notDispatch = true → walk σ ss = .fall es →
    List.Forall₂ (KeyLink m C rdm σ kret) (ss.filter stmtKey) cs →
    List.Forall₂ (COkF rd (m.rho σ)) cs ess → List.Forall₂ (FreeOk rd σ) (freeAtoms es) ess.flatten
  | [], _, _, _, _, _, hw, hF, hok => by
    rw [walk, Out.fall.injEq] at hw
    subst hw
    simp only [List.filter_nil, List.forall₂_nil_left_iff] at hF
    subst hF
    simp only [List.forall₂_nil_left_iff] at hok
    subst hok
    exact .nil
  | s :: ss, cs, ess, es, hflat, hnd, hw, hF, hok => by
    simp only [List.all_cons, Bool.and_eq_true] at hflat hnd
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [freeAtoms_append]
    cases hk : stmtKey s
    · simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte] at hF
      rw [freeAtoms_nonkey hflat.1 hk h1, List.nil_append]
      exact freeOk_flat hflat.2 hnd.2 h2 hF hok
    · simp only [List.filter_cons, hk, ↓reduceIte] at hF
      obtain ⟨c, cs', hl, hF', rfl⟩ := List.forall₂_cons_left_iff.mp hF
      obtain ⟨es0, ess', hc, hok', rfl⟩ := List.forall₂_cons_left_iff.mp hok
      rw [List.flatten_cons]
      exact List.rel_append (freeOk_key hflat.1 hnd.1 hk h1 hl hc) (freeOk_flat hflat.2 hnd.2 h2 hF' hok')

/-- **A flat block without key statements runs no free atom.** -/
theorem freeAtoms_nokey {ss : List Stmt} (hflat : ss.all flatS = true) (hk : ss.filter stmtKey = []) :
    freeAtoms (outEvs (walk σ ss)) = [] := by
  refine freeAtoms_eq_nil fun a ha => ?_
  obtain ⟨s, hs, hsa⟩ := walk_atom hflat ha
  have hns : stmtKey s = false := by
    cases h : stmtKey s
    · rfl
    · have : s ∈ ss.filter stmtKey := List.mem_filter.mpr ⟨hs, h⟩
      rw [hk] at this
      exact absurd this List.not_mem_nil
  rcases hsa with rfl | ⟨x, arms, rfl, -⟩
  · rw [stmtKey_atom] at hns
    exact isFree_of_not_keccak hns
  · simp [stmtKey] at hns

theorem walk_atoms_fall : ∀ {l : List Stmt}, l.all isAtomS = true → ∃ e, walk σ l = .fall e
  | [], _ => ⟨[], rfl⟩
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨e, he⟩ := walk_atoms_fall h.2
    cases s with
    | atom a => exact ⟨.atom a :: e, by rw [walk, walk1, he]; rfl⟩
    | _ => simp [isAtomS] at h

theorem walkArms_atoms {x : V} : ∀ (arms : List (List Stmt)) (j : ℕ), (∀ a ∈ arms, a.all isAtomS = true) →
    (∃ e, walkArms σ x j arms = .fall e) ∨ walkArms σ x j arms = .stuck
  | [], _, _ => Or.inr rfl
  | a :: as, j, h => by
    unfold walkArms
    split_ifs
    · exact Or.inl (walk_atoms_fall (h a List.mem_cons_self))
    · exact walkArms_atoms as (j + 1) fun a' ha' => h a' (List.mem_cons_of_mem _ ha')

theorem pick_fall {x : V} {args rets : List V} : ∀ (fs : List FnId) (j : ℕ),
    (∃ e, pick σ x args rets j fs = .fall e) ∨ pick σ x args rets j fs = .stuck
  | [], _ => Or.inr rfl
  | f :: fs, j => by
    unfold pick
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact pick_fall fs (j + 1)

/-- A flat statement without a `ret` falls through or is stuck. -/
theorem walk1_flat {s : Stmt} (hflat : flatS s = true) (hr : Stmt.noRet s = true) :
    (∃ e, walk1 σ s = .fall e) ∨ walk1 σ s = .stuck := by
  cases s with
  | atom => exact Or.inl ⟨_, rfl⟩
  | ite => simp [flatS] at hflat
  | match_ x arms =>
    simp only [flatS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hflat
    rw [walk1]
    exact walkArms_atoms arms 0 fun a ha => List.all_eq_true.mpr (hflat.2 a ha)
  | call => exact Or.inl ⟨_, rfl⟩
  | callIf => exact Or.inl ⟨_, rfl⟩
  | dispatch => rw [walk1]; exact pick_fall _ 0
  | ret => simp [Stmt.noRet] at hr

/-- **A returning walk of `A ++ B`**, `A` flat without a `ret`: `A` falls through, its events first. -/
theorem walk_split_ret {B : List Stmt} {vs : List V} : ∀ {A : List Stmt} {es : List Ev}, A.all flatS = true →
    Stmt.noRetList A = true → walk σ (A ++ B) = .ret es vs → ∃ esA, walk σ A = .fall esA ∧ es = esA ++ outEvs (walk σ B)
  | [], es, _, _, hw => ⟨[], rfl, by rw [List.nil_append] at hw; rw [hw]; rfl⟩
  | s :: A, es, hflat, hr, hw => by
    simp only [List.all_cons, Bool.and_eq_true] at hflat
    simp only [Stmt.noRetList, Bool.and_eq_true] at hr
    rw [List.cons_append, walk] at hw
    rcases walk1_flat hflat.1 hr.1 with ⟨e1, h1⟩ | h1
    · rw [h1, Out.seq] at hw
      cases h2 : walk σ (A ++ B) with
      | ret es' vs' =>
        rw [h2, Out.pre, Out.ret.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        obtain ⟨esA, hA, rfl⟩ := walk_split_ret hflat.2 hr.2 h2
        exact ⟨e1 ++ esA, by rw [walk, h1, hA]; rfl, (List.append_assoc _ _ _).symm⟩
      | fall _ => rw [h2] at hw; simp [Out.pre] at hw
      | stuck => rw [h2] at hw; simp [Out.pre] at hw
    · rw [h1] at hw; simp [Out.seq] at hw

/-- **A linked body's free atoms take its key commands' entries**: the body `A ++ B`, `A` flat without `ret` or
`dispatch`, its key statements answering the commands `cs`, `B` flat without key statements; the free atoms of a
returning walk, in order, are exact with the hinted values of the commands' entries, flattened. -/
theorem freeOk_of_walk {A B : List Stmt} {cs : List (Cmd X)} {ess : List (List (List E))} {es : List Ev}
    {vs : List V} (hA : A.all flatS = true) (hd : A.all notDispatch = true) (hr : Stmt.noRetList A = true)
    (hB : B.all flatS = true) (hBk : B.filter stmtKey = []) (hw : walk σ (A ++ B) = .ret es vs)
    (hF : List.Forall₂ (KeyLink m C rdm σ kret) (A.filter stmtKey) cs)
    (hok : List.Forall₂ (COkF rd (m.rho σ)) cs ess) : List.Forall₂ (FreeOk rd σ) (freeAtoms es) ess.flatten := by
  obtain ⟨esA, hwA, rfl⟩ := walk_split_ret hA hr hw
  rw [freeAtoms_append, freeAtoms_nokey hB hBk, List.append_nil]
  exact freeOk_flat hA hd hwA hF hok

end
end LeanVM.Guest.B1.Sig
