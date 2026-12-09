/-
  LeanVM.Guest.B1.Sig.LinkKeccak

  A linked body's `KECCAK` atoms are exact when its reference's `KECCAK` commands are: the
  commands' exactness on words, and its transfer along a link's walk.
-/

module

public import LeanVM.Guest.B1.Sig.LinkAt
public import LeanVM.Guest.CoreMode.Fam.RefKeccakShapes
public import LeanVM.Guest.CoreMode.Fam.RefKeccakSteps
import LeanVM.Parameters.Generator

/-!
# `KeccakExact` through a link

`KExactW` is `KeccakExact` of a `KECCAK` on its words (`keccakExact_iff`), so a command's
exactness is a property of its terms at the names' words (`KOk`; for a `match`, of each arm's
commands at the arm its selector takes, `COk`). The step lemmas of `RefKeccakShapes.lean` hold on
words (`kExactW_of`): `kw_kp`, `kw_start`, `kw_chain`, `kw_enc`, `kw_nodeL`, `kw_nodeR`, `kw_fresh`,
`kw_plain`, `kw_block`.

A link (`LinkAt.lean`) answers each key statement of a body with a key command, a `KECCAK` atom's
words its command's terms at `m.rho σ`. In a body without `ite` whose `match`es' arms are atoms
(`flatS`), each `KECCAK` atom the walk runs is a key statement of the body or of the arm its
`match` takes (`walk_atom`). So the body's `KECCAK` atoms are exact when the commands are
(`keccakExact_of_walk_link`), and a node is (`keccakExactAt_of_walk`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## Exactness on words -/

/-- **`KeccakExact` on words**: message words `ms`, token word `t`, output words `os`. -/
def KExactW (rd : Reader) (ms : List E) (t : E) (os : List E) (imm : ℕ) (flags : KeccakFlags) : Prop :=
  ∃ (prev : KeccakState) (v : Vector UInt8 18) (input : KeccakState),
    (if flags.linked then rd.TokenOf t prev else prev = zeroState) ∧
    keccakInput flags (cellsOf flags ms) (K.ofBits imm) prev v.toList = some input ∧
    KOutOk rd flags (cellsOf flags ms 0) os (keccakF1600 input)

theorem keccakExact_iff {rd : Reader} {σ : Val} {msgs : List V} {tok : V} {outs : List V} {imm : ℕ}
    {flags : KeccakFlags} :
    KeccakExact rd σ (.keccak msgs tok outs imm flags) ↔
      KExactW rd (msgs.map σ) (σ tok) (outs.map σ) imm flags :=
  Iff.rfl

/-- The valuation reading the value `v` as word `v.idx` of `ws`. -/
def canonVal (ws : List E) : Val := fun v => ws.getD v.idx 0

theorem map_canonVal (ws us : List E) (k : ℕ) (h : ∀ i < us.length, ws.getD (i + k) 0 = us.getD i 0) :
    ((List.range us.length).map fun i => V.param (i + k)).map (canonVal ws) = us := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, canonVal, V.param]
  rw [h i h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- **Exactness on words from exactness of every atom with those words.** -/
theorem kExactW_of {rd : Reader} {ms : List E} {t : E} {os : List E} {imm : ℕ} {flags : KeccakFlags}
    (h : ∀ (σ : Val) (msgs : List V) (tok : V) (outs : List V), msgs.map σ = ms → σ tok = t →
      outs.map σ = os → KeccakExact rd σ (.keccak msgs tok outs imm flags)) :
    KExactW rd ms t os imm flags := by
  have hm := map_canonVal (t :: (ms ++ os)) ms 1 fun i hi => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_append_left hi]
  have ho := map_canonVal (t :: (ms ++ os)) os (ms.length + 1) fun i hi => by
    rw [show i + (ms.length + 1) = (ms.length + i) + 1 by omega, List.getD_cons_succ]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  have e := keccakExact_iff.mp (h _ _ (V.param 0) _ hm rfl ho)
  rwa [hm, ho] at e

variable {rd : Reader} {ms : List E} {t : E} {os : List E} {imm : ℕ} {flags : KeccakFlags}

/-- A fresh block with the key pair word and no value source (`keccakExact_kp`). -/
theorem kw_kp (hkp : flags.kp = true) (hs : flags.start = false) (hch : flags.chain = false)
    (hn : flags.nodeL = false) (hr : flags.nodeR = false) (hd : flags.dig = false)
    (hout : KOutOk rd flags (cellsOf flags ms 0) os
      (keccakF1600 (prefixState flags (cellsOf flags ms) (K.ofBits imm)))) :
    KExactW rd ms t os imm flags :=
  kExactW_of fun _ _ _ _ hm _ ho => by subst hm ho; exact keccakExact_kp hkp hs hch hn hr hd hout

/-- A `start` row (`keccakExact_start`). -/
theorem kw_start (hs : flags.start = true) {pre : List UInt8}
    (hp : RowPrefix flags (cellsOf flags ms) (K.ofBits imm) pre) (ht : OddTail (cellsOf flags ms) (2 ^ 16) 0)
    (v : Vector UInt8 18)
    (hout : KOutOk rd flags (cellsOf flags ms 0) os (keccakF1600 (xorRate zeroState (padBlock (pre ++ v.toList))))) :
    KExactW rd ms t os imm flags :=
  kExactW_of fun _ _ _ _ hm _ ho => by subst hm ho; exact keccakExact_start hs hp ht v hout

/-- A `chain` row (`keccakExact_chain`). -/
theorem kw_chain (hs : flags.chain = true) (he : flags.enc = false) {pre : List UInt8}
    (hp : RowPrefix flags (cellsOf flags ms) (K.ofBits imm) pre) (ht : OddTail (cellsOf flags ms) (2 ^ 16) 0)
    (prev : KeccakState) (hprev : rd.TokenOf t prev)
    (hout : KOutOk rd flags (cellsOf flags ms 0) os
      (keccakF1600 (xorRate zeroState (padBlock (pre ++ outputValue prev))))) :
    KExactW rd ms t os imm flags :=
  kExactW_of fun _ _ _ _ hm htk ho => by subst hm htk ho; exact keccakExact_chain hs he hp ht prev hprev hout

/-- An encoding's `chain` row (`keccakExact_enc`). -/
theorem kw_enc (hs : flags.chain = true) (he : flags.enc = true) {pre : List UInt8}
    (hp : RowPrefix flags (cellsOf flags ms) (K.ofBits imm) pre) (ht : OddTail (cellsOf flags ms) (2 ^ 48) 0)
    (prev : KeccakState) (hprev : rd.TokenOf t prev) (v : Vector UInt8 18)
    (hout : KOutOk rd flags (cellsOf flags ms 0) os
      (keccakF1600 (xorRate zeroState (padBlock (pre ++ (outputValue prev ++ v.toList.take 4)))))) :
    KExactW rd ms t os imm flags :=
  kExactW_of fun _ _ _ _ hm htk ho => by subst hm htk ho; exact keccakExact_enc hs he hp ht prev hprev v hout

/-- A left Merkle node (`keccakExact_nodeL`). -/
theorem kw_nodeL (hs : flags.nodeL = true) {pre : List UInt8}
    (hp : RowPrefix flags (cellsOf flags ms) (K.ofBits imm) pre) (ht : OddTail (cellsOf flags ms) 0 (2 ^ 32))
    (prev : KeccakState) (hprev : rd.TokenOf t prev) (v : Vector UInt8 18)
    (hout : KOutOk rd flags (cellsOf flags ms 0) os
      (keccakF1600 (xorRate zeroState (padBlock (pre ++ (outputValue prev ++ v.toList)))))) :
    KExactW rd ms t os imm flags :=
  kExactW_of fun _ _ _ _ hm htk ho => by subst hm htk ho; exact keccakExact_nodeL hs hp ht prev hprev v hout

/-- A right Merkle node (`keccakExact_nodeR`). -/
theorem kw_nodeR (hs : flags.nodeR = true) {pre : List UInt8}
    (hp : RowPrefix flags (cellsOf flags ms) (K.ofBits imm) pre) (ht : OddTail (cellsOf flags ms) 0 (2 ^ 32))
    (prev : KeccakState) (hprev : rd.TokenOf t prev) (v : Vector UInt8 18)
    (hout : KOutOk rd flags (cellsOf flags ms 0) os
      (keccakF1600 (xorRate zeroState (padBlock (pre ++ (v.toList ++ outputValue prev)))))) :
    KExactW rd ms t os imm flags :=
  kExactW_of fun _ _ _ _ hm htk ho => by subst hm htk ho; exact keccakExact_nodeR hs hp ht prev hprev v hout

/-- A fresh step from its input (`keccakExact_fresh`). -/
theorem kw_fresh (v : Vector UInt8 18) {input : KeccakState} (hl : flags.linked = false)
    (hin : keccakInput flags (cellsOf flags ms) (K.ofBits imm) zeroState v.toList = some input)
    (hout : KOutOk rd flags (cellsOf flags ms 0) os (keccakF1600 input)) : KExactW rd ms t os imm flags :=
  kExactW_of fun _ _ _ _ hm _ ho => by subst hm ho; exact keccakExact_fresh v hl hin hout

/-- A plain step (`keccakExact_plain`). -/
theorem kw_plain {S : KeccakState} (hf : plainFlags flags = true) (hsw : flags.sw = none)
    (hprev : flags.cont = true → rd.TokenOf t S) (hfresh : flags.cont = false → S = zeroState)
    (h0 : flags.w0 = true → os.getD 0 0 = firstOutputCell (plainOut flags (cells9 ms) imm S))
    (h1 : flags.w1 = true → os.getD 1 0 = secondOutputCell flags.trunc (plainOut flags (cells9 ms) imm S))
    (hmore : flags.more = true → rd.TokenOf (os.getD 2 0) (plainOut flags (cells9 ms) imm S)) :
    KExactW rd ms t os imm flags :=
  kExactW_of fun _ _ _ _ hm htk ho => by
    subst hm htk ho; exact keccakExact_plain hf hsw hprev hfresh h0 h1 hmore

/-- Block `k` of a sponge chain over cells `P` from `S0` (`keccakExact_block`). -/
theorem kw_block {P : List E} {S0 : KeccakState} {k : ℕ} (hf : plainFlags flags = true)
    (hodd : flags.odd = inLayout k)
    (hcells : withImmediate (cells9 ms) (K.ofBits imm) = blockMsg (P.drop (17 * k / 2)))
    (hprev : flags.cont = true → rd.TokenOf t (absorbChunks k S0 (cellsBytes P)))
    (hfresh : flags.cont = false → absorbChunks k S0 (cellsBytes P) = zeroState) (hsw : flags.sw = none)
    (h0 : flags.w0 = true → os.getD 0 0 = firstOutputCell (absorbChunks (k + 1) S0 (cellsBytes P)))
    (h1 : flags.w1 = true → os.getD 1 0 = secondOutputCell flags.trunc (absorbChunks (k + 1) S0 (cellsBytes P)))
    (hmore : flags.more = true → rd.TokenOf (os.getD 2 0) (absorbChunks (k + 1) S0 (cellsBytes P))) :
    KExactW rd ms t os imm flags :=
  kExactW_of fun _ _ _ _ hm htk ho => by
    subst hm htk ho; exact keccakExact_block hf hodd hcells hprev hfresh hsw h0 h1 hmore

/-! ## Commands -/

variable {X : Type} [DecidableEq X]

/-- **A command's `KECCAK` is exact** at the names' words `ρ`: a `keccak` on its terms' words; never a
`hash2`; any other command is. -/
def KOk (rd : Reader) (ρ : X → E) : Cmd X → Prop
  | .keccak tm tt tos imm flags => KExactW rd (tm.map (Tm.eval ρ)) (tt.eval ρ) (tos.map (Tm.eval ρ)) imm flags
  | .hash2 .. => False
  | _ => True

/-- **A key command is exact**: a `match`'s commands in the arm its selector takes, any other
command's `KECCAK`. -/
def COk (rd : Reader) (ρ : X → E) : Cmd X → Prop
  | .match_ tc arms => ∀ j (hj : j < arms.length), tc.eval ρ = ofK (addressOfIndex j) → ∀ c ∈ arms[j], KOk rd ρ c
  | .keccak tm tt tos imm flags => KOk rd ρ (.keccak tm tt tos imm flags)
  | .hash2 .. => False
  | _ => True

omit [DecidableEq X] in
theorem cOk_of_kOk {ρ : X → E} {c : Cmd X} (hm : ∀ tc arms, c ≠ .match_ tc arms) (h : KOk rd ρ c) :
    COk rd ρ c := by
  cases c with
  | match_ tc arms => exact absurd rfl (hm tc arms)
  | _ => exact h

/-! ## The walk's `KECCAK` atoms -/

/-- The events of an outcome. -/
def outEvs : Out → List Ev
  | .fall es => es
  | .ret es _ => es
  | .stuck => []

theorem outEvs_seq {o k : Out} {e : Ev} (h : e ∈ outEvs (o.seq k)) : e ∈ outEvs o ∨ e ∈ outEvs k := by
  cases o with
  | fall es =>
    cases k <;> simp only [Out.seq, Out.pre, outEvs, List.mem_append, List.not_mem_nil] at h ⊢ <;> tauto
  | ret es vs => exact Or.inl h
  | stuck => cases h

/-- An atom statement. -/
def isAtomS : Stmt → Bool
  | .atom _ => true
  | _ => false

/-- **A statement whose walk's atoms are its own**: no `ite`; a `match` of at most `2^32` arms, each
of atoms. -/
def flatS : Stmt → Bool
  | .ite .. => false
  | .match_ _ arms => decide (arms.length ≤ 2 ^ 32) && arms.all fun a => a.all isAtomS
  | _ => true

variable {σ : Val} {a : Atom}

theorem walk_atoms : ∀ {l : List Stmt}, l.all isAtomS = true → Ev.atom a ∈ outEvs (walk σ l) → Stmt.atom a ∈ l
  | [], _, h => by simp [walk, outEvs] at h
  | s :: l, hl, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    rw [walk] at h
    rcases outEvs_seq h with h | h
    · cases s with
      | atom b =>
        simp only [walk1, outEvs, List.mem_singleton, Ev.atom.injEq] at h
        rw [h]
        exact List.mem_cons_self
      | _ => simp [isAtomS] at hl
    · exact List.mem_cons_of_mem _ (walk_atoms hl.2 h)

theorem walkArms_evs {x : V} {e : Ev} : ∀ (arms : List (List Stmt)) (j0 : ℕ),
    e ∈ outEvs (walkArms σ x j0 arms) →
      ∃ i, ∃ hi : i < arms.length, σ x = ofK (addressOfIndex (j0 + i)) ∧ e ∈ outEvs (walk σ arms[i])
  | [], _, h => by simp [walkArms, outEvs] at h
  | a :: as, j0, h => by
    unfold walkArms at h
    split_ifs at h with hx
    · exact ⟨0, by simp, by simpa using hx, h⟩
    · obtain ⟨i, hi, hxi, he⟩ := walkArms_evs as (j0 + 1) h
      exact ⟨i + 1, by simpa using hi, by rw [hxi, show j0 + 1 + i = j0 + (i + 1) by omega], he⟩

theorem pick_evs {x : V} {args rets : List V} {e : Ev} : ∀ (fs : List FnId) (j : ℕ),
    e ∈ outEvs (pick σ x args rets j fs) → ∃ f, e = .call f args rets
  | [], _, h => by simp [pick, outEvs] at h
  | f :: fs, j, h => by
    unfold pick at h
    split_ifs at h
    · exact ⟨f, by simpa [outEvs] using h⟩
    · exact pick_evs fs (j + 1) h

/-- What an atom the walk of a statement runs is: the statement, or an atom of the arm it takes. -/
def AtomFrom (σ : Val) (a : Atom) (s : Stmt) : Prop :=
  s = .atom a ∨ ∃ x arms, s = .match_ x arms ∧ arms.length ≤ 2 ^ 32 ∧
    ∃ j, ∃ hj : j < arms.length, σ x = ofK (addressOfIndex j) ∧ Stmt.atom a ∈ arms[j]

theorem walk1_atom {s : Stmt} (hs : flatS s = true) (h : Ev.atom a ∈ outEvs (walk1 σ s)) : AtomFrom σ a s := by
  cases s with
  | atom b =>
    simp only [walk1, outEvs, List.mem_singleton, Ev.atom.injEq] at h
    exact Or.inl (by rw [h])
  | ite => simp [flatS] at hs
  | match_ x arms =>
    simp only [flatS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
    rw [walk1] at h
    obtain ⟨i, hi, hx, he⟩ := walkArms_evs arms 0 h
    exact Or.inr ⟨x, arms, rfl, hs.1, i, hi, by simpa using hx,
      walk_atoms (List.all_eq_true.mpr (hs.2 _ (List.getElem_mem hi))) he⟩
  | call => simp [walk1, outEvs] at h
  | callIf c f args =>
    simp only [walk1, outEvs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · cases h
    · split at h <;> cases h
  | dispatch x fs args rets =>
    obtain ⟨f, hf⟩ := pick_evs fs 0 h
    cases hf
  | ret => simp [walk1, outEvs] at h

/-- **An atom the walk of a flat block runs** comes from one of its statements. -/
theorem walk_atom : ∀ {ss : List Stmt}, ss.all flatS = true → Ev.atom a ∈ outEvs (walk σ ss) →
    ∃ s ∈ ss, AtomFrom σ a s
  | [], _, h => by simp [walk, outEvs] at h
  | s :: ss, hss, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hss
    rw [walk] at h
    rcases outEvs_seq h with h | h
    · exact ⟨s, List.mem_cons_self, walk1_atom hss.1 h⟩
    · obtain ⟨s', hs', hf⟩ := walk_atom hss.2 h
      exact ⟨s', List.mem_cons_of_mem _ hs', hf⟩

/-! ## The transfer -/

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {x : α}, x ∈ l1 → ∃ y ∈ l2, R x y
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons (a := a) (b := b) hr hs, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨b, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hxy⟩ := forall₂_mem_left hs h
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

variable {m : Map X} {C : CallRel} {rdm : Reader} {kret : List E → Prop}

/-- **A `KECCAK` atom answered by an exact command is exact.** -/
theorem keccakExact_of_keyLink {c : Cmd X} (hk : a.isKeccak = true) (hl : KeyLink m C rdm σ kret (.atom a) c)
    (hc : KOk rd (m.rho σ) c) : KeccakExact rd σ a := by
  cases a with
  | keccak msgs tok outs imm flags =>
    cases c with
    | keccak tm tt tos imm' flags' =>
      obtain ⟨rfl, rfl, hm, ht, ho⟩ := hl
      rw [keccakExact_iff, hm, ht, ho]
      exact hc
    | hash2 => exact hc.elim
    | _ => exact hl.elim
  | _ => simp [Atom.isKeccak] at hk

/-- An exact key command answering an atom is exact as a command. -/
theorem kOk_of_cOk {c : Cmd X} (hl : KeyLink m C rdm σ kret (.atom a) c) (hc : COk rd (m.rho σ) c) :
    KOk rd (m.rho σ) c := by
  cases c with
  | match_ => cases a <;> exact hl.elim
  | keccak => exact hc
  | hash2 => exact hc.elim
  | _ => trivial

/-- An exact `match`'s arm, at the arm its selector takes: its commands are exact. -/
theorem kOk_arm {tc : Tm X} {rarms : List (List (Cmd X))} (hc : COk rd (m.rho σ) (.match_ tc rarms)) {j : ℕ}
    (hj : j < rarms.length) (hx : tc.eval (m.rho σ) = ofK (addressOfIndex j)) {c : Cmd X} (hm : c ∈ rarms[j]) :
    KOk rd (m.rho σ) c := by
  simp only [COk] at hc
  exact hc j hj hx c hm

/-- **The `KECCAK` atoms a linked flat block's walk runs are exact**: its key statements among
`ss1`, whose key statements answer the commands `rs`; each key command exact. -/
theorem keccakExact_of_walk_keys {ss ss1 : List Stmt} {rs : List (Cmd X)}
    (hF : List.Forall₂ (KeyLink m C rdm σ kret) (ss1.filter stmtKey) (rs.filter cmdKey))
    (hkeys : ∀ s ∈ ss, stmtKey s = true → s ∈ ss1) (hflat : ss.all flatS = true)
    (hok : ∀ c ∈ rs.filter cmdKey, COk rd (m.rho σ) c) (ha : Ev.atom a ∈ outEvs (walk σ ss)) :
    KeccakExact rd σ a := by
  cases hk : a.isKeccak
  · exact keccakExact_of_not hk
  obtain ⟨s, hs, hsa⟩ := walk_atom hflat ha
  have hkey : stmtKey s = true := by
    rcases hsa with rfl | ⟨x, arms, rfl, -⟩
    · cases a <;> simp_all [Atom.isKeccak, stmtKey]
    · rfl
  have hs1 : s ∈ ss1.filter stmtKey := List.mem_filter.mpr ⟨hkeys s hs hkey, hkey⟩
  obtain ⟨c, hc, hl⟩ := forall₂_mem_left hF hs1
  rcases hsa with rfl | ⟨x, arms, rfl, hlen, j, hj, hx, hmem⟩
  · exact keccakExact_of_keyLink hk hl (kOk_of_cOk hl (hok c hc))
  · cases c with
    | match_ tc rarms =>
      obtain ⟨hxe, j', hj', hxj', hj'r, hF'⟩ := matchLink_arm hl
      have e : j = j' := gpow_injOn (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega))
        (ofK_injective (hx.symm.trans hxj'))
      subst e
      have hmem' : Stmt.atom a ∈ arms[j].filter stmtKey :=
        List.mem_filter.mpr ⟨hmem, by cases a <;> simp_all [Atom.isKeccak, stmtKey]⟩
      obtain ⟨c', hc', hl'⟩ := forall₂_mem_left hF' hmem'
      exact keccakExact_of_keyLink hk hl'
        (kOk_arm (hok _ hc) hj'r (hxe.symm.trans hx) (List.mem_of_mem_filter hc'))
    | _ => exact hl.elim

/-- Key statements of `ss0 ++ (ss1 ++ ss2)` are in `ss1` when `ss0` and `ss2` have none. -/
theorem keys_mid {ss0 ss1 ss2 : List Stmt} (h0 : ss0.filter stmtKey = []) (h2 : ss2.filter stmtKey = []) :
    ∀ s ∈ ss0 ++ (ss1 ++ ss2), stmtKey s = true → s ∈ ss1 := by
  intro s hs hk
  rcases List.mem_append.mp hs with hs | hs
  · have : s ∈ ss0.filter stmtKey := List.mem_filter.mpr ⟨hs, hk⟩
    rw [h0] at this; exact absurd this List.not_mem_nil
  rcases List.mem_append.mp hs with hs | hs
  · exact hs
  · have : s ∈ ss2.filter stmtKey := List.mem_filter.mpr ⟨hs, hk⟩
    rw [h2] at this; exact absurd this List.not_mem_nil

/-- **The `KECCAK` atoms a linked flat body's walk runs are exact**: the body `ss1 ++ ss2`, its key
statements up to `ss1` answering the commands `rs`, none after; each key command exact. -/
theorem keccakExact_of_walk_link {ss1 ss2 : List Stmt} {rs : List (Cmd X)}
    (hF : List.Forall₂ (KeyLink m C rdm σ kret) (ss1.filter stmtKey) (rs.filter cmdKey))
    (h2 : ss2.filter stmtKey = []) (hflat : (ss1 ++ ss2).all flatS = true)
    (hok : ∀ c ∈ rs.filter cmdKey, COk rd (m.rho σ) c) (ha : Ev.atom a ∈ outEvs (walk σ (ss1 ++ ss2))) :
    KeccakExact rd σ a :=
  keccakExact_of_walk_keys hF (fun s hs hk => keys_mid (ss0 := []) rfl h2 s hs hk) hflat hok ha

/-- **A node's `KECCAK` atoms are exact** when those of its function's body's walk are. -/
theorem keccakExactAt_of_walk {f : FnId} {fn : Fn} (hfind : coreProgram.find? f = some fn)
    (H : ∀ es vs, walk σ fn.body = .ret es vs → ∀ a, Ev.atom a ∈ es → KeccakExact rd σ a) :
    KeccakExactAt coreProgram rd f σ := by
  intro a ha
  unfold Tree.events at ha
  simp only [Tree.name, Tree.val, hfind] at ha
  cases hw : walk σ fn.body with
  | ret es vs => rw [hw] at ha; exact H es vs hw a ha
  | fall _ => rw [hw] at ha; cases ha
  | stuck => rw [hw] at ha; cases ha

/-- A walk returning, at `C` and `kret` that ask nothing, holds as a block. -/
theorem holdsList_of_ret {ss : List Stmt} {es : List Ev} {vs : List V} (hw : walk σ ss = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rdm σ) (next : Prop) :
    Stmt.HoldsList (fun _ _ _ => True) rdm σ ss next fun _ => True :=
  holdsList_of_walk ss (by rw [hw]; exact ⟨fun e he => ⟨hes e he, fun _ _ _ _ => trivial⟩, trivial⟩)

end
end LeanVM.Guest.B1.Sig
