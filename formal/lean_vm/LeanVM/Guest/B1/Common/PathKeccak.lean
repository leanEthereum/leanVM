/-
  LeanVM.Guest.B1.Common.PathKeccak

  The atoms on a node's path, from checks of its body, and a fresh pair hash's `KECCAK`, exact.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKeccakSteps
public import LeanVM.Guest.B1.Common.HashPair
public import LeanVM.Guest.Ref.Keccak
import LeanVM.Guest.Memory.SelArm

/-!
# Paths and pair hashes

* `walk_atomsAll`: every atom on a path satisfies `p` when every atom of the body does (`Stmt.atomsAll`). With
  `p a = !a.isKeccak || atomEqb a k`, the only `KECCAK` on any path is `k`.
* `leadAtoms ss`: the atoms of the leading run of atoms and calls of a block; on a path that does not get stuck,
  each of them is an event (`leadAtoms_mem`).
* `keccakExact_hash2`: `keccak(l, r, out)` on two-cell runs (`Ref.hash2Msgs`, a fresh block writing two cells)
  is exact when its written cells are the pair's digest (`HashesPair`).
* `keccakExactAt_pair`: a function whose only `KECCAK` is such a pair hash, its padding constants in the leading
  run of its body (`pairBodyOk`, decided by the kernel), is exact at a node whose path holds and whose pair hash
  writes the digest.
* `iteKeccak_path`: a body whose `KECCAK`s are all in the zero branch of its first top-level `ite`
  (`iteKeccakOk`): a `KECCAK` on a path is the branch's, taken, and the atoms of the branch's leading run hold.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

variable {σ : Val}

/-! ## Atoms on a path -/

/-- **Every atom on a path satisfies `p`** when every atom of the block does. -/
theorem walk_atomsAll {p : Atom → Bool} {ss : List Stmt} (h : Stmt.atomsAll p ss = true) :
    ∀ a, Ev.atom a ∈ (walk σ ss).evs → p a = true := by
  have h' : Stmt.atomsAll (fun a => !(fun a => !p a) a) ss = true := by simpa using h
  have hp := walk_partnered (σ := σ) (q := fun _ _ => false) ss (blockNextOk_of_atomsAll (p := fun a => !p a) ss h')
  intro a ha
  cases hpa : p a
  · obtain ⟨_, _, hq⟩ := hp a ha (by simp [hpa])
    exact absurd hq Bool.false_ne_true
  · rfl

/-- The atoms of a block's leading run of atoms and calls. -/
def leadAtoms : List Stmt → List Atom
  | .atom a :: ss => a :: leadAtoms ss
  | .call .. :: ss => leadAtoms ss
  | .callIf .. :: ss => leadAtoms ss
  | _ => []

private theorem pre_evs (es : List Ev) : ∀ {o : Out}, o ≠ .stuck → (o.pre es).evs = es ++ o.evs
  | .fall _, _ => rfl
  | .ret _ _, _ => rfl
  | .stuck, h => absurd rfl h

/-- **The leading run's atoms are on the path** when it does not get stuck. -/
theorem leadAtoms_mem : ∀ {ss : List Stmt}, walk σ ss ≠ .stuck → ∀ a ∈ leadAtoms ss, Ev.atom a ∈ (walk σ ss).evs
  | [], _ => fun _ h => (List.not_mem_nil h).elim
  | .atom b :: ss, hs => by
    have hs' : walk σ ss ≠ .stuck := fun h => hs (by rw [walk, walk1, h]; rfl)
    intro a ha
    rw [walk, walk1, show (Out.fall [Ev.atom b]).seq (walk σ ss) = (walk σ ss).pre [Ev.atom b] from rfl,
      pre_evs _ hs']
    rcases List.mem_cons.mp ha with rfl | ha
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (leadAtoms_mem hs' a ha)
  | .call f args rets :: ss, hs => by
    have hs' : walk σ ss ≠ .stuck := fun h => hs (by rw [walk, walk1, h]; rfl)
    intro a ha
    rw [walk, walk1, show (Out.fall [Ev.call f args rets]).seq (walk σ ss) =
      (walk σ ss).pre [Ev.call f args rets] from rfl, pre_evs _ hs']
    exact List.mem_append_right _ (leadAtoms_mem hs' a ha)
  | .callIf c f args :: ss, hs => by
    have hs' : walk σ ss ≠ .stuck := fun h => hs (by rw [walk, walk1, h]; rfl)
    intro a ha
    rw [walk, walk1]
    rw [show (Out.fall [Ev.inK c, if σ c = 0 then Ev.skip f args else Ev.call f args []]).seq (walk σ ss) =
      (walk σ ss).pre [Ev.inK c, if σ c = 0 then Ev.skip f args else Ev.call f args []] from rfl, pre_evs _ hs']
    exact List.mem_append_right _ (leadAtoms_mem hs' a ha)
  | .ite .. :: _, _ | .match_ .. :: _, _ | .dispatch .. :: _, _ | .ret _ :: _, _ =>
    fun _ h => (List.not_mem_nil h).elim

/-- An atom of the leading run, on a path that returns, holds. -/
theorem lead_holds {ss : List Stmt} {es : List Ev} {vs : List V} {rd : Reader} (hw : walk σ ss = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ) {a : Atom} (ha : (leadAtoms ss).any (atomEqb · a) = true) : a.Holds rd σ := by
  obtain ⟨b, hb, he⟩ := List.any_eq_true.mp ha
  rw [← atomEqb_sound he]
  have hm := leadAtoms_mem (σ := σ) (by rw [hw]; simp) b hb
  rw [hw] at hm
  exact hes _ hm

/-- **Atoms of the leading run hold**, a list of them checked at once. -/
theorem leadAll_holds {ss : List Stmt} {es : List Ev} {vs : List V} {rd : Reader} (hw : walk σ ss = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ) {A : List Atom} (h : A.all (fun a => (leadAtoms ss).any (atomEqb · a)) = true) :
    ∀ a ∈ A, a.Holds rd σ :=
  fun _ ha => lead_holds hw hes (List.all_eq_true.mp h _ ha)

/-- **A body whose `KECCAK`s are among `ks`**, in nested blocks too. -/
def keccaksIn (ks : List Atom) (ss : List Stmt) : Bool :=
  Stmt.atomsAll (fun a => !a.isKeccak || ks.any (atomEqb a ·)) ss

/-- A `KECCAK` on the path of a body whose `KECCAK`s are among `ks` is one of them. -/
theorem mem_of_keccaksIn {ks : List Atom} {ss : List Stmt} (h : keccaksIn ks ss = true) {a : Atom}
    (ha : Ev.atom a ∈ (walk σ ss).evs) (hk : a.isKeccak = true) : a ∈ ks := by
  have := walk_atomsAll h a ha
  simp only [hk, Bool.not_true, Bool.false_or] at this
  obtain ⟨b, hb, he⟩ := List.any_eq_true.mp this
  rw [atomEqb_sound he]
  exact hb

/-! ## A fresh pair hash -/

/-- **A fresh pair hash is exact**: over the message words of two two-cell digests and their padding, a fresh block
writing the pair's digest in its two cells. -/
theorem keccakExact_hash2 {rd : Reader} {msgs : List V} {tok : V} {outs : List V} {l0 l1 r0 r1 : E}
    (hm : msgs.map σ = Ref.hash2Msgs l0 l1 r0 r1)
    (ho : HashesPair l0 l1 r0 r1 ((outs.map σ).getD 0 0) ((outs.map σ).getD 1 0)) :
    KeccakExact rd σ (.keccak msgs tok outs 0 (.ofBits { w0 := true, w1 := true })) := by
  have hcells : withImmediate (cells9 (Ref.hash2Msgs l0 l1 r0 r1)) (K.ofBits 0) =
      blockMsg (padCells [l0, l1, r0, r1] 64) := by
    rw [withImmediate_zero, Ref.padCells_pair]; rfl
  have hO : plainOut (.ofBits { w0 := true, w1 := true }) (cells9 (msgs.map σ)) 0 zeroState =
      absorbBlock zeroState (blockBytes false (padCells [l0, l1, r0, r1] 64)) := by
    have hc : (KeccakFlags.ofBits { w0 := true, w1 := true }).cont = false := by decide
    have hodd : (KeccakFlags.ofBits { w0 := true, w1 := true }).odd = false := by decide
    rw [plainOut, hc, hodd, ite_eq_right Bool.false_ne_true, hm, hcells]
    exact keccak_fresh _ _
  have hb := one_block (cells := [l0, l1, r0, r1]) (len := 64) (by simp) (by decide)
    (getD_cellsBytes_of_le (by simp)) hO
  rw [List.take_of_length_le (by simp)] at hb
  rw [HashesPair, ← hb.2, digestHalves_digestOf, Prod.mk.injEq] at ho
  refine keccakExact_plain (by decide) (by decide) (fun h => absurd h (by decide)) (fun _ => rfl) (fun _ => ?_)
    (fun _ => ?_) (fun h => absurd h (by decide))
  · exact ho.1
  · have ht : (KeccakFlags.ofBits { w0 := true, w1 := true }).trunc = false := by decide
    rw [ht, secondOutputCell, ite_eq_right Bool.false_ne_true]
    exact ho.2

/-- A fresh pair hash atom: the message values `l0 l1 r0 r1`, the padding constants' values `c1, cz, cz', c8`, the
two written values `o0 o1`. -/
def pairAtom (l0 l1 r0 r1 c1 cz cz' c8 tok o0 o1 : V) : Atom :=
  .keccak [l0, l1, r0, r1, c1, cz, cz, cz', c8] tok [o0, o1] 0 (.ofBits { w0 := true, w1 := true })

/-- The padding constants of a pair hash. -/
def padConsts (c1 cz cz' c8 : V) : List Atom :=
  [.const c1 (word 1 0), .const cz (word 0 0), .const cz' (word 0 0), .const c8 (word 9223372036854775808 0)]

/-- **A body whose only `KECCAK` is the atom `k`**, in nested blocks too. -/
def onlyKeccak (k : Atom) (ss : List Stmt) : Bool := Stmt.atomsAll (fun a => !a.isKeccak || atomEqb a k) ss

/-- A `KECCAK` atom on the path of a body whose only `KECCAK` is `k` is `k`. -/
theorem eq_of_onlyKeccak {k a : Atom} {ss : List Stmt} (h : onlyKeccak k ss = true)
    (ha : Ev.atom a ∈ (walk σ ss).evs) (hk : a.isKeccak = true) : a = k := by
  have := walk_atomsAll h a ha
  simp only [hk, Bool.not_true, Bool.false_or] at this
  exact atomEqb_sound this

/-- **A pair-hash body**: its only `KECCAK` is the pair hash, its padding constants in its leading run. -/
def pairBodyOk (ss : List Stmt) (l0 l1 r0 r1 c1 cz cz' c8 tok o0 o1 : V) : Bool :=
  onlyKeccak (pairAtom l0 l1 r0 r1 c1 cz cz' c8 tok o0 o1) ss &&
    (padConsts c1 cz cz' c8).all fun c => (leadAtoms ss).any (atomEqb · c)

/-- The pair hash's message words, from its padding constants. -/
theorem pair_msgs {rd : Reader} {l0 l1 r0 r1 c1 cz cz' c8 : V} (h : ∀ c ∈ padConsts c1 cz cz' c8, c.Holds rd σ) :
    [l0, l1, r0, r1, c1, cz, cz, cz', c8].map σ = Ref.hash2Msgs (σ l0) (σ l1) (σ r0) (σ r1) := by
  simp only [padConsts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, hz, hz', h8⟩ := h
  simp only [Atom.Holds] at h1 hz hz' h8
  simp only [List.map_cons, List.map_nil, Ref.hash2Msgs, h1, hz, hz', h8]
  rfl

/-- The events of a node of `f`, `f` found. -/
theorem events_node {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) : (Memory.Tree.node f σ [] []).events coreProgram = es := by
  simp only [Memory.Tree.events, Memory.Tree.name, Memory.Tree.val, hf, hw]

/-- **A pair-hash function is exact** at a node whose path holds on a reader of the memory, its pair hash writing
the digest of its four message words. -/
theorem keccakExactAt_pair {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {l0 l1 r0 r1 c1 cz cz' c8 tok o0 o1 : V} (hok : pairBodyOk fn.body l0 l1 r0 r1 c1 cz cz' c8 tok o0 o1 = true)
    {rdm rd : Reader} {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rdm σ) (hout : HashesPair (σ l0) (σ l1) (σ r0) (σ r1) (σ o0) (σ o1)) :
    KeccakExactAt coreProgram rd f σ := by
  simp only [pairBodyOk, Bool.and_eq_true, List.all_eq_true] at hok
  unfold KeccakExactAt
  intro a ha
  rw [events_node hf hw] at ha
  cases hk : a.isKeccak
  · exact keccakExact_of_not hk
  have hm : Ev.atom a ∈ (walk σ fn.body).evs := by rw [hw]; exact ha
  rw [eq_of_onlyKeccak hok.1 hm hk, pairAtom]
  exact keccakExact_hash2 (pair_msgs fun c hc => lead_holds hw hes (hok.2 c hc)) hout

/-! ## A `KECCAK` in a branch -/

/-- A block without a `KECCAK`, in nested blocks too. -/
def noKeccak (ss : List Stmt) : Bool := Stmt.atomsAll (fun a => !a.isKeccak) ss

theorem noKeccak_evs {ss : List Stmt} (h : noKeccak ss = true) {a : Atom} (ha : Ev.atom a ∈ (walk σ ss).evs) :
    a.isKeccak = false := by
  simpa using walk_atomsAll h a ha

/-- The first top-level `ite` of a block: the statements before it, its condition, its branches, the rest. -/
def firstIte : List Stmt → Option (List Stmt × V × List Stmt × List Stmt × List Stmt)
  | [] => none
  | s :: rest => match s with
    | .ite c z n => some ([], c, z, n, rest)
    | _ => (firstIte rest).map fun q => (s :: q.1, q.2)

theorem firstIte_eq : ∀ {ss p : List Stmt} {c : V} {z n r : List Stmt}, firstIte ss = some (p, c, z, n, r) →
    ss = p ++ .ite c z n :: r
  | [], _, _, _, _, _, h => by simp [firstIte] at h
  | s :: rest, p, c, z, n, r, h => by
    have hmap : ∀ {q : List Stmt × V × List Stmt × List Stmt × List Stmt},
        (firstIte rest).map (fun q => (s :: q.1, q.2)) = some q → s :: rest = q.1 ++ .ite q.2.1 q.2.2.1 q.2.2.2.1 :: q.2.2.2.2 := by
      intro q hq
      obtain ⟨⟨p', c', z', n', r'⟩, h', rfl⟩ := Option.map_eq_some_iff.mp hq
      rw [firstIte_eq h']
      rfl
    cases s
    case ite c' z' n' =>
      simp only [firstIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl
    all_goals exact hmap h

/-- Events of a sequence that returns: those of its first part. -/
private theorem seq_ret {o k : Out} {es : List Ev} {vs : List V} (h : o.seq k = .ret es vs) :
    o = .ret es vs ∨ ∃ e1 e2, o = .fall e1 ∧ k = .ret e2 vs ∧ es = e1 ++ e2 := by
  cases o with
  | ret => exact Or.inl h
  | stuck => cases h
  | fall e1 =>
    cases k with
    | ret e2 vs' =>
      simp only [Out.seq, Out.pre, Out.ret.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨e1, e2, rfl, rfl, rfl⟩
    | fall _ => cases h
    | stuck => cases h

private theorem pre_eq_ret {o : Out} {es0 es : List Ev} {vs : List V} (h : o.pre es0 = .ret es vs) :
    ∃ e, o = .ret e vs ∧ es = es0 ++ e := by
  cases o with
  | ret e vs' =>
    simp only [Out.pre, Out.ret.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨e, rfl, rfl⟩
  | fall _ => cases h
  | stuck => cases h

private theorem pre_eq_fall {o : Out} {es0 es : List Ev} (h : o.pre es0 = .fall es) :
    ∃ e, o = .fall e ∧ es = es0 ++ e := by
  cases o with
  | fall e =>
    simp only [Out.pre, Out.fall.injEq] at h
    exact ⟨e, rfl, h.symm⟩
  | ret _ _ => cases h
  | stuck => cases h

/-- **A `KECCAK` on a path of a body whose `KECCAK`s are all in the zero branch of its first `ite`** is in that
branch's events, the branch taken and its path not stuck, its events on the body's path. -/
theorem branch_of_keccak {ss p : List Stmt} {c : V} {z n r : List Stmt}
    (hs : firstIte ss = some (p, c, z, n, r)) (hp : noKeccak p = true) (hn : noKeccak n = true)
    (hr : noKeccak r = true) {es : List Ev} {vs : List V} (hw : walk σ ss = .ret es vs) {a : Atom}
    (ha : Ev.atom a ∈ es) (hk : a.isKeccak = true) :
    σ c = 0 ∧ walk σ z ≠ .stuck ∧ Ev.atom a ∈ (walk σ z).evs ∧ ∀ e ∈ (walk σ z).evs, e ∈ es := by
  rw [firstIte_eq hs, Memory.walk_append] at hw
  rcases seq_ret hw with hA | ⟨e1, e2, hA, hB, rfl⟩
  · have := noKeccak_evs (σ := σ) hp (by rw [hA]; exact ha)
    rw [hk] at this; cases this
  rcases List.mem_append.mp ha with ha | ha
  · have := noKeccak_evs (σ := σ) hp (by rw [hA]; exact ha)
    rw [hk] at this; cases this
  -- the `ite`, then the rest
  have hB' : (walk1 σ (.ite c z n)).seq (walk σ r) = .ret e2 vs := hB
  rw [walk1] at hB'
  rcases seq_ret hB' with hI | ⟨e4, e5, hI, hR, rfl⟩
  · obtain ⟨e3, hb, rfl⟩ := pre_eq_ret hI
    rcases List.mem_cons.mp ha with ha | ha
    · cases ha
    by_cases h0 : σ c = 0
    · rw [ite_eq_left h0] at hb
      refine ⟨h0, by rw [hb]; simp, by rw [hb]; exact ha, fun e he => ?_⟩
      rw [hb] at he
      exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
    · rw [ite_eq_right h0] at hb
      have := noKeccak_evs (σ := σ) hn (by rw [hb]; exact ha)
      rw [hk] at this; cases this
  · obtain ⟨e3, hb, rfl⟩ := pre_eq_fall hI
    rcases List.mem_append.mp ha with ha | ha
    · rw [List.singleton_append] at ha
      rcases List.mem_cons.mp ha with ha | ha
      · cases ha
      by_cases h0 : σ c = 0
      · rw [ite_eq_left h0] at hb
        refine ⟨h0, by rw [hb]; simp, by rw [hb]; exact ha, fun e he => ?_⟩
        rw [hb] at he
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ he))
      · rw [ite_eq_right h0] at hb
        have := noKeccak_evs (σ := σ) hn (by rw [hb]; exact ha)
        rw [hk] at this; cases this
    · have := noKeccak_evs (σ := σ) hr (by rw [hR]; exact ha)
      rw [hk] at this; cases this

/-- **A body whose `KECCAK`s are all `k`, in the zero branch on `c` of its first `ite`**, the atoms `cs` in that
branch's leading run. -/
def iteKeccakOk (ss : List Stmt) (c : V) (k : Atom) (cs : List Atom) : Bool :=
  match firstIte ss with
  | some (p, c', z, n, r) => vEqb c' c && noKeccak p && noKeccak n && noKeccak r && onlyKeccak k z &&
      cs.all fun b => (leadAtoms z).any (atomEqb · b)
  | none => false

/-- **A `KECCAK` on a path of a body passing `iteKeccakOk`** is `k`, the branch taken, the atoms `cs` holding. -/
theorem iteKeccak_path {ss : List Stmt} {c : V} {k : Atom} {cs : List Atom} (hok : iteKeccakOk ss c k cs = true)
    {rd : Reader} {es : List Ev} {vs : List V} (hw : walk σ ss = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ)
    {a : Atom} (ha : Ev.atom a ∈ es) (hk : a.isKeccak = true) :
    a = k ∧ σ c = 0 ∧ ∀ b ∈ cs, b.Holds rd σ := by
  unfold iteKeccakOk at hok
  split at hok
  · rename_i p c' z n r hs
    simp only [Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨hc, hp⟩, hn⟩, hr⟩, hz⟩, hcs⟩ := hok
    obtain rfl := vEqb_iff.mp hc
    obtain ⟨h0, hst, haz, hsub⟩ := branch_of_keccak hs hp hn hr hw ha hk
    refine ⟨eq_of_onlyKeccak hz haz hk, h0, fun b hb => ?_⟩
    obtain ⟨b', hb', he⟩ := List.any_eq_true.mp (hcs b hb)
    rw [← atomEqb_sound he]
    exact hes _ (hsub _ (leadAtoms_mem hst b' hb'))
  · cases hok

end
end LeanVM.Guest.B1
