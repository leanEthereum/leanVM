/-
  LeanVM.Guest.B1.Fs.PermChainKeccak

  A node whose `KECCAK` atoms are `fs_perm`'s, in chains each continuing the one before, is exact when each chain
  starts at a token naming a state and each permutation writes its carried sponge's cells and token.
-/

module

public import LeanVM.Guest.B1.Fs.PermKeccak
public import LeanVM.Guest.Bridge.PairDefs
import LeanVM.Guest.Bridge.Pair

/-!
# Chains of permutations

A Fiat-Shamir transcript of the guest is a run of `fs_perm` atoms (`permA`, flags `fsFlags`), each continuing the
token the one before writes. `PermSpec` names one: its scalars (`cells`: the value, its tag cell, its tag, as
`fs_pack` sets them), its zero cells, the token it continues and the three values it writes. On the carried
sponge `⟨S, p.pend σ⟩` of the state `S` its token names and the scalars it takes, its output is that sponge's
permutation (`PermSpec.out`, `Fs.perm`).

* `ChainOut rd σ S ps`: from `S`, each permutation of the chain `ps` writes its output's challenge cell, its
  second cell (`powCell`) and a token naming it, and the next continues that output.
* `ChainsOut rd σ S cs`: the first token of chain `k` names `S k`, and the chain writes its sponges'.
* `ChainsOk body ext other cs need`: the kernel's check that the chains are linked (`Linked`), well formed
  (`PermSpec.wf`), that every `KECCAK` atom of the body, nested ones too, is one of theirs or of `other`, and that
  their tag and zero cells are constants of `need`, a sublist of the body's spine (`Bridge.spine`), or constants of
  `ext` (a caller's waiting scalar's tag) or copies of those.

`keccakExactAt_chains`: a node of a function whose body passes `ChainsOk`, its path holding on a reader of the
memory, the atoms of `ext` holding, the atoms of `other` on its path exact, its chains writing their sponges'
(`ChainsOut`), is exact. A function's lemma is this theorem at its chains.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Guest.EndExec

@[expose] public section

/-- **One `fs_perm` atom**: its scalars (the value, its tag cell and its tag), its zero cells, the token it
continues, and its challenge cell, second cell and next token. -/
structure PermSpec where
  cells : List (V × V × ℕ)
  zs : List V
  tok : V
  c : V
  d : V
  t' : V
  deriving DecidableEq

namespace PermSpec

/-- Its nine message values: each scalar and its tag cell, then the zero cells. -/
def msgs (p : PermSpec) : List V := p.cells.flatMap (fun q => [q.1, q.2.1]) ++ p.zs

/-- Its atom. -/
def atom (p : PermSpec) : Atom := .keccak p.msgs p.tok [p.c, p.d, p.t'] 0 fsFlags

/-- The constants its tag cells and zero cells hold. -/
def consts (p : PermSpec) : List Atom :=
  p.cells.map (fun q => .const q.2.1 (word 0 q.2.2)) ++ p.zs.map (fun z => .const z (word 0 0))

/-- At most four scalars, the zero cells filling the nine. -/
def wf (p : PermSpec) : Bool := Nat.ble p.cells.length 4 && p.zs.length == 9 - 2 * p.cells.length

/-- The scalars it takes, with their tags, on a node's values. -/
def pend (σ : Val) (p : PermSpec) : List (E × ℕ) := p.cells.map fun q => (σ q.1, q.2.2)

/-- **Its output** from the state `S`: the permutation of the carried sponge of `S` and its scalars. -/
def out (σ : Val) (p : PermSpec) (S : KeccakState) : KeccakState := (⟨S, p.pend σ⟩ : Fs).perm

end PermSpec

/-- **A chain's permutations write their carried sponges'**: from the state `S`, each writes its output's challenge
cell, its second cell and a token naming its output, which the next continues. -/
def ChainOut (rd : Reader) (σ : Val) : KeccakState → List PermSpec → Prop
  | _, [] => True
  | S, p :: ps => σ p.c = challengeOf (p.out σ S) ∧ σ p.d = powCell (p.out σ S) ∧
      rd.TokenOf (σ p.t') (p.out σ S) ∧ ChainOut rd σ (p.out σ S) ps

/-- Each atom of a chain continues the token the one before writes. -/
def Linked : List PermSpec → Bool
  | p :: q :: ps => q.tok == p.t' && Linked (q :: ps)
  | _ => true

/-- **A node's chains write their sponges'**: chain `k` starts at a token naming `S k` and writes its sponges'
(`ChainOut`). -/
def ChainsOut (rd : Reader) (σ : Val) (S : ℕ → KeccakState) (cs : List (List PermSpec)) : Prop :=
  ∀ k (h : k < cs.length), (∀ p ∈ cs[k].head?, rd.TokenOf (σ p.tok) (S k)) ∧ ChainOut rd σ (S k) cs[k]

/-- A `KECCAK` atom outside the list `L`. -/
def keccakOut (L : List Atom) (a : Atom) : Bool := a.isKeccak && !L.contains a

/-- A constant's value index plus one, `0` for any other atom: a number the kernel compares before the atoms. -/
def constKey : Atom → ℕ
  | .const v _ => v.idx + 1
  | _ => 0

/-- `L.contains a`, the keys compared first. -/
def containsK (L : List Atom) (a : Atom) : Bool := L.any fun b => Nat.beq (constKey b) (constKey a) && b == a

theorem mem_of_containsK {L : List Atom} {a : Atom} (h : containsK L a = true) : a ∈ L := by
  simp only [containsK, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨b, hb, -, rfl⟩ := h
  exact hb

/-- A constant or a copy. -/
def isConstCopy : Atom → Bool
  | .const .. | .copy .. => true
  | _ => false

/-- A constant the spine `sp` sets, one of `ext`, or a copy on `sp` of one of `ext`. -/
def constOk (sp ext : List Atom) (a : Atom) : Bool :=
  sp.contains a || ext.contains a ||
    match a with
    | .const v e => sp.any fun b => match b with
      | .copy v' w => v' == v && ext.contains (.const w e)
      | _ => false
    | _ => false

/-- **The kernel's check of a body's chains**: linked, well formed, every `KECCAK` atom of the body one of theirs
or of `other`, their tag and zero cells among `need` (constants of the spine, in its order) or passing `constOk`. -/
noncomputable def ChainsOk (body : List Stmt) (ext other : List Atom) (cs : List (List PermSpec))
    (need : List Atom) : Bool :=
  cs.all Linked && cs.flatten.all PermSpec.wf &&
    Stmt.atomsAll (fun a => !keccakOut (other ++ cs.flatten.map PermSpec.atom) a) body &&
    need.isSublist ((Bridge.spine body).filter isConstCopy) &&
    (cs.flatten.all fun p => p.consts.all fun a =>
      containsK need a || constOk ((Bridge.spine body).filter isConstCopy) ext a)

variable {rdm rd : Reader} {σ : Val}

/-- The message words of a well-formed permutation whose tag and zero cells hold their constants are its
scalars'. -/
theorem PermSpec.msgs_eq {p : PermSpec} (hwf : p.wf = true) (hc : ∀ a ∈ p.consts, a.Holds rdm σ) :
    p.msgs.map σ = permMsgs (p.pend σ) := by
  simp only [PermSpec.wf, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hwf
  have hlen : (p.pend σ).length ≤ 4 := by simpa [PermSpec.pend] using hwf.1
  rw [← tagMsgs_eq _ hlen, tagMsgs, PermSpec.msgs, List.map_append, List.map_flatMap, PermSpec.pend,
    List.flatMap_map, List.length_map, ← hwf.2]
  congr 1
  · refine List.flatMap_congr fun q hq => ?_
    have h := hc _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun q => Atom.const q.2.1 (word 0 q.2.2)) hq))
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, true_and]
    exact h
  · refine List.eq_replicate_iff.mpr ⟨List.length_map _, fun b hb => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
    exact hc _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun z => Atom.const z (word 0 0)) hz))

/-- **A permutation of the carried sponge is exact**: its token naming `S`, it writes its output's cells and a
token naming it. -/
theorem PermSpec.keccakExact {p : PermSpec} {S : KeccakState} (hwf : p.wf = true)
    (hc : ∀ a ∈ p.consts, a.Holds rdm σ) (ht : rd.TokenOf (σ p.tok) S) (h0 : σ p.c = challengeOf (p.out σ S))
    (h1 : σ p.d = powCell (p.out σ S)) (h2 : rd.TokenOf (σ p.t') (p.out σ S)) : KeccakExact rd σ p.atom := by
  have hlen : (p.pend σ).length ≤ 4 := by
    simp only [PermSpec.wf, Bool.and_eq_true, Nat.ble_eq] at hwf
    simpa [PermSpec.pend] using hwf.1
  exact keccakExact_perm (s := ⟨S, p.pend σ⟩) hlen (PermSpec.msgs_eq hwf hc) ht h0 h1 h2

/-- **A chain is exact**: linked, its first token naming `S`, each permutation well formed with its constants
holding, its permutations writing their sponges'. -/
theorem chain_keccakExact : ∀ {S : KeccakState} {ps : List PermSpec}, Linked ps = true →
    (∀ p ∈ ps, p.wf = true ∧ ∀ a ∈ p.consts, a.Holds rdm σ) → (∀ p ∈ ps.head?, rd.TokenOf (σ p.tok) S) →
    ChainOut rd σ S ps → ∀ p ∈ ps, KeccakExact rd σ p.atom
  | _, [], _, _, _, _, _, h => absurd h List.not_mem_nil
  | S, p :: ps, hl, hw, ht, ho, q, hq => by
    obtain ⟨h0, h1, h2, ho'⟩ := ho
    have hp := hw p List.mem_cons_self
    rcases List.mem_cons.mp hq with rfl | hq
    · exact PermSpec.keccakExact hp.1 hp.2 (ht _ rfl) h0 h1 h2
    · refine chain_keccakExact (S := p.out σ S) ?_ (fun r hr => hw r (List.mem_cons_of_mem _ hr)) ?_ ho' q hq
      · cases ps with
        | nil => rfl
        | cons r rs => exact (Bool.and_eq_true _ _ ▸ hl).2
      · intro r hr
        cases ps with
        | nil => simp at hr
        | cons r' rs =>
          obtain rfl : r' = r := by simpa using hr
          have he : r'.tok = p.t' := by
            have := (Bool.and_eq_true _ _ ▸ hl).1
            simpa using this
          rw [he]
          exact h2

/-- Every `KECCAK` atom on a path of a body is one of `L`, when every one of the body is. -/
theorem walk_keccak_mem {body : List Stmt} {L : List Atom}
    (hb : Stmt.atomsAll (fun a => !keccakOut L a) body = true) {es : List Ev} {vs : List V}
    (hw : walk σ body = .ret es vs) : ∀ a, Ev.atom a ∈ es → a.isKeccak = true → a ∈ L := by
  have hp := walk_partnered (σ := σ) (q := fun _ _ => false) body (blockNextOk_of_atomsAll _ hb)
  rw [hw] at hp
  simp only [Out.evs] at hp
  intro a ha hk
  by_contra hn
  have hko : keccakOut L a = true := by simp [keccakOut, hk, hn]
  obtain ⟨_, _, hq⟩ := hp a ha hko
  exact absurd hq Bool.false_ne_true

/-- An atom `constOk` passes holds, when the spine's atoms and those of `ext` do. -/
theorem constOk_holds {sp ext : List Atom} (hsp : ∀ b ∈ sp, b.Holds rdm σ) (hext : ∀ b ∈ ext, b.Holds rdm σ) :
    ∀ {a : Atom}, constOk sp ext a = true → a.Holds rdm σ
  | a, h => by
    simp only [constOk, Bool.or_eq_true, List.contains_iff_mem] at h
    rcases h with (h | h) | h
    · exact hsp a h
    · exact hext a h
    · cases a with
      | const v e =>
        simp only [List.any_eq_true] at h
        obtain ⟨b, hb, hc⟩ := h
        cases b with
        | copy v' w =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
          obtain ⟨rfl, hw⟩ := hc
          have h1 : σ v' = σ w := hsp _ hb
          have h2 : σ w = e := hext _ hw
          show σ v' = e
          rw [h1, h2]
        | _ => simp at hc
      | _ => simp at h

/-- **A node whose `KECCAK` atoms are chains of permutations is exact**: its body passing `ChainsOk`, its path
holding on a reader `rdm` of the memory, the atoms of `ext` holding there, each atom of `other` on its path exact,
its chains writing their sponges' on the table of `rd`. -/
theorem keccakExactAt_chains {f : FnId} {fn : Fn} {es : List Ev} {vs : List V}
    (hf : coreProgram.find? f = some fn) (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {ext other : List Atom} {cs : List (List PermSpec)} {need : List Atom}
    (hok : ChainsOk fn.body ext other cs need = true)
    (hext : ∀ a ∈ ext, a.Holds rdm σ) (hother : ∀ a ∈ other, Ev.atom a ∈ es → KeccakExact rd σ a)
    {S : ℕ → KeccakState} (hS : ChainsOut rd σ S cs) : KeccakExactAt coreProgram rd f σ := by
  simp only [ChainsOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hlink, hwf⟩, hb⟩, hneed⟩, hcs⟩ := hok
  have hsp : ∀ b ∈ (Bridge.spine fn.body).filter isConstCopy, b.Holds rdm σ := fun b hb =>
    hes (.atom b) (Bridge.spine_on_path fn.body hw b (List.mem_filter.mp hb).1)
  have hcon : ∀ p ∈ cs.flatten, ∀ a ∈ p.consts, a.Holds rdm σ := fun p hp a ha => by
    rcases Bool.or_eq_true_iff.mp (hcs p hp a ha) with h | h
    · exact hsp a ((List.isSublist_iff_sublist.mp hneed).subset (mem_of_containsK h))
    · exact constOk_holds hsp hext h
  intro a ha
  rw [events_node hf hw] at ha
  cases hk : a.isKeccak
  · exact keccakExact_of_not hk
  rcases List.mem_append.mp (walk_keccak_mem hb hw a ha hk) with ho | hm
  · exact hother a ho ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨c, hc, hpc⟩ := List.mem_flatten.mp hp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  exact chain_keccakExact (hlink _ hc)
    (fun r hr => ⟨hwf r (List.mem_flatten.mpr ⟨_, hc, hr⟩), hcon r (List.mem_flatten.mpr ⟨_, hc, hr⟩)⟩)
    (hS k hk).1 (hS k hk).2 p hpc


/-! ## Chains in a branch's arm -/

/-- **The path runs an arm**: at position `i` of a body stands `s`, which acts as `s'` unless `Q` and as `arm`
after a branch event when `Q`; an atom `a` that occurs nowhere in the body with `s'` in place of `s` and is on a
returning path makes `Q` hold and puts the arm's spine on the path. -/
theorem arm_on_path {body : List Stmt} {i : ℕ} {s s' : Stmt} {arm : List Stmt} {c : V} {Q : Prop}
    (hi : body[i]? = some s) (hsame : ¬Q → walk1 σ s = walk1 σ s')
    (harm : Q → walk1 σ s = (walk σ arm).pre [.inK c]) {a : Atom}
    (hno : Stmt.atomsAll (fun b => !(b == a)) (body.set i s') = true) {es : List Ev} {vs : List V}
    (hw : walk σ body = .ret es vs) (ha : Ev.atom a ∈ es) : Q ∧ ∀ b ∈ Bridge.spine arm, Ev.atom b ∈ es := by
  obtain ⟨pre, post, hb, hb'⟩ : ∃ pre post, body = pre ++ s :: post ∧ body.set i s' = pre ++ s' :: post := by
    obtain ⟨hlt, hs⟩ := List.getElem?_eq_some_iff.mp hi
    refine ⟨body.take i, body.drop (i + 1), ?_, ?_⟩
    · conv_lhs => rw [← List.take_append_drop i body, List.drop_eq_getElem_cons hlt, hs]
    · simp only [List.set_eq_take_append_cons_drop, hlt, ↓reduceIte]
  have hnot : walk σ (body.set i s') ≠ .ret es vs := fun h => by
    have hp := walk_partnered (σ := σ) (p := fun b => b == a) (q := fun _ _ => false) _
      (blockNextOk_of_atomsAll _ hno)
    rw [h] at hp
    obtain ⟨_, _, hq⟩ := hp a ha (beq_self_eq_true a)
    exact absurd hq Bool.false_ne_true
  have hQ : Q := by
    by_contra hq
    apply hnot
    rw [hb', ← hw, hb, Bridge.walk_append, Bridge.walk_append, walk, walk, hsame hq]
  refine ⟨hQ, ?_⟩
  rw [hb, Bridge.walk_append] at hw
  rcases Bridge.seq_eq_ret hw with ⟨e1, e2, h1, h2, rfl⟩ | h1
  · rw [walk, harm hQ, Bridge.out_seq_pre] at h2
    obtain ⟨e3, h3, rfl⟩ := Bridge.pre_eq_ret h2
    rcases Bridge.seq_eq_ret h3 with ⟨e4, e5, h4, h5, rfl⟩ | h4
    · intro b hb
      simp only [List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr (Or.inl (Bridge.spine_on_fall arm h4 b hb)))
    · intro b hb
      simp only [List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr (Bridge.spine_on_path arm h4 b hb))
  · exact absurd (by rw [hb', Bridge.walk_append, h1]; rfl) hnot

/-- **The kernel's check of an arm's chains**: linked, well formed, each atom nowhere in the body with `s'` at
position `i`, their tag and zero cells constants on the body's spine or the arm's, or of `ext`. -/
noncomputable def ArmOk (body : List Stmt) (i : ℕ) (s' : Stmt) (arm : List Stmt) (ext : List Atom)
    (cs : List (List PermSpec)) : Bool :=
  cs.all Linked && cs.flatten.all PermSpec.wf &&
    (cs.flatten.all fun p => Stmt.atomsAll (fun b => !(b == p.atom)) (body.set i s')) &&
    (cs.flatten.all fun p =>
      p.consts.all (constOk ((Bridge.spine body ++ Bridge.spine arm).filter isConstCopy) ext))

/-- **An arm's chains are exact**: at position `i` of a body stands `s`, acting as `s'` unless `Q` and as `arm`
when `Q`; the arm's chains passing `ArmOk`, the path holding on a reader `rdm` of the memory, the atoms of `ext`
holding there, the chains writing their sponges' when `Q`, each atom of theirs on the path is exact. -/
theorem arm_keccakExact {body : List Stmt} {i : ℕ} {s s' : Stmt} {arm : List Stmt} {c : V} {Q : Prop}
    (hi : body[i]? = some s) (hsame : ¬Q → walk1 σ s = walk1 σ s')
    (harm : Q → walk1 σ s = (walk σ arm).pre [.inK c]) {ext : List Atom} {cs : List (List PermSpec)}
    (hok : ArmOk body i s' arm ext cs = true) {es : List Ev} {vs : List V} (hw : walk σ body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rdm σ) (hext : ∀ a ∈ ext, a.Holds rdm σ) {S : ℕ → KeccakState}
    (hS : Q → ChainsOut rd σ S cs) : ∀ p ∈ cs.flatten, Ev.atom p.atom ∈ es → KeccakExact rd σ p.atom := by
  simp only [ArmOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨⟨hlink, hwf⟩, hno⟩, hcs⟩ := hok
  intro p hp ha
  obtain ⟨hQ, harmp⟩ := arm_on_path hi hsame harm (hno p hp) hw ha
  have hsp : ∀ b ∈ (Bridge.spine body ++ Bridge.spine arm).filter isConstCopy, b.Holds rdm σ := fun b hb => by
    rcases List.mem_append.mp (List.mem_filter.mp hb).1 with h | h
    · exact hes (.atom b) (Bridge.spine_on_path body hw b h)
    · exact hes (.atom b) (harmp b h)
  obtain ⟨c, hc, hpc⟩ := List.mem_flatten.mp hp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  exact chain_keccakExact (hlink _ hc)
    (fun r hr => ⟨hwf r (List.mem_flatten.mpr ⟨_, hc, hr⟩),
      fun a ha => constOk_holds hsp hext (hcs r (List.mem_flatten.mpr ⟨_, hc, hr⟩) a ha)⟩)
    ((hS hQ) k hk).1 ((hS hQ) k hk).2 p hpc

/-! ## Families -/

/-- A function with its permutation chains (`ChainsOk`), the constants its callers' waiting scalars hold (`ext`)
and the spine's constants its chains read (`need`). -/
structure ChainFn where
  f : FnId
  fn : Fn
  ext : List Atom
  cs : List (List PermSpec)
  need : List Atom

/-- **A node of a function of a family is exact**: the family's members found (`hfind`) and passing `ChainsOk`
(`hok`), the node's path holding on a reader `rdm` of the memory, the constants of `ext` holding, its chains
writing their sponges' on the table of `rd`. -/
theorem ChainFn.keccakExactAt {fam : List ChainFn} (hfind : ∀ q ∈ fam, coreProgram.find? q.f = some q.fn)
    (hok : fam.all (fun q => ChainsOk q.fn.body q.ext [] q.cs q.need) = true) {q : ChainFn} (hq : q ∈ fam)
    {es : List Ev} {vs : List V} (hw : walk σ q.fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hext : ∀ a ∈ q.ext, a.Holds rdm σ) {S : ℕ → KeccakState} (hS : ChainsOut rd σ S q.cs) :
    KeccakExactAt coreProgram rd q.f σ :=
  keccakExactAt_chains (hfind q hq) hw hes (List.all_eq_true.mp hok q hq) hext
    (fun _ h => absurd h List.not_mem_nil) hS

end
end LeanVM.Guest.B1
