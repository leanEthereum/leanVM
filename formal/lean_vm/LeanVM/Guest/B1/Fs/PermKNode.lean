/-
  LeanVM.Guest.B1.Fs.PermKNode

  `KNode` of a node whose `KECCAK`s are chains of Fiat-Shamir permutations, from its chains' data words and a
  decoration of their tokens.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpecTok
import LeanVM.Guest.Memory.Retemp
import LeanVM.Guest.Bridge.Pair

/-!
# Permutation chains at every re-choice of their tokens

A node lemma `keccakExactAt_chains` asks every chain's tokens named on the table. `KNode` names only the tokens of
the path, so `keccakExactAt_chainsSp` asks instead, of each permutation on the path, that its two tokens name their
states in a decoration `sp` (`ChainsSp`): a permutation off the path is never read.

`permKeep ext cs`: the values the chains' data facts (`ChainsData`, `ChainsSp`) and the constants `ext` read. When
none of them is a token value or a temporary, `ChainFn.knode` gives `KNode` from the data words at the node's
valuation (`chainsData_of_keep`, `chainsSp_of_keep`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash

@[expose] public section

variable {rdm rd : Reader} {σ σ' : Val} {sp : V → KeccakState}

/-! ## Exactness from a decoration -/

/-- **A chain's permutations on the path are exact**: linked, well formed with their constants holding, its data
words written from `S`, its first token's state `S` and each token's its output in `sp`, the two tokens of each
permutation on the path naming their states. -/
theorem chainSp_keccakExact {es : List Ev} : ∀ {S : KeccakState} {ps : List PermSpec}, Linked ps = true →
    (∀ p ∈ ps, p.wf = true ∧ ∀ a ∈ p.consts, a.Holds rdm σ) → ChainData σ S ps → ChainSp sp σ S ps →
    (∀ p ∈ ps.head?, sp p.tok = S) →
    (∀ p ∈ ps, Ev.atom p.atom ∈ es → rd.TokenOf (σ p.tok) (sp p.tok) ∧ rd.TokenOf (σ p.t') (sp p.t')) →
    ∀ p ∈ ps, Ev.atom p.atom ∈ es → KeccakExact rd σ p.atom
  | _, [], _, _, _, _, _, _, _, h, _ => absurd h List.not_mem_nil
  | S, p :: ps, hl, hw, ⟨h0, h1, hd⟩, ⟨hs, hsp⟩, hh, hn, q, hq, he => by
    rcases List.mem_cons.mp hq with rfl | hq
    · have hp := hw q List.mem_cons_self
      obtain ⟨ht, ht'⟩ := hn q List.mem_cons_self he
      rw [hh q rfl] at ht
      rw [hs] at ht'
      exact PermSpec.keccakExact hp.1 hp.2 ht h0 h1 ht'
    · refine chainSp_keccakExact (S := p.out σ S) ?_ (fun r hr => hw r (List.mem_cons_of_mem _ hr)) hd hsp ?_
        (fun r hr => hn r (List.mem_cons_of_mem _ hr)) q hq he
      · cases ps with
        | nil => rfl
        | cons r rs => exact (Bool.and_eq_true _ _ ▸ hl).2
      · intro r hr
        cases ps with
        | nil => simp at hr
        | cons r' rs =>
          obtain rfl : r' = r := by simpa using hr
          have e : r'.tok = p.t' := by
            have := (Bool.and_eq_true _ _ ▸ hl).1
            simpa using this
          rw [e, hs]

/-- **A node whose `KECCAK` atoms are chains of permutations is exact from a decoration**: `keccakExactAt_chains`
with the chains' data words written, their tokens' states given by `sp` (`ChainsSp`) and only the tokens of the
permutations on the path named. -/
theorem keccakExactAt_chainsSp {f : FnId} {fn : Fn} {es : List Ev} {vs : List V}
    (hf : coreProgram.find? f = some fn) (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {ext other : List Atom} {cs : List (List PermSpec)} {need : List Atom}
    (hok : ChainsOk fn.body ext other cs need = true) (hext : ∀ a ∈ ext, a.Holds rdm σ)
    (hother : ∀ a ∈ other, Ev.atom a ∈ es → KeccakExact rd σ a) {S : ℕ → KeccakState}
    (hd : ChainsData σ S cs) (hsp : ChainsSp sp σ S cs)
    (hn : ∀ p ∈ cs.flatten, Ev.atom p.atom ∈ es → rd.TokenOf (σ p.tok) (sp p.tok) ∧ rd.TokenOf (σ p.t') (sp p.t')) :
    KeccakExactAt coreProgram rd f σ := by
  simp only [ChainsOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hlink, hwf⟩, hb⟩, hneed⟩, hcs⟩ := hok
  have hspn : ∀ b ∈ (Bridge.spine fn.body).filter isConstCopy, b.Holds rdm σ := fun b hb =>
    hes (.atom b) (Bridge.spine_on_path fn.body hw b (List.mem_filter.mp hb).1)
  have hcon : ∀ p ∈ cs.flatten, ∀ a ∈ p.consts, a.Holds rdm σ := fun p hp a ha => by
    rcases Bool.or_eq_true_iff.mp (hcs p hp a ha) with h | h
    · exact hspn a ((List.isSublist_iff_sublist.mp hneed).subset (mem_of_containsK h))
    · exact constOk_holds hspn hext h
  intro a ha
  rw [Memory.events_node hf hw] at ha
  cases hk : a.isKeccak
  · exact keccakExact_of_not hk
  rcases List.mem_append.mp (walk_keccak_mem hb hw a ha hk) with ho | hm
  · exact hother a ho ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨c, hc, hpc⟩ := List.mem_flatten.mp hp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  exact chainSp_keccakExact (hlink _ hc)
    (fun r hr => ⟨hwf r (List.mem_flatten.mpr ⟨_, hc, hr⟩), hcon r (List.mem_flatten.mpr ⟨_, hc, hr⟩)⟩)
    (hd k hk) (hsp k hk).2 (hsp k hk).1 (fun r hr => hn r (List.mem_flatten.mpr ⟨_, hc, hr⟩)) p hpc ha


/-- **An arm's chains on the path are exact from a decoration**: `arm_keccakExact` with the chains' data words
written, their tokens' states given by `sp` when `Q`, and only the tokens of the permutations on the path named. -/
theorem arm_keccakExactSp {body : List Stmt} {i : ℕ} {s s' : Stmt} {arm : List Stmt} {c : V} {Q : Prop}
    (hi : body[i]? = some s) (hsame : ¬Q → walk1 σ s = walk1 σ s')
    (harm : Q → walk1 σ s = (walk σ arm).pre [.inK c]) {ext : List Atom} {cs : List (List PermSpec)}
    (hok : ArmOk body i s' arm ext cs = true) {es : List Ev} {vs : List V} (hw : walk σ body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rdm σ) (hext : ∀ a ∈ ext, a.Holds rdm σ) {S : ℕ → KeccakState}
    (hd : Q → ChainsData σ S cs) (hsp : Q → ChainsSp sp σ S cs)
    (hn : ∀ p ∈ cs.flatten, Ev.atom p.atom ∈ es → rd.TokenOf (σ p.tok) (sp p.tok) ∧ rd.TokenOf (σ p.t') (sp p.t')) :
    ∀ p ∈ cs.flatten, Ev.atom p.atom ∈ es → KeccakExact rd σ p.atom := by
  simp only [ArmOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨⟨hlink, hwf⟩, hno⟩, hcs⟩ := hok
  intro p hp ha
  obtain ⟨hQ, harmp⟩ := arm_on_path hi hsame harm (hno p hp) hw ha
  have hspn : ∀ b ∈ (Bridge.spine body ++ Bridge.spine arm).filter isConstCopy, b.Holds rdm σ := fun b hb => by
    rcases List.mem_append.mp (List.mem_filter.mp hb).1 with h | h
    · exact hes (.atom b) (Bridge.spine_on_path body hw b h)
    · exact hes (.atom b) (harmp b h)
  obtain ⟨c, hc, hpc⟩ := List.mem_flatten.mp hp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  exact chainSp_keccakExact (hlink _ hc)
    (fun r hr => ⟨hwf r (List.mem_flatten.mpr ⟨_, hc, hr⟩),
      fun a ha => constOk_holds hspn hext (hcs r (List.mem_flatten.mpr ⟨_, hc, hr⟩) a ha)⟩)
    (hd hQ k hk) (hsp hQ k hk).2 (hsp hQ k hk).1 (fun r hr => hn r (List.mem_flatten.mpr ⟨_, hc, hr⟩)) p hpc ha

/-! ## A decoration of the chains -/

/-- A chain's tokens `t'` with their states, from the state `S`. -/
def chainStates (σ : Val) : KeccakState → List PermSpec → List (V × KeccakState)
  | _, [] => []
  | S, p :: ps => (p.t', p.out σ S) :: chainStates σ (p.out σ S) ps

/-- **A node's chains' tokens with their states**: chain `k`'s first token with `S k`, each permutation's token with
its output. -/
def chainsAssoc (σ : Val) (S : ℕ → KeccakState) (cs : List (List PermSpec)) : List (V × KeccakState) :=
  (List.range cs.length).flatMap fun k =>
    ((cs.getD k []).head?.map fun p => (p.tok, S k)).toList ++ chainStates σ (S k) (cs.getD k [])

/-- **The decoration of a node's chains**: each chain token's state, `dflt` at the node's other values. -/
def chainsSpOf (σ : Val) (S : ℕ → KeccakState) (cs : List (List PermSpec)) (dflt : V → KeccakState) :
    V → KeccakState := fun v => ((chainsAssoc σ S cs).lookup v).getD (dflt v)

theorem chainStates_keys : ∀ (S : KeccakState) (ps : List PermSpec),
    (chainStates σ S ps).map Prod.fst = ps.map PermSpec.t'
  | _, [] => rfl
  | S, p :: ps => by simp only [chainStates, List.map_cons, chainStates_keys (p.out σ S) ps]

theorem chainsAssoc_keys (S : ℕ → KeccakState) (cs : List (List PermSpec)) :
    (chainsAssoc σ S cs).map Prod.fst = (List.range cs.length).flatMap fun k => chainToks (cs.getD k []) := by
  simp only [chainsAssoc, List.map_flatMap, List.map_append, chainStates_keys, chainToks]
  congr 1
  funext k
  cases (cs.getD k []).head? <;> rfl

theorem lookup_of_mem_nodup {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α} {b : β},
    (l.map Prod.fst).Nodup → (a, b) ∈ l → l.lookup a = some b
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (a', b') :: l, a, b, hn, hm => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with e | hl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp [List.lookup]
    · have ha : a ≠ a' := fun e => hn.1 (by subst e; exact List.mem_map.mpr ⟨(a, b), hl, rfl⟩)
      have hb : (a == a') = false := by simpa using ha
      simp only [List.lookup, hb]
      exact lookup_of_mem_nodup hn.2 hl

theorem lookup_none_of_not_mem {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α},
    a ∉ l.map Prod.fst → l.lookup a = none
  | [], _, _ => rfl
  | (a', _) :: l, a, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    have hb : (a == a') = false := by simpa using h.1
    simp only [List.lookup, hb]
    exact lookup_none_of_not_mem h.2

theorem chainSp_of_states {sp : V → KeccakState} : ∀ {S : KeccakState} {ps : List PermSpec},
    (∀ q ∈ chainStates σ S ps, sp q.1 = q.2) → ChainSp sp σ S ps
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨h _ List.mem_cons_self, chainSp_of_states fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- **`chainsSpOf` decorates the chains** when their tokens are distinct. -/
theorem chainsSp_of {S : ℕ → KeccakState} {cs : List (List PermSpec)} (dflt : V → KeccakState)
    (hnd : ((List.range cs.length).flatMap fun k => chainToks (cs.getD k [])).Nodup) :
    ChainsSp (chainsSpOf σ S cs dflt) σ S cs := by
  have hnd' : ((chainsAssoc σ S cs).map Prod.fst).Nodup := by rw [chainsAssoc_keys]; exact hnd
  have hmem : ∀ q ∈ chainsAssoc σ S cs, chainsSpOf σ S cs dflt q.1 = q.2 := fun q hq => by
    simp only [chainsSpOf, lookup_of_mem_nodup hnd' hq, Option.getD_some]
  intro k hk
  have hin : ∀ q, q ∈ ((cs.getD k []).head?.map fun p => (p.tok, S k)).toList ++ chainStates σ (S k) (cs.getD k []) →
      q ∈ chainsAssoc σ S cs := fun q hq => List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hq⟩
  have e : cs.getD k [] = cs[k] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  refine ⟨fun p hp => ?_, chainSp_of_states fun q hq => hmem q (hin q (List.mem_append_right _ (e ▸ hq)))⟩
  have := hmem (p.tok, S k) (hin _ (List.mem_append_left _ (by rw [e]; simp [Option.mem_def.mp hp])))
  exact this

/-- **`chainsSpOf` is `dflt` off the chains' tokens.** -/
theorem chainsSpOf_off {S : ℕ → KeccakState} {cs : List (List PermSpec)} (dflt : V → KeccakState) {v : V}
    (hv : v ∉ (List.range cs.length).flatMap fun k => chainToks (cs.getD k [])) :
    chainsSpOf σ S cs dflt v = dflt v := by
  have hn : (chainsAssoc σ S cs).lookup v = none :=
    lookup_none_of_not_mem (by rw [chainsAssoc_keys]; exact hv)
  simp only [chainsSpOf, hn, Option.getD_none]

/-! ## Re-choosing the tokens -/

/-- **The values a node's chains' data facts and its constants `ext` read**: each permutation's challenge cell,
second cell and messages, and `ext`'s values. -/
def permKeep (ext : List Atom) (cs : List (List PermSpec)) : List V :=
  cs.flatten.flatMap (fun p => p.c :: p.d :: p.msgs) ++ ext.flatMap (fun a => atomUses a ++ atomTmps a)

theorem PermSpec.out_eq_of_msgs {p : PermSpec} {S : KeccakState} (h : ∀ v ∈ p.msgs, σ' v = σ v) :
    p.out σ' S = p.out σ S := by
  have e : p.pend σ' = p.pend σ := by
    simp only [PermSpec.pend]
    refine List.map_congr_left fun q hq => ?_
    rw [h q.1 (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, List.mem_cons_self⟩))]
  simp only [PermSpec.out, e]

theorem chainData_of_keep : ∀ {S : KeccakState} {ps : List PermSpec},
    (∀ p ∈ ps, ∀ v ∈ p.c :: p.d :: p.msgs, σ' v = σ v) → ChainData σ S ps → ChainData σ' S ps
  | _, [], _, _ => trivial
  | S, p :: ps, h, ⟨h0, h1, hd⟩ => by
    have hp := h p List.mem_cons_self
    have ho : p.out σ' S = p.out σ S := PermSpec.out_eq_of_msgs fun v hv => hp v (by simp [hv])
    refine ⟨?_, ?_, ?_⟩
    · rw [hp p.c List.mem_cons_self, ho]; exact h0
    · rw [hp p.d (by simp), ho]; exact h1
    · rw [ho]; exact chainData_of_keep (fun q hq => h q (List.mem_cons_of_mem _ hq)) hd

theorem chainSp_of_keep : ∀ {S : KeccakState} {ps : List PermSpec},
    (∀ p ∈ ps, ∀ v ∈ p.msgs, σ' v = σ v) → ChainSp sp σ S ps → ChainSp sp σ' S ps
  | _, [], _, _ => trivial
  | S, p :: ps, h, ⟨hs, hsp⟩ => by
    have ho : p.out σ' S = p.out σ S := PermSpec.out_eq_of_msgs (h p List.mem_cons_self)
    refine ⟨by rw [ho]; exact hs, ?_⟩
    rw [ho]
    exact chainSp_of_keep (fun q hq => h q (List.mem_cons_of_mem _ hq)) hsp

theorem chainsData_of_keep {S : ℕ → KeccakState} {cs : List (List PermSpec)}
    (h : ∀ p ∈ cs.flatten, ∀ v ∈ p.c :: p.d :: p.msgs, σ' v = σ v) (hd : ChainsData σ S cs) : ChainsData σ' S cs :=
  fun k hk => chainData_of_keep (fun p hp => h p (List.mem_flatten.mpr ⟨_, List.getElem_mem hk, hp⟩)) (hd k hk)

theorem chainsSp_of_keep {S : ℕ → KeccakState} {cs : List (List PermSpec)}
    (h : ∀ p ∈ cs.flatten, ∀ v ∈ p.msgs, σ' v = σ v) (hsp : ChainsSp sp σ S cs) : ChainsSp sp σ' S cs :=
  fun k hk => ⟨(hsp k hk).1,
    chainSp_of_keep (fun p hp => h p (List.mem_flatten.mpr ⟨_, List.getElem_mem hk, hp⟩)) (hsp k hk).2⟩

/-- A permutation's atom names its two tokens. -/
theorem PermSpec.toks_uses (p : PermSpec) : p.tok ∈ Ev.uses (.atom p.atom) ∧ p.t' ∈ Ev.uses (.atom p.atom) := by
  simp [PermSpec.atom, Ev.uses, atomUses]

/-- **`KNode` of a node whose `KECCAK` atoms are chains of permutations** (`ChainsOk`): outside `freeFns`, the
values its data facts read neither tokens nor temporaries (`permKeep`), its chains' tokens token values, its data
words written from `S` and `ext`'s atoms holding at its valuation, on a decoration whose chains start at `S`. -/
theorem knode_chains {tk : FnId → V → Bool} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hfree : f ∉ freeFns) {ext other : List Atom} {cs : List (List PermSpec)} {need : List Atom}
    (hok : ChainsOk fn.body ext other cs need = true)
    (hkeep : ∀ v ∈ permKeep ext cs, tk f v = false ∧ v ∉ coreProgram.temps f)
    (htok : ∀ p ∈ cs.flatten, tk f p.tok = true ∧ tk f p.t' = true)
    (hother : ∀ σ' : Val, (∀ v, tk f v = false → v ∉ coreProgram.temps f → σ' v = σ v) →
      ∀ (rdm rd : Reader) (es : List Ev) (vs : List V), walk σ' fn.body = .ret es vs → (∀ e ∈ es, e.Holds rdm σ') →
      (∀ p, tk f p = true → (p ∈ fn.params ∨ ∃ e ∈ es, p ∈ e.uses) → rd.TokenOf (σ' p) (sp p)) →
      ∀ a ∈ other, Ev.atom a ∈ es → KeccakExact rd σ' a)
    (hext : ∀ rdm, ∀ a ∈ ext, a.Holds rdm σ) {S : ℕ → KeccakState} (hd : ChainsData σ S cs)
    (hsp : ChainsSp sp σ S cs) : KNode coreProgram tk f σ sp [] := by
  intro σ' hσ rdm rd fn' es vs hf' hw hes hn
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  have hk : ∀ v ∈ permKeep ext cs, σ' v = σ v := fun v hv => hσ v (hkeep v hv).1 (hkeep v hv).2
  have hc : ∀ p ∈ cs.flatten, ∀ v ∈ p.c :: p.d :: p.msgs, σ' v = σ v := fun p hp v hv =>
    hk v (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, hv⟩))
  refine keccakExactAtF_of_not_free hfree (keccakExactAt_chainsSp hf hw hes hok (fun a ha => ?_)
    (hother σ' hσ rdm rd es vs hw hes hn) (chainsData_of_keep hc hd)
    (chainsSp_of_keep (fun p hp v hv => hc p hp v (by simp [hv])) hsp) fun p hp he => ?_)
  · exact (atom_holds_congr a fun v hv => hk v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hv⟩))).mpr
      (hext rdm a ha)
  · have hu := PermSpec.toks_uses p
    exact ⟨hn p.tok (htok p hp).1 (Or.inr ⟨_, he, hu.1⟩), hn p.t' (htok p hp).2 (Or.inr ⟨_, he, hu.2⟩)⟩

/-- **`KNode` of a member of a family of chain functions** (`ChainFn`), its constants `ext` holding on every
memory. -/
theorem ChainFn.knode {fam : List ChainFn} (hfind : ∀ q ∈ fam, coreProgram.find? q.f = some q.fn)
    (hok : fam.all (fun q => ChainsOk q.fn.body q.ext [] q.cs q.need) = true) {q : ChainFn} (hq : q ∈ fam)
    (hfree : q.f ∉ freeFns) {tk : FnId → V → Bool}
    (hkeep : ∀ v ∈ permKeep q.ext q.cs, tk q.f v = false ∧ v ∉ coreProgram.temps q.f)
    (htok : ∀ p ∈ q.cs.flatten, tk q.f p.tok = true ∧ tk q.f p.t' = true)
    (hext : ∀ rdm, ∀ a ∈ q.ext, a.Holds rdm σ) {S : ℕ → KeccakState} (hd : ChainsData σ S q.cs)
    (hsp : ChainsSp sp σ S q.cs) : KNode coreProgram tk q.f σ sp [] :=
  knode_chains (hfind q hq) hfree (List.all_eq_true.mp hok q hq) hkeep htok
    (fun _ _ _ _ _ _ _ _ _ _ ha => absurd ha List.not_mem_nil) hext hd hsp

end
end LeanVM.Guest.B1
