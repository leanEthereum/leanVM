/-
  LeanVM.Guest.B1.Digest.ChainKeccak

  A function whose `KECCAK`s are sponge chains (`ChainSpec`) has them exact, from the states its chains' tokens
  name: the generic step of the claim lists' obligations of `KeccakChainExact`.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKeccak
public import LeanVM.Guest.B1.Digest.Lists
public import LeanVM.Guest.B1.Digest.AtomIdx
import LeanVM.Guest.Value.FieldBits

/-!
# Chains, exact

A checked chain (`ChainSpec.check`) is a sponge over its absorbed words (`ChainSpec.words`). Its block `k`
(`ChainSpec.blockAtom`) continues the state after `k` blocks from the state `S0` it starts from
(`ChainSpec.state`): `S0` is the zero state for a fresh chain, else the state its first token names (`InitR`).

* `ChainSpec.Tokens`: each block writing a token names the state after it; `ChainSpec.LastOut`: a padded chain's
  last two words are the first and the second cells of its last state, `lastOut_of_digest` from Keccak-256 of the
  bytes absorbed before and the message's.
* `ChainSpec.keccakExact`: then each block is `KeccakExact`.

A function's body is reduced to its paths: `pathsL` lists, for a body of atoms, calls and branches ending in one
`ret` (`retFlat`), each choice of its branches' arms (the guards) and the atoms that run. `walk_paths_ret`: a walk
that returns ran one path whose guards hold, its atoms those of the path. `keccakExactAt_of_paths`: when every
path's `KECCAK`s are the blocks of one chain whose guards it takes (`pathsOk`, evaluated by the kernel on `pathsK`,
`pathsL` in one pass), the chains' tokens and last words give the function's obligation `KeccakExactAt`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## A chain's blocks -/

namespace ChainSpec

variable (s : ChainSpec)

/-- Block `k`'s `KECCAK` atom. -/
noncomputable def blockAtom (k : ℕ) : Atom :=
  .keccak (s.blk k).1 (s.tokV k) (s.outsV k) 0 (chainFlags s.init.isSome s.final s.lastOuts.length s.nb k)

/-- The state after `k` blocks from `S0`, on a node's values. -/
noncomputable def state (σ : Val) (S0 : KeccakState) (k : ℕ) : KeccakState :=
  absorbChunks k S0 (cellsBytes (s.words σ))

/-- **The chain's tokens name its states**: a block writing a token names the state after it. -/
def Tokens (rd : Reader) (σ : Val) (S0 : KeccakState) : Prop :=
  ∀ k < s.nb, (chainFlags s.init.isSome s.final s.lastOuts.length s.nb k).more = true →
    rd.TokenOf (((s.outsV k).map σ).getD 2 0) (s.state σ S0 (k + 1))

/-- **A padded chain's last two words** `os`: the first and the second cells of the state after its blocks. -/
def LastOut (σ : Val) (S0 : KeccakState) (os : List E) : Prop :=
  os = [firstOutputCell (s.state σ S0 s.nb), secondOutputCell false (s.state σ S0 s.nb)]

/-- No block writes a token. -/
noncomputable def noMore : Bool :=
  (List.range s.nb).all fun k => !(chainFlags s.init.isSome s.final s.lastOuts.length s.nb k).more

theorem tokens_of_noMore {s : ChainSpec} (h : s.noMore = true) (rd : Reader) (σ : Val) (S0 : KeccakState) :
    s.Tokens rd σ S0 := fun k hk hm => by
  have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  rw [hm] at this
  cases this

variable {s} {atoms : List Atom} {rdm rd : Reader} {σ : Val}

/-- A block's message values are its absorbed words. -/
theorem blk_words (h : s.check atoms = true) (hat : ∀ a ∈ atoms, a.Holds rdm σ) {k : ℕ} (hk : k < s.nb) :
    (s.blk k).1.map σ = blockWords (s.words σ) k := by
  obtain ⟨-, hb⟩ := check_parts h
  have h9 : (s.blk k).1.length = 9 := by
    have := (hb k hk).1
    simp only [blockOk, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1
  refine List.ext_getElem (by simp [blockWords, h9]) fun c h1 _ => ?_
  have hc : c < 9 := by simpa [h9] using h1
  simp only [List.getElem_map, blockWords, List.getElem_range]
  rw [← inV_val h hat hk hc, inV, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- A block before the last writes three values. -/
theorem outsV_length (h : s.check atoms = true) {k : ℕ} (hk : k + 1 < s.nb) : (s.outsV k).length = 3 := by
  obtain ⟨-, hb⟩ := check_parts h
  have := (hb k (by omega)).1
  simp only [blockOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  rcases this.1.2 with h' | h'
  · omega
  · exact h'

/-- **Each block of a checked chain is exact**: from the state its first token names (`InitR`), its tokens naming
its states, and, padded, its last two words the last state's cells. -/
theorem keccakExact {S0 : KeccakState} (h : s.check atoms = true) (hat : ∀ a ∈ atoms, a.Holds rdm σ)
    (h0 : InitR rd (s.init.map σ) S0) (htok : s.Tokens rd σ S0)
    (hfin : s.final = true → s.LastOut σ S0 (s.lastOuts.map σ)) {k : ℕ} (hk : k < s.nb) :
    KeccakExact rd σ (s.blockAtom k) := by
  obtain ⟨-, hb⟩ := check_parts h
  have htk := (hb k hk).2.1
  unfold blockAtom
  refine keccakExact_block (P := s.words σ) (S0 := S0) (k := k) (chainFlags_plain ..) (by simp [chainFlags])
    (by rw [blk_words h hat hk]; exact blockWords_cells _ _) (fun hc => ?_) (fun hc => ?_) rfl
    (fun hw0 => ?_) (fun hw1 => ?_) (fun hm => htok k hk hm)
  · rcases k with _ | j
    · simp only [chainFlags, Bool.or_eq_true, decide_eq_true_eq] at hc
      have hi : s.init.isSome = true := by simpa using hc
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hi
      simp only [tokOk, ↓reduceIte, ht, decide_eq_true_eq] at htk
      rw [ht] at h0
      rw [htk]
      exact h0
    · simp only [tokOk, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, decide_eq_true_eq] at htk
      have hl := outsV_length h (k := j) hk
      have ht := htok j (by omega) (by simp [chainFlags, show j + 1 ≠ s.nb by omega])
      rw [htk]
      have e : ((s.outsV j).map σ).getD 2 0 = σ ((s.outsV j).getD 2 default) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 2 < (s.outsV j).length by omega)]
      rw [← e]
      exact ht
  · simp only [chainFlags, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at hc
    obtain ⟨hi, rfl⟩ := hc
    have hi' : s.init = none := by simpa using hi
    rw [hi'] at h0
    exact h0
  · simp only [chainFlags, Bool.and_eq_true, decide_eq_true_eq] at hw0
    obtain ⟨hf, hkl⟩ := hw0
    have e : s.outsV k = s.lastOuts := by rw [lastOuts, show s.nb - 1 = k by omega]
    rw [e, show s.lastOuts.map σ = _ from hfin hf, ← hkl]
    rfl
  · simp only [chainFlags, Bool.and_eq_true, decide_eq_true_eq] at hw1
    obtain ⟨hf, hkl, -⟩ := hw1
    have e : s.outsV k = s.lastOuts := by rw [lastOuts, show s.nb - 1 = k by omega]
    have htr : (chainFlags s.init.isSome s.final s.lastOuts.length s.nb k).trunc = false := rfl
    rw [htr, e, show s.lastOuts.map σ = _ from hfin hf, ← hkl]
    rfl

/-- **A padded chain's last words from its digest**: when the chain starts from the state after the whole blocks
`pre`, pads its `len = 16 m` bytes, and `os` is the Keccak-256 digest of `pre` and its message's bytes. -/
theorem lastOut_of_digest (hf : s.final = true) (hsh : s.shapeOk = true) (hlen : s.len = 16 * s.msg.length)
    {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n) {os : List E}
    (h : os = digestCells (keccak256 (pre ++ cellsBytes (s.vals σ)))) :
    s.LastOut σ (absorbChunks n zeroState pre) os := by
  have hnb : s.nb = s.len / rate + 1 := by
    simp only [shapeOk, hf, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsh
    exact hsh.1.1.1
  have hw : s.words σ = padCells (s.vals σ) s.len := by simp [words, hf]
  have hvl : (s.vals σ).length = s.msg.length := by simp [vals]
  have hc := final_chain (cells := s.vals σ) (len := s.len) (pre := pre) (n := n)
    (O := fun k => s.state σ (absorbChunks n zeroState pre) (k + 1)) hpre (by rw [hvl, hlen])
    (getD_cellsBytes_of_le (by rw [hvl, hlen])) (fun k _ => by
      show s.state σ _ (k + 1) = _
      rw [state, ← absorb_step, hw]
      congr 1
      rcases k with _ | k
      · rfl
      · simp [chainPrev, state, hw])
  have e : (cellsBytes (s.vals σ)).take s.len = cellsBytes (s.vals σ) :=
    List.take_of_length_le (by rw [length_cellsBytes, hvl, hlen])
  have hd : digestOf (s.state σ (absorbChunks n zeroState pre) s.nb) =
      keccak256 (pre ++ cellsBytes (s.vals σ)) := by
    rw [hnb]
    have := hc.2
    rw [e] at this
    exact this
  rw [LastOut, h, ← hd]
  rfl

end ChainSpec

/-! ## A path's chain -/

/-- Message cell `i` of the blocks: cell `i - 17 j / 2` of block `j = 2 i / 17`. -/
noncomputable def blockCell (bs : List (List V × V × List V)) (i : ℕ) : V :=
  (bs.getD (2 * i / 17) default).1.getD (i - 17 * (2 * i / 17) / 2) default

/-- The token a list's first `KECCAK` continues, when it is linked. -/
noncomputable def initOf (atoms : List Atom) : Option V :=
  match (atoms.filter Atom.isKeccak).head? with
  | some (.keccak _ t _ _ fl) => if fl.cont then some t else none
  | _ => none

/-- **A frame's chain**: the `KECCAK`s of `atoms` as whole blocks over their message cells, unpadded. -/
noncomputable def frameSpec (atoms : List Atom) : ChainSpec :=
  let bs := keccakBlocks atoms
  ⟨(List.range (17 * bs.length / 2)).map fun i => some (blockCell bs i), 0, false, initOf atoms, bs⟩

/-- **A hash's chain**: the `KECCAK`s of `atoms` over `m` message cells, padded. -/
noncomputable def hashSpec (atoms : List Atom) (m : ℕ) : ChainSpec :=
  let bs := keccakBlocks atoms
  ⟨(List.range m).map fun i => some (blockCell bs i), 16 * m, true, initOf atoms, bs⟩

/-! ## The paths of a body -/

/-- Branch conditions: a value and whether its zero arm runs. -/
abbrev Guards := List (V × Bool)

/-- The guards hold under `σ`. -/
def GuardOk (σ : Val) (g : Guards) : Prop := ∀ c ∈ g, (σ c.1 = 0 ↔ c.2 = true)

mutual
/-- A statement without a `ret` or a `match`, a branch's arms such blocks. -/
def pathFlatS : Stmt → Bool
  | .ite _ z n => pathFlatL z && pathFlatL n
  | .match_ .. => false
  | .ret _ => false
  | .atom _ => true
  | .call .. => true
  | .callIf .. => true
  | .dispatch .. => true

/-- `pathFlatS` of a block. -/
def pathFlatL : List Stmt → Bool
  | [] => true
  | s :: ss => pathFlatS s && pathFlatL ss
end

/-- A `ret`. -/
def isRetS : Stmt → Bool
  | .ret _ => true
  | _ => false

/-- **A body of flat statements then one `ret`.** -/
def retFlat : List Stmt → Bool
  | [] => false
  | s :: ss => if ss.isEmpty then isRetS s else pathFlatS s && retFlat ss

/-- The values the last `ret` of a body returns. -/
def retOf : List Stmt → List V
  | [] => []
  | [.ret vs] => vs
  | _ :: ss => retOf ss

mutual
/-- **The paths of a statement**: per choice of its branches' arms, their guards and the atoms that run. -/
def pathsS : Stmt → List (Guards × List Atom)
  | .atom a => [([], [a])]
  | .ite c z n => (pathsL z).map (fun p => ((c, true) :: p.1, p.2)) ++
      (pathsL n).map (fun p => ((c, false) :: p.1, p.2))
  | .match_ .. => [([], [])]
  | .ret _ => [([], [])]
  | .call .. => [([], [])]
  | .callIf .. => [([], [])]
  | .dispatch .. => [([], [])]

/-- `pathsS` of a block. -/
def pathsL : List Stmt → List (Guards × List Atom)
  | [] => [([], [])]
  | s :: ss => (pathsS s).flatMap fun p => (pathsL ss).map fun q => (p.1 ++ q.1, p.2 ++ q.2)
end

/-- A walk's events ran one of the paths `ps`: its guards hold, its atoms the events' atoms. -/
def PathRun (σ : Val) (ps : List (Guards × List Atom)) (es : List Ev) : Prop :=
  ∃ p ∈ ps, GuardOk σ p.1 ∧ ∀ a, Ev.atom a ∈ es ↔ a ∈ p.2

theorem pick_stuck_or_call (σ : Val) (x : V) (args rets : List V) : ∀ (j : ℕ) (fs : List FnId),
    pick σ x args rets j fs = .stuck ∨ ∃ f, pick σ x args rets j fs = .fall [.call f args rets]
  | _, [] => .inl rfl
  | j, f :: fs => by
    rw [pick]
    split
    · exact .inr ⟨f, rfl⟩
    · exact pick_stuck_or_call σ x args rets (j + 1) fs

/-- Events without an atom run the empty path. -/
theorem pathRun_nil {σ : Val} {es : List Ev} (h : ∀ a, Ev.atom a ∉ es) {ps : List (Guards × List Atom)}
    (hp : ([], []) ∈ ps) : PathRun σ ps es :=
  ⟨([], []), hp, fun _ h => absurd h (List.not_mem_nil), fun a => by simp [h a]⟩

mutual
/-- **A flat statement's walk** is stuck or runs one of its paths. -/
theorem walk1_paths (σ : Val) : ∀ s : Stmt, pathFlatS s = true →
    walk1 σ s = .stuck ∨ ∃ es, walk1 σ s = .fall es ∧ PathRun σ (pathsS s) es
  | .atom a, _ => .inr ⟨_, rfl, ([], [a]), by simp [pathsS], fun _ h => absurd h (List.not_mem_nil),
      fun b => by simp⟩
  | .ite c z n, h => by
    simp only [pathFlatS, Bool.and_eq_true] at h
    rw [walk1]
    by_cases h0 : σ c = 0
    · simp only [h0, ↓reduceIte]
      rcases walk_paths σ z h.1 with hs | ⟨es, he, p, hp, hg, hi⟩
      · exact .inl (by rw [hs]; rfl)
      · refine .inr ⟨.inK c :: es, by rw [he]; rfl, ((c, true) :: p.1, p.2), ?_, ?_, fun a => ?_⟩
        · rw [pathsS]; exact List.mem_append_left _ (List.mem_map_of_mem hp)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simpa using h0
          · exact hg x hx
        · simpa using hi a
    · simp only [h0, ↓reduceIte]
      rcases walk_paths σ n h.2 with hs | ⟨es, he, p, hp, hg, hi⟩
      · exact .inl (by rw [hs]; rfl)
      · refine .inr ⟨.inK c :: es, by rw [he]; rfl, ((c, false) :: p.1, p.2), ?_, ?_, fun a => ?_⟩
        · rw [pathsS]; exact List.mem_append_right _ (List.mem_map_of_mem hp)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simpa using h0
          · exact hg x hx
        · simpa using hi a
  | .call f args rets, _ => .inr ⟨_, rfl, pathRun_nil (by simp) (by simp [pathsS])⟩
  | .callIf c f args, _ => .inr ⟨_, rfl, pathRun_nil (fun a => by split <;> simp) (by simp [pathsS])⟩
  | .dispatch x fs args rets, _ => by
    rw [walk1]
    rcases pick_stuck_or_call σ x args rets 0 fs with hs | ⟨f, hf⟩
    · exact .inl hs
    · exact .inr ⟨_, hf, pathRun_nil (by simp) (by simp [pathsS])⟩
  | .match_ .., h => by simp [pathFlatS] at h
  | .ret _, h => by simp [pathFlatS] at h

/-- **A flat block's walk** is stuck or runs one of its paths. -/
theorem walk_paths (σ : Val) : ∀ l : List Stmt, pathFlatL l = true →
    walk σ l = .stuck ∨ ∃ es, walk σ l = .fall es ∧ PathRun σ (pathsL l) es
  | [], _ => .inr ⟨[], rfl, pathRun_nil (by simp) (by simp [pathsL])⟩
  | s :: l, h => by
    simp only [pathFlatL, Bool.and_eq_true] at h
    rw [walk]
    rcases walk1_paths σ s h.1 with hs | ⟨es1, he1, p, hp, hg, hi⟩
    · exact .inl (by rw [hs]; rfl)
    rcases walk_paths σ l h.2 with hs | ⟨es2, he2, q, hq, hg', hi'⟩
    · exact .inl (by rw [he1, hs]; rfl)
    refine .inr ⟨es1 ++ es2, by rw [he1, he2]; rfl, (p.1 ++ q.1, p.2 ++ q.2), ?_, ?_, fun a => ?_⟩
    · rw [pathsL]; exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hg x hx
      · exact hg' x hx
    · simp only [List.mem_append, hi, hi']
end

/-- **A returning walk of a flat body then a `ret`** returns that `ret`'s values and ran one of its paths. -/
theorem walk_paths_ret (σ : Val) : ∀ (l : List Stmt), retFlat l = true → ∀ {es : List Ev} {vs : List V},
    walk σ l = .ret es vs → vs = retOf l ∧ PathRun σ (pathsL l) es
  | [], h => by simp [retFlat] at h
  | [s], h => by
    intro hw
    cases s <;> simp [retFlat, isRetS] at h
    rename_i vs'
    simp only [walk, walk1, Out.seq, Out.ret.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨rfl, pathRun_nil (by simp) (by simp [pathsL, pathsS])⟩
  | s :: t :: l, h => by
    intro hw
    simp only [retFlat, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    rw [walk] at hw
    rcases walk1_paths σ s h.1 with hs | ⟨es1, he1, p, hp, hg, hi⟩
    · rw [hs] at hw; cases hw
    rw [he1] at hw
    cases hr : walk σ (t :: l) with
    | stuck => rw [hr] at hw; cases hw
    | fall _ => rw [hr] at hw; cases hw
    | ret es2 vs2 =>
      rw [hr] at hw
      simp only [Out.seq, Out.pre, Out.ret.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      obtain ⟨hv, q, hq, hg', hi'⟩ := walk_paths_ret σ (t :: l) h.2 hr
      refine ⟨by rw [hv]; cases s <;> rfl, (p.1 ++ q.1, p.2 ++ q.2), ?_, ?_, fun a => ?_⟩
      · rw [pathsL]; exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hg x hx
        · exact hg' x hx
      · simp only [List.mem_append, hi, hi']

/-! ## The paths, in the kernel's form

`pathsK` is `pathsL` (`pathsK_eq`) in one pass of the statements' recursor, each statement continuing the rest of
its block (`PathsK`) from the guards and the atoms so far, the last atom first; each step a definition of its own,
which the kernel unfolds in its loop rather than by a nested call, so a body of thousands of statements stays within
its recursion depth. The checks below evaluate it. -/

/-- A step of `revR`: `x` put before the reversed list so far. -/
def revStep {α : Type} (x : α) (r : List α → List α) (acc : List α) : List α := r (x :: acc)

/-- `l.reverse ++ acc`, by the recursor. -/
noncomputable def revAppR {α : Type} (l acc : List α) : List α :=
  List.rec (motive := fun _ => List α → List α) (fun acc => acc) (fun x _ r acc => revStep x r acc) l acc

/-- `l.reverse`, by the recursor. -/
noncomputable def revR {α : Type} (l : List α) : List α := revAppR l []

theorem revAppR_eq {α : Type} (l acc : List α) : revAppR l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x l ih => show revAppR l (x :: acc) = _; rw [ih]; simp

theorem revR_eq {α : Type} (l : List α) : revR l = l.reverse := by
  rw [revR, revAppR_eq, List.append_nil]

/-- The paths from the guards and the atoms so far (the last first). -/
abbrev PathsK := Guards → List Atom → List (Guards × List Atom)

/-- An atom: `k` continues with it run. -/
def pathAtom (a : Atom) (k : PathsK) (g : Guards) (as : List Atom) : List (Guards × List Atom) := k g (a :: as)

/-- A branch: each arm from its guard, then `k`. -/
def pathIte (c : V) (z n : PathsK → PathsK) (k : PathsK) (g : Guards) (as : List Atom) :
    List (Guards × List Atom) :=
  z k (g ++ [(c, true)]) as ++ n k (g ++ [(c, false)]) as

/-- A statement with no paths of its own (`pathsS` is the empty path). -/
def pathSkip (k : PathsK) (g : Guards) (as : List Atom) : List (Guards × List Atom) := k g as

/-- A statement, then the rest of its block. -/
def pathSeq (s l : PathsK → PathsK) (k : PathsK) (g : Guards) (as : List Atom) : List (Guards × List Atom) :=
  s (l k) g as

/-- A path's end: its guards and its atoms in order. -/
noncomputable def pathEnd (g : Guards) (as : List Atom) : List (Guards × List Atom) := [(g, revR as)]

/-- `pathsS` in continuation form. -/
noncomputable def pathsKS (s : Stmt) : PathsK → PathsK :=
  Stmt.rec (motive_1 := fun _ => PathsK → PathsK) (motive_2 := fun _ => PathsK → PathsK)
    (motive_3 := fun _ => Unit) (fun a => pathAtom a) (fun c _ _ z n => pathIte c z n) (fun _ _ _ => pathSkip)
    (fun _ _ _ => pathSkip) (fun _ _ _ => pathSkip) (fun _ _ _ _ => pathSkip) (fun _ => pathSkip) pathSkip
    (fun _ _ s l => pathSeq s l) () (fun _ _ _ _ => ()) s

/-- `pathsL` in continuation form. -/
noncomputable def pathsKL (l : List Stmt) : PathsK → PathsK :=
  Stmt.rec_1 (motive_1 := fun _ => PathsK → PathsK) (motive_2 := fun _ => PathsK → PathsK)
    (motive_3 := fun _ => Unit) (fun a => pathAtom a) (fun c _ _ z n => pathIte c z n) (fun _ _ _ => pathSkip)
    (fun _ _ _ => pathSkip) (fun _ _ _ => pathSkip) (fun _ _ _ _ => pathSkip) (fun _ => pathSkip) pathSkip
    (fun _ _ s l => pathSeq s l) () (fun _ _ _ _ => ()) l

/-- **The paths of a block, in the kernel's form.** -/
noncomputable def pathsK (l : List Stmt) : List (Guards × List Atom) := pathsKL l pathEnd [] []

mutual
theorem pathsKS_eq : ∀ (s : Stmt) (k : PathsK) (g : Guards) (as : List Atom),
    pathsKS s k g as = (pathsS s).flatMap fun q => k (g ++ q.1) (q.2.reverse ++ as)
  | .atom a, k, g, as => by simp [pathsKS, pathAtom, pathsS]
  | .ite c z n, k, g, as => by
    show pathIte c (pathsKL z) (pathsKL n) k g as = _
    simp only [pathIte, pathsKL_eq z, pathsKL_eq n, pathsS, List.flatMap_append, List.flatMap_map,
      List.append_assoc, List.cons_append, List.nil_append]
  | .match_ .., k, g, as => by simp [pathsKS, pathSkip, pathsS]
  | .call .., k, g, as => by simp [pathsKS, pathSkip, pathsS]
  | .callIf .., k, g, as => by simp [pathsKS, pathSkip, pathsS]
  | .dispatch .., k, g, as => by simp [pathsKS, pathSkip, pathsS]
  | .ret _, k, g, as => by simp [pathsKS, pathSkip, pathsS]

theorem pathsKL_eq : ∀ (l : List Stmt) (k : PathsK) (g : Guards) (as : List Atom),
    pathsKL l k g as = (pathsL l).flatMap fun q => k (g ++ q.1) (q.2.reverse ++ as)
  | [], k, g, as => by simp [pathsKL, pathSkip, pathsL]
  | s :: l, k, g, as => by
    show pathsKS s (pathsKL l k) g as = _
    simp only [pathsKS_eq s, pathsKL_eq l, pathsL, List.flatMap_assoc, List.flatMap_map, List.append_assoc,
      List.reverse_append]
end

theorem pathsK_eq (l : List Stmt) : pathsK l = pathsL l := by
  simp [pathsK, pathsKL_eq, pathEnd, revR_eq]

/-- **Atoms of the paths taking guards `g`**: each such path runs every atom of `L`. -/
noncomputable def holdsOk (body : List Stmt) (g : Guards) (L : List Atom) : Bool :=
  (pathsK body).all fun p => !(g.all fun c => decide (c ∈ p.1)) || L.all fun a => decide (a ∈ p.2)

theorem holds_of_paths {body : List Stmt} {g : Guards} {L : List Atom} (hL : holdsOk body g L = true)
    {p : Guards × List Atom} (hp : p ∈ pathsL body) (hg : (g.all fun c => decide (c ∈ p.1)) = true)
    {rdm : Reader} {σ : Val} (hat : ∀ a ∈ p.2, a.Holds rdm σ) : ∀ a ∈ L, a.Holds rdm σ := by
  rw [holdsOk, pathsK_eq] at hL
  have h := List.all_eq_true.mp hL p hp
  rw [hg, Bool.not_true, Bool.false_or] at h
  exact fun a ha => hat a (of_decide_eq_true (List.all_eq_true.mp h a ha))

/-! ## A function of chains -/

/-- **Each path runs no `KECCAK`, or the blocks of one chain of `specs`** whose guards it takes, in order, the chain
checked on the path's atoms (through their index, `ChainSpec.checkK`); a padded chain's last two words returned as
copies. -/
noncomputable def pathsOk (body : List Stmt) (specs : List (Guards × ChainSpec)) : Bool :=
  (pathsK body).all fun p => (p.2.filter Atom.isKeccak).isEmpty ||
    specs.any fun gs => (gs.1.all fun c => decide (c ∈ p.1)) && gs.2.checkK (atomIdx p.2) p.2 &&
      decide (p.2.filter Atom.isKeccak = (List.range gs.2.nb).map gs.2.blockAtom) &&
      (!gs.2.final || (retOk p.2 gs.2 ((retOf body).getD 0 default) ((retOf body).getD 1 default) &&
        (retOf body).length == 2 && gs.2.lastOuts.length == 2))

/-- **A function whose `KECCAK`s are chains is exact**: on a node whose path holds on a reader `rdm` of the
memory, when each chain of the path taken (its blocks the path's `KECCAK`s, its atoms the node's events) starts
from a state `S0` (`InitR`), its tokens name its states, and a padded chain's returned words are its last state's
cells. -/
theorem keccakExactAt_of_pathsE {f : FnId} {fn : Fn} (hfind : coreProgram.find? f = some fn)
    (hret : retFlat fn.body = true) {specs : List (Guards × ChainSpec)} (hok : pathsOk fn.body specs = true)
    {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hx : ∀ gs ∈ specs, ∀ p ∈ pathsL fn.body, GuardOk σ p.1 → (gs.1.all fun c => decide (c ∈ p.1)) = true →
      gs.2.check p.2 = true → p.2.filter Atom.isKeccak = (List.range gs.2.nb).map gs.2.blockAtom →
      (∀ a ∈ p.2, Ev.atom a ∈ es) → (∀ a ∈ p.2, a.Holds rdm σ) → ∃ S0, InitR rd (gs.2.init.map σ) S0 ∧
        gs.2.Tokens rd σ S0 ∧ (gs.2.final = true → gs.2.LastOut σ S0 (vs.map σ))) :
    KeccakExactAt coreProgram rd f σ := by
  intro a ha
  have hev : (Memory.Tree.node f σ [] []).events coreProgram = es := by
    simp only [Memory.Tree.events, Memory.Tree.name, Memory.Tree.val, hfind, hw]
  rw [hev] at ha
  obtain ⟨hvs, p, hp, hg, hi⟩ := walk_paths_ret σ _ hret hw
  have hap := (hi a).1 ha
  cases hk : a.isKeccak
  · exact keccakExact_of_not hk
  have hmem : a ∈ p.2.filter Atom.isKeccak := List.mem_filter.mpr ⟨hap, hk⟩
  rw [pathsOk, pathsK_eq] at hok
  have hpo := List.all_eq_true.mp hok p hp
  simp only [Bool.or_eq_true] at hpo
  rcases hpo with he | hany
  · rw [List.isEmpty_iff.mp he] at hmem
    exact absurd hmem List.not_mem_nil
  obtain ⟨gs, hgs, hc⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨⟨⟨hsub, hchk⟩, hfl⟩, hfin⟩ := hc
  rw [ChainSpec.checkK_eq] at hchk
  have hat : ∀ b ∈ p.2, b.Holds rdm σ := fun b hb => hes (.atom b) ((hi b).2 hb)
  obtain ⟨S0, h0, htok, hlast⟩ := hx gs hgs p hp hg hsub hchk (of_decide_eq_true hfl) (fun b hb => (hi b).2 hb) hat
  rw [of_decide_eq_true hfl] at hmem
  obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hmem
  refine gs.2.keccakExact hchk hat h0 htok (fun hf => ?_) (List.mem_range.mp hk')
  rcases hfin with hf' | ⟨⟨hr, hl⟩, hl2⟩
  · rw [hf] at hf'; cases hf'
  have hr' : (retOf fn.body).length = 2 := hl
  simp only [retOk, Bool.and_eq_true] at hr
  have h0' := copy_sound hr.1 hat
  have h1' := copy_sound hr.2 hat
  obtain ⟨r0, r1, hR⟩ := List.length_eq_two.mp hr'
  obtain ⟨l0, l1, hL⟩ := List.length_eq_two.mp hl2
  rw [hR, hL] at h0' h1'
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0' h1'
  have hv : vs.map σ = gs.2.lastOuts.map σ := by
    rw [hvs, hR, hL]
    simp [h0', h1']
  rw [← hv]
  exact hlast hf

/-- `keccakExactAt_of_pathsE`, the path's atoms unused. -/
theorem keccakExactAt_of_paths {f : FnId} {fn : Fn} (hfind : coreProgram.find? f = some fn)
    (hret : retFlat fn.body = true) {specs : List (Guards × ChainSpec)} (hok : pathsOk fn.body specs = true)
    {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hx : ∀ gs ∈ specs, ∀ p ∈ pathsL fn.body, GuardOk σ p.1 → (gs.1.all fun c => decide (c ∈ p.1)) = true →
      (∀ a ∈ p.2, a.Holds rdm σ) → ∃ S0, InitR rd (gs.2.init.map σ) S0 ∧ gs.2.Tokens rd σ S0 ∧
        (gs.2.final = true → gs.2.LastOut σ S0 (vs.map σ))) :
    KeccakExactAt coreProgram rd f σ :=
  keccakExactAt_of_pathsE hfind hret hok hw hes fun gs hgs p hp hg hsub _ _ _ hat => hx gs hgs p hp hg hsub hat

/-! ## The claim lists' shapes -/

/-- The atoms of path `i` of a body. -/
noncomputable def bodyPath (body : List Stmt) (i : ℕ) : List Atom := ((pathsK body).getD i ([], [])).2

/-- The empty message's hash of a body's first path (`n = 1`). -/
noncomputable def emptySpec (fn : Fn) : ChainSpec := hashSpec (bodyPath fn.body 0) 0

/-- **A list's digest function**: its first path, under `c = x + 1 = 0` (`o` the constant `1`), hashes the
empty message and returns the digest; its others run no `KECCAK`. -/
noncomputable def emptyOk (fn : Fn) (c x o : V) : Bool :=
  retFlat fn.body && pathsOk fn.body [([(c, true)], emptySpec fn)] &&
    holdsOk fn.body [] [.const o (word 1 0), .add c x o] && (emptySpec fn).init.isNone &&
    (emptySpec fn).noMore && (emptySpec fn).shapeOk && (emptySpec fn).msg.isEmpty

/-- `σ c = σ x + 1`. -/
theorem add_one_holds {rdm : Reader} {σ : Val} {c x o : V} (h : ∀ a ∈ [Atom.const o (word 1 0), .add c x o],
    a.Holds rdm σ) : σ c = σ x + 1 := by
  have ho : σ o = word 1 0 := h _ List.mem_cons_self
  have hc : σ c = σ x + σ o := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [hc, ho, word_one]

/-- **The empty message's hash is exact**, returning the empty string's digest at `x = 1`. -/
theorem keccakExactAt_empty {f : FnId} {fn : Fn} (hfind : coreProgram.find? f = some fn) {c x o : V}
    (hok : emptyOk fn c x o = true) {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hout : σ x = 1 → vs.map σ = digestCells (keccak256 [])) : KeccakExactAt coreProgram rd f σ := by
  simp only [emptyOk, Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨⟨⟨hr, hp⟩, hL⟩, hi⟩, hm⟩, hsh⟩, hmsg⟩ := hok
  refine keccakExactAt_of_paths hfind hr hp hw hes fun gs hgs p hpp hg hsub hat => ?_
  rw [List.mem_singleton] at hgs
  subst hgs
  have hc := add_one_holds (holds_of_paths hL hpp rfl hat)
  have h0 : σ c = 0 := (hg _ (of_decide_eq_true (List.all_eq_true.mp hsub _ List.mem_cons_self))).2 rfl
  have hx : σ x = 1 := by rw [hc] at h0; exact e_add_eq_zero_iff.mp h0
  have hf : (emptySpec fn).final = true := rfl
  have hlen : (emptySpec fn).len = 16 * (emptySpec fn).msg.length := by
    simp [emptySpec, hashSpec]
  refine ⟨zeroState, by rw [hi]; rfl, ChainSpec.tokens_of_noMore hm _ _ _, fun _ =>
    ChainSpec.lastOut_of_digest hf hsh hlen (pre := []) (n := 0) rfl ?_⟩
  rw [hout hx, ChainSpec.vals, hmsg]
  rfl

/-- A list's big frame (path `2`) and its group frame (path `1`). -/
noncomputable def bigSpec (fn : Fn) : ChainSpec := frameSpec (bodyPath fn.body 2)
noncomputable def grpSpec (fn : Fn) : ChainSpec := frameSpec (bodyPath fn.body 1)

/-- **A list's chain function**: under `cb = b + 1 ≠ 0` (`b` the count of big frames, `ob` the constant `1`) its
first big frame, else under `cg = g + 1 ≠ 0` (`g` the count of groups) its first group frame, both fresh. -/
noncomputable def framesOk (fn : Fn) (cb cg b g ob og : V) : Bool :=
  retFlat fn.body && pathsOk fn.body [([(cb, false)], bigSpec fn), ([(cb, true), (cg, false)], grpSpec fn)] &&
    holdsOk fn.body [] [.const ob (word 1 0), .add cb b ob] &&
    holdsOk fn.body [(cb, true)] [.const og (word 1 0), .add cg g og] &&
    (bigSpec fn).init.isNone && (grpSpec fn).init.isNone

/-- **A list's first frame is exact**: the big one's tokens naming its states when `b ≠ 1`, else the group
one's when `g ≠ 1`. -/
theorem keccakExactAt_frames {f : FnId} {fn : Fn} (hfind : coreProgram.find? f = some fn) {cb cg b g ob og : V}
    (hok : framesOk fn cb cg b g ob og = true) {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hbig : σ b ≠ 1 → (bigSpec fn).Tokens rd σ zeroState)
    (hgrp : σ b = 1 → σ g ≠ 1 → (grpSpec fn).Tokens rd σ zeroState) : KeccakExactAt coreProgram rd f σ := by
  simp only [framesOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨⟨⟨⟨⟨hr, hp⟩, hL⟩, hL'⟩, hib⟩, hig⟩ := hok
  refine keccakExactAt_of_paths hfind hr hp hw hes fun gs hgs p hpp hg hsub hat => ?_
  have hcb := add_one_holds (holds_of_paths hL hpp rfl hat)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
  rcases hgs with rfl | rfl
  · have h0 : σ cb ≠ 0 := fun h =>
      absurd ((hg _ (of_decide_eq_true (List.all_eq_true.mp hsub _ List.mem_cons_self))).1 h) (by simp)
    have hb : σ b ≠ 1 := fun h => h0 (by rw [hcb, h]; exact e_add_eq_zero_iff.mpr rfl)
    exact ⟨zeroState, by rw [hib]; rfl, hbig hb, fun h => absurd h (by simp [bigSpec, frameSpec])⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hsub
    have h0 : σ cb = 0 := (hg _ (of_decide_eq_true hsub.1)).2 rfl
    have h1 : σ cg ≠ 0 := fun h => absurd ((hg _ (of_decide_eq_true hsub.2)).1 h) (by simp)
    have hb : σ b = 1 := by rw [hcb] at h0; exact e_add_eq_zero_iff.mp h0
    have hcg := add_one_holds (holds_of_paths hL' hpp (by simp [hsub.1]) hat)
    have hg' : σ g ≠ 1 := fun h => h1 (by rw [hcg, h]; exact e_add_eq_zero_iff.mpr rfl)
    exact ⟨zeroState, by rw [hig]; rfl, hgrp hb hg', fun h => absurd h (by simp [grpSpec, frameSpec])⟩

/-- A loop helper's frame: its one path's chain. -/
noncomputable def loopSpec (fn : Fn) : ChainSpec := frameSpec (bodyPath fn.body 0)

/-- **A frame loop's body**: one path, its `KECCAK`s a frame continuing the token `t`. -/
noncomputable def frameLoopOk (fn : Fn) (t : V) : Bool :=
  retFlat fn.body && pathsOk fn.body [([], loopSpec fn)] && decide ((loopSpec fn).init = some t)

/-- **A frame loop's body is exact**: continuing the state `S` its token `t` names, its tokens naming its
states. -/
theorem keccakExactAt_loop {f : FnId} {fn : Fn} (hfind : coreProgram.find? f = some fn) {t : V}
    (hok : frameLoopOk fn t = true) {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ) {S : KeccakState}
    (hS : rd.TokenOf (σ t) S) (htok : (loopSpec fn).Tokens rd σ S) : KeccakExactAt coreProgram rd f σ := by
  simp only [frameLoopOk, Bool.and_eq_true] at hok
  obtain ⟨⟨hr, hp⟩, hi⟩ := hok
  refine keccakExactAt_of_paths hfind hr hp hw hes fun gs hgs _ _ _ _ _ => ?_
  rw [List.mem_singleton] at hgs
  subst hgs
  exact ⟨S, by rw [of_decide_eq_true hi]; exact hS, htok, fun h => absurd h (by simp [loopSpec, frameSpec])⟩

/-- The last claims' hash of a body's one path, over `m` cells. -/
noncomputable def lastSpec (fn : Fn) (m : ℕ) : ChainSpec := hashSpec (bodyPath fn.body 0) m

/-- **The last claims' function**: one path, its `KECCAK`s the hash of `m` cells, the digest returned. -/
noncomputable def lastOk (fn : Fn) (m : ℕ) : Bool :=
  retFlat fn.body && pathsOk fn.body [([], lastSpec fn m)] && (lastSpec fn m).shapeOk

/-- **The last claims' hash is exact**: continuing the state after the whole blocks `pre` (named by its token,
or `pre = []` when fresh), its tokens naming its states, returning the digest of `pre` and its cells. -/
theorem keccakExactAt_last {f : FnId} {fn : Fn} (hfind : coreProgram.find? f = some fn) {m : ℕ}
    (hok : lastOk fn m = true) {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ) {pre : List UInt8} {n : ℕ}
    (hpre : pre.length = rate * n)
    (hS : InitR rd ((lastSpec fn m).init.map σ) (absorbChunks n zeroState pre))
    (htok : (lastSpec fn m).Tokens rd σ (absorbChunks n zeroState pre))
    (hout : vs.map σ = digestCells (keccak256 (pre ++ cellsBytes ((lastSpec fn m).vals σ)))) :
    KeccakExactAt coreProgram rd f σ := by
  simp only [lastOk, Bool.and_eq_true] at hok
  obtain ⟨⟨hr, hp⟩, hsh⟩ := hok
  refine keccakExactAt_of_paths hfind hr hp hw hes fun gs hgs _ _ _ _ _ => ?_
  rw [List.mem_singleton] at hgs
  subst hgs
  exact ⟨_, hS, htok, fun hf => ChainSpec.lastOut_of_digest hf hsh (by simp [lastSpec, hashSpec]) hpre hout⟩

/-- Index of the specialization `k` of a last-claims function, fresh (`f = 1`) from `i1`, else from `i0`. -/
def lastFamIdx (i1 i0 k f : ℕ) : ℕ := (if f = 1 then i1 else i0) + k

/-- The specialization `k`, `f` of a last-claims function. -/
noncomputable def lastFamFn (i1 i0 k f : ℕ) : Fn := coreProgram.getD (lastFamIdx i1 i0 k f) default

/-- **A family of last-claims functions**: for each `k < G` and `f < 2`, the function at `lastFamIdx i1 i0 k f`
hashes `c k` cells (`lastOk`). -/
noncomputable def lastFamOk (i1 i0 G c : ℕ) : Bool :=
  decide (i1 + G ≤ coreProgram.length) && decide (i0 + G ≤ coreProgram.length) &&
    (List.range G).all fun k => (List.range 2).all fun f => lastOk (lastFamFn i1 i0 k f) (c * k)

/-- **Each specialization of a checked family of last-claims functions is exact** (`keccakExactAt_last`). -/
theorem keccakExactAt_lastFam {i1 i0 G c : ℕ} (hall : lastFamOk i1 i0 G c = true) {k f : ℕ} (hk : k < G)
    (hf : f < 2) {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (lastFamFn i1 i0 k f).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ) {pre : List UInt8}
    {n : ℕ} (hpre : pre.length = rate * n)
    (hS : InitR rd ((lastSpec (lastFamFn i1 i0 k f) (c * k)).init.map σ) (absorbChunks n zeroState pre))
    (htok : (lastSpec (lastFamFn i1 i0 k f) (c * k)).Tokens rd σ (absorbChunks n zeroState pre))
    (hout : vs.map σ = digestCells (keccak256 (pre ++ cellsBytes ((lastSpec (lastFamFn i1 i0 k f) (c * k)).vals σ)))) :
    KeccakExactAt coreProgram rd (lastFamIdx i1 i0 k f + 1) σ := by
  simp only [lastFamOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hall
  obtain ⟨⟨h1, h0⟩, hall⟩ := hall
  have hlt : lastFamIdx i1 i0 k f < coreProgram.length := by
    unfold lastFamIdx
    split <;> omega
  exact keccakExactAt_last (find_of_idx hlt) (hall k hk f hf) hw hes hpre hS htok hout

end
end LeanVM.Guest.B1.Digest
