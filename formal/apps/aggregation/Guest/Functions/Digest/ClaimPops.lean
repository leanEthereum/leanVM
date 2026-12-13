/-
  Guest.Functions.Digest.ClaimPops

  The entries every valid tree of `claim_list_digest` of honest shape pops: `list_split`'s split, then the claims in
  order, each its `CLAIM_CELLS` cells as the memory holds them.
-/

module

public import Guest.Functions.Digest.ClaimChainPlaced
public import Guest.Functions.Digest.ClaimDigestPlaced
public import Guest.Functions.Digest.ValidPops
public import Guest.Functions.Main.SpliceS
import Guest.Functions.Digest.Lists
import Guest.Functions.Common.MutePops
import Guest.Functions.Digest.Range
import Guest.Functions.Common.Find
import Guest.Memory.Straight
import Guest.ValRef
import Guest.Data.ValNames.claim_list_digest
import Guest.Data.ValNames.claim_list_chain
import Guest.Data.ValNames.claim_list_tail
import Guest.Data.ValNames.list_split
import Guest.Value.Bits
import Guest.Value.FieldBits
import Common.KernelRfl
import Mathlib.Tactic.Ring

/-!
# `claim_list_digest`'s pops

* `claimPop rd e k`: claim `k` of a table at `g^e`, its `CLAIM_CELLS` cells read off the memory;
* `splice_flatNE`: a run of atoms, calls and empty branches splices as its skeleton (`Main.spliceS`);
* `list_split_pops`: a valid `list_split` pops its returns (`signers_split`);
* `grp_pops`, `grp_pops_entry`: a frame loop of `m` claims from the counter `g^i` to `g^M` pops claims `m i ..< m M`;
* `clLast_pops`, `tail_pops`: `claim_list_last__L{k}` and `claim_list_tail` pop their `k` claims;
* `ch_valid_pops`: a valid tree of `claim_list_chain` on `n` claims of honest shape pops the `n` claims;
* `cl_valid_pops`: a valid tree of `claim_list_digest` on `n` claims of honest shape pops the split, then the claims.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.Budget (NodeHonest)
open LeanVM.Guest.Functions (flEvs)
open LeanVM.Guest.Functions.Main (spliceS)
open Common.Parameters

@[expose] public section

variable {rd : Reader}

/-! ## Claims and skeletons -/

/-- **Claim `k` of a table at `g^e`**: its `CLAIM_CELLS` cells as the memory holds them. -/
noncomputable def claimPop (rd : Reader) (e k : ℕ) : Pop :=
  ("claims", (List.range claimCells).map fun c => (rd (addressOfIndex (e + claimCells * k + c))).getD 0)

theorem claimPop_shift (e s k : ℕ) : claimPop rd (e + claimCells * s) k = claimPop rd e (s + k) := by
  unfold claimPop
  congr 2
  funext c
  congr 3
  ring

theorem map_claimPop_shift (e s a n : ℕ) :
    (List.range' a n).map (claimPop rd (e + claimCells * s)) = (List.range' (s + a) n).map (claimPop rd e) := by
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, claimPop_shift]
  congr 1
  omega

theorem range'_cat {α : Type} (g : ℕ → α) {s x t y : ℕ} (h : t = s + x) :
    (List.range' s x).map g ++ (List.range' t y).map g = (List.range' s (x + y)).map g := by
  subst h
  rw [← List.map_append, List.range'_append_1]

/-- A heap destination through `g^a` reads the words from `g^(a + off)`. -/
theorem words_heap (σ : Val) {p : V} {a : ℕ} (hp : σ p = gen ^ a) (off len : ℕ) :
    Dest.words rd σ (.heap p off len) =
      (List.range len).map fun c => (rd (addressOfIndex (a + (off + c)))).getD 0 := by
  simp only [Dest.words, hp, gen_pow_eq_ofK, Main.addr_ofK]

/-- A claim's hint at `p`, its cells from `CLAIM_CELLS k`. -/
def claimHint (p : V) (k : ℕ) : Option (String × Dest) := some ("claims", .heap p (claimCells * k) claimCells)

/-- **Claim hints at `g^e`, then a skeleton**: the claims `L`, then the skeleton's entries. -/
theorem spliceS_claims {σ : Val} {p : V} {e : ℕ} (hp : σ p = gen ^ e) (xs : List (Option (String × Dest)))
    (ks : List (List Pop)) :
    ∀ L : List ℕ, spliceS rd σ (L.map (claimHint p) ++ xs) ks = L.map (claimPop rd e) ++ spliceS rd σ xs ks
  | [] => rfl
  | k :: L => by
    rw [List.map_cons, List.cons_append, claimHint, spliceS, spliceS_claims hp xs ks L, List.map_cons,
      List.cons_append, words_heap σ hp, claimPop]
    congr 3
    funext c
    congr 3
    ring

/-- An atom, a call or a branch with empty arms. -/
def flatNE : Stmt → Bool
  | .atom _ => true
  | .call .. => true
  | .callIf .. => true
  | .ite _ [] [] => true
  | _ => false

/-- **A run of atoms, calls and empty branches splices as its skeleton.** -/
theorem splice_flatNE {σ : Val} : ∀ (l : List Stmt), l.all flatNE = true → ∀ ks : List (List Pop),
    splice rd σ (l.flatMap (flEvs σ)) ks = spliceS rd σ (l.filterMap Main.Stmt.popS) ks
  | [], _, _ => rfl
  | s :: l, h, ks => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons]
    match s, h.1 with
    | .atom a, _ =>
      rw [show flEvs σ (.atom a) = [.atom a] from rfl, List.singleton_append, splice, splice_flatNE l h.2]
      cases a with
      | hint x => cases x <;> rfl
      | _ => rfl
    | .call f args rets, _ =>
      show ks.headD [] ++ splice rd σ (l.flatMap (flEvs σ)) ks.tail = _
      rw [splice_flatNE l h.2]
      rfl
    | .callIf c f args, _ =>
      have e : ∀ es, splice rd σ (.inK c :: (if σ c = 0 then Ev.skip f args else .call f args []) :: es) ks =
          ks.headD [] ++ splice rd σ es ks.tail := fun es => by split <;> rfl
      show splice rd σ (.inK c :: (if σ c = 0 then Ev.skip f args else .call f args []) ::
        l.flatMap (flEvs σ)) ks = _
      rw [e, splice_flatNE l h.2]
      rfl
    | .ite c [] [], _ =>
      rw [show flEvs σ (.ite c [] []) = [.inK c] by simp [flEvs, Functions.atomsOf], List.singleton_append, splice,
        splice_flatNE l h.2]
      rfl

/-- The atoms of a run hold where its events do. -/
theorem atoms_hold_of {σ : Val} {l : List Stmt} (h : ∀ e ∈ l.flatMap (flEvs σ), e.Holds rd σ) :
    ∀ a ∈ atomsIn l, a.Holds rd σ := by
  intro a ha
  obtain ⟨s, hs, hsa⟩ := List.mem_filterMap.mp ha
  match s, hsa with
  | .atom a', rfl => exact h (.atom a') (List.mem_flatMap.mpr ⟨_, hs, List.mem_singleton_self _⟩)

theorem atomsIn_append (l l' : List Stmt) : atomsIn (l ++ l') = atomsIn l ++ atomsIn l' :=
  List.filterMap_append

/-! ## `list_split` -/

/-- `list_split`'s atoms. -/
noncomputable def lsAtoms : List Atom := (((atomsRet (fn% «list_split»).body).map Prod.fst).getD [])

theorem atomsRet_of {body : List Stmt} {vs : List V} (h : (atomsRet body).map Prod.snd = some vs) :
    atomsRet body = some (((atomsRet body).map Prod.fst).getD [], vs) := by
  cases e : atomsRet body with
  | none => rw [e] at h; exact absurd h (by simp)
  | some p => rw [e] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; rfl

theorem ls_find : coreProgram.find? fn_idx% «list_split» = some fn% «list_split» :=
  coreProgram_find?_nth (j := idx% «list_split») (f := fn% «list_split») (by kernel_rfl)

theorem ls_ok : (atomsRet (fn% «list_split»).body).map Prod.snd = some [.n (val% «list_split» "s9#0"),
      .n (val% «list_split» "s9#0[1]"), .n (val% «list_split» "s9#0[2]")] ∧
    lsAtoms.flatMap atomWit = [("signers_split", .stack [.n (val% «list_split» "split[0]"),
      .n (val% «list_split» "split[1]"), .n (val% «list_split» "split[2]")])] ∧
    lsAtoms.any (isCopyAt (.n (val% «list_split» "s9#0")) (.n (val% «list_split» "split[0]"))) = true ∧
    lsAtoms.any (isCopyAt (.n (val% «list_split» "s9#0[1]")) (.n (val% «list_split» "split[1]"))) = true ∧
    lsAtoms.any (isCopyAt (.n (val% «list_split» "s9#0[2]")) (.n (val% «list_split» "split[2]"))) = true := by
  decide +kernel

/-- **A valid `list_split` pops its returns.** -/
theorem list_split_pops {t : Tree} {args rets : List E} (hn : t.name = fn_idx% «list_split»)
    (hv : t.Valid coreProgram rd args rets) : t.pops coreProgram rd = [("signers_split", rets)] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ls_ok
  obtain ⟨σ, -, hr, hat, hp⟩ := valid_pops_atomsRet ls_find (atomsRet_of h0) hn hv
  rw [hp, flatMap_atom_pops, ← lsAtoms, h1, ← hr]
  simp only [List.map_cons, List.map_nil, Dest.words, copy_sound h2 hat, copy_sound h3 hat, copy_sound h4 hat]

/-! ## The frame loops -/

/-- A hint list's first heap pointer. -/
def heapOf : List (String × Dest) → V
  | (_, .heap p _ _) :: _ => p
  | _ => .n 0

/-- **A frame loop of `m` claims**: a loop helper of four parameters hinting `m` claims at `entries · x^(CLAIM_CELLS m)`,
`entries` its third. -/
noncomputable def grpPopsOk (fn : Fn) (f : FnId) (m : ℕ) : Bool :=
  loopShape fn f && decide (fn.params.length = 4) &&
    monoIs (loopAtoms fn) (heapOf ((loopAtoms fn).flatMap atomWit)) (V.n 2) (V.n 0) (claimCells * m) &&
    decide ((loopAtoms fn).flatMap atomWit = (List.range m).map fun k =>
      ("claims", Dest.heap (heapOf ((loopAtoms fn).flatMap atomWit)) (claimCells * k) claimCells))

/-- **A frame loop of `m` claims** from the counter `g^i` to `g^M` pops claims `m i ..< m M` of the table at
`g^e`. -/
theorem grp_pops {f : FnId} {fn : Fn} {m : ℕ} (hf : coreProgram.find? f = some fn) (hok : grpPopsOk fn f m = true)
    {M e : ℕ} (hM : M < 2 ^ 34) {chain : E} :
    ∀ d i (t : Tree) (rets : List E), i + 1 + d = M → t.name = f →
      t.Valid coreProgram rd [gen ^ i, gen ^ M, gen ^ e, chain] rets →
      t.pops coreProgram rd = (List.range' (m * i) (m * (M - i))).map (claimPop rd e) := by
  simp only [grpPopsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hshape, hlen4⟩, hmE⟩, hw⟩ := hok
  have hpar : fn.params = [V.n 0, V.n 1, V.n 2, V.n 3] := by
    simp only [loopShape, Bool.and_eq_true, decide_eq_true_eq] at hshape
    rw [hshape.1.2, hlen4]; rfl
  have hown : ∀ i (σ : Val), σ (V.n 0) = gen ^ i → σ (V.n 2) = gen ^ e → (∀ a ∈ loopAtoms fn, a.Holds rd σ) →
      (loopAtoms fn).flatMap (Atom.pops rd σ) = (List.range' (m * i) m).map (claimPop rd e) := by
    intro i σ h0 h3 hat
    have hE : σ (heapOf ((loopAtoms fn).flatMap atomWit)) = gen ^ (e + claimCells * m * i) := by
      rw [monoIs_sound hmE hat, h3, h0, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [flatMap_atom_pops, hw, List.map_map, List.range'_eq_map_range, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, words_heap σ hE, claimPop]
    congr 2
    funext c
    congr 3
    ring
  intro d
  induction d with
  | zero =>
    intro i t rets hi hn hv
    obtain ⟨σ, h0, hps, hat, h⟩ := valid_pops_loop hf hshape hn hv
    rw [hpar] at hps
    simp only [List.tail_cons, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hps
    rcases h with ⟨-, hp⟩ | ⟨hne, -⟩
    · rw [hp, hown i σ h0 hps.2.1 hat, show M - i = 1 by omega, Nat.mul_one]
    · exact absurd (e_add_eq_zero_iff.mpr (by rw [← pow_succ, show i + 1 = M by omega]; rfl)) hne
  | succ d ih =>
    intro i t rets hi hn hv
    obtain ⟨σ, h0, hps, hat, h⟩ := valid_pops_loop hf hshape hn hv
    rw [hpar] at hps
    simp only [List.tail_cons, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hps
    rcases h with ⟨h0', -⟩ | ⟨-, t', hn', hv', hp⟩
    · have := gen_pow_inj' (a := i + 1) (b := M) (by omega) hM
        (by rw [pow_succ]; exact e_add_eq_zero_iff.mp h0')
      omega
    · rw [← pow_succ] at hv'
      rw [hp, hown i σ h0 hps.2.1 hat, ih (i + 1) t' [] (by omega) hn' hv', ← List.map_append,
        show m * (i + 1) = m * i + m by ring, List.range'_append_1,
        show m * (M - i) = m + m * (M - (i + 1)) by
          rw [show M - i = M - (i + 1) + 1 by omega]; ring]

/-- **A frame loop entered at `g^s`** (`callIf`, taken when `M ≠ s`), or skipped: claims `m s ..< m M`. -/
theorem grp_pops_entry {f : FnId} {fn : Fn} {m : ℕ} (hf : coreProgram.find? f = some fn)
    (hok : grpPopsOk fn f m = true) {s M e : ℕ} (hs : s ≤ M) (hM : M < 2 ^ 34) {chain : E} {t : Tree}
    (hn : t.name = f) (hv : M ≠ s → t.Valid coreProgram rd [gen ^ s, gen ^ M, gen ^ e, chain] [])
    (hph : M = s → ∃ g σ', t = .phantom g σ') :
    t.pops coreProgram rd = (List.range' (m * s) (m * (M - s))).map (claimPop rd e) := by
  by_cases h0 : M = s
  · obtain ⟨g, σ', rfl⟩ := hph h0
    rw [h0, Nat.sub_self, Nat.mul_zero, Tree.pops]
    rfl
  · exact grp_pops hf hok hM (M - s - 1) s t [] (by omega) hn (hv h0)

theorem lp_find0 : coreProgram.find? fn_idx% «claim_list_chain_loop0» = some fn% «claim_list_chain_loop0» :=
  coreProgram_find?_nth (j := idx% «claim_list_chain_loop0») (f := fn% «claim_list_chain_loop0») (by kernel_rfl)

theorem lp_find1 : coreProgram.find? fn_idx% «claim_list_chain_loop1» = some fn% «claim_list_chain_loop1» :=
  coreProgram_find?_nth (j := idx% «claim_list_chain_loop1») (f := fn% «claim_list_chain_loop1») (by kernel_rfl)

theorem lp_ok : grpPopsOk (fn% «claim_list_chain_loop0») fn_idx% «claim_list_chain_loop0» claimBig = true ∧
    grpPopsOk (fn% «claim_list_chain_loop1») fn_idx% «claim_list_chain_loop1» claimGroup = true := by
  decide +kernel

/-! ## The last claims -/

/-- `claim_list_last__L{k}`: two parameters, its witness hints the `k` claims at its second. -/
def lastPopsOk (k : ℕ) (fn : Fn) : Bool :=
  match fn.params with
  | [_, b] => decide (((atomsRet fn.body).map fun p => p.1.flatMap atomWit) =
      some ((List.range k).map fun j => ("claims", Dest.heap b (claimCells * j) claimCells)))
  | _ => false

theorem cl_find : ∀ k < claimGroup, ∃ fn, coreProgram.find? (clNames.getD k 0) = some fn ∧
    lastPopsOk k fn = true := by
  have h0 := find_run (l := clNames) (j0 := idx% «claim_list_last__L0») (n := claimGroup) (by decide +kernel)
  have k0 : ∀ k < claimGroup, lastPopsOk k (coreProgram.getD (idx% «claim_list_last__L0» + k) default) = true := by
    decide +kernel
  exact fun k hk => ⟨_, h0 k hk, k0 k hk⟩

/-- **`claim_list_last__L{k}`** called on `[sp, g^e]` pops claims `0 ..< k` of the table at `g^e`. -/
theorem clLast_pops {k : ℕ} (hk : k < claimGroup) {t : Tree} {sp : E} {e : ℕ} {rets : List E}
    (hn : t.name = clNames.getD k 0) (hv : t.Valid coreProgram rd [sp, gen ^ e] rets) :
    t.pops coreProgram rd = (List.range' 0 k).map (claimPop rd e) := by
  obtain ⟨fn, hfd, hok⟩ := cl_find k hk
  unfold lastPopsOk at hok
  split at hok
  · rename_i a b hpar
    simp only [decide_eq_true_eq] at hok
    cases e' : atomsRet fn.body with
    | none => rw [e'] at hok; exact absurd hok (by simp)
    | some p =>
      obtain ⟨as, vs⟩ := p
      rw [e'] at hok
      simp only [Option.map_some, Option.some.injEq] at hok
      obtain ⟨σ, hp, -, -, hpops⟩ := valid_pops_atomsRet hfd e' hn hv
      rw [hpar] at hp
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
      rw [hpops, flatMap_atom_pops, hok, List.map_map, List.range'_eq_map_range, List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, words_heap σ hp.2, claimPop, Nat.zero_add]
      congr 2
      funext c
      congr 3
      ring
  · exact absurd hok (by simp)

/-! ## `claim_list_tail` -/

theorem tail_find : coreProgram.find? fn_idx% «claim_list_tail» = some fn% «claim_list_tail» :=
  coreProgram_find?_nth (j := idx% «claim_list_tail») (f := fn% «claim_list_tail») (by kernel_rfl)

/-- `claim_list_tail`'s parameters: the state, the block, the rest. -/
abbrev tlPar : List V :=
  [.n (val% «claim_list_tail» "state"), .n (val% «claim_list_tail» "blk"), .n (val% «claim_list_tail» "rest")]

/-- `claim_list_tail`'s body: the dispatch on the rest to `claim_list_last__L{k}`, two copies, the return. -/
noncomputable def tlBody : List Stmt :=
  [] ++ .dispatch (.n (val% «claim_list_tail» "rest")) clNames
      [.n (val% «claim_list_tail» "state"), .n (val% «claim_list_tail» "blk")]
      [.n (val% «claim_list_tail» "s0#0"), .n (val% «claim_list_tail» "s0#0[1]")] ::
    ([.atom (.copy (.n (val% «claim_list_tail» "s1#0")) (.n (val% «claim_list_tail» "s0#0"))),
      .atom (.copy (.n (val% «claim_list_tail» "s1#0[1]")) (.n (val% «claim_list_tail» "s0#0[1]")))] ⧺
      [.ret [.n (val% «claim_list_tail» "s1#0"), .n (val% «claim_list_tail» "s1#0[1]")]])

theorem tail_shape : (fn% «claim_list_tail»).params = tlPar ∧ (fn% «claim_list_tail»).body = tlBody := by
  refine ⟨?_, ?_⟩ <;> kernel_rfl

theorem tl_names : ∀ r < claimGroup, clNames[r]! = clNames.getD r 0 := by
  decide +kernel

theorem tail_noWit : Stmt.noWitList tlBody = true := by decide +kernel

/-- **`claim_list_tail`** called on `[sp, g^e, g^r]`, `r < CLAIM_GROUP`, pops claims `0 ..< r` of the table at
`g^e`: its dispatch's `claim_list_last__L{r}`'s. -/
theorem tail_pops {r : ℕ} (hr : r < claimGroup) {t : Tree} {sp : E} {e : ℕ} {rets : List E}
    (hn : t.name = fn_idx% «claim_list_tail») (hv : t.Valid coreProgram rd [sp, gen ^ e, gen ^ r] rets) :
    t.pops coreProgram rd = (List.range' 0 r).map (claimPop rd e) := by
  obtain ⟨hpar, hbody⟩ := tail_shape
  cases t with
  | phantom _ _ => exact hv.elim
  | node g σ bufs ks =>
    obtain rfl : g = fn_idx% «claim_list_tail» := hn
    rw [valid_pops_noWit tail_find (by rw [hbody]; exact tail_noWit) hv]
    obtain ⟨fn', hf', hp, es, vs, hw, -, -, hk⟩ := hv
    rw [tail_find] at hf'
    obtain rfl := Option.some.inj hf'
    rw [hpar] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨-, h1, h2⟩ := hp
    have hw2 := walk_dispatch σ []
      [.atom (.copy (.n (val% «claim_list_tail» "s1#0")) (.n (val% «claim_list_tail» "s0#0"))),
      .atom (.copy (.n (val% «claim_list_tail» "s1#0[1]")) (.n (val% «claim_list_tail» "s0#0[1]")))] rfl rfl
      (.n (val% «claim_list_tail» "rest")) clNames
      [.n (val% «claim_list_tail» "state"), .n (val% «claim_list_tail» "blk")]
      [.n (val% «claim_list_tail» "s0#0"), .n (val% «claim_list_tail» "s0#0[1]")]
      [.n (val% «claim_list_tail» "s1#0"), .n (val% «claim_list_tail» "s1#0[1]")] (i := r)
      (by simp [clNames]; omega) (by simp [clNames]) (by rw [h2, gen_pow_eq_ofK])
    rw [hbody, tlBody, hw2] at hw
    obtain ⟨rfl, -⟩ := Out.ret.inj hw
    obtain ⟨k, rfl⟩ : ∃ k, ks = [k] := by
      match ks, hk with
      | [k], _ => exact ⟨k, rfl⟩
    obtain ⟨hnk, hvk, -⟩ := hk
    simp only [ite_true] at hvk
    have hvk' : k.Valid coreProgram rd
        [σ (.n (val% «claim_list_tail» "state")), σ (.n (val% «claim_list_tail» "blk"))]
        [σ (.n (val% «claim_list_tail» "s0#0")), σ (.n (val% «claim_list_tail» "s0#0[1]"))] := hvk
    rw [h1] at hvk'
    rw [Tree.popsKids, Tree.popsKids, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact clLast_pops hr (by rw [hnk]; exact tl_names r hr) hvk'

/-! ## `claim_list_chain` -/

theorem chPre_pops : chPre.all flatNE = true ∧ chPre.filterMap Main.Stmt.popS = [none, none, none] := by
  decide +kernel

/-- The words `claim_list_chain`'s run computes before its calls. -/
theorem chPre_atoms : monoIs (atomsIn chPre) (.n (val% «claim_list_chain» "mid_entries"))
      (.n (val% «claim_list_chain» "entries_ptr")) (.n (val% «claim_list_chain» "bigs")) (claimCells * claimBig) = true ∧
    (monoOf (atomsIn chPre) 40 (.n (val% «claim_list_chain» "s6#17"))).isPerm
      (.n (val% «claim_list_chain» "entries_ptr") ::
        List.replicate (claimCells * claimBig) (.n (val% «claim_list_chain» "bigs")) ++
        List.replicate (claimCells * claimGroup) (.n (val% «claim_list_chain» "groups"))) = true := by
  decide +kernel

/-- **A valid tree of `claim_list_chain` on `n` claims at `g^eP`, of honest shape,** pops the `n` claims of the table
at `g^eP`. -/
theorem ch_valid_pops {n eP : ℕ} (hn : n < 2 ^ 23) {t : Tree} {as rets : List E}
    (hv : t.Valid coreProgram rd (gen ^ eP :: as) rets) (hH : chHonest n t) :
    t.pops coreProgram rd = (List.range n).map (claimPop rd eP) := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, -⟩ := hH
  obtain ⟨hb, hg, hr, -, h1, h2⟩ := hQ
  obtain ⟨fn', hf', hp, es, vs, hw, -, hes, hk⟩ := hv
  rw [ch_find] at hf'
  obtain rfl := Option.some.inj hf'
  have hw' := hw
  rw [ch_walk] at hw'
  obtain ⟨rfl, -⟩ := Out.ret.inj hw'
  rw [hcs _ _ _ ch_find hw] at hk
  rw [Tree.pops_node ch_find hw]
  have h0e : σ (.n (val% «claim_list_chain» "entries_ptr")) = gen ^ eP := by
    rw [ch_params] at hp
    exact (List.cons.inj hp).1
  obtain ⟨f0, q0⟩ := chPre_pops
  obtain ⟨m0, m1⟩ := chPre_atoms
  set a := bigsOf n with ha
  set b := groupsOf n with hb'
  set r := n % claimGroup with hr'
  have hn' : n = claimBig * a + claimGroup * b + r := by
    simp only [ha, hb', hr', bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hr17 : r < claimGroup := Nat.mod_lt _ (by norm_num)
  have hpre : ∀ a' ∈ atomsIn chPre, a'.Holds rd σ := atoms_hold_of hes
  have hmid : σ (.n (val% «claim_list_chain» "mid_entries")) = gen ^ (eP + claimCells * (claimBig * a)) := by
    rw [monoIs_sound m0 hpre, h0e, hb, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  have htail : σ (.n (val% «claim_list_chain» "s6#17")) =
      gen ^ (eP + claimCells * (claimBig * a + claimGroup * b)) := by
    rw [mono_sound hpre 40, (List.isPerm_iff.mp m1).map σ |>.prod_eq]
    simp only [List.map_cons, List.map_append, List.map_replicate, List.prod_cons, List.prod_append,
      List.prod_replicate, h0e, hb, hg, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  obtain ⟨o0, o1⟩ := lp_ok
  rw [splice_flatNE _ f0, q0]
  simp only [chCalls] at hk
  obtain ⟨k1, k2, k3, rfl⟩ : ∃ k1 k2 k3, ks = [k1, k2, k3] := by
    have := kidsValid_len hk
    simp only [List.length_cons, List.length_nil] at this
    match ks, this with
    | [k1, k2, k3], _ => exact ⟨k1, k2, k3, rfl⟩
  obtain ⟨hn1, hv1, hn2, hv2, hn3, hv3, -⟩ := hk
  simp only [ite_true] at hv3
  have p1 : k1.pops coreProgram rd = (List.range' (claimBig * 0) (claimBig * (a - 0))).map (claimPop rd eP) :=
    grp_pops_entry lp_find0 o0 (s := 0) (M := a) (by omega) (by simp only [ha, bigsOf]; omega) hn1
      (fun h => by
        rw [ite_eq_left (decide_eq_true h)] at hv1
        have hv1' : k1.Valid coreProgram rd [σ (.n (val% «claim_list_chain» "s2#2")),
            σ (.n (val% «claim_list_chain» "bigs")), σ (.n (val% «claim_list_chain» "entries_ptr")),
            σ (.n (val% «claim_list_chain» "chain"))] [] := hv1
        rwa [h1, hb, h0e, ← pow_zero gen] at hv1')
      (fun h => by
        rw [ite_eq_right (fun h' => (of_decide_eq_true h') h)] at hv1
        exact hv1.1)
  have p2 : k2.pops coreProgram rd = (List.range' (claimBig * a) (claimGroup * b)).map (claimPop rd eP) := by
    rw [← Nat.add_zero (claimBig * a), ← map_claimPop_shift, ← Nat.mul_zero claimGroup, ← Nat.sub_zero b]
    refine grp_pops_entry lp_find1 o1 (s := 0) (M := b) (chain := σ (.n (val% «claim_list_chain» "mid")))
      (by omega) (by simp only [hb', groupsOf]; omega) hn2 (fun h => ?_) (fun h => ?_)
    · rw [ite_eq_left (decide_eq_true h)] at hv2
      have hv2' : k2.Valid coreProgram rd [σ (.n (val% «claim_list_chain» "s5#2")),
          σ (.n (val% «claim_list_chain» "groups")), σ (.n (val% «claim_list_chain» "mid_entries")),
          σ (.n (val% «claim_list_chain» "mid"))] [] := hv2
      rwa [h2, hg, hmid, ← pow_zero gen] at hv2'
    · rw [ite_eq_right (fun h' => (of_decide_eq_true h') h)] at hv2
      exact hv2.1
  have p3 : k3.pops coreProgram rd = (List.range' (claimBig * a + claimGroup * b) r).map (claimPop rd eP) := by
    rw [← Nat.add_zero (claimBig * a + claimGroup * b), ← map_claimPop_shift]
    have hv3' : k3.Valid coreProgram rd [σ (.n (val% «claim_list_chain» "s6#7")),
        σ (.n (val% «claim_list_chain» "s6#17")), σ (.n (val% «claim_list_chain» "rest"))]
        [σ (.n (val% «claim_list_chain» "d0")), σ (.n (val% «claim_list_chain» "d1"))] := hv3
    rw [htail, hr] at hv3'
    exact tail_pops hr17 hn3 hv3'
  rw [Tree.popsKids, Tree.popsKids, Tree.popsKids, Tree.popsKids]
  simp only [spliceS, List.headD_cons, List.tail_cons, List.append_nil]
  rw [p1, p2, p3, Nat.mul_zero, Nat.sub_zero, ← List.append_assoc,
    range'_cat _ (by simp only [claimBig]; omega), range'_cat _ (by simp only [claimBig, claimGroup]; omega),
    List.range_eq_range']
  exact congrArg (fun m => (List.range' 0 m).map (claimPop rd eP)) (by simp only [claimBig, claimGroup] at hn' ⊢; omega)

/-! ## `claim_list_digest` -/

theorem cd_params : (fn% «claim_list_digest»).params =
    [.n (val% «claim_list_digest» "entries_ptr"), .n (val% «claim_list_digest» "n_g")] := by
  kernel_rfl

theorem cl_noWit : Stmt.noWitList (Fn.body fn% «claim_list_digest») = true := by decide +kernel

/-- **A valid tree of `claim_list_digest` on `n` claims at `g^eP`, of honest shape,** pops the split, then the `n`
claims of the table at `g^eP`. -/
theorem cl_valid_pops {n eP : ℕ} (hn : n < 2 ^ 23) {t : Tree} {rets : List E}
    (hv : t.Valid coreProgram rd [gen ^ eP, gen ^ n] rets)
    (hH : NodeHonest coreProgram fn_idx% «claim_list_digest» (clQ n) (clCalls n) (clBufs n) (clTs n) t) :
    t.pops coreProgram rd = (if n = 0 then [] else [("signers_split", [gen ^ bigsOf n, gen ^ groupsOf n,
      gen ^ (n % claimGroup)])]) ++ (List.range n).map (claimPop rd eP) := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, hT⟩ := hH
  rw [valid_pops_noWit cd_find cl_noWit hv]
  obtain ⟨fn', hf', hp0, es, vs, hw, -, -, hk⟩ := hv
  rw [cd_find] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hcs _ es vs cd_find hw] at hk
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [clCalls, ↓reduceIte] at hk
    cases ks with
    | nil => rfl
    | cons _ _ => exact hk.elim
  · obtain ⟨h12, h13, h14⟩ := hQ.2.1 (by omega)
    have h0 : σ (.n (val% «claim_list_digest» "entries_ptr")) = gen ^ eP := by
      rw [cd_params] at hp0
      exact (List.cons.inj hp0).1
    rw [clCalls, ite_eq_right (by omega)] at hk
    rw [clCalls, ite_eq_right (by omega)] at hT
    obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
      have := kidsValid_len hk
      simp only [List.length_cons, List.length_nil] at this
      match ks, this with
      | [k1, k2], _ => exact ⟨k1, k2, rfl⟩
    obtain ⟨hn1', hv1, hn2', hv2, -⟩ := hk
    have p1 : k1.pops coreProgram rd = [("signers_split", [gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)])] := by
      have hv1' : k1.Valid coreProgram rd [σ (.n (val% «claim_list_digest» "n_g"))]
          [σ (.n (val% «claim_list_digest» "bigs")), σ (.n (val% «claim_list_digest» "groups")),
            σ (.n (val% «claim_list_digest» "rest"))] := hv1
      rw [list_split_pops hn1' hv1', h12, h13, h14]
    have p2 : k2.pops coreProgram rd = (List.range n).map (claimPop rd eP) := by
      have hv2' : k2.Valid coreProgram rd (σ (.n (val% «claim_list_digest» "entries_ptr")) ::
          [σ (.n (val% «claim_list_digest» "n_g")), σ (.n (val% «claim_list_digest» "bigs")),
            σ (.n (val% «claim_list_digest» "groups")), σ (.n (val% «claim_list_digest» "rest"))])
          [σ (.n (val% «claim_list_digest» "d0")), σ (.n (val% «claim_list_digest» "d1"))] := hv2
      rw [h0] at hv2'
      exact ch_valid_pops hn hv2' (hT.2.1 rfl)
    rw [Tree.popsKids, Tree.popsKids, Tree.popsKids, p1, p2, ite_eq_right (by omega)]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]

end
end LeanVM.Guest.Functions.Digest
