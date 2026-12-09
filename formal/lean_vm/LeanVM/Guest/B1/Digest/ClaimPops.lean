/-
  LeanVM.Guest.B1.Digest.ClaimPops

  The entries every valid tree of `claim_list_digest` of honest shape pops: `list_split`'s split, then the claims in
  order, each its `CLAIM_CELLS` cells as the memory holds them.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimChainPlaced
public import LeanVM.Guest.B1.Digest.ClaimDigestPlaced
public import LeanVM.Guest.B1.Digest.ValidPops
public import LeanVM.Guest.B1.Main.SpliceS
import LeanVM.Guest.B1.Digest.Lists
import LeanVM.Guest.B1.Common.MutePops
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.claim_list_digest
import LeanVM.Guest.Data.ValNames.claim_list_chain
import LeanVM.Guest.Data.ValNames.«claim_list_tail__L»
import LeanVM.Guest.Data.ValNames.list_split
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# `claim_list_digest`'s pops

* `claimPop rd e k`: claim `k` of a table at `g^e`, its `CLAIM_CELLS` cells read off the memory;
* `splice_flatNE`: a run of atoms, calls and empty branches splices as its skeleton (`Main.spliceS`);
* `list_split_pops`: a valid `list_split` pops its returns (`signers_split`);
* `grp_pops`, `grp_pops_entry`: a frame loop of `m` claims from the counter `g^i` to `g^M` pops claims `m i ..< m M`;
* `clLast_pops`, `tail_pops`: `claim_list_last__L{k}_L{f}` and `claim_list_tail__L{f}` pop their `k` claims;
* `ch_valid_pops`: a valid tree of `claim_list_chain` on `n` claims of honest shape pops the `n` claims;
* `cl_valid_pops`: a valid tree of `claim_list_digest` on `n` claims of honest shape pops the split, then the claims.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.Budget (NodeHonest)
open LeanVM.Guest.B1 (flEvs)
open LeanVM.Guest.B1.Main (spliceS)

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

theorem range'_zero_append (m k : ℕ) : List.range' 0 m ++ List.range' m k = List.range' 0 (m + k) := by
  simpa using List.range'_append_1 (s := 0) (m := m) (n := k)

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
      rw [show flEvs σ (.ite c [] []) = [.inK c] by simp [flEvs, B1.atomsOf], List.singleton_append, splice,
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

/-- **A frame loop of `m` claims**: a loop helper of four parameters hinting `m` claims at `entries · x^(CLAIM_CELLS m)`. -/
noncomputable def grpPopsOk (fn : Fn) (f : FnId) (m : ℕ) : Bool :=
  loopShape fn f && decide (fn.params.length = 4) &&
    monoIs (loopAtoms fn) (heapOf ((loopAtoms fn).flatMap atomWit)) (V.n 3) (V.n 0) (claimCells * m) &&
    decide ((loopAtoms fn).flatMap atomWit = (List.range m).map fun k =>
      ("claims", Dest.heap (heapOf ((loopAtoms fn).flatMap atomWit)) (claimCells * k) claimCells))

/-- **A frame loop of `m` claims** from the counter `g^i` to `g^M` pops claims `m i ..< m M` of the table at
`g^e`. -/
theorem grp_pops {f : FnId} {fn : Fn} {m : ℕ} (hf : coreProgram.find? f = some fn) (hok : grpPopsOk fn f m = true)
    {M e : ℕ} (hM : M < 2 ^ 34) {chain : E} :
    ∀ d i (t : Tree) (rets : List E), i + 1 + d = M → t.name = f →
      t.Valid coreProgram rd [gen ^ i, gen ^ M, chain, gen ^ e] rets →
      t.pops coreProgram rd = (List.range' (m * i) (m * (M - i))).map (claimPop rd e) := by
  simp only [grpPopsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hshape, hlen4⟩, hmE⟩, hw⟩ := hok
  have hpar : fn.params = [V.n 0, V.n 1, V.n 2, V.n 3] := by
    simp only [loopShape, Bool.and_eq_true, decide_eq_true_eq] at hshape
    rw [hshape.1.2, hlen4]; rfl
  have hown : ∀ i (σ : Val), σ (V.n 0) = gen ^ i → σ (V.n 3) = gen ^ e → (∀ a ∈ loopAtoms fn, a.Holds rd σ) →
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
    · rw [hp, hown i σ h0 hps.2.2 hat, show M - i = 1 by omega, Nat.mul_one]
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
      rw [hp, hown i σ h0 hps.2.2 hat, ih (i + 1) t' [] (by omega) hn' hv', ← List.map_append,
        show m * (i + 1) = m * i + m by ring, List.range'_append_1,
        show m * (M - i) = m + m * (M - (i + 1)) by
          rw [show M - i = M - (i + 1) + 1 by omega]; ring]

/-- **A frame loop entered at `g^s`** (`callIf`, taken when `M ≠ s`), or skipped: claims `m s ..< m M`. -/
theorem grp_pops_entry {f : FnId} {fn : Fn} {m : ℕ} (hf : coreProgram.find? f = some fn)
    (hok : grpPopsOk fn f m = true) {s M e : ℕ} (hs : s ≤ M) (hM : M < 2 ^ 34) {chain : E} {t : Tree}
    (hn : t.name = f) (hv : M ≠ s → t.Valid coreProgram rd [gen ^ s, gen ^ M, chain, gen ^ e] [])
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

theorem lp_find2 : coreProgram.find? fn_idx% «claim_list_chain_loop2» = some fn% «claim_list_chain_loop2» :=
  coreProgram_find?_nth (j := idx% «claim_list_chain_loop2») (f := fn% «claim_list_chain_loop2») (by kernel_rfl)

theorem lp_ok : grpPopsOk (fn% «claim_list_chain_loop0») fn_idx% «claim_list_chain_loop0» claimGroup = true ∧
    grpPopsOk (fn% «claim_list_chain_loop1») fn_idx% «claim_list_chain_loop1» claimBig = true ∧
    grpPopsOk (fn% «claim_list_chain_loop2») fn_idx% «claim_list_chain_loop2» claimGroup = true := by
  decide +kernel

/-! ## The last claims -/

/-- `claim_list_last__L{k}_L{f}`: two parameters, its witness hints the `k` claims at its second. -/
def lastPopsOk (k : ℕ) (fn : Fn) : Bool :=
  match fn.params with
  | [_, b] => decide (((atomsRet fn.body).map fun p => p.1.flatMap atomWit) =
      some ((List.range k).map fun j => ("claims", Dest.heap b (claimCells * j) claimCells)))
  | _ => false

theorem cl_find : ∀ i < 2 * claimGroup, ∃ fn, coreProgram.find? (clNames.getD i 0) = some fn ∧
    lastPopsOk (i % claimGroup) fn = true := by
  have h0 := find_run (l := clNames) (j0 := idx% «claim_list_last__L0_L0») (n := claimGroup) (by decide +kernel)
  have h1 := find_run (l := clNames.drop claimGroup) (j0 := idx% «claim_list_last__L0_L1») (n := claimGroup)
    (by decide +kernel)
  have k0 : ∀ k < claimGroup, lastPopsOk k (coreProgram.getD (idx% «claim_list_last__L0_L0» + k) default) = true ∧
      lastPopsOk k (coreProgram.getD (idx% «claim_list_last__L0_L1» + k) default) = true := by
    decide +kernel
  intro i hi
  by_cases hi0 : i < claimGroup
  · exact ⟨_, h0 i hi0, by rw [Nat.mod_eq_of_lt hi0]; exact (k0 i hi0).1⟩
  · have hk : i - claimGroup < claimGroup := by omega
    refine ⟨_, ?_, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hk]; exact (k0 _ hk).2⟩
    rw [← h1 _ hk, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
      show claimGroup + (i - claimGroup) = i by omega]

/-- **`claim_list_last__L{k}_L{f}`** called on `[sp, g^e]` pops claims `0 ..< k` of the table at `g^e`. -/
theorem clLast_pops {k f : ℕ} (hk : k < claimGroup) (hf : f < 2) {t : Tree} {sp : E} {e : ℕ} {rets : List E}
    (hn : t.name = clNames.getD (claimGroup * f + k) 0) (hv : t.Valid coreProgram rd [sp, gen ^ e] rets) :
    t.pops coreProgram rd = (List.range' 0 k).map (claimPop rd e) := by
  obtain ⟨fn, hfd, hok⟩ := cl_find (claimGroup * f + k) (by rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> omega)
  rw [show (claimGroup * f + k) % claimGroup = k by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]] at hok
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

theorem tail_find0 : coreProgram.find? fn_idx% «claim_list_tail__L0» = some fn% «claim_list_tail__L0» :=
  coreProgram_find?_nth (j := idx% «claim_list_tail__L0») (f := fn% «claim_list_tail__L0») (by kernel_rfl)

theorem tail_find1 : coreProgram.find? fn_idx% «claim_list_tail__L1» = some fn% «claim_list_tail__L1» :=
  coreProgram_find?_nth (j := idx% «claim_list_tail__L1») (f := fn% «claim_list_tail__L1») (by kernel_rfl)

/-- `claim_list_tail__L{f}`'s parameters: the state, the block, the rest. -/
abbrev tlPar : List V :=
  [.n (valf% «claim_list_tail» "state"), .n (valf% «claim_list_tail» "blk"), .n (valf% «claim_list_tail» "rest")]

/-- `claim_list_tail__L{f}`'s body: the dispatch on the rest to `claim_list_last__L{k}_L{f}`, two copies, the
return. -/
noncomputable def tlBody (f : ℕ) : List Stmt :=
  [] ++ .dispatch (.n (valf% «claim_list_tail» "rest")) ((clNames.drop (claimGroup * f)).take claimGroup)
      [.n (valf% «claim_list_tail» "state"), .n (valf% «claim_list_tail» "blk")]
      [.n (valf% «claim_list_tail» "s0#0"), .n (valf% «claim_list_tail» "s0#0[1]")] ::
    ([.atom (.copy (.n (valf% «claim_list_tail» "s1#0")) (.n (valf% «claim_list_tail» "s0#0"))),
      .atom (.copy (.n (valf% «claim_list_tail» "s1#0[1]")) (.n (valf% «claim_list_tail» "s0#0[1]")))] ⧺
      [.ret [.n (valf% «claim_list_tail» "s1#0"), .n (valf% «claim_list_tail» "s1#0[1]")]])

theorem tail_shape : (fn% «claim_list_tail__L0»).params = tlPar ∧ (fn% «claim_list_tail__L0»).body = tlBody 0 ∧
    (fn% «claim_list_tail__L1»).params = tlPar ∧ (fn% «claim_list_tail__L1»).body = tlBody 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl

theorem tl_names : ∀ f < 2, ∀ r < claimGroup,
    ((clNames.drop (claimGroup * f)).take claimGroup)[r]! = clNames.getD (claimGroup * f + r) 0 := by
  decide +kernel

theorem tail_noWit : Stmt.noWitList (tlBody 0) = true ∧ Stmt.noWitList (tlBody 1) = true := by decide +kernel

/-- **`claim_list_tail__L{f}`** called on `[sp, g^e, g^r]`, `r < CLAIM_GROUP`, pops claims `0 ..< r` of the table
at `g^e`: its dispatch's `claim_list_last__L{r}_L{f}`'s. -/
theorem tail_pops {f r : ℕ} (hf : f < 2) (hr : r < claimGroup) {tf : FnId} {fn : Fn}
    (hfd : coreProgram.find? tf = some fn) (hpar : fn.params = tlPar) (hbody : fn.body = tlBody f) {t : Tree}
    {sp : E} {e : ℕ} {rets : List E} (hn : t.name = tf) (hv : t.Valid coreProgram rd [sp, gen ^ e, gen ^ r] rets) :
    t.pops coreProgram rd = (List.range' 0 r).map (claimPop rd e) := by
  have hnw : Stmt.noWitList fn.body = true := by
    rw [hbody]; rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl
    exacts [tail_noWit.1, tail_noWit.2]
  cases t with
  | phantom _ _ => exact hv.elim
  | node g σ bufs ks =>
    obtain rfl : g = tf := hn
    rw [valid_pops_noWit hfd hnw hv]
    obtain ⟨fn', hf', hp, es, vs, hw, -, -, hk⟩ := hv
    rw [hfd] at hf'
    obtain rfl := Option.some.inj hf'
    rw [hpar] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨-, h1, h2⟩ := hp
    have hw2 := walk_dispatch σ []
      [.atom (.copy (.n (valf% «claim_list_tail» "s1#0")) (.n (valf% «claim_list_tail» "s0#0"))),
      .atom (.copy (.n (valf% «claim_list_tail» "s1#0[1]")) (.n (valf% «claim_list_tail» "s0#0[1]")))] rfl rfl
      (.n (valf% «claim_list_tail» "rest")) ((clNames.drop (claimGroup * f)).take claimGroup)
      [.n (valf% «claim_list_tail» "state"), .n (valf% «claim_list_tail» "blk")]
      [.n (valf% «claim_list_tail» "s0#0"), .n (valf% «claim_list_tail» "s0#0[1]")]
      [.n (valf% «claim_list_tail» "s1#0"), .n (valf% «claim_list_tail» "s1#0[1]")] (i := r)
      (by rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> simp [clNames] <;> omega)
      (by rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> simp [clNames])
      (by rw [h2, gen_pow_eq_ofK])
    rw [hbody, tlBody, hw2] at hw
    obtain ⟨rfl, -⟩ := Out.ret.inj hw
    obtain ⟨k, rfl⟩ : ∃ k, ks = [k] := by
      match ks, hk with
      | [k], _ => exact ⟨k, rfl⟩
    obtain ⟨hnk, hvk, -⟩ := hk
    simp only [ite_true] at hvk
    have hvk' : k.Valid coreProgram rd
        [σ (.n (valf% «claim_list_tail» "state")), σ (.n (valf% «claim_list_tail» "blk"))]
        [σ (.n (valf% «claim_list_tail» "s0#0")), σ (.n (valf% «claim_list_tail» "s0#0[1]"))] := hvk
    rw [h1] at hvk'
    rw [Tree.popsKids, Tree.popsKids, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact clLast_pops hr hf (by rw [hnk]; exact tl_names f hf r hr) hvk'

/-! ## `claim_list_chain` -/

theorem chSel_pops : chSel0.all flatNE = true ∧ chSel1.all flatNE = true ∧ chSel2.all flatNE = true ∧
    chSel0.filterMap Main.Stmt.popS = [none] ∧
    chSel1.filterMap Main.Stmt.popS =
      (List.range claimGroup).map (claimHint (.n (val% «claim_list_chain» "entries_ptr"))) ++ [none, none] ∧
    chSel2.filterMap Main.Stmt.popS =
      (List.range claimBig).map (claimHint (.n (val% «claim_list_chain» "entries_ptr"))) ++ [none, none, none] := by
  decide +kernel

/-- The words `claim_list_chain`'s runs compute before their calls. -/
theorem chPre_atoms : (atomsIn chPre).any (isConstAt (.n (val% «claim_list_chain» "s6#0")) 1 0) = true ∧
    (atomsIn chPre).any (isAddAt chC (.n (val% «claim_list_chain» "bigs"))
      (.n (val% «claim_list_chain» "s6#0"))) = true ∧
    (atomsIn chZpre).any (isConstAt (.n (val% «claim_list_chain» "s6.e.s0#0")) 1 0) = true ∧
    (atomsIn chZpre).any (isAddAt chC2 (.n (val% «claim_list_chain» "groups"))
      (.n (val% «claim_list_chain» "s6.e.s0#0"))) = true ∧
    monoIs (atomsIn chPre) (.n (val% «claim_list_chain» "mid_entries")) (.n (val% «claim_list_chain» "entries_ptr"))
      (.n (val% «claim_list_chain» "bigs")) (claimCells * claimBig) = true ∧
    (monoOf (atomsIn chPre) 40 (.n (val% «claim_list_chain» "tail"))).isPerm
      (.n (val% «claim_list_chain» "entries_ptr") ::
        List.replicate (claimCells * claimBig) (.n (val% «claim_list_chain» "bigs")) ++
        List.replicate (claimCells * claimGroup) (.n (val% «claim_list_chain» "groups"))) = true := by
  decide +kernel

theorem one_add_ne {E' : E} {a : ℕ} (h : E' = gen ^ a) (ha : a < 2 ^ 34) : E' + word 1 0 = 0 ↔ a = 0 := by
  rw [h, show word 1 0 = gen ^ 0 from rfl, e_add_eq_zero_iff]
  exact ⟨fun h' => gen_pow_inj' ha (by norm_num) h', fun h' => by rw [h']⟩

/-- **A valid tree of `claim_list_chain` on `n` claims at `g^eP`, of honest shape,** pops the `n` claims of the table
at `g^eP`. -/
theorem ch_valid_pops {n eP : ℕ} (hn : n < 2 ^ 23) {t : Tree} {as rets : List E}
    (hv : t.Valid coreProgram rd (gen ^ eP :: as) rets) (hH : chHonest n t) :
    t.pops coreProgram rd = (List.range n).map (claimPop rd eP) := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, -⟩ := hH
  obtain ⟨hb, hg, hr, -, h1, h0⟩ := hQ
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
  obtain ⟨f0, f1, f2, q0, q1, q2⟩ := chSel_pops
  obtain ⟨c0, c1, c2, c3, m0, m1⟩ := chPre_atoms
  set a := bigsOf n with ha
  set b := groupsOf n with hb'
  set r := n % claimGroup with hr'
  have hn' : n = claimBig * a + claimGroup * b + r := by
    simp only [ha, hb', hr', bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hr17 : r < claimGroup := Nat.mod_lt _ (by norm_num)
  -- the atoms before the branch hold on every run
  have hpre : ∀ a' ∈ atomsIn chPre, a'.Holds rd σ := by
    have hsub : ∀ l : List Stmt, (∀ e ∈ l.flatMap (flEvs σ), e.Holds rd σ) → ∀ l', l = chPre ++ l' →
        ∀ a' ∈ atomsIn chPre, a'.Holds rd σ := fun l h l' e a' ha' => by
      subst e
      exact atoms_hold_of (l := chPre ++ l') h a' (by rw [atomsIn_append]; exact List.mem_append_left _ ha')
    split_ifs at hes
    · exact hsub _ hes _ rfl
    · exact hsub _ hes _ rfl
    · exact hsub _ hes _ rfl
  have hC : σ chC = 0 ↔ a = 0 := by
    rw [add_sound c1 hpre, const_sound c0 hpre]
    exact one_add_ne hb (by simp only [ha, bigsOf]; omega)
  have hmid : σ (.n (val% «claim_list_chain» "mid_entries")) = gen ^ (eP + claimCells * (claimBig * a)) := by
    rw [monoIs_sound m0 hpre, h0e, hb, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  have htail : σ (.n (val% «claim_list_chain» "tail")) =
      gen ^ (eP + claimCells * (claimBig * a + claimGroup * b)) := by
    rw [mono_sound hpre 40, (List.isPerm_iff.mp m1).map σ |>.prod_eq]
    simp only [List.map_cons, List.map_append, List.map_replicate, List.prod_cons, List.prod_append,
      List.prod_replicate, h0e, hb, hg, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  -- the tail's pops, at the table's offset after the frames
  have htl : ∀ (f : ℕ) (k : Tree) (tf : FnId) (fn : Fn) (rs : List E), f < 2 → coreProgram.find? tf = some fn →
      fn.params = tlPar → fn.body = tlBody f → k.name = tf →
      k.Valid coreProgram rd [σ (.n (val% «claim_list_chain» "last")), σ (.n (val% «claim_list_chain» "tail")),
        σ (.n (val% «claim_list_chain» "rest"))] rs →
      k.pops coreProgram rd = (List.range' (claimBig * a + claimGroup * b) r).map (claimPop rd eP) := by
    intro f k tf fn rs hf hfd hpar hbody hkn hkv
    rw [← Nat.add_zero (claimBig * a + claimGroup * b), ← map_claimPop_shift]
    rw [htail, hr] at hkv
    exact tail_pops hf hr17 hfd hpar hbody hkn hkv
  obtain ⟨t0p, t0b, t1p, t1b⟩ := tail_shape
  obtain ⟨o0, o1, o2⟩ := lp_ok
  by_cases ha0 : a = 0
  · have hC0 : σ chC = 0 := hC.mpr ha0
    have hz : ∀ a' ∈ atomsIn chZpre, a'.Holds rd σ := by
      have hsub : ∀ z : List Stmt, (∀ e ∈ (chPre ++ .ite chC [] [] :: (chZpre ++ z)).flatMap (flEvs σ),
          e.Holds rd σ) → ∀ a' ∈ atomsIn chZpre, a'.Holds rd σ := fun z h a' ha' =>
        atoms_hold_of h a' (by
          rw [atomsIn_append, show atomsIn (Stmt.ite chC [] [] :: (chZpre ++ z)) = atomsIn chZpre ++ atomsIn z by
            rw [← atomsIn_append]; rfl]
          exact List.mem_append_right _ (List.mem_append_left _ ha'))
      rw [ite_eq_left hC0] at hes
      split_ifs at hes
      · exact hsub (.ite chC2 [] [] :: (chZ1 ++ chPost)) hes
      · exact hsub (.ite chC2 [] [] :: (chZ2 ++ chPost)) hes
    have hC2 : σ chC2 = 0 ↔ b = 0 := by
      rw [add_sound c3 hz, const_sound c2 hz]
      exact one_add_ne hg (by simp only [hb', groupsOf]; omega)
    rw [ite_eq_left hC0]
    by_cases hb0 : b = 0
    · rw [ite_eq_left (hC2.mpr hb0), splice_flatNE _ f0, q0]
      simp only [chCalls, ← ha, ← hb', ha0, hb0, ↓reduceIte] at hk
      obtain ⟨k, rfl⟩ : ∃ k, ks = [k] := by
        have := kidsValid_len hk
        simp only [List.length_cons, List.length_nil] at this
        match ks, this with
        | [k], _ => exact ⟨k, rfl⟩
      obtain ⟨hkn, hkv, -⟩ := hk
      simp only [ite_true] at hkv
      rw [Tree.popsKids, Tree.popsKids]
      simp only [spliceS, List.headD_cons, List.append_nil]
      rw [htl 1 k _ _ _ (by norm_num) tail_find1 t1p t1b hkn hkv, ha0, hb0, List.range_eq_range']
      exact congrArg (fun m => (List.range' 0 m).map (claimPop rd eP)) (by simp only [claimBig, claimGroup] at hn' ⊢; omega)
    · rw [ite_eq_right (fun h => hb0 (hC2.mp h)), splice_flatNE _ f1, q1, spliceS_claims h0e]
      simp only [chCalls, ← ha, ← hb', ha0, hb0, ↓reduceIte] at hk
      obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
        have := kidsValid_len hk
        simp only [List.length_cons, List.length_nil] at this
        match ks, this with
        | [k1, k2], _ => exact ⟨k1, k2, rfl⟩
      obtain ⟨hn1, hv1, hn2, hv2, -⟩ := hk
      simp only [ite_true] at hv2
      have p1 : k1.pops coreProgram rd = (List.range' (claimGroup * 1) (claimGroup * (b - 1))).map (claimPop rd eP) :=
        grp_pops_entry lp_find0 o0 (s := 1) (M := b) (by omega) (by simp only [hb', groupsOf]; omega) hn1
          (fun h => by
            rw [ite_eq_left (decide_eq_true h)] at hv1
            have hv1' : k1.Valid coreProgram rd [σ (.n (val% «claim_list_chain» "s6.e.s0.t.s1#2")),
                σ (.n (val% «claim_list_chain» "groups")), σ (.n (val% «claim_list_chain» "chain")),
                σ (.n (val% «claim_list_chain» "entries_ptr"))] [] := hv1
            rwa [h0 ha0, hg, h0e, ← pow_one gen] at hv1')
          (fun h => by
            rw [ite_eq_right (fun h' => (of_decide_eq_true h') h)] at hv1
            exact hv1.1)
      rw [Tree.popsKids, Tree.popsKids, Tree.popsKids]
      simp only [spliceS, List.headD_cons, List.tail_cons, List.append_nil]
      rw [p1, htl 0 k2 _ _ _ (by norm_num) tail_find0 t0p t0b hn2 hv2, List.range_eq_range', ← List.append_assoc,
        range'_cat _ (by ring), range'_cat _ (by rw [ha0]; simp only [claimBig, claimGroup]; omega),
        List.range_eq_range']
      exact congrArg (fun m => (List.range' 0 m).map (claimPop rd eP)) (by simp only [claimBig, claimGroup] at hn' ⊢; omega)
  · have hC0 : σ chC ≠ 0 := fun h => ha0 (hC.mp h)
    obtain ⟨h1g, h1o⟩ := h1 ha0
    rw [ite_eq_right hC0, splice_flatNE _ f2, q2, spliceS_claims h0e]
    simp only [chCalls, ← ha, ← hb', ha0, ↓reduceIte] at hk
    obtain ⟨k1, k2, k3, rfl⟩ : ∃ k1 k2 k3, ks = [k1, k2, k3] := by
      have := kidsValid_len hk
      simp only [List.length_cons, List.length_nil] at this
      match ks, this with
      | [k1, k2, k3], _ => exact ⟨k1, k2, k3, rfl⟩
    obtain ⟨hn1, hv1, hn2, hv2, hn3, hv3, -⟩ := hk
    simp only [ite_true] at hv3
    have p1 : k1.pops coreProgram rd = (List.range' (claimBig * 1) (claimBig * (a - 1))).map (claimPop rd eP) :=
      grp_pops_entry lp_find1 o1 (s := 1) (M := a) (by omega) (by simp only [ha, bigsOf]; omega) hn1
        (fun h => by
          rw [ite_eq_left (decide_eq_true h)] at hv1
          have hv1' : k1.Valid coreProgram rd [σ (.n (val% «claim_list_chain» "s6.t.s1#2")),
              σ (.n (val% «claim_list_chain» "bigs")), σ (.n (val% «claim_list_chain» "chain")),
              σ (.n (val% «claim_list_chain» "entries_ptr"))] [] := hv1
          rwa [h1g, hb, h0e, ← pow_one gen] at hv1')
        (fun h => by
          rw [ite_eq_right (fun h' => (of_decide_eq_true h') h)] at hv1
          exact hv1.1)
    have p2 : k2.pops coreProgram rd = (List.range' (claimBig * a) (claimGroup * b)).map (claimPop rd eP) := by
      rw [← Nat.add_zero (claimBig * a), ← map_claimPop_shift, ← Nat.mul_zero claimGroup, ← Nat.sub_zero b]
      refine grp_pops_entry lp_find2 o2 (s := 0) (M := b) (chain := σ (.n (val% «claim_list_chain» "mid")))
        (by omega) (by simp only [hb', groupsOf]; omega) hn2
        (fun h => ?_) (fun h => ?_)
      · rw [ite_eq_left (decide_eq_true h)] at hv2
        have hv2' : k2.Valid coreProgram rd [σ (.n (val% «claim_list_chain» "s6.t.s2#2")),
            σ (.n (val% «claim_list_chain» "groups")), σ (.n (val% «claim_list_chain» "mid")),
            σ (.n (val% «claim_list_chain» "mid_entries"))] [] := hv2
        rwa [h1o, hg, hmid, ← pow_zero gen] at hv2'
      · rw [ite_eq_right (fun h' => (of_decide_eq_true h') h)] at hv2
        exact hv2.1
    rw [Tree.popsKids, Tree.popsKids, Tree.popsKids, Tree.popsKids]
    simp only [spliceS, List.headD_cons, List.tail_cons, List.append_nil]
    rw [p1, p2, htl 0 k3 _ _ _ (by norm_num) tail_find0 t0p t0b hn3 hv3, List.range_eq_range', ← List.append_assoc,
      range'_cat _ (by ring), ← List.append_assoc, range'_cat _ (by simp only [claimBig]; omega),
      range'_cat _ (by simp only [claimBig, claimGroup]; omega), List.range_eq_range']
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
end LeanVM.Guest.B1.Digest
