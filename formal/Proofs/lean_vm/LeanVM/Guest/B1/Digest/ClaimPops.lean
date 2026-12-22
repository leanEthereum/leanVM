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
import LeanVM.Guest.Data.ValNames.«claim_list_digest__L»
import LeanVM.Guest.Data.ValNames.«claim_list_chain__L»
import LeanVM.Guest.Data.ValNames.«claim_list_tail__L»
import LeanVM.Guest.Data.ValNames.list_split
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# `claim_list_digest`'s pops

* `claimPop W.cells nc rd e k`: claim `k` of a table at `g^e`, its `CLAIM_CELLS` cells read off the memory;
* `splice_flatNE`: a run of atoms, calls and empty branches splices as its skeleton (`Main.spliceS`);
* `list_split_pops`: a valid `list_split` pops its returns (`signers_split`);
* `grp_pops`, `grp_pops_entry`: a frame loop of `m` claims from the counter `g^i` to `g^M` pops claims `m i ..< m M`;
* `clLast_pops`, `tail_pops`: `claim_list_last__L{k}` and `claim_list_tail` pop their `k` claims;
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

variable {nc : ℕ} {W : ListFns}

variable {rd : Reader}

/-! ## Claims and skeletons -/

/-- **Claim `k` of a table at `g^e`**: its `CLAIM_CELLS` cells as the memory holds them. -/
noncomputable def claimPop (nc : ℕ) (rd : Reader) (e k : ℕ) : Pop :=
  ("claims", (List.range nc).map fun c => (rd (addressOfIndex (e + nc * k + c))).getD 0)

theorem claimPop_shift (e s k : ℕ) : claimPop nc rd (e + nc * s) k = claimPop nc rd e (s + k) := by
  unfold claimPop
  congr 2
  funext c
  congr 3
  ring

theorem map_claimPop_shift (e s a n : ℕ) :
    (List.range' a n).map (claimPop nc rd (e + nc * s)) = (List.range' (s + a) n).map (claimPop nc rd e) := by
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
def claimHint (nc : ℕ) (p : V) (k : ℕ) : Option (String × Dest) := some ("claims", .heap p (nc * k) nc)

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

/-! ## `list_split` -/

/-- `list_split`'s atoms. -/
noncomputable def lsAtoms : List Atom := (((atomsRet (fn% «list_split»).body).map Prod.fst).getD [])

theorem atomsRet_of {body : List Stmt} {vs : List V} (h : (atomsRet body).map Prod.snd = some vs) :
    atomsRet body = some (((atomsRet body).map Prod.fst).getD [], vs) := by
  cases e : atomsRet body with
  | none => rw [e] at h; exact absurd h (by simp)
  | some p => rw [e] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; rfl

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
  obtain ⟨σ, -, hr, hat, hp⟩ := valid_pops_atomsRet find_list_split (atomsRet_of h0) hn hv
  rw [hp, flatMap_atom_pops, ← lsAtoms, h1, ← hr]
  simp only [List.map_cons, List.map_nil, Dest.words, copy_sound h2 hat, copy_sound h3 hat, copy_sound h4 hat]

/-! ## The frame loops -/

/-- A hint list's first heap pointer. -/
def heapOf : List (String × Dest) → V
  | (_, .heap p _ _) :: _ => p
  | _ => .n 0

/-- **A frame loop of `m` claims**: a loop helper of four parameters hinting `m` claims at `entries · x^(CLAIM_CELLS m)`,
`entries` its third. -/
noncomputable def grpPopsOk (nc : ℕ) (fn : Fn) (f : FnId) (m : ℕ) : Bool :=
  loopShape fn f && decide (fn.params.length = 4) &&
    monoIs (loopAtoms fn) (heapOf ((loopAtoms fn).flatMap atomWit)) (V.n 2) (V.n 0) (nc * m) &&
    decide ((loopAtoms fn).flatMap atomWit = (List.range m).map fun k =>
      ("claims", Dest.heap (heapOf ((loopAtoms fn).flatMap atomWit)) (nc * k) nc))

/-- **A frame loop of `m` claims** from the counter `g^i` to `g^M` pops claims `m i ..< m M` of the table at
`g^e`. -/
theorem grp_pops {f : FnId} {fn : Fn} {m : ℕ} (hf : coreProgram.find? f = some fn) (hok : grpPopsOk nc fn f m = true)
    {M e : ℕ} (hM : M < 2 ^ 34) {chain : E} :
    ∀ d i (t : Tree) (rets : List E), i + 1 + d = M → t.name = f →
      t.Valid coreProgram rd [gen ^ i, gen ^ M, gen ^ e, chain] rets →
      t.pops coreProgram rd = (List.range' (m * i) (m * (M - i))).map (claimPop nc rd e) := by
  simp only [grpPopsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hshape, hlen4⟩, hmE⟩, hw⟩ := hok
  have hpar : fn.params = [V.n 0, V.n 1, V.n 2, V.n 3] := by
    simp only [loopShape, Bool.and_eq_true, decide_eq_true_eq] at hshape
    rw [hshape.1.2, hlen4]; rfl
  have hown : ∀ i (σ : Val), σ (V.n 0) = gen ^ i → σ (V.n 2) = gen ^ e → (∀ a ∈ loopAtoms fn, a.Holds rd σ) →
      (loopAtoms fn).flatMap (Atom.pops rd σ) = (List.range' (m * i) m).map (claimPop nc rd e) := by
    intro i σ h0 h3 hat
    have hE : σ (heapOf ((loopAtoms fn).flatMap atomWit)) = gen ^ (e + nc * m * i) := by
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
    (hok : grpPopsOk nc fn f m = true) {s M e : ℕ} (hs : s ≤ M) (hM : M < 2 ^ 34) {chain : E} {t : Tree}
    (hn : t.name = f) (hv : M ≠ s → t.Valid coreProgram rd [gen ^ s, gen ^ M, gen ^ e, chain] [])
    (hph : M = s → ∃ g σ', t = .phantom g σ') :
    t.pops coreProgram rd = (List.range' (m * s) (m * (M - s))).map (claimPop nc rd e) := by
  by_cases h0 : M = s
  · obtain ⟨g, σ', rfl⟩ := hph h0
    rw [h0, Nat.sub_self, Nat.mul_zero, Tree.pops]
    rfl
  · exact grp_pops hf hok hM (M - s - 1) s t [] (by omega) hn (hv h0)

/-- `claim_list_chain_loop0`'s core function at a compiled size. -/
noncomputable def lpFn0 (W : ListFns) : Fn := W.pick (fn% «claim_list_chain__L5_loop0») (fn% «claim_list_chain__L3_loop0»)

theorem lp_find0 (hW : W ∈ listFnsAll) : coreProgram.find? W.chainLoop0 = some (lpFn0 W) := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact find% «claim_list_chain__L5_loop0»
  · exact find% «claim_list_chain__L3_loop0»

/-- `claim_list_chain_loop1`'s core function at a compiled size. -/
noncomputable def lpFn1 (W : ListFns) : Fn := W.pick (fn% «claim_list_chain__L5_loop1») (fn% «claim_list_chain__L3_loop1»)

theorem lp_find1 (hW : W ∈ listFnsAll) : coreProgram.find? W.chainLoop1 = some (lpFn1 W) := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact find% «claim_list_chain__L5_loop1»
  · exact find% «claim_list_chain__L3_loop1»

theorem lp_ok (hW : W ∈ listFnsAll) : grpPopsOk W.cells (lpFn0 W) W.chainLoop0 claimBig = true ∧
    grpPopsOk W.cells (lpFn1 W) W.chainLoop1 claimGroup = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-! ## The last claims -/

/-- `claim_list_last__L{k}`: two parameters, its witness hints the `k` claims at its second. -/
def lastPopsOk (nc : ℕ) (k : ℕ) (fn : Fn) : Bool :=
  match fn.params with
  | [_, b] => decide (((atomsRet fn.body).map fun p => p.1.flatMap atomWit) =
      some ((List.range k).map fun j => ("claims", Dest.heap b (nc * j) nc)))
  | _ => false

theorem cl_find (hW : W ∈ listFnsAll) : ∀ k < claimGroup, ∃ fn, coreProgram.find? (W.last.getD k 0) = some fn ∧
    lastPopsOk W.cells k fn = true := by
  rcases W.eq_of_mem hW with rfl | rfl
  · have h0 := find_run (l := listFns5.last) (j0 := idx% «claim_list_last__L0_L5») (n := claimGroup)
      (by decide +kernel)
    have k0 : ∀ k < claimGroup, lastPopsOk listFns5.cells k
        (coreProgram.getD (idx% «claim_list_last__L0_L5» + k) default) = true := by
      decide +kernel
    exact fun k hk => ⟨_, h0 k hk, k0 k hk⟩
  · have h0 := find_run (l := listFns3.last) (j0 := idx% «claim_list_last__L0_L3») (n := claimGroup)
      (by decide +kernel)
    have k0 : ∀ k < claimGroup, lastPopsOk listFns3.cells k
        (coreProgram.getD (idx% «claim_list_last__L0_L3» + k) default) = true := by
      decide +kernel
    exact fun k hk => ⟨_, h0 k hk, k0 k hk⟩

/-- **`claim_list_last__L{k}`** called on `[sp, g^e]` pops claims `0 ..< k` of the table at `g^e`. -/
theorem clLast_pops (hW : W ∈ listFnsAll) {k : ℕ} (hk : k < claimGroup) {t : Tree} {sp : E} {e : ℕ} {rets : List E}
    (hn : t.name = W.last.getD k 0) (hv : t.Valid coreProgram rd [sp, gen ^ e] rets) :
    t.pops coreProgram rd = (List.range' 0 k).map (claimPop W.cells rd e) := by
  obtain ⟨fn, hfd, hok⟩ := cl_find hW k hk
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

/-- `claim_list_tail`'s core function at a compiled size. -/
noncomputable def tlFn (W : ListFns) : Fn := W.pick (fn% «claim_list_tail__L5») (fn% «claim_list_tail__L3»)

theorem tail_find (hW : W ∈ listFnsAll) : coreProgram.find? W.tail = some (tlFn W) := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact find% «claim_list_tail__L5»
  · exact find% «claim_list_tail__L3»

/-- `claim_list_tail`'s parameters: the state, the block, the rest. -/
abbrev tlPar : List V :=
  [.n (valf% «claim_list_tail» "state"), .n (valf% «claim_list_tail» "blk"), .n (valf% «claim_list_tail» "rest")]

/-- `claim_list_tail`'s body: the dispatch on the rest to `claim_list_last__L{k}`, two copies, the return. -/
noncomputable def tlBody (W : ListFns) : List Stmt :=
  [] ++ .dispatch (.n (valf% «claim_list_tail» "rest")) W.last
      [.n (valf% «claim_list_tail» "state"), .n (valf% «claim_list_tail» "blk")]
      [.n (valf% «claim_list_tail» "s0#0"), .n (valf% «claim_list_tail» "s0#0[1]")] ::
    ([.atom (.copy (.n (valf% «claim_list_tail» "s1#0")) (.n (valf% «claim_list_tail» "s0#0"))),
      .atom (.copy (.n (valf% «claim_list_tail» "s1#0[1]")) (.n (valf% «claim_list_tail» "s0#0[1]")))] ⧺
      [.ret [.n (valf% «claim_list_tail» "s1#0"), .n (valf% «claim_list_tail» "s1#0[1]")]])

theorem tail_shape (hW : W ∈ listFnsAll) : (tlFn W).params = tlPar ∧ (tlFn W).body = tlBody W := by
  rcases W.eq_of_mem hW with rfl | rfl <;> refine ⟨?_, ?_⟩ <;> kernel_rfl

theorem tl_names (hW : W ∈ listFnsAll) : ∀ r < claimGroup, W.last[r]! = W.last.getD r 0 := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

theorem tail_noWit (hW : W ∈ listFnsAll) : Stmt.noWitList (tlBody W) = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- **`claim_list_tail`** called on `[sp, g^e, g^r]`, `r < CLAIM_GROUP`, pops claims `0 ..< r` of the table at
`g^e`: its dispatch's `claim_list_last__L{r}`'s. -/
theorem tail_pops (hW : W ∈ listFnsAll) {r : ℕ} (hr : r < claimGroup) {t : Tree} {sp : E} {e : ℕ} {rets : List E}
    (hn : t.name = W.tail) (hv : t.Valid coreProgram rd [sp, gen ^ e, gen ^ r] rets) :
    t.pops coreProgram rd = (List.range' 0 r).map (claimPop W.cells rd e) := by
  obtain ⟨hpar, hbody⟩ := tail_shape hW
  cases t with
  | phantom _ _ => exact hv.elim
  | node g σ bufs ks =>
    obtain rfl : g = W.tail := hn
    rw [valid_pops_noWit (tail_find hW) (by rw [hbody]; exact (tail_noWit hW)) hv]
    obtain ⟨fn', hf', hp, es, vs, hw, -, -, hk⟩ := hv
    rw [tail_find hW] at hf'
    obtain rfl := Option.some.inj hf'
    rw [hpar] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨-, h1, h2⟩ := hp
    have hw2 := walk_dispatch σ []
      [.atom (.copy (.n (valf% «claim_list_tail» "s1#0")) (.n (valf% «claim_list_tail» "s0#0"))),
      .atom (.copy (.n (valf% «claim_list_tail» "s1#0[1]")) (.n (valf% «claim_list_tail» "s0#0[1]")))] rfl rfl
      (.n (valf% «claim_list_tail» "rest")) W.last
      [.n (valf% «claim_list_tail» "state"), .n (valf% «claim_list_tail» "blk")]
      [.n (valf% «claim_list_tail» "s0#0"), .n (valf% «claim_list_tail» "s0#0[1]")]
      [.n (valf% «claim_list_tail» "s1#0"), .n (valf% «claim_list_tail» "s1#0[1]")] (i := r)
      (by rw [ListFns.length_last W hW]; exact hr) (by rw [ListFns.length_last W hW]; decide)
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
    exact clLast_pops hW hr (by rw [hnk]; exact tl_names hW r hr) hvk'

/-! ## `claim_list_chain` -/

theorem chPre_pops (hW : W ∈ listFnsAll) : (chPre W).all flatNE = true ∧ (chPre W).filterMap Main.Stmt.popS = [none, none, none] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- The words `claim_list_chain`'s run computes before its calls. -/
theorem chPre_atoms (hW : W ∈ listFnsAll) : monoIs (atomsIn (chPre W)) (.n (chvMidEntries W))
      (.n (valf% «claim_list_chain» "entries_ptr")) (.n (valf% «claim_list_chain» "bigs")) (W.cells * claimBig) = true ∧
    (monoOf (atomsIn (chPre W)) 40 (.n (chvLastEntries W))).isPerm
      (.n (valf% «claim_list_chain» "entries_ptr") ::
        List.replicate (W.cells * claimBig) (.n (valf% «claim_list_chain» "bigs")) ++
        List.replicate (W.cells * claimGroup) (.n (valf% «claim_list_chain» "groups"))) = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- **A valid tree of `claim_list_chain` on `n` claims at `g^eP`, of honest shape,** pops the `n` claims of the table
at `g^eP`. -/
theorem ch_valid_pops (hW : W ∈ listFnsAll) {n eP : ℕ} (hn : n < 2 ^ 23) {t : Tree} {as rets : List E}
    (hv : t.Valid coreProgram rd (gen ^ eP :: as) rets) (hH : chHonest W n t) :
    t.pops coreProgram rd = (List.range n).map (claimPop W.cells rd eP) := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, -⟩ := hH
  obtain ⟨hb, hg, hr, -, h1, h2⟩ := hQ
  obtain ⟨fn', hf', hp, es, vs, hw, -, hes, hk⟩ := hv
  rw [ch_find hW] at hf'
  obtain rfl := Option.some.inj hf'
  have hw' := hw
  rw [ch_walk hW] at hw'
  obtain ⟨rfl, -⟩ := Out.ret.inj hw'
  rw [hcs _ _ _ (ch_find hW) hw] at hk
  rw [Tree.pops_node (ch_find hW) hw]
  have h0e : σ (.n (valf% «claim_list_chain» "entries_ptr")) = gen ^ eP := by
    rw [ch_params hW] at hp
    exact (List.cons.inj hp).1
  obtain ⟨f0, q0⟩ := chPre_pops hW
  obtain ⟨m0, m1⟩ := chPre_atoms hW
  set a := bigsOf n with ha
  set b := groupsOf n with hb'
  set r := n % claimGroup with hr'
  have hn' : n = claimBig * a + claimGroup * b + r := by
    simp only [ha, hb', hr', bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hr17 : r < claimGroup := Nat.mod_lt _ (by norm_num)
  have hpre : ∀ a' ∈ atomsIn (chPre W), a'.Holds rd σ := atoms_hold_of hes
  have hmid : σ (.n (chvMidEntries W)) = gen ^ (eP + W.cells * (claimBig * a)) := by
    rw [monoIs_sound m0 hpre, h0e, hb, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  have htail : σ (.n (chvLastEntries W)) =
      gen ^ (eP + W.cells * (claimBig * a + claimGroup * b)) := by
    rw [mono_sound hpre 40, (List.isPerm_iff.mp m1).map σ |>.prod_eq]
    simp only [List.map_cons, List.map_append, List.map_replicate, List.prod_cons, List.prod_append,
      List.prod_replicate, h0e, hb, hg, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  obtain ⟨o0, o1⟩ := lp_ok hW
  rw [splice_flatNE _ f0, q0]
  simp only [chCalls] at hk
  obtain ⟨k1, k2, k3, rfl⟩ : ∃ k1 k2 k3, ks = [k1, k2, k3] := by
    have := kidsValid_len hk
    simp only [List.length_cons, List.length_nil] at this
    match ks, this with
    | [k1, k2, k3], _ => exact ⟨k1, k2, k3, rfl⟩
  obtain ⟨hn1, hv1, hn2, hv2, hn3, hv3, -⟩ := hk
  simp only [ite_true] at hv3
  have p1 : k1.pops coreProgram rd = (List.range' (claimBig * 0) (claimBig * (a - 0))).map (claimPop W.cells rd eP) :=
    grp_pops_entry (lp_find0 hW) o0 (s := 0) (M := a) (by omega) (by simp only [ha, bigsOf]; omega) hn1
      (fun h => by
        rw [ite_eq_left (decide_eq_true h)] at hv1
        have hv1' : k1.Valid coreProgram rd [σ (.n (valf% «claim_list_chain» "s2#2")),
            σ (.n (valf% «claim_list_chain» "bigs")), σ (.n (valf% «claim_list_chain» "entries_ptr")),
            σ (.n (valf% «claim_list_chain» "chain"))] [] := hv1
        rwa [h1, hb, h0e, ← pow_zero gen] at hv1')
      (fun h => by
        rw [ite_eq_right (fun h' => (of_decide_eq_true h') h)] at hv1
        exact hv1.1)
  have p2 : k2.pops coreProgram rd = (List.range' (claimBig * a) (claimGroup * b)).map (claimPop W.cells rd eP) := by
    rw [← Nat.add_zero (claimBig * a), ← map_claimPop_shift, ← Nat.mul_zero claimGroup, ← Nat.sub_zero b]
    refine grp_pops_entry (lp_find1 hW) o1 (s := 0) (M := b) (chain := σ (.n (valf% «claim_list_chain» "mid")))
      (by omega) (by simp only [hb', groupsOf]; omega) hn2 (fun h => ?_) (fun h => ?_)
    · rw [ite_eq_left (decide_eq_true h)] at hv2
      have hv2' : k2.Valid coreProgram rd [σ (.n (chvGroupOne W)),
          σ (.n (valf% «claim_list_chain» "groups")), σ (.n (chvMidEntries W)),
          σ (.n (valf% «claim_list_chain» "mid"))] [] := hv2
      rwa [h2, hg, hmid, ← pow_zero gen] at hv2'
    · rw [ite_eq_right (fun h' => (of_decide_eq_true h') h)] at hv2
      exact hv2.1
  have p3 : k3.pops coreProgram rd = (List.range' (claimBig * a + claimGroup * b) r).map (claimPop W.cells rd eP) := by
    rw [← Nat.add_zero (claimBig * a + claimGroup * b), ← map_claimPop_shift]
    have hv3' : k3.Valid coreProgram rd [σ (.n (chvLast W)),
        σ (.n (chvLastEntries W)), σ (.n (valf% «claim_list_chain» "rest"))]
        [σ (.n (chvD0 W)), σ (.n (chvD1 W))] := hv3
    rw [htail, hr] at hv3'
    exact tail_pops hW hr17 hn3 hv3'
  rw [Tree.popsKids, Tree.popsKids, Tree.popsKids, Tree.popsKids]
  simp only [spliceS, List.headD_cons, List.tail_cons, List.append_nil]
  rw [p1, p2, p3, Nat.mul_zero, Nat.sub_zero, ← List.append_assoc,
    range'_cat _ (by simp only [claimBig]; omega), range'_cat _ (by simp only [claimBig, claimGroup]; omega),
    List.range_eq_range']
  exact congrArg (fun m => (List.range' 0 m).map (claimPop W.cells rd eP)) (by simp only [claimBig, claimGroup] at hn' ⊢; omega)

/-! ## `claim_list_digest` -/

theorem cd_params (hW : W ∈ listFnsAll) : (cdFn W).params =
    [.n (valf% «claim_list_digest» "entries_ptr"), .n (valf% «claim_list_digest» "n_g")] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> kernel_rfl

theorem cl_noWit (hW : W ∈ listFnsAll) : Stmt.noWitList (Fn.body (cdFn W)) = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- **A valid tree of `claim_list_digest` on `n` claims at `g^eP`, of honest shape,** pops the split, then the `n`
claims of the table at `g^eP`. -/
theorem cl_valid_pops (hW : W ∈ listFnsAll) {n eP : ℕ} (hn : n < 2 ^ 23) {t : Tree} {rets : List E}
    (hv : t.Valid coreProgram rd [gen ^ eP, gen ^ n] rets)
    (hH : NodeHonest coreProgram W.digest (clQ n) (clCalls W n) (clBufs n) (clTs W n) t) :
    t.pops coreProgram rd = (if n = 0 then [] else [("signers_split", [gen ^ bigsOf n, gen ^ groupsOf n,
      gen ^ (n % claimGroup)])]) ++ (List.range n).map (claimPop W.cells rd eP) := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, hT⟩ := hH
  rw [valid_pops_noWit (cd_find hW) (cl_noWit hW) hv]
  obtain ⟨fn', hf', hp0, es, vs, hw, -, -, hk⟩ := hv
  rw [cd_find hW] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hcs _ es vs (cd_find hW) hw] at hk
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [clCalls, ↓reduceIte] at hk
    cases ks with
    | nil => rfl
    | cons _ _ => exact hk.elim
  · obtain ⟨h12, h13, h14⟩ := hQ.2.1 (by omega)
    have h0 : σ (.n (valf% «claim_list_digest» "entries_ptr")) = gen ^ eP := by
      rw [cd_params hW] at hp0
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
      have hv1' : k1.Valid coreProgram rd [σ (.n (valf% «claim_list_digest» "n_g"))]
          [σ (.n (valf% «claim_list_digest» "bigs")), σ (.n (valf% «claim_list_digest» "groups")),
            σ (.n (valf% «claim_list_digest» "rest"))] := hv1
      rw [list_split_pops hn1' hv1', h12, h13, h14]
    have p2 : k2.pops coreProgram rd = (List.range n).map (claimPop W.cells rd eP) := by
      have hv2' : k2.Valid coreProgram rd (σ (.n (valf% «claim_list_digest» "entries_ptr")) ::
          [σ (.n (valf% «claim_list_digest» "n_g")), σ (.n (valf% «claim_list_digest» "bigs")),
            σ (.n (valf% «claim_list_digest» "groups")), σ (.n (valf% «claim_list_digest» "rest"))])
          [σ (.n (valf% «claim_list_digest» "d0")), σ (.n (valf% «claim_list_digest» "d1"))] := hv2
      rw [h0] at hv2'
      exact ch_valid_pops hW hn hv2' (hT.2.1 rfl)
    rw [Tree.popsKids, Tree.popsKids, Tree.popsKids, p1, p2, ite_eq_right (by omega)]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]

end
end LeanVM.Guest.B1.Digest
