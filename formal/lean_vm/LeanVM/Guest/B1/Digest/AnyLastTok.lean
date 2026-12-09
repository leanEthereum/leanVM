/-
  LeanVM.Guest.B1.Digest.AnyLastTok

  The last claims' `KECCAK`s of the walk by hinted indices are exact given their tokens: their message the claims
  at the popped indices, their digest the list's.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimLastTok
public import LeanVM.Guest.B1.Digest.ChildAnyKeccak
public import LeanVM.Guest.B1.Digest.ChildDigestPlaced
import LeanVM.Guest.B1.Digest.Lists
import LeanVM.Guest.Value.Bits
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# The walk by hinted indices: its last claims' digest

`child_claim_list_last__L{k}_L{f}` reads claim `S + j` at the `j`-th popped index `g^(o (S + j))`: its message cell
`2 j + c` is loaded at offset `c` of `e · h_j²` (`sqLoadedAt`, decided for every specialization: `ccaLast_loadsOk`),
`e` the table, `h_j` the `j`-th witness hint. On a valid node whose pops are claims `S ..< S + k`'s indices
(`idxPops`), on a memory holding the child's claims (`ChildMem`), its message is their cells (`ccaLast_vals`), so
returning the digest of `pre` and them it is exact given its tokens (`ccaLast_tok`, `AnyLastTok`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (KeccakTokFn InL coverIn subIn avoidIn every_ne_of_avoid)

@[expose] public section

variable {rdm : Reader}

/-! ## The message at the popped indices -/

/-- The `j`-th witness hint's single cell. -/
def witVar (ws : List (String × Dest)) (j : ℕ) : Option V :=
  match ws[j]? with
  | some (_, .stack [h]) => some h
  | _ => none

theorem witVar_sound {ws : List (String × Dest)} {j : ℕ} {h : V} (hw : witVar ws j = some h) :
    ∃ s, ws[j]? = some (s, .stack [h]) := by
  unfold witVar at hw
  split at hw
  · rename_i s h' he
    exact ⟨s, by rw [he, Option.some.inj hw]⟩
  · exact absurd hw (by simp)

/-- `v` is loaded at offset `c` of `e · h²`: from `a = e · b`, `b = h · h`. -/
def sqLoaded (as : List Atom) (v e h : V) (c : ℕ) : Bool :=
  as.any fun x => match x with
    | .load d a c' => decide (d = v) && decide (c' = c) && as.any fun y => match y with
        | .mul a' e' b => decide (a' = a) && decide (e' = e) && as.any (atomEqb · (.mul b h h))
        | _ => false
    | _ => false

/-- `sqLoaded`, or a copy of such a value. -/
def sqLoadedAt (as : List Atom) (v e h : V) (c : ℕ) : Bool :=
  sqLoaded as v e h c || as.any fun x => match x with
    | .copy d s => decide (d = v) && sqLoaded as s e h c
    | _ => false

theorem sqLoaded_sound {as : List Atom} {v e h : V} {c : ℕ} (hs : sqLoaded as v e h c = true) {σ : Val}
    (hat : ∀ a ∈ as, a.Holds rdm σ) : LoadHolds rdm (σ e * (σ h * σ h)) c (σ v) := by
  simp only [sqLoaded, List.any_eq_true] at hs
  obtain ⟨x, hx, hl⟩ := hs
  cases x with
  | load d a c' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hl
    obtain ⟨⟨rfl, rfl⟩, y, hy, hm⟩ := hl
    cases y with
    | mul a' e' b =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hm
      obtain ⟨⟨rfl, rfl⟩, z, hz, hb⟩ := hm
      have h1 : σ a' = σ e' * σ b := hat _ hy
      have h2 := hat z hz
      rw [atomEqb_sound hb] at h2
      have h2' : σ b = σ h * σ h := h2
      have h3 : LoadHolds rdm (σ a') c' (σ d) := hat _ hx
      rwa [h1, h2'] at h3
    | _ => simp at hm
  | _ => simp at hl

theorem sqLoadedAt_sound {as : List Atom} {v e h : V} {c : ℕ} (hs : sqLoadedAt as v e h c = true) {σ : Val}
    (hat : ∀ a ∈ as, a.Holds rdm σ) : LoadHolds rdm (σ e * (σ h * σ h)) c (σ v) := by
  simp only [sqLoadedAt, Bool.or_eq_true, List.any_eq_true] at hs
  rcases hs with hs | ⟨x, hx, hc⟩
  · exact sqLoaded_sound hs hat
  · cases x with
    | copy d s =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨rfl, hc⟩ := hc
      have hcp : σ d = σ s := hat _ hx
      rw [hcp]
      exact sqLoaded_sound hc hat
    | _ => simp at hc

/-- Message cell `v` loaded at offset `c` of `e · h²`, both present. -/
def msgCellOk (as : List Atom) (e : V) (c : ℕ) : Option V → Option V → Bool
  | some v, some h => sqLoadedAt as v e h c
  | _, _ => false

theorem msgCellOk_sound {as : List Atom} {e : V} {c : ℕ} {mv mh : Option V} (h : msgCellOk as e c mv mh = true) :
    ∃ v h, mv = some v ∧ mh = some h ∧ sqLoadedAt as v e h c = true := by
  match mv, mh, h with
  | some v, some h, hc => exact ⟨v, h, rfl, rfl, hc⟩

/-- **A last claims' function reads its claims at hinted indices**: its body atoms then a return, five parameters,
`k` witness hints, its `2k` message cells each loaded at its offset from the table (its second parameter) times
its hint squared. -/
noncomputable def anyLastLoadsOk (fn : Fn) (k : ℕ) : Bool :=
  match atomsRet fn.body with
  | some (as, _) => fn.params.length == 5 && (lastSpec fn (claimCells * k)).msg.length == claimCells * k &&
      (List.range (claimCells * k)).all fun i => msgCellOk as (fn.params.getD 1 default) (i % claimCells)
        ((lastSpec fn (claimCells * k)).msg.getD i none) (witVar (as.flatMap atomWit) (i / claimCells))
  | none => false

theorem ccaLast_loadsOk :
    (List.range claimGroup).all (fun k => (List.range 2).all fun f => anyLastLoadsOk (ccaLastFn k f) k) = true := by
  decide +kernel

/-- **The message at the popped indices is the claims' cells**: claims `S ..< S + k` of a child's list. -/
theorem anyLast_vals {fn : Fn} {k : ℕ} (hok : anyLastLoadsOk fn k = true) {σ : Val} {as : List Atom} {vs : List V}
    (has : atomsRet fn.body = some (as, vs)) (hat : ∀ a ∈ as, a.Holds rdm σ) {sp mk lg : E} {eP rg L N S : ℕ}
    (hp : fn.params.map σ = [sp, gen ^ eP, gen ^ rg, mk, lg]) {o : ℕ → ℕ}
    (hpops : (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = idxPops o S k)
    {cells : List E} {mks : ℕ → E} (hmem : ChildMem rdm rg eP L N o cells mks) (hSk : S + k ≤ N) :
    (lastSpec fn (claimCells * k)).vals σ = cellsOf cells S k := by
  simp only [anyLastLoadsOk, has, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨-, hlen⟩, hall⟩ := hok
  have he : σ (fn.params.getD 1 default) = gen ^ eP := by
    have := congrArg (·.getD 1 0) hp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at this
    rw [List.getD_eq_getElem?_getD]
    cases h1 : fn.params[1]? with
    | none =>
      have hl := congrArg List.length hp
      simp only [List.length_map, List.length_cons, List.length_nil] at hl
      rw [List.getElem?_eq_none_iff] at h1
      omega
    | some x => rw [h1] at this; simpa using this
  refine List.ext_getElem (by simp [ChainSpec.vals, hlen, cellsOf]) fun i h1 h2 => ?_
  have hi : i < claimCells * k := by simpa [cellsOf] using h2
  obtain ⟨v, h, hv, hh, hc⟩ := msgCellOk_sound (hall i hi)
  have hj : i / claimCells < k := by
    have : claimCells = 2 := rfl
    rw [this] at hi ⊢; omega
  obtain ⟨s, hws⟩ := witVar_sound hh
  have hpj := congrArg (·[i / claimCells]?) hpops
  simp only [List.getElem?_map, hws, Option.map_some, idxPops, List.getElem?_range hj, Option.some.injEq,
    Prod.mk.injEq, Dest.words, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpj
  have hld := sqLoadedAt_sound hc hat
  rw [he, hpj.2, ← pow_add, loadHolds_mul_gen_pow] at hld
  have hlt : i < (lastSpec fn (claimCells * k)).msg.length := by rw [hlen]; exact hi
  have hm : (lastSpec fn (claimCells * k)).msg[i] = some v := by
    rw [← hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  simp only [ChainSpec.vals, List.getElem_map, hm, srcVal, cellsOf, List.getElem_range]
  obtain ⟨-, -, hcell⟩ := hmem (S + i / claimCells) (by omega)
  have hc' := hcell (i % claimCells) (Nat.mod_lt _ (by decide))
  have e1 : o (S + i / claimCells) + o (S + i / claimCells) + i % claimCells =
      claimCells * o (S + i / claimCells) + i % claimCells := by
    have : claimCells = 2 := rfl
    rw [this]; ring
  have e2 : claimCells * (S + i / claimCells) + i % claimCells = claimCells * S + i := by
    have := Nat.div_add_mod i claimCells
    rw [Nat.mul_add]; omega
  rw [e1] at hld
  rw [e2] at hc'
  exact loadHolds_eq hld hc'

/-! ## The last claims' node -/

theorem ccaLast_find {k f : ℕ} (hk : k < claimGroup) :
    coreProgram.find? (ccaLastIdx k f + 1) = some (ccaLastFn k f) := by
  have h := ccaLast_famOk
  simp only [lastFamOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h0⟩, -⟩ := h
  exact find_of_idx (by unfold ccaLastIdx lastFamIdx; split <;> omega)

/-- `cclNames`' entry `17 f + k` is `child_claim_list_last__L{k}_L{f}`. -/
theorem cclNames_idx : ∀ k < claimGroup, ∀ f < 2, cclNames.getD (claimGroup * f + k) 0 = ccaLastIdx k f + 1 := by
  decide +kernel

theorem ccaLastIdx_inj : ∀ k < claimGroup, ∀ f < 2, ∀ k' < claimGroup, ∀ f' < 2,
    ccaLastIdx k f + 1 = ccaLastIdx k' f' + 1 → k = k' ∧ f = f' := by
  intro k hk f hf k' hk' f' hf' h
  have hg : claimGroup = 17 := rfl
  simp only [ccaLastIdx, lastFamIdx] at h
  split_ifs at h <;> omega

/-- **A last claims' node's tokens** (the walk by hinted indices), continuing the whole blocks `pre`: its first
token names the state after them, its others its states. -/
def AnyLastTok (k f : ℕ) (pre : List UInt8) (rd : Reader) (σ : Val) : Prop :=
  InitR rd ((ccaLastSpec k f).init.map σ) (absorbChunks (pre.length / rate) zeroState pre) ∧
    (ccaLastSpec k f).Tokens rd σ (absorbChunks (pre.length / rate) zeroState pre)

/-- **A node, if a last claims' one, is exact given its tokens**, continuing `pre`. -/
def AnyLastQ (pre : List UInt8) (g : FnId) (σ : Val) : Prop :=
  ∀ k < claimGroup, ∀ f < 2, g = ccaLastIdx k f + 1 → ∀ rd, AnyLastTok k f pre rd σ →
    KeccakExactAt coreProgram rd g σ

/-- **Every last claims' node of `t` is exact given its tokens**, continuing `pre`. -/
def AnyLastAll (pre : List UInt8) (t : Tree) : Prop := t.Every (AnyLastQ pre)

theorem AnyLastAll.tokFn {pre : List UInt8} {t : Tree} (h : AnyLastAll pre t) {k f : ℕ} (hk : k < claimGroup)
    (hf : f < 2) : KeccakTokFn (AnyLastTok k f pre) t (ccaLastIdx k f + 1) :=
  Tree.Every.mono (fun _ _ hq he rd ht => hq k hk f hf he rd ht) h

/-- **A valid last claims' node popping claims `S ..< S + k`' indices and returning the digest of `pre` and
their cells** is exact given its tokens. -/
theorem ccaLast_tok {k f : ℕ} (hk : k < claimGroup) (hf : f < 2) {t : Tree} {sp mk lg : E} {eP rg L N S : ℕ}
    {o : ℕ → ℕ} {cells : List E} {mks : ℕ → E} {pre : List UInt8} (hpre : pre.length % rate = 0)
    (hn : t.name = ccaLastIdx k f + 1)
    (hv : t.Valid coreProgram rdm [sp, gen ^ eP, gen ^ rg, mk, lg]
      (digestCells (keccak256 (pre ++ cellsBytes (cellsOf cells S k)))))
    (hpo : t.pops coreProgram rdm = idxPops o S k) (hmem : ChildMem rdm rg eP L N o cells mks)
    (hSk : S + k ≤ N) : AnyLastAll pre t := by
  have hok := List.all_eq_true.mp (List.all_eq_true.mp ccaLast_loadsOk k (List.mem_range.mpr hk)) f
    (List.mem_range.mpr hf)
  obtain ⟨as, vs, has⟩ : ∃ as vs, atomsRet (ccaLastFn k f).body = some (as, vs) := by
    unfold anyLastLoadsOk at hok
    cases h : atomsRet (ccaLastFn k f).body with
    | none => rw [h] at hok; exact absurd hok (by simp)
    | some p =>
      obtain ⟨a, b⟩ := p
      exact ⟨a, b, rfl⟩
  cases t with
  | phantom => exact hv.elim
  | node g σ bufs ks =>
    obtain rfl : g = ccaLastIdx k f + 1 := hn
    obtain ⟨fn', hf', hp, es, vs', hw, hr', hes, hkv⟩ := hv
    rw [ccaLast_find hk] at hf'
    cases hf'
    have hw' : walk σ (ccaLastFn k f).body = .ret (as.map Ev.atom) vs := by
      rw [atomsRet_eq has, vp_walk_atoms]
      simp [walk, walk1, Out.seq, Out.pre]
    have hw0 := hw
    rw [hw'] at hw0
    obtain ⟨rfl, rfl⟩ := Out.ret.inj hw0
    rw [vp_calls_atoms] at hkv
    obtain rfl : ks = [] := by
      cases ks with
      | nil => rfl
      | cons _ _ => exact hkv.elim
    have hat : ∀ a ∈ as, a.Holds rdm σ := fun a ha => hes (.atom a) (List.mem_map_of_mem ha)
    have hpops : (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = idxPops o S k := by
      rw [← flatMap_atom_pops, ← hpo, Tree.pops_node (ccaLast_find hk) hw', ← vp_evPops_atoms,
        ← splice_nil_of_calls _ (vp_calls_atoms as)]
      rfl
    have hvals : (ccaLastSpec k f).vals σ = cellsOf cells S k := anyLast_vals hok has hat hp hpops hmem hSk
    refine Tree.every_node.mpr ⟨fun k' hk' f' hf' he rd htok => ?_, by rw [Tree.EveryKids]; trivial⟩
    obtain ⟨rfl, rfl⟩ := ccaLastIdx_inj k hk f hf k' hk' f' hf' he
    rw [← he]
    exact child_claim_list_last_keccakExact hk hf hw hes (n := pre.length / rate)
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpre)).symm htok.1 htok.2
      (by rw [hr', hvals])

/-! ## No last claims' node -/

/-- Predicates of every node, one for each entry of a list, are one. -/
theorem every_forallL {α : Type} {Q : α → FnId → Val → Prop} {t : Tree} :
    ∀ {L : List α}, (∀ x ∈ L, t.Every (Q x)) → t.Every fun f σ => ∀ x ∈ L, Q x f σ
  | [], _ => (Tree.every_true t).mono fun _ _ _ _ hx => (List.not_mem_nil hx).elim
  | y :: L, h => by
    have h1 := h y List.mem_cons_self
    have h2 := every_forallL fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine (h1.and h2).mono fun f σ hq x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hq.1
    · exact hq.2 x hx

/-- The walk's frame loops and `list_split`: they call only each other, none a last claims' function. -/
abbrev anyAvoidL : List ℕ := [idx% «child_claim_list_any_loop0», idx% «child_claim_list_any_loop1»,
  idx% «child_claim_list_any_loop2», idx% «list_split»]

theorem anyAvoid_ok : coverIn anyAvoidL = true ∧ subIn anyAvoidL anyAvoidL = true ∧
    (List.range claimGroup).all (fun k => (List.range 2).all fun f => avoidIn (ccaLastIdx k f + 1) anyAvoidL) =
      true := by
  decide +kernel

theorem anyAvoid_in : InL anyAvoidL fn_idx% «child_claim_list_any_loop0» ∧
    InL anyAvoidL fn_idx% «child_claim_list_any_loop1» ∧ InL anyAvoidL fn_idx% «child_claim_list_any_loop2» ∧
    InL anyAvoidL fn_idx% «list_split» := by
  have hl : ∀ i ∈ anyAvoidL, i < coreProgram.length := by
    intro i hi; rw [coreProgram_length]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  exact ⟨⟨_, List.mem_cons_self, hl _ List.mem_cons_self, rfl⟩,
    ⟨_, by simp, hl _ (by simp), rfl⟩, ⟨_, by simp, hl _ (by simp), rfl⟩, ⟨_, by simp, hl _ (by simp), rfl⟩⟩

/-- A tree of the loops or `list_split` has no last claims' node. -/
theorem anyLastAll_avoid {t : Tree} {args rets : List E} (hv : t.Valid coreProgram rdm args rets)
    (hn : InL anyAvoidL t.name) (pre : List UInt8) : AnyLastAll pre t := by
  obtain ⟨hM, hLM, hL⟩ := anyAvoid_ok
  have h := every_forallL (t := t) (Q := fun x g (_ : Val) => g ≠ ccaLastIdx x.1 x.2 + 1)
    (L := (List.range claimGroup).flatMap fun k => (List.range 2).map fun f => (k, f)) fun x hx => by
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
      obtain ⟨k, hk, f, hf, rfl⟩ := hx
      exact every_ne_of_avoid hM hLM
        (List.all_eq_true.mp (List.all_eq_true.mp hL k (List.mem_range.mpr hk)) f (List.mem_range.mpr hf)) hv hn
  exact h.mono fun g σ hq k hk f hf he => absurd he (hq (k, f) (by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨k, hk, f, hf, rfl⟩))

/-- Neither `child_claim_list_digest` nor `child_claim_list_any` is a last claims' function. -/
theorem cc_ne_last : ∀ k < claimGroup, ∀ f < 2, fn_idx% «child_claim_list_digest» ≠ ccaLastIdx k f + 1 ∧
    fn_idx% «child_claim_list_any» ≠ ccaLastIdx k f + 1 := by
  decide +kernel

/-! ## The walk -/

section Placed

open LeanVM.Guest.B1 (Kid KidsDTBR CompleteAtDTBR Returns LowDef)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append ccHonest ccHint)

/-- **Claims `S ..< S + r` are the list's tail** from claim `S`, `S + r` its count. -/
theorem cellsOf_drop {cells : List E} {n S r : ℕ} (hl : cells.length = claimCells * n) (h : S + r = n) :
    cellsOf cells S r = cells.drop (claimCells * S) := by
  refine List.ext_getElem (by simp [cellsOf, hl, ← h, Nat.mul_add]) fun i h1 h2 => ?_
  simp only [cellsOf, List.getElem_map, List.getElem_range, List.getElem_drop, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp only [List.length_drop] at h2; omega), Option.getD_some]

/-- **The last claims' callee of the walk by hinted indices** is exact given its tokens. -/
theorem an_last_all {eP rg L n c0 : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}
    (hl : cells.length = claimCells * n) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) {rd : Reader}
    (hm : ChildMem rd rg eP L n o cells (fun j => base * gen ^ j)) {t : Tree} (hn : t.name = anLastF n)
    (hv : t.Valid coreProgram rd [gen ^ (c0 + keccakState * (bigsOf n + groupsOf n)), gen ^ eP, gen ^ rg,
      base * gen ^ (claimBig * bigsOf n + claimGroup * groupsOf n), gen ^ (L - 1)] [d0, d1])
    (hp : t.pops coreProgram rd = idxPops o (claimBig * bigsOf n + claimGroup * groupsOf n) (n % claimGroup)) :
    AnyLastAll (clPre n cells) t := by
  have hn' : claimBig * bigsOf n + claimGroup * groupsOf n + n % claimGroup = n := by
    simp only [bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hr : n % claimGroup < claimGroup := Nat.mod_lt _ (by decide)
  obtain ⟨f, hf, hfi⟩ : ∃ f < 2, lastIdx n = claimGroup * f + n % claimGroup := by
    unfold lastIdx
    split_ifs
    · exact ⟨1, by decide, by rw [Nat.mul_one]⟩
    · exact ⟨0, by decide, by simp⟩
  have hname : t.name = ccaLastIdx (n % claimGroup) f + 1 := by
    rw [hn, anLastF, hfi, cclNames_idx _ hr _ hf]
  have hdig : [d0, d1] = digestCells (keccak256 (clPre n cells ++ cellsBytes (cellsOf cells
      (claimBig * bigsOf n + claimGroup * groupsOf n) (n % claimGroup)))) := by
    rw [cellsOf_drop hl hn', clPre_append, hd]
  rw [hdig] at hv
  exact ccaLast_tok hr hf (clPre_rate n hl) hname hv hp hm (by omega)

/-- **The walk's callees, complete, each exact given its tokens**: the loops have no last claims' node. -/
theorem an_kidsDTBRK (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout} {eP rg L n c0 : ℕ} {o : ℕ → ℕ}
    {cells : List E} {base : E} (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun j => base * gen ^ j))
    (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c))
    (hl : cells.length = claimCells * n) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    KidsDTBR fs cert 23 (anKids Lin eP rg L n c0 base d0 d1)
      (fun rd => (anPss o n).map fun p t => t.pops coreProgram rd = p ∧ AnyLastAll (clPre n cells) t)
      (anBs fs n) := by
  obtain ⟨hA0, hA1, hA2, -⟩ := anyAvoid_in
  refine kidsDTBR_monoV _ _ _ _ (an_kidsDTBR fs cert hn hL hmem hR2 hR3 d0 d1)
    fun i k hk _ rd t rets Lout ho _ hm hnm hv h => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at h ⊢
  rcases hpi : (anPss o n)[i]? with _ | p
  · trivial
  rw [hpi, Option.map_some, Option.getD_some] at h
  rw [Option.map_some, Option.getD_some]
  refine ⟨h, ?_⟩
  have hmK : ChildMem rd rg eP L n o cells (fun j => base * gen ^ j) := hmem rd (memL_append.mp (by
    rw [anKids_lin k (List.mem_of_getElem? hk)] at hm; exact hm)).1
  have htl : k.f = anLastF n → k.args = [gen ^ (c0 + keccakState * (bigsOf n + groupsOf n)),
      gen ^ eP, gen ^ rg, base * gen ^ (claimBig * bigsOf n + claimGroup * groupsOf n), gen ^ (L - 1)] →
      k.Out = Returns [d0, d1] → p = idxPops o (claimBig * bigsOf n + claimGroup * groupsOf n) (n % claimGroup) →
      AnyLastAll (clPre n cells) t := by
    intro hf ha hO hP
    subst hP
    rw [hO] at ho
    obtain ⟨rfl, -⟩ := ho
    rw [ha] at hv
    exact an_last_all hl hd hmK (hnm.trans hf) hv h
  unfold anKids at hk
  unfold anPss at hpi
  split_ifs at hk hpi with h0 h1
  · obtain rfl : i = 0 := by
      rcases i with _ | i
      · rfl
      · simp at hk
    obtain rfl := Option.some.inj hk.symm
    exact htl rfl rfl rfl (Option.some.inj hpi).symm
  · rcases i with _ | _ | i
    · obtain rfl := Option.some.inj hk.symm
      exact anyLastAll_avoid hv (by rw [hnm]; exact hA0) _
    · obtain rfl := Option.some.inj hk.symm
      exact htl rfl rfl rfl (Option.some.inj hpi).symm
    · simp at hk
  · rcases i with _ | _ | _ | i
    · obtain rfl := Option.some.inj hk.symm
      exact anyLastAll_avoid hv (by rw [hnm]; exact hA1) _
    · obtain rfl := Option.some.inj hk.symm
      exact anyLastAll_avoid hv (by rw [hnm]; exact hA2) _
    · obtain rfl := Option.some.inj hk.symm
      exact htl rfl rfl rfl (Option.some.inj hpi).symm
    · simp at hk

/-- **`child_claim_list_any_completeAtTB`, its last claims' `KECCAK`s exact given their tokens**, continuing
`clPre n cells`, the digest the list's. -/
theorem child_claim_list_any_completeAtTBK (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout}
    {eP rg L n : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E} (hn0 : 0 < n) (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun j => base * gen ^ j))
    (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c))
    (hl : cells.length = claimCells * n) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_any» Lin
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (Returns [d0, d1])
      (fun rd t => (anyHonest n t ∧ t.pops coreProgram rd = idxPops o 0 n) ∧ AnyLastAll (clPre n cells) t)
      (anyB fs n) :=
  child_claim_list_any_completeAtTBQ fs cert hn0 hn hL hmem hR2 hR3 d0 d1
    (Q := fun _ => AnyLastQ (clPre n cells))
    (fun _ _ k hk f hf he => absurd he (cc_ne_last k hk f hf).2)
    fun _ => an_kidsDTBRK fs cert hn hL hmem hR2 hR3 hl hd

/-- **`child_claim_list_digest` complete on the walk by hinted indices, its last claims' `KECCAK`s exact given
their tokens** (`ChildDigestAny` with this), continuing `clPre n cells`. -/
theorem childDigestAny_okK (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} {Lin : Layout} {eP rg L n : ℕ}
    {base : E} {o : ℕ → ℕ} {cells : List E} {SB : FnId → ℕ} (hκ : 23 ≤ κ) (hn : n < 2 ^ 23)
    (hl : cells.length = claimCells * n) (hL : L < 2 ^ 23)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun j => base * gen ^ j))
    (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c))
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)) (d0 d1 : E)
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTBR fs cert κ fn_idx% «child_claim_list_digest» Lin [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ n]
      (Returns [d0, d1])
      (fun rd t => (ccHonest n false t ∧ t.pops coreProgram rd = ccPopsW n (ccHint false) (idxPops o 0 n)) ∧
        AnyLastAll (clPre n cells) t)
      (ccBM fs SB false n) :=
  cc_completeAtQ false hκ hn hLS d0 d1 (cc_empty hl hd) (Q := fun _ => AnyLastQ (clPre n cells))
    (fun _ _ k hk f hf he => absurd he (cc_ne_last k hk f hf).1)
    (fun _ t _ _ hn hv => anyLastAll_avoid hv (by rw [hn]; exact anyAvoid_in.2.2.2) _)
    fun h0 => completeAtDTBR_lowMono
      (child_claim_list_any_completeAtTBK fs cert (Nat.pos_of_ne_zero h0) hn hL hmem hR2 hR3 hl hd) hκ

end Placed

end
end LeanVM.Guest.B1.Digest
