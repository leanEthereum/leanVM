/-
  LeanVM.Guest.B1.Digest.MonoLastTok

  The last claims' `KECCAK`s of the gap walk are exact given their tokens: their message the claims after the
  popped gaps, their digest the list's.
-/

module

public import LeanVM.Guest.B1.Digest.AnyLastTok
public import LeanVM.Guest.B1.Digest.ChildMonoKeccak
public import LeanVM.Guest.B1.Digest.MonoPlaced
import LeanVM.Guest.B1.Digest.MonoHonest
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# The gap walk: its last claims' digest

`child_claim_list_mono_last__L{k}_L{f}` reads claim `S + j` past its gap: its entry pointer starts at its third
parameter and moves by `h_i²` for each popped gap `h_i` (`gapPtr`), its message cell `2 j + c` loaded at offset
`2 j + c` of the pointer after gap `j` (`monoLastLoadsOk`, decided for every specialization). With the gaps of claims
`S ..< S + k` (`gapPops`) from the slot after claim `S - 1`'s, its message is their cells (`monoLast_vals`), so
returning the digest of `pre` and them it is exact given its tokens (`ccmLast_tok`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (KeccakTokFn InL coverIn subIn avoidIn every_ne_of_avoid)

@[expose] public section

variable {rdm : Reader}

/-! ## The message past the popped gaps -/

/-- Some product `x · y` of the atoms. -/
def mulBy (as : List Atom) (x y : V) : Option V :=
  as.findSome? fun a => match a with
    | .mul d x' y' => if x' = x ∧ y' = y then some d else none
    | _ => none

theorem mulBy_sound {as : List Atom} {x y d : V} (h : mulBy as x y = some d) {σ : Val}
    (hat : ∀ a ∈ as, a.Holds rdm σ) : σ d = σ x * σ y := by
  obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some h
  cases a with
  | mul d' x' y' =>
    simp only at hfa
    split_ifs at hfa with hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hfa
    exact hat _ ha
  | _ => simp at hfa

/-- **The entry pointer after `j` gaps** from `p`: each gap's hint `h` moves it by `h²`. -/
def gapPtr (as : List Atom) (ws : List (String × Dest)) (p : V) : ℕ → Option V
  | 0 => some p
  | j + 1 => match gapPtr as ws p j, witVar ws j with
    | some q, some h => (mulBy as h h).bind fun b => mulBy as q b
    | _, _ => none

/-- Claims `S ..< S + j`'s gaps, summed. -/
def gapSum (o : ℕ → ℕ) (S : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => gapSum o S j + mGap o (S + j)

theorem gapPtr_sound {as : List Atom} {ws : List (String × Dest)} {p : V} {σ : Val}
    (hat : ∀ a ∈ as, a.Holds rdm σ) {o : ℕ → ℕ} {S k : ℕ}
    (hpops : ws.map (fun q => (q.1, q.2.words rdm σ)) = gapPops o S k) :
    ∀ j ≤ k, ∀ q, gapPtr as ws p j = some q → σ q = σ p * gen ^ (2 * gapSum o S j)
  | 0, _, q, h => by
    simp only [gapPtr, Option.some.injEq] at h
    subst h
    simp [gapSum]
  | j + 1, hj, q, h => by
    simp only [gapPtr] at h
    split at h
    · rename_i q' hh hq hw
      obtain ⟨b, hb, hq'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s, hws⟩ := witVar_sound hw
      have hpj := congrArg (·[j]?) hpops
      simp only [List.getElem?_map, hws, Option.map_some, gapPops, List.getElem?_range (by omega : j < k),
        Option.some.injEq, Prod.mk.injEq, Dest.words, List.map_cons, List.map_nil, List.cons.injEq,
        and_true] at hpj
      rw [mulBy_sound hq' hat, mulBy_sound hb hat, gapPtr_sound hat hpops j (by omega) q' hq, hpj.2, gapSum,
        mul_assoc, ← pow_add, ← pow_add]
      congr 2
      ring
    · exact absurd h (by simp)

/-- **Claim `S + j`'s slot**: from the slot after claim `S - 1`'s, its gaps and the claims between. -/
theorem slot_gapSum {o : ℕ → ℕ} {S : ℕ} : ∀ j, (∀ i ≤ j, mStart o (S + i) ≤ o (S + i)) →
    mStart o S + gapSum o S (j + 1) + j = o (S + j)
  | 0, h => by have := h 0 le_rfl; simp only [gapSum, mGap, Nat.add_zero] at this ⊢; omega
  | j + 1, h => by
    have ih := slot_gapSum j fun i hi => h i (by omega)
    have h1 := h (j + 1) le_rfl
    rw [show S + (j + 1) = S + j + 1 by omega, mStart_succ] at h1
    rw [gapSum, mGap, show S + (j + 1) = S + j + 1 by omega, mStart_succ]
    omega

/-- Message cell `v` loaded at offset `i` of the pointer `a`, both present. -/
def msgCellAt (as : List Atom) (i : ℕ) : Option V → Option V → Bool
  | some v, some a => loadedAt as v a i
  | _, _ => false

theorem msgCellAt_sound {as : List Atom} {i : ℕ} {mv ma : Option V} (h : msgCellAt as i mv ma = true) :
    ∃ v a, mv = some v ∧ ma = some a ∧ loadedAt as v a i = true := by
  match mv, ma, h with
  | some v, some a, hc => exact ⟨v, a, rfl, rfl, hc⟩

/-- **A last claims' function reads its claims past popped gaps**: its body atoms then a return, six parameters,
its `2k` message cells, cell `i` loaded at offset `i` of the entry pointer (its third parameter) after claim
`i / 2`'s gap. -/
noncomputable def monoLastLoadsOk (fn : Fn) (k : ℕ) : Bool :=
  match atomsRet fn.body with
  | some (as, _) => fn.params.length == 6 && (lastSpec fn (claimCells * k)).msg.length == claimCells * k &&
      (List.range (claimCells * k)).all fun i => msgCellAt as i ((lastSpec fn (claimCells * k)).msg.getD i none)
        (gapPtr as (as.flatMap atomWit) (fn.params.getD 2 default) (i / claimCells + 1))
  | none => false

theorem ccmLast_loadsOk :
    (List.range claimGroup).all (fun k => (List.range 2).all fun f => monoLastLoadsOk (ccmLastFn k f) k) = true := by
  decide +kernel

/-- **The message past the popped gaps is the claims' cells**: claims `S ..< S + k` of a child's list, the entry
pointer at the slot after claim `S - 1`'s. -/
theorem monoLast_vals {fn : Fn} {k : ℕ} (hok : monoLastLoadsOk fn k = true) {σ : Val} {as : List Atom}
    {vs : List V} (has : atomsRet fn.body = some (as, vs)) (hat : ∀ a ∈ as, a.Holds rdm σ) {eP L N S : ℕ}
    {o : ℕ → ℕ} {x0 x1 x3 x4 x5 : E} (hp : fn.params.map σ = [x0, x1, gen ^ (eP + claimCells * mStart o S), x3, x4, x5])
    (hpops : (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = gapPops o S k)
    (hinc : ∀ i < k, mStart o (S + i) ≤ o (S + i)) {rg : ℕ} {cells : List E} {mks : ℕ → E}
    (hmem : ChildMem rdm rg eP L N o cells mks) (hSk : S + k ≤ N) :
    (lastSpec fn (claimCells * k)).vals σ = cellsOf cells S k := by
  simp only [monoLastLoadsOk, has, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨-, hlen⟩, hall⟩ := hok
  have he : σ (fn.params.getD 2 default) = gen ^ (eP + claimCells * mStart o S) := by
    have := congrArg (·.getD 2 0) hp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at this
    rw [List.getD_eq_getElem?_getD]
    cases h1 : fn.params[2]? with
    | none =>
      have hl := congrArg List.length hp
      simp only [List.length_map, List.length_cons, List.length_nil] at hl
      rw [List.getElem?_eq_none_iff] at h1
      omega
    | some x => rw [h1] at this; simpa using this
  have hc2 : claimCells = 2 := rfl
  refine List.ext_getElem (by simp [ChainSpec.vals, hlen, cellsOf]) fun i h1 h2 => ?_
  have hi : i < claimCells * k := by simpa [cellsOf] using h2
  have hj : i / claimCells < k := by rw [hc2] at hi ⊢; omega
  obtain ⟨v, a, hv, ha, hc⟩ := msgCellAt_sound (hall i hi)
  have hld := loadedAt_sound hc hat
  rw [gapPtr_sound hat hpops (i / claimCells + 1) (by omega) a ha, he, loadHolds_mul_gen_pow, pow_add,
    loadHolds_mul_gen_pow] at hld
  have hlt : i < (lastSpec fn (claimCells * k)).msg.length := by rw [hlen]; exact hi
  have hm : (lastSpec fn (claimCells * k)).msg[i] = some v := by
    rw [← hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  simp only [ChainSpec.vals, List.getElem_map, hm, srcVal, cellsOf, List.getElem_range]
  obtain ⟨-, -, hcell⟩ := hmem (S + i / claimCells) (by omega)
  have hc' := hcell (i % claimCells) (Nat.mod_lt _ (by decide))
  have hslot := slot_gapSum (o := o) (S := S) (i / claimCells) fun i' hi' => hinc i' (by omega)
  have e1 : claimCells * mStart o S + (2 * gapSum o S (i / claimCells + 1) + i) =
      claimCells * o (S + i / claimCells) + i % claimCells := by
    have := Nat.div_add_mod i claimCells
    rw [← hslot, hc2] at *
    omega
  have e2 : claimCells * (S + i / claimCells) + i % claimCells = claimCells * S + i := by
    have := Nat.div_add_mod i claimCells
    rw [Nat.mul_add]; omega
  rw [e1] at hld
  rw [e2] at hc'
  exact loadHolds_eq hld hc'

/-! ## The last claims' node -/

theorem ccmLast_find {k f : ℕ} (hk : k < claimGroup) :
    coreProgram.find? (ccmLastIdx k f + 1) = some (ccmLastFn k f) := by
  have h := ccmLast_famOk
  simp only [lastFamOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h0⟩, -⟩ := h
  exact find_of_idx (by unfold ccmLastIdx lastFamIdx; split <;> omega)

/-- `mlNames`' entry `17 f + k` is `child_claim_list_mono_last__L{k}_L{f}`. -/
theorem mlNames_idx : ∀ k < claimGroup, ∀ f < 2, mlNames.getD (claimGroup * f + k) 0 = ccmLastIdx k f + 1 := by
  decide +kernel

theorem ccmLastIdx_inj : ∀ k < claimGroup, ∀ f < 2, ∀ k' < claimGroup, ∀ f' < 2,
    ccmLastIdx k f + 1 = ccmLastIdx k' f' + 1 → k = k' ∧ f = f' := by
  intro k hk f hf k' hk' f' hf' h
  have hg : claimGroup = 17 := rfl
  simp only [ccmLastIdx, lastFamIdx] at h
  split_ifs at h <;> omega

/-- **A last claims' node's tokens** (the gap walk), continuing the whole blocks `pre`. -/
def MonoLastTok (k f : ℕ) (pre : List UInt8) (rd : Reader) (σ : Val) : Prop :=
  InitR rd ((ccmLastSpec k f).init.map σ) (absorbChunks (pre.length / rate) zeroState pre) ∧
    (ccmLastSpec k f).Tokens rd σ (absorbChunks (pre.length / rate) zeroState pre)

/-- **A node, if a last claims' one, is exact given its tokens**, continuing `pre`. -/
def MonoLastQ (pre : List UInt8) (g : FnId) (σ : Val) : Prop :=
  ∀ k < claimGroup, ∀ f < 2, g = ccmLastIdx k f + 1 → ∀ rd, MonoLastTok k f pre rd σ →
    KeccakExactAt coreProgram rd g σ

/-- **Every last claims' node of `t` is exact given its tokens**, continuing `pre`. -/
def MonoLastAll (pre : List UInt8) (t : Tree) : Prop := t.Every (MonoLastQ pre)

theorem MonoLastAll.tokFn {pre : List UInt8} {t : Tree} (h : MonoLastAll pre t) {k f : ℕ} (hk : k < claimGroup)
    (hf : f < 2) : KeccakTokFn (MonoLastTok k f pre) t (ccmLastIdx k f + 1) :=
  Tree.Every.mono (fun _ _ hq he rd ht => hq k hk f hf he rd ht) h

/-- **A valid last claims' node popping claims `S ..< S + k`' gaps from the slot after claim `S - 1`'s and
returning the digest of `pre` and their cells** is exact given its tokens. -/
theorem ccmLast_tok {k f : ℕ} (hk : k < claimGroup) (hf : f < 2) {t : Tree} {x0 x1 x3 x4 x5 : E}
    {eP rg L N S : ℕ} {o : ℕ → ℕ} {cells : List E} {mks : ℕ → E} {pre : List UInt8}
    (hpre : pre.length % rate = 0) (hn : t.name = ccmLastIdx k f + 1)
    (hv : t.Valid coreProgram rdm [x0, x1, gen ^ (eP + claimCells * mStart o S), x3, x4, x5]
      (digestCells (keccak256 (pre ++ cellsBytes (cellsOf cells S k)))))
    (hpo : t.pops coreProgram rdm = gapPops o S k) (hinc : ∀ i < k, mStart o (S + i) ≤ o (S + i))
    (hmem : ChildMem rdm rg eP L N o cells mks) (hSk : S + k ≤ N) : MonoLastAll pre t := by
  have hok := List.all_eq_true.mp (List.all_eq_true.mp ccmLast_loadsOk k (List.mem_range.mpr hk)) f
    (List.mem_range.mpr hf)
  obtain ⟨as, vs, has⟩ : ∃ as vs, atomsRet (ccmLastFn k f).body = some (as, vs) := by
    unfold monoLastLoadsOk at hok
    cases h : atomsRet (ccmLastFn k f).body with
    | none => rw [h] at hok; exact absurd hok (by simp)
    | some p =>
      obtain ⟨a, b⟩ := p
      exact ⟨a, b, rfl⟩
  cases t with
  | phantom => exact hv.elim
  | node g σ bufs ks =>
    obtain rfl : g = ccmLastIdx k f + 1 := hn
    obtain ⟨fn', hf', hp, es, vs', hw, hr', hes, hkv⟩ := hv
    rw [ccmLast_find hk] at hf'
    cases hf'
    have hw' : walk σ (ccmLastFn k f).body = .ret (as.map Ev.atom) vs := by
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
    have hpops : (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = gapPops o S k := by
      rw [← flatMap_atom_pops, ← hpo, Tree.pops_node (ccmLast_find hk) hw', ← vp_evPops_atoms,
        ← splice_nil_of_calls _ (vp_calls_atoms as)]
      rfl
    have hvals : (ccmLastSpec k f).vals σ = cellsOf cells S k :=
      monoLast_vals hok has hat hp hpops hinc hmem hSk
    refine Tree.every_node.mpr ⟨fun k' hk' f' hf' he rd htok => ?_, by rw [Tree.EveryKids]; trivial⟩
    obtain ⟨rfl, rfl⟩ := ccmLastIdx_inj k hk f hf k' hk' f' hf' he
    rw [← he]
    exact child_claim_list_mono_last_keccakExact hk hf hw hes (n := pre.length / rate)
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpre)).symm htok.1 htok.2
      (by rw [hr', hvals])

/-! ## No last claims' node -/

/-- The gap walk's frame loops and `list_split`: they call only each other, none a last claims' function. -/
abbrev monoAvoidL : List ℕ := [idx% «child_claim_list_mono_loop0», idx% «child_claim_list_mono_loop1»,
  idx% «child_claim_list_mono_loop2», idx% «list_split»]

theorem monoAvoid_ok : coverIn monoAvoidL = true ∧ subIn monoAvoidL monoAvoidL = true ∧
    (List.range claimGroup).all (fun k => (List.range 2).all fun f => avoidIn (ccmLastIdx k f + 1) monoAvoidL) =
      true := by
  decide +kernel

theorem monoAvoid_in : InL monoAvoidL fn_idx% «child_claim_list_mono_loop0» ∧
    InL monoAvoidL fn_idx% «child_claim_list_mono_loop1» ∧ InL monoAvoidL fn_idx% «child_claim_list_mono_loop2» ∧
    InL monoAvoidL fn_idx% «list_split» := by
  have hl : ∀ i ∈ monoAvoidL, i < coreProgram.length := by
    intro i hi; rw [coreProgram_length]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  exact ⟨⟨_, List.mem_cons_self, hl _ List.mem_cons_self, rfl⟩,
    ⟨_, by simp, hl _ (by simp), rfl⟩, ⟨_, by simp, hl _ (by simp), rfl⟩, ⟨_, by simp, hl _ (by simp), rfl⟩⟩

/-- A tree of the loops or `list_split` has no last claims' node. -/
theorem monoLastAll_avoid {t : Tree} {args rets : List E} (hv : t.Valid coreProgram rdm args rets)
    (hn : InL monoAvoidL t.name) (pre : List UInt8) : MonoLastAll pre t := by
  obtain ⟨hM, hLM, hL⟩ := monoAvoid_ok
  have h := every_forallL (t := t) (Q := fun x g (_ : Val) => g ≠ ccmLastIdx x.1 x.2 + 1)
    (L := (List.range claimGroup).flatMap fun k => (List.range 2).map fun f => (k, f)) fun x hx => by
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
      obtain ⟨k, hk, f, hf, rfl⟩ := hx
      exact every_ne_of_avoid hM hLM
        (List.all_eq_true.mp (List.all_eq_true.mp hL k (List.mem_range.mpr hk)) f (List.mem_range.mpr hf)) hv hn
  exact h.mono fun g σ hq k hk f hf he => absurd he (hq (k, f) (by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨k, hk, f, hf, rfl⟩))

/-- Neither `child_claim_list_digest` nor `child_claim_list_mono` is a last claims' function. -/
theorem ccm_ne_last : ∀ k < claimGroup, ∀ f < 2, fn_idx% «child_claim_list_digest» ≠ ccmLastIdx k f + 1 ∧
    fn_idx% «child_claim_list_mono» ≠ ccmLastIdx k f + 1 := by
  decide +kernel

/-! ## The walk -/

section Placed

open LeanVM.Guest.B1 (Kid KidsDTBR CompleteAtDTBR Returns LowDef)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append ccHonest ccHint)

/-- **The last claims' callee of the gap walk** is exact given its tokens. -/
theorem mono_last_all {eP rg L n : ℕ} {o : ℕ → ℕ} {cells : List E} {base x0 x1 x3 x4 x5 : E}
    (hl : cells.length = claimCells * n) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) (hinc : ∀ j < n, mStart o j ≤ o j) {rd : Reader}
    (hm : ChildMem rd rg eP L n o cells (fun _ => base)) {t : Tree} (hn : t.name = mbLastF n)
    (hv : t.Valid coreProgram rd [x0, x1, gen ^ (eP + claimCells * mStart o (n - n % claimGroup)), x3, x4, x5]
      [d0, d1])
    (hp : t.pops coreProgram rd = gapPops o (n - n % claimGroup) (n % claimGroup)) :
    MonoLastAll (clPre n cells) t := by
  have hn' := split_eq n
  have hS : n - n % claimGroup = claimBig * bigsOf n + claimGroup * groupsOf n := by omega
  have hr : n % claimGroup < claimGroup := Nat.mod_lt _ (by decide)
  have hf : (if bigsOf n = 0 ∧ groupsOf n = 0 then 1 else 0) < 2 := by split_ifs <;> decide
  have hname : t.name = ccmLastIdx (n % claimGroup) (if bigsOf n = 0 ∧ groupsOf n = 0 then 1 else 0) + 1 := by
    rw [hn, mbLastF, lastIdx_eq, ← mlNames_idx _ hr _ hf]
  have hdig : [d0, d1] = digestCells (keccak256 (clPre n cells ++ cellsBytes (cellsOf cells
      (n - n % claimGroup) (n % claimGroup)))) := by
    rw [cellsOf_drop hl (by omega), hS, clPre_append, hd]
  rw [hdig] at hv
  exact ccmLast_tok hr hf (clPre_rate n hl) hname hv hp (fun i hi => hinc _ (by omega)) hm (by omega)

/-- **The gap walk's callees, complete, each exact given its tokens**: the loops have no last claims' node. -/
theorem monoKids_completeK (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout} {eP rg L n c0 : ℕ}
    {o : ℕ → ℕ} {cells : List E} {base : E} (hL : L < 2 ^ 23) (hn : n < 2 ^ 23)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun _ => base)) (hinc : ∀ j < n, mStart o j ≤ o j)
    (hend : mStart o n ≤ L) (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c))
    (hl : cells.length = claimCells * n) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    KidsDTBR fs cert 23 (monoKids Lin eP rg L n c0 o base d0 d1)
      (fun rd => (monoPss o n).map fun p t => t.pops coreProgram rd = p ∧ MonoLastAll (clPre n cells) t)
      (monoBs fs n) := by
  obtain ⟨hA0, hA1, hA2, -⟩ := monoAvoid_in
  refine kidsDTBR_monoV _ _ _ _ (monoKids_complete fs cert hL hn hmem hinc hend hR2 hR3 d0 d1)
    fun i k hk _ rd t rets Lout ho _ hm hnm hv h => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at h ⊢
  rcases hpi : (monoPss o n)[i]? with _ | p
  · trivial
  rw [hpi, Option.map_some, Option.getD_some] at h
  rw [Option.map_some, Option.getD_some]
  refine ⟨h, ?_⟩
  have hmK : ChildMem rd rg eP L n o cells (fun _ => base) := hmem rd (memL_append.mp (by
    rw [monoKids_lin k (List.mem_of_getElem? hk)] at hm; exact hm)).1
  have htl : k.f = mbLastF n → k.args = [gen ^ (c0 + monoRec * (bigsOf n + groupsOf n)),
      gen ^ (rg + mStart o (n - n % claimGroup)), gen ^ (eP + claimCells * mStart o (n - n % claimGroup)),
      gen ^ rg, base, gen ^ L] → k.Out = Returns [d0, d1] →
      p = gapPops o (n - n % claimGroup) (n % claimGroup) → MonoLastAll (clPre n cells) t := by
    intro hf ha hO hP
    subst hP
    rw [hO] at ho
    obtain ⟨rfl, -⟩ := ho
    rw [ha] at hv
    exact mono_last_all hl hd hinc hmK (hnm.trans hf) hv h
  unfold monoKids at hk
  unfold monoPss at hpi
  split_ifs at hk hpi with h0 h1
  · obtain rfl : i = 0 := by
      rcases i with _ | i
      · rfl
      · simp at hk
    obtain rfl := Option.some.inj hk.symm
    exact htl rfl rfl rfl (Option.some.inj hpi).symm
  · rcases i with _ | _ | i
    · obtain rfl := Option.some.inj hk.symm
      exact monoLastAll_avoid hv (by rw [hnm]; exact hA0) _
    · obtain rfl := Option.some.inj hk.symm
      exact htl rfl rfl rfl (Option.some.inj hpi).symm
    · simp at hk
  · rcases i with _ | _ | _ | i
    · obtain rfl := Option.some.inj hk.symm
      exact monoLastAll_avoid hv (by rw [hnm]; exact hA1) _
    · obtain rfl := Option.some.inj hk.symm
      exact monoLastAll_avoid hv (by rw [hnm]; exact hA2) _
    · obtain rfl := Option.some.inj hk.symm
      exact htl rfl rfl rfl (Option.some.inj hpi).symm
    · simp at hk

/-- **`child_claim_list_mono_completeAtTB`, its last claims' `KECCAK`s exact given their tokens**, continuing
`clPre n cells`, the digest the list's. -/
theorem child_claim_list_mono_completeAtTBK (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout}
    {eP rg L n : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E} (hn0 : 0 < n) (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun _ => base))
    (hinc : ∀ j < n, mStart o j ≤ o j) (hend : mStart o n ≤ L) (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c))
    (hl : cells.length = claimCells * n) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_mono» Lin
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (Returns [d0, d1])
      (fun rd t => (monoHonest n t ∧ t.pops coreProgram rd = gapPops o 0 n) ∧ MonoLastAll (clPre n cells) t)
      (monoB fs n) :=
  child_claim_list_mono_completeAtTBQ fs cert hn0 hn hL hmem hinc hend hR2 hR3 d0 d1
    (Q := fun _ => MonoLastQ (clPre n cells))
    (fun _ _ k hk f hf he => absurd he (ccm_ne_last k hk f hf).2)
    fun _ => monoKids_completeK fs cert hL hn hmem hinc hend hR2 hR3 hl hd

/-- **`child_claim_list_digest` complete on the gap walk, its last claims' `KECCAK`s exact given their tokens**
(`ChildDigestMono` with this), continuing `clPre n cells`. -/
theorem childDigestMono_okK (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} {Lin : Layout} {eP rg L n : ℕ}
    {base : E} {o : ℕ → ℕ} {cells : List E} {SB : FnId → ℕ} (hκ : 23 ≤ κ) (hn : n < 2 ^ 23)
    (hl : cells.length = claimCells * n) (hL : L < 2 ^ 23) (hinc : ∀ j < n, mStart o j ≤ o j)
    (hend : mStart o n ≤ L) (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun _ => base))
    (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c))
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)) (d0 d1 : E)
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTBR fs cert κ fn_idx% «child_claim_list_digest» Lin [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ n]
      (Returns [d0, d1])
      (fun rd t => (ccHonest n true t ∧ t.pops coreProgram rd = ccPopsW n (ccHint true) (gapPops o 0 n)) ∧
        MonoLastAll (clPre n cells) t)
      (ccBM fs SB true n) :=
  cc_completeAtQ true hκ hn hLS d0 d1 (cc_empty hl hd) (Q := fun _ => MonoLastQ (clPre n cells))
    (fun _ _ k hk f hf he => absurd he (ccm_ne_last k hk f hf).1)
    (fun _ t _ _ hn hv => monoLastAll_avoid hv (by rw [hn]; exact monoAvoid_in.2.2.2) _)
    fun h0 => completeAtDTBR_lowMono
      (child_claim_list_mono_completeAtTBK fs cert (Nat.pos_of_ne_zero h0) hn hL hmem hinc hend hR2 hR3 hl hd) hκ

end Placed

end
end LeanVM.Guest.B1.Digest
