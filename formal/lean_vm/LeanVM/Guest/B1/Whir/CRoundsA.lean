/-
  LeanVM.Guest.B1.Whir.CRoundsA

  The fold rounds, inline, as blocks at fixed values.
-/

module

import LeanVM.Guest.B1.Whir.CAtoms
public import LeanVM.Guest.B1.Whir.CLow
import LeanVM.Guest.B1.Whir.RoundComplete
import LeanVM.Guest.B1.Bits.GrindWin
public import LeanVM.Guest.B1.Whir.CBlk
public import LeanVM.Guest.B1.Whir.OsSites
public import Mathlib.Tactic.Continuity
import LeanVM.Guest.B1.Bits.GrindRc
import LeanVM.Guest.B1.Bits.GrindData
import LeanVM.Guest.B1.Common.Vc
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The fold rounds at fixed values

`gc_blk`: an inline `grind_check` whose word passes, on memories holding the window table and
agreeing with `rd0` below `2^11` (`LowAgree`), at its honest values (`gcVals` on `rd0`); its loads
read the window table on every memory holding it (`gc_loadsHold`), its windows exact (`gcInline_exact_of_vals`).

`RoundH rd fch coefs tabs cur i S xs`: what a round reads of the memory (its five words at
the cursor, `α` at `fch` slot `i`, `α, β` at `coefs` slots `2i, 2i + 1`, the window table);
`RoundsH`: `n` rounds' from `i`, their grinds passing. `osRound_completeA`, `osRounds_completeA`:
the inline rounds (`osRound`, its core `osRoundCore`) as blocks at fixed values on memories
agreeing with `rd0` below `2^11`, on free readers (`FreeHM`), leaving the claim of `roundsTr`, their
permutations writing their sponges' words (`osRoundsSites`, `PermD`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop} {c : OsCfg}

theorem ldT_rename (r : V → V) (s : Stmt) :
    ldT (s.rename r) = (ldT s).map (fun q ↦ (r q.1, r q.2.1, q.2.2)) := by
  cases s with
  | atom a => cases a <;> simp [Stmt.rename, Atom.rename, ldT]
  | _ => simp [Stmt.rename, ldT]

theorem renameList_ldT (r : V → V) : ∀ ss : List Stmt,
    (Stmt.renameList r ss).filterMap ldT = (ss.filterMap ldT).map (fun q ↦ (r q.1, r q.2.1, q.2.2))
  | [] => by simp [Stmt.renameList]
  | s :: ss => by
    rw [Stmt.renameList, List.filterMap_cons, List.filterMap_cons, ldT_rename, renameList_ldT r ss]
    cases ldT s <;> simp

theorem loadsHold_rename {rd : Reader} {σ : Val} (r : V → V) (ss : List Stmt) :
    LoadsHold rd σ (Stmt.renameList r ss) ↔ LoadsHold rd (σ ∘ r) ss := by
  unfold LoadsHold
  rw [renameList_ldT]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Function.comp]

theorem loadsHold_flatten {rd : Reader} {σ : Val} :
    ∀ L : List (List Stmt), LoadsHold rd σ L.flatten ↔ ∀ l ∈ L, LoadsHold rd σ l
  | [] => by simp [LoadsHold]
  | l :: L => by
    rw [List.flatten_cons, loadsHold_append, loadsHold_flatten L]
    simp

/-- **An inline `grind_check`'s loads** read the window table, at its honest values on any memory. -/
theorem gc_loadsHold {rd rd0 : Reader} {b o : ℕ} (hb : b ∈ grindBitsDeployed) {w tabs : V} {σ : Val}
    (ht : WinTabs rd (σ tabs))
    (hσ : ∀ k, 2 ≤ k → k < gcLen b → σ (.n (o + k - 2)) = gcVals rd0 b (σ w) (σ tabs) k) :
    LoadsHold rd σ (gcInlineT b o w tabs) := by
  obtain ⟨-, hT, hsum⟩ := gc_shape b hb
  have hτ : ∀ k, 2 ≤ k → k < gcLen b → (σ ∘ gcRen o w tabs) (.n k) = gcVals rd0 b (σ w) (σ tabs) k :=
    fun k h2 hk ↦ by rw [Function.comp, gcRen_own o w tabs h2]; exact hσ k h2 hk
  have hV0 : gcV b (σ w) 0 < 2 ^ 11 :=
    lt_of_lt_of_le (gcV_zero_lt hsum _) (Nat.pow_le_pow_right (by decide) hT)
  have e1 : (σ ∘ gcRen o w tabs) (.n 1) = σ tabs := rfl
  rw [gcInlineT, loadsHold_rename, gcPre, loadsHold_append, loadsHold_append, loadsHold_flatten]
  refine ⟨⟨?_, fun l hl ↦ ?_⟩, ?_⟩
  · have e : (gcHead b).filterMap ldT = [(.n (gcW b + 8), .n (gcW b + 7), 0)] := rfl
    intro q hq
    rw [e, List.mem_singleton] at hq
    subst hq
    show LoadHolds rd ((σ ∘ gcRen o w tabs) (.n (gcW b + 7))) 0 ((σ ∘ gcRen o w tabs) (.n (gcW b + 8)))
    have e7 : gcVals rd0 b (σ w) (σ tabs) (gcW b + 7) = σ tabs * gen ^ gcV b (σ w) 0 := gv_top_ptr
    have e8 : gcVals rd0 b (σ w) (σ tabs) (gcW b + 8) = eOfNat (gcV b (σ w) 0) := by
      rw [show gcW b + 8 = gcW b + 9 * 0 + 8 by ring]; exact gv_acc (i := 0) (by omega)
    rw [hτ _ (by omega) (by unfold gcLen; omega), hτ _ (by omega) (by unfold gcLen; omega), e7, e8]
    exact winTab_load ht hV0
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have hi' := List.mem_range.mp hi
    have e : (gcIterAt (gcW b) (i + 1)).filterMap ldT =
        [(.n (gcW b + 9 * (i + 1) + 7), .n (gcW b + 9 * (i + 1) + 6), 0)] := rfl
    intro q hq
    rw [e, List.mem_singleton] at hq
    subst hq
    show LoadHolds rd ((σ ∘ gcRen o w tabs) (.n (gcW b + 9 * (i + 1) + 6))) 0
      ((σ ∘ gcRen o w tabs) (.n (gcW b + 9 * (i + 1) + 7)))
    rw [hτ _ (by omega) (by unfold gcLen; omega), hτ _ (by omega) (by unfold gcLen; omega),
      gv_iter (by omega) (by omega) (by omega), gv_iter (by omega) (by omega) (by omega)]
    exact winTab_load ht (Nat.mod_lt _ (by positivity))
  · have e : (gcTailPre b).filterMap ldT = [] := rfl
    intro q hq
    rw [e] at hq
    exact absurd hq List.not_mem_nil

/-- **An inline `grind_check`**, its word at `wi` passing, at its honest values on `rd0`, its loads
in the window table. -/
theorem gc_blk {σ : Val} {b o wi ti : ℕ} (rd0 : Reader) (hl0 : LowDef 11 rd0)
    (hb : b ∈ grindBitsDeployed) (hwo : wi < o) (hto : ti < o)
    (hlow : ((σ (.n wi)).limb 0).lane.toNat % 2 ^ b = 0)
    (hag0 : ∀ C rd, H C rd → LowAgree rd rd0) (hfr : FreeHM M H)
    (htM : ∀ C rd, HM M H C rd → WinTabs rd (σ (.n ti))) :
    BlkA M H σ o (o + (gcLen b - 2)) (gcInlineT b o (.n wi) (.n ti)) (fun _ ↦ True) := by
  refine BlkA.mk (fun i ↦ gcVals rd0 b (σ (.n wi)) (σ (.n ti)) (i + 2 - o))
    (fun C rd hH' σ' ha hr ↦ ⟨?_, trivial⟩) (fun C rd hH' σ' ha hr rd' hm ↦ ?_) fun σ' ha hr ↦ ?_
  · have ht := htM C rd (.inl hH')
    have hag := hag0 C rd hH'
    have ew : σ' (.n wi) = σ (.n wi) := ha _ hwo
    have et : σ' (.n ti) = σ (.n ti) := ha _ hto
    have hh := gcInline_complete_of (C := C) (rd := rd) (gcRc_of_lowDef (le_refl 11) (hag.lowDef (hfr C rd (.inl hH')) hl0)) hb
      (o := o) (w := .n wi) (tabs := .n ti) (σ := σ') (by rw [et]; exact ht) (by rw [ew]; exact hlow)
      (fun k hk2 hk ↦ by
        rw [hr _ (by omega) (by omega), ew, et, gcVals_agree hag hb]
        dsimp only
        rw [show o + k - 2 + 2 - o = k by omega])
      trivial (kret := fun _ ↦ True)
    exact ((holdsList_flat _ (gcInlineT_flat b o _ _) True (fun _ ↦ True)).mp hh).1
  · have ew : σ' (.n wi) = σ (.n wi) := ha _ hwo
    have et : σ' (.n ti) = σ (.n ti) := ha _ hto
    exact gc_loadsHold (rd0 := rd0) hb (by rw [et]; exact htM _ rd' (.inr ⟨hm, rfl, C, rd, hH'⟩))
      fun k hk2 hk ↦ by
        rw [hr _ (by omega) (by omega), ew, et]
        dsimp only
        rw [show o + k - 2 + 2 - o = k by omega]
  · have ew : σ' (.n wi) = σ (.n wi) := ha _ hwo
    have et : σ' (.n ti) = σ (.n ti) := ha _ hto
    intro s hs
    obtain ⟨a, rfl, hx⟩ := gcInline_exact_of_vals (rd0 := rd0) (σ := σ') hb (fun k hk2 hk ↦ by
      rw [hr _ (by omega) (by omega), ew, et]
      dsimp only
      rw [show o + k - 2 + 2 - o = k by omega]) s hs
    exact fun _ ↦ hx

/-- **What a round reads of the memory**, from the sponge's state `S`. -/
def RoundH (rd : K → Option E) (fch coefs tabs cur : E) (i : ℕ) (S : KeccakState) (xs : List E) : Prop :=
  ReadsAt rd cur xs ∧ WinTabs rd tabs ∧ LoadHolds rd fch i (roundChs S xs).1 ∧
    LoadHolds rd coefs (2 * i) (roundChs S xs).2.1 ∧ LoadHolds rd coefs (2 * i + 1) (roundChs S xs).2.2

/-- **What `n` rounds from `i` read of the memory**, their grinds passing. -/
def RoundsH (rd : K → Option E) (fch coefs tabs : E) : ℕ → ℕ → KeccakState → E → E → List E → Prop
  | 0, _, _, _, _, _ => True
  | n + 1, i, S, cl, cur, xs =>
    RoundGrinds S (xs.take 5) ∧ RoundH rd fch coefs tabs cur i S (xs.take 5) ∧
      RoundsH rd fch coefs tabs n (i + 1) (roundState S (xs.take 5)) (roundClaimOf S cl (xs.take 5))
        (cur * gen ^ 5) (xs.drop 5)

/-- What a round leaves. -/
structure RoundOutA (c : OsCfg) (σ σ' : Val) (st st' : OsSt) (S : KeccakState) (xs : List E) : Prop where
  claim : σ' (.n st'.claim) = roundClaimOf S (σ (.n st.claim)) xs
  tok : σ' (.n st'.tok) = 0
  ok : st'.Ok c σ'
  cur : st'.cur σ' = st.cur σ * gen ^ 5
  co : st'.co = st.co + 5
  k : st.k ≤ st'.k
  /-- The round's permutations write their sponges' words. -/
  sites : ∀ ext, ∀ x ∈ osRoundSites c st.k st.tok ext S xs, PermD σ' x

theorem osRound_k (i : ℕ) (st : OsSt) : st.k ≤ (osRound c i st).2.k := by
  unfold osRound osRoundD osRoundC; dsimp only; omega

theorem osRound_state (i : ℕ) (st : OsSt) :
    (osRound c i st).2.cb = st.cb ∧ (osRound c i st).2.co = st.co + 5 ∧
      (osRound c i st).2.mats = st.mats := ⟨rfl, rfl, rfl⟩

/-- **One round, inline, as a block at fixed values**, from the sponge's state `S`: its
permutations' cells the honest ones (`rdS1`, `rdS3`, `rdS4`), its tokens zero. -/
theorem osRound_completeA (rd0 : Reader) (hl0 : LowDef 11 rd0) {i : ℕ} {st : OsSt}
    (σ : Val) (S : KeccakState) (xs : List E) (hxl : xs.length = 5) (hsf : st.Sf c)
    (hco : st.co + 5 < u128Bound) (hok : ∀ C rd, HM M H C rd → st.Ok c σ) (hg : RoundGrinds S xs)
    (hH : ∀ C rd, HM M H C rd → RoundH rd (σ (.n (osFch c))) (σ (.n (osCoefs c))) (σ (.n osTabs))
      (st.cur σ) i S xs)
    (hag0 : ∀ C rd, H C rd → LowAgree rd rd0) (hfr : FreeHM M H) :
    BlkA M H σ st.k (osRound c i st).2.k (osRound c i st).1
      (fun σ' ↦ RoundOutA c σ σ' st (osRound c i st).2 S xs ∧ AgreeBelow st.k σ σ') := by
  refine BlkA.of_ne fun ⟨C0, rd1, hH1⟩ ↦ ?_
  have k33 : osZ c + 2 ≤ st.k := hsf.k
  have kB : osB c + 39 ≤ st.k := hsf.kB
  obtain ⟨u0, w, c0, c1, n2, rfl⟩ : ∃ u0 w c0 c1 n2, xs = [u0, w, c0, c1, n2] := by
    match xs, hxl with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  set b := st.k with hb
  set S1 := rdS1 S [u0, w, c0, c1, n2] with hS1
  set S3 := rdS3 S [u0, w, c0, c1, n2] with hS3
  set S4 := rdS4 S [u0, w, c0, c1, n2] with hS4
  set cl := σ (.n st.claim) with hcl
  obtain ⟨hN, hG2, hSq⟩ := rd_sponges S u0 w c0 c1 n2
  set C := osRoundC b with hC
  set D := osRoundD b with hD
  have hgl : 3 ≤ gcLen foldGrind := by unfold gcLen; omega
  have hCb : C = b + 21 + (gcLen foldGrind - 2) := by rw [hC, osRoundC]; omega
  have hDC : D = C + 3 := rfl
  have hcb : st.cb < b := hsf.below.cb
  have hclk : st.claim < b := hsf.below.claim
  have hcur : ∀ C rd, HM M H C rd → ∀ t < 5,
      LoadHolds rd (σ (.n st.cb)) (st.co + t) ([u0, w, c0, c1, n2].getD t 0) := fun C rd hC' t ht ↦ by
    have := (hH C rd hC').1 t (by simpa using ht)
    rw [OsSt.cur, loadHolds_mul_gen_pow] at this
    rw [List.getD_eq_getElem _ _ (by simpa using ht)]
    exact this
  -- the four scalars
  set L1 : List E := [u0, u0, word 0 1, w, w, word 0 1, c0, c0, word 0 1, c1, c1, word 0 1] with hL1
  have A1 : BlkA M H σ b (b + 12) ((List.range 4).map fun t ↦ [osLd (b + 3 * t) st.cb (st.co + t),
      osCp (b + 1 + 3 * t) (b + 3 * t), osCst (b + 2 + 3 * t) (word 0 1)]).flatten
      (fun σ' ↦ ∀ j < 12, σ' (.n (b + j)) = L1.getD j 0) :=
    blk_lst L1 (by simp [hL1]) fun C rd hH σ' ha hv ↦ by
      have v : ∀ j < 12, σ' (.n (b + j)) = L1.getD j 0 := fun j hj ↦ hv j (by simp [hL1]; omega)
      refine ⟨?_, v⟩
      have ecb : σ' (.n st.cb) = σ (.n st.cb) := ha _ hcb
      have lc := hcur C rd hH
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
        List.cons_append, List.flatten_cons, List.flatten_nil, List.append_nil, allOk_cons, allOk_nil,
        and_true, stmtOk_atom, holds_load, holds_copy, holds_const, osLd, osCp, osCst, ecb]
      have w0 := v 0 (by omega); have w1 := v 1 (by omega); have w2 := v 2 (by omega)
      have w3 := v 3 (by omega); have w4 := v 4 (by omega); have w5 := v 5 (by omega)
      have w6 := v 6 (by omega); have w7 := v 7 (by omega); have w8 := v 8 (by omega)
      have w9 := v 9 (by omega); have w10 := v 10 (by omega); have w11 := v 11 (by omega)
      simp only [hL1, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero,
        show b + 3 = b + 3 * 1 by omega, show b + 4 = b + 1 + 3 * 1 by omega,
        show b + 5 = b + 2 + 3 * 1 by omega, show b + 6 = b + 3 * 2 by omega,
        show b + 7 = b + 1 + 3 * 2 by omega, show b + 8 = b + 2 + 3 * 2 by omega,
        show b + 9 = b + 3 * 3 by omega, show b + 10 = b + 1 + 3 * 3 by omega,
        show b + 11 = b + 2 + 3 * 3 by omega] at w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Nat.mul_zero, Nat.add_zero, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11]
      · simpa using lc 0 (by omega)
      · simpa using lc 1 (by omega)
      · simpa using lc 2 (by omega)
      · simpa using lc 3 (by omega)
  -- the four scalars' permutation
  have A2 := BlkA.seq (M := M) (H := H) (show b ≤ b + 12 by omega) (show b + 12 ≤ b + 12 + 3 by omega) A1
    (B := [osKeccak (osMsg [b + 1, b + 2, b + 4, b + 5, b + 7, b + 8, b + 10, b + 11] (osZ c)) st.tok
      (b + 12)])
    (OutB := fun σ' ↦ ∀ j < 3, σ' (.n (b + 12 + j)) = [challengeOf S1, powCell S1, 0].getD j 0)
    fun _ _ _ ↦ keccak_blk _ (osMsg_length _ _) hfr
  -- the nonce
  set L3 : List E := [n2, n2, word 0 4] with hL3
  have A3 := BlkA.seq (M := M) (H := H) (show b ≤ b + 12 + 3 by omega) (show b + 15 ≤ b + 18 by omega)
    (by simpa only [show b + 12 + 3 = b + 15 by omega] using A2)
    (B := [osLd (b + 15) st.cb (st.co + 4), osCp (b + 16) (b + 15), osCst (b + 17) (word 0 4)])
    (OutB := fun σ' ↦ ∀ j < 3, σ' (.n (b + 15 + j)) = L3.getD j 0) fun σ3 ha3 _ ↦
    blk_lst L3 (by simp [hL3]) fun C rd hH σ' ha hv ↦ by
      have v : ∀ j < 3, σ' (.n (b + 15 + j)) = L3.getD j 0 := fun j hj ↦ hv j (by simp [hL3]; omega)
      refine ⟨?_, v⟩
      have ecb : σ' (.n st.cb) = σ (.n st.cb) := by rw [ha _ (by omega), ha3 _ hcb]
      have v0 := v 0 (by omega); have v1 := v 1 (by omega); have v2 := v 2 (by omega)
      simp only [hL3, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero,
        show b + 15 + 1 = b + 16 by omega, show b + 15 + 2 = b + 17 by omega] at v0 v1 v2
      simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_copy, holds_const,
        osLd, osCp, osCst, ecb, v0, v1, v2]
      simpa using hcur C rd hH 4 (by omega)
  -- the nonce's permutation
  have A4 := BlkA.seq (M := M) (H := H) (show b ≤ b + 18 by omega) (show b + 18 ≤ b + 18 + 3 by omega) A3
    (B := [osKeccak (osMsg [b + 16, b + 17] (osZ c)) (b + 14) (b + 18)])
    (OutB := fun σ' ↦ ∀ j < 3, σ' (.n (b + 18 + j)) = [challengeOf S3, powCell S3, 0].getD j 0)
    fun _ _ _ ↦ keccak_blk _ (osMsg_length _ _) hfr
  -- the grind
  have hlow : ((powCell S3).limb 0).lane.toNat % 2 ^ foldGrind = 0 := by
    have hg' : (rdS2 S [u0, w, c0, c1]).GrindOk foldGrind n2 := by
      simpa [RoundGrinds, show _root_.LeanVM.Parameters.Whir.foldGrindingBits = foldGrind from rfl] using hg
    have := (grindOk_iff (by decide) n2).mp hg'
    rw [hN] at this
    exact this
  have A5 := BlkA.seq (M := M) (H := H) (show b ≤ b + 21 by omega)
    (show b + 21 ≤ b + 21 + (gcLen foldGrind - 2) by omega)
    (by simpa only [show b + 18 + 3 = b + 21 by omega] using A4)
    (B := gcInlineT foldGrind (b + 21) (.n (b + 19)) (.n osTabs)) (OutB := fun _ ↦ True)
    fun σ5 ha5 ho5 ↦ by
      have e1 : σ5 (.n (b + 19)) = powCell S3 := by simpa using (ho5 C0 rd1 hH1).2 1 (by omega)
      refine gc_blk (b := foldGrind) (o := b + 21) (wi := b + 19) (ti := osTabs) rd0 hl0 (by decide)
        (by omega) (by simp only [osTabs]; omega) (by rw [e1]; exact hlow) hag0 hfr fun C rd hC' ↦ by
        rw [ha5 _ (by simp only [osTabs]; omega)]
        exact (hH C rd hC').2.1
  rw [← hCb] at A5
  -- `β`'s permutation
  have A6 := BlkA.seq (M := M) (H := H) (show b ≤ C by omega) (show C ≤ C + 3 by omega) A5
    (B := [osKeccak (osMsg [] (osZ c)) (b + 20) C])
    (OutB := fun σ' ↦ ∀ j < 3, σ' (.n (C + j)) = [challengeOf S4, powCell S4, 0].getD j 0)
    fun _ _ _ ↦ keccak_blk _ (osMsg_length _ _) hfr
  -- `α` and `β` stored
  have hch : roundChs S [u0, w, c0, c1, n2] = (challengeOf S3, challengeOf S3, challengeOf S4) := by
    simp only [roundChs, List.getD_cons_zero, List.getD_cons_succ]
    rw [hSq, hG2]
  have A7 := BlkA.seq (M := M) (H := H) (show b ≤ C + 3 by omega) (show C + 3 ≤ C + 3 by omega) A6
    (B := [osLd (b + 18) (osFch c) i, osLd (b + 18) (osCoefs c) (2 * i), osLd C (osCoefs c) (2 * i + 1)])
    (OutB := fun _ ↦ True) fun σ7 ha7 ho7 ↦ stores_blk fun C' rd hC' σ' ha ↦ by
      obtain ⟨⟨⟨_, hv4⟩, -⟩, hv6⟩ := ho7 C0 rd1 hH1
      obtain ⟨-, -, l1, l2, l3⟩ := hH C' rd hC'
      rw [hch] at l1 l2 l3
      have eB : σ' (.n (b + 18)) = challengeOf S3 := by rw [ha _ (by omega)]; simpa using hv4 0 (by omega)
      have eC : σ' (.n C) = challengeOf S4 := by rw [ha _ (by omega)]; simpa using hv6 0 (by omega)
      have ef : σ' (.n (osFch c)) = σ (.n (osFch c)) := by
        rw [ha _ (by simp only [osFch]; omega), ha7 _ (by simp only [osFch]; omega)]
      have ec : σ' (.n (osCoefs c)) = σ (.n (osCoefs c)) := by
        rw [ha _ (by simp only [osCoefs]; omega), ha7 _ (by simp only [osCoefs]; omega)]
      simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd, eB, eC, ef, ec]
      exact ⟨l1, l2, l3⟩
  -- the folded claim
  set al := challengeOf S3 with hal
  set be := challengeOf S4 with hbe
  set L8 : List E := [be * c0, u0 + be * c0, u0 + cl, al * w, u0 + cl + al * w, c0 + c1,
    be * (c0 + c1), u0 + cl + al * w + be * (c0 + c1), al * (u0 + cl + al * w + be * (c0 + c1)),
    u0 + be * c0 + al * (u0 + cl + al * w + be * (c0 + c1))] with hL8
  have A8 := BlkA.seq (M := M) (H := H) (show b ≤ C + 3 by omega) (show C + 3 ≤ C + 3 + 10 by omega) A7
    (B := [osMul D C (b + 6), osAdd (D + 1) b D, osAdd (D + 2) b st.claim,
      osMul (D + 3) (b + 18) (b + 3), osAdd (D + 4) (D + 2) (D + 3), osAdd (D + 5) (b + 6) (b + 9),
      osMul (D + 6) C (D + 5), osAdd (D + 7) (D + 4) (D + 6), osMul (D + 8) (b + 18) (D + 7),
      osAdd (D + 9) (D + 1) (D + 8)])
    (OutB := fun σ' ↦ ∀ j < 10, σ' (.n (C + 3 + j)) = L8.getD j 0) fun σ8 ha8 ho8 ↦
    blk_lst L8 (by simp [hL8]) fun C' rd hC' σ' ha hv ↦ by
      have v : ∀ j < 10, σ' (.n (C + 3 + j)) = L8.getD j 0 := fun j hj ↦ hv j (by simp [hL8]; omega)
      refine ⟨?_, v⟩
      obtain ⟨⟨⟨⟨⟨⟨hv1, _⟩, _⟩, hv4⟩, -⟩, hv6⟩, -⟩ := ho8 C0 rd1 hH1
      have g1 : ∀ j < 12, ∀ m, m = b + j → σ' (.n m) = L1.getD j 0 := fun j hj m hm ↦ by
        rw [ha _ (by omega), hm]; exact hv1 j hj
      have x0 := g1 0 (by omega) b (by omega); have x1 := g1 3 (by omega) (b + 3) (by omega)
      have x2 := g1 6 (by omega) (b + 6) (by omega); have x3 := g1 9 (by omega) (b + 9) (by omega)
      simp only [hL1, List.getD_cons_zero, List.getD_cons_succ] at x0 x1 x2 x3
      have eB : σ' (.n (b + 18)) = al := by rw [ha _ (by omega)]; simpa using hv4 0 (by omega)
      have eC : σ' (.n C) = be := by rw [ha _ (by omega)]; simpa using hv6 0 (by omega)
      have ecl : σ' (.n st.claim) = cl := by rw [ha _ (by omega), ha8 _ hclk]
      have d0 := v 0 (by omega); have d1 := v 1 (by omega); have d2 := v 2 (by omega)
      have d3 := v 3 (by omega); have d4 := v 4 (by omega); have d5 := v 5 (by omega)
      have d6 := v 6 (by omega); have d7 := v 7 (by omega); have d8 := v 8 (by omega)
      have d9 := v 9 (by omega)
      simp only [hL8, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at d0 d1 d2 d3 d4 d5 d6 d7 d8 d9
      simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, holds_add, osMul, osAdd,
        hDC, x0, x1, x2, x3, eB, eC, ecl, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9]
  have hk' : (osRound c i st).2.k = C + 3 + 10 := rfl
  have hstm : (osRound c i st).1 =
      ((List.range 4).map fun t ↦ [osLd (b + 3 * t) st.cb (st.co + t),
          osCp (b + 1 + 3 * t) (b + 3 * t), osCst (b + 2 + 3 * t) (word 0 1)]).flatten ++
        [osKeccak (osMsg [b + 1, b + 2, b + 4, b + 5, b + 7, b + 8, b + 10, b + 11] (osZ c)) st.tok
          (b + 12)] ++
        [osLd (b + 15) st.cb (st.co + 4), osCp (b + 16) (b + 15), osCst (b + 17) (word 0 4)] ++
        [osKeccak (osMsg [b + 16, b + 17] (osZ c)) (b + 14) (b + 18)] ++
        gcInlineT foldGrind (b + 21) (.n (b + 19)) (.n osTabs) ++
        [osKeccak (osMsg [] (osZ c)) (b + 20) C] ++
        [osLd (b + 18) (osFch c) i, osLd (b + 18) (osCoefs c) (2 * i), osLd C (osCoefs c) (2 * i + 1)] ++
        [osMul D C (b + 6), osAdd (D + 1) b D, osAdd (D + 2) b st.claim,
          osMul (D + 3) (b + 18) (b + 3), osAdd (D + 4) (D + 2) (D + 3), osAdd (D + 5) (b + 6) (b + 9),
          osMul (D + 6) C (D + 5), osAdd (D + 7) (D + 4) (D + 6), osMul (D + 8) (b + 18) (D + 7),
          osAdd (D + 9) (D + 1) (D + 8)] := by
    show osRoundCore c b st.cb st.co st.claim i st.tok = _
    unfold osRoundCore
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have hrc : roundClaimOf S cl [u0, w, c0, c1, n2] = roundClaim cl al be u0 w c0 c1 := by
    simp only [roundClaimOf, hch, List.getD_cons_zero, List.getD_cons_succ]
  rw [hk', hstm]
  refine BlkA.monoH A8.agree fun C' rd hC' σ' _ ⟨ho, hag⟩ ↦ ?_
  obtain ⟨⟨⟨⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩, -⟩, hv6⟩, -⟩, hv8⟩ := ho
  have hok' := (hok C' rd hC').agree hag
  -- the permutations' words
  have sites : ∀ ext, ∀ x ∈ osRoundSites c b st.tok ext S [u0, w, c0, c1, n2], PermD σ' x := by
    have hz := hok'.pad
    have v1 := hv1 1 (by omega); have v2 := hv1 2 (by omega); have v4 := hv1 4 (by omega)
    have v5 := hv1 5 (by omega); have v7 := hv1 7 (by omega); have v8 := hv1 8 (by omega)
    have v10 := hv1 10 (by omega); have v11 := hv1 11 (by omega)
    have n1 := hv3 1 (by omega); have n2' := hv3 2 (by omega)
    simp only [hL1, hL3, List.getD_cons_zero, List.getD_cons_succ, show b + 15 + 1 = b + 16 by omega,
      show b + 15 + 2 = b + 17 by omega] at v1 v2 v4 v5 v7 v8 v10 v11 n1 n2'
    intro ext x hx
    simp only [osRoundSites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> unfold PermD <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ]
    · refine ⟨osMsg_tag hz.1 hz.2 (ps := [(u0, dsObserve), (w, dsObserve), (c0, dsObserve), (c1, dsObserve)])
        rfl (by simp) (by simp only [List.map_cons, List.map_nil, v1, v2, v4, v5, v7, v8, v10, v11]; rfl), ?_,
        hv2 1 (by omega)⟩
      have := hv2 0 (by omega)
      simp only [List.getD_cons_zero, Nat.add_zero] at this
      exact this
    · refine ⟨osMsg_tag hz.1 hz.2 (ps := [(n2, dsPowNonce)]) rfl (by simp)
        (by simp only [List.map_cons, List.map_nil, n1, n2']; rfl), ?_, hv4 1 (by omega)⟩
      have := hv4 0 (by omega)
      simp only [List.getD_cons_zero, Nat.add_zero] at this
      exact this
    · refine ⟨osMsg_tag hz.1 hz.2 (ps := []) rfl (by simp) (by simp), ?_, hv6 1 (by omega)⟩
      have := hv6 0 (by omega)
      simp only [List.getD_cons_zero, Nat.add_zero] at this
      exact this
  have e9 : σ' (.n (D + 9)) = roundClaim cl al be u0 w c0 c1 := by
    have := hv8 9 (by omega)
    simp only [hL8, List.getD_cons_zero, List.getD_cons_succ] at this
    rw [hDC, this]; rfl
  refine ⟨⟨?_, by show σ' (.n (C + 2)) = 0; simpa using hv6 2 (by omega), ⟨⟨⟨?_, ?_, ?_, fun m hm ↦ ?_⟩, ?_, ?_⟩, hok'.mats, ?_⟩, ?_, rfl,
    by rw [hk']; omega, ?_⟩, hag⟩
  · rw [hrc]; exact e9
  · show C + 2 < C + 3 + 10; omega
  · show st.cb < C + 3 + 10; omega
  · show D + 9 < C + 3 + 10; omega
  · obtain ⟨a1, a2, a3⟩ := hsf.below.mats m hm
    exact ⟨by show _ < C + 3 + 10; omega, by show _ < C + 3 + 10; omega, by show _ < C + 3 + 10; omega⟩
  · exact hco
  · show osZ c + 2 ≤ C + 3 + 10; omega
  · exact hok'.pad
  · show σ' (.n st.cb) * gen ^ (st.co + 5) = σ (.n st.cb) * gen ^ st.co * gen ^ 5
    rw [hag _ hcb, pow_add, mul_assoc]
  · exact sites

/-! ## The rounds -/

theorem osRounds_k : ∀ (n i : ℕ) (st : OsSt), st.k ≤ (osRounds c i n st).2.k
  | 0, _, _ => le_rfl
  | n + 1, i, st => le_trans (osRound_k i st) (osRounds_k n (i + 1) _)

/-- **The rounds' memory from what it holds for them**: their words at the cursor, the table,
the challenges' slots with the grinds passing (`RoundsMem`). -/
theorem roundsH_of {rd : K → Option E} {fch coefs tabs : E} (ht : WinTabs rd tabs) :
    ∀ (n i : ℕ) (S : KeccakState) (cl cur : E) (xs : List E), xs.length = 5 * n → ReadsAt rd cur xs →
      RoundsMem rd fch coefs n i S cl xs → RoundsH rd fch coefs tabs n i S cl cur xs
  | 0, _, _, _, _, _, _, _, _ => trivial
  | n + 1, i, S, cl, cur, xs, hxl, hrd, ⟨hg, lg, la, lb, hm⟩ => by
    have hrd0 : ReadsAt rd cur (xs.take 5) := fun j hj ↦ by
      have := hrd j (by simp at hj; omega)
      simpa [List.getElem_take] using this
    have hrd1 : ReadsAt rd (cur * gen ^ 5) (xs.drop 5) := fun j hj ↦ by
      have := hrd (j + 5) (by simp at hj; omega)
      rw [loadHolds_mul_gen_pow, show 5 + j = j + 5 by ring]
      simpa [Nat.add_comm] using this
    rw [loadHolds_mul_gen_pow, Nat.add_zero] at lg la
    rw [loadHolds_mul_gen_pow] at lb
    exact ⟨hg, ⟨hrd0, ht, lg, la, lb⟩,
      roundsH_of ht n (i + 1) _ _ _ (xs.drop 5) (by simp [hxl]; omega) hrd1 hm⟩

/-- **`n` inline rounds as a block at fixed values**, from the sponge's state `S`. -/
theorem osRounds_completeA (rd0 : Reader) (hl0 : LowDef 11 rd0) (hfr : FreeHM M H) :
    ∀ (n i : ℕ) (st : OsSt) (σ : Val) (S : KeccakState) (xs : List E), st.Sf c →
      st.co + 5 * n < u128Bound → (∀ C rd, HM M H C rd → st.Ok c σ) → xs.length = 5 * n →
      (∀ C rd, HM M H C rd → RoundsH rd (σ (.n (osFch c))) (σ (.n (osCoefs c))) (σ (.n osTabs)) n i S
        (σ (.n st.claim)) (st.cur σ) xs) → (∀ C rd, H C rd → LowAgree rd rd0) →
      BlkA M H σ st.k (osRounds c i n st).2.k (osRounds c i n st).1
        (fun σ' ↦ RoundsOut σ σ' st (osRounds c i n st).2 (roundsTr n S (σ (.n st.claim)) xs) n ∧
          AgreeBelow st.k σ σ' ∧ ∀ ext, ∀ x ∈ osRoundsSites c i n st ext S xs, PermD σ' x) := by
  intro n
  induction n with
  | zero =>
    intro i st σ S xs hsf hco hok _ _ _
    rw [show osRounds c i 0 st = ([], st) from rfl]
    refine BlkA.of_ne fun ⟨C0, rd1, hH1⟩ ↦ BlkA.nil fun σ' ha ↦ ⟨?_, ha, fun _ x hx ↦ by
      simp [osRoundsSites] at hx⟩
    obtain ⟨-, e3, e4⟩ := OsSt.agree hsf.below ha
    exact ⟨by rw [e4]; simp, by rw [ha _ hsf.below.tok]; rfl, e3, by simp, hsf.below,
      ((hok C0 rd1 hH1).agree ha).mats, le_rfl⟩
  | succ n ih =>
    intro i st σ S xs hsf hco hok hxl hR hag0
    refine BlkA.of_ne fun ⟨C0, rd1, hH1⟩ ↦ ?_
    set w := xs.take 5 with hw
    have hw5 : w.length = 5 := by simp [hw, hxl]
    have hA := osRound_completeA (M := M) (H := H) rd0 hl0 (i := i) σ S w hw5 hsf
      (by omega) hok (hR C0 rd1 hH1).1 (fun C rd hH ↦ (hR C rd hH).2.1) hag0 hfr
    set st1 := (osRound c i st).2 with hst1
    have hk1 : st.k ≤ st1.k := osRound_k _ _
    have hk2 : st1.k ≤ (osRounds c (i + 1) n st1).2.k := osRounds_k _ _ _
    have e : osRounds c i (n + 1) st = ((osRound c i st).1 ++ (osRounds c (i + 1) n st1).1,
        (osRounds c (i + 1) n st1).2) := rfl
    rw [e]
    set cl := σ (.n st.claim) with hcl
    have hRt : roundsTr (n + 1) S cl xs =
        roundsTr n (roundState S w) (roundClaimOf S cl w) (xs.drop 5) := rfl
    refine BlkA.mono (BlkA.seq hk1 hk2 hA (OutB := fun σ' ↦
        RoundsOut σ σ' st (osRounds c (i + 1) n st1).2 (roundsTr (n + 1) S cl xs) (n + 1) ∧
          ∀ x ∈ osRoundsSites c (i + 1) n st1 false (roundState S w) (xs.drop 5), PermD σ' x)
        fun σ1 ha1 ho1 ↦ ?_) fun σ' ⟨⟨r1, ha'⟩, ho, hs⟩ ↦ ⟨ho, ha', fun ext x hx ↦ ?_⟩
    swap
    · simp only [osRoundsSites, List.mem_append] at hx
      rcases hx with hx | hx
      · exact r1.sites ext x hx
      · exact hs x hx
    obtain ⟨ro, _⟩ := ho1 C0 rd1 hH1
    have ec : σ1 (.n st1.claim) = roundClaimOf S cl w := ro.claim
    have hih := ih (i + 1) st1 σ1 (roundState S w) (xs.drop 5) ro.ok.sf (by rw [ro.co]; omega)
      (fun _ _ _ ↦ ro.ok) (by simp [hxl]; omega) (fun C rd hH ↦ by
        have := hsf.kB
        rw [ec, ro.cur, ha1 (osFch c) (by simp only [osFch]; omega),
          ha1 (osCoefs c) (by simp only [osCoefs]; omega), ha1 osTabs (by simp only [osTabs]; omega)]
        exact (hR C rd hH).2.2) hag0
    rw [ec, ← hRt] at hih
    refine BlkA.monoH hih fun C rd hH σ' ha ⟨ho, _, hs⟩ ↦ ⟨⟨?_, ?_, ho.claim, ?_, ho.below, ho.mats,
      le_trans hk1 ho.k⟩, hs false⟩
    · rw [ho.cur, ro.cur, mul_assoc, ← pow_add]
      ring_nf
    · rw [ho.tok]; simp only [Nat.add_one_ne_zero, ↓reduceIte]
      split_ifs with hn
      · exact ro.tok
      · rfl
    · rw [ho.co, ro.co]; ring

end
end LeanVM.Guest.B1.Whir
