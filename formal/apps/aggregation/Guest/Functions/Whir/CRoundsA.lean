/-
  Guest.Functions.Whir.CRoundsA

  The fold rounds, inline, as blocks at fixed values.
-/

module

import Guest.Functions.Whir.CAtoms
public import Guest.Functions.Whir.CLow
import Guest.Functions.Whir.RoundComplete
import Guest.Functions.Bits.GrindWin
public import Guest.Functions.Whir.CBlk
public import Mathlib.Tactic.Continuity
import Guest.Functions.Bits.GrindRc
import Guest.Functions.Bits.GrindData
import Guest.Functions.Common.Vc
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The fold rounds at fixed values

`gc_blk`: an inline `grind_check` whose word passes, on memories holding the window table and
agreeing with `rd0` below `2^11` (`LowAgree`), at its honest values (`gcVals` on `rd0`); its loads
read the window table on every memory holding it (`gc_loadsHold`), its windows exact (`gcInline_exact_of_vals`).

`RoundH rd fch coefs tabs cur i S xs a`: what a round reads of the memory (its five words at
the cursor, `α` at `fch` slot `i`, `α, β` at `coefs` slots `2i, 2i + 1`, the window table) and its
last permutation's output run at `a` (`RunHeld`); `RoundsH`: `n` rounds' from `i`, their grinds
passing. `osRound_completeA`, `osRounds_completeA`: the inline rounds (`osRound`, its core
`osRoundCore`) as blocks at fixed values on memories agreeing with `rd0` below `2^11`, from a
pointer naming the sponge (`PtrAt`), leaving the claim of `roundsTr` and the pointer to the last
round's output run.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript
open Common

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
    (hag0 : ∀ C rd, H C rd → LowAgree rd rd0)
    (htM : ∀ C rd, HM M H C rd → WinTabs rd (σ (.n ti))) :
    BlkA M H σ o (o + (gcLen b - 2)) (gcInlineT b o (.n wi) (.n ti)) (fun _ ↦ True) := by
  refine BlkA.mk (fun i ↦ gcVals rd0 b (σ (.n wi)) (σ (.n ti)) (i + 2 - o))
    (fun C rd hH' σ' ha hr ↦ ⟨?_, trivial⟩) (fun C rd hH' σ' ha hr rd' hm ↦ ?_) fun σ' ha hr ↦ ?_
  · have ht := htM C rd (.inl hH')
    have hag := hag0 C rd hH'
    have ew : σ' (.n wi) = σ (.n wi) := ha _ hwo
    have et : σ' (.n ti) = σ (.n ti) := ha _ hto
    have hh := gcInline_complete_of (C := C) (rd := rd) (gcRc_of_lowDef (le_refl 11) (hag.lowDef hl0)) hb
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

/-- **What a round reads of the memory**, from the sponge's state `S`: its five words at the
cursor, the window table, `α` at `fch` slot `i`, `α, β` at `coefs` slots `2i, 2i + 1`. -/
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

/-- What a round leaves: the folded claim, the sponge its last permutation's output run, the
state's invariants. -/
structure RoundOutA (c : OsCfg) (σ σ' : Val) (st st' : OsSt) (S : KeccakState) (xs : List E) :
    Prop where
  claim : σ' (.n st'.claim) = roundClaimOf S (σ (.n st.claim)) xs
  run : st'.run = true
  sp : RunOf σ' (osRun st'.sp 13) (roundState S xs)
  ok : st'.Ok c σ'
  cur : st'.cur σ' = st.cur σ * gen ^ 5
  co : st'.co = st.co + 5
  k : st.k ≤ st'.k

theorem osRound_k (i : ℕ) (st : OsSt) : st.k ≤ (osRound c i st).2.k := by
  unfold osRound osRoundD osRoundC; dsimp only; unfold osPad; split <;> dsimp only <;> omega

theorem osRound_state (i : ℕ) (st : OsSt) :
    (osRound c i st).2.cb = st.cb ∧ (osRound c i st).2.co = st.co + 5 ∧
      (osRound c i st).2.mats = st.mats := ⟨rfl, rfl, rfl⟩

/-- **One round, inline, as a block at fixed values**, from the sponge holding the state `S`:
its permutations' output runs the honest ones (`rdS1`, `rdS3`, `rdS4`), the sponge then the
last. -/
theorem osRound_completeA (rd0 : Reader) (hl0 : LowDef 11 rd0) {i : ℕ} {st : OsSt}
    (σ : Val) (S : KeccakState) (xs : List E) (hxl : xs.length = 5) (hsf : st.Sf c)
    (hco : st.co + 5 < u128Bound) (hok : ∀ C rd, HM M H C rd → st.Ok c σ) (hg : RoundGrinds S xs)
    (hsp : ∀ C rd, HM M H C rd → SpHeld rd σ st.run st.sp S)
    (hH : ∀ C rd, HM M H C rd → RoundH rd (σ (.n (osFch c))) (σ (.n (osCoefs c))) (σ (.n osTabs))
      (st.cur σ) i S xs)
    (hag0 : ∀ C rd, H C rd → LowAgree rd rd0) :
    BlkA M H σ st.k (osRound c i st).2.k (osRound c i st).1
      (fun σ' ↦ RoundOutA c σ σ' st (osRound c i st).2 S xs ∧ AgreeBelow st.k σ σ') := by
  refine BlkA.of_ne fun ⟨C0, rd1, hH1⟩ ↦ ?_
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
  have hcb : st.cb < b := hsf.below.cb
  have hclk : st.claim < b := hsf.below.claim
  have hspk : st.sp < b := hsf.below.sp
  obtain ⟨ss, p, q, e⟩ : ∃ ss p q, osPad st.pad (b + 17) = (ss, p, q) := ⟨_, _, _, rfl⟩
  have hpq : b + 17 ≤ q ∧ p + 5 ≤ q := by
    cases hpad : st.pad with
    | none =>
      rw [hpad] at e
      simp only [osPad, Prod.mk.injEq] at e
      obtain ⟨-, h1, h2⟩ := e
      omega
    | some p0 =>
      have := hsf.below.pad p0 hpad
      rw [hpad] at e
      simp only [osPad, Prod.mk.injEq] at e
      obtain ⟨-, h1, h2⟩ := e
      omega
  set P := q + 16 with hP
  set C := osRoundC P with hC
  set D := osRoundD P with hD
  have hgl : 3 ≤ gcLen foldGrind := by unfold gcLen; omega
  have hCb : C = P + 13 + (gcLen foldGrind - 2) := by rw [hC, osRoundC]; omega
  have hDC : D = C + 13 := rfl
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
  -- the state's five cells, copied from the run or loaded through the pointer
  have A2 := BlkA.seq (M := M) (H := H) (show b ≤ b + 12 by omega) (show b + 12 ≤ b + 17 by omega) A1
    (B := osStIn st.run st.sp (b + 12)) (OutB := fun σ' ↦ (osRun (b + 12) 5).map σ' = capOf S)
    fun σ1 ha1 _ ↦ stIn_blk (by omega) (fun h ↦ by have := hsf.below.run h; omega)
      fun C rd hC ↦ (OsSt.spHeld_agree hsf.below ha1 (hsp C rd hC))
  -- the padding run
  have A3 := BlkA.seq (M := M) (H := H) (show b ≤ b + 17 by omega) (show b + 17 ≤ q by omega) A2
    (B := ss) (OutB := fun σ' ↦ PadRunOk σ' p) fun σ2 ha2 _ ↦ by
      have h := osPad_blk (M := M) (H := H) (σ := σ2) (k := b + 17) (pad := st.pad)
        (fun p0 h ↦ by have := hsf.below.pad p0 h; omega)
        (fun C rd hC ↦ OsSt.padOk_agree hsf.below ha2 (hok C rd hC).pad)
      rw [e] at h
      exact h
  -- the four scalars' permutation, over the words loaded through the pointer
  set ps4 : List (E × ℕ) := [(u0, dsObserve), (w, dsObserve), (c0, dsObserve), (c1, dsObserve)]
    with hps4
  have A4 := BlkA.seq (M := M) (H := H) (show b ≤ q by omega) (show q ≤ q + 13 by omega) A3
    (B := [osPerm 4 [b + 1, b + 2, b + 4, b + 5, b + 7, b + 8, b + 10, b + 11] (p + 1) (b + 12) q])
    (OutB := fun σ' ↦ RunOf σ' (osRun q 13) S1) fun σ3 _ ho3 ↦ by
      obtain ⟨⟨v1, hc⟩, hz⟩ := ho3 C0 rd1 hH1
      have hx : [b + 1, b + 2, b + 4, b + 5, b + 7, b + 8, b + 10, b + 11].map (fun j ↦ σ3 (.n j)) =
          ps4.flatMap fun p ↦ [p.1, word 0 p.2] := by
        have g : ∀ j < 12, ∀ m, m = b + j → σ3 (.n m) = L1.getD j 0 := fun j hj m hm ↦ by
          rw [hm]; exact v1 j hj
        simp only [List.map_cons, List.map_nil, hps4, List.flatMap_cons, List.flatMap_nil,
          List.cons_append, List.nil_append, List.append_nil, word_dsObserve,
          g 1 (by omega) _ rfl, g 2 (by omega) _ rfl, g 4 (by omega) _ rfl, g 5 (by omega) _ rfl,
          g 7 (by omega) _ rfl, g 8 (by omega) _ rfl, g 10 (by omega) _ rfl, g 11 (by omega) _ rfl,
          hL1, List.getD_cons_zero, List.getD_cons_succ]
      exact permS_blk (ps := ps4) rfl (by simp) (by simp) rfl
        (fun j hj ↦ by simp at hj; omega) (by omega) (by omega) hx (by simpa using hz) (by omega) hc
  -- the nonce
  set L3 : List E := [n2, n2, word 0 4] with hL3
  have A5 := BlkA.seq (M := M) (H := H) (show b ≤ q + 13 by omega) (show q + 13 ≤ q + 16 by omega) A4
    (B := [osLd (q + 13) st.cb (st.co + 4), osCp (q + 14) (q + 13), osCst (q + 15) (word 0 4)])
    (OutB := fun σ' ↦ ∀ j < 3, σ' (.n (q + 13 + j)) = L3.getD j 0) fun σ4 ha4 _ ↦
    blk_lst L3 (by simp [hL3]) fun C rd hH σ' ha hv ↦ by
      have v : ∀ j < 3, σ' (.n (q + 13 + j)) = L3.getD j 0 := fun j hj ↦ hv j (by simp [hL3]; omega)
      refine ⟨?_, v⟩
      have ecb : σ' (.n st.cb) = σ (.n st.cb) := by rw [ha _ (by omega), ha4 _ hcb]
      have v0 := v 0 (by omega); have v1 := v 1 (by omega); have v2 := v 2 (by omega)
      simp only [hL3, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero,
        show q + 13 + 1 = q + 14 by omega, show q + 13 + 2 = q + 15 by omega] at v0 v1 v2
      simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_copy, holds_const,
        osLd, osCp, osCst, ecb, v0, v1, v2]
      simpa using hcur C rd hH 4 (by omega)
  -- the nonce's permutation, over the first's output run
  have A6 := BlkA.seq (M := M) (H := H) (show b ≤ q + 16 by omega) (show P ≤ P + 13 by omega) A5
    (B := [osPerm 1 [q + 14, q + 15] (p + 1) (q + 8) P])
    (OutB := fun σ' ↦ RunOf σ' (osRun P 13) S3) fun σ5 _ ho5 ↦ by
      obtain ⟨⟨⟨_, hz⟩, rA⟩, v3⟩ := ho5 C0 rd1 hH1
      have hx : [q + 14, q + 15].map (fun j ↦ σ5 (.n j)) =
          [(n2, dsPowNonce)].flatMap fun p ↦ [p.1, word 0 p.2] := by
        have e1 := v3 1 (by omega); have e2 := v3 2 (by omega)
        simp only [hL3, List.getD_cons_zero, List.getD_cons_succ,
          show q + 13 + 1 = q + 14 by omega, show q + 13 + 2 = q + 15 by omega] at e1 e2
        simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, e1, e2]
        rfl
      exact permS_blk (ps := [(n2, dsPowNonce)]) rfl (by simp) (by simp) rfl
        (fun j hj ↦ by simp at hj; omega) (by omega) (by omega) hx (by simpa using hz) (by omega)
        (by simpa [Nat.add_assoc] using runOf_cap rA)
  -- the grind
  have hlow : ((powCell S3).limb 0).lane.toNat % 2 ^ foldGrind = 0 := by
    have hg' : (rdS2 S [u0, w, c0, c1]).GrindOk foldGrind n2 := by
      simpa [RoundGrinds, show Pcs.Parameters.Whir.foldGrindingBits = foldGrind from rfl] using hg
    have := (grindOk_iff (by decide) n2).mp hg'
    rw [hN] at this
    exact this
  have A7 := BlkA.seq (M := M) (H := H) (show b ≤ P + 13 by omega)
    (show P + 13 ≤ P + 13 + (gcLen foldGrind - 2) by omega) A6
    (B := gcInlineT foldGrind (P + 13) (.n (P + 1)) (.n osTabs)) (OutB := fun _ ↦ True)
    fun σ6 ha6 ho6 ↦ by
      have e1 : σ6 (.n (P + 1)) = powCell S3 :=
        (runOf_osRun (ho6 C0 rd1 hH1).2 1 (by omega)).trans (cellsOfState_one _)
      refine gc_blk (b := foldGrind) (o := P + 13) (wi := P + 1) (ti := osTabs) rd0 hl0 (by decide)
        (by omega) (by simp only [osTabs]; omega) (by rw [e1]; exact hlow) hag0 fun C rd hC' ↦ by
        rw [ha6 _ (by simp only [osTabs]; omega)]
        exact (hH C rd hC').2.1
  rw [← hCb] at A7
  -- `β`'s permutation
  have A8 := BlkA.seq (M := M) (H := H) (show b ≤ C by omega) (show C ≤ C + 13 by omega) A7
    (B := [osPerm 0 [] (p + 1) (P + 8) C])
    (OutB := fun σ' ↦ RunOf σ' (osRun C 13) S4) fun σ7 _ ho7 ↦ by
      obtain ⟨⟨⟨⟨⟨_, hz⟩, _⟩, _⟩, rB⟩, _⟩ := ho7 C0 rd1 hH1
      exact permS_blk (ps := []) rfl (by simp) (by simp) rfl (fun j hj ↦ by simp at hj)
        (by omega) (by omega) (by simp) (by simpa using hz) (by omega) (runOf_cap rB)
  -- `α` and `β` stored
  have hch : roundChs S [u0, w, c0, c1, n2] = (challengeOf S3, challengeOf S3, challengeOf S4) := by
    simp only [roundChs, List.getD_cons_zero, List.getD_cons_succ]
    rw [hSq, hG2]
  have A9 := BlkA.seq (M := M) (H := H) (show b ≤ C + 13 by omega) (show C + 13 ≤ C + 13 by omega) A8
    (B := [osLd P (osFch c) i, osLd P (osCoefs c) (2 * i), osLd C (osCoefs c) (2 * i + 1)])
    (OutB := fun _ ↦ True) fun σ8 ha8 ho8 ↦ stores_blk fun C' rd hC' σ' ha ↦ by
      obtain ⟨⟨⟨_, rB⟩, _⟩, rC⟩ := ho8 C0 rd1 hH1
      obtain ⟨-, -, l1, l2, l3⟩ := hH C' rd hC'
      rw [hch] at l1 l2 l3
      have eB : σ' (.n P) = challengeOf S3 := by
        rw [ha _ (by omega)]; exact (runOf_osRun rB 0 (by omega)).trans (cellsOfState_zero _)
      have eC : σ' (.n C) = challengeOf S4 := by
        rw [ha _ (by omega)]
        simpa using (runOf_osRun rC 0 (by omega)).trans (cellsOfState_zero _)
      have ef : σ' (.n (osFch c)) = σ (.n (osFch c)) := by
        rw [ha _ (by simp only [osFch]; omega), ha8 _ (by simp only [osFch]; omega)]
      have ec : σ' (.n (osCoefs c)) = σ (.n (osCoefs c)) := by
        rw [ha _ (by simp only [osCoefs]; omega), ha8 _ (by simp only [osCoefs]; omega)]
      simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd, eB, eC, ef, ec]
      exact ⟨l1, l2, l3⟩
  -- the folded claim
  set al := challengeOf S3 with hal
  set be := challengeOf S4 with hbe
  set L8 : List E := [be * c0, u0 + be * c0, u0 + cl, al * w, u0 + cl + al * w, c0 + c1,
    be * (c0 + c1), u0 + cl + al * w + be * (c0 + c1), al * (u0 + cl + al * w + be * (c0 + c1)),
    u0 + be * c0 + al * (u0 + cl + al * w + be * (c0 + c1))] with hL8
  have A10 := BlkA.seq (M := M) (H := H) (show b ≤ C + 13 by omega) (show C + 13 ≤ D + 10 by omega) A9
    (B := [osMul D C (b + 6), osAdd (D + 1) b D, osAdd (D + 2) b st.claim,
      osMul (D + 3) P (b + 3), osAdd (D + 4) (D + 2) (D + 3), osAdd (D + 5) (b + 6) (b + 9),
      osMul (D + 6) C (D + 5), osAdd (D + 7) (D + 4) (D + 6), osMul (D + 8) P (D + 7),
      osAdd (D + 9) (D + 1) (D + 8)])
    (OutB := fun σ' ↦ ∀ j < 10, σ' (.n (D + j)) = L8.getD j 0) fun σ9 ha9 ho9 ↦
    blk_lst L8 (by simp [hL8]; omega) fun C' rd hC' σ' ha hv ↦ by
      have v : ∀ j < 10, σ' (.n (D + j)) = L8.getD j 0 := fun j hj ↦ hv j (by simp [hL8]; omega)
      refine ⟨?_, v⟩
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv1, _⟩, _⟩, _⟩, _⟩, rB⟩, _⟩, rC⟩, _⟩ := ho9 C0 rd1 hH1
      have g1 : ∀ j < 12, ∀ m, m = b + j → σ' (.n m) = L1.getD j 0 := fun j hj m hm ↦ by
        rw [ha _ (by omega), hm]; exact hv1 j hj
      have x0 := g1 0 (by omega) b (by omega); have x1 := g1 3 (by omega) (b + 3) (by omega)
      have x2 := g1 6 (by omega) (b + 6) (by omega); have x3 := g1 9 (by omega) (b + 9) (by omega)
      simp only [hL1, List.getD_cons_zero, List.getD_cons_succ] at x0 x1 x2 x3
      have eB : σ' (.n P) = al := by
        rw [ha _ (by omega)]; exact (runOf_osRun rB 0 (by omega)).trans (cellsOfState_zero _)
      have eC : σ' (.n C) = be := by
        rw [ha _ (by omega)]
        simpa using (runOf_osRun rC 0 (by omega)).trans (cellsOfState_zero _)
      have ecl : σ' (.n st.claim) = cl := by rw [ha _ (by omega), ha9 _ hclk]
      have d0 := v 0 (by omega); have d1 := v 1 (by omega); have d2 := v 2 (by omega)
      have d3 := v 3 (by omega); have d4 := v 4 (by omega); have d5 := v 5 (by omega)
      have d6 := v 6 (by omega); have d7 := v 7 (by omega); have d8 := v 8 (by omega)
      have d9 := v 9 (by omega)
      simp only [hL8, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at d0 d1 d2 d3 d4 d5 d6 d7 d8 d9
      simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, holds_add, osMul, osAdd,
        x0, x1, x2, x3, eB, eC, ecl, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9]
  have hS4 : roundState S [u0, w, c0, c1, n2] = S4 := by
    simp only [roundState, List.getD_cons_zero, List.getD_cons_succ]
    rw [hSq]
  have hst2 : (osRound c i st).2 =
      { st with k := D + 10, sp := C, run := true, co := st.co + 5, claim := D + 9, pad := some p } := by
    have e' : osPad st.pad (st.k + 17) = (ss, p, q) := e
    simp only [osRound, e', hD, hP, hC]
  have hstm : (osRound c i st).1 =
      ((List.range 4).map fun t ↦ [osLd (b + 3 * t) st.cb (st.co + t),
          osCp (b + 1 + 3 * t) (b + 3 * t), osCst (b + 2 + 3 * t) (word 0 1)]).flatten ++
        osStIn st.run st.sp (b + 12) ++ ss ++
        [osPerm 4 [b + 1, b + 2, b + 4, b + 5, b + 7, b + 8, b + 10, b + 11] (p + 1) (b + 12) q] ++
        [osLd (q + 13) st.cb (st.co + 4), osCp (q + 14) (q + 13), osCst (q + 15) (word 0 4)] ++
        [osPerm 1 [q + 14, q + 15] (p + 1) (q + 8) P] ++
        gcInlineT foldGrind (P + 13) (.n (P + 1)) (.n osTabs) ++
        [osPerm 0 [] (p + 1) (P + 8) C] ++
        [osLd P (osFch c) i, osLd P (osCoefs c) (2 * i), osLd C (osCoefs c) (2 * i + 1)] ++
        [osMul D C (b + 6), osAdd (D + 1) b D, osAdd (D + 2) b st.claim,
          osMul (D + 3) P (b + 3), osAdd (D + 4) (D + 2) (D + 3), osAdd (D + 5) (b + 6) (b + 9),
          osMul (D + 6) C (D + 5), osAdd (D + 7) (D + 4) (D + 6), osMul (D + 8) P (D + 7),
          osAdd (D + 9) (D + 1) (D + 8)] := by
    show osRoundCore c b st.cb st.co st.claim i st.sp st.run st.pad = _
    unfold osRoundCore
    simp only [e, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have hrc : roundClaimOf S cl [u0, w, c0, c1, n2] = roundClaim cl al be u0 w c0 c1 := by
    simp only [roundClaimOf, hch, List.getD_cons_zero, List.getD_cons_succ]
  rw [hst2, hstm]
  refine BlkA.monoH A10.agree fun C' rd hC' σ' _ ⟨ho, hag⟩ ↦ ?_
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hpad⟩, _⟩, _⟩, _⟩, _⟩, rC⟩, _⟩, hv8⟩ := ho
  have hok' := (hok C' rd hC').agree hag
  have e9 : σ' (.n (D + 9)) = roundClaim cl al be u0 w c0 c1 := by
    have := hv8 9 (by omega)
    simp only [hL8, List.getD_cons_zero, List.getD_cons_succ] at this
    rw [this]; rfl
  refine ⟨⟨?_, rfl, ?_, ⟨⟨⟨?_, fun _ ↦ ?_, ?_, ?_, fun p0 hp0 ↦ ?_, fun m hm ↦ ?_⟩, hco, ?_⟩, hok'.mats,
    fun p0 hp0 ↦ ?_⟩, ?_, rfl, by show b ≤ D + 10; omega⟩, hag⟩
  · show σ' (.n (D + 9)) = _; rw [hrc]; exact e9
  · show RunOf σ' (osRun C 13) _; rw [hS4]; exact rC
  · show C < D + 10; omega
  · show C + 13 ≤ D + 10; omega
  · show st.cb < D + 10; omega
  · show D + 9 < D + 10; omega
  · cases Option.some.inj hp0; show p + 5 ≤ D + 10; omega
  · obtain ⟨a1, a2, a3⟩ := hsf.below.mats m hm
    exact ⟨by show _ < D + 10; omega, by show _ < D + 10; omega, by show _ < D + 10; omega⟩
  · have := hsf.k; show osHeadK c ≤ D + 10; omega
  · cases Option.some.inj hp0; exact hpad
  · show σ' (.n st.cb) * gen ^ (st.co + 5) = σ (.n st.cb) * gen ^ st.co * gen ^ 5
    rw [hag _ hcb, pow_add, mul_assoc]

/-! ## The rounds -/

/-- After a round the sponge is its last output run. -/
theorem osRounds_run : ∀ (n i : ℕ) (st : OsSt), (osRounds c i (n + 1) st).2.run = true
  | 0, _, _ => rfl
  | n + 1, i, st => osRounds_run n (i + 1) (osRound c i st).2

theorem osRounds_k : ∀ (n i : ℕ) (st : OsSt), st.k ≤ (osRounds c i n st).2.k
  | 0, _, _ => le_rfl
  | n + 1, i, st => le_trans (osRound_k i st) (osRounds_k n (i + 1) _)

/-- **The rounds' memory from what it holds for them**: their words at the cursor, the table,
the challenges' slots with the grinds passing (`RoundsMem`). -/
theorem roundsH_of {rd : K → Option E} {fch coefs tabs : E} (ht : WinTabs rd tabs) :
    ∀ (n i : ℕ) (S : KeccakState) (cl cur : E) (xs : List E), xs.length = 5 * n →
      ReadsAt rd cur xs → RoundsMem rd fch coefs n i S cl xs → RoundsH rd fch coefs tabs n i S cl cur xs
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

/-- **`n` inline rounds as a block at fixed values**, from the sponge holding the state `S`: the
sponge left holds the rounds' state. -/
theorem osRounds_completeA (rd0 : Reader) (hl0 : LowDef 11 rd0) :
    ∀ (n i : ℕ) (st : OsSt) (σ : Val) (S : KeccakState) (xs : List E), st.Sf c →
      st.co + 5 * n < u128Bound → (∀ C rd, HM M H C rd → st.Ok c σ) → xs.length = 5 * n →
      (∀ C rd, HM M H C rd → SpHeld rd σ st.run st.sp S) →
      (∀ C rd, HM M H C rd → RoundsH rd (σ (.n (osFch c))) (σ (.n (osCoefs c))) (σ (.n osTabs)) n i S
        (σ (.n st.claim)) (st.cur σ) xs) → (∀ C rd, H C rd → LowAgree rd rd0) →
      BlkA M H σ st.k (osRounds c i n st).2.k (osRounds c i n st).1
        (fun σ' ↦ RoundsOut σ σ' st (osRounds c i n st).2 (roundsTr n S (σ (.n st.claim)) xs) n ∧
          AgreeBelow st.k σ σ' ∧
          ∀ C rd, HM M H C rd → SpHeld rd σ' (osRounds c i n st).2.run (osRounds c i n st).2.sp
            (roundsTr n S (σ (.n st.claim)) xs).1) := by
  intro n
  induction n with
  | zero =>
    intro i st σ S xs hsf hco hok _ hsp _ _
    rw [show osRounds c i 0 st = ([], st) from rfl]
    refine BlkA.of_ne fun ⟨C0, rd1, hH1⟩ ↦ BlkA.nil fun σ' ha ↦
      ⟨?_, ha, fun C rd hH ↦ OsSt.spHeld_agree hsf.below ha (hsp C rd hH)⟩
    obtain ⟨-, e3, e4⟩ := OsSt.agree hsf.below ha
    exact ⟨by rw [e4]; simp, e3, by simp, hsf.below, ((hok C0 rd1 hH1).agree ha).mats,
      ((hok C0 rd1 hH1).agree ha).pad, le_rfl⟩
  | succ n ih =>
    intro i st σ S xs hsf hco hok hxl hsp hR hag0
    refine BlkA.of_ne fun ⟨C0, rd1, hH1⟩ ↦ ?_
    set w := xs.take 5 with hw
    have hw5 : w.length = 5 := by simp [hw, hxl]
    have hA := osRound_completeA (M := M) (H := H) rd0 hl0 (i := i) σ S w hw5 hsf
      (by omega) hok (hR C0 rd1 hH1).1 hsp (fun C rd hH ↦ (hR C rd hH).2.1) hag0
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
          ∀ C rd, HM M H C rd → SpHeld rd σ' (osRounds c (i + 1) n st1).2.run
            (osRounds c (i + 1) n st1).2.sp (roundsTr (n + 1) S cl xs).1)
        fun σ1 ha1 ho1 ↦ ?_) fun σ' ⟨⟨_, ha'⟩, ho, hs⟩ ↦ ⟨ho, ha', hs⟩
    obtain ⟨ro, _⟩ := ho1 C0 rd1 hH1
    have ec : σ1 (.n st1.claim) = roundClaimOf S cl w := ro.claim
    have hih := ih (i + 1) st1 σ1 (roundState S w) (xs.drop 5) ro.ok.sf (by rw [ro.co]; omega)
      (fun _ _ _ ↦ ro.ok) (by simp [hxl]; omega)
      (fun _ _ _ ↦ by simp only [SpHeld, ro.run, ↓reduceIte]; exact ro.sp)
      (fun C rd hH ↦ by
        have := hsf.kB
        rw [ec, ro.cur, ha1 (osFch c) (by simp only [osFch]; omega),
          ha1 (osCoefs c) (by simp only [osCoefs]; omega), ha1 osTabs (by simp only [osTabs]; omega)]
        exact (hR C rd hH).2.2) hag0
    rw [ec, ← hRt] at hih
    refine BlkA.monoH hih fun C rd hH σ' ha ⟨ho, _, hs⟩ ↦ ⟨⟨?_, ho.claim, ?_, ho.below, ho.mats,
      ho.pad, le_trans hk1 ho.k⟩, hs⟩
    · rw [ho.cur, ro.cur, mul_assoc, ← pow_add]
      ring_nf
    · rw [ho.co, ro.co]; ring

end
end LeanVM.Guest.Functions.Whir
