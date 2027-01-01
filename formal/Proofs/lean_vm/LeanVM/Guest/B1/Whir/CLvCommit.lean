/-
  LeanVM.Guest.B1.Whir.CLvCommit

  A non-final level's next commitment honestly: the root's halves absorbed, the OOD point and value,
  and the query nonce.
-/

module

public import LeanVM.Guest.B1.Whir.CLvMsg
import LeanVM.Guest.B1.Whir.CAtoms
public import LeanVM.Guest.B1.Whir.CLow
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# A non-final level's message, honestly

`osCommit_complete`: the next root's halves `x0, x1` read at the cursor into `level_roots` and
permuted from the sponge's state `S` (`commitP1`), the OOD point's first coordinate that output's
challenge, its pointer `t1`, the OOD point (`squeeze_point_from`, returning the pointer `t2` to the
state `S2`), the OOD value `y0` and the query nonce `nq` packed with their top limbs (`osPackTop_blk`)
and permuted from `S2` (`commitS3`), that output's challenge and proof-of-work lane
(`osLanes2_blk`). Its call's values: `commitCV`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Core.Value.Keccak (cellsOfState)

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop} {c : OsCfg}

/-- The root's halves' permutation from the state `S`. -/
def commitP1 (S : KeccakState) (x0 x1 : E) : KeccakState :=
  (⟨S, [(x0, dsObserve), (x1, dsObserve)]⟩ : Fs).perm

/-- The OOD value's and the query nonce's permutation from the state `S2`. -/
def commitS3 (S2 : KeccakState) (y0 nq : E) : KeccakState :=
  (⟨S2, [(y0, dsObserve), (nq, dsPowNonce)]⟩ : Fs).perm

/-- The commitment's call's values: `squeeze_point_from` at the pointer `t1`, the first coordinate,
the OOD point's slot `oz`, its returned pointer `t2`. -/
def commitCV (t1 ch oz t2 : E) : List (List E) := [[t1, ch, oz, t2]]

/-- A flat block holds where its statement list does. -/
theorem allOk_of_holdsList {C : CallRel} {rd : Reader} {σ : Val} {ss : List Stmt}
    (hf : ss.all Stmt.flat = true) (h : Stmt.HoldsList C rd σ ss True (fun _ ↦ True)) : AllOk C rd σ ss :=
  ((holdsList_flat ss hf True (fun _ ↦ True)).mp h).1

theorem osPackTop_eq (cb co tag y : ℕ) : osPackTop cb co tag y = osLd y cb co :: fsPackT (.n y) (y + 1) tag :=
  rfl

/-- **A word packed with its top limb** (`osPackTop`) at its honest values: the word `x` loaded,
its rate cells `Keccak.scalarCells x tag`. -/
theorem osPackTop_blk {σ : Val} {cb co tag y : ℕ} (x : E) (hcb : cb < y)
    (hl : ∀ C rd, HM M H C rd → LoadHolds rd (σ (.n cb)) co x) :
    BlkA M H σ y (y + 9) (osPackTop cb co tag y) (fun σ' ↦ σ' (.n y) = x ∧
      (σ' (.n (y + 6)), σ' (.n (y + 8))) = Keccak.scalarCells x tag) := by
  refine blk_lst (x :: (List.range 8).map (fsPackVals x tag)) (by simp) fun C rd hH σ' ha hv ↦ ?_
  have hx : σ' (.n y) = x := by simpa using hv 0 (by simp)
  have hp : ∀ i < 8, σ' (.n (y + 1 + i)) = fsPackVals (σ' (.n y)) tag i := fun i hi ↦ by
    rw [hx, show y + 1 + i = y + (i + 1) by omega, hv (i + 1) (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, hi]
  have hok : FsPackOk σ' (.n y) (y + 1) tag := fsPackOk_of_vals hp
  refine ⟨?_, hx, ?_⟩
  · rw [osPackTop_eq, allOk_cons]
    refine ⟨?_, allOk_of_holdsList (by simp [fsPackT, Stmt.flat]) ((holds_fsPackT _ _ _ _ _).mpr ⟨hok, trivial⟩)⟩
    simp only [osLd, stmtOk_atom, holds_load]
    rw [hx, ha _ hcb]
    exact hl C rd hH
  · have h5 := hp 5 (by omega)
    have h7 := hp 7 (by omega)
    rw [show y + 1 + 5 = y + 6 by omega, hx] at h5
    rw [show y + 1 + 7 = y + 8 by omega, hx] at h7
    rw [h5, h7]
    rfl

/-- **The challenge and the proof-of-work lane** (`osLanes2`) of an output run of the state `S` at
`J`: the challenge at `J + 18`, the lane at `J + 15`. -/
theorem osLanes2_blk {σ : Val} {J : ℕ} {S : KeccakState}
    (hS : ∀ C rd, HM M H C rd → σ (.n J) = cellsOfState S false 0 ∧ σ (.n (J + 1)) = cellsOfState S false 1) :
    BlkA M H σ (J + 12) (J + 19) (osLanes2 J) (fun σ' ↦ σ' (.n (J + 18)) = challengeOf S ∧
      σ' (.n (J + 15)) = powLane S) := by
  refine BlkA.of_ne fun ⟨C0, rd0, h0⟩ ↦ ?_
  obtain ⟨e0, e1⟩ := hS C0 rd0 h0
  refine blk_lst ((List.range 7).map (challengeLanesVals (cellsOfState S false 0) (cellsOfState S false 1)))
    (by simp) fun C rd hH σ' ha hv ↦ ?_
  have e0' : σ' (.n J) = cellsOfState S false 0 := by rw [ha _ (by omega), e0]
  have e1' : σ' (.n (J + 1)) = cellsOfState S false 1 := by rw [ha _ (by omega), e1]
  have hv' : ∀ i < 7, σ' (.n (J + 12 + i)) = challengeLanesVals (σ' (.n J)) (σ' (.n (J + 1))) i := fun i hi ↦ by
    rw [hv i (by simp; omega), e0', e1']
    simp [List.getD_eq_getElem?_getD, hi]
  have hok := challengeLanesOk_of_vals (s0 := .n J) (s1 := .n (J + 1)) (b := J + 12)
    (by rw [e1']; exact cellsOfState_limb2 _ _ (c := 1) (by decide)) hv'
  obtain ⟨vc, vl⟩ := challengeLanesT_values hok e0' e1'
  refine ⟨?_, by rw [show J + 18 = J + 12 + 6 by omega]; exact vc, by rw [show J + 15 = J + 12 + 3 by omega]; exact vl⟩
  rw [osLanes2_eq]
  exact allOk_of_holdsList (by simp [challengeLanesT, challengeT, Stmt.flat])
    ((holds_challengeLanesT _ _ _ _ _).mpr ⟨hok, trivial⟩)

/-- The root's halves at the cursor, copied with their tags, stored in `level_roots`. -/
def rootVals (x0 x1 : E) : List E := [x0, x0, word 0 1, x1, x1, word 0 1]

/-- **The root's halves** read at the cursor `cb·g^co` and stored at `level_roots`' slots
`2lvl + 2`, `2lvl + 3`, their cells beside them. -/
theorem rootCells_blk {σ : Val} {b cb co lvl : ℕ} (x0 x1 : E) (hcb : cb < b) (hr : osRoots c < b)
    (hl : ∀ C rd, HM M H C rd → LoadHolds rd (σ (.n cb)) co x0 ∧ LoadHolds rd (σ (.n cb)) (co + 1) x1 ∧
      LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 2) x0 ∧ LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 3) x1) :
    BlkA M H σ b (b + 6) [osLd b cb co, osCp (b + 1) b, osCst (b + 2) (word 0 1),
      osLd (b + 3) cb (co + 1), osCp (b + 4) (b + 3), osCst (b + 5) (word 0 1),
      osLd b (osRoots c) (2 * lvl + 2), osLd (b + 3) (osRoots c) (2 * lvl + 3)]
      (fun σ' ↦ ∀ j < 6, σ' (.n (b + j)) = (rootVals x0 x1).getD j 0) := by
  refine blk_lst (rootVals x0 x1) (by simp [rootVals]) fun C rd hH σ' ha hv ↦ ⟨?_, hv⟩
  have v0 := hv 0 (by simp [rootVals]); have v1 := hv 1 (by simp [rootVals])
  have v2 := hv 2 (by simp [rootVals]); have v3 := hv 3 (by simp [rootVals])
  have v4 := hv 4 (by simp [rootVals]); have v5 := hv 5 (by simp [rootVals])
  simp only [rootVals, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at v0 v1 v2 v3 v4 v5
  obtain ⟨l0, l1, l2, l3⟩ := hl C rd hH
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_copy, holds_const, osLd, osCp, osCst,
    v0, v1, v2, v3, v4, v5, ha _ hcb, ha _ hr, true_and]
  exact ⟨l0, l1, l2, l3⟩

/-- A word with a zero top limb is its own first rate cell. -/
theorem scalarCells_top0 {x : E} (h : x.limb 2 = 0) (t : ℕ) : Keccak.scalarCells x t = (x, word 0 t) := by
  have := fsPackCellT_cells (σ := fun v ↦ if v = .n 2 then word 0 t else x) (x := .n 0) (b := 1) (t := t)
    ⟨by simp, by simp⟩ (by simpa using h)
  simpa using this.symm

/-- **A non-final level's message, honestly**, from the sponge holding the state `S`: the root's
halves `x0, x1`, the OOD value `y0` and the query nonce `nq` read at the cursor, the root stored in
`level_roots`; the halves' permutation's output run held at `t1`, `squeeze_point_from` returning the
pointer `t2` to the state `S2`; the sponge then the last permutation's output run. -/
theorem osCommit_complete {c : OsCfg} {lvl : ℕ} {lv : OsLv} {st : OsSt} (σ : Val) (hsf : st.Sf c)
    (hok : ∀ C rd, HM M H C rd → st.Ok c σ) (hco : st.co + 4 < u128Bound) (S S2 : KeccakState)
    (x0 x1 y0 nq t1 t2 : E) (htop : x0.limb 2 = 0 ∧ x1.limb 2 = 0)
    (hoff : (lvl + 1) * ligColsCap < u128Bound)
    (hsp : ∀ C rd, HM M H C rd → SpHeld rd σ st.run st.sp S)
    (hrd : ∀ C rd, HM M H C rd → ReadsAt rd (st.cur σ) [x0, x1, y0, nq])
    (hroot : ∀ C rd, HM M H C rd → LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 2) x0 ∧
      LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 3) x1)
    (ht1 : ∀ C rd, HM M H C rd → StateAt rd t1 (commitP1 S x0 x1))
    (hspf : ∀ C rd, HM M H C rd → C (spfName lv.logCols)
      [t1, challengeOf (commitP1 S x0 x1), σ (.n (osOodz c)) * gen ^ ((lvl + 1) * ligColsCap)] [t2])
    (ht2 : ∀ C rd, HM M H C rd → PtrAt rd t2 S2) :
    BlkA M H σ st.k (osCommit c lvl lv st).2.k (osCommit c lvl lv st).1 (fun σ' ↦
      OsStep c σ σ' st (osCommit c lvl lv st).2 ∧
      σ' (.n (osCommit c lvl lv st).2.word0) = challengeOf (commitS3 S2 y0 nq) ∧
      σ' (.n (osCommit c lvl lv st).2.pow0) = powLane (commitS3 S2 y0 nq) ∧
      (osCommit c lvl lv st).2.ys = [(osCommit c lvl lv st).2.ys.getD 0 0] ∧
      σ' (.n ((osCommit c lvl lv st).2.ys.getD 0 0)) = y0 ∧
      (osCommit c lvl lv st).2.cur σ' = st.cur σ * gen ^ 4 ∧
      (osCommit c lvl lv st).2.claim = st.claim ∧
      cvOf (osCommit c lvl lv st).1 σ' = commitCV t1 (challengeOf (commitP1 S x0 x1))
        (σ (.n (osOodz c)) * gen ^ ((lvl + 1) * ligColsCap)) t2 ∧
      (osCommit c lvl lv st).2.run = true ∧
      RunOf σ' (osRun (osCommit c lvl lv st).2.sp 12) (commitS3 S2 y0 nq)) := by
  refine BlkA.of_ne fun ⟨C0, rd1, hH1⟩ ↦ ?_
  set b := st.k with hb
  set cb := st.cb with hcbd
  set co := st.co with hcod
  set row0 := (lvl + 1) * ligColsCap with hrow0
  set P1 := commitP1 S x0 x1 with hP1
  set S3 := commitS3 S2 y0 nq with hS3
  have kB : osB c + 36 ≤ b := hsf.kB
  have hcb : cb < b := hsf.below.cb
  have hspk : st.sp < b := hsf.below.sp
  obtain ⟨ss, p, j, e⟩ : ∃ ss p j, osPad st.pad (b + 10) = (ss, p, j) := ⟨_, _, _, rfl⟩
  have hpj : b + 10 ≤ j ∧ p + 4 ≤ j := by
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
  set s1 : OsSt := { st with k := j + 16, pad := some p } with hs1
  set o0 := osMatS c.plan (osOodz c) row0 s1 with ho0
  set q := o0.2.2.k with hq
  have kq : j + 16 ≤ q := osMatS_k c.plan (osOodz c) row0 s1
  have po0 : o0.2.1 < q := osMatS_ptr_lt _ _ _ _ (show osB c + 22 < j + 16 by omega)
  have hmb1 : MatsBelow s1.k s1.mats := show MatsBelow (j + 16) st.mats from fun m hm ↦ by
    obtain ⟨a, b', d⟩ := hsf.below.mats m hm; exact ⟨by omega, by omega, by omega⟩
  have hcur : ∀ C rd, HM M H C rd → ∀ i (w : E), i < 4 → [x0, x1, y0, nq].getD i 0 = w →
      LoadHolds rd (σ (.n cb)) (co + i) w := fun C rd hH i w hi hw ↦ by
    have h := hrd C rd hH i (by simp; omega)
    rw [List.getElem_eq_getD 0] at h
    rw [hw, OsSt.cur, loadHolds_mul_gen_pow] at h
    exact h
  -- the root's halves
  have bA := rootCells_blk (M := M) (H := H) (σ := σ) (b := b) (cb := cb) (co := co) (lvl := lvl) (c := c) x0 x1 hcb
    (by show osB c + 14 < b; omega) fun C rd hH ↦
      ⟨by simpa using hcur C rd hH 0 x0 (by omega) rfl, hcur C rd hH 1 x1 (by omega) rfl, (hroot C rd hH).1,
        (hroot C rd hH).2⟩
  -- the state's cells
  have bB := BlkA.seq (M := M) (H := H) (show b ≤ b + 6 by omega) (show b + 6 ≤ b + 6 + 4 by omega) bA
    (B := osStIn st.run st.sp (b + 6)) (OutB := fun σ' ↦ (osRun (b + 6) 4).map σ' = capOf S) fun σ1 ha1 _ ↦
      stIn_blk (by omega) (fun h ↦ by have := hsf.below.run h; omega) fun C rd hH ↦
        OsSt.spHeld_agree hsf.below ha1 (hsp C rd hH)
  -- the padding run
  have bC := BlkA.seq (M := M) (H := H) (show b ≤ b + 6 + 4 by omega) (show b + 6 + 4 ≤ j by omega) bB
    (B := ss) (OutB := fun σ' ↦ PadRunOk σ' p) fun σ1 ha1 _ ↦ by
      have h := osPad_blk (M := M) (H := H) (σ := σ1) (k := b + 10) (pad := st.pad)
        (fun p0 h ↦ by have := hsf.below.pad p0 h; omega)
        (fun C rd hC ↦ OsSt.padOk_agree hsf.below ha1 (hok C rd hC).pad)
      rw [e] at h
      exact h
  -- the halves' permutation
  have bD := BlkA.seq (M := M) (H := H) (show b ≤ j by omega) (show j ≤ j + 12 by omega) bC
    (B := [osPerm 2 [b + 1, b + 2, b + 4, b + 5] (p + 1) (b + 6) j])
    (OutB := fun σ' ↦ RunOf σ' (osRun j 12) P1) fun σ1 _ ho1 ↦ by
      obtain ⟨⟨hA, hc⟩, hz⟩ := ho1 C0 rd1 hH1
      have v1 := hA 1 (by omega); have v2 := hA 2 (by omega)
      have v4 := hA 4 (by omega); have v5 := hA 5 (by omega)
      simp only [rootVals, List.getD_cons_zero, List.getD_cons_succ] at v1 v2 v4 v5
      have hx : [b + 1, b + 2, b + 4, b + 5].map (fun j ↦ σ1 (.n j)) =
          pendCells [(x0, dsObserve), (x1, dsObserve)] := by
        simp only [List.map_cons, List.map_nil, v1, v2, v4, v5, pendCells, List.flatMap_cons, List.flatMap_nil,
          scalarCells_top0 htop.1, scalarCells_top0 htop.2, List.cons_append, List.nil_append, List.append_nil]
        rfl
      exact permS_blk (M := M) (H := H) (σ := σ1) (k := 2) (xs := [b + 1, b + 2, b + 4, b + 5])
        (z := p + 1) (cap := b + 6) (out := j) (S := S) (ps := [(x0, dsObserve), (x1, dsObserve)]) rfl
        (by simp) rfl (fun i hi ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> omega)
        (by omega) (by omega) hx (by simpa using hz) (by omega) hc
  -- its challenge, its address
  have bE := BlkA.seq (M := M) (H := H) (show b ≤ j + 12 by omega) (show j + 12 ≤ j + 12 + 3 by omega) bD
    (B := challengeT (.n j) (.n (j + 1)) (j + 12)) (OutB := fun σ' ↦ σ' (.n (j + 12 + 2)) = challengeOf P1)
    fun σ1 _ ho1 ↦ by
      obtain ⟨-, hr⟩ := ho1 C0 rd1 hH1
      have c0 := runOf_osRun hr 0 (by omega)
      have c1 := runOf_osRun hr 1 (by omega)
      refine blk_lst ((List.range 3).map (challengeVals (σ1 (.n j)) (σ1 (.n (j + 1))))) (by simp)
        fun C rd hH σ' ha hv ↦ ?_
      have hv' : ∀ i < 3, σ' (.n (j + 12 + i)) = challengeVals (σ' (.n j)) (σ' (.n (j + 1))) i := fun i hi ↦ by
        rw [hv i (by simp; omega), ha _ (by omega), ha _ (by omega)]
        simp [List.getD_eq_getElem?_getD, hi]
      have hk := challengeOk_of_vals hv'
      refine ⟨allOk_of_holdsList (by simp [challengeT, Stmt.flat]) ((holds_challengeT _ _ _ _ _).mpr ⟨hk, trivial⟩),
        challengeT_value hk ?_ ?_⟩
      · rw [ha _ (by omega)]; exact c0
      · rw [ha _ (by omega)]; exact c1
  have bF := BlkA.seq (M := M) (H := H) (show b ≤ j + 12 + 3 by omega) (show j + 15 ≤ j + 15 + 1 by omega) bE
    (B := [addrT (j + 15) (osRun j 12)]) (OutB := fun σ' ↦ σ' (.n (j + 15)) = t1) fun σ1 _ ho1 ↦
      addr_blk (by omega) (fun C rd hH ↦ (ho1 C rd hH).1.2) ht1
  -- the OOD point's slot, `squeeze_point_from`
  have bG := BlkA.seq (M := M) (H := H) (show b ≤ j + 15 + 1 by omega) kq bF (B := o0.1)
    (OutB := fun σ' ↦ σ' (.n o0.2.1) = σ (.n (osOodz c)) * gen ^ row0 ∧ MatsOk σ' o0.2.2.mats ∧
      MatsBelow o0.2.2.k o0.2.2.mats) fun σ1 ha1 _ ↦ by
      have h := osMatS_blkA (M := M) (H := H) (P := c.plan) (base := osOodz c) (off := row0) (s := s1) σ1
        (show osB c + 22 < j + 16 by omega) hmb1 (fun C rd hH ↦
          matsOk_agree (hok C rd hH).mats hsf.below.mats fun i hi ↦ ha1 i hi) hoff
      rw [ha1 (osOodz c) (by show osB c + 22 < b; omega)] at h
      exact h
  have bH := BlkA.seq (M := M) (H := H) (show b ≤ q by omega) (show q ≤ q + 1 by omega) bG
    (B := [.call (spfName lv.logCols) ([j + 15, j + 14, o0.2.1].map V.n) (osRun q 1)])
    (OutB := fun σ' ↦ ∀ i < 1, σ' (.n (q + i)) = [t2].getD i 0) fun σ1 ha1 ho1 ↦ by
      refine call_blk _ rfl (fun i hi ↦ ?_) fun C rd hH ↦ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega
      · obtain ⟨⟨⟨-, ech⟩, ea⟩, eo, -⟩ := ho1 C rd hH
        have hargs : [j + 15, j + 14, o0.2.1].map (fun i ↦ σ1 (.n i)) =
            [t1, challengeOf P1, σ (.n (osOodz c)) * gen ^ row0] := by
          simp only [List.map_cons, List.map_nil]
          rw [ea, show j + 14 = j + 12 + 2 by omega, ech, eo]
        rw [hargs]
        exact hspf C rd hH
  -- the OOD value and the query nonce
  have bI := BlkA.seq (M := M) (H := H) (show b ≤ q + 1 by omega) (show q + 1 ≤ q + 1 + 9 by omega) bH
    (B := osPackTop cb (co + 2) 1 (q + 1)) (OutB := fun σ' ↦ σ' (.n (q + 1)) = y0 ∧
      (σ' (.n (q + 1 + 6)), σ' (.n (q + 1 + 8))) = Keccak.scalarCells y0 1) fun σ1 ha1 _ ↦
      osPackTop_blk y0 (by omega) fun C rd hH ↦ by
        rw [ha1 _ hcb]; exact hcur C rd hH 2 y0 (by omega) rfl
  have bJ := BlkA.seq (M := M) (H := H) (show b ≤ q + 1 + 9 by omega) (show q + 1 + 9 ≤ q + 1 + 9 + 9 by omega) bI
    (B := osPackTop cb (co + 3) 4 (q + 1 + 9)) (OutB := fun σ' ↦ σ' (.n (q + 1 + 9)) = nq ∧
      (σ' (.n (q + 1 + 9 + 6)), σ' (.n (q + 1 + 9 + 8))) = Keccak.scalarCells nq 4) fun σ1 ha1 _ ↦
      osPackTop_blk nq (by omega) fun C rd hH ↦ by
        rw [ha1 _ hcb]; exact hcur C rd hH 3 nq (by omega) rfl
  -- the four words through `squeeze_point_from`'s pointer, the permutation
  have bK := BlkA.seq (M := M) (H := H) (show b ≤ q + 1 + 9 + 9 by omega)
    (show q + 1 + 9 + 9 ≤ q + 1 + 9 + 9 + 4 by omega) bJ
    (B := stLoadT (.n q) (q + 1 + 9 + 9)) (OutB := fun σ' ↦ (osRun (q + 1 + 9 + 9) 4).map σ' = capOf S2)
    fun σ1 _ ho1 ↦ stLoad_blk (by omega) fun C rd hH ↦ by
      obtain ⟨⟨⟨-, e5⟩, -⟩, -⟩ := ho1 C rd hH
      have := e5 0 (by omega)
      simp only [Nat.add_zero, List.getD_cons_zero] at this
      rw [this]; exact ht2 C rd hH
  have bL := BlkA.seq (M := M) (H := H) (show b ≤ q + 1 + 9 + 9 + 4 by omega)
    (show q + 1 + 9 + 13 ≤ q + 1 + 9 + 13 + 12 by omega) bK
    (B := [osPerm 2 [q + 1 + 6, q + 1 + 8, q + 1 + 9 + 6, q + 1 + 9 + 8] (p + 1) (q + 1 + 9 + 9) (q + 1 + 9 + 13)])
    (OutB := fun σ' ↦ RunOf σ' (osRun (q + 1 + 9 + 13) 12) S3) fun σ1 ha1 ho1 ↦ by
      obtain ⟨⟨⟨-, ey⟩, en⟩, hc⟩ := ho1 C0 rd1 hH1
      have hz : PadRunOk σ1 p := (ho1 C0 rd1 hH1).1.1.1.1.1.1.1.1.2
      have hx : [q + 1 + 6, q + 1 + 8, q + 1 + 9 + 6, q + 1 + 9 + 8].map (fun j ↦ σ1 (.n j)) =
          pendCells [(y0, dsObserve), (nq, dsPowNonce)] := by
        have y1 := congrArg Prod.fst ey.2; have y2 := congrArg Prod.snd ey.2
        have n1 := congrArg Prod.fst en.2; have n2 := congrArg Prod.snd en.2
        simp only at y1 y2 n1 n2
        simp only [List.map_cons, List.map_nil, y1, y2, n1, n2, pendCells, List.flatMap_cons,
          List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil]
        rfl
      exact permS_blk (M := M) (H := H) (σ := σ1) (k := 2) (z := p + 1) (cap := q + 1 + 9 + 9)
        (out := q + 1 + 9 + 13) (S := S2) (ps := [(y0, dsObserve), (nq, dsPowNonce)]) rfl (by simp) rfl
        (fun i hi ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> omega)
        (by omega) (by omega) hx (by simpa using hz) (by omega) hc
  set J := q + 1 + 9 + 13 with hJ
  -- the challenge and the lane
  have bM := BlkA.seq (M := M) (H := H) (show b ≤ J + 12 by omega) (show J + 12 ≤ J + 19 by omega) bL
    (B := osLanes2 J) (OutB := fun σ' ↦ σ' (.n (J + 18)) = challengeOf S3 ∧ σ' (.n (J + 15)) = powLane S3)
    fun σ1 _ ho1 ↦ by
      refine osLanes2_blk fun C rd hH ↦ ?_
      have hr : RunOf σ1 (osRun J 12) S3 := (ho1 C rd hH).2
      exact ⟨by simpa using runOf_osRun hr 0 (by omega), runOf_osRun hr 1 (by omega)⟩
  have hst2 : (osCommit c lvl lv st).2 =
      { o0.2.2 with k := J + 19, sp := J, run := true, cb := cb, co := co + 4, word0 := J + 18, pow0 := J + 15,
                    ys := [q + 1] } := by
    simp only [osCommit, ← hb, e]
    rfl
  have hstm : (osCommit c lvl lv st).1 = [osLd b cb co, osCp (b + 1) b, osCst (b + 2) (word 0 1),
      osLd (b + 3) cb (co + 1), osCp (b + 4) (b + 3), osCst (b + 5) (word 0 1),
      osLd b (osRoots c) (2 * lvl + 2), osLd (b + 3) (osRoots c) (2 * lvl + 3)] ++
      osStIn st.run st.sp (b + 6) ++ ss ++ [osPerm 2 [b + 1, b + 2, b + 4, b + 5] (p + 1) (b + 6) j] ++
      challengeT (.n j) (.n (j + 1)) (j + 12) ++ [addrT (j + 15) (osRun j 12)] ++ o0.1 ++
      [.call (spfName lv.logCols) ([j + 15, j + 14, o0.2.1].map V.n) (osRun q 1)] ++
      osPackTop cb (co + 2) 1 (q + 1) ++ osPackTop cb (co + 3) 4 (q + 1 + 9) ++ stLoadT (.n q) (q + 1 + 9 + 9) ++
      [osPerm 2 [q + 1 + 6, q + 1 + 8, q + 1 + 9 + 6, q + 1 + 9 + 8] (p + 1) (q + 1 + 9 + 9) J] ++ osLanes2 J := by
    simp only [osCommit, ← hb, e, challengeT, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  rw [hst2, hstm]
  refine BlkA.monoH bM.agree fun C rd hH σ' ha ⟨ho, hag⟩ ↦ ?_
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hC⟩, -⟩, hE⟩, hF⟩, hG⟩, hH'⟩, hI⟩, -⟩, -⟩, hL⟩, hM⟩ := ho
  have hok' := hok C rd hH
  refine ⟨⟨⟨⟨⟨?_, fun _ ↦ ?_, ?_, ?_, fun p0 hp0 ↦ ?_, fun m hm ↦ ?_⟩, hco, ?_⟩, hG.2.1, fun p0 hp0 ↦ ?_⟩,
    by show b ≤ J + 19; omega, hag⟩, hM.1, hM.2, rfl, hI.1, ?_, rfl, ?_, rfl, hL⟩
  · show J < J + 19; omega
  · show J + 12 ≤ J + 19; omega
  · show cb < J + 19; omega
  · show st.claim < J + 19; have := hsf.below.claim; omega
  · cases Option.some.inj hp0; show p + 4 ≤ J + 19; omega
  · obtain ⟨a, b', d⟩ := hG.2.2 m hm
    exact ⟨by show _ < J + 19; omega, by show _ < J + 19; omega, by show _ < J + 19; omega⟩
  · show osHeadK c ≤ J + 19; have := hsf.k; omega
  · cases Option.some.inj hp0; exact hC
  · show σ' (.n cb) * gen ^ (co + 4) = σ (.n cb) * gen ^ co * gen ^ 4
    rw [hag cb hcb, pow_add, mul_assoc]
  · have hcalls : ([osLd b cb co, osCp (b + 1) b, osCst (b + 2) (word 0 1),
        osLd (b + 3) cb (co + 1), osCp (b + 4) (b + 3), osCst (b + 5) (word 0 1),
        osLd b (osRoots c) (2 * lvl + 2), osLd (b + 3) (osRoots c) (2 * lvl + 3)] ++
        osStIn st.run st.sp (b + 6) ++ ss ++ [osPerm 2 [b + 1, b + 2, b + 4, b + 5] (p + 1) (b + 6) j] ++
        challengeT (.n j) (.n (j + 1)) (j + 12) ++ [addrT (j + 15) (osRun j 12)] ++ o0.1 ++
        [Stmt.call (spfName lv.logCols) ([j + 15, j + 14, o0.2.1].map V.n) (osRun q 1)] ++
        osPackTop cb (co + 2) 1 (q + 1) ++ osPackTop cb (co + 3) 4 (q + 1 + 9) ++ stLoadT (.n q) (q + 1 + 9 + 9) ++
        [osPerm 2 [q + 1 + 6, q + 1 + 8, q + 1 + 9 + 6, q + 1 + 9 + 8] (p + 1) (q + 1 + 9 + 9) J] ++
        osLanes2 J).filterMap callVs = [[j + 15, j + 14, o0.2.1].map V.n ++ osRun q 1] := by
      have hss : ss.filterMap callVs = [] := by
        have := osPad_calls st.pad (b + 10)
        rw [e] at this
        exact this
      simp only [calls_append, osStIn_calls, hss]
      rfl
    rw [cvOf_of_calls hcalls]
    simp only [List.map_cons, List.map_nil, List.map_append]
    rw [osRun_vals (n := 1) (rets := [t2]) rfl hH', hF, show j + 14 = j + 12 + 2 by omega, hE, hG.1]
    rfl

end
end LeanVM.Guest.B1.Whir
