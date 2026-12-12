/-
  LeanVM.Guest.B1.Place.LrProof

  `level_residual` and `level_residual_sum` placed: `level_residual` complete at every specialization of
  `lrTable`.
-/

module

public import LeanVM.Guest.B1.Place.Lr
public import LeanVM.Guest.B1.Place.LrLoops
import LeanVM.Guest.B1.Place.LpProof
import LeanVM.Guest.Memory.Retemp
public import LeanVM.Guest.Memory.Restrict
public import LeanVM.Guest.B1.Whir.DataSpec
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Whir.HelperT
public import LeanVM.Guest.Memory.Placed
public import LeanVM.Guest.B1.Whir.SlowT
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Guest.Value.Bits
import Statement.LeanDa
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The residuals, placed

`level_residual` (`resBody false`) and `level_residual_sum` (`resBody true`) at `fp` allocate one buffer at
`fp + fs name` (`resSizes`, `resW`): the states after `resBatch·i` positions at its pairs `i ≤ q / resBatch`, then
after one more a pair (`resN`); their loops, which place nothing, are placed after it by trees of one size on every
memory holding their words (`lr_relAtIn_pure_uniform`, `lr_guarded_uniform`).

* `res_relAtIn`: the body at `fp`, its loops' trees given.
* `res_key`: the body at `fp`, its buffer's words honest, on every memory holding the buffer and the caller's words,
  from its loops' completeness.
* `lr_key`, `lrAtD_of`, `level_residual_completeAt`: `LrAtD` at every entry of `lrTable`, from its facts (`LrFacts`:
  its sizes decided, `lrTable_sizes`; its loops pure at every row, `lrLoop1_pure`, `lrLoop2_pure`).
-/

/-!
# `level_residual`'s loops are pure

The residual chains' blocks (`osResChain`, `residual_query`, the steps)
are atoms that place nothing; a loop adds its tail, a conditional call of itself. So both loops are
pure in themselves (`lrLoop1_pure`, `lrLoop2_pure`) at every row, by structure.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

variable (S : List FnId)

theorem pureList_eq_all : ∀ ss : List Stmt, Stmt.pureList S ss = ss.all (Stmt.pure S)
  | [] => rfl
  | s :: ss => by rw [Stmt.pureList, pureList_eq_all ss, List.all_cons]

theorem osResChain_pure (bd ro vo : ℕ) : ∀ (f t ch pe k : ℕ),
    (osResChain bd ro vo f t ch pe k).1.all (Stmt.pure S) = true
  | 0, _, _, _, _ => rfl
  | f + 1, t, ch, pe, k => by
    unfold osResChain
    simp [Stmt.pure, atomUnplaced, osResChain_pure bd ro vo f]

theorem osResQuery_pure (pos bd ro vo ncols k : ℕ) :
    (osResQuery pos bd ro vo ncols k).1.all (Stmt.pure S) = true := by
  simp [osResQuery, Stmt.pure, atomUnplaced, osResChain_pure]

theorem osResSteps_pure (pp bd ro vo ncols mu : ℕ) :
    ∀ (js : List ℕ) (h hh k : ℕ), (osResSteps pp bd ro vo ncols mu js h hh k).1.all (Stmt.pure S) = true
  | [], _, _, _ => rfl
  | j :: js, h, hh, k => by
    simp [osResSteps, osResStep, Stmt.pure, atomUnplaced, osResQuery_pure,
      osResSteps_pure pp bd ro vo ncols mu js]

theorem osLoopTail_pure (name : FnId) (n k : ℕ) : (osLoopTail name n k).all (Stmt.pure [name]) = true := by
  simp [osLoopTail, Stmt.pure, atomUnplaced]

theorem osPowSteps_pure (x : ℕ) : ∀ (ds : List Bool) (acc k : ℕ),
    (osPowSteps x ds acc k).1.all (Stmt.pure S) = true
  | [], _, _ => rfl
  | true :: ds, acc, k => by
    simp only [osPowSteps, ↓reduceIte, List.all_cons, osPowSteps_pure x ds (k + 1) (k + 2),
      Bool.and_true]
    simp [Stmt.pure, atomUnplaced]
  | false :: ds, acc, k => by
    simp only [osPowSteps, Bool.false_eq_true, ↓reduceIte, List.all_cons,
      osPowSteps_pure x ds k (k + 1), Bool.and_true]
    simp [Stmt.pure, atomUnplaced]

/-- **The batches' loop is pure in itself.** -/
theorem lrLoop1_pure (cols : ℕ) (name : FnId) : Stmt.pureList [name] (lrLoop1Body cols name) = true := by
  rw [pureList_eq_all]
  simp only [lrLoop1Body, resLoop1Body, osBatchPow, List.all_append, osPowSteps_pure, Bool.true_and]
  simp [Stmt.pure, atomUnplaced, osResSteps_pure, osLoopTail_pure]

/-- **The rest's loop is pure in itself.** -/
theorem lrLoop2_pure (cols : ℕ) (name : FnId) : Stmt.pureList [name] (lrLoop2Body cols name) = true := by
  rw [pureList_eq_all]
  simp [lrLoop2Body, Stmt.pure, atomUnplaced, osResQuery_pure, osLoopTail_pure]

end
end LeanVM.Guest.B1.Whir

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Small facts -/

/-- The valuation holding the words `args` at the values `0 ..`. -/
def lrVal (args : List E) : Val := fun v ↦ args.getD v.idx 0

theorem lrVal_n (args : List E) (i : ℕ) : lrVal args (.n i) = args.getD i 0 := rfl

/-- The size of a residual's buffer at `q` queries: the batches' states, then the rest's. -/
def resSizes (q : ℕ) : List ℕ := [2 * (q / resBatch + q % resBatch + 1)]

/-- What a straight statement's events need: an atom holds, a conditional call's condition is in
`K`. -/
def LrSlOk (rd : Reader) (σ : Val) : Stmt → Prop
  | .atom a => a.Holds rd σ
  | .callIf c _ _ => IsInK (σ c)
  | _ => True

theorem lr_slEvs_holds {rd : Reader} {σ : Val} {pre : List Stmt} (h : ∀ s ∈ pre, LrSlOk rd σ s) :
    ∀ e ∈ pre.flatMap (Main.slEvs σ), e.Holds rd σ := by
  intro e he
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp he
  have hs' := h s hs
  match s, hs', he with
  | .atom a, hs', he =>
    simp only [Main.slEvs, List.mem_singleton] at he
    subst he; exact hs'
  | .call .., _, he =>
    simp only [Main.slEvs, List.mem_singleton] at he
    subst he; trivial
  | .callIf c f args, hs', he =>
    simp only [Main.slEvs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hs'
    · split <;> trivial

theorem lr_slOk_of_allOk {C : CallRel} {rd : Reader} {σ : Val} {pre : List Stmt}
    (h : Whir.AllOk C rd σ pre) : ∀ s ∈ pre, LrSlOk rd σ s := by
  intro s hs
  have hs' := h s hs
  match s, hs' with
  | .atom _, hs' => exact hs'
  | .callIf .., hs' => exact hs'.1
  | .call .., _ => trivial
  | .ite .., _ => trivial
  | .match_ .., _ => trivial
  | .dispatch .., _ => trivial
  | .ret _, _ => trivial

theorem lr_one_lt (n : ℕ) : 1 < 2 * (n + 1) := by omega

theorem lr_zero_lt (n : ℕ) : 0 < 2 * (n + 1) := by omega

theorem isInK_one_add_gen_pow (n : ℕ) : IsInK (1 + gen ^ n) :=
  isInK_add (by rw [← pow_zero gen]; exact gen_pow_isInK 0) (gen_pow_isInK n)

/-- **A loop's call as a callee**: entered when its guard is not zero. -/
theorem kidsFromIn_loopCall {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader} {σ : Val}
    {R Dacc Rk : ℕ → Prop} {b m n' : ℕ} {f : FnId} {args : List V} {cv : V} {cs : List Call}
    (hRk : ∀ i, Rk i → R i)
    (h : if σ cv ≠ 0 then RelAtIn coreProgram fs cert rd Rk (fun _ ↦ False) b m f (args.map σ) []
      else m = fs (tailKey f))
    (hrest : ∀ Dacc', KidsFromIn coreProgram fs cert rd σ R Dacc' cs (b + m) n' (fun _ ↦ False)) :
    KidsFromIn coreProgram fs cert rd σ R Dacc (⟨f, args, [], decide (σ cv ≠ 0)⟩ :: cs) b (m + n')
      (fun _ ↦ False) := by
  refine ⟨m, n', Rk, fun _ ↦ False, rfl, fun i hi ↦ Or.inl (hRk i hi), ?_, hrest _⟩
  simp only [decide_eq_true_eq, List.map_nil]
  exact h

theorem lr_kidsFromIn_nil {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader} {σ : Val}
    {R Dacc : ℕ → Prop} {b : ℕ} :
    KidsFromIn coreProgram fs cert rd σ R Dacc [] b 0 (fun _ ↦ False) :=
  ⟨rfl, fun _ h ↦ h.elim⟩

theorem lr_notLoop {name : FnId} {fn : Fn} (hf : coreProgram.find? name = some fn)
    {pre : List Stmt} {vs : List V} (hv : vs ≠ []) (hb : fn.body = pre ⧺ [.ret vs]) :
    coreProgram.loop name = false := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hv
  rw [Program.loop_of_find? hf, Fn.loop, hb]
  simp [List.reverse_append]

/-! ## The body, placed -/

/-- The parameter count: `5` for `level_residual`, `6` for the slow sum (`true`). -/
def resNp : Bool → ℕ
  | true => 6
  | false => 5

/-- The state's second cell at `np + 6`: `0` for `level_residual`, `λ²` for the slow sum (`true`). -/
def resZst : Bool → Stmt
  | true => osMul 12 3 3
  | false => osCst 11 (word 0 0)

/-- Its value at the pass-through arguments `xs` (`λ` the third). -/
def resZ : Bool → List E → E
  | true, xs => xs.getD 2 0 * xs.getD 2 0
  | false, _ => 0

/-- What follows `resBodyA` before the `ret`: `level_residual` loads the state's second cell. -/
def resTl : Bool → List Stmt
  | true => []
  | false => [osLd (resEnd 5 + 1) (resEnd 5 - 1) 1]

/-- The returned values: the state's first cell, and for `level_residual` its second. -/
def resRetV : Bool → List V
  | true => [.n (resEnd 6)]
  | false => [.n (resEnd 5), .n (resEnd 5 + 1)]

/-- The returned words of a state. -/
def resOut : Bool → E × E → List E
  | true, s => [s.1]
  | false, s => [s.1, s.2]

/-- The body before its `ret`. -/
def resPre (sm : Bool) (l1 l2 : FnId) : List Stmt := resBodyA (resNp sm) (resZst sm) l1 l2 ⧺ resTl sm

/-- **`level_residual`'s (`false`) and `level_residual_sum`'s (`true`) body.** -/
def resBody (sm : Bool) (l1 l2 : FnId) : List Stmt := resPre sm l1 l2 ⧺ [.ret (resRetV sm)]

theorem lrBody_res (l1 l2 : FnId) : lrBody l1 l2 = resBody false l1 l2 := by
  simp [lrBody, resBody, resPre, resNp, resZst, resTl, resRetV, List.append_assoc]

theorem lsumBody_res (l1 l2 : FnId) : lsumBody l1 l2 = resBody true l1 l2 := by
  simp [lsumBody, resBody, resPre, resNp, resZst, resTl, resRetV]

theorem resPre_straight (sm : Bool) (l1 l2 : FnId) : (resPre sm l1 l2).all Main.Stmt.straight = true := by
  cases sm <;>
    simp [resPre, resNp, resZst, resTl, resBodyA, osLoopCallR, Main.Stmt.straight, os_powSteps_straight]

theorem resPre_allocs (sm : Bool) (l1 l2 : FnId) :
    (resPre sm l1 l2).filterMap Main.Stmt.allocSz = [(.n (resNp sm + 4), .inr (.n (resNp sm + 3)))] := by
  cases sm <;>
    (simp only [resPre, resNp, resZst, resTl, resBodyA, List.filterMap_append,
      fm_pow_nil Main.Stmt.allocSz (fun _ _ _ ↦ rfl)]
     rfl)

theorem resPre_addrs (sm : Bool) (l1 l2 : FnId) : (resPre sm l1 l2).filterMap Main.Stmt.addrS = [] := by
  cases sm <;>
    (simp only [resPre, resNp, resZst, resTl, resBodyA, List.filterMap_append,
      fm_pow_nil Main.Stmt.addrS (fun _ _ _ ↦ rfl)]
     rfl)

theorem resPre_calls (sm : Bool) (l1 l2 : FnId) :
    (resPre sm l1 l2).filterMap Main.Stmt.callS =
      [(some (.n (resNp sm + 8)), l1, .n (resNp sm + 9) :: .n (resNp sm - 2) :: .n 0 :: .n (resNp sm + 4) ::
          ((List.range (resNp sm - 3)).map (· + 1)).map V.n, []),
        (some (.n (resNp sm + 12 + osPowLen resBatch + 2)), l2, .n (resNp sm + 12 + osPowLen resBatch + 3) ::
          .n (resNp sm - 1) :: .n (resNp sm + 11) :: .n (resNp sm + 12 + osPowLen resBatch) ::
          ((List.range (resNp sm - 3)).map (· + 1)).map V.n, [])] := by
  cases sm <;>
    (simp only [resPre, resNp, resZst, resTl, resBodyA, List.filterMap_append,
      fm_pow_nil Main.Stmt.callS (fun _ _ _ ↦ rfl)]
     rfl)

theorem resPre_loads (sm : Bool) (l1 l2 : FnId) : ∀ x ∈ (resPre sm l1 l2).filterMap B1.Stmt.loadS,
    x = (.n (resNp sm + 4), 0) ∨ x = (.n (resNp sm + 4), 1) ∨
      x = (.n (resNp sm + 12 + osPowLen resBatch + 5), 0) ∨ x = (.n (resNp sm + 12 + osPowLen resBatch + 5), 1) := by
  cases sm
  · rw [show (resPre false l1 l2).filterMap B1.Stmt.loadS = [(.n (resNp false + 4), 0), (.n (resNp false + 4), 1),
        (.n (resNp false + 12 + osPowLen resBatch + 5), 0), (.n (resNp false + 12 + osPowLen resBatch + 5), 1)] by
      simp only [resPre, resNp, resZst, resTl, resBodyA, List.filterMap_append,
        fm_pow_nil B1.Stmt.loadS (fun _ _ _ ↦ rfl)]
      rfl]
    simp
  · rw [show (resPre true l1 l2).filterMap B1.Stmt.loadS = [(.n (resNp true + 4), 0), (.n (resNp true + 4), 1),
        (.n (resNp true + 12 + osPowLen resBatch + 5), 0)] by
      simp only [resPre, resNp, resZst, resTl, resBodyA, List.filterMap_append,
        fm_pow_nil B1.Stmt.loadS (fun _ _ _ ↦ rfl)]
      rfl]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    tauto

/-- The state's second cell's statement holds at its value. -/
theorem resZst_ok {C : CallRel} {rd : Reader} {σ : Val} {sm : Bool} {X : E}
    (h6 : σ (.n (resNp sm + 6)) = if sm then X * X else word 0 0) (h3 : sm = true → σ (.n 3) = X) :
    StmtOk C rd σ (resZst sm) := by
  cases sm
  · simp only [resZst, osCst, stmtOk_atom, holds_const]
    exact h6
  · simp only [resZst, osMul, stmtOk_atom, holds_mul]
    rw [h3 rfl]
    exact h6

/-- `level_residual`'s load of the state's second cell holds at its value. -/
theorem resTl_ok {C : CallRel} {rd : Reader} {σ : Val} {sm : Bool} {Y b : E}
    (h5 : σ (.n (resNp sm + 12 + osPowLen resBatch + 5)) = Y)
    (h7 : sm = false → σ (.n (resNp sm + 12 + osPowLen resBatch + 7)) = b) (hl : LoadHolds rd Y 1 b) :
    AllOk C rd σ (resTl sm) := by
  cases sm
  · simp only [resTl, osLd, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load]
    rw [show resEnd 5 - 1 = resNp false + 12 + osPowLen resBatch + 5 by simp only [resEnd, resNp]; omega,
      show resEnd 5 + 1 = resNp false + 12 + osPowLen resBatch + 7 by simp only [resEnd, resNp], h5, h7 rfl]
    exact hl
  · exact allOk_nil

/-- The returned values are the state's. -/
theorem resRet_ok {σ : Val} {sm : Bool} {a b : E} (h6 : σ (.n (resNp sm + 12 + osPowLen resBatch + 6)) = a)
    (h7 : sm = false → σ (.n (resNp sm + 12 + osPowLen resBatch + 7)) = b) :
    (resRetV sm).map σ = resOut sm (a, b) := by
  cases sm
  · simp only [resRetV, resOut, List.map_cons, List.map_nil]
    rw [show resEnd 5 = resNp false + 12 + osPowLen resBatch + 6 by simp only [resEnd, resNp], h6,
      show resNp false + 12 + osPowLen resBatch + 6 + 1 = resNp false + 12 + osPowLen resBatch + 7 by omega, h7 rfl]
  · simp only [resRetV, resOut, List.map_cons, List.map_nil]
    rw [show resEnd 6 = resNp true + 12 + osPowLen resBatch + 6 by simp only [resEnd, resNp], h6]

/-- **`level_residual` or `level_residual_sum` placed** at `fp`, at `P`, the pass-through words `xs` and
`g^(q / resBatch)`, `g^(q % resBatch)`: its state buffer `W` at `fp + fs name` (the batches' pairs from `0`, the
rest's from `2·(q / resBatch)`), its loops' trees of `m1` and `m2` words after them. -/
theorem res_relAtIn {name loop1 loop2 : FnId} {sm : Bool} {q : ℕ}
    (hlr : FnIs name (osParams (resNp sm)) (resBody sm loop1 loop2)) (hq : q < ordG)
    (fs : FnId → ℕ) (cert : FnId → V → ℕ) {rd : Reader}
    {R Rk1 Rk2 : ℕ → Prop} {fp m1 m2 : ℕ} {P : E} {xs : List E} (hxs : xs.length + 3 = resNp sm) {W : List E}
    (hW : ReadsAt rd (ofK (addressOfIndex (fp + fs name))) W)
    (hWl : W.length = 2 * (q / resBatch + q % resBatch + 1)) (hz0 : W.getD 0 0 = 0)
    (hz1 : W.getD 1 0 = resZ sm xs)
    (hL1 : if 1 + gen ^ (q / resBatch) ≠ 0 then
      RelAtIn coreProgram fs cert rd Rk1 (fun _ ↦ False) (fp + fs name + W.length) m1 loop1
        (1 :: gen ^ (q / resBatch) :: P :: ofK (addressOfIndex (fp + fs name)) :: xs) []
      else m1 = fs (tailKey loop1))
    (hL2 : if 1 + gen ^ (q % resBatch) ≠ 0 then
      RelAtIn coreProgram fs cert rd Rk2 (fun _ ↦ False) (fp + fs name + W.length + m1) m2 loop2
        (1 :: gen ^ (q % resBatch) :: ofK (addressOfIndex (fp + fs name + 2 * (q / resBatch))) ::
          P * gen ^ (resBatch * (q / resBatch)) :: xs) []
      else m2 = fs (tailKey loop2))
    (hRk1 : ∀ i, Rk1 i → R i ∨ (fp + fs name ≤ i ∧ i < fp + fs name + W.length))
    (hRk2 : ∀ i, Rk2 i → R i ∨ (fp + fs name ≤ i ∧ i < fp + fs name + W.length)) :
    RelAtIn coreProgram fs cert rd R (fun _ ↦ False) fp (fs name + W.length + (m1 + m2)) name
      (P :: xs ++ [gen ^ (q / resBatch), gen ^ (q % resBatch)])
      (resOut sm (W.getD (2 * (q / resBatch) + 2 * (q % resBatch)) 0,
        W.getD (2 * (q / resBatch) + 2 * (q % resBatch) + 1) 0)) := by
  obtain ⟨fn, hf, hps, hb⟩ := hlr
  have hzv : resZ sm xs = if sm then xs.getD 2 0 * xs.getD 2 0 else word 0 0 := by
    cases sm <;> simp [resZ, word_zero]
  obtain ⟨np, hnp⟩ : ∃ n, resNp sm = n := ⟨_, rfl⟩
  rw [hnp] at hps hxs
  set B := q / resBatch with hB
  set r := q % resBatch with hr
  have hO : ordG = 2 ^ 64 - 1 := rfl
  have hU : u128Bound = 2 ^ 128 := rfl
  have hrb8 : resBatch = 8 := rfl
  have hg0 : gw 0 = 1 := by rw [Whir.gw_eq (by rw [hU]; omega), pow_zero]
  have hg1 : gw 1 = gen := by rw [Whir.gw_eq (by rw [hU]; omega), pow_one]
  set b := fp + fs name with hbd
  set CH : E := ofK (addressOfIndex b) with hCH
  set R0 := W.getD (2 * B + 2 * r) 0 with hR0
  set R1 := W.getD (2 * B + 2 * r + 1) 0 with hR1
  set X := xs.getD 2 0 with hX
  set zw : E := if sm then X * X else word 0 0 with hzw
  set L0 : List E := P :: xs ++ [gen ^ B, gen ^ r] with hL0
  set A : List E := [gen ^ B * gen ^ r, gw 1, gen ^ B * gen ^ r * gw 1,
    gen ^ B * gen ^ r * gw 1 * (gen ^ B * gen ^ r * gw 1), CH, word 0 0, zw, gw 0, gw 0 + gen ^ B, gw 0,
    gen ^ B * gen ^ B, CH * (gen ^ B * gen ^ B)] with hA
  set PV := lqPowVals (gen ^ B) (osPowDigits resBatch) 1 with hPV
  set T : List E := [P * (gen ^ B) ^ resBatch, gw 0, gw 0 + gen ^ r, gw 0, gen ^ r * gen ^ r,
    CH * (gen ^ B * gen ^ B) * (gen ^ r * gen ^ r), R0, R1] with hT
  set σ := lrVal (((L0 ++ A) ++ PV) ++ T) with hσ
  have hl0 : L0.length = np := by simp only [hL0, List.length_append, List.length_cons, List.length_nil]; omega
  have hAl : A.length = 12 := rfl
  have hpl : PV.length = osPowLen resBatch := by rw [hPV, lqPowVals_length, osPowLen]
  have hv0 : ∀ i < np, σ (.n i) = L0.getD i 0 := fun i hi ↦ by
    rw [hσ, lrVal_n, List.getD_append _ _ _ _ (by simp only [List.length_append, hl0, hAl, hpl]; omega),
      List.getD_append _ _ _ _ (by simp only [List.length_append, hl0, hAl]; omega),
      List.getD_append _ _ _ _ (by omega)]
  have hvA : ∀ c < 12, σ (.n (np + c)) = A.getD c 0 := fun c hc ↦ by
    rw [hσ, lrVal_n, List.getD_append _ _ _ _ (by simp only [List.length_append, hl0, hAl, hpl]; omega),
      List.getD_append _ _ _ _ (by simp only [List.length_append, hl0, hAl]; omega),
      List.getD_append_right _ _ _ _ (by omega), hl0, Nat.add_sub_cancel_left]
  have hvP : ∀ j < osPowLen resBatch, σ (.n (np + 12 + j)) = PV.getD j 0 := fun j hj ↦ by
    rw [hσ, lrVal_n, List.getD_append _ _ _ _ (by simp only [List.length_append, hl0, hAl, hpl]; omega),
      List.getD_append_right _ _ _ _ (by simp only [List.length_append, hl0, hAl]; omega)]
    simp only [List.length_append, hl0, hAl, Nat.add_sub_cancel_left]
  have hvT : ∀ j < 8, σ (.n (np + 12 + osPowLen resBatch + j)) = T.getD j 0 := fun j hj ↦ by
    rw [hσ, lrVal_n, List.getD_append_right _ _ _ _ (by simp only [List.length_append, hl0, hAl, hpl]; omega)]
    simp only [List.length_append, hl0, hAl, hpl, Nat.add_sub_cancel_left]
  have a0 : σ (.n 0) = P := hv0 0 (by omega)
  have aB : σ (.n (np - 2)) = gen ^ B := by
    rw [hv0 _ (by omega), hL0, List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_cons, show np - 2 - (xs.length + 1) = 0 by omega, List.getD_cons_zero]
  have aR : σ (.n (np - 1)) = gen ^ r := by
    rw [hv0 _ (by omega), hL0, List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_cons, show np - 1 - (xs.length + 1) = 1 by omega, List.getD_cons_succ,
      List.getD_cons_zero]
  have hxa : ((((List.range (np - 3)).map (· + 1)).map V.n).map σ) = xs := by
    refine List.ext_getElem (by simp; omega) fun t h1 h2 ↦ ?_
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    rw [hv0 _ (by omega), hL0, List.getD_append _ _ _ _ (by simp; omega), List.getD_cons_succ,
      List.getD_eq_getElem _ _ h2]
  have c0 : σ (.n np) = gen ^ B * gen ^ r := hvA 0 (by omega)
  have c1 : σ (.n (np + 1)) = gw 1 := hvA 1 (by omega)
  have c2 : σ (.n (np + 2)) = gen ^ B * gen ^ r * gw 1 := hvA 2 (by omega)
  have c3 : σ (.n (np + 3)) = gen ^ B * gen ^ r * gw 1 * (gen ^ B * gen ^ r * gw 1) := hvA 3 (by omega)
  have c4 : σ (.n (np + 4)) = CH := hvA 4 (by omega)
  have c5 : σ (.n (np + 5)) = word 0 0 := hvA 5 (by omega)
  have c6 : σ (.n (np + 6)) = zw := hvA 6 (by omega)
  have c7 : σ (.n (np + 7)) = gw 0 := hvA 7 (by omega)
  have c8 : σ (.n (np + 8)) = gw 0 + gen ^ B := hvA 8 (by omega)
  have c9 : σ (.n (np + 9)) = gw 0 := hvA 9 (by omega)
  have c10 : σ (.n (np + 10)) = gen ^ B * gen ^ B := hvA 10 (by omega)
  have c11 : σ (.n (np + 11)) = CH * (gen ^ B * gen ^ B) := hvA 11 (by omega)
  have t0 : σ (.n (np + 12 + osPowLen resBatch)) = P * (gen ^ B) ^ resBatch := hvT 0 (by omega)
  have t1 : σ (.n (np + 12 + osPowLen resBatch + 1)) = gw 0 := hvT 1 (by omega)
  have t2 : σ (.n (np + 12 + osPowLen resBatch + 2)) = gw 0 + gen ^ r := hvT 2 (by omega)
  have t3 : σ (.n (np + 12 + osPowLen resBatch + 3)) = gw 0 := hvT 3 (by omega)
  have t4 : σ (.n (np + 12 + osPowLen resBatch + 4)) = gen ^ r * gen ^ r := hvT 4 (by omega)
  have t5 : σ (.n (np + 12 + osPowLen resBatch + 5)) = CH * (gen ^ B * gen ^ B) * (gen ^ r * gen ^ r) :=
    hvT 5 (by omega)
  have t6 : σ (.n (np + 12 + osPowLen resBatch + 6)) = R0 := hvT 6 (by omega)
  have t7 : σ (.n (np + 12 + osPowLen resBatch + 7)) = R1 := hvT 7 (by omega)
  have hpow := lq_powSteps_complete (C := fun _ _ _ ↦ True) (rd := rd) (σ := σ) (np - 2)
    (osPowDigits resBatch) (np - 2) (np + 12) 1 (by rw [pow_one]) (fun j hj ↦ by
      rw [aB] at hj ⊢; exact hvP j (by rw [← hpl]; exact hj))
  rw [aB, batch_digits] at hpow
  -- the buffer's cells
  have hld : ∀ e < W.length, LoadHolds rd CH e (W.getD e 0) := fun e he ↦ by
    rw [List.getD_eq_getElem _ _ he]; exact hW e he
  have hl0' : LoadHolds rd CH 0 (word 0 0) := by
    have := hld 0 (by rw [hWl]; exact lr_zero_lt _); rwa [hz0, ← word_zero] at this
  have hl1' : LoadHolds rd CH 1 zw := by
    have := hld 1 (by rw [hWl]; exact lr_one_lt _); rwa [hz1, hzv] at this
  have hE5 : CH * (gen ^ B * gen ^ B) * (gen ^ r * gen ^ r) = CH * gen ^ (2 * B + 2 * r) := by ring
  have hlR0 : LoadHolds rd (CH * (gen ^ B * gen ^ B) * (gen ^ r * gen ^ r)) 0 R0 := by
    rw [hE5, loadHolds_mul_gen_pow]; exact hld _ (by rw [hWl]; omega)
  have hlR1 : LoadHolds rd (CH * (gen ^ B * gen ^ B) * (gen ^ r * gen ^ r)) 1 R1 := by
    rw [hE5, loadHolds_mul_gen_pow]; exact hld _ (by rw [hWl]; omega)
  have hz : StmtOk (fun _ _ _ ↦ True) rd σ (resZst sm) :=
    resZst_ok (X := X) (by rw [hnp, c6, hzw]) fun h ↦ by
      have h6 : np = 6 := by rw [← hnp, h]; rfl
      rw [hv0 3 (by omega), hL0, List.cons_append, List.getD_cons_succ, List.getD_append _ _ _ _ (by omega), hX]
  have hok : Whir.AllOk (fun _ _ _ ↦ True) rd σ (resPre sm loop1 loop2) := by
    simp only [resPre, resBodyA, allOk_append, hnp]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, hpow.1⟩, ?_⟩, ?_⟩, ?_⟩,
      resTl_ok (by rw [hnp]; exact t5) (fun _ ↦ by rw [hnp]; exact t7) hlR1⟩
    · simp only [allOk_cons, allOk_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hz, ?_⟩ <;>
        simp only [StmtOk, Atom.Holds, c0, c1, c2, c3, c4, c5, c6, aB, aR] <;>
        simp [hl0', hl1']
    · simp only [osLoopCallR, osCst, osAdd, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
      simp only [c7, c8, c9, aB]
      simp [hg0, isInK_one_add_gen_pow]
    · simp only [osMul, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
      rw [c10, c11, c4, aB]
      exact ⟨rfl, rfl⟩
    · simp only [osMul, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
      rw [t0, a0, hpow.2]
    · simp only [osLoopCallR, osCst, osAdd, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
      rw [t1, t2, t3, aR]
      simp [hg0, isInK_one_add_gen_pow]
    · simp only [osMul, osLd, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
      rw [t4, t5, t6, aR, c11]
      exact ⟨rfl, rfl, hlR0⟩
  have hstr := resPre_straight sm loop1 loop2
  have hw := Main.walk_straight σ (resRetV sm) (resPre sm loop1 loop2) hstr
  rw [← resBody, ← hb] at hw
  obtain ⟨i1, i2, i3, i4⟩ := Main.straight_parts σ (resPre sm loop1 loop2) hstr
  set es := (resPre sm loop1 loop2).flatMap (Main.slEvs σ) with hes
  have hsz : W.length < 2 ^ 64 - 1 := by
    have h8 : resBatch * B ≤ q := Nat.mul_div_le q resBatch
    have hr8 : r < resBatch := Nat.mod_lt q (by rw [hrb8]; omega)
    rw [hrb8] at h8 hr8
    rw [hWl]; omega
  have hallocs : allocs σ es = [W.length] := by
    rw [i2, resPre_allocs, hnp]
    simp only [List.map_cons, List.map_nil, Sum.elim_inr, c3, hg1]
    rw [show gen ^ B * gen ^ r * gen * (gen ^ B * gen ^ r * gen) = gen ^ W.length by
      rw [hWl]; ring, logG_gen_pow hsz]
  have hcalls : calls es = [⟨loop1, .n (np + 9) :: .n (np - 2) :: .n 0 :: .n (np + 4) ::
        ((List.range (np - 3)).map (· + 1)).map V.n, [], decide (σ (.n (np + 8)) ≠ 0)⟩,
      ⟨loop2, .n (np + 12 + osPowLen resBatch + 3) :: .n (np - 1) :: .n (np + 11) ::
        .n (np + 12 + osPowLen resBatch) :: ((List.range (np - 3)).map (· + 1)).map V.n, [],
        decide (σ (.n (np + 12 + osPowLen resBatch + 2)) ≠ 0)⟩] := by
    rw [i4, resPre_calls, hnp]
    rfl
  have hown : ∀ i, b ≤ i → i < b + W.length →
      ownData cert fp (fp + fs name) name (allocs σ es) es i :=
    fun i h1 h2 ↦ Or.inl ⟨(W.length, b), by rw [hallocs]; simp [bases, b], h1, h2⟩
  have hrets : (resRetV sm).map σ = resOut sm (R0, R1) :=
    resRet_ok (by rw [hnp]; exact t6) fun _ ↦ by rw [hnp]; exact t7
  have h := relAtIn_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    coreProgram_wf (R := R) (D := fun _ ↦ False) (Dk := fun _ ↦ False) (fp := fp)
    (N := m1 + (m2 + 0)) (args := P :: xs ++ [gen ^ B, gen ^ r]) (rets := resOut sm (R0, R1))
    hf (Or.inl (lr_notLoop hf (by cases sm <;> simp [resRetV]) hb)) (by rw [hps]; exact params_map_of hl0 hv0)
    hw hrets (lr_slEvs_holds (lr_slOk_of_allOk hok))
    (by rw [i1, resPre_allocs, hnp, hallocs]; simp [bases, c4, hCH, b])
    (fun q' hq' ↦ by rw [i3, resPre_addrs] at hq'; simp at hq')
    ?_ (fun A' hA' ↦ ?_) (fun _ h ↦ h.elim)
  · rw [hallocs] at h
    simpa [Nat.add_assoc, hL0] using h
  · rw [hcalls, hallocs, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hargs1 : (V.n (np + 9) :: V.n (np - 2) :: V.n 0 :: V.n (np + 4) ::
        ((List.range (np - 3)).map (· + 1)).map V.n).map σ = 1 :: gen ^ B :: P :: CH :: xs := by
      simp only [List.map_cons]
      rw [c9, aB, a0, c4, hxa, hg0]
    have hargs2 : (V.n (np + 12 + osPowLen resBatch + 3) :: V.n (np - 1) :: V.n (np + 11) ::
        V.n (np + 12 + osPowLen resBatch) :: ((List.range (np - 3)).map (· + 1)).map V.n).map σ =
        1 :: gen ^ r :: ofK (addressOfIndex (b + 2 * B)) :: P * gen ^ (resBatch * B) :: xs := by
      simp only [List.map_cons]
      rw [t3, aR, c11, t0, hxa, hg0, hCH, ← pow_add, ofK_addr_mul_gen_pow, ← two_mul, ← pow_mul,
        Nat.mul_comm B resBatch]
    have hreg : ∀ Rk : ℕ → Prop, (∀ i, Rk i → R i ∨ (b ≤ i ∧ i < b + W.length)) →
        ∀ i, Rk i → R i ∨ ownData cert fp (fp + fs name) name [W.length] es i := by
      intro Rk hRk i hi
      rcases hRk i hi with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [← hallocs]; exact hown i h.1 h.2)
    refine kidsFromIn_loopCall (Rk := Rk1) (hreg Rk1 hRk1) (by rw [hargs1, c8, hg0]; exact hL1)
      fun _ ↦ kidsFromIn_loopCall (Rk := Rk2) (hreg Rk2 hRk2) (by rw [hargs2, t2, hg0]; exact hL2)
        fun _ ↦ lr_kidsFromIn_nil
  · rw [B1.loadAddrs_straight σ _ hstr] at hA'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA'
    have hw1 : ∀ t < W.length, ∃ j, (ofK (addressOfIndex b) * gen ^ 0).limb 0 * addressOfIndex t =
        addressOfIndex j ∧ (ownData cert fp (fp + fs name) name (allocs σ es) es j ∨ R j ∨ False) :=
      fun t ht ↦ ⟨b + 0 + t, lp_addr _ _ _, Or.inl (hown _ (by omega) (by omega))⟩
    have hw2 : ∀ t < 2, ∃ j, (ofK (addressOfIndex b) * gen ^ (2 * B + 2 * r)).limb 0 *
        addressOfIndex t = addressOfIndex j ∧
        (ownData cert fp (fp + fs name) name (allocs σ es) es j ∨ R j ∨ False) :=
      fun t ht ↦ ⟨b + (2 * B + 2 * r) + t, lp_addr _ _ _,
        Or.inl (hown _ (by omega) (by rw [hWl]; omega))⟩
    have hlx := resPre_loads sm loop1 loop2 x hx
    rw [hnp] at hlx
    rcases hlx with rfl | rfl | rfl | rfl <;> dsimp only
    · rw [c4, hCH, ← mul_one (ofK _), ← pow_zero gen]; exact hw1 0 (by rw [hWl]; exact lr_zero_lt _)
    · rw [c4, hCH, ← mul_one (ofK _), ← pow_zero gen]; exact hw1 1 (by rw [hWl]; exact lr_one_lt _)
    · rw [t5, hE5, hCH]; exact hw2 0 (by omega)
    · rw [t5, hE5, hCH]; exact hw2 1 (by omega)

/-! ## Pure loops, one size on every memory -/

/-- **A pure callee on the words `Lk`, one size**: its relation on every memory defined below
`2^κ` holding `Lk`, kept on `Lk`, places it on all of them by trees of one size. -/
theorem lr_relAtIn_pure_uniform {S : List FnId} (hS : coreProgram.PureIn S) {g : FnId}
    (hg : g ∈ S) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} {Lk : Layout}
    {args rets : List E}
    (h : ∀ rd, LowDef κ rd → MemL rd Lk →
      coreProgram.Rel (Main.restrict rd (RegionL Lk)) g args rets) :
    ∃ n, ∀ fp rd, LowDef κ rd → MemL rd Lk →
      RelAtIn coreProgram fs cert rd (RegionL Lk) (fun _ ↦ False) fp n g args rets := by
  classical
  by_cases hex : ∃ rd1, LowDef κ rd1 ∧ MemL rd1 Lk
  swap
  · exact ⟨0, fun fp rd hl hL ↦ absurd ⟨rd, hl, hL⟩ hex⟩
  obtain ⟨rd1, hl1, h1⟩ := hex
  have hsupp := Main.restrict_supp' rd1 (RegionL Lk)
  obtain ⟨n, hn⟩ := relAtIn_uniform_pure (fs := fs) (cert := cert) coreProgram_fresh hS hg
    (Main.relIn_of_rel_supp coreProgram_wf hsupp (h rd1 hl1 h1))
  refine ⟨n, fun fp rd hl hL ↦ hn fp rd (fun i hi ↦ ?_) (fun A hA ↦ ?_)⟩
  · rw [Main.memL_agree hL h1 i hi, Main.restrict_of ⟨i, rfl, hi⟩]
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hA
    obtain ⟨i, rfl, hi⟩ := hsupp _ _ hv
    rw [Main.memL_agree hL h1 i hi, ← Main.restrict_of (rd := rd1) (S := RegionL Lk) ⟨i, rfl, hi⟩, hv]
    rfl

/-- **A guarded pure call on the words `Lk`**, one size on every memory defined below `2^κ`
holding them. -/
theorem lr_guarded_uniform {S : List FnId} (hS : coreProgram.PureIn S) {g : FnId} (hg : g ∈ S)
    (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} {Lk : Layout} {args : List E}
    {G : Prop} [Decidable G]
    (h : G → ∀ rd, LowDef κ rd → MemL rd Lk →
      coreProgram.Rel (Main.restrict rd (RegionL Lk)) g args []) :
    ∃ m, ∀ fp' rd, LowDef κ rd → MemL rd Lk → if G then
      RelAtIn coreProgram fs cert rd (RegionL Lk) (fun _ ↦ False) fp' m g args []
      else m = fs (tailKey g) := by
  by_cases hG : G
  · obtain ⟨n, hn⟩ := lr_relAtIn_pure_uniform hS hg fs cert (h hG)
    exact ⟨n, fun fp' rd hl hL ↦ by simp only [hG, ↓reduceIte]; exact hn fp' rd hl hL⟩
  · exact ⟨fs (tailKey g), fun _ _ _ _ ↦ by simp only [hG, ↓reduceIte]⟩

theorem lr_pureIn {loop : FnId} {ps : List V} {body : List Stmt} (hl : FnIs loop ps body)
    (hp : Stmt.pureList [loop] body = true) : coreProgram.PureIn [loop] := by
  intro g hg fn hf
  obtain ⟨fl, hfl, -, hbl⟩ := hl
  rw [List.mem_singleton] at hg
  subst hg
  rw [hfl] at hf; cases hf; rw [hbl]; exact hp

/-! ## The decided facts -/

/-- An entry's static facts: its columns, its loops placing nothing, and its words few. -/
def LrFacts (cols : ℕ) (l1 l2 : FnId) : Prop :=
  1 ≤ cols ∧ Stmt.pureList [l1] (lrLoop1Body cols l1) = true ∧
    Stmt.pureList [l2] (lrLoop2Body cols l2) = true ∧ cols ≤ 2 ^ 20

/-- An entry's sizes: `LrFacts` but the loops' purity, which holds at every row. -/
def LrSizes (cols : ℕ) : Prop := 1 ≤ cols ∧ cols ≤ 2 ^ 20

instance (cols : ℕ) : Decidable (LrSizes cols) := by
  unfold LrSizes; infer_instance

/-- Every entry of `lrTable` has its sizes, by the kernel. -/
theorem lrTable_sizes : ∀ e ∈ lrTable, LrSizes e.2.1 := by
  decide +kernel

/-- **Every entry of `lrTable` has its facts.** -/
theorem lrTable_facts : ∀ e ∈ lrTable, LrFacts e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  obtain ⟨h1, h2⟩ := lrTable_sizes e he
  exact ⟨h1, lrLoop1_pure .., lrLoop2_pure .., h2⟩

/-! ## The state buffer -/

/-- The positions consumed at pair `e` of a residual's buffer: `resBatch` a pair in the batches', then one. -/
def resN (q e : ℕ) : ℕ :=
  if e ≤ q / resBatch then resBatch * e else resBatch * (q / resBatch) + (e - q / resBatch)

theorem resN_batch {q i : ℕ} (hi : i ≤ q / resBatch) : resN q i = resBatch * i := ite_eq_left hi

theorem resN_rest (q t : ℕ) : resN q (q / resBatch + t) = resBatch * (q / resBatch) + t := by
  unfold resN
  split_ifs with h
  · obtain rfl : t = 0 := by omega
    simp
  · rw [Nat.add_sub_cancel_left]

/-- **A residual's state buffer** at `q` queries: pair `e` the state from `a0` by `F` after `resN q e` positions. -/
def resW (F : E × E → E → E × E) (a0 : E × E) (Pos : ℕ → E) (q : ℕ) : List E :=
  (List.range (2 * (q / resBatch + q % resBatch + 1))).map fun e ↦
    if e % 2 = 0 then (resAt F a0 Pos (resN q (e / 2))).1 else (resAt F a0 Pos (resN q (e / 2))).2

theorem resW_length (F : E × E → E → E × E) (a0 : E × E) (Pos : ℕ → E) (q : ℕ) :
    (resW F a0 Pos q).length = 2 * (q / resBatch + q % resBatch + 1) := by simp [resW]

theorem resW_pair {F : E × E → E → E × E} {a0 : E × E} {Pos : ℕ → E} {q i : ℕ}
    (hi : i ≤ q / resBatch + q % resBatch) :
    (resW F a0 Pos q).getD (2 * i) 0 = (resAt F a0 Pos (resN q i)).1 ∧
      (resW F a0 Pos q).getD (2 * i + 1) 0 = (resAt F a0 Pos (resN q i)).2 := by
  constructor
  · rw [List.getD_eq_getElem _ _ (by rw [resW_length]; omega)]
    simp [resW, show 2 * i / 2 = i by omega]
  · rw [List.getD_eq_getElem _ _ (by rw [resW_length]; omega)]
    simp [resW, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]

theorem resW_zero (F : E × E → E → E × E) (a0 : E × E) (Pos : ℕ → E) (q : ℕ) :
    (resW F a0 Pos q).getD 0 0 = a0.1 ∧ (resW F a0 Pos q).getD 1 0 = a0.2 := by
  have h := resW_pair (F := F) (a0 := a0) (Pos := Pos) (q := q) (i := 0) (Nat.zero_le _)
  simpa [resN, resAt] using h

/-- **The buffer read**: pair `i` holds the state after `resN q i` positions. -/
theorem resW_reads {rd : Reader} {X : E} {F : E × E → E → E × E} {a0 : E × E} {Pos : ℕ → E} {q : ℕ}
    (h : ReadsAt rd X (resW F a0 Pos q)) {i : ℕ} (hi : i ≤ q / resBatch + q % resBatch) :
    ResPair rd X i (resAt F a0 Pos (resN q i)) := by
  obtain ⟨g0, g1⟩ := resW_pair (F := F) (a0 := a0) (Pos := Pos) hi
  exact ⟨g0 ▸ readsAt_getD' h (by rw [resW_length]; omega), g1 ▸ readsAt_getD' h (by rw [resW_length]; omega)⟩

/-- A residual's buffer at `fp`. -/
def resLb (fs : FnId → ℕ) (name : FnId) (F : E × E → E → E × E) (a0 : E × E) (Pos : ℕ → E) (q fp : ℕ) :
    Layout :=
  [(fp + fs name, resW F a0 Pos q)]

/-- A loop guard `1 + g^n` not zero: `n` positive. -/
theorem pos_of_guard {n : ℕ} (hg : 1 + gen ^ n ≠ 0) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact absurd (by rw [h0, pow_zero, e_add_self]) hg
  · exact h0

/-- **A residual at `fp`, its buffer's words honest**: by its frame, its buffer and its loops' trees of `m` words,
on every memory holding the buffer and the caller's words (the positions, the words `f1`, `f2` the loops read, and
`nx` more words `xv` from offset `xo` of the positions' pointer, the queries' folds for `level_residual`), its loops
complete on every memory holding their words and the buffer's states. -/
theorem res_keyX {name loop1 loop2 : FnId} {sm : Bool} {S1 S2 : List FnId}
    (hlr : FnIs name (osParams (resNp sm)) (resBody sm loop1 loop2)) (hS1 : coreProgram.PureIn S1) (h1 : loop1 ∈ S1)
    (hS2 : coreProgram.PureIn S2) (h2 : loop2 ∈ S2) {F : E × E → E → E × E} {q n1 n2 : ℕ}
    (hq : q < ordG) (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) {Lin : Layout}
    {P X1 X2 : E} {xs : List E} (hxs : xs.length + 5 = resNp sm) {Pos f1 f2 : ℕ → E} {nx xo : ℕ}
    {xv : ℕ → E}
    (hreg : RegPtrs [(0, q), (1, n1), (2, n2)] (P :: X1 :: X2 :: xs ++ [gen ^ (q / resBatch), gen ^ (q % resBatch)])
      (RegionL Lin))
    (hregX : ∀ t < nx, ∃ i, P.limb 0 * addressOfIndex (xo + t) = addressOfIndex i ∧ RegionL Lin i)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → (∀ i < q, LoadHolds rd P i (Pos i)) ∧
      (∀ s < n1, LoadHolds rd X1 s (f1 s)) ∧ ∀ c < n2, LoadHolds rd X2 c (f2 c))
    (hmemX : ∀ rd, LowDef κ rd → MemL rd Lin → ∀ i < nx, LoadHolds rd P (xo + i) (xv i))
    (hl1 : ∀ (rd : Reader) CH, (∀ i < q, LoadHolds rd P i (Pos i)) → (∀ i < nx, LoadHolds rd P (xo + i) (xv i)) →
      (∀ s < n1, LoadHolds rd X1 s (f1 s)) →
      (∀ c < n2, LoadHolds rd X2 c (f2 c)) →
      (∀ i ≤ q / resBatch, ResPair rd CH i (resAt F (0, resZ sm (X1 :: X2 :: xs)) Pos (resBatch * i))) →
      1 + gen ^ (q / resBatch) ≠ 0 → coreProgram.Rel rd loop1
        (1 :: gen ^ (q / resBatch) :: P :: CH :: X1 :: X2 :: xs) [])
    (hl2 : ∀ (rd : Reader) RS, (∀ i < q, LoadHolds rd P i (Pos i)) → (∀ i < nx, LoadHolds rd P (xo + i) (xv i)) →
      (∀ s < n1, LoadHolds rd X1 s (f1 s)) →
      (∀ c < n2, LoadHolds rd X2 c (f2 c)) →
      (∀ t ≤ q % resBatch, ResPair rd RS t (resAt F (0, resZ sm (X1 :: X2 :: xs)) Pos (resBatch * (q / resBatch) + t))) →
      1 + gen ^ (q % resBatch) ≠ 0 →
      coreProgram.Rel rd loop2
        (1 :: gen ^ (q % resBatch) :: RS :: P * gen ^ (resBatch * (q / resBatch)) :: X1 :: X2 :: xs) [])
    (fp : ℕ) :
    ∃ m, ∀ rd, LowDef κ rd → MemL rd (resLb fs name F (0, resZ sm (X1 :: X2 :: xs)) Pos q fp ++ Lin) →
      RelAtIn coreProgram fs cert rd (RegionL Lin) (fun _ ↦ False) fp (fs name + (resSizes q).sum + m) name
        (P :: X1 :: X2 :: xs ++ [gen ^ (q / resBatch), gen ^ (q % resBatch)]) (resOut sm (resAt F (0, resZ sm (X1 :: X2 :: xs)) Pos q)) := by
  classical
  have hqd : resBatch * (q / resBatch) + q % resBatch = q := Nat.div_add_mod q resBatch
  set W := resW F (0, resZ sm (X1 :: X2 :: xs)) Pos q with hWd
  have hWl : W.length = 2 * (q / resBatch + q % resBatch + 1) := resW_length ..
  have hsum : (resSizes q).sum = W.length := by rw [hWl]; simp [resSizes]
  set b := fp + fs name with hbd
  set Lb : Layout := [(b, W)] with hLb
  have hRb : ∀ i, RegionL Lb i → b ≤ i ∧ i < b + W.length := by
    rintro i ⟨e, he, h1, h2⟩
    simp only [hLb, List.mem_singleton] at he
    subst he; exact ⟨h1, h2⟩
  have hCHm : ∀ rd, MemL rd Lb → ReadsAt rd (ofK (addressOfIndex b)) W := fun rd h ↦
    h (b, W) List.mem_cons_self
  obtain ⟨Lk, hLk⟩ : ∃ L, L = Lb ++ Lin := ⟨_, rfl⟩
  have hregK : ∀ i, RegionL Lk i → RegionL Lin i ∨ (b ≤ i ∧ i < b + W.length) := by
    rintro i ⟨e, he, h1, h2⟩
    rw [hLk] at he
    rcases List.mem_append.mp he with he | he
    · exact Or.inr (hRb i ⟨e, he, h1, h2⟩)
    · exact Or.inl ⟨e, he, h1, h2⟩
  have hLinK : ∀ i, RegionL Lin i → RegionL Lk i :=
    fun i ⟨e, he, h⟩ ↦ ⟨e, by rw [hLk]; exact List.mem_append_right _ he, h⟩
  have hLbK : ∀ i, RegionL Lb i → RegionL Lk i :=
    fun i ⟨e, he, h⟩ ↦ ⟨e, by rw [hLk]; exact List.mem_append_left _ he, h⟩
  -- the loops' words, on the restricted memory
  have hres : ∀ rd, LowDef κ rd → MemL rd Lk →
      (∀ i < q, LoadHolds (Main.restrict rd (RegionL Lk)) P i (Pos i)) ∧
      (∀ i < nx, LoadHolds (Main.restrict rd (RegionL Lk)) P (xo + i) (xv i)) ∧
      (∀ s < n1, LoadHolds (Main.restrict rd (RegionL Lk)) X1 s (f1 s)) ∧
      (∀ c < n2, LoadHolds (Main.restrict rd (RegionL Lk)) X2 c (f2 c)) ∧
      MemL (Main.restrict rd (RegionL Lk)) Lb := by
    intro rd hl hL
    rw [hLk] at hL
    obtain ⟨hLb', hLin'⟩ := Main.memL_append.mp hL
    obtain ⟨hP, hD, hH⟩ := hmem rd hl hLin'
    refine ⟨fun i hi ↦ Main.loadHolds_restrict (hP i hi) ?_,
      fun i hi ↦ Main.loadHolds_restrict (hmemX rd hl hLin' i hi) ?_,
      fun s hs ↦ Main.loadHolds_restrict (hD s hs) ?_,
      fun c hc ↦ Main.loadHolds_restrict (hH c hc) ?_, Main.memL_restrict hLb' hLbK⟩
    · obtain ⟨j, hj, hR⟩ := hreg (0, q) (by simp) i hi
      exact ⟨j, hj, hLinK j hR⟩
    · obtain ⟨j, hj, hR⟩ := hregX i hi
      exact ⟨j, hj, hLinK j hR⟩
    · obtain ⟨j, hj, hR⟩ := hreg (1, n1) (by simp) s hs
      exact ⟨j, hj, hLinK j hR⟩
    · obtain ⟨j, hj, hR⟩ := hreg (2, n2) (by simp) c hc
      exact ⟨j, hj, hLinK j hR⟩
  obtain ⟨m1, hm1⟩ := lr_guarded_uniform hS1 h1 fs cert (κ := κ) (Lk := Lk) (G := 1 + gen ^ (q / resBatch) ≠ 0)
    (args := 1 :: gen ^ (q / resBatch) :: P :: ofK (addressOfIndex b) :: X1 :: X2 :: xs)
    (fun hg rd hl hL ↦ by
      obtain ⟨hP, hX, hD, hH, hB⟩ := hres rd hl hL
      refine hl1 _ _ hP hX hD hH (fun i hi ↦ ?_) hg
      rw [← resN_batch hi]
      exact resW_reads (hCHm _ hB) (by omega))
  obtain ⟨m2, hm2⟩ := lr_guarded_uniform hS2 h2 fs cert (κ := κ) (Lk := Lk) (G := 1 + gen ^ (q % resBatch) ≠ 0)
    (args := 1 :: gen ^ (q % resBatch) :: ofK (addressOfIndex (b + 2 * (q / resBatch))) ::
      P * gen ^ (resBatch * (q / resBatch)) :: X1 :: X2 :: xs)
    (fun hg rd hl hL ↦ by
      obtain ⟨hP, hX, hD, hH, hB⟩ := hres rd hl hL
      refine hl2 _ _ hP hX hD hH (fun t ht ↦ ?_) hg
      rw [← ofK_addr_mul_gen_pow b (2 * (q / resBatch)), resPair_mul, ← resN_rest]
      exact resW_reads (hCHm _ hB) (by omega))
  obtain ⟨hz0, hz1⟩ := resW_zero F (0, resZ sm (X1 :: X2 :: xs)) Pos q
  obtain ⟨r0, r1⟩ := resW_pair (F := F) (a0 := (0, resZ sm (X1 :: X2 :: xs))) (Pos := Pos) (q := q)
    (i := q / resBatch + q % resBatch) le_rfl
  refine ⟨m1 + m2, fun rd hl hL ↦ ?_⟩
  have hL' : MemL rd Lk := by rw [hLk]; exact hL
  have h := res_relAtIn hlr hq fs cert (xs := X1 :: X2 :: xs) (by simp only [List.length_cons]; omega)
    (hCHm rd (Main.memL_append.mp hL).1) hWl hz0 hz1 (hm1 _ rd hl hL')
    (hm2 _ rd hl hL') hregK hregK
  rw [show 2 * (q / resBatch) + 2 * (q % resBatch) = 2 * (q / resBatch + q % resBatch) by ring, r0, r1,
    resN_rest, hqd] at h
  rw [hsum]
  exact h

/-- `res_keyX` with no words but the positions and `f1`, `f2`. -/
theorem res_key {name loop1 loop2 : FnId} {sm : Bool} {S1 S2 : List FnId}
    (hlr : FnIs name (osParams (resNp sm)) (resBody sm loop1 loop2)) (hS1 : coreProgram.PureIn S1) (h1 : loop1 ∈ S1)
    (hS2 : coreProgram.PureIn S2) (h2 : loop2 ∈ S2) {F : E × E → E → E × E} {q n1 n2 : ℕ}
    (hq : q < ordG) (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) {Lin : Layout}
    {P X1 X2 : E} {xs : List E} (hxs : xs.length + 5 = resNp sm) {Pos f1 f2 : ℕ → E}
    (hreg : RegPtrs [(0, q), (1, n1), (2, n2)] (P :: X1 :: X2 :: xs ++ [gen ^ (q / resBatch), gen ^ (q % resBatch)])
      (RegionL Lin))
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → (∀ i < q, LoadHolds rd P i (Pos i)) ∧
      (∀ s < n1, LoadHolds rd X1 s (f1 s)) ∧ ∀ c < n2, LoadHolds rd X2 c (f2 c))
    (hl1 : ∀ (rd : Reader) CH, (∀ i < q, LoadHolds rd P i (Pos i)) → (∀ s < n1, LoadHolds rd X1 s (f1 s)) →
      (∀ c < n2, LoadHolds rd X2 c (f2 c)) →
      (∀ i ≤ q / resBatch, ResPair rd CH i (resAt F (0, resZ sm (X1 :: X2 :: xs)) Pos (resBatch * i))) →
      1 + gen ^ (q / resBatch) ≠ 0 → coreProgram.Rel rd loop1
        (1 :: gen ^ (q / resBatch) :: P :: CH :: X1 :: X2 :: xs) [])
    (hl2 : ∀ (rd : Reader) RS, (∀ i < q, LoadHolds rd P i (Pos i)) → (∀ s < n1, LoadHolds rd X1 s (f1 s)) →
      (∀ c < n2, LoadHolds rd X2 c (f2 c)) →
      (∀ t ≤ q % resBatch, ResPair rd RS t (resAt F (0, resZ sm (X1 :: X2 :: xs)) Pos (resBatch * (q / resBatch) + t))) →
      1 + gen ^ (q % resBatch) ≠ 0 →
      coreProgram.Rel rd loop2
        (1 :: gen ^ (q % resBatch) :: RS :: P * gen ^ (resBatch * (q / resBatch)) :: X1 :: X2 :: xs) [])
    (fp : ℕ) :
    ∃ m, ∀ rd, LowDef κ rd → MemL rd (resLb fs name F (0, resZ sm (X1 :: X2 :: xs)) Pos q fp ++ Lin) →
      RelAtIn coreProgram fs cert rd (RegionL Lin) (fun _ ↦ False) fp (fs name + (resSizes q).sum + m) name
        (P :: X1 :: X2 :: xs ++ [gen ^ (q / resBatch), gen ^ (q % resBatch)]) (resOut sm (resAt F (0, resZ sm (X1 :: X2 :: xs)) Pos q)) :=
  res_keyX (nx := 0) (xo := 0) (xv := fun _ ↦ 0) hlr hS1 h1 hS2 h2 hq fs cert κ hxs hreg
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hmem (fun _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _))
    (fun rd CH hP _ ↦ hl1 rd CH hP) (fun rd RS hP _ ↦ hl2 rd RS hP) fp

/-- The chains' ends are the loops' state after the `q` queries. -/
theorem lrRet_eq (q cols : ℕ) (D : ℕ → E) (p : ℕ → E) (fo : E → E) (M : E) :
    lrRet q cols D p fo M = resAt (lrF cols D fo M) (0, 0) p q := by
  unfold lrRet resAt resFold
  rw [List.foldl_map, List.foldl_map]

/-- **`level_residual` at `fp`, its buffer's words honest** (`res_keyX` with the queries' folds, its loops by
`lrLoop1_complete`, `lrLoop2_complete`). -/
theorem lr_key {name loop1 loop2 : FnId} {q cols : ℕ}
    (hlr : FnIs name (osParams 5) (lrBody loop1 loop2))
    (hl1 : FnIs loop1 (osParams 6) (lrLoop1Body cols loop1))
    (hl2 : FnIs loop2 (osParams 6) (lrLoop2Body cols loop2))
    (hF : LrFacts cols loop1 loop2) (hqb : resBatch ≤ q) (hq : q < ordG)
    (fs : FnId → ℕ) (cert : FnId → V → ℕ)
    (κ : ℕ) {Lin : Layout} {P BD M : E} {D p : ℕ → E} {fo : E → E}
    (hreg : RegPtrs [(0, q), (1, cols)] [P, BD, M, gen ^ (q / resBatch), gen ^ (q % resBatch)] (RegionL Lin))
    (hfreg : FoldReg P q (RegionL Lin))
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin →
      (∀ i < q, LoadHolds rd P i (p i)) ∧ (∀ i < q, LoadHolds rd P (qFold + i) (fo (p i))) ∧
        ∀ s < cols, LoadHolds rd BD s (D s)) (fp : ℕ) :
    ∃ m, ∀ rd, LowDef κ rd → MemL rd (resLb fs name (lrF cols D fo M) (0, 0) p q fp ++ Lin) →
      RelAtIn coreProgram fs cert rd (RegionL Lin) (fun _ ↦ False) fp
        (fs name + (resSizes q).sum + m) name
        [P, BD, M, gen ^ (q / resBatch), gen ^ (q % resBatch)]
        [(lrRet q cols D p fo M).1, (lrRet q cols D p fo M).2] := by
  obtain ⟨hc1, hp1, hp2, -⟩ := hF
  have hqd : resBatch * (q / resBatch) + q % resBatch = q := Nat.div_add_mod q resBatch
  rw [lrRet_eq]
  exact res_keyX (sm := false) (xs := []) (n2 := 0) (f2 := fun _ ↦ 0) (xo := qFold) (xv := fun i ↦ fo (p i))
    (lrBody_res loop1 loop2 ▸ hlr) (lr_pureIn hl1 hp1) (List.mem_singleton_self _) (lr_pureIn hl2 hp2)
    (List.mem_singleton_self _) (F := lrF cols D fo M) hq fs cert κ rfl
    (fun e he t ht ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hreg _ (by simp) t ht
      · exact hreg _ (by simp) t ht
      · exact absurd ht (Nat.not_lt_zero _))
    hfreg (fun rd hl hL ↦ ⟨(hmem rd hl hL).1, (hmem rd hl hL).2.2, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩)
    (fun rd hl hL ↦ (hmem rd hl hL).2.1)
    (fun _ _ hP hX hD _ hrc ↦
      lrLoop1_complete hl1 hc1 (Nat.div_pos hqb (by norm_num [resBatch])) hP hX hD hrc)
    (fun _ _ hP hX hD _ hrs hg ↦ lrLoop2_complete hl2 hc1 (pos_of_guard hg)
      (fun k hk ↦ by rw [loadHolds_mul_gen_pow]; exact hP _ (by omega))
      (fun k hk ↦ by
        rw [loadHolds_mul_gen_pow, show resBatch * (q / resBatch) + (qFold + k) =
          qFold + (resBatch * (q / resBatch) + k) by omega]
        exact hX _ (by omega)) hD hrs hg) fp

/-- **`level_residual` at an entry is `LrAtD`.** -/
theorem lrAtD_of {name loop1 loop2 : FnId} {cols : ℕ}
    (hlr : FnIs name (osParams 5) (lrBody loop1 loop2))
    (hl1 : FnIs loop1 (osParams 6) (lrLoop1Body cols loop1))
    (hl2 : FnIs loop2 (osParams 6) (lrLoop2Body cols loop2))
    (hF : LrFacts cols loop1 loop2) (fs : FnId → ℕ) (cert : FnId → V → ℕ)
    (κ : ℕ) : LrAtD fs cert κ name cols := by
  intro q hqb hq Lin P BD M D p fo hreg hfreg hmem fp
  obtain ⟨m, hm⟩ := lr_key hlr hl1 hl2 hF hqb hq fs cert κ hreg hfreg hmem fp
  refine ⟨fs name + (resSizes q).sum + m, resLb fs name (lrF cols D fo M) (0, 0) p q fp, _, [],
    ⟨rfl, rfl⟩, ?_, by simp [resLb, DisjL],
    fun rd hl hL ↦ relAtIn_dmono (hm rd hl (by simpa using hL)) (fun i hi ↦ ?_)⟩
  · intro e he
    simp only [resLb, List.nil_append, List.mem_singleton] at he
    subst he
    simp only [resW_length, resSizes, List.sum_cons, List.sum_nil]
    omega
  · obtain ⟨e, he, _⟩ := hi; simp at he

/-- **`level_residual` is complete placed at every specialization.** -/
theorem level_residual_completeAt : level_residual_completeAt_Spec := by
  intro fs cert κ _ _ _ e he
  obtain ⟨hlr, hl1, hl2⟩ := lrTable_ok e he
  exact lrAtD_of hlr hl1 hl2 (lrTable_facts e he) fs cert κ

end
end LeanVM.Guest.B1
