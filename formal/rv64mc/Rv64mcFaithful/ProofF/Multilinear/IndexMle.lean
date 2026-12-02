/-
  Rv64mcFaithful.ProofF.Multilinear.IndexMle

  **`verifier::multilinear::index_mle` meets `IndexMleC`** over any program holding its template, from `clmul`'s
  `ClmulC`; and at the faithful image (`total_image`).

  Empty points return one. The loop walks the point forward (`Total.loop` on the coordinates left), its invariant
  `Inv` the Model's state `(acc, g)` after the first `j` coordinates (`st`), of which the code keeps `acc`'s limbs and
  only `g`'s first limb (the second is zero, `st_snd`), the frame and the saved words. Each pass is run in four
  stretches, three registers named by their Model values in between (`total_upd`): the factor `1 + c (1 + g)` (two
  `clmul` calls, `IndexMleBlocks`), then `spread g0`'s high and low words (`hi_spread`, `lo_spread`); the product
  `acc * factor` closes by `eMul_eq_halves'`, `field_norm`, `ac_rfl`, the square by `eSquare_fst_spread`.

  ## Main definitions

  * `st`, `Inv`

  ## Main results

  * `st_succ`, `indexMleRust_eq`, `st_snd`, `sq_fst`, `fwd16`, `fwd16_exit`, `shl4`, `st_zero`
  * `body`, `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Shared.Lemmas.Slice
import Rv64mcFaithful.ProofF.Multilinear.IndexMleBlocks
import Rv64mcFaithful.ProofF.Field.Clmul
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.GenF.Link.Verifier.Multilinear
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Multilinear.IndexMle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Field Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ClmulC IndexMleC ESliceH)
open Rv64mc.ProofF.Multilinear.IndexMleBlocks Rv64mc.ProofF.Field.EPowBlocks
open Rv64mc.GenF.Verifier.Multilinear.IndexMle (Link tmpl)

/-- `index_mle`'s state `(acc, g)` after the first `j` coordinates. -/
def st (xs : List E) (j : Nat) : E × E :=
  (xs.take j).foldl (fun (acc : E × E) c ↦ (acc.1 * (1 + c * (1 + acc.2)), Model.squareE acc.2))
    (1, LeanVM.Protocol.Verifier.gen)

theorem st_succ {xs : List E} {j : Nat} (hj : j < xs.length) :
    st xs (j + 1) = ((st xs j).1 * (1 + xs[j] * (1 + (st xs j).2)), Model.squareE (st xs j).2) := by
  rw [st, List.take_succ_eq_append_getElem hj, List.foldl_append]
  rfl

theorem indexMleRust_eq (xs : List E) : Model.indexMleRust xs = (st xs xs.length).1 := by
  rw [Model.indexMleRust, st, List.take_length]

/-- **`g`'s second limb stays zero.** -/
theorem st_snd (xs : List E) (j : Nat) : (Model.limbs (st xs j).2).2 = 0#64 := by
  induction j with
  | zero =>
    rw [show st xs 0 = (1, LeanVM.Protocol.Verifier.gen) by simp only [st, List.take_zero, List.foldl_nil]]
    rw [Model.limbs_gen]
    rfl
  | succ j ih =>
    rcases Nat.lt_or_ge j xs.length with hj | hj
    · rw [st_succ hj, limbs_squareE,
        show Model.limbs (st xs j).2 = ((Model.limbs (st xs j).2).1, 0#64) from Prod.ext rfl ih]
      exact eSquare_snd_zero _
    · have e : st xs (j + 1) = st xs j := by
        simp only [st, List.take_of_length_le (show xs.length ≤ j + 1 by omega),
          List.take_of_length_le (show xs.length ≤ j by omega)]
      rw [e]
      exact ih

theorem sq_fst (g : E) (hg : (Model.limbs g).2 = 0#64) :
    (Model.limbs (Model.squareE g)).1 = (Model.eSquare ((Model.limbs g).1, 0#64)).1 := by
  rw [limbs_squareE, show Model.limbs g = ((Model.limbs g).1, 0#64) from Prod.ext rfl hg]

theorem lo128_zero : lo128 0#128 = 0#64 := rfl
theorem hi128_zero : hi128 0#128 = 0#64 := rfl

/-- The pointer to coordinate `j + 1`. -/
theorem fwd16 (q : Word) (j : Nat) :
    q + BitVec.ofNat 64 (16 * j) + 16#64 = q + BitVec.ofNat 64 (16 * (j + 1)) := by
  rw [show 16 * (j + 1) = 16 * j + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc]

theorem fwd16_exit {q : Word} {j n : Nat} (hn : 16 * n < 2 ^ 64) (hj : j < n) :
    q + BitVec.ofNat 64 (16 * j) + 16#64 = q + BitVec.ofNat 64 (16 * n) ↔ j + 1 = n := by
  rw [fwd16, BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- The loop's head (label 90) with `k + 1` coordinates left. -/
def Inv (env : EnvH) (xs : List E) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ j, j + k + 1 = xs.length ∧ R .x2 = top + 0xffffffffffffff70#64 ∧
    R .x8 = regs .x10 + BitVec.ofNat 64 (16 * j) ∧
    R .x9 = (Model.limbs (st xs j).1).1 ∧ R .x18 = (Model.limbs (st xs j).1).2 ∧
    R .x25 = (Model.limbs (st xs j).2).1 ∧ R .x26 = 0x5555555555555555#64 ∧ R .x27 = 0x0000ffff0000ffff#64 ∧
    FrameW (fun a => StackW env top (fun _ => False) a) m M ∧ env.Static M ∧ M.code = m.code ∧
    ∀ a, top + 0xffffffffffffff70#64 ≤ a → M.getMem a =
      (((((((((((((((((m.setMem (top + 0xfffffffffffffff8#64) ret).setMem (top + 0xfffffffffffffff0#64)
        (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9)).setMem (top + 0xffffffffffffffe0#64)
        (regs .x18)).setMem (top + 0xffffffffffffffd8#64) (regs .x19)).setMem (top + 0xffffffffffffffd0#64)
        (regs .x20)).setMem (top + 0xffffffffffffffc8#64) (regs .x21)).setMem (top + 0xffffffffffffffc0#64)
        (regs .x22)).setMem (top + 0xffffffffffffffb8#64) (regs .x23)).setMem (top + 0xffffffffffffffb0#64)
        (regs .x24)).setMem (top + 0xffffffffffffffa8#64) (regs .x25)).setMem (top + 0xffffffffffffffa0#64)
        (regs .x26)).setMem (top + 0xffffffffffffff98#64) (regs .x27)).setMem (top + 0xffffffffffffff90#64)
        (regs .x10 + BitVec.ofNat 64 (16 * xs.length))).setMem (top + 0xffffffffffffff88#64)
        0x00ff00ff00ff00ff#64).setMem (top + 0xffffffffffffff80#64) 0x0f0f0f0f0f0f0f0f#64).setMem
        (top + 0xffffffffffffff78#64) 0x3333333333333333#64).getMem a

set_option maxHeartbeats 300000 in
-- one executor run of the loop body: five `clmul` calls, three stops
set_option rv_sym.heap true in
/-- **The loop**, from its head with `Inv`. -/
theorem body {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hC : ClmulC env p L.clmul.idx needC) (hn : 144 + needC ≤ need) {xs : List E}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hx : ESliceH env top (regs .x10) (regs .x11) xs m)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hw : WindowsH env top m)
    (hk : ∀ r' m', HoldsTH.post env (Rv64mc.Spec.Multilinear.IndexMle.Post xs)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (h2 : regs .x2 = top) :
    ∀ k R M, Inv env xs ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩ := by
  have hC' := keepAbove hC
  refine Total.loop (I := rvIsa) (Inv env xs ret top regs m) fun k R M hI ih => ?_
  obtain ⟨j, hI⟩ := hI
  obtain ⟨hjk, -, -, -, -, -, -, -, hF, -, hcode, hkeep⟩ := id hI
  have hj : j < xs.length := by omega
  have hbx := hx.bound
  obtain ⟨ex0, ex8⟩ := hx.load hF hj
  have wx0 : inWindow (regs .x10 + BitVec.ofNat 64 (16 * j)) 8 = true := by simpa using hx.win hj 0 (by omega)
  have wx8 := hx.win hj 8 le_rfl
  have ax0 : (regs .x10 + BitVec.ofNat 64 (16 * j)).toNat % 8 = 0 := by simpa using hx.al hj 0 (by omega)
  have ax8 := hx.al hj 8 (by omega)
  have hg := st_snd xs j
  rv_introT hI
  rv_symTH hp stop [166] with [hL] using [hC']
  all_goals try with_reducible assumption
  have f1 : FrameW _ _ _ := hret1_14
  have f2 : FrameW _ _ _ := hret2_14
  have k1 := hret1_18
  have k2 := hret2_18
  have c1 := hret1_19
  have c2 := hret2_19
  have hd : ∀ c : E, Model.limbs (1 + c * (1 + (st xs j).2)) =
      ((Model.eMul (Model.limbs c) ((Model.limbs (st xs j).2).1 ^^^ 1#64, 0#64)).1 ^^^ 1#64,
        (Model.eMul (Model.limbs c) ((Model.limbs (st xs j).2).1 ^^^ 1#64, 0#64)).2) := by
    intro c
    rw [limbs_one_add, ← Model.eMul_eq, limbs_one_add, hg]
  refine total_upd .x20 (v := (Model.limbs (1 + xs[j] * (1 + (st xs j).2))).1) ?_ ?_
  · rv_mem
    simp only [ex0]
    rw [hd]
    simp only [Rv64mc.ProofF.Shared.eMul_eq_halves', clmul_zero_right, lo128_zero, hi128_zero, BitVec.zero_xor,
      BitVec.xor_zero]
    field_norm
    ac_rfl
  refine total_upd .x19 (v := (Model.limbs (1 + xs[j] * (1 + (st xs j).2))).2) ?_ ?_
  · rv_mem
    simp only [ex0, ex8]
    rw [hd]
    simp only [Rv64mc.ProofF.Shared.eMul_eq_halves', clmul_zero_right, lo128_zero, hi128_zero, BitVec.zero_xor,
      BitVec.xor_zero]
    field_norm
    simp only [BitVec.zero_ushiftRight, BitVec.zero_shiftLeft, BitVec.xor_zero]
    ac_rfl
  rv_symTH hp stop [332] with [hL] using [hC']
  refine total_upd .x12 (v := hi128 (Model.spread (Model.limbs (st xs j).2).1)) ?_ ?_
  · rv_mem
    rw [hi_spread]
    simp only [sprU]
    rw [hi_start]
  rv_symTH hp stop [346] with [hL]
  refine total_upd .x13 (v := lo128 (Model.spread (Model.limbs (st xs j).2).1)) ?_ ?_
  · rv_mem
    rw [lo_spread]
    simp only [sprU]
    rw [lo_start]
  rv_symTH hp with [hL]
  · -- the back edge
    have hj1 : j + 1 ≠ xs.length := fun h => hc ((fwd16_exit (by omega) hj).2 h)
    refine ih (k - 1) _ _ (by omega)
      ⟨j + 1, by omega, rfl, fwd16 _ _, ?_, ?_, ?_, rfl, rfl, ?_, hret3_15, ?_, ?_⟩
    · rv_mem
      rw [st_succ hj]
      simp only [← Model.eMul_eq, Rv64mc.ProofF.Shared.eMul_eq_halves']
      field_norm
      ac_rfl
    · rv_mem
      rw [st_succ hj]
      simp only [← Model.eMul_eq, Rv64mc.ProofF.Shared.eMul_eq_halves']
      field_norm
      ac_rfl
    · rv_mem
      rw [st_succ hj]
      simp only
      rw [sq_fst _ hg, eSquare_fst_spread]
      dsimp only
      ac_rfl
    · have f3 : FrameW _ _ _ := hret1_14
      have f4 : FrameW _ _ _ := hret2_14
      have f5 : FrameW _ _ _ := hret3_14
      rv_frameTH
      all_goals exact stackW_sub 144 rfl (by omega)
    · rw [hret3_19, hret2_19, hret1_19, c2, c1, hcode]
    · intro a ha
      rw [hret3_18 a ha, hret2_18 a ha, hret1_18 a ha, k2 a ha, k1 a ha, hkeep a ha]
  · have f3 : FrameW _ _ _ := hret1_14
    have f4 : FrameW _ _ _ := hret2_14
    have f5 : FrameW _ _ _ := hret3_14
    show FrameW _ _ _
    rv_frameTH
    · rw [h2]; exact fun _ h => h
    all_goals rw [h2]; exact stackW_sub 144 rfl (by omega)
  all_goals have hj1 : j + 1 = xs.length := (fwd16_exit (by omega) hj).1 hc
  · rw [indexMleRust_eq, ← hj1, st_succ hj]
    simp only [← Model.eMul_eq, Rv64mc.ProofF.Shared.eMul_eq_halves']
    field_norm
    ac_rfl
  · rw [indexMleRust_eq, ← hj1, st_succ hj]
    simp only [← Model.eMul_eq, Rv64mc.ProofF.Shared.eMul_eq_halves']
    field_norm
    ac_rfl

theorem shl4 (n : Nat) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem st_zero (xs : List E) : st xs 0 = (1, LeanVM.Protocol.Verifier.gen) := by
  simp only [st, List.take_zero, List.foldl_nil]

set_option rv_sym.heap true in
/-- **`index_mle` meets `IndexMleC`**, with its 144 bytes of frame above `clmul`'s need. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hC : ClmulC env p L.clmul.idx needC) (hn : 144 + needC ≤ need) :
    IndexMleC env p i need := by
  intro xs
  have hC' := keepAbove hC
  rv_autoTH hp with [hL] using [hC']
  all_goals have hbx := hpre_6
  all_goals simp only [List.length_map, GenF.Layouts.E.byteSize] at hbx
  · show FrameW _ _ _
    rv_frameTH
  iterate 2
    have h0 : xs = [] := List.length_eq_zero_iff.1 (by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this)
    subst h0
    simp only [Model.indexMleRust, List.foldl_nil, Model.limbs_one, Model.eOne]
  have h0 : xs.length ≠ 0 := fun h => hc (by rw [h])
  rw [hpre_2] at hpre_8
  refine body (top := top) hp hL hC hn ⟨hpre_5, ⟨hpre_6, hpre_7⟩, hpre_8⟩ hpre_3 hpre_9 hpre_10 hk hpre_2
    (xs.length - 1) _ _ ?_
  refine ⟨0, by omega, rfl, by simp [Tactic.rf], ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_,
    fun a _ => by rw [shl4]⟩
  · rw [st_zero, Model.limbs_one]; rfl
  · rw [st_zero, Model.limbs_one]; rfl
  · rw [st_zero]; dsimp only; rw [Model.limbs_gen]; rfl
  · rv_frameTH
  · rv_staticTH
  · simp only [MachineState.code_setMem]

open MachineChecked.RiscV.Lift in
/-- **`index_mle` of the faithful image meets `IndexMleC`**, for every `need` at least its own (`GenF.Needs`' 304),
given `clmul`'s class mask in `env.data`. -/
theorem total_image (env : EnvH) (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat}
    (hn : 304 ≤ need) :
    IndexMleC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.IndexMle need :=
  total GenF.Verifier.Multilinear.IndexMle.tmpl_eq GenF.Verifier.Multilinear.IndexMle.wf
    (Field.Clmul.total_image env hd le_rfl) hn

end Rv64mc.ProofF.Multilinear.IndexMle

/--
info: 'Rv64mc.ProofF.Multilinear.IndexMle.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.IndexMle.total_image

/-- info: 'Rv64mc.ProofF.Multilinear.IndexMle.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.IndexMle.total
