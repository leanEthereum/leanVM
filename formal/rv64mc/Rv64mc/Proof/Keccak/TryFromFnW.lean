/-
  Rv64mc.Proof.Keccak.TryFromFnW

  `core::array::try_from_fn` building `verify_layer`'s 25 lane weights computes `Spec.Keccak.LaneWeights.laneWeights`:
  a functional total contract (`FnT`: precondition `TryFromFnT.PreT` and `LaneWeights.Pre`, postcondition
  `LaneWeights.Post`, or the run ends with `a0 = 2`), and from it the windowed partial contract (`specW`, by
  `HoldsT.holds_abort_code`).

  The proof re-runs `TryFromFnT.total` with values. The shifted lanes the code computes by a multiply-high by the
  static word `0x3333333333333334` are `Model.alongRust (64 lane) 4 / 64` and `Model.alongRust (64 lane) 3 / 64`
  (`shifts_ok`, by `decide` over the 25 lanes); the three elements are read through the frame (`eq_lane` is owned),
  and each lane's weight is `E::mul`'s two values and the limbs' `xor` (`Model.eMul_eq`, `Model.eAdd_eq`), stored in
  the frame's array (`ArrW`); `memcpy` copies the array to `sret` (`CloneUsizeF.word_of_copy`).

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`, `ArrW`, `LInvW`, `BInvW`, `TInvW`

  ## Main results

  * `shifts_ok`, `weight_eq`, `loopW`, `bodyW`, `tailW`, `total`, `ofT`
-/

import Rv64mc.Proof.Keccak.TryFromFnT
import Rv64mc.Proof.Runtime.FromIterEW
import Rv64mc.Proof.Runtime.CloneUsizeF
import Rv64mc.Spec.Keccak.LaneWeights

namespace Rv64mc.Proof.Keccak.TryFromFnW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.FromElemT (keep_store data0)
open Rv64mc.Proof.Keccak.TryFromFnT
open Rv64mc.Spec.Keccak.LaneWeights (laneWeights)
open Rv64mc.Gen.Core.Array.TryFromFnNeverShortCircuHc949fc7d (Link tmpl d_c8_e5d50e4a_words)

/-- The functional precondition: the safety one and the first contract's. -/
def PreF (env : Env) (eqLane : List E) (beta : E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Spec.Keccak.LaneWeights.Pre env eqLane beta regs m

/-- **The functional total contract of `verify_layer`'s `try_from_fn`**, for every `eq_lane` and `beta`. -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ eqLane beta, HoldsT env p i need (PreF env eqLane beta) (Spec.Keccak.LaneWeights.Post eqLane beta) OutT AbortStop

/-- **The windowed partial contract**: the first contract's, under the safety precondition. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ eqLane beta, HoldsW env p i need (PreF env eqLane beta) (Spec.Keccak.LaneWeights.Post eqLane beta) OutT

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun eqLane beta => (h eqLane beta).holds_abort_code

variable {env : Env}

/-- The `mulhu` constant, `⌈2 ^ 64 / 5⌉`. -/
abbrev c5 : Word := 0x3333333333333334#64

/-- The lane's residue as the code computes it, `lane % 5`. -/
abbrev resid (r : Word) : Word := r - BinOp.mulhu.eval r c5 - BinOp.mulhu.eval r c5 <<< 2

/-- The negated residue as the code computes it from the lane counter, `- (lane % 5)`. -/
abbrev nresid (r : Word) : Word :=
  BinOp.mulhu.eval (r &&& 255#64) c5 <<< 2 + (BinOp.mulhu.eval (r &&& 255#64) c5 - (r &&& 255#64))

theorem shifts_fin : ∀ l : Fin 25,
    (¬ resid (BitVec.ofNat 64 l.val) = 0#64 → (resid (BitVec.ofNat 64 l.val) + 18446744073709551615#64 +
      BitVec.ofNat 64 l.val + nresid (BitVec.ofNat 64 l.val)).toNat = Model.alongRust (64 * l.val) 4 / 64) ∧
    (resid (BitVec.ofNat 64 l.val) = 0#64 → (BitVec.ofNat 64 l.val + 4#64 + nresid (BitVec.ofNat 64 l.val)).toNat =
      Model.alongRust (64 * l.val) 4 / 64) ∧
    (resid (BitVec.ofNat 64 l.val) < 2#64 → (BitVec.ofNat 64 l.val + 3#64).toNat =
      Model.alongRust (64 * l.val) 3 / 64) ∧
    (2#64 ≤ resid (BitVec.ofNat 64 l.val) → (BitVec.ofNat 64 l.val + 18446744073709551614#64).toNat =
      Model.alongRust (64 * l.val) 3 / 64) := by
  decide +kernel

/-- **The shifted lanes**: the code's multiply-high arithmetic on each path gives `alongRust (64 lane) k / 64`. -/
theorem shifts_ok {r : Word} (hr : r.toNat < 25) :
    (¬ resid r = 0#64 → (resid r + 18446744073709551615#64 + r + nresid r).toNat =
      Model.alongRust (64 * r.toNat) 4 / 64) ∧
    (resid r = 0#64 → (r + 4#64 + nresid r).toNat = Model.alongRust (64 * r.toNat) 4 / 64) ∧
    (resid r < 2#64 → (r + 3#64).toNat = Model.alongRust (64 * r.toNat) 3 / 64) ∧
    (2#64 ≤ resid r → (r + 18446744073709551614#64).toNat = Model.alongRust (64 * r.toNat) 3 / 64) := by
  have h := shifts_fin ⟨r.toNat, hr⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  exact h

/-- The frame's array (at `sp + 0x28`, `top - 504`) holds the first `j` weights. -/
def ArrW (eqLane : List E) (beta : E) (top : Word) (j : Nat) (M : MachineState) : Prop :=
  EListAt M (top + 18446744073709551112#64) (((laneWeights eqLane beta).take j).map Model.limbs)

/-- `LInv` with the lane counter `x21` equal to the lane and the weights of the lanes done in the array. -/
def LInvW (env : Env) (eqLane : List E) (beta : E) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env m top ret regs k R M ∧ R .x21 = R .x22 ∧ R .x23 = c5 ∧ ArrW eqLane beta top (R .x22).toNat M

/-- `BInv` with the shifted lanes' values and the weights of the lanes done in the array. -/
def BInvW (env : Env) (eqLane : List E) (beta : E) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  BInv env m top ret regs k R M ∧ R .x21 = R .x22 ∧
    (R .x10).toNat = Model.alongRust (64 * (R .x22).toNat) 4 / 64 ∧
    (R .x11).toNat = Model.alongRust (64 * (R .x22).toNat) 3 / 64 ∧ R .x23 = c5 ∧
    ArrW eqLane beta top (R .x22).toNat M

set_option rv_sym.heap true in
/-- **The loop with the values**, from its head to the lane's body (instruction 98), through the three bounds
    checks and the shifted lanes' arithmetic. -/
theorem loopW {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hn : 544 ≤ need) (hnP : 544 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {eqLane : List E} {beta : E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hbody : ∀ k, (∀ R M, 0 < k → LInvW env eqLane beta m top ret regs (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩) →
      ∀ R M, BInvW env eqLane beta m top ret regs k R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvW env eqLane beta m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvW env eqLane beta m top ret regs) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨-, -, hk1, hle, hx24, hx25, -, -, -, -, hK, hF, hS, hcode⟩, h21, h23, hA⟩ := id hI
  replace hI := hI.1
  have hsh := shifts_ok (r := R .x22) (by omega)
  rv_introT hI
  simp only [saved] at hI_11
  rv_symT hp stop [98] with [hL] using [hpb]
  all_goals
    have hlt : (R .x22).toNat < (regs .x12).toNat :=
      Nat.lt_of_le_of_ne hle fun h => hc_1 (BitVec.eq_of_toNat_eq h.symm)
    refine hbody k (fun R' M' hk0 hI' => ih (k - 1) R' M' (by omega) hI') _ _
      ⟨⟨?_, ?_, ?_, hlt, ?_, hx25 hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, h23, hA⟩
    all_goals try simp only [Tactic.rf]
    all_goals rv_closeT
    all_goals
      rw [h23] at hc_2 hc_4
      try rw [h21]
      try rw [h23]
      generalize hx : R .x22 - BinOp.mulhu.eval (R .x22) c5 - BinOp.mulhu.eval (R .x22) c5 <<< 2 = x at hc_2 hc_4 ⊢
      generalize hy : BinOp.mulhu.eval (R .x22 &&& 255#64) c5 <<< 2 + (BinOp.mulhu.eval (R .x22 &&& 255#64) c5 -
        (R .x22 &&& 255#64)) = y at ⊢
      rw [show resid (R .x22) = x from hx] at hsh
      rw [show nresid (R .x22) = y from hy] at hsh
    · first | exact (hsh.1 hc_2 :) | exact (hsh.2.1 hc_2 :)
    · first | exact (hsh.2.2.1 hc_4 :) | exact (hsh.2.2.2 hc_4 :)

theorem laneWeights_length (eqLane : List E) (beta : E) : (laneWeights eqLane beta).length = 25 := by
  simp only [laneWeights, List.length_map, List.length_range]

/-- **`memcpy`'s 400 bytes from the frame's array to `d`** carry its 25 elements. -/
theorem copy_ok {M m1 : MachineState} {s d : Word} {es : List (Word × Word)} (hes : es.length = 25)
    (hE : EListAt M s es) (hd8 : d.toNat % 8 = 0) (hs8 : s.toNat % 8 = 0) (hdb : d.toNat + 400 < 2 ^ 64)
    (hsb : s.toNat + 400 < 2 ^ 64)
    (hcp : ∀ k < 400, m1.getByte (d + BitVec.ofNat 64 k) = M.getByte (s + BitVec.ofNat 64 k)) : EListAt m1 d es := by
  refine ⟨by simp only [Layouts.E.byteSize, hes]; omega, fun k hk => ?_⟩
  obtain ⟨e0, e1⟩ := hE.2 k hk
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize] at e0 e1 ⊢
  have w := fun j (hj : 8 * j + 8 ≤ 400) => Runtime.CloneUsizeF.word_of_copy hd8 hs8 hdb hsb hcp hj
  have ad0 : ∀ q : Word, q.toNat + 400 < 2 ^ 64 →
      q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 0 = q + BitVec.ofNat 64 (8 * (2 * k)) := fun q hq => by
    rw [BitVec.add_zero, show 16 * k = 8 * (2 * k) by omega]
  have ad8 : ∀ q : Word, q.toNat + 400 < 2 ^ 64 →
      q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8 = q + BitVec.ofNat 64 (8 * (2 * k + 1)) := fun q hq => by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega),
      toNat_add_ofNat (by omega)]
    omega
  rw [ad0 d hdb, ad8 d hdb]
  rw [ad0 s hsb] at e0
  rw [ad8 s hsb] at e1
  exact ⟨(w _ (by omega)).trans e0, (w _ (by omega)).trans e1⟩

/-- **One lane's weight**, as the code computes it from the three elements' limbs: `E::mul` by `beta` of the
    shifted lane `b`, `xor` the shifted lane `a`, `E::mul` by `beta`, `xor` the lane. -/
theorem weight_eq (L A B beta : E) :
    ((Model.eMul (Model.limbs beta) ((Model.eMul (Model.limbs beta) (Model.limbs B)).1 ^^^ (Model.limbs A).1,
        (Model.eMul (Model.limbs beta) (Model.limbs B)).2 ^^^ (Model.limbs A).2)).1 ^^^ (Model.limbs L).1,
      (Model.eMul (Model.limbs beta) ((Model.eMul (Model.limbs beta) (Model.limbs B)).1 ^^^ (Model.limbs A).1,
        (Model.eMul (Model.limbs beta) (Model.limbs B)).2 ^^^ (Model.limbs A).2)).2 ^^^ (Model.limbs L).2) =
      Model.limbs (L + beta * (A + beta * B)) := by
  have e1 : ((Model.eMul (Model.limbs beta) (Model.limbs B)).1 ^^^ (Model.limbs A).1,
      (Model.eMul (Model.limbs beta) (Model.limbs B)).2 ^^^ (Model.limbs A).2) = Model.limbs (beta * B + A) := by
    rw [Model.eMul_eq, ← Model.eAdd_eq]; rfl
  rw [e1, Model.eMul_eq]
  show Model.eAdd (Model.limbs (beta * (beta * B + A))) (Model.limbs L) = _
  rw [Model.eAdd_eq]
  congr 1
  ring

/-- **One lane's pass**: the three elements read through the frame (`eq_lane` owned), the weight stored at the
    array's element `j` after the two calls (which keep the caller's frame). -/
theorem lane_ok {m M m2 : MachineState} {top x24 x25 X10 X11 : Word} {regs : Reg → Word} {eqLane : List E}
    {beta : E} {j : Nat} (hpre : PreF env eqLane beta regs m) (htop : regs .x2 = top)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hstk : env.stackLimit.toNat + 544 ≤ top.toNat)
    (hF : env.Frame top Tactic.F m M) (hA : ArrW eqLane beta top j M) (hj : j < 25) (hjl : j < (regs .x12).toNat)
    (h25 : x25.toNat = (regs .x11).toNat + 8 + 16 * j) (h24 : x24.toNat = top.toNat - 496 + 16 * j)
    (ha : X10.toNat = Model.alongRust (64 * j) 4 / 64) (hb : X11.toNat = Model.alongRust (64 * j) 3 / 64)
    (ha' : X10.toNat < (regs .x12).toNat) (hb' : X11.toNat < (regs .x12).toNat)
    (h88 : M.getMem (top + 18446744073709551088#64) = regs .x11)
    (h96 : M.getMem (top + 18446744073709551096#64) = regs .x13)
    (h104 : M.getMem (top + 18446744073709551104#64) = regs .x14)
    (hk2 : ∀ a, top + 18446744073709551072#64 ≤ a → m2.getMem a = M.getMem a) :
    ArrW eqLane beta top (j + 1) ((m2.setMem (x24 + 18446744073709551608#64)
      ((Model.eMul (M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551104#64))
        ((Model.eMul (M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551104#64))
          (M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4),
            M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4 + 8#64))).1 ^^^
          M.getMem (M.getMem (top + 18446744073709551088#64) + X10 <<< 4),
        (Model.eMul (M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551104#64))
          (M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4),
            M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4 + 8#64))).2 ^^^
          M.getMem (M.getMem (top + 18446744073709551088#64) + X10 <<< 4 + 8#64))).1 ^^^
        M.getMem (x25 + 18446744073709551608#64))).setMem x24
      ((Model.eMul (M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551104#64))
        ((Model.eMul (M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551104#64))
          (M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4),
            M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4 + 8#64))).1 ^^^
          M.getMem (M.getMem (top + 18446744073709551088#64) + X10 <<< 4),
        (Model.eMul (M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551104#64))
          (M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4),
            M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4 + 8#64))).2 ^^^
          M.getMem (M.getMem (top + 18446744073709551088#64) + X10 <<< 4 + 8#64))).2 ^^^
        M.getMem x25)) := by
  have hlay := env.layout
  obtain ⟨-, ⟨-, hel, hown, h12, h13, h14⟩⟩ := hpre
  rw [htop] at hown
  have hlen : (regs .x12).toNat = eqLane.length := by
    have := hel.1; simp only [Layouts.E.byteSize, List.length_map] at this
    rw [h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb1 := hel.1
  simp only [Layouts.E.byteSize, List.length_map] at hb1
  have hkS := Runtime.FromIterOptW.src_keeps hown hnx (by omega) hF
  have rd : ∀ (n : Nat) (a : Word) (hn : n < eqLane.length), a.toNat = (regs .x11).toNat + 16 * n →
      M.getMem a = (Model.limbs eqLane[n]).1 ∧ ∀ a', a'.toNat = a.toNat + 8 → M.getMem a' = (Model.limbs eqLane[n]).2 :=
    fun n a hn ha => by
      have r := Runtime.FromIterOptW.elist_read hel (j := n) (by simp only [List.length_map]; omega) ha
      simp only [List.getElem_map] at r
      refine ⟨by rw [hkS a ⟨by omega, by omega⟩, r.1], fun a' ha' => ?_⟩
      rw [hkS a' ⟨by omega, by omega⟩, r.2 a' ha']
  have e4 : ∀ X : Word, X.toNat < eqLane.length →
      (regs .x11 + X <<< 4).toNat = (regs .x11).toNat + 16 * X.toNat := fun X hX => by
    rw [Runtime.WinT.elem_toNat (by omega)]; rfl
  have e8 : ∀ X : Word, X.toNat < eqLane.length →
      (regs .x11 + X <<< 4 + 8#64).toNat = (regs .x11 + X <<< 4).toNat + 8 := fun X hX => by
    rw [toNat_add_ofNat (by rw [e4 X hX]; omega)]
  have hrA := rd _ _ (by omega) (e4 X10 (by omega))
  have hrB := rd _ _ (by omega) (e4 X11 (by omega))
  have hrL := rd j (x25 + 18446744073709551608#64) (by omega) (by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
  have hv : ((Model.eMul (M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551104#64))
        ((Model.eMul (M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551104#64))
          (M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4),
            M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4 + 8#64))).1 ^^^
          M.getMem (M.getMem (top + 18446744073709551088#64) + X10 <<< 4),
        (Model.eMul (M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551104#64))
          (M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4),
            M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4 + 8#64))).2 ^^^
          M.getMem (M.getMem (top + 18446744073709551088#64) + X10 <<< 4 + 8#64))).1 ^^^
        M.getMem (x25 + 18446744073709551608#64),
      (Model.eMul (M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551104#64))
        ((Model.eMul (M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551104#64))
          (M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4),
            M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4 + 8#64))).1 ^^^
          M.getMem (M.getMem (top + 18446744073709551088#64) + X10 <<< 4),
        (Model.eMul (M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551104#64))
          (M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4),
            M.getMem (M.getMem (top + 18446744073709551088#64) + X11 <<< 4 + 8#64))).2 ^^^
          M.getMem (M.getMem (top + 18446744073709551088#64) + X10 <<< 4 + 8#64))).2 ^^^
        M.getMem x25) = Model.limbs ((laneWeights eqLane beta)[j]'(by rw [laneWeights_length]; exact hj)) := by
    rw [h88, h96, h104, h13, h14, hrA.1, hrA.2 _ (e8 X10 (by omega)), hrB.1, hrB.2 _ (e8 X11 (by omega)), hrL.1,
      hrL.2 _ (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega), weight_eq]
    simp only [laneWeights, List.getElem_map, List.getElem_range]
    rw [Runtime.FromIterEW.getD_lt (by omega), Runtime.FromIterEW.getD_lt (by omega),
      Runtime.FromIterEW.getD_lt (by omega)]
    simp only [← ha, ← hb]
  have hlw := laneWeights_length eqLane beta
  have hA2 : ArrW eqLane beta top j m2 := by
    unfold ArrW at hA ⊢
    refine hA.keep fun b hb => hk2 b (BitVec.le_def.2 ?_)
    unfold InRange at hb
    simp only [Layouts.E.byteSize, List.length_map, List.length_take] at hb
    rw [Multilinear.slot_toNat (k := 504) (by decide) (by omega) (by decide)] at hb
    rw [Multilinear.slot_toNat (k := 544) (by decide) (by omega) (by decide)]
    omega
  unfold ArrW at hA2 ⊢
  rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton, ← hv]
  have h504 := Multilinear.slot_toNat (t := top) (c := 18446744073709551112#64) (k := 504) (by decide) (by omega)
    (by decide)
  refine Runtime.FromIterEW.elist_step hA2 ?_ ?_ ?_
  all_goals simp only [List.length_map, List.length_take, Nat.min_eq_left (show j ≤ (laneWeights eqLane beta).length
    by omega)]
  · omega
  · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  · omega

/-- `TInv` with the 25 weights in the frame's array. -/
def TInvW (env : Env) (eqLane : List E) (beta : E) (m : MachineState) (top ret : Word) (regs : Reg → Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  TInv env m top ret regs R M ∧ ArrW eqLane beta top 25 M

set_option rv_sym.heap true in
/-- **The copy to `sret` and the return, with the values**, from instruction 164. -/
theorem tailW {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hn : 544 ≤ need) (hnC : 544 + needC ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {eqLane : List E} {beta : E}
    (hk : ∀ r' m', HoldsT.post env (Spec.Keccak.LaneWeights.Post eqLane beta) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) 400) (hwin : InWin env (regs .x10) 400) (hal : (regs .x10).toNat % 8 = 0)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) :
    ∀ R M, TInvW env eqLane beta m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨-, h80, -, hF, -, -⟩, hA⟩ := id hI
  replace hI := hI.1
  have hAh : True → ArrW eqLane beta top 25 M := fun _ => hA
  clear hA
  rv_introT hI
  simp only [saved] at hI_3
  rv_symT hp with [hL, (by decide : (400#64).toNat = 400)] using [hcp]
  all_goals
    have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have h112 : (top + 18446744073709551112#64).toNat = top.toNat - 504 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have := hW.top_le
    have := hW.nextAddr_ge
    have := hown.1
  · rw [h80]
    unfold InWin at hwin
    simp only [OffStack, inWindow_iff, hsp, h112, show (400#64).toNat = 400 from rfl]
    refine Or.inr ⟨by omega, by omega, by omega, by omega⟩
  · rw [h80] at hret1_17
    have hA := hAh trivial
    unfold ArrW at hA
    rw [List.take_of_length_le (by rw [laneWeights_length])] at hA
    have := hwin.lt
    exact copy_ok (by rw [List.length_map, laneWeights_length]) hA hal (by omega) (by omega) (by omega) hret1_17

-- `TryFromFnT.body`'s run (which needs 400000) and its two continuations' extra conjuncts, the weight among them.
set_option maxHeartbeats 600000 in
set_option rv_sym.heap true in
/-- **The loads, products and stores of one lane, with the values**, from instruction 98; back to the head with a
    lane fewer, or past the last the copy and the return. -/
theorem bodyW {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needC : Nat} (hn : 544 ≤ need) (hnM : 544 + needM ≤ need) (hnC : 544 + needC ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hcp : MemcpySpecT env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {eqLane : List E} {beta : E}
    (hk : ∀ r' m', HoldsT.post env (Spec.Keccak.LaneWeights.Post eqLane beta) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hpre : PreF env eqLane beta regs m) (htop : regs .x2 = top)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) 400) (hwin : InWin env (regs .x10) 400) (hal : (regs .x10).toNat % 8 = 0)
    (hsl : SliceT env (regs .x11) (regs .x12).toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {k : Nat} (ih : ∀ R M, 0 < k → LInvW env eqLane beta m top ret regs (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BInvW env eqLane beta m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨-, -, hk1, hlt, hx24, hx25, hj1, hj2, -, -, -, -, -, hF, -, -⟩, h21, hsa, hsb, h23, hA⟩ := id hI
  replace hI := hI.1
  have hAh : True → PreF env eqLane beta regs m ∧ ArrW eqLane beta top (R .x22).toNat M ∧
      (R .x10).toNat = Model.alongRust (64 * (R .x22).toNat) 4 / 64 ∧
      (R .x11).toNat = Model.alongRust (64 * (R .x22).toNat) 3 / 64 := fun _ => ⟨hpre, hA, hsa, hsb⟩
  clear hA hsa hsb hpre
  have hc1 := cur_ok hW hsl hlt hx25
  rv_introT hI
  simp only [saved] at hI_13
  rv_symT hp stop [50, 164] with [hL] using [hmul]
  · rw [hI_10]; exact (elem_ok hW hsl hj1).1.1
  · rw [hI_10]; exact (elem_ok hW hsl hj1).1.2
  · rw [hI_10]; exact (elem_ok hW hsl hj1).2.1
  · rw [hI_10]; exact (elem_ok hW hsl hj1).2.2
  · rw [hI_10]; exact (elem_ok hW hsl hj2).1.1
  · rw [hI_10]; exact (elem_ok hW hsl hj2).1.2
  · rw [hI_10]; exact (elem_ok hW hsl hj2).2.1
  · rw [hI_10]; exact (elem_ok hW hsl hj2).2.2
  · have hi1 : (R .x22 + 1#64).toNat = (R .x22).toNat + 1 := toNat_add_ofNat (by omega)
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq (by
      rw [hi1]; subst h0; simp only [BitVec.toNat_ofNat]; omega))
    clear hc
    refine ih _ _ hk0 ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?x21, ?x23, ?arr⟩
    case x21 => simp only [Tactic.rf, h21]
    case x23 => simp only [Tactic.rf, h23]
    case arr =>
      obtain ⟨hpre, hA, hsa, hsb⟩ := hAh trivial
      simp only [Tactic.rf]
      rw [hi1]
      exact lane_ok hpre htop hnx (by omega) hF hA (by omega) hlt hx25 hx24 hsa hsb hj1 hj2 hI_10 hI_11 hI_12
        fun a ha => (keep2_1 a ha).trans (keep1_1 a ha)
    all_goals try simp only [Tactic.rf]
    all_goals rv_closeT
    · exact (step_ok (by omega) hI_5 (by omega) hI_14 hret1_14 hret2_14 keep1_1 keep2_1 hI_13).2
    · exact (step_ok (by omega) hI_5 (by omega) hI_14 hret1_14 hret2_14 keep1_1 keep2_1 hI_13).1
  · refine tailW hp hL hn hnC hcp hk hstk hnx hown hwin hal hW h16 _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?arr⟩
    case arr =>
      obtain ⟨hpre, hA, hsa, hsb⟩ := hAh trivial
      have hi1 : (R .x22 + 1#64).toNat = (R .x22).toNat + 1 := toNat_add_ofNat (by omega)
      have h25 : (R .x22).toNat + 1 = 25 := by
        have := congrArg BitVec.toNat hc; rw [hi1] at this; simpa using this
      rw [← h25]
      exact lane_ok hpre htop hnx (by omega) hF hA (by omega) hlt hx25 hx24 hsa hsb hj1 hj2 hI_10 hI_11 hI_12
        fun a ha => (keep2_1 a ha).trans (keep1_1 a ha)
    all_goals try simp only [Tactic.rf]
    all_goals rv_closeT
    · exact (step_ok (by omega) hI_5 (by omega) hI_14 hret1_14 hret2_14 keep1_1 keep2_1 hI_13).2
    · exact (step_ok (by omega) hI_5 (by omega) hI_14 hret1_14 hret2_14 keep1_1 keep2_1 hI_13).1

set_option rv_sym.heap true in
/-- **`try_from_fn` for `verify_layer`'s lane weights computes them**, with its 544-byte frame beyond its callees'
    stack. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env [(L.d_c8_e5d50e4a, d_c8_e5d50e4a_words)])
    {need needM needP needC : Nat} (hnM : 544 + needM ≤ need) (hnP : 544 + needP ≤ need)
    (hnC : 544 + needC ≤ need) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hcp : MemcpySpecT env p L.memcpy.idx needC) :
    FnT env p i need := by
  intro eqLane beta
  have hw := hdata.words (List.mem_singleton_self _)
  rv_autoT hp stop [50] with [hL, hw] using [hmul, hpb, hcp]
  · exact (data0 hpre_20 hdata Nat.one_pos).1
  · exact (data0 hpre_20 hdata Nat.one_pos).2
  have hpf : PreF env eqLane beta regs m :=
    ⟨⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10⟩, ⟨hpre_11, hpre_12⟩, hpre_13, ⟨hpre_14, hpre_15⟩, hpre_16, hpre_17,
      hpre_18⟩
  have hown : env.Owned m top (regs .x10) 400 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
  refine loopW hp hL (by omega) hnP hpb hstop hpre_3 hpre_5 hpre_20 hpre_19
    (fun k ih => bodyW hp hL (by omega) hnM hnC hmul hcp hk hpf hpre_2 hpre_3 hpre_5 hown hpre_8 hpre_9 hpre_10
      hpre_20 hpre_19 ih) 24 _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?x21, ?x23, ?arr⟩
  case arr =>
    simp only [Tactic.rf]
    rw [show (0#64 : Word).toNat = 0 from rfl]
    unfold ArrW
    rw [List.take_zero, List.map_nil]
    refine ⟨?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    rw [List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact BitVec.isLt _
  case x23 => simp only [Tactic.rf]
  all_goals try simp only [Tactic.rf]
  all_goals rv_closeT
  · rw [Multilinear.slot_toNat (k := 496) (by decide) (by omega) (by decide), BitVec.toNat_ofNat]; omega
  · intro a ha
    have hat := BitVec.le_def.1 ha
    rw [Multilinear.slot_toNat (k := 104) (by decide) (by omega) (by decide)] at hat
    have hne : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 104 < k → k ≤ 544 → a ≠ top + c :=
      fun c k hc hk1 hk2 e => by rw [e, Runtime.CloneT.toNat_add_neg hc (by omega)] at hat; omega
    rw [MachineState.getMem_setMem_ne (hne _ 528 rfl (by omega) (by omega)),
      MachineState.getMem_setMem_ne (hne _ 536 rfl (by omega) (by omega)),
      MachineState.getMem_setMem_ne (hne _ 520 rfl (by omega) (by omega)),
      MachineState.getMem_setMem_ne (hne _ 512 rfl (by omega) (by omega))]
    rfl

end Rv64mc.Proof.Keccak.TryFromFnW

/-- info: 'Rv64mc.Proof.Keccak.TryFromFnW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.TryFromFnW.total
