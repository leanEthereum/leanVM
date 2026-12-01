/-
  Rv64mc.Proof.Whir.VerifyWhirW.FinK3

  The final level's `evaluate_basis` in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof
  (template steps 811 to 823), the twin of `VerifyWhirB.f14_okB`: from `FinK2.Fc2F` to the glued loop's head
  (`FinDefs.GLF`, no claim evaluated) or past it (`FinDefs.Fc3F`, no glued claim).

  The closure is `StackedOpening.basisRust cs scales`, its contract one-directional (`FkEbF`: `EbW` with
  `StackedOpening.BasisPost`): `BasisOk` at the rotated point (`log_n` coordinates) makes the mirror return a value
  `w0`, which the contract then gives in `a0`, `a1`. Its precondition reads the captures (`BasisEnvAt`) at the call's
  memory: the entry's (`StackedOpening.WhirPreAl`) kept by `verify_whir`'s frame, which writes only the transcript
  and the root (apart from the captures' and the scales' headers, `CapApart`) besides the stack below `top` and
  fresh blocks (`fk_basisEnv_keep`, through `fk_claims_keep`, `fk_sw_keep`, `fk_evec_keep`). With no glued claim
  the terminal weight is `w0` and the run is `fR`'s (`fk_fP_run`).

  ## Main definitions

  * `FkEbS`, `FkEbQ`, `FkEbF`

  ## Main results

  * `fkEbF_of`, `fk_keeps_heap`, `fk_evec_keep`, `fk_sw_keep`, `fk_claims_keep`, `fk_basisEnv_keep`, `fk_fP_run`,
    `f14_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.FinK2

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Spec.Whir.StackedOpening (BasisEnvAt ClaimsAt basisRust)
open Rv64mc.Spec.Whir.RingWeight (EVecAt RingWeightAt)
open Rv64mc.Spec.Whir.StackWeight (StackWeightAt)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.VerifyWhirB (CtxB Fc2B GLB Fc3B RB FVB FdB ChB muOf LOf FOf EbW EbPreB fvb_keepK fdb_keep
  chb_keep xb_fit rb_frame sc_base)
open Rv64mc.Proof.Whir.VerifyWhirT (FinM fin_call tr_frame hdrs_keep)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-! ## `evaluate_basis`' functional form -/

/-- `evaluate_basis`' functional precondition, sealed for the executor. -/
@[irreducible] def FkEbS (env : Env) (cs : List (Model.StackWeightRust × E)) (scales point : List E)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  StackedOpening.BasisPre env cs scales point regs m

/-- `evaluate_basis`' functional postcondition, sealed for the executor. -/
@[irreducible] def FkEbQ (cs : List (Model.StackWeightRust × E)) (scales point : List E) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  StackedOpening.BasisPost cs scales point regs m r' m'

/-- **`evaluate_basis` with no abort and its values**: `EbW` with the functional partial contract. -/
def FkEbF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs scales point, HoldsT env p i need (fun regs m => EbPreB env regs m ∧ FkEbS env cs scales point regs m)
    (fun regs m r' m' => (True ∧ (env.next m').toNat ≤ (env.next m).toNat + EvaluateBasisB.ebBudget regs m) ∧
      FkEbQ cs scales point regs m r' m')

theorem fkEbF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : EbW env p i need)
    (hs : ∀ cs scales point, HoldsW env p i need
      (fun regs m => EvaluateBasisT.PreT env regs m ∧ StackedOpening.BasisPre env cs scales point regs m)
      (StackedOpening.BasisPost cs scales point)) : FkEbF env p i need := fun cs scales point =>
  fk_ofW hB (hs cs scales point) (fun _ _ h => by
      unfold EbPreB at h; unfold FkEbS at h; exact ⟨h.1, h.1.1, h.2⟩)
    fun _ _ _ _ h1 h2 => ⟨h1, by unfold FkEbQ; exact h2⟩

/-! ## The captures kept -/

/-- The bytes `[a + c, a + c + k)` of a record `[a, a + n)` below `NEXT` kept by a memory keeping the heap. -/
theorem fk_keeps_heap {env : Env} {m M : MachineState} (hH : HeapKept env m M) {a : Word} {n c k : Nat}
    (hl : a.toNat + n ≤ (env.next m).toNat) (hc : c + k ≤ n) : Keeps m M (a + BitVec.ofNat 64 c) k :=
  fun b hb => hH.2 b (by
    unfold InRange at hb; rw [toNat_add_ofNat (by have := (env.next m).isLt; omega)] at hb; omega)

/-- **An `E` vector kept** by a memory keeping its header and the heap. -/
theorem fk_evec_keep {env : Env} {m M : MachineState} {a : Word} {xs : List E} (hH : HeapKept env m M)
    (h : EVecAt env m a xs) (ha : a.toNat + Layouts.Vec.byteSize < 2 ^ 64) (hk : Keeps m M a Layouts.Vec.byteSize) :
    EVecAt env M a xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  exact ⟨ptr, cap, hv.keep ha hk fun he => keepEList hH he (by rwa [List.length_map]), hH.live hl⟩

/-- **A stack weight below `NEXT` kept** by a memory keeping the heap. -/
theorem fk_sw_keep {env : Env} {m M : MachineState} {a : Word} {w : Model.StackWeightRust} (hH : HeapKept env m M)
    (hl : a.toNat + 64 ≤ (env.next m).toNat) (h : StackWeightAt env m a w) : StackWeightAt env M a w := by
  have hb := (env.next m).isLt
  have hx : ∀ c, c ≤ 64 → (a + BitVec.ofNat 64 c).toNat = a.toNat + c := fun c hc => toNat_add_ofNat (by omega)
  have get : ∀ c, c + 8 ≤ 64 → M.getMem (a + BitVec.ofNat 64 c) = m.getMem (a + BitVec.ofNat 64 c) :=
    fun c hc => hH.2 _ (by rw [hx c (by omega)]; omega)
  have ev : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat + 24 ≤ a.toNat + 64 → ∀ xs, EVecAt env m b xs →
      EVecAt env M b xs := fun b h1 h2 xs h =>
    fk_evec_keep hH h (by simp only [Layouts.Vec.byteSize]; omega) fun y hy => hH.2 y (by
      unfold InRange at hy; simp only [Layouts.Vec.byteSize] at hy; omega)
  have hx2 : ∀ c d, c + d ≤ 64 → (a + BitVec.ofNat 64 c + BitVec.ofNat 64 d).toNat = a.toNat + c + d :=
    fun c d hcd => by rw [toNat_add_ofNat (by rw [hx c (by omega)]; omega), hx c (by omega)]
  cases w with
  | eq point =>
    obtain ⟨h1, h2⟩ := h
    simp only [Layouts.StackWeight.tagOffset, Layouts.StackWeight.Eq.f0] at h1 h2 ⊢
    exact ⟨by rw [get _ (by decide)]; exact h1, ev _ (by rw [hx 8 (by decide)]; omega)
      (by rw [hx 8 (by decide)]; omega) _ h2⟩
  | ring w =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Layouts.StackWeight.tagOffset, Layouts.StackWeight.Ring.f0, Layouts.RingWeight.point,
      Layouts.RingWeight.coefficients] at h1 h2 h3 ⊢
    exact ⟨by rw [get _ (by decide)]; exact h1, ev _ (by rw [hx2 8 0 (by decide)]; omega)
      (by rw [hx2 8 0 (by decide)]; omega) _ h2, ev _ (by rw [hx2 8 24 (by decide)]; omega)
      (by rw [hx2 8 24 (by decide)]; omega) _ h3⟩
  | placedRing pl w =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [Layouts.StackWeight.PlacedRing.f0, Layouts.StackWeight.PlacedRing.f1, Layouts.Placement.variables,
      Layouts.Placement.index, Layouts.RingWeight.point, Layouts.RingWeight.coefficients] at h1 h3 h4 h5 ⊢
    exact ⟨by rw [get _ (by decide)]; exact h1, h2, by rw [get _ (by decide)]; exact h3,
      ev _ (by rw [hx2 0 0 (by decide)]; omega) (by rw [hx2 0 0 (by decide)]; omega) _ h4,
      ev _ (by rw [hx2 0 24 (by decide)]; omega) (by rw [hx2 0 24 (by decide)]; omega) _ h5⟩

/-- **The claims kept** by a memory keeping the heap. -/
theorem fk_claims_keep {env : Env} {m M : MachineState} {a : Word} {cs : List (Model.StackWeightRust × E)}
    (hH : HeapKept env m M) (h : ClaimsAt env m a cs) : ClaimsAt env M a cs := by
  obtain ⟨hl, hc⟩ := h
  refine ⟨hH.live hl, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hc k hk
  have hle := ArrayAt.live_elem (size := Layouts.StackClaim.byteSize) hl hk
  unfold Env.Live at hle hl
  have hb := (env.next m).isLt
  simp only [Layouts.StackClaim.byteSize, Layouts.StackClaim.f0, Layouts.StackClaim.f1, Nat.add_zero]
    at h1 h2 hle hl ⊢
  have e64 : (a + BitVec.ofNat 64 (80 * k + 64)).toNat = (a + BitVec.ofNat 64 (80 * k)).toNat + 64 := by
    rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega
  refine ⟨fk_sw_keep hH (by omega) h1, h2.keep (by simp only [Layouts.E.byteSize]; omega) fun y hy => hH.2 y ?_⟩
  unfold InRange at hy; simp only [Layouts.E.byteSize] at hy; omega

/-- **The closure's captures kept** across a frame from `top` whose `out` misses the captures' and the scales'
    headers and which keeps the heap, read from a stack top `top'` at or below `top`. -/
theorem fk_basisEnv_keep {env : Env} {m M : MachineState} {top top' e : Word} {out : Word → Prop}
    {cs : List (Model.StackWeightRust × E)} {scales : List E} (h : BasisEnvAt env m top e cs scales)
    (hF : env.Frame top out m M) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hH : HeapKept env m M) (ht : top'.toNat ≤ top.toNat)
    (ho1 : ∀ b, InRange e 24 b → ¬ out b)
    (ho2 : ∀ b, InRange (m.getMem (e + BitVec.ofNat 64 StackedOpening.basisScales)) 24 b → ¬ out b) :
    BasisEnvAt env M top' e cs scales := by
  obtain ⟨hf, hc, hn, hfs, hs⟩ := h
  have hf2 : e.toNat + 24 < 2 ^ 64 := hf.2
  have he : ∀ c, c + 8 ≤ 24 → M.getMem (e + BitVec.ofNat 64 c) = m.getMem (e + BitVec.ofNat 64 c) := fun c hc' =>
    have hb : InRange e 24 (e + BitVec.ofNat 64 c) :=
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    Runtime.ReserveT.getMem_owned hF ⟨.inr hf.1, hf.2⟩ hnx hlim hb (ho1 _ hb)
  unfold BasisEnvAt
  simp only [StackedOpening.basisClaims, StackedOpening.basisCount, StackedOpening.basisScales] at hc hn hfs hs ho2 ⊢
  rw [he 0 (by decide), he 8 (by decide), he 16 (by decide)]
  refine ⟨⟨ht.trans hf.1, hf.2⟩, fk_claims_keep hH hc, hn, ⟨ht.trans hfs.1, hfs.2⟩, ?_⟩
  exact fk_evec_keep hH hs (by simp only [Layouts.Vec.byteSize]; exact hfs.2) fun b hb =>
    Runtime.ReserveT.getMem_owned hF ⟨.inr hfs.1, hfs.2⟩ hnx hlim hb (ho2 b hb)

/-- **The run past the terminal weight**: `fR`'s at the weight. -/
theorem fk_fP_run {d : LvD} {folded tail : List E} {cl w : E} {t : Model.TState}
    (h : Model.terminalWeightRust d.basis (d.config.folds.getD 0 0) d.s.glued (d.alphas ++ tail) = some w) :
    (fP d folded tail cl).run t = (fR d folded tail cl w).run t := by
  unfold fP; simp only [h]; rfl

set_option rv_sym.heap true in
/-- **`evaluate_basis` with values** (steps 811 to 823): the closure's value `w0` at the rotated point; then past
    the glued loop (`Fc3F`, the terminal weight `w0`) when `glued` is empty, else the glued loop's head with every
    claim left (`GLF`, `w = w0`). -/
theorem f14_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 704 + needB ≤ need) (heb : FkEbF env p L.closure1.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {t : Model.TState} {target : E}
    {root : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)} {scales : List E}
    (hwp : StackedOpening.WhirPreAl env t target root cs scales regs m) (hbo : BasisOk cs scales (LOf regs))
    (hlp : ∀ R X n, GLF env ret top regs m lv n G cfg (basisRust cs scales) R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1648, ret, top⟩ :: rest, R, X⟩)
    (hpast : ∀ R X, Fc3F env ret top regs m lv G cfg (basisRust cs scales) R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1698, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, Fc2F env ret top regs m fp N0 lv G cfg (basisRust cs scales) R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1622, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, hC, hO, hS, hF, hV⟩, hRB, hVF, h25, hFd, hCh, h19, hlen⟩, s, rate, rest', c, al, rs, sub,
    folded, tail, cl, hTV, hpe, hplv, hEV, hRun⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hlay := env.layout
  obtain ⟨-, k8, hsc⟩ := sc_base hB hpre hre hnx (by omega) hCB.sc
  have hfit : (env.next M).toNat + VerifyWhirB.ebN (VerifyWhirB.nOf regs m) (LOf regs) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (VerifyWhirB.ebN (VerifyWhirB.nOf regs m) (LOf regs) + VerifyWhirB.mleN (muOf regs lv)) ≤ _ at hb
    generalize VerifyWhirB.mleN (muOf regs lv) = K at hb
    generalize VerifyWhirB.ebN (VerifyWhirB.nOf regs m) (LOf regs) = S at hb ⊢
    omega
  obtain ⟨-, -, -, pQ, lQ⟩ := Runtime.SavedT.hdr_at top 18446744073709551368#64 M
  rw [show (18446744073709551368#64 : Word) + 8#64 = 18446744073709551376#64 by decide] at pQ
  rw [show (18446744073709551368#64 : Word) + 16#64 = 18446744073709551384#64 by decide] at lQ
  have hL12 : (M.getMem (top + 18446744073709551384#64)).toNat = LOf regs := by rw [← lQ]; exact hlen
  -- the closure's value at the rotated point
  have hrl : (fkRot cfg (al ++ tail)).length = LOf regs := by rw [← hEV.1]; exact hlen
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.1 (hbo _ hrl)
  -- the closure's captures at `M`
  have hx16 : M.getMem (top + 18446744073709551032#64) = regs .x16 := hF.1.w.2.2.2.2.2.2.2.2.2.2.1
  have hHm : HeapKept env m M := HeapKept.of_frame hB.1.1 hnx fun b hb => by
    rcases hb with hb | hb <;> unfold InRange at hb <;> omega
  have hBE : BasisEnvAt env M (top + 18446744073709550912#64) (regs .x16) cs scales := by
    have hbe := hwp.1.1.2.2.2.2.2.2.2
    have hc10 := hwp.1.2.2.2.1
    have hc15 := hwp.1.2.2.2.2
    rw [hre] at hbe
    unfold StackedOpening.CapApart Apart at hc10 hc15
    simp only [StackedOpening.basisBytes, Layouts.Vec.byteSize, Layouts.Transcript.byteSize,
      Layouts.Digest.byteSize] at hc10 hc15
    refine fk_basisEnv_keep hbe hB.1.1 hnx (by omega) hHm (by tn) (fun b hb ho => ?_) (fun b hb ho => ?_)
    · unfold InRange at hb; rcases ho with ho | ho <;> simp only [InRange, Layouts.Transcript.byteSize] at ho <;> omega
    · unfold InRange at hb; rcases ho with ho | ho <;> simp only [InRange, Layouts.Transcript.byteSize] at ho <;> omega
  have h16L : 16 ≤ LOf regs := (DeriveConfigW.adm hF.1.w.2.2.2.2.2.2.2.1).1
  have h0 : 0 < (vecLen M (top + 18446744073709551368#64)).toNat := by rw [hlen]; omega
  have hEbS : ∀ r : Reg → Word, r .x2 = top + 18446744073709550912#64 → r .x10 = regs .x16 →
      r .x11 = M.getMem (top + 18446744073709551376#64) → r .x12 = M.getMem (top + 18446744073709551384#64) →
      FkEbS env cs scales (fkRot cfg (al ++ tail)) r M := by
    intro r r2 r10 r11 r12
    unfold FkEbS StackedOpening.BasisPre RingWeight.ESlice
    have hlv := fk_vec_live hV h0
    rw [pQ, hlen, ← hrl] at hlv
    refine ⟨by rw [r2, r10]; exact hBE,
      ⟨by rw [r12, ← lQ]; exact fk_word_eq (by rw [List.length_map]; exact hEV.1),
      by rw [r11, ← pQ]; exact hEV.2⟩, by rw [r11]; exact hlv⟩
  have heb' := heb cs scales (fkRot cfg (al ++ tail))
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hC (And.intro hO (And.intro hV (And.intro hRB
    (And.intro hVF (And.intro h25 (And.intro hFd (And.intro hCh h19))))))))))
  have hZ := PLift.up (And.intro hTV (And.intro hpe (And.intro hplv (And.intro hEV (And.intro hRun hw0)))))
  clear hF hS hC hO hV hB hRB hVF h25 hFd hCh h19 hTV hpe hplv hEV hRun hw0 hBE hHm hwp
  rv_symT hp stop [1648, 1698] with [hL, hlim] using [heb']
  all_goals
    obtain ⟨hF, hS, hC, hO, hV, hRB, hVF, h25, hFd, hCh, h19⟩ := hX.down
    have hB := hF.1.base
    have hsp : (top + 18446744073709550912#64).toNat ≤ top.toNat := by tn
  · unfold EbPreB EvaluateBasisB.PreB
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false]
    rw [hx16]
    refine ⟨?_, ?_, ?_⟩
    · unfold EvaluateBasisT.PreT
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ :=
        VerifyWhirT.base_cap (top' := top + 18446744073709550912#64) hB hP.down hre (le_trans hn0 hnM) (by omega)
          hsp
      have hO2 := Multilinear.OwnSliceT.OwnSlice.of_bufT (top := top + 18446744073709550912#64)
        (n := (vecLen M (top + 18446744073709551368#64)).toNat) hV.2.1.2.2.1 hV.2.2 hnM
      rw [show M.getMem (rvPtrAt (top + 18446744073709551368#64)) = vecPtr M (top + 18446744073709551368#64) from
        rfl, pQ, lQ] at hO2
      exact ⟨c1, c2, c3, hO2, c4, c5, c6, c7, c8, c9⟩
    · rw [k8, hL12]; exact hsc
    · unfold Fits
      rw [VerifyWhirB.ebN_eq (by rg; rw [k8]) (by rg; exact hL12)]
      exact hfit
  · exact hEbS _ (by rg) (by rg; exact hx16) (by rg) (by rg)
  all_goals
    obtain ⟨hTV, hpe, hplv, hEV, hRun, hw0⟩ := hZ.down
    have hT := tr_frame hB hO0 (by tn) (by omega) hret1_14 fun _ h => h.elim
    obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_18 hret1_15 (fun _ h => h.elim)
      (fun a ha _ => keep1_1 a ha) hT.1 hT.2
    have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
    have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
    have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
    have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
    have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
    have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
    have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := hret1_14.1
    have k6 : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 → m1.getMem a = M.getMem a :=
      fun a h1 h2 => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    have hb1 := hret1_16
    rw [VerifyWhirB.ebN_eq (by rg; rw [hF.1.w.2.2.2.2.2.2.2.2.2.2.1, k8]) (by rg; exact hL12)] at hb1
    have R1 : RB env top regs fp N0 lv (FOf (LOf regs) lv) (VerifyWhirB.mleN (muOf regs lv)) m1 := by
      refine rb_frame hRB hF.1.g.1 hret1_14 (fun _ h => h.elim) ?_ (by omega)
        fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
      change _ ≤ _ + (VerifyWhirB.ebN (VerifyWhirB.nOf regs m) (LOf regs) + VerifyWhirB.mleN (muOf regs lv))
      generalize VerifyWhirB.mleN (muOf regs lv) = K
      generalize VerifyWhirB.ebN (VerifyWhirB.nOf regs m) (LOf regs) = S at hb1 ⊢
      omega
    have hXB := R1.2.2
    -- the values
    have hQ := hret1_17
    unfold FkEbQ StackedOpening.BasisPost at hQ
    obtain ⟨hv1, hv2⟩ := hQ w0 hw0
    have kH : HeapKept env M m1 := HeapKept.of_frame hret1_14 hnM fun _ h => h.elim
    have kT : ∀ y : Word, top.toNat ≤ y.toNat → m1.getMem y = M.getMem y := fun y hy =>
      keep1_2 y (.inr (by omega))
    obtain ⟨hRd, hFo, hl, he, hc1, hc2, hal⟩ := hTV
    have hTV1 : TailV env top regs cfg lv s rate rest' al rs folded tail cl R m1 :=
      ⟨rdF_keep hRd hF.1.aV hF.1.rV hF.1.g.1 kH (by omega)
        (fun a h1 h2 => k6 a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2)
        (fun y h1 _ => kT y (hro.trans h1)) hP.down.2.2.2.2.2.1 (k6 (top + 18446744073709551024#64) (by tn) (by tn)),
      fk_fold_keep hFo kH (fk_fold_live hFo hFd) k1184 k1192, by rw [k1000]; exact hl,
      he.keep (kH.keeps (by
        unfold Env.Live; simp only [Layouts.E.byteSize, List.length_map]; rw [← hl, hCh.1]; exact hCh.2)),
      hc1, hc2, hal⟩
    have hpe1 : EListAt m1 (R .x9) ((al ++ tail).map Model.limbs) :=
      hpe.keep (kH.keeps (by rwa [List.length_map]))
    have hplv1 : env.Live m1 (R .x9) (16 * (al ++ tail).length) := kH.live hplv
    have hRun1 := runAt_call hRun hB.2.2.1 kH kT
  · -- no glued claim: the terminal weight is the closure's value
    obtain ⟨-, -, -, -, lGM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    rw [show (18446744073709551320#64 : Word) + 16#64 = 18446744073709551336#64 by decide] at lGM
    have hgl : s.glued = [] := by
      have := (wg_get hRd.2.2.2.2.2.1).1.1
      rw [show hG top = top + 18446744073709551320#64 from rfl, lGM, hc] at this
      exact List.eq_nil_of_length_eq_zero this.symm
    have hTW : Model.terminalWeightRust (basisRust cs scales) (F0Of cfg) s.glued (al ++ tail) = some w0 := by
      have hw0' : basisRust cs scales ((al ++ tail).drop (F0Of cfg) ++ (al ++ tail).take (F0Of cfg)) = some w0 :=
        hw0
      rw [hgl]; unfold Model.terminalWeightRust; rw [hw0']; rfl
    obtain ⟨tk, hGk, hTk⟩ := hRun1
    apply hpast
    exact ⟨⟨⟨rfl, by rw [k1000]; exact hC, by rw [k1184, k1192]; exact hS, hF1⟩, fvb_keepK (by omega) hVF k6,
      h25,
      fdb_keep (by omega) hFd k6 hn1, chb_keep hCh k1000 hn1, xb_fit hXB⟩, s, rate, rest', c, al, rs, sub, folded,
      tail, cl, w0, hTV1, hTW, hv1, hv2, tk, hGk.trans (fk_fP_run hTW), hTk⟩
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    k6 a h1 h2
  obtain ⟨-, pG, lG⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inl rfl))
  obtain ⟨-, -, -, pGM, lGM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  rw [show (18446744073709551320#64 : Word) + 8#64 = 18446744073709551328#64 by decide] at pGM
  rw [show (18446744073709551320#64 : Word) + 16#64 = 18446744073709551336#64 by decide] at lGM
  have hn0' : 0 < (M.getMem (top + 18446744073709551336#64)).toNat := by
    rcases Nat.eq_zero_or_pos (M.getMem (top + 18446744073709551336#64)).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq h) hc
    · exact h
  have hz : (vecLen m1 (hG top)).toNat - (M.getMem (top + 18446744073709551336#64)).toNat = 0 := by
    rw [show hG top = top + 18446744073709551320#64 from rfl, lG, lGM, Nat.sub_self]
  apply hlp _ _ (M.getMem (top + 18446744073709551336#64)).toNat
  refine ⟨⟨⟨rfl, hn0', by rw [lG, lGM], VerifyWhirT.mul80 _, ?_, by rw [k1000]; exact hC,
    VerifyWhirT.ownSlice_mono hO hn1, by rw [k1184, k1192]; exact hS, hF1⟩, fvb_keepK (by omega) hVF k6, h25,
    fdb_keep (by omega) hFd k6 hn1, chb_keep hCh k1000 hn1, h19, VerifyWhirB.xb_gok hXB,
    by rw [lG, lGM, Nat.sub_self]; exact VerifyWhirB.gbud_of_xb hXB⟩, s, rate, rest', c, al, rs, sub, folded, tail,
    cl, w0, w0, hTV1, hpe1, hplv1, hw0, by rw [hz, List.take_zero]; rfl, hv1, hv2, hRun1⟩
  rw [lG, lGM, Nat.sub_self, Nat.mul_zero, pG, pGM]
  exact (BitVec.add_zero (M.getMem (top + 18446744073709551328#64))).symm

end Rv64mc.Proof.Whir.VerifyWhirW
