/-
  Rv64mc.Proof.Whir.EvaluateBasisT

  `verify_stacked_opening`'s closure `evaluate_basis(point)` (`lib.rs`: `dot(&scales, &weights)` with
  `weights = claims.map(|(w, _)| w.evaluate(point))`) is safe (`specT`): from its captures (`a0`: the claims' pointer
  and count, the scales' vector's address) in a window, aligned and owned, the point `OwnSlice`, each claim's weight as
  `StackWeight::evaluate` asks it (`WeightT`) and the scales a slice of the claims' count, it returns writing nothing
  outside its stack and what it allocates, or ends the run with `a0 = 2` where `alloc` (through `handle_error`),
  `StackWeight::evaluate` or `dot` does. Safety only (`Post := True`): its one caller, `verify_whir`'s closure (74),
  reads the returned `E` as a value. It has no partial contract (class C: the value would need `ring_weight`'s and
  `dot`'s functional contracts).

  The prologue, the `isize` check of `16 n`, the weights' block (`alloc`, or the dangling `8` for none), the header at
  `sp` and `reserve(n)` are `FromIterET`'s frame, whose lemmas (`saved`, `hdr`, `hdr_kept`, `hdr_frame`, `grow_stack`)
  are reused; the loop (instruction 56, `loop`: `Total.loop`, the claims left as the measure, `LInv`) calls
  `StackWeight::evaluate` through a sealed precondition (`CallPre`, from `weight_keep`: the claims are a caller's, so
  kept by the frame) and stores each result into the block (`step_mem`); `fin` (instruction 66) loads the scales'
  slice and tail-calls `dot` over two `OwnSlice` slices (`DotSliceSafeT`: the scales may be empty with a pointer no
  contract tracks).

  ## Main definitions

  * `WeightT`, `PreT`, `specT`, `FInv`, `CallPre`, `LInv`

  ## Main results

  * `weight_keep`, `callPre_of`, `callSafe`, `fin`, `step80`, `end80`, `step_mem`, `loop`, `total`
-/

import Rv64mc.Proof.Whir.StackWeightEvaluateT
import Rv64mc.Proof.Multilinear.DotSliceSafeT
import Rv64mc.Proof.Runtime.FromIterET
import Rv64mc.Gen.Tmpl.Verifier.VerifyStackedOpening.Closure1

namespace Rv64mc.Proof.Whir.EvaluateBasisT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Gen.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)

/-- A claim's weight at `w` (64 bytes) as `StackWeight::evaluate` asks it (`StackWeightEvaluateT.PreT` but the
    point): in a window, 8-byte aligned, owned, and by its first word an `Eq` weight's point `OwnSlice`, a `Ring`
    weight's vectors or a `Placed` weight's `VecT`. -/
def WeightT (env : Env) (m : MachineState) (top w : Word) : Prop :=
  InWin env w 64 ∧ w.toNat % 8 = 0 ∧ env.Owned m top w 64 ∧
    (m.getMem w = 0x8000000000000000#64 →
      OwnSlice env m top (m.getMem (w + 16#64)) (m.getMem (w + 24#64)).toNat) ∧
    (m.getMem w = 0x8000000000000001#64 → VecT env m (w + 8#64) 16 ∧ VecT env m (w + 32#64) 16) ∧
    (m.getMem w ≠ 0x8000000000000000#64 → m.getMem w ≠ 0x8000000000000001#64 →
      VecT env m w 16 ∧ VecT env m (w + 24#64) 16)

/-- The total precondition. The closure's captures at `a0` (24 bytes, in a window, 8-byte aligned, owned): the
    claims' pointer `c`, their count `n`, the address `s` of the scales' vector; the point (`a1`, `a2`) `OwnSlice`;
    each claim's weight (at `c + 80 j`, `j < n`) `WeightT`; the scales' header (24 bytes at `s`) in a window,
    8-byte aligned, owned, its length `n` and its buffer `OwnSlice` of `n` elements. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  InWin env (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x10) 24 ∧
    OwnSlice env m (regs .x2) (regs .x11) (regs .x12).toNat ∧
    (∀ j, j < (m.getMem (regs .x10 + 8#64)).toNat →
      WeightT env m (regs .x2) (m.getMem (regs .x10) + BitVec.ofNat 64 (80 * j))) ∧
    InWin env (m.getMem (regs .x10 + 16#64)) 24 ∧ (m.getMem (regs .x10 + 16#64)).toNat % 8 = 0 ∧
    env.Owned m (regs .x2) (m.getMem (regs .x10 + 16#64)) 24 ∧
    m.getMem (m.getMem (regs .x10 + 16#64) + 16#64) = m.getMem (regs .x10 + 8#64) ∧
    OwnSlice env m (regs .x2) (m.getMem (m.getMem (regs .x10 + 16#64) + 8#64)) (m.getMem (regs .x10 + 8#64)).toNat

/-- **The total contract of `verify_stacked_opening`'s `evaluate_basis`**: from `PreT` it returns, writing nothing
    outside its stack and what it allocates, or ends the run with `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (fun _ _ _ _ => True) (Stop := AbortStop)

open Rv64mc.Proof.Runtime.FromIterET (saved hdr)
open Rv64mc.Proof.Runtime.FromElemT (keep_store)

/-- The state at the call of `dot` (instruction 66): the stack pointer, the captures `e` in `s0`, the weights'
    pointer `q` and count `n` in `s6`, `s7`; the frame above `sp` the prologue's slots and the header (`c0`, `q`, `0`);
    the frame; the weights `OwnSlice` of `n` elements. -/
def FInv (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (c0 q : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551520#64 ∧ R .x8 = regs .x10 ∧ R .x22 = q ∧
    R .x23 = m.getMem (regs .x10 + 8#64) ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧
    R .x27 = regs .x27 ∧
    (∀ a, top + 18446744073709551520#64 ≤ a → M.getMem a = (hdr (saved m top ret regs) top c0 q).getMem a) ∧
    env.Frame top Tactic.F m M ∧ env.Static M ∧ M.code = m.code ∧
    OwnSlice env M top q (m.getMem (regs .x10 + 8#64)).toNat

/-- **A weight kept** across a frame from a stack top no lower: its words are a caller's. -/
theorem weight_keep {env : Env} {m M : MachineState} {top top' w : Word} (h : WeightT env m top w)
    (hF : env.Frame top Tactic.F m M) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (ht : top'.toNat ≤ top.toNat) : WeightT env M top' w := by
  obtain ⟨hw, ha, ho, he, hr, hpl⟩ := h
  have hl := ho.2
  have kp : ∀ b : Word, w.toNat ≤ b.toNat → b.toNat < w.toNat + 64 → M.getMem b = m.getMem b :=
    fun b h1 h2 => Runtime.ReserveT.getMem_owned hF ho hnx hlim ⟨h1, h2⟩ id
  have k0 := kp w (Nat.le_refl _) (by omega)
  have ko : ∀ c : Nat, c ≤ 56 → M.getMem (w + BitVec.ofNat 64 c) = m.getMem (w + BitVec.ofNat 64 c) :=
    fun c hc => kp _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have vk : ∀ c : Nat, c ≤ 40 → VecT env m (w + BitVec.ofNat 64 c) 16 → VecT env M (w + BitVec.ofNat 64 c) 16 :=
    fun c hc hv => Layout.FormReprT.vecT_keep hv hF.1 fun b h1 h2 => kp b
      (by rw [toNat_add_ofNat (by omega)] at h1; omega) (by rw [toNat_add_ofNat (by omega)] at h2; omega)
  have hz : w + BitVec.ofNat 64 0 = w := by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨hw, ha, ho.frame hF ht, fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · rw [k0] at h
    rw [ko 16 (by omega), ko 24 (by omega)]
    exact (he h).frame hF ht
  · rw [k0] at h
    exact ⟨vk 8 (by omega) (hr h).1, vk 32 (by omega) (hr h).2⟩
  · rw [k0] at h1 h2
    refine ⟨?_, vk 24 (by omega) (hpl h1 h2).2⟩
    rw [← hz]
    exact vk 0 (by omega) (by rw [hz]; exact (hpl h1 h2).1)

/-- `StackWeight::evaluate`'s precondition, sealed so that the executor leaves it whole at the call. -/
@[irreducible] def CallPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  StackWeightEvaluateT.PreT env regs m

theorem callPre_of {env : Env} {regs : Reg → Word} {m : MachineState} (h : WeightT env m (regs .x2) (regs .x10))
    (ho : OwnSlice env m (regs .x2) (regs .x11) (regs .x12).toNat) : CallPre env regs m := by
  unfold CallPre
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, ho, h4, h5, h6⟩

theorem callSafe {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : StackWeightEvaluateT.specT env p i need) :
    HoldsT env p i need (CallPre env) (fun _ _ _ _ => True) (Stop := AbortStop) := by
  unfold CallPre; exact h

-- Raised: starting the executor at instruction 66, in the template's second chunk, costs most of the budget.
set_option maxHeartbeats 1000000 in
set_option rv_sym.heap true in
/-- **From the call of `dot`** (instruction 66): the scales' slice loaded through the captures, the epilogue, and
    `dot`'s tail call over the scales and the weights. -/
theorem fin (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : needD ≤ need)
    (hdot : HoldsT env p L.dot.idx needD (Multilinear.DotSliceSafeT.PreO env) (fun _ _ _ _ => True)
      (Stop := AbortStop))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (h96 : 96 ≤ need) (hre : regs .x2 = top)
    (hpre : PreT env regs m) {c0 q : Word} :
    ∀ R M, FInv env m top ret regs c0 q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨hew, hea, heo, hpt, -, hsw, hsa, hso, hsl, hss⟩ := hpre
  obtain ⟨-, -, -, -, -, -, -, -, hK, hF, hS, hcode, hq⟩ := id hI
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  have hKeep := Runtime.SpecExtendT.keep_of_frame hF hlim
  rw [hre] at heo hso hss
  have hel := heo.2
  have k16 : M.getMem (regs .x10 + 16#64) = m.getMem (regs .x10 + 16#64) := hKeep _ (by
    rw [toNat_add_ofNat (by omega)]; rcases heo.1 with h | h <;> omega)
  have hsl' := hso.2
  have ks8 : M.getMem (m.getMem (regs .x10 + 16#64) + 8#64) = m.getMem (m.getMem (regs .x10 + 16#64) + 8#64) :=
    hKeep _ (by rw [toNat_add_ofNat (by omega)]; rcases hso.1 with h | h <;> omega)
  have ks16 : M.getMem (m.getMem (regs .x10 + 16#64) + 16#64) =
      m.getMem (m.getMem (regs .x10 + 16#64) + 16#64) :=
    hKeep _ (by rw [toNat_add_ofNat (by omega)]; rcases hso.1 with h | h <;> omega)
  have hss' := hss.frame hF (Nat.le_refl _)
  simp only [hdr, saved] at hK
  rv_introT hI
  clear hI_9 hI_13 hKeep
  rv_symT hp with [hL, k16, ks8, ks16] using [hdot]
  all_goals rw [k16, ks16]
  · exact hsl.symm
  all_goals rw [hsl]
  all_goals first | (rw [ks8]; exact hss') | exact hq

/-- The claims' cursor one claim on. -/
theorem step80 (c : Word) (j : Nat) : c + BitVec.ofNat 64 (80 * j) + 80#64 = c + BitVec.ofNat 64 (80 * (j + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The claims' end as the code computes it, `n <<< 6 + n <<< 4`, is `80 n`. -/
theorem end80 (n : Word) : n <<< 6 + n <<< 4 = BitVec.ofNat 64 (80 * n.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

/-- **One pass's memory**: `StackWeight::evaluate`'s frame below `sp`, then the result's two words stored into the
    weights' block, allocated since the entry: the frame above `sp`, the frame, the static data, the code kept. -/
theorem step_mem {env : Env} {m M m1 S : MachineState} {top x v1 v2 : Word}
    (hK : ∀ a, top + 18446744073709551520#64 ≤ a → M.getMem a = S.getMem a) (hF : env.Frame top Tactic.F m M)
    (h1 : env.Frame (top + 18446744073709551520#64) (fun _ => False) M m1)
    (k1 : ∀ a, top + 18446744073709551520#64 ≤ a → m1.getMem a = M.getMem a) (hS : env.Static m1)
    (hc : m1.code = m.code) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hlo : (env.next m).toNat + 8 ≤ x.toNat) (hhi : x.toNat + 8 ≤ (env.next M).toNat) :
    (∀ a, top + 18446744073709551520#64 ≤ a →
      ((m1.setMem (x + 18446744073709551608#64) v1).setMem x v2).getMem a = S.getMem a) ∧
    env.Frame top Tactic.F m ((m1.setMem (x + 18446744073709551608#64) v1).setMem x v2) ∧
    env.Static ((m1.setMem (x + 18446744073709551608#64) v1).setMem x v2) ∧
    ((m1.setMem (x + 18446744073709551608#64) v1).setMem x v2).code = m.code ∧
    env.next ((m1.setMem (x + 18446744073709551608#64) v1).setMem x v2) = env.next m1 := by
  have hlay := env.layout
  have s96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 :=
    Multilinear.slot_toNat (by decide) (by omega) (by decide)
  have hx8 : (x + 18446744073709551608#64).toNat = x.toNat - 8 := by
    rw [BitVec.toNat_add]; have := x.isLt; simp only [BitVec.toNat_ofNat]; omega
  have hnM := h1.1
  have hMe := hF.2.1
  have h1e := h1.2.1
  have hF1 := Tactic.frame_call hF h1 (by omega)
  have n1 : env.next (m1.setMem (x + 18446744073709551608#64) v1) = env.next m1 :=
    Multilinear.next_store_heap (by omega)
  refine ⟨keep_store (keep_store (fun a ha => (k1 a ha).trans (hK a ha)) (by omega)) (by omega),
    Multilinear.frame_store_heap (Multilinear.frame_store_heap hF1 (by omega) (by omega)) (by omega)
      (by rw [n1]; omega),
    Tactic.static_store (Tactic.static_store hS (by omega)) (by omega),
    by simp only [MachineState.code_setMem]; exact hc, by rw [Multilinear.next_store_heap (by omega), n1]⟩

/-- The loop's head (instruction 56) with `k + 1` claims left: `j = n - (k + 1)` done, the claim `c + 80 j` in
    `s3`, the store cursor `q + 16 j + 8` in `s4`, the end `c + 80 n` in `s5`; the frame above `sp` the prologue's
    slots and the header (`n`, `q`, `0`). -/
def LInv (env : Env) (m M0 : MachineState) (top ret : Word) (regs : Reg → Word) (q : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551520#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧ R .x18 = regs .x11 ∧
    R .x21 = m.getMem (regs .x10) + (m.getMem (regs .x10 + 8#64) <<< 6 + m.getMem (regs .x10 + 8#64) <<< 4) ∧
    R .x22 = q ∧ R .x23 = m.getMem (regs .x10 + 8#64) ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧
    R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    R .x19 = m.getMem (regs .x10) + BitVec.ofNat 64 (80 * ((m.getMem (regs .x10 + 8#64)).toNat - (k + 1))) ∧
    k + 1 ≤ (m.getMem (regs .x10 + 8#64)).toNat ∧
    (R .x20).toNat = q.toNat + 16 * ((m.getMem (regs .x10 + 8#64)).toNat - (k + 1)) + 8 ∧
    (∀ a, top + 18446744073709551520#64 ≤ a →
      M.getMem a = (hdr (saved m top ret regs) top (m.getMem (regs .x10 + 8#64)) q).getMem a) ∧
    env.Frame top Tactic.F m M ∧ env.Static M ∧ M.code = m.code ∧ (env.next M0).toNat ≤ (env.next M).toNat

-- Raised: one executor run through `StackWeight::evaluate`'s call and the two stores into the block.
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- **The loop**, from its head: `StackWeight::evaluate` of the next claim, its value stored into the block, then
    the head again or `fin`. -/
theorem loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE needD : Nat} (hnE : 96 + needE ≤ need) (hnD : needD ≤ need)
    (hev : HoldsT env p L.evaluate.idx needE (CallPre env) (fun _ _ _ _ => True) (Stop := AbortStop))
    (hdot : HoldsT env p L.dot.idx needD (Multilinear.DotSliceSafeT.PreO env) (fun _ _ _ _ => True)
      (Stop := AbortStop))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m M0 : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (h96 : 96 ≤ need) (hre : regs .x2 = top)
    (hpre : PreT env regs m) {q : Word}
    (hfr : env.Fresh m M0 q ((m.getMem (regs .x10 + 8#64)).toNat * 16)) (hq8 : q.toNat % 8 = 0) :
    ∀ k R M, LInv env m M0 top ret regs q k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv env m M0 top ret regs q) fun k R M hI ih => ?_
  have hlay := env.layout
  have hfr1 := hfr.1
  have hfr2 := hfr.2
  have hge := hW.next_ge
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h19, hkn, h20, hK, hF, hS, hcode, hnM⟩ := id hI
  have hpre' := hpre
  obtain ⟨-, -, -, hpt, hcl, -⟩ := hpre'
  rw [hre] at hpt hcl
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  have hnmM := hF.1
  have hMh := hF.2.1
  simp only [hdr, saved] at hK
  rv_introT hI
  clear hI_16 hI_12
  rv_symT hp stop [112, 132] with [hL] using [hev]
  all_goals
    have hsp : (top + 18446744073709551520#64).toNat = top.toNat - 96 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have hlim96 : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  · refine callPre_of ?_ ?_ <;> simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    · exact weight_keep (hcl _ (by omega)) hF hnx hlim (by rw [hsp]; omega)
    · exact hpt.frame hF (by rw [hsp]; omega)
  · obtain ⟨hK2, hF2, hS2, hc2, hn2⟩ := step_mem (x := R .x20) (v1 := r1 .x10) (v2 := r1 .x11) hI_15 hF hret1_14
      keep1_1 hret1_15 (hret1_16.trans hcode) hlim96 (by omega) (by omega)
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hc
      rw [step80, end80, show (m.getMem (regs .x10 + 8#64)).toNat - (0 + 1) + 1 =
        (m.getMem (regs .x10 + 8#64)).toNat by omega]
    clear hc
    refine ih (k - 1) _ _ (by omega)
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, hK2, hF2, hS2, hc2, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [step80, show (m.getMem (regs .x10 + 8#64)).toNat - (k + 1) + 1 =
        (m.getMem (regs .x10 + 8#64)).toNat - (k - 1 + 1) by omega]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [hn2]; have := hret1_14.1; omega
  · obtain ⟨hK2, hF2, hS2, hc2, hn2⟩ := step_mem (x := R .x20) (v1 := r1 .x10) (v2 := r1 .x11) hI_15 hF hret1_14
      keep1_1 hret1_15 (hret1_16.trans hcode) hlim96 (by omega) (by omega)
    clear hc
    refine fin env p i L hp hL hnD hdot hstop hk hstk h16 hW hnx h96 hre hpre _ _
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK2, hF2, hS2, hc2, ?_⟩
    all_goals try simp only [Tactic.rf]
    have := hret1_14.1
    have := hret1_14.2.1
    refine .inr ⟨⟨.inl (by rw [hn2]; omega), by omega⟩, .inl ⟨by omega, by omega⟩, hq8⟩

-- Raised: one executor run through `alloc`, `handle_error` and `reserve` on both of the block's paths.
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- **`verify_stacked_opening`'s `evaluate_basis` is safe**, with 96 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needH needE needD : Nat} (hnA : 96 + needA ≤ need) (hnR : 96 + needR ≤ need)
    (hnH : 96 + needH ≤ need) (hnE : 96 + needE ≤ need) (hnD : needD ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) (hev : StackWeightEvaluateT.specT env p L.evaluate.idx needE)
    (hdot : HoldsT env p L.dot.idx needD (Multilinear.DotSliceSafeT.PreO env) (fun _ _ _ _ => True)
      (Stop := AbortStop)) :
    specT env p i need := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hev' := callSafe hev
  rv_autoT hp stop [112, 132] with [hL] using [hal', hres, hhe]
  all_goals have hov := Multilinear.SelectorPoint.ovf hc_1
  all_goals try
    fail_if_success show rvIsa.Total _ _ _ _ _
    simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
      Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try
    fail_if_success show rvIsa.Total _ _ _ _ _
    rv_closeT
  all_goals
    have hP : PreT env regs m := ⟨hpre_6, hpre_7, ⟨hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
      ⟨hpre_14, hpre_15⟩, hpre_16, hpre_17⟩
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have hF0 : env.Frame top Tactic.F m (saved m top ret regs) := Runtime.FromIterET.saved_frame hlim hpre_5
    have s96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have s88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have s80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
  -- no claims: the dangling pointer, straight to `dot`
  · have hn0 : (m.getMem (regs .x10 + 8#64)).toNat = 0 := by rw [hc]; rfl
    have hK := Runtime.FromIterET.hdr_kept rfl (fun _ _ => rfl) keep1_1
      (hret1_17 (Runtime.FromIterET.hdr_spare _ _ _ _ (by simp only [BitVec.toNat_ofNat]; omega))).1
      (hret1_17 (Runtime.FromIterET.hdr_spare _ _ _ _ (by simp only [BitVec.toNat_ofNat]; omega))).2
    have r88 : m1.getMem (top + 18446744073709551528#64) = 8#64 := by
      rw [hK _ (Tactic.le_of_toNat (by omega))]; exact (Runtime.FromIterET.hdr_reads _ _ _ _).2.1
    have r80 : m1.getMem (top + 18446744073709551536#64) = 0#64 := by
      rw [hK _ (Tactic.le_of_toNat (by omega))]; exact (Runtime.FromIterET.hdr_reads _ _ _ _).2.2
    refine fin env p i L hp hL hnD hdot hstop hk hpre_3 hpre_18 hpre_19 hpre_5 (by omega) hpre_2 hP _ _
      ⟨?_, ?_, r88, ?_, ?_, ?_, ?_, ?_, hK, ?_, hret1_15, hret1_25, .inl hn0⟩
    all_goals try simp only [Tactic.rf]
    · rw [hc]; exact r80
    exact Multilinear.frame_call_own (Runtime.FromIterET.hdr_frame hlim hF0) hret1_14 (by omega)
      fun b hb => Runtime.FromIterET.grow_stack hlim rfl hb
  · exfalso
    apply hc
    apply BitVec.eq_of_toNat_eq
    have := hov.1
    rw [hc_2] at this
    simp only [BitVec.toNat_ofNat] at this ⊢
    omega
  · exfalso
    apply hc_2
    rw [hc]
    rfl
  -- a block from `alloc`: into the loop
  · have hn0 : (m.getMem (regs .x10 + 8#64)).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    have hK := Runtime.FromIterET.hdr_kept rfl keep2_1 keep3_1
      (hret3_17 (Runtime.FromIterET.hdr_spare _ _ _ _ le_rfl)).1
      (hret3_17 (Runtime.FromIterET.hdr_spare _ _ _ _ le_rfl)).2
    have r88 : m3.getMem (top + 18446744073709551528#64) = r2 .x10 := by
      rw [hK _ (Tactic.le_of_toNat (by omega))]; exact (Runtime.FromIterET.hdr_reads _ _ _ _).2.1
    have r80 : m3.getMem (top + 18446744073709551536#64) = 0#64 := by
      rw [hK _ (Tactic.le_of_toNat (by omega))]; exact (Runtime.FromIterET.hdr_reads _ _ _ _).2.2
    have hq1 := hov.1
    have hn3 := hret3_14.1
    have hm2 := hret2_14.2.1
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
      at hn3
    refine loop env p i L hp hL hnE hnD hev' hdot hstop hk hpre_3 hpre_18 hpre_19 hpre_5 (by omega) hpre_2 hP
      (M0 := m2) ⟨hret2_16, by omega⟩ hret2_17 ((m.getMem (regs .x10 + 8#64)).toNat - 1) _ _
      ⟨?_, ?_, ?_, ?_, ?_, r88, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, hK, ?_, hret3_15,
        hret3_25.trans hret2_19, hn3⟩
    all_goals try simp only [Tactic.rf]
    · rw [r80, BitVec.add_zero]
    · rw [show (m.getMem (regs .x10 + 8#64)).toNat - ((m.getMem (regs .x10 + 8#64)).toNat - 1 + 1) = 0 by omega]
      rw [show BitVec.ofNat 64 (80 * 0) = 0#64 from rfl, BitVec.add_zero]
    · rw [r80, r88, show (0#64 : Word) <<< 4 = 0#64 from rfl, BitVec.zero_add, toNat_add_ofNat (by omega)]
      omega
    · exact Multilinear.frame_call_own (Runtime.FromIterET.hdr_frame hlim (Tactic.frame_call hF0 hret2_14
        (by omega))) hret3_14 (by omega) fun b hb => Runtime.FromIterET.grow_stack hlim rfl hb

end Rv64mc.Proof.Whir.EvaluateBasisT

/-- info: 'Rv64mc.Proof.Whir.EvaluateBasisT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.EvaluateBasisT.total
