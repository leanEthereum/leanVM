/-
  Rv64mc.Proof.Runtime.ExtendDesugaredB.Defs

  The no-abort contract of `extend_desugared` over `walk`'s `filter_map` of the column claims through
  `ColumnClaim::on_stack` (`specB`), beside `ExtendDesugaredWT.specW`, and what its proof carries.

  Its precondition adds to `PreW`: every claim `ClaimOk` (its column below the placements' count, so `on_stack`'s
  bounds check passes; on a placement whose tag has its low bit set, `variables ≤ stack_log` and the point
  `variables` long, so `stack_point`'s result is `stack_log` long and its budget at most `osMax`), the placements
  `Away` from the vector (so the loop reads them as at the entry), and `Fits` of `edBudget`. The budget does not
  compound: `osMax stack_log` per claim, plus `gSum` of a capacity bound, which covers every growth of the vector:
  `do_reserve_and_handle` from a full capacity `c` (`gaBudget = 240 c + 727`) is `gSum (c + 1) - gSum c`, the new
  capacity is above `c` and at most `2 len + 8` (`CapBound`). Its postcondition adds to `PostW`: at most one element
  per claim pushed, and `StackClaimsOk stack_log` of the whole vector if it held at the entry (`SC`): each pushed
  element is an `Eq` weight whose point `stack_point` made `stack_log` long.

  ## Main definitions

  * `nClaims`, `nOf`, `stackLog`, `ClaimOk`, `ClaimsOk`, `PlAway`, `osMax`, `gSum`, `edBudget`, `PreB`, `SC`,
    `PostB`, `specB`, `XB`

  ## Main results

  * `gSum_succ`, `gSum_mono`, `gSum_cap`, `fit_os`, `fit_ga`, `xb_ga`, `edB_lt`, `edBudget_lt`, `weightOk_move`,
    `weightOk_eq`, `sc_keep`, `sc_push`
-/

import Rv64mc.Proof.Runtime.ExtendDesugaredWT
import Rv64mc.Proof.Bus.OnStackBL
import Rv64mc.Proof.Runtime.DoReserveB
import Rv64mc.Proof.Whir.StackClaimsOkB

namespace Rv64mc.Proof.Runtime.ExtendDesugaredB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.ExtendDesugaredT (Away Out)
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (PreW PostW add_add add0)
open Rv64mc.Proof.Bus.OnStackBL (plAt)
open Rv64mc.Proof.Whir.StackClaimsOkB (StackClaimsOk WeightOk)

/-- The claims' count: the iterator's cursor to its end, `48` bytes each. -/
def nClaims (regs : Reg → Word) (m : MachineState) : Nat :=
  ((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat) / 48

/-- The layout `l`'s `stack_log`. -/
def nOf (l : Word) (m : MachineState) : Nat := (m.getMem (l + 168#64)).toNat

/-- The iterator's layout's `stack_log`. -/
def stackLog (regs : Reg → Word) (m : MachineState) : Nat := nOf (m.getMem (regs .x11 + 16#64)) m

/-- **The claim at `c` fits the layout at `l`**: its column below the placements' count; on a placement whose tag
    has its low bit set, `variables` at most `stack_log` and the claim's point `variables` long. -/
def ClaimOk (c l : Word) (m : MachineState) : Prop :=
  m.getMem (c + 24#64) < m.getMem (l + 112#64) ∧
    (m.getMem (plAt c l m) &&& 1#64 ≠ 0#64 →
      (m.getMem (plAt c l m + 8#64)).toNat ≤ nOf l m ∧
        (m.getMem (c + 16#64)).toNat = (m.getMem (plAt c l m + 8#64)).toNat)

/-- Every claim (`48 j` from the cursor) `ClaimOk` in the iterator's layout. -/
def ClaimsOk (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ j : Nat, 48 * j + 48 ≤ (m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat →
    ClaimOk (m.getMem (regs .x11) + BitVec.ofNat 64 (48 * j)) (m.getMem (regs .x11 + 16#64)) m

/-- The layout's placements (`24` bytes each) `Away` from the vector. -/
def PlAway (regs : Reg → Word) (m : MachineState) : Prop :=
  Away m (regs .x10) (m.getMem (m.getMem (regs .x11 + 16#64) + 104#64))
    (24 * (m.getMem (m.getMem (regs .x11 + 16#64) + 112#64)).toNat)

/-- One claim's `on_stack` budget at most: `stack_point`'s for a `stack_log`-long result. -/
def osMax (n : Nat) : Nat := 400 * n + 2300

/-- Every growth of the vector up to capacity `c`: `do_reserve_and_handle`'s `240 i + 727` for each `i < c`. -/
def gSum (c : Nat) : Nat := 120 * c * c + 607 * c

/-- **`extend_desugared`'s budget**: `osMax` per claim and `gSum` of the capacity bound `2 (len + claims) + 8`. -/
def edBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  nClaims regs m * osMax (stackLog regs m) + gSum (2 * ((vecLen m (regs .x10)).toNat + nClaims regs m) + 8)

/-- **The precondition with no abort**: `PreW`, the claims `ClaimsOk`, the placements `PlAway`, `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreW env regs m ∧ ClaimsOk regs m ∧ PlAway regs m ∧ Fits env edBudget regs m

/-- Every element of the vector at `a` in `M` fits an opening point of `n` variables. -/
def SC (n : Nat) (a : Word) (M : MachineState) : Prop :=
  StackClaimsOk n (vecPtr M a) (vecLen M a).toNat M

/-- **The postcondition with no abort**: `PostW`, at most one element per claim pushed, `SC` kept. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostW env regs m r' m' ∧ (vecLen m' (regs .x10)).toNat ≤ (vecLen m (regs .x10)).toNat + nClaims regs m ∧
    (SC (stackLog regs m) (regs .x10) m → SC (stackLog regs m) (regs .x10) m')

/-- **`extend_desugared` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) Out

/-- **What the loop carries**, from the entry `m` to `M`, the vector at `a`, `j` claims' `on_stack` done and at most
    `jl` elements pushed: `NEXT`'s running bound, the length, the capacity the entry's or at most `2 len + 8`, `SC`. -/
def XB (env : Env) (a : Word) (n : Nat) (m M : MachineState) (j jl : Nat) : Prop :=
  (env.next M).toNat + gSum (vecCap m a).toNat ≤ (env.next m).toNat + j * osMax n + gSum (vecCap M a).toNat ∧
    (vecLen M a).toNat ≤ (vecLen m a).toNat + jl ∧
    (vecCap M a = vecCap m a ∨ (vecCap M a).toNat ≤ 2 * (vecLen M a).toNat + 8) ∧
    (SC n a m → SC n a M)

theorem gSum_succ (c : Nat) : gSum (c + 1) = gSum c + (240 * c + 727) := by
  unfold gSum; ring

theorem gSum_mono {a b : Nat} (h : a ≤ b) : gSum a ≤ gSum b := by
  unfold gSum
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 120 h) h
  omega

/-- The capacity's `gSum` at most the entry's and the bound's. -/
theorem gSum_cap {cm cM lM L K : Nat} (hc : cM = cm ∨ cM ≤ 2 * lM + 8) (hl : lM ≤ L + K) :
    gSum cM ≤ gSum cm + gSum (2 * (L + K) + 8) := by
  rcases hc with h | h
  · subst h; omega
  · have := gSum_mono (show cM ≤ 2 * (L + K) + 8 by omega); omega

/-- **`on_stack`'s `Fits`** at a claim, `j` done before it, within `K`. -/
theorem fit_os {nM nm gm gM G K j x o H : Nat} (hA : nM + gm ≤ nm + j * x + gM) (hG : gM ≤ gm + G)
    (hj : j + 1 ≤ K) (ho : o ≤ x) (hD : nm + K * x + G ≤ H) : nM + o ≤ H := by
  have h1 : (j + 1) * x ≤ K * x := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- **`do_reserve_and_handle`'s `Fits`** from a full capacity `c`, `j` claims done, within `K`. -/
theorem fit_ga {nM nm gm c L K j x H : Nat} (hA : nM + gm ≤ nm + j * x + gSum c) (hc : c + 1 ≤ L + K)
    (hj : j ≤ K) (hD : nm + K * x + gSum (2 * (L + K) + 8) ≤ H) : nM + (240 * c + 727) ≤ H := by
  have h1 : j * x ≤ K * x := Nat.mul_le_mul_right _ hj
  have h2 := gSum_mono (show c + 1 ≤ 2 * (L + K) + 8 by omega)
  rw [gSum_succ] at h2
  linarith

/-- `NEXT`'s running bound across a growth from a full capacity `c` to `c'` above it. -/
theorem xb_ga {nM nM' nm gm c c' j x : Nat} (hA : nM + gm ≤ nm + j * x + gSum c)
    (hn : nM' ≤ nM + (240 * c + 727)) (hc : c + 1 ≤ c') : nM' + gm ≤ nm + j * x + gSum c' := by
  have h2 := gSum_mono hc
  rw [gSum_succ] at h2
  linarith

/-- **The budget at the image's shape**: at most `512` claims, a vector of at most one element at the entry,
    `stack_log ≤ 30`. -/
theorem edB_lt {K L n : Nat} (hK : K ≤ 512) (hL : L ≤ 1) (hn : n ≤ 30) :
    K * osMax n + gSum (2 * (L + K) + 8) < 2 ^ 30 := by
  have h1 : K * osMax n ≤ 512 * osMax 30 := Nat.mul_le_mul hK (by unfold osMax; omega)
  have h2 := gSum_mono (show 2 * (L + K) + 8 ≤ 1034 by omega)
  have e1 : 512 * osMax 30 = 7321600 := by unfold osMax; rfl
  have e2 : gSum 1034 = 128926358 := by unfold gSum; rfl
  rw [e1] at h1
  rw [e2] at h2
  exact Nat.lt_of_le_of_lt (Nat.add_le_add h1 h2) (by norm_num)

/-- **`edBudget` below `2^30`** at the image's shape (`edB_lt`). -/
theorem edBudget_lt {regs : Reg → Word} {m : MachineState} (hK : nClaims regs m ≤ 512)
    (hL : (vecLen m (regs .x10)).toNat ≤ 1) (hn : stackLog regs m ≤ 30) : edBudget regs m < 2 ^ 30 :=
  edB_lt hK hL hn

variable {env : Env}

/-- **A weight's fit moved** with its words. -/
theorem weightOk_move {n : Nat} {w w' : Word} {M M' : MachineState} (h : WeightOk n w M)
    (hk : ∀ c, c < 80 → c % 8 = 0 → M'.getMem (w' + BitVec.ofNat 64 c) = M.getMem (w + BitVec.ofNat 64 c)) :
    WeightOk n w' M' := by
  have k0 : M'.getMem w' = M.getMem w := by simpa only [add0] using hk 0 (by omega) (by omega)
  have k16 : M'.getMem (w' + 16#64) = M.getMem (w + 16#64) := hk 16 (by omega) (by omega)
  have k24 : M'.getMem (w' + 24#64) = M.getMem (w + 24#64) := hk 24 (by omega) (by omega)
  have k48 : M'.getMem (w' + 48#64) = M.getMem (w + 48#64) := hk 48 (by omega) (by omega)
  unfold WeightOk at h ⊢
  rw [k0, k16, k24, k48]
  exact h

/-- **An `Eq` weight** whose point is `n` long fits. -/
theorem weightOk_eq {n : Nat} {s : Word} {M : MachineState} (h0 : M.getMem s = 0x8000000000000000#64)
    (hl : (M.getMem (s + 24#64)).toNat = n) : WeightOk n s M :=
  ⟨fun _ => hl, fun h => absurd (h0.symm.trans h) (by decide), fun h _ => absurd h0 h⟩

/-- **`SC` kept** by a memory agreeing on the header and below `NEXT`. -/
theorem sc_keep {n : Nat} {a : Word} {M M' : MachineState} (hV : VecT env M a 80)
    (hh : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 24 → M'.getMem b = M.getMem b)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b) (h : SC n a M) : SC n a M' := by
  have hlt := Layout.FormReprT.vecT_lt hV
  have ep : vecPtr M' a = vecPtr M a := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have el : vecLen M' a = vecLen M a := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
    exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  intro j hj
  unfold SC at h
  rw [el] at hj
  show WeightOk n (vecPtr M' a + BitVec.ofNat 64 (80 * j)) M'
  rw [ep]
  obtain ⟨e1, e2⟩ := WalkT.elem_lt (s := 80) hV hj
  exact weightOk_move (h j hj) fun c hc _ => hk _ (by rw [add_add, toNat_add_ofNat (by omega)]; omega)

/-- **`SC` after a push**: from `SC` at `M` (after `on_stack`, its slot `s` an `Eq` weight of an `n`-long point), the
    header before the copy in `X` (pointer `q`, length `nn` of `M`, room for one more), the earlier elements' words
    of `M` in `X`, the slot's words kept, the slot's `80` bytes copied to `d = q + 80 nn` in `X2` writing nothing
    else below `NEXT` or in the frame, and the length's store. -/
theorem sc_push {n : Nat} {T a s q c nn d : Word} {M X X2 : MachineState}
    (hlim : env.stackLimit.toNat + 144 ≤ T.toNat) (ha : T.toNat ≤ a.toNat) (haw : a.toNat + 24 < 2 ^ 64)
    (hSC : SC n a M) (hS0 : M.getMem s = 0x8000000000000000#64) (hSl : (M.getMem (s + 24#64)).toNat = n)
    (hn : M.getMem (a + 16#64) = nn) (hq : X.getMem (a + 8#64) = q) (hnc : nn.toNat + 1 ≤ c.toNat)
    (hq2 : q.toNat + 80 * c.toNat ≤ (env.next X).toNat) (hnXe : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hG1 : ∀ j, j < nn.toNat → ∀ k, k < 80 → k % 8 = 0 →
      X.getMem (q + BitVec.ofNat 64 (80 * j + k)) = M.getMem (vecPtr M a + BitVec.ofNat 64 (80 * j + k)))
    (hG3 : ∀ k, k < 80 → k % 8 = 0 → X.getMem (s + BitVec.ofNat 64 k) = M.getMem (s + BitVec.ofNat 64 k))
    (hd : d = q + BitVec.ofNat 64 (80 * nn.toNat))
    (hcp : ∀ k, k < 80 → k % 8 = 0 → X2.getMem (d + BitVec.ofNat 64 k) = X.getMem (s + BitVec.ofNat 64 k))
    (hck : ∀ b : Word, (b.toNat < (env.next X).toNat ∨ T.toNat - 144 ≤ b.toNat) →
      (b.toNat < q.toNat + 80 * nn.toNat ∨ q.toNat + 80 * nn.toNat + 80 ≤ b.toNat) → X2.getMem b = X.getMem b) :
    SC n a (X2.setMem (a + 16#64) (nn + 1#64)) := by
  have hlay := env.layout
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have kF : ∀ b : Word, b.toNat < T.toNat → (X2.setMem (a + 16#64) (nn + 1#64)).getMem b = X2.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have hlF : vecLen (X2.setMem (a + 16#64) (nn + 1#64)) a = nn + 1#64 := MachineState.getMem_setMem_eq
  have hn1 : (nn + 1#64).toNat = nn.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have hpF : vecPtr (X2.setMem (a + 16#64) (nn + 1#64)) a = q := by
    rw [Runtime.VecHdrT.vecPtr_eq, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      hck _ (.inr (by omega)) (.inr (by omega)), hq]
  intro j hj
  unfold SC at hSC
  rw [hlF, hn1] at hj
  show WeightOk n (vecPtr _ a + BitVec.ofNat 64 (80 * j)) _
  rw [hpF]
  rcases Nat.lt_or_ge j nn.toNat with hjn | hjn
  · have hjM : j < (vecLen M a).toNat := by rw [Runtime.VecHdrT.vecLen_eq, hn]; exact hjn
    refine weightOk_move (hSC j hjM) fun k hk hk8 => ?_
    rw [add_add, add_add, kF _ (by rw [toNat_add_ofNat (by omega)]; omega),
      hck _ (.inl (by rw [toNat_add_ofNat (by omega)]; omega)) (.inl (by rw [toNat_add_ofNat (by omega)]; omega)),
      hG1 j hjn k (by omega) hk8]
  · have hjn' : j = nn.toNat := by omega
    subst hjn'
    have ed : d.toNat = q.toNat + 80 * nn.toNat := by rw [hd]; exact toNat_add_ofNat (by omega)
    rw [← hd]
    refine weightOk_move (weightOk_eq hS0 hSl) fun k hk hk8 => ?_
    rw [kF _ (by rw [toNat_add_ofNat (by omega)]; omega), hcp k hk hk8, hG3 k hk hk8]

end Rv64mc.Proof.Runtime.ExtendDesugaredB
