/-
  Rv64mc.Proof.Runtime.ExtendDesugaredF.Defs

  `Vec<(StackWeight, E)>::extend_desugared`'s functional contract over `walk`'s `filter_map` of the column claims
  through `ColumnClaim::on_stack` (`FnT`, windowed `specW`), beside `ExtendDesugaredWT.specW`: from the claims `cs`
  (`ArrayAt` of `ColumnClaimAt` from the cursor) and the layout `l` (its placements and `stack_log`) as the iterator
  holds them (`Fun`), it returns with `PostW` and the values (`PostV`): the length grown by the pushed elements, the
  entry's elements' words in place in the buffer, and after them `cs.filterMap (Model.onStackRust l)` (`ClaimsAt`).

  The loop carries `VInv`: the same with the elements the first `j` claims push (`pushed`), each `ElF` (an `Eq`
  weight, its point's buffer apart from the vector's buffer, so that the copies into the buffer and its growth keep
  it). `vinv_keep` carries it across `on_stack`, `slot_of` makes `on_stack`'s result at its slot `SlotF`,
  `vinv_none` and `exv_push` (with `ExtendDesugaredWT.ex_push`) carry it across the push, `postV_of` gives the
  postcondition. `on_stack`'s values at its call (`preS_at`) are `Fun`'s, kept along the loop (`keeps_of`,
  `cca_keep`, `pla_keep`).

  ## Main definitions

  * `pushed`, `PtNe`, `Fun`, `PreF`, `PostV`, `PostF`, `FnT`, `specW`, `ApartB`, `ElF`, `VInv`, `SlotF`

  ## Main results

  * `ofT`, `pushed_succ`, `elF_move`, `vinv_init`, `vinv_keep`, `vinv_push`, `slot_of`, `postV_of`,
    `claimsAt_append`, `ptNe_of`, `exv_push`, `vinv_none`, `slot_some`, `away_out`, `keeps_of`, `cca_keep`,
    `pla_keep`, `preS_at`
-/

import Rv64mc.Proof.Runtime.ExtendDesugaredB.Defs
import Rv64mc.Proof.Bus.OnStackF
import Rv64mc.Spec.Whir.StackedOpening

namespace Rv64mc.Proof.Runtime.ExtendDesugaredF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.ExtendDesugaredT (Away Out)
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (PreW PostW add_add add0)
open Rv64mc.Spec.Whir.StackedOpening (ClaimsAt)
open Rv64mc.Spec.Whir.StackWeight (StackWeightAt)
open Rv64mc.Spec.Transcript (ArrayAt)
open LeanVM.Protocol.Verifier (ColumnClaim)

/-! ## The contract -/

/-- **The elements the first `j` claims push.** -/
def pushed (l : Model.LayoutRust) (cs : List ColumnClaim) (j : Nat) : List (Model.StackWeightRust × E) :=
  (cs.take j).filterMap (Model.onStackRust l)

/-- Every claim's stacked point nonempty (so `on_stack`'s point is a fresh buffer). -/
def PtNe (l : Model.LayoutRust) (cs : List ColumnClaim) : Prop :=
  ∀ c ∈ cs, ∀ w v, Model.onStackRust l c = some (w, v) → w ≠ .eq []

/-- **The values the loop reads**, sealed: the claims `cs` from the cursor (`48` bytes each, up to the end), their
    points' buffers `Away` from the vector; the layout's placements `l.placements`, `Away` from the vector
    (`PlAway`), and its `stack_log`, every placement's `variables` at most it (`Bound`); every stacked point
    nonempty (`PtNe`); the vector nonempty. -/
@[irreducible] def Fun (env : Env) (l : Model.LayoutRust) (cs : List ColumnClaim) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  (m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat = 48 * cs.length ∧
    ArrayAt Layouts.ColumnClaim.byteSize (Spec.Bus.ColumnClaimAt env) m (m.getMem (regs .x11)) cs ∧
    (∀ k (h : k < cs.length), Away m (regs .x10)
      (vecPtr m (m.getMem (regs .x11) + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * k) +
        BitVec.ofNat 64 Layouts.ColumnClaim.point)) (Layouts.E.byteSize * cs[k].point.length)) ∧
    Spec.Bus.OnStack.PlacementsAt env m (m.getMem (regs .x11 + 16#64)) l.placements ∧
    m.getMem (m.getMem (regs .x11 + 16#64) + BitVec.ofNat 64 Layouts.Layout.stack_log) =
      BitVec.ofNat 64 l.stackLog ∧ l.stackLog < 2 ^ 64 ∧ Bus.OnStackW.Bound l ∧ ExtendDesugaredB.PlAway regs m ∧
    PtNe l cs ∧ (vecLen m (regs .x10)).toNat ≠ 0

theorem fun_iff {env : Env} {l : Model.LayoutRust} {cs : List ColumnClaim} {regs : Reg → Word} {m : MachineState} :
    Fun env l cs regs m ↔
      (m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat = 48 * cs.length ∧
      ArrayAt Layouts.ColumnClaim.byteSize (Spec.Bus.ColumnClaimAt env) m (m.getMem (regs .x11)) cs ∧
      (∀ k (h : k < cs.length), Away m (regs .x10)
        (vecPtr m (m.getMem (regs .x11) + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * k) +
          BitVec.ofNat 64 Layouts.ColumnClaim.point)) (Layouts.E.byteSize * cs[k].point.length)) ∧
      Spec.Bus.OnStack.PlacementsAt env m (m.getMem (regs .x11 + 16#64)) l.placements ∧
      m.getMem (m.getMem (regs .x11 + 16#64) + BitVec.ofNat 64 Layouts.Layout.stack_log) =
        BitVec.ofNat 64 l.stackLog ∧ l.stackLog < 2 ^ 64 ∧ Bus.OnStackW.Bound l ∧ ExtendDesugaredB.PlAway regs m ∧
      PtNe l cs ∧ (vecLen m (regs .x10)).toNat ≠ 0 := by
  unfold Fun; rfl

/-- **The functional precondition**: `PreW` and `Fun`. -/
def PreF (env : Env) (l : Model.LayoutRust) (cs : List ColumnClaim) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  PreW env regs m ∧ Fun env l cs regs m

/-- **The values at the return**: the length grown by `cs.filterMap (Model.onStackRust l)`, the entry's elements'
    words in place in the buffer, and the pushed elements after them. -/
def PostV (env : Env) (l : Model.LayoutRust) (cs : List ColumnClaim) (regs : Reg → Word) (m : MachineState)
    (m' : MachineState) : Prop :=
  (vecLen m' (regs .x10)).toNat = (vecLen m (regs .x10)).toNat + (cs.filterMap (Model.onStackRust l)).length ∧
    (∀ k, k < 80 * (vecLen m (regs .x10)).toNat → k % 8 = 0 →
      m'.getMem (vecPtr m' (regs .x10) + BitVec.ofNat 64 k) = m.getMem (vecPtr m (regs .x10) + BitVec.ofNat 64 k)) ∧
    ClaimsAt env m' (vecPtr m' (regs .x10) + BitVec.ofNat 64 (80 * (vecLen m (regs .x10)).toNat))
      (cs.filterMap (Model.onStackRust l))

/-- **The functional postcondition**: `PostW` and `PostV`. -/
def PostF (env : Env) (l : Model.LayoutRust) (cs : List ColumnClaim) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostW env regs m r' m' ∧ PostV env l cs regs m m'

/-- **`extend_desugared`'s functional total contract**, for every layout and claims. -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l cs, HoldsT env p i need (PreF env l cs) (PostF env l cs) Out AbortStop

/-- **Its windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l cs, HoldsW env p i need (PreF env l cs) (PostF env l cs) Out

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun l cs => (h l cs).holds_abort_code

/-! ## The Model -/

/-- One more claim's element. -/
theorem pushed_succ (l : Model.LayoutRust) (cs : List ColumnClaim) {j : Nat} (hj : j < cs.length) :
    pushed l cs (j + 1) = pushed l cs j ++ (Model.onStackRust l (cs.getD j default)).toList := by
  unfold pushed
  rw [List.take_add_one, List.filterMap_append, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]
  cases h : Model.onStackRust l cs[j] <;> simp [h]

/-! ## The pushed elements -/

variable {env : Env}

/-- The `n` bytes from `ptr` apart from a vector's buffer (`q`, capacity `c`, `80`-byte elements), or it empty. -/
def ApartB (ptr : Word) (n : Nat) (q : Word) (c : Nat) : Prop :=
  ptr.toNat + n ≤ q.toNat ∨ q.toNat + 80 * c ≤ ptr.toNat ∨ c = 0

/-- **An element `x` at `d`**: an `Eq` weight (tag, its point's `Vec<E>` at `d + 8` live) and its value (`d + 64`);
    the point's buffer apart from the vector's buffer (`q`, capacity `c`). -/
def ElF (env : Env) (M : MachineState) (q : Word) (c : Nat) (d : Word) (x : Model.StackWeightRust × E) : Prop :=
  ∃ pt ptr cap, x.1 = .eq pt ∧ M.getMem d = 0x8000000000000000#64 ∧
    VecAt EListAt M (d + 8#64) ptr cap (pt.map Model.limbs) ∧ env.Live M ptr (16 * pt.length) ∧
    EAt M (d + 64#64) (Model.limbs x.2) ∧ ApartB ptr (16 * pt.length) q c

/-- **An element moved or kept**: its words at `d'` in `X` those at `d` in `M`, its point's buffer kept where it lies
    below `NEXT` apart from the old buffer, and apart from the new one. -/
theorem elF_move {M X : MachineState} {q q' d d' : Word} {c c' : Nat} {x : Model.StackWeightRust × E}
    (h : ElF env M q c d x)
    (hw : ∀ k, k < 80 → k % 8 = 0 → X.getMem (d' + BitVec.ofNat 64 k) = M.getMem (d + BitVec.ofNat 64 k))
    (hk : ∀ ptr n, ptr.toNat + n ≤ (env.next M).toNat → ApartB ptr n q c → Keeps M X ptr n)
    (hap : ∀ ptr n, ptr.toNat + n ≤ (env.next M).toNat → ApartB ptr n q c → ApartB ptr n q' c')
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : ElF env X q' c' d' x := by
  obtain ⟨pt, ptr, cap, hx, h0, hv, hl, he, ha⟩ := h
  have hl' := hl
  unfold Env.Live at hl'
  have w : ∀ k, k < 80 → k % 8 = 0 → X.getMem (d' + BitVec.ofNat 64 k) = M.getMem (d + BitVec.ofNat 64 k) := hw
  have e0 := w 0 (by omega) (by omega)
  rw [add0, add0] at e0
  refine ⟨pt, ptr, cap, hx, by rw [e0]; exact h0, ?_, ?_, ?_, hap ptr _ hl' ha⟩
  · have hv' : VecAt EListAt M (d + 8#64) ptr cap (pt.map Model.limbs) := hv
    have w8 : ∀ o, o + 16 ≤ 80 → o % 8 = 0 → X.getMem (d' + 8#64 + BitVec.ofNat 64 o) =
        M.getMem (d + 8#64 + BitVec.ofNat 64 o) := fun o h1 h2 => by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, add_add, add_add]; exact w _ (by omega) (by omega)
    have p1 := hv'.ptr_eq
    have p2 := hv'.cap_eq
    have p3 := hv'.len_eq
    unfold vecPtr at p1
    unfold vecCap at p2
    unfold vecLen at p3
    refine ⟨?_, ?_, ?_, hv'.len_le, hv'.cap_lt, ?_⟩
    · unfold vecPtr; rw [w8 _ (by decide) (by decide)]; exact p1
    · unfold vecCap; rw [w8 _ (by decide) (by decide)]; exact p2
    · unfold vecLen; rw [w8 _ (by decide) (by decide)]; exact p3
    · exact hv'.elems.keep (by rw [List.length_map]; exact hk ptr _ hl' ha)
  · unfold Env.Live at hl ⊢; omega
  · have w64 : ∀ o, o + 72 ≤ 80 → o % 8 = 0 → X.getMem (d' + 64#64 + BitVec.ofNat 64 o) =
        M.getMem (d + 64#64 + BitVec.ofNat 64 o) := fun o h1 h2 => by
      rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, add_add, add_add]; exact w _ (by omega) (by omega)
    simp only [EAt, Layouts.E.c0, Layouts.E.c1] at he ⊢
    exact ⟨(w64 0 (by decide) (by decide)).trans he.1, (w64 8 (by decide) (by decide)).trans he.2⟩

/-- **What the loop carries of the values**, from the entry `m` to `M`, the vector at `a`, `P` pushed: the length,
    the entry's elements' words in place, each pushed element `ElF` after them. -/
def VInv (env : Env) (m : MachineState) (a : Word) (P : List (Model.StackWeightRust × E)) (M : MachineState) : Prop :=
  (vecLen M a).toNat = (vecLen m a).toNat + P.length ∧
    (∀ k, k < 80 * (vecLen m a).toNat → k % 8 = 0 →
      M.getMem (vecPtr M a + BitVec.ofNat 64 k) = m.getMem (vecPtr m a + BitVec.ofNat 64 k)) ∧
    ∀ j (h : j < P.length), ElF env M (vecPtr M a) (vecCap M a).toNat
      (vecPtr M a + BitVec.ofNat 64 (80 * ((vecLen m a).toNat + j))) P[j]

/-- The vector's live elements, as numbers. -/
theorem buf_live {M : MachineState} {a : Word} (hV : VecT env M a 80) (h : (vecLen M a).toNat ≠ 0) :
    (vecPtr M a).toNat + 80 * (vecLen M a).toNat ≤ (env.next M).toNat :=
  ExtendDesugaredWT.pre_live hV h

/-- **`VInv` at the loop's first head**: the header and the heap as at the entry. -/
theorem vinv_init {m M : MachineState} {a : Word} (hV : VecT env m a 80) (hp : vecPtr M a = vecPtr m a)
    (hl : vecLen M a = vecLen m a) (hk : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b) :
    VInv env m a [] M := by
  refine ⟨by rw [hl]; rfl, fun k hk1 hk8 => ?_, fun j h => absurd h (by simp)⟩
  have hn : (vecLen m a).toNat ≠ 0 := by omega
  have := buf_live hV hn
  rw [hp]
  exact hk _ (by rw [toNat_add_ofNat (by have := (env.next m).isLt; omega)]; omega)

/-- **`VInv` kept** by a call keeping the header and the heap below `NEXT` (`on_stack`). -/
theorem vinv_keep {m M M1 : MachineState} {a : Word} {P : List (Model.StackWeightRust × E)}
    (hI : VInv env m a P M) (hV : VecT env M a 80)
    (hh : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 24 → M1.getMem b = M.getMem b)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → M1.getMem b = M.getMem b)
    (hn : (env.next M).toNat ≤ (env.next M1).toNat) : VInv env m a P M1 := by
  have hlt := Layout.FormReprT.vecT_lt hV
  have ep : vecPtr M1 a = vecPtr M a := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have el : vecLen M1 a = vecLen M a := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
    exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have ec : vecCap M1 a = vecCap M a := by
    rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq]; exact hh _ (Nat.le_refl _) (by omega)
  obtain ⟨hl0, hp0, he0⟩ := hI
  have hnx := (env.next M).isLt
  refine ⟨by rw [el]; exact hl0, fun k hk1 hk8 => ?_, fun j hj => ?_⟩
  · have := buf_live hV (by omega)
    rw [ep, hk _ (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact hp0 k hk1 hk8
  · have := buf_live hV (by omega)
    rw [ep, ec]
    refine elF_move (he0 j hj) (fun k hk1 _ => hk _ ?_) (fun ptr n h1 _ b hb => hk b (by unfold InRange at hb; omega))
      (fun _ _ _ h => h) hn
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    have : 80 * ((vecLen m a).toNat + j) + 80 ≤ 80 * (vecLen M a).toNat := by omega
    omega

/-- `n` as `80 (n / 80) + n % 80`. -/
theorem div_mod80 (k : Nat) : 80 * (k / 80) + k % 80 = k := Nat.div_add_mod k 80

/-- **`VInv` after a push**: from `VInv` at `M` (after `on_stack`, its slot `s` an `ElF` element `x`), the header
    before the copy in `X` (pointer `q`, capacity `c`, length `n` of `M`, room for one more), the earlier elements'
    words of `M` in `X` and the heap below `M`'s `NEXT` kept (`X = M`, or `do_reserve_and_handle`'s move), the
    slot's words kept, the slot's `80` bytes copied to `d = q + 80 n` in `X2` writing nothing else below `NEXT` or
    in the frame, and the length's store. -/
theorem vinv_push {T a s q c n d : Word} {m M X X2 : MachineState} {P : List (Model.StackWeightRust × E)}
    {x : Model.StackWeightRust × E}
    (hlim : env.stackLimit.toNat + 144 ≤ T.toNat) (ha : T.toNat ≤ a.toNat) (haw : a.toNat + 24 < 2 ^ 64)
    (hVM : VecT env M a 80) (hI : VInv env m a P M) (hS : ElF env M (vecPtr M a) (vecCap M a).toNat s x)
    (hs1 : s.toNat + 136 = T.toNat)
    (hn : M.getMem (a + 16#64) = n) (hq : X.getMem (a + 8#64) = q) (hcw : X.getMem a = c)
    (hnc : n.toNat + 1 ≤ c.toNat) (hq2 : q.toNat + 80 * c.toNat ≤ (env.next X).toNat)
    (hnMX : (env.next M).toNat ≤ (env.next X).toNat)
    (hbuf : (q = vecPtr M a ∧ c = vecCap M a) ∨ (env.next M).toNat ≤ q.toNat)
    (hG1 : ∀ j, j < n.toNat → ∀ k, k < 80 → k % 8 = 0 →
      X.getMem (q + BitVec.ofNat 64 (80 * j + k)) = M.getMem (vecPtr M a + BitVec.ofNat 64 (80 * j + k)))
    (hGK : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hG3 : ∀ k, k < 80 → k % 8 = 0 → X.getMem (s + BitVec.ofNat 64 k) = M.getMem (s + BitVec.ofNat 64 k))
    (hd : d = q + BitVec.ofNat 64 (80 * n.toNat))
    (hcp : ∀ k, k < 80 → k % 8 = 0 → X2.getMem (d + BitVec.ofNat 64 k) = X.getMem (s + BitVec.ofNat 64 k))
    (hck : ∀ b : Word, (b.toNat < (env.next X).toNat ∨ T.toNat - 144 ≤ b.toNat) →
      (b.toNat < q.toNat + 80 * n.toNat ∨ q.toNat + 80 * n.toNat + 80 ≤ b.toNat) → X2.getMem b = X.getMem b)
    (hnX2 : (env.next X).toNat ≤ (env.next X2).toNat) (hnX2e : (env.next X2).toNat ≤ env.heapEnd.toNat) :
    VInv env m a (P ++ [x]) (X2.setMem (a + 16#64) (n + 1#64)) := by
  have hlay := env.layout
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have ed : d.toNat = q.toNat + 80 * n.toNat := by rw [hd]; exact toNat_add_ofNat (by omega)
  have hnF : env.next (X2.setMem (a + 16#64) (n + 1#64)) = env.next X2 :=
    Tactic.next_setMem (Tactic.next_ne_of_stack (by omega))
  have kF : ∀ b : Word, b.toNat < T.toNat → (X2.setMem (a + 16#64) (n + 1#64)).getMem b = X2.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have hlF : vecLen (X2.setMem (a + 16#64) (n + 1#64)) a = n + 1#64 := MachineState.getMem_setMem_eq
  have hn1 : (n + 1#64).toNat = n.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have hpF : vecPtr (X2.setMem (a + 16#64) (n + 1#64)) a = q := by
    rw [Runtime.VecHdrT.vecPtr_eq, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      hck _ (.inr (by omega)) (.inr (by omega)), hq]
  have hcF : vecCap (X2.setMem (a + 16#64) (n + 1#64)) a = c := by
    rw [Runtime.VecHdrT.vecCap_eq, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      hck _ (.inr (by omega)) (.inr (by omega)), hcw]
  obtain ⟨hl0, hp0, he0⟩ := hI
  have hnM : (vecLen M a).toNat = n.toNat := by rw [Runtime.VecHdrT.vecLen_eq, hn]
  have hcM := hVM.2.2
  have hnx := (env.next X).isLt
  -- a word of the heap below `M`'s `NEXT`, apart from the copy, is kept
  have hK : ∀ b : Word, b.toNat < (env.next M).toNat →
      (b.toNat < q.toNat + 80 * n.toNat ∨ q.toNat + 80 * n.toNat + 80 ≤ b.toNat) →
      (X2.setMem (a + 16#64) (n + 1#64)).getMem b = M.getMem b := fun b h1 h2 => by
    rw [kF b (by omega), hck b (.inl (by omega)) h2, hGK b h1]
  -- a point below `M`'s `NEXT` apart from `M`'s buffer: kept, and apart from the new one
  have hpt : ∀ ptr nn, ptr.toNat + nn ≤ (env.next M).toNat → ApartB ptr nn (vecPtr M a) (vecCap M a).toNat →
      Keeps M (X2.setMem (a + 16#64) (n + 1#64)) ptr nn ∧ ApartB ptr nn q c.toNat := fun ptr nn h1 h2 => by
    rcases hbuf with ⟨rfl, rfl⟩ | hb
    · refine ⟨fun b hb => hK b (by unfold InRange at hb; omega) ?_, h2⟩
      unfold InRange at hb
      rcases h2 with h | h | h
      · exact .inl (by omega)
      · exact .inr (by omega)
      · omega
    · exact ⟨fun b hb => hK b (by unfold InRange at hb; omega) (.inl (by unfold InRange at hb; omega)),
        .inl (by omega)⟩
  have hnF' : (env.next M).toNat ≤ (env.next (X2.setMem (a + 16#64) (n + 1#64))).toNat := by rw [hnF]; omega
  refine ⟨by rw [hlF, hn1, List.length_append, List.length_singleton]; omega, fun k hk1 hk8 => ?_,
    fun j hj => ?_⟩
  · rw [hpF, kF _ (by rw [toNat_add_ofNat (by omega)]; omega),
      hck _ (.inl (by rw [toNat_add_ofNat (by omega)]; omega)) (.inl (by rw [toNat_add_ofNat (by omega)]; omega)),
      ← div_mod80 k, hG1 _ (by omega) _ (Nat.mod_lt _ (by omega)) (by omega), div_mod80 k]
    exact hp0 k hk1 hk8
  · rw [hpF, hcF]
    rw [List.length_append, List.length_singleton] at hj
    have hxk : ∀ o, o + 80 ≤ 80 * c.toNat → (q + BitVec.ofNat 64 o).toNat = q.toNat + o := fun o ho =>
      toNat_add_ofNat (by omega)
    rcases Nat.lt_or_ge j P.length with hjP | hjP
    · rw [List.getElem_append_left hjP]
      refine elF_move (he0 j hjP) (fun k hk1 hk8 => ?_) (fun ptr nn h1 h2 => (hpt ptr nn h1 h2).1)
        (fun ptr nn h1 h2 => (hpt ptr nn h1 h2).2) hnF'
      have hj' : (vecLen m a).toNat + j < n.toNat := by omega
      rw [add_add, add_add, kF _ (by rw [hxk _ (by omega)]; omega),
        hck _ (.inl (by rw [hxk _ (by omega)]; omega)) (.inl (by rw [hxk _ (by omega)]; omega)),
        hG1 _ hj' k hk1 hk8]
    · have hjx : j = P.length := by omega
      subst hjx
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      have hdd : q + BitVec.ofNat 64 (80 * ((vecLen m a).toNat + P.length)) = d := by
        rw [hd]; congr 2; omega
      rw [hdd]
      refine elF_move hS (fun k hk1 hk8 => ?_) (fun ptr nn h1 h2 => (hpt ptr nn h1 h2).1)
        (fun ptr nn h1 h2 => (hpt ptr nn h1 h2).2) hnF'
      have edk : (d + BitVec.ofNat 64 k).toNat = d.toNat + k := toNat_add_ofNat (by omega)
      rw [kF _ (by rw [edk]; omega), hcp k hk1 hk8, hG3 k hk1 hk8]

/-- **`on_stack`'s result at the slot `s`**: `None`'s tag, or an element `ElF` against the vector at `a`. -/
def SlotF (env : Env) (M : MachineState) (a s : Word) : Option (Model.StackWeightRust × E) → Prop
  | none => M.getMem s = 0xffffffffffffffff#64
  | some x => ElF env M (vecPtr M a) (vecCap M a).toNat s x

/-- The vector's buffer at capacity, as numbers. -/
theorem cap_live {M : MachineState} {a : Word} (hV : VecT env M a 80) :
    (vecCap M a).toNat = 0 ∨ (vecPtr M a).toNat + 80 * (vecCap M a).toNat ≤ (env.next M).toNat := by
  have hB := hV.2.1.2.2.1
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
    ← Runtime.VecHdrT.vecPtr_eq] at hB
  rcases hB with h | ⟨-, hL, -⟩
  · exact .inl h
  · unfold Env.Live at hL; exact .inr (by omega)

/-- **`on_stack`'s answer at its slot is `SlotF`**: a nonempty point is fresh, so apart from the vector's buffer,
    which `on_stack` keeps. -/
theorem slot_of {M M1 : MachineState} {a s : Word} {o : Option (Model.StackWeightRust × E)}
    (hpost : Spec.Bus.OptStackClaimAt env M M1 s o) (hne : ∀ w v, o = some (w, v) → w ≠ .eq [])
    (hV : VecT env M a 80) (hep : vecPtr M1 a = vecPtr M a) (hec : vecCap M1 a = vecCap M a) :
    SlotF env M1 a s o := by
  match o, hpost with
  | none, h =>
    simp only [Spec.Bus.OptStackClaimAt, Layouts.OptionStackClaim.tagOffset, Layouts.OptionStackClaim.None.tag]
      at h
    rw [add0] at h
    exact h
  | some (.eq pt, v), ⟨h0, ⟨ptr, cap, hv, hf⟩, he⟩ =>
    simp only [Layouts.StackClaim.f0, Layouts.StackWeight.tagOffset, Layouts.StackWeight.Eq.tag,
      Layouts.StackWeight.Eq.f0, Layouts.StackClaim.f1, Nat.add_zero, Nat.zero_add] at h0 hv he
    rw [add0] at h0
    have hpt : pt ≠ [] := fun h => hne _ _ rfl (by rw [h])
    have hlen : 0 < pt.length := List.length_pos_of_ne_nil hpt
    have hle := hv.len_le
    rw [List.length_map] at hle
    rcases hf with h | ⟨f1, f2⟩
    · omega
    refine ⟨pt, ptr, cap, rfl, h0, hv, ?_, he, ?_⟩
    · unfold Env.Live; simp only [Layouts.E.byteSize] at f2; omega
    · rw [hep, hec]
      rcases cap_live hV with h | h
      · exact .inr (.inr h)
      · exact .inr (.inl (by omega))
  | some (.ring _, _), h => exact absurd h id
  | some (.placedRing _ _, _), h => exact absurd h id

/-- **The values at the return** from `VInv` of all the claims' elements. -/
theorem postV_of {l : Model.LayoutRust} {cs : List ColumnClaim} {regs : Reg → Word} {m M : MachineState}
    (hI : VInv env m (regs .x10) (cs.filterMap (Model.onStackRust l)) M) (hV : VecT env M (regs .x10) 80)
    (h0 : (vecLen m (regs .x10)).toNat ≠ 0) : PostV env l cs regs m M := by
  obtain ⟨hl0, hp0, he0⟩ := hI
  refine ⟨hl0, hp0, ?_, fun k hk => ?_⟩
  · have := buf_live hV (by omega)
    unfold Env.Live
    rw [toNat_add_ofNat (by have := (env.next M).isLt; omega)]
    simp only [Layouts.StackClaim.byteSize]
    omega
  · have := buf_live hV (by omega)
    have hnx := (env.next M).isLt
    obtain ⟨pt, ptr, cap, hx, ht, hv, hlv, he, -⟩ := he0 k hk
    have ea : ∀ o, o ≤ 80 → vecPtr M (regs .x10) + BitVec.ofNat 64 (80 * (vecLen m (regs .x10)).toNat) +
        BitVec.ofNat 64 (Layouts.StackClaim.byteSize * k + o) =
        vecPtr M (regs .x10) + BitVec.ofNat 64 (80 * ((vecLen m (regs .x10)).toNat + k)) + BitVec.ofNat 64 o :=
      fun o ho => by
        rw [add_add, add_add]; congr 2; simp only [Layouts.StackClaim.byteSize]; ring
    simp only [Layouts.StackClaim.f0, Layouts.StackClaim.f1]
    rw [ea 0 (by omega), ea 64 (by omega), add0, hx]
    refine ⟨⟨by rw [add0]; exact ht, ptr, cap, hv, by simpa only [Layouts.E.byteSize] using hlv⟩, he⟩

/-- **Two runs of claims make one**, the second after the first. -/
theorem claimsAt_append {M : MachineState} {a : Word} {P0 P : List (Model.StackWeightRust × E)}
    (h0 : ClaimsAt env M a P0) (h1 : ClaimsAt env M (a + BitVec.ofNat 64 (80 * P0.length)) P) :
    ClaimsAt env M a (P0 ++ P) := by
  obtain ⟨l0, e0⟩ := h0
  obtain ⟨l1, e1⟩ := h1
  have hnx := (env.next M).isLt
  unfold Env.Live at l0 l1
  simp only [Layouts.StackClaim.byteSize] at l0 l1 e0 e1 ⊢
  have ea : (a + BitVec.ofNat 64 (80 * P0.length)).toNat = a.toNat + 80 * P0.length := toNat_add_ofNat (by omega)
  rw [ea] at l1
  refine ⟨by unfold Env.Live; simp only [Layouts.StackClaim.byteSize, List.length_append]; omega, fun k hk => ?_⟩
  rw [List.length_append] at hk
  rcases Nat.lt_or_ge k P0.length with hk0 | hk0
  · rw [List.getElem_append_left hk0]; exact e0 k hk0
  · rw [List.getElem_append_right hk0]
    have h := e1 (k - P0.length) (by omega)
    have eb : ∀ o, a + BitVec.ofNat 64 (80 * P0.length) + BitVec.ofNat 64 (80 * (k - P0.length) + o) =
        a + BitVec.ofNat 64 (80 * k + o) := fun o => by
      rw [add_add]; congr 2; have : 80 * P0.length + 80 * (k - P0.length) = 80 * k := by omega
      omega
    rw [eb, eb] at h
    exact h

/-- **`Ex` and `VInv` after a push**: `ExtendDesugaredWT.ex_push` and `vinv_push` from their hypotheses together. -/
theorem exv_push {T a s q c n d : Word} {m M X X2 : MachineState} {H0 : Prop}
    {P : List (Model.StackWeightRust × E)} {x : Model.StackWeightRust × E}
    (hlim : env.stackLimit.toNat + 144 ≤ T.toNat) (ha : T.toNat ≤ a.toNat) (haw : a.toNat + 24 < 2 ^ 64)
    (hVm : VecT env m a 80) (hnm : (env.next m).toNat ≤ (env.next M).toNat)
    (hEx : ExtendDesugaredWT.Ex env T a m M H0) (hS0 : M.getMem s = 0x8000000000000000#64)
    (hSv : VecT env M (s + 8#64) 16)
    (hs1 : s.toNat + 136 = T.toNat) (hsal : s.toNat % 8 = 0)
    (hn : M.getMem (a + 16#64) = n) (hq : X.getMem (a + 8#64) = q)
    (hnc : n.toNat + 1 ≤ c.toNat) (hc63 : c.toNat * 80 < 2 ^ 63) (hq1 : 0x10000000 ≤ q.toNat)
    (hq2 : q.toNat + 80 * c.toNat ≤ (env.next X).toNat) (hq3 : q.toNat % 8 = 0)
    (hnMX : (env.next M).toNat ≤ (env.next X).toNat)
    (hG1 : ∀ j, j < n.toNat → ∀ k, k < 80 → k % 8 = 0 →
      X.getMem (q + BitVec.ofNat 64 (80 * j + k)) = M.getMem (vecPtr M a + BitVec.ofNat 64 (80 * j + k)))
    (hG2 : ∀ b : Word, (vecPtr m a).toNat ≤ b.toNat → b.toNat < (vecPtr m a).toNat + 80 * (vecLen m a).toNat →
      X.getMem b = M.getMem b)
    (hG3 : ∀ k, k < 80 → k % 8 = 0 → X.getMem (s + BitVec.ofNat 64 k) = M.getMem (s + BitVec.ofNat 64 k))
    (hG5 : (vecLen m a).toNat = 0 ∨ (vecPtr m a).toNat + 80 * (vecLen m a).toNat ≤ q.toNat + 80 * n.toNat)
    (hd : d = q + BitVec.ofNat 64 (80 * n.toNat))
    (hcp : ∀ k, k < 80 → k % 8 = 0 → X2.getMem (d + BitVec.ofNat 64 k) = X.getMem (s + BitVec.ofNat 64 k))
    (hck : ∀ b : Word, (b.toNat < (env.next X).toNat ∨ T.toNat - 144 ≤ b.toNat) →
      (b.toNat < q.toNat + 80 * n.toNat ∨ q.toNat + 80 * n.toNat + 80 ≤ b.toNat) → X2.getMem b = X.getMem b)
    (hnX2 : (env.next X).toNat ≤ (env.next X2).toNat) (hnX2e : (env.next X2).toNat ≤ env.heapEnd.toNat)
    (hVM : VecT env M a 80) (hI : VInv env m a P M) (hS : ElF env M (vecPtr M a) (vecCap M a).toNat s x)
    (hcw : X.getMem a = c) (hbuf : (q = vecPtr M a ∧ c = vecCap M a) ∨ (env.next M).toNat ≤ q.toNat)
    (hGK : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) :
    ExtendDesugaredWT.Ex env T a m (X2.setMem (a + 16#64) (n + 1#64)) H0 ∧
      VInv env m a (P ++ [x]) (X2.setMem (a + 16#64) (n + 1#64)) :=
  ⟨ExtendDesugaredWT.ex_push hlim ha haw hVm hnm hEx hS0 hSv hs1 hsal hn hq hnc hc63 hq1 hq2 hq3 hnMX hG1 hG2 hG3
      hG5 hd hcp hck hnX2 hnX2e,
    vinv_push hlim ha haw hVM hI hS hs1 hn hq hcw hnc hq2 hnMX hbuf hG1 hGK hG3 hd hcp hck hnX2 hnX2e⟩

/-- The loop's head's invariant from its parts. -/
theorem mkF {A B C : Prop} (hA : A) (h : B ∧ C) : (A ∧ (True → B)) ∧ (True → C) :=
  ⟨⟨hA, fun _ => h.1⟩, fun _ => h.2⟩

/-- **`None` at the slot**: nothing pushed. -/
theorem vinv_none {m M : MachineState} {a s : Word} {P T : List (Model.StackWeightRust × E)}
    {o : Option (Model.StackWeightRust × E)} (hI : VInv env m a P M) (hS : SlotF env M a s o)
    (he : P ++ o.toList = T) (hc : M.getMem s = 0xffffffffffffffff#64) : VInv env m a T M := by
  cases o with
  | none => rw [← he]; simpa using hI
  | some x =>
    obtain ⟨_, _, _, _, h0, -⟩ := hS
    rw [h0] at hc; exact absurd hc (by decide)

/-- **`Some` at the slot**: an element `ElF`. -/
theorem slot_some {M : MachineState} {a s : Word} {o : Option (Model.StackWeightRust × E)}
    (hS : SlotF env M a s o) (hc : ¬ M.getMem s = 0xffffffffffffffff#64) :
    ∃ x, o = some x ∧ ElF env M (vecPtr M a) (vecCap M a).toNat s x := by
  cases o with
  | none => exact absurd hS hc
  | some x => exact ⟨x, rfl, hS⟩

/-! ## What the loop reads, kept -/

/-- **`Away` from the vector is outside `Out`.** -/
theorem away_out {regs : Reg → Word} {m : MachineState} {a : Word} {n : Nat} (h : Away m (regs .x10) a n) :
    ∀ b, InRange a n b → ¬ Out regs m b := fun b hb ho => by
  unfold Away at h; unfold InRange at hb
  rcases ho with ho | ho <;> unfold InRange at ho <;> omega

/-- **What the caller owns outside `Out` is kept** along the loop (`Mem`). -/
theorem keeps_of {ret top a : Word} {n : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : ExtendDesugaredT.Mem env ret top regs m M) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (ho : a.toNat + n ≤ (env.next m).toNat ∨ top.toNat ≤ a.toNat) (hout : ∀ b, InRange a n b → ¬ Out regs m b) :
    Keeps m M a n := by
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := Nat.le_trans hM.1.1 hM.1.2.1
  rcases ho with h | h
  · exact hM.1.keeps_live hnx h hout
  · exact hM.1.keeps_above hlim h hout

/-- **A column claim kept**: its `48` bytes and its point's elements. -/
theorem cca_keep {m M : MachineState} {a : Word} {c : ColumnClaim} (h : Spec.Bus.ColumnClaimAt env m a c)
    (ha : a.toNat + 48 < 2 ^ 64) (hk : Keeps m M a 48)
    (hp : Keeps m M (vecPtr m (a + BitVec.ofNat 64 Layouts.ColumnClaim.point))
      (Layouts.E.byteSize * c.point.length))
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : Spec.Bus.ColumnClaimAt env M a c := by
  obtain ⟨h1, h2, ⟨cap, hv⟩, h4, h5⟩ := h
  unfold Spec.Bus.ColumnClaimAt
  simp only [Layouts.ColumnClaim.column, Layouts.ColumnClaim.point, Layouts.ColumnClaim.value, add0] at h1 hv h4 h5 hp ⊢
  have ga : ∀ o, o + 8 ≤ 48 → M.getMem (a + BitVec.ofNat 64 o) = m.getMem (a + BitVec.ofNat 64 o) := fun o ho =>
    hk _ ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
  have ep : vecPtr M a = vecPtr m a := by
    unfold vecPtr; exact ga _ (by simp [Layouts.Vec.ptr])
  refine ⟨by rw [ga 24 (by omega)]; exact h1, h2, ⟨cap, ?_⟩, ?_, ?_⟩
  · rw [ep]
    refine hv.keep (by simp only [Layouts.Vec.byteSize]; omega) (fun b hb => hk b ?_) fun he => ?_
    · unfold InRange at hb ⊢; simp only [Layouts.Vec.byteSize] at hb; omega
    · exact he.keep (by rw [List.length_map]; exact hp)
  · rw [ep]; unfold Env.Live at h4 ⊢; omega
  · have e32 : (a + 32#64).toNat = a.toNat + 32 := toNat_add_ofNat (by omega)
    exact h5.keep (by simp only [Layouts.E.byteSize]; omega) fun b hb => hk b (by
      unfold InRange at hb ⊢; simp only [Layouts.E.byteSize] at hb; rw [e32] at hb; omega)

/-- **The placements kept**: the layout's header and the placements' elements. -/
theorem pla_keep {m M : MachineState} {l : Word} {ps : List (Option Model.PlacementRust)}
    (h : Spec.Bus.OnStack.PlacementsAt env m l ps) (hl : l.toNat + 192 < 2 ^ 64) (hk : Keeps m M l 192)
    (hp : Keeps m M (m.getMem (l + 104#64)) (24 * ps.length))
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : Spec.Bus.OnStack.PlacementsAt env M l ps := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have gl : ∀ o, o + 8 ≤ 192 → M.getMem (l + BitVec.ofNat 64 o) = m.getMem (l + BitVec.ofNat 64 o) := fun o ho =>
    hk _ ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
  have ep : vecPtr M (l + BitVec.ofNat 64 Layouts.Layout.placements) =
      vecPtr m (l + BitVec.ofNat 64 Layouts.Layout.placements) := by
    unfold vecPtr; rw [add_add]; exact gl _ (by simp [Layouts.Layout.placements, Layouts.Vec.ptr])
  have el : vecLen M (l + BitVec.ofNat 64 Layouts.Layout.placements) =
      vecLen m (l + BitVec.ofNat 64 Layouts.Layout.placements) := by
    unfold vecLen; rw [add_add]; exact gl _ (by simp [Layouts.Layout.placements, Layouts.Vec.len])
  have eq104 : vecPtr m (l + BitVec.ofNat 64 Layouts.Layout.placements) = m.getMem (l + 104#64) := by
    unfold vecPtr; rw [add_add]; rfl
  rw [eq104] at h1 h2 h4
  unfold Spec.Bus.OnStack.PlacementsAt
  rw [ep, el, eq104]
  refine ⟨⟨h1, fun k hk' => ?_⟩, h3, by unfold Env.Live at h4 ⊢; omega⟩
  have hx := h2 k hk'
  have hb : (m.getMem (l + 104#64) + BitVec.ofNat 64 (Layouts.OptionPlacement.byteSize * k)).toNat =
      (m.getMem (l + 104#64)).toNat + 24 * k :=
    toNat_add_ofNat (by simp only [Layouts.OptionPlacement.byteSize] at h1 ⊢; omega)
  have gp : ∀ o, o + 8 ≤ 24 → M.getMem (m.getMem (l + 104#64) + BitVec.ofNat 64 (Layouts.OptionPlacement.byteSize * k) +
      BitVec.ofNat 64 o) = m.getMem (m.getMem (l + 104#64) + BitVec.ofNat 64 (Layouts.OptionPlacement.byteSize * k) +
      BitVec.ofNat 64 o) := fun o ho => by
    simp only [Layouts.OptionPlacement.byteSize] at h1 hb hp ⊢
    refine hp _ ⟨?_, ?_⟩ <;> rw [toNat_add_ofNat (by omega), hb]
    · omega
    · have : 24 * k + 24 ≤ 24 * ps.length := by have := hk'; omega
      omega
  cases hq : ps[k] with
  | none =>
    rw [hq] at hx
    simp only [Spec.Layout.OptPlacementAt, Layouts.OptionPlacement.tagOffset] at hx ⊢
    rw [gp 0 (by omega)]; exact hx
  | some q =>
    rw [hq] at hx
    simp only [Spec.Layout.OptPlacementAt, Layouts.OptionPlacement.tagOffset, Layouts.OptionPlacement.Some.f0,
      Layouts.Placement.variables, Layouts.Placement.index] at hx ⊢
    exact ⟨by rw [gp 0 (by omega)]; exact hx.1, by rw [gp _ (by omega)]; exact hx.2.1,
      by rw [gp _ (by omega)]; exact hx.2.2⟩

/-- **`on_stack`'s values at its call**: the slot, the claim and the layout owned, the slot apart from the claim, the
    claim and the placements, `stack_log`. -/
theorem preS_at {lm : Model.LayoutRust} {c : ColumnClaim} {regs : Reg → Word} {M : MachineState}
    (h10 : env.Owned M (regs .x2) (regs .x10) 80) (h11 : env.Owned M (regs .x2) (regs .x11) 48)
    (h12 : env.Owned M (regs .x2) (regs .x12) 192)
    (hap : (regs .x10).toNat + 80 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 48 ≤ (regs .x10).toNat)
    (hc : Spec.Bus.ColumnClaimAt env M (regs .x11) c)
    (hpl : Spec.Bus.OnStack.PlacementsAt env M (regs .x12) lm.placements)
    (hsl : M.getMem (regs .x12 + BitVec.ofNat 64 Layouts.Layout.stack_log) = BitVec.ofNat 64 lm.stackLog)
    (hlt : lm.stackLog < 2 ^ 64) (hB : Bus.OnStackW.Bound lm) : Bus.OnStackF.PreS env lm c regs M := by
  refine Bus.OnStackF.preS.mpr ⟨⟨h10, h11, h12, fun b h1 h2 => ?_, hc, hpl, hsl, hlt, fun q hq => ?_⟩, hB⟩
  · unfold InRange at h1 h2; simp only [Layouts.OptionStackClaim.byteSize, Layouts.ColumnClaim.byteSize] at h1 h2
    omega
  · have hmem : some q ∈ lm.placements := by
      rw [List.getD_eq_getElem?_getD] at hq
      cases h : lm.placements[c.column]? with
      | none => rw [h] at hq; simp at hq
      | some o =>
        rw [h] at hq
        simp only [Option.getD_some] at hq
        subst hq
        exact List.mem_of_getElem? h
    have := hB _ hmem q rfl
    omega

/-- **`PtNe` from the claims' points**: each claim's point as long as its placement's `variables`, `stack_log`
    positive. -/
theorem ptNe_of {l : Model.LayoutRust} {cs : List ColumnClaim}
    (h : ∀ c ∈ cs, ∀ pl, l.placements.getD c.column none = some pl → c.point.length = pl.variableCount)
    (hs : 0 < l.stackLog) : PtNe l cs := by
  intro c hc w v ho he
  unfold Model.onStackRust at ho
  cases hq : l.placements.getD c.column none with
  | none => rw [hq] at ho; simp at ho
  | some pl =>
    rw [hq] at ho
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ho
    rw [← ho.1] at he
    have hl := congrArg List.length (Model.StackWeightRust.eq.inj he)
    simp only [Model.PlacementRust.stackPoint, Model.selectorPointRust, List.length_append, List.length_map,
      List.length_range, List.length_nil] at hl
    have := h c hc pl hq
    omega

end Rv64mc.Proof.Runtime.ExtendDesugaredF
