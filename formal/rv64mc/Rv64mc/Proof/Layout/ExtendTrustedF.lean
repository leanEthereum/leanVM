/-
  Rv64mc.Proof.Layout.ExtendTrustedF

  `Vec<BusBlock>::extend_trusted` over `build_layout`'s closure states its values: `ExtendTrustedKeepT`'s total
  contract with, in its precondition (`PreF`, the extra part sealed as `ExtraF`), the source `Vec<Form>`s' values
  `fss` (each `FormInKeep.CoordsIn` in some `[lo, hi)` below `NEXT`, apart from the vector's buffer unless that
  buffer is empty) and the three captures' targets outside the call's frame (`CapOk`); and in its postcondition
  (`PostF`) every old `BusBlock`'s six words kept at the buffer after the call (`Kept6`), and every new one
  (`NewV`) holding its source's clone as coordinates, in a region allocated by the call and apart from the buffer
  after the call, and the three captures' targets' words read at entry as `log_rows`, `rows` and `owner`.

  The proof replays `ExtendTrustedKeepT.total` with two more invariants: `KW6` (the old blocks' six words at the
  buffer after `reserve`) and `DoneV` (the new blocks' values, each region allocated after `reserve`, at or above
  `N1`). This module holds the contract, the value lemmas and the return; `ExtendTrustedFLoop` the rest.

  ## Main definitions

  * `CapOk`, `SrcV`, `ExtraC`, `ExtraF`, `PreF`, `KW6`, `Kept6`, `NewBlock`, `NewV`, `PostF`, `SpecF`, `specW`
  * `ArgsF`, `BlockV`, `DoneV`

  ## Main results

  * `cap_keep`, `src_vals`: a capture's target and a source's values in a memory the frame keeps
  * `blk_vals`: a new `BusBlock`'s six stores
  * `exitF`
-/

import Rv64mc.Proof.Layout.ExtendTrustedKeepT
import Rv64mc.Proof.Layout.CloneFormsFTotal

namespace Rv64mc.Proof.Layout.ExtendTrustedF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Layout (FormIn ElemsAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.CloneFormsT (es)
open Rv64mc.Proof.Layout.SpecExtendFormT (keepF)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairT (Apart KeptOrFresh)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn CoordsIn coordsIn_move)
open Rv64mc.Proof.Layout.AddScaledVals (add_add)
open Rv64mc.Proof.Layout.ExtendTrustedT (cnt InFoot FootApart BlocksT bufHi PreT PostT OutT MemOk Args Buf MInv
  LRegs LInv XRegs saved saved_get saved_ok slots_keep exit_post blk_mem call_mem word_of_grown cnt_toNat
  after_reserve VecFormT.foot_lt VecFormT.buf_lt InFoot.of_eq)
open Rv64mc.Proof.Layout.ExtendTrustedKeepT (KW Kept PostKT LInvK Buf.old kept_exit)
open Rv64mc.Gen.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77 (Link tmpl)
open LeanVM.Protocol.Verifier (Form)

/-! ## The contract -/

/-- **A capture's target `c` is outside the call's frame**: below `NEXT` or at or above the stack pointer, and not
    in the header or the buffer the call writes. -/
def CapOk (env : Env) (regs : Reg → Word) (m : MachineState) (c : Word) : Prop :=
  (c.toNat < (env.next m).toNat ∨ (regs .x2).toNat ≤ c.toNat) ∧ ¬ OutT regs m c

/-- **The source `Vec<Form>` at `a` holds `fs`**, in a region below `NEXT` and apart from the vector's buffer
    unless that buffer is empty. -/
def SrcV (env : Env) (regs : Reg → Word) (m : MachineState) (a : Word) (fs : List Form) : Prop :=
  ∃ lo hi : Word, CoordsIn lo hi m a fs ∧ hi.toNat ≤ (env.next m).toNat ∧
    ((vecCap m (regs .x10)).toNat = 0 ∨ hi.toNat ≤ (vecPtr m (regs .x10)).toNat ∨ bufHi m (regs .x10) ≤ lo.toNat)

/-- The values' precondition: the sources hold `fss`, the captures' targets are outside the frame. -/
def ExtraC (env : Env) (fss : List (List Form)) (regs : Reg → Word) (m : MachineState) : Prop :=
  cnt regs m = fss.length ∧
    (∀ i (h : i < fss.length), SrcV env regs m (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * i)) fss[i]) ∧
    CapOk env regs m (m.getMem (regs .x11 + 16#64)) ∧ CapOk env regs m (m.getMem (regs .x11 + 24#64)) ∧
    CapOk env regs m (m.getMem (regs .x11 + 32#64) + 0x48#64)

/-- `ExtraC`, sealed for the executor. -/
@[irreducible] def ExtraF (env : Env) (fss : List (List Form)) (regs : Reg → Word) (m : MachineState) : Prop :=
  ExtraC env fss regs m

theorem extraF_elim {env : Env} {fss : List (List Form)} {regs : Reg → Word} {m : MachineState}
    (h : ExtraF env fss regs m) : ExtraC env fss regs m := by
  unfold ExtraF at h; exact h

theorem extraF_intro {env : Env} {fss : List (List Form)} {regs : Reg → Word} {m : MachineState}
    (h : ExtraC env fss regs m) : ExtraF env fss regs m := by
  unfold ExtraF; exact h

/-- **The functional precondition**: `ExtendTrustedT.PreT` and the values' (`ExtraF`). -/
def PreF (env : Env) (fss : List (List Form)) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ ExtraF env fss regs m

/-- **The old `BusBlock`s' six words in `M` at `P`** are those in `m` at the vector `a`'s buffer. -/
def KW6 (m : MachineState) (a P : Word) (M : MachineState) : Prop :=
  ∀ i, i < (vecLen m a).toNat → ∀ o, o < 6 →
    M.getMem (P + BitVec.ofNat 64 (48 * i + 8 * o)) = m.getMem (vecPtr m a + BitVec.ofNat 64 (48 * i + 8 * o))

/-- **The old `BusBlock`s kept**: in the buffer after the call, `m'`'s, the entry's six words each. -/
def Kept6 (m m' : MachineState) (a : Word) : Prop := KW6 m a (vecPtr m' a) m'

/-- **The new `BusBlock` at `A` in `m'`**: its coordinates the `Vec<Form>` `fs` in a region allocated between `m`
    and `m'` and apart from the buffer after the call, its `log_rows`, `rows` and `owner` the captures' targets'
    words at entry. -/
def NewBlock (env : Env) (m m' : MachineState) (regs : Reg → Word) (A : Word) (fs : List Form) : Prop :=
  (∃ lo hi : Word, (env.next m).toNat ≤ lo.toNat ∧ hi.toNat ≤ (env.next m').toNat ∧
    CoordsIn lo hi m' (A + BitVec.ofNat 64 Layouts.BusBlock.coordinates) fs ∧
    (hi.toNat ≤ (vecPtr m' (regs .x10)).toNat ∨ bufHi m' (regs .x10) ≤ lo.toNat ∨
      (vecCap m' (regs .x10)).toNat = 0)) ∧
  m'.getMem (A + BitVec.ofNat 64 Layouts.BusBlock.log_rows) = m.getMem (m.getMem (regs .x11 + 16#64)) ∧
  m'.getMem (A + BitVec.ofNat 64 Layouts.BusBlock.rows) = m.getMem (m.getMem (regs .x11 + 24#64)) ∧
  m'.getMem (A + BitVec.ofNat 64 Layouts.BusBlock.owner) = m.getMem (m.getMem (regs .x11 + 32#64) + 0x48#64)

/-- **The new `BusBlock`s**, after the entry's `len`: block `len + i` holds the clone of `fss[i]` (sealed for the
    executor). -/
@[irreducible] def NewV (env : Env) (fss : List (List Form)) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  ∀ i (h : i < fss.length), NewBlock env m m' regs
    (vecPtr m' (regs .x10) + BitVec.ofNat 64 (48 * ((vecLen m (regs .x10)).toNat + i))) fss[i]

/-- **The functional postcondition**: `ExtendTrustedKeepT.PostKT`, the old blocks' six words kept, the new blocks'
    values. -/
def PostF (env : Env) (fss : List (List Form)) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostKT env regs m r' m' ∧ Kept6 m m' (regs .x10) ∧ NewV env fss regs m m'

/-- **The functional total contract of `Vec<BusBlock>::extend_trusted`** over `build_layout`'s closure. -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fss, HoldsT env p i need (PreF env fss) (PostF env fss) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fss, HoldsW env p i need (PreF env fss) (PostF env fss) OutT

theorem ofF {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun fss => (h fss).holds_abort_code

/-! ## The entry's values in a memory the frame keeps -/

/-- The entry's facts and the values'. -/
def ArgsF (env : Env) (fss : List (List Form)) (m : MachineState) (top : Word) (regs : Reg → Word) : Prop :=
  Args env m top regs ∧ ExtraC env fss regs m

/-- **A capture's target is kept** by a memory the frame keeps. -/
theorem cap_keep {env : Env} {fss : List (List Form)} {m M : MachineState} {top : Word} {regs : Reg → Word}
    {c : Word} (hA : ArgsF env fss m top regs) (hF : env.Frame top (OutT regs m) m M) (hc : CapOk env regs m c) :
    M.getMem c = m.getMem c := by
  have h2 := hA.1.2.2.2.1
  obtain ⟨h1, h3⟩ := hc
  rw [h2] at h1
  exact keepF hF (by have := hA.1.1; omega) h1 h3

/-- **The source `Vec<Form>` `j`'s header is kept** by a memory the frame keeps. -/
theorem src_hdr_keep {env : Env} {m M : MachineState} {top : Word} {regs : Reg → Word} (hA : Args env m top regs)
    {j : Nat} (hj : j < cnt regs m) (hF : env.Frame top (OutT regs m) m M) (b : Word)
    (h3 : (m.getMem (regs .x11)).toNat + 24 * j ≤ b.toNat)
    (h4 : b.toNat < (m.getMem (regs .x11)).toNat + 24 * j + 24) : M.getMem b = m.getMem b := by
  have hlay := env.layout
  obtain ⟨hstk, hW, -, h2, -, -, -, -, -, -, h1, h11, hsr, hsrc, -⟩ := id hA
  obtain ⟨hhd1, hhd2⟩ := hA.hdr
  have hsl := hA.src_lt (by omega)
  obtain ⟨hoff, hnx, hsp, hap⟩ := hsr.resolve_left (by omega)
  obtain ⟨hv, -⟩ := hsrc j hj
  have e : (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j)).toNat = (m.getMem (regs .x11)).toNat + 24 * j :=
    toNat_add_ofNat (by omega)
  have hw := hv.1.1
  unfold InWin at hw
  simp only [Layouts.Vec.byteSize, e] at hw
  unfold OffStack at hoff
  rw [h2] at hoff
  unfold Apart at hap
  have hbuf := hA.buf
  refine keepF hF (by omega) ?_ ?_
  · rcases hw with ⟨h', h⟩ | ⟨h', h⟩ <;> rcases hnx with h5 | h5 <;> rcases hoff with h6 | h6 <;> omega
  · rintro (h | ⟨h5, h6⟩)
    · unfold InRange at h; simp only [Layouts.Vec.byteSize] at h; omega
    · unfold bufHi at *; rcases hsp with h7 | h7 <;> omega

/-- **The source `Vec<Form>` `j`'s values** in a memory the frame keeps, its region below that memory's `NEXT`. -/
theorem src_vals {env : Env} {fss : List (List Form)} {m M : MachineState} {top : Word} {regs : Reg → Word}
    (hA : ArgsF env fss m top regs) {j : Nat} (hj : j < fss.length) (hF : env.Frame top (OutT regs m) m M) :
    ∃ lo hi : Word, CoordsIn lo hi M (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j)) fss[j] ∧
      hi.toNat ≤ (env.next M).toNat := by
  have hlay := env.layout
  obtain ⟨hA0, hl, hs, -⟩ := hA
  obtain ⟨lo, hi, hc, hhi, hap⟩ := hs j hj
  have hsl := hA0.src_lt (by omega)
  obtain ⟨hhd1, hhd2⟩ := hA0.hdr
  have h2 := hA0.2.2.2.1
  have hnm := hF.1
  have hnM := hF.2.1
  have hstk := hA0.1
  have hjc : j < cnt regs m := by rw [hl]; exact hj
  have e : (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j)).toNat = (m.getMem (regs .x11)).toNat + 24 * j :=
    toNat_add_ofNat (by omega)
  refine ⟨lo, hi, coordsIn_move hc (fun k hk => src_hdr_keep hA0 hjc hF _ ?_ ?_) fun b h1 h2' => ?_,
    by omega⟩
  · rw [toNat_add_ofNat (by omega), e]; omega
  · rw [toNat_add_ofNat (by omega), e]; omega
  · refine keepF hF (by have := hA0.1; omega) (.inl (by omega)) ?_
    rintro (h | ⟨h5, h6⟩)
    · unfold InRange at h; simp only [Layouts.Vec.byteSize] at h; omega
    · unfold bufHi at h6 hap; omega

/-! ## The old `BusBlock`s' six words -/

theorem KW6.keep {m M M' : MachineState} {a P : Word} (h : KW6 m a P M)
    (hP : P.toNat + 48 * (vecLen m a).toNat < 2 ^ 64)
    (hk : ∀ b : Word, P.toNat ≤ b.toNat → b.toNat < P.toNat + 48 * (vecLen m a).toNat →
      M'.getMem b = M.getMem b) :
    KW6 m a P M' := fun i hi o ho =>
  (hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)).trans (h i hi o ho)

/-- **`KW6` kept by a memory agreeing below `NEXT`**, with the old `BusBlock`s below `N1 ≤ NEXT`. -/
theorem KW6.keep_low {env : Env} {m M M' : MachineState} {regs : Reg → Word} {P1 C1 : Word} {N1 : Nat}
    (h : KW6 m (regs .x10) P1 M) (hB : Buf env m regs P1 C1 N1) (hN : N1 ≤ (env.next M).toNat)
    (hk : ∀ b : Word, 0x10000000 ≤ b.toNat → b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b) :
    KW6 m (regs .x10) P1 M' := by
  rcases Buf.old hB with h0 | ⟨h1, h2⟩
  · exact fun i hi => absurd hi (by omega)
  · have := (env.next M).isLt
    exact h.keep (by omega) fun b hb1 hb2 => hk b (by omega) (by omega)

/-- **`KW6` kept by a `BusBlock`'s six stores** at `A`, past the old ones. -/
theorem KW6.six {m M : MachineState} {a P A v0 v1 v2 v3 v4 v5 : Word} (h : KW6 m a P M)
    (hP : P.toNat + 48 * (vecLen m a).toNat ≤ A.toNat) (hA : A.toNat + 48 < 2 ^ 64) :
    KW6 m a P ((((((M.setMem A v0).setMem (A + 8#64) v1).setMem (A + 16#64) v2).setMem (A + 24#64) v3).setMem
      (A + 32#64) v4).setMem (A + 40#64) v5) := by
  refine h.keep (by omega) fun b h1 h2 => ?_
  have ne : ∀ c : Word, c.toNat < 48 → b ≠ A + c := fun c hc e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have ne0 : b ≠ A := fun e => by rw [e] at h2; omega
  rw [MachineState.getMem_setMem_ne (ne 40#64 (by decide)), MachineState.getMem_setMem_ne (ne 32#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 24#64 (by decide)), MachineState.getMem_setMem_ne (ne 16#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 8#64 (by decide)), MachineState.getMem_setMem_ne ne0]

/-- `KW6` gives `KW`, its first three words. -/
theorem kw_of_kw6 {m M : MachineState} {a P : Word} (h : KW6 m a P M) : KW m a P M := by
  intro i hi
  have h0 := h i hi 0 (by decide)
  have h1 := h i hi 1 (by decide)
  have h2 := h i hi 2 (by decide)
  rw [Nat.mul_zero, Nat.add_zero] at h0
  rw [show 48 * i + 8 * 1 = 48 * i + 8 from rfl] at h1
  rw [show 48 * i + 8 * 2 = 48 * i + 16 from rfl] at h2
  refine ⟨h0, ?_, ?_⟩
  · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, add_add, add_add]; exact h1
  · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, add_add, add_add]; exact h2

/-! ## The new `BusBlock`s -/

/-- **The new `BusBlock` at `A` in `M`**: its coordinates `fs` in a region at or above `N1` and below `NEXT`, its
    other three words the captures' targets' at entry. -/
def BlockV (env : Env) (m : MachineState) (regs : Reg → Word) (N1 : Nat) (M : MachineState) (A : Word)
    (fs : List Form) : Prop :=
  (∃ lo hi : Word, N1 ≤ lo.toNat ∧ hi.toNat ≤ (env.next M).toNat ∧
    CoordsIn lo hi M (A + BitVec.ofNat 64 Layouts.BusBlock.coordinates) fs) ∧
  M.getMem (A + BitVec.ofNat 64 Layouts.BusBlock.log_rows) = m.getMem (m.getMem (regs .x11 + 16#64)) ∧
  M.getMem (A + BitVec.ofNat 64 Layouts.BusBlock.rows) = m.getMem (m.getMem (regs .x11 + 24#64)) ∧
  M.getMem (A + BitVec.ofNat 64 Layouts.BusBlock.owner) = m.getMem (m.getMem (regs .x11 + 32#64) + 0x48#64)

/-- **The `j` new `BusBlock`s** from `P1 + 48 len`, block `len + i` holding the clone of `fss[i]` (sealed for the
    executor). -/
@[irreducible] def DoneV (env : Env) (fss : List (List Form)) (m : MachineState) (regs : Reg → Word) (P1 : Word)
    (N1 j : Nat) (M : MachineState) : Prop :=
  ∀ i (h : i < fss.length), i < j →
    BlockV env m regs N1 M (P1 + BitVec.ofNat 64 (48 * ((vecLen m (regs .x10)).toNat + i))) fss[i]

/-- **`DoneV` is kept** by a memory agreeing below the `j` blocks' end and on `[N1, NEXT)`, `NEXT` no lower. -/
theorem DoneV.keep {env : Env} {fss : List (List Form)} {m M M' : MachineState} {regs : Reg → Word} {P1 : Word}
    {N1 j : Nat} (h : DoneV env fss m regs P1 N1 j M)
    (hP : P1.toNat + 48 * ((vecLen m (regs .x10)).toNat + j) ≤ N1)
    (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ b : Word, (b.toNat < P1.toNat + 48 * ((vecLen m (regs .x10)).toNat + j) ∨
      (N1 ≤ b.toNat ∧ b.toNat < (env.next M).toNat)) → M'.getMem b = M.getMem b) :
    DoneV env fss m regs P1 N1 j M' := by
  unfold DoneV at h ⊢
  intro i hi hij
  obtain ⟨⟨lo, hi', h1, h2, hc⟩, w24, w32, w40⟩ := h i hi hij
  have hN := (env.next M).isLt
  have e : (P1 + BitVec.ofNat 64 (48 * ((vecLen m (regs .x10)).toNat + i))).toNat =
      P1.toNat + 48 * ((vecLen m (regs .x10)).toNat + i) := toNat_add_ofNat (by omega)
  have hw : ∀ o, o < 48 → M'.getMem (P1 + BitVec.ofNat 64 (48 * ((vecLen m (regs .x10)).toNat + i)) +
      BitVec.ofNat 64 o) = M.getMem (P1 + BitVec.ofNat 64 (48 * ((vecLen m (regs .x10)).toNat + i)) +
      BitVec.ofNat 64 o) := fun o ho => hk _ (.inl (by rw [toNat_add_ofNat (by omega), e]; omega))
  simp only [Layouts.BusBlock.coordinates, Layouts.BusBlock.log_rows, Layouts.BusBlock.rows,
    Layouts.BusBlock.owner] at hc w24 w32 w40 ⊢
  refine ⟨⟨lo, hi', h1, by omega, coordsIn_move hc (fun k hk3 => ?_) fun b hb1 hb2 => hk b (.inr ⟨by omega,
    by omega⟩)⟩, (hw 24 (by omega)).trans w24, (hw 32 (by omega)).trans w32, (hw 40 (by omega)).trans w40⟩
  rw [show BitVec.ofNat 64 0 = (0#64 : Word) from rfl, BitVec.add_zero]
  exact hw _ (by omega)

/-- `DoneV`'s region bound grows with `NEXT`. -/
theorem DoneV.mono {env : Env} {fss : List (List Form)} {m M M' : MachineState} {regs : Reg → Word} {P1 : Word}
    {N1 j : Nat} (h : DoneV env fss m regs P1 N1 j M)
    (hP : P1.toNat + 48 * ((vecLen m (regs .x10)).toNat + j) ≤ N1)
    (hN1 : N1 ≤ (env.next M).toNat) (hk : ∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) : DoneV env fss m regs P1 N1 j M' :=
  h.keep hP hn fun b hb => hk b (by have := (env.next M).isLt; rcases hb with hb | ⟨-, hb⟩ <;> omega)

/-- The memory after a new `BusBlock`'s six stores at `A`: the clone's header copied from `S`, then three words. -/
abbrev M6of (M : MachineState) (A S u w z : Word) : MachineState :=
  (((((M.setMem A (M.getMem S)).setMem (A + 8#64) (M.getMem (S + 8#64))).setMem (A + 16#64)
    (M.getMem (S + 16#64))).setMem (A + 24#64) u).setMem (A + 32#64) w).setMem (A + 40#64) z

/-- **A new `BusBlock`'s six stores** at `A = P1 + 48 (len + j)`: the clone at `S` in a region at or above `N1`
    copied as its coordinates, the three captures' words: `j + 1` new blocks. -/
theorem blk_vals {env : Env} {fss : List (List Form)} {m M : MachineState} {regs : Reg → Word}
    {A S P1 u w z lo hi : Word} {N1 j : Nat} (hAeq : A = P1 + BitVec.ofNat 64 (48 * ((vecLen m (regs .x10)).toNat + j)))
    (hroom : P1.toNat + 48 * ((vecLen m (regs .x10)).toNat + j + 1) ≤ N1) (hN1 : N1 ≤ (env.next M).toNat)
    (hS : (env.next M).toNat ≤ S.toNat) (hS64 : S.toNat + 24 < 2 ^ 64) (hj : j < fss.length)
    (hd : DoneV env fss m regs P1 N1 j M) (hc : CoordsIn lo hi M S fss[j]) (hlo : N1 ≤ lo.toNat)
    (hhi : hi.toNat ≤ (env.next M).toNat) (hN : env.next (M6of M A S u w z) = env.next M)
    (hu : u = m.getMem (m.getMem (regs .x11 + 16#64))) (hw : w = m.getMem (m.getMem (regs .x11 + 24#64)))
    (hz : z = m.getMem (m.getMem (regs .x11 + 32#64) + 0x48#64)) :
    DoneV env fss m regs P1 N1 (j + 1) (M6of M A S u w z) := by
  have hNl := (env.next M).isLt
  have eA : A.toNat = P1.toNat + 48 * ((vecLen m (regs .x10)).toNat + j) := by
    rw [hAeq]; exact toNat_add_ofNat (by omega)
  have ne : ∀ c : Word, c.toNat < 48 → ∀ b : Word, (b.toNat < A.toNat ∨ A.toNat + 48 ≤ b.toNat) → b ≠ A + c :=
    fun c hc b hb e => by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at this
      omega
  have hk : ∀ b : Word, (b.toNat < A.toNat ∨ A.toNat + 48 ≤ b.toNat) → (M6of M A S u w z).getMem b = M.getMem b :=
    fun b hb => by
      have ne0 : b ≠ A := fun e => by rw [e] at hb; omega
      simp only [M6of]
      rw [MachineState.getMem_setMem_ne (ne 40#64 (by decide) b hb),
        MachineState.getMem_setMem_ne (ne 32#64 (by decide) b hb),
        MachineState.getMem_setMem_ne (ne 24#64 (by decide) b hb),
        MachineState.getMem_setMem_ne (ne 16#64 (by decide) b hb),
        MachineState.getMem_setMem_ne (ne 8#64 (by decide) b hb), MachineState.getMem_setMem_ne ne0]
  have nn : ∀ c d : Word, c.toNat < 48 → d.toNat < 48 → c.toNat ≠ d.toNat → A + c ≠ A + d :=
    fun c d hc hd hcd e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have nA : ∀ d : Word, 0 < d.toNat → d.toNat < 48 → A ≠ A + d := fun d hd1 hd2 e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have r0 : (M6of M A S u w z).getMem A = M.getMem S := by
    simp only [M6of]
    rw [MachineState.getMem_setMem_ne (nA _ (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nA _ (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nA _ (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nA _ (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nA _ (by decide) (by decide)), MachineState.getMem_setMem_eq]
  have r8 : (M6of M A S u w z).getMem (A + 8#64) = M.getMem (S + 8#64) := by
    simp only [M6of]
    rw [MachineState.getMem_setMem_ne (nn _ _ (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nn _ _ (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nn _ _ (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nn _ _ (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  have r16 : (M6of M A S u w z).getMem (A + 16#64) = M.getMem (S + 16#64) := by
    simp only [M6of]
    rw [MachineState.getMem_setMem_ne (nn _ _ (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nn _ _ (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nn _ _ (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  have r24 : (M6of M A S u w z).getMem (A + 24#64) = u := by
    simp only [M6of]
    rw [MachineState.getMem_setMem_ne (nn _ _ (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nn _ _ (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  have r32 : (M6of M A S u w z).getMem (A + 32#64) = w := by
    simp only [M6of]
    rw [MachineState.getMem_setMem_ne (nn _ _ (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  have r40 : (M6of M A S u w z).getMem (A + 40#64) = z := by simp only [M6of]; rw [MachineState.getMem_setMem_eq]
  have hold := hd.keep (M' := M6of M A S u w z) (by omega) (by rw [hN])
    fun b hb => hk b (by rcases hb with hb | ⟨hb, -⟩ <;> omega)
  unfold DoneV at hold ⊢
  intro i hil hij
  rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | hij
  · exact hold i hil hij
  · subst hij
    rw [← hAeq]
    refine ⟨⟨lo, hi, hlo, by rw [hN]; exact hhi, ?_⟩, r24.trans hu, r32.trans hw, r40.trans hz⟩
    rw [show BitVec.ofNat 64 0 = (0#64 : Word) from rfl, BitVec.add_zero]
    refine coordsIn_move hc (fun k hk3 => ?_) fun b hb1 hb2 => hk b (.inr (by omega))
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · show (M6of M A S u w z).getMem (A + 0#64) = M.getMem (S + 0#64)
      rw [BitVec.add_zero, BitVec.add_zero]; exact r0
    · exact r8
    · exact r16

/-! ## The return -/

/-- **The new `BusBlock`s at the return**, from `DoneV` with all of them: the length's store keeps them, and each
    region lies above the buffer. -/
theorem exit_newv {env : Env} {fss : List (List Form)} {m M : MachineState} {top ret P1 C1 v : Word}
    {regs : Reg → Word} {N1 : Nat} (hA : ArgsF env fss m top regs) (hB : Buf env m regs P1 C1 N1)
    (hM : MInv env m top ret regs P1 C1 N1 (cnt regs m) M) (hd : DoneV env fss m regs P1 N1 (cnt regs m) M) :
    NewV env fss regs m (M.setMem (regs .x10 + 16#64) v) := by
  have hlay := env.layout
  obtain ⟨hA0, hl, -⟩ := hA
  obtain ⟨hstk, hW, -⟩ := id hA0
  obtain ⟨hhd1, hhd2⟩ := hA0.hdr
  obtain ⟨⟨-, hF, -, -⟩, c0, c8, hN1, -⟩ := hM
  have hnM := hF.2.1
  have hmN := hB.2.2.2.1
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hn16 : regs .x10 + 16#64 ≠ env.nextAddr := fun e => by
    have := congrArg BitVec.toNat e; rw [e16] at this; omega
  have hN : env.next (M.setMem (regs .x10 + 16#64) v) = env.next M := Tactic.next_setMem hn16
  have r0 : (M.setMem (regs .x10 + 16#64) v).getMem (regs .x10) = C1 := by
    rw [MachineState.getMem_setMem_ne fun e => by have := congrArg BitVec.toNat e; rw [e16] at this; omega, c0]
  have r8 : (M.setMem (regs .x10 + 16#64) v).getMem (regs .x10 + 8#64) = P1 := by
    rw [MachineState.getMem_setMem_ne fun e => by have := congrArg BitVec.toNat e; rw [e16, e8] at this; omega, c8]
  unfold NewV
  intro i hi
  obtain ⟨hP1, hP2, -⟩ := hB.pos (by omega)
  have hroom := hB.2.1
  have hd' := hd.mono (M' := M.setMem (regs .x10 + 16#64) v) (by omega) hN1
    (fun b hb => MachineState.getMem_setMem_ne fun e => by rw [e, e16] at hb; omega) (by rw [hN])
  unfold DoneV at hd'
  obtain ⟨⟨lo, hi', h1, h2, hc⟩, w24, w32, w40⟩ := hd' i hi (by omega)
  rw [vecPtr_eq, r8]
  refine ⟨⟨lo, hi', by omega, h2, hc, .inr (.inl ?_)⟩, w24, w32, w40⟩
  unfold bufHi
  rw [vecPtr_eq, vecCap_eq, r8, r0]
  omega

set_option rv_sym.heap true in
/-- **The return**, from instruction 118: `ExtendTrustedKeepT.exit` with the values. -/
theorem exitF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fss : List (List Form)}
    (hk : ∀ r' m', HoldsT.post env (PostF env fss) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hAF : ArgsF env fss m top regs) {P1 C1 : Word} {N1 : Nat}
    (hB : Buf env m regs P1 C1 N1) :
    ∀ R M, XRegs top regs R → (R .x19).toNat = (vecLen m (regs .x10)).toNat + cnt regs m →
      MInv env m top ret regs P1 C1 N1 (cnt regs m) M → KW6 m (regs .x10) P1 M →
      DoneV env fss m regs P1 N1 (cnt regs m) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR h19 hM hK hd
  have hlay := env.layout
  have hA := hAF.1
  obtain ⟨hPost, hF', hS', hBlk, hHi, hFr⟩ := exit_post (r := fun _ => 0#64) hA hB h19 hM
  have hKp : ∀ v, Kept m (M.setMem (regs .x10 + 16#64) v) (regs .x10) := fun v =>
    kept_exit hA hB hM (kw_of_kw6 hK)
  have hK6p : True → ∀ v, Kept6 m (M.setMem (regs .x10 + 16#64) v) (regs .x10) := fun _ v => by
    obtain ⟨hhd1, hhd2⟩ := hA.hdr
    obtain ⟨⟨-, hF, -, -⟩, -, c8, hN1, -⟩ := hM
    have hW := hA.2.1
    have := hW.heapEnd_le
    have hstk := hA.1
    have hnM := hF.2.1
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have ne : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := fun e => by have := congrArg BitVec.toNat e; omega
    unfold Kept6
    rw [vecPtr_eq, MachineState.getMem_setMem_ne ne, c8]
    exact hK.keep_low hB hN1 fun b _ hb => MachineState.getMem_setMem_ne fun e => by rw [e, e16] at hb; omega
  have hNew : True → ∀ v, NewV env fss regs m (M.setMem (regs .x10 + 16#64) v) := fun _ v => exit_newv hAF hB hM hd
  clear hAF hd hK
  obtain ⟨-, hroom, -, -, hkf⟩ := id hB
  obtain ⟨hstk, hW, h16, -⟩ := id hA
  obtain ⟨hhd1, hhd2⟩ := hA.hdr
  obtain ⟨⟨hsl, -, -, hc0⟩, c0, c8, -⟩ := hM
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := hsl
  have := hW.nextAddr_ge
  have w16 : inWindow (regs .x10 + 16#64) 8 = true := by
    rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  rv_introT hR
  rv_symT hp with [_hL]
  all_goals try first
    | (rw [c8, c0]; rw [vecCap_eq] at hkf; exact hkf)
    | (rw [c8, hHi, h19]; exact hBlk)
    | (rw [c8]; exact hFr)
    | exact hKp _
  · exact hK6p trivial _
  · exact hNew trivial _

end Rv64mc.Proof.Layout.ExtendTrustedF
