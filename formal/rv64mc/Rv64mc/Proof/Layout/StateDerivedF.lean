/-
  Rv64mc.Proof.Layout.StateDerivedF

  `Flushes::state_derived(&mut self, pc, fp, npc, nfp)` (function 194) returns `Model.FlushesRust.stateDerived`:
  a `Flushes` holding the Model's `Flushes` value `fl` (`PairW.FlushesIn`) holds `stateDerived fl 0 1 npc nfp`
  after the call (the image passes `pc = 0`, `fp = 1`), `npc` and `nfp` holding their values at entry. The run is
  `StateDerivedT`'s, with `Flushes::pair`'s functional contract (`PairW.SpecF`) beside its `Form` one and the values
  carried across the three segments.

  The precondition adds to `StateDerivedT.PreT` the value of `self` and of the two `Form`s, which lie in a region
  from some `lo` up to `NEXT` above both of `self`'s buffers (`ArgsIn`, `Below`): row 194's owed condition, met by
  both callers, which build them just before the call. So the pushed vector `[constant(1), npc, nfp]` is held in
  `[lo, NEXT)` (`PushV`, from `blk1F`), apart from the buffers; the pulled one `[constant(1), col(0, 0), col(1, 0)]`
  in the second block's region, allocated after the entry (`blk2F`, `pairF_pre`); and `self`'s value is kept until
  `pair` (`flushesIn_keep`).

  ## Main definitions

  * `Below`, `ArgsIn`, `PreF`, `PostF`, `SpecF`, `specW`, `PushV`, `C1`, `PPreF`, `PPostF`, `qsV`

  ## Main results

  * `coords3`, `flushesIn_keep`, `pairF_of`, `blk1F`, `blk2F`, `pairF_pre`, `finF`, `midF`, `totalF`
-/

import Rv64mc.Proof.Layout.StateDerivedT
import Rv64mc.Proof.Layout.PairW
import Rv64mc.Proof.Layout.LayoutLimbF
import Rv64mc.Core.HoldsTComb

namespace Rv64mc.Proof.Layout.StateDerivedF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT vecT_lt)
open Rv64mc.Proof.Layout.ExtendTrustedT (InFoot VecFormT.foot_lt)
open Rv64mc.Proof.Layout.PairT (OutT Slots)
open Rv64mc.Proof.Layout.PairFormT (HeldT vecT_bufCap)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn CoordsIn coordsIn_move formIn_move formIn_keep)
open Rv64mc.Proof.Layout.AddScaledVals (formIn_mono)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.PairW (BufOff HeldIn FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (PreT PostT Regs Blk2 chain1 chain1_get chain2 chain2_get get_ne top_sub
  add_add fkeep kept48 PPre PPost fin_post pair_pre blk1_of blk2_of PreS preS_eq)
open Rv64mc.Gen.Verifier.Layout.Flushes.StateDerived (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## The contract -/

/-- The buffer of the vector of 24-byte elements at `v` holds no bytes, or ends at or below `lo`. -/
def Below (m : MachineState) (v lo : Word) : Prop :=
  (vecCap m v).toNat = 0 ∨ (vecPtr m v).toNat + 24 * (vecCap m v).toNat ≤ lo.toNat

/-- **`npc` (`a1`) and `nfp` (`a2`) hold `fn` and `fp`**, in a region from some `lo` up to `NEXT` above both of
    `self`'s buffers. -/
def ArgsIn (env : Env) (fn fp : Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∃ lo : Word, lo.toNat ≤ (env.next m).toNat ∧ FormIn lo (env.next m) m (regs .x11) fn ∧
    FormIn lo (env.next m) m (regs .x12) fp ∧ Below m (regs .x10) lo ∧ Below m (regs .x10 + 24#64) lo

/-- **The functional precondition**: `PreT`, `self` holding `fl`, `npc` and `nfp` holding `fn` and `fp`. -/
def PreF (env : Env) (fl : Flushes) (fn fp : Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ FlushesIn env m (regs .x10) fl ∧ ArgsIn env fn fp regs m

/-- **The functional postcondition**: `PostT`, `self` holding `stateDerived fl 0 1 fn fp`. -/
def PostF (env : Env) (fl : Flushes) (fn fp : Form) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ FlushesIn env m' (regs .x10) (Model.FlushesRust.stateDerived fl 0 1 fn fp)

/-- **The functional total contract of `Flushes::state_derived`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl fn fp, HoldsT env p i need (PreF env fl fn fp) (PostF env fl fn fp) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl fn fp, HoldsW env p i need (PreF env fl fn fp) (PostF env fl fn fp) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun fl fn fp => (h fl fn fp).holds_abort_code

/-! ## Values across the body -/

/-- **The vector at `s` in `M` holds `fs`**, in a region ending at or below `B`, apart from both buffers of the
    `Flushes` at `a` in `m`. -/
def PushV (m M : MachineState) (a s : Word) (fs : List Form) (B : Nat) : Prop :=
  ∃ lo hi : Word, CoordsIn lo hi M s fs ∧ hi.toNat ≤ B ∧ BufOff m a lo hi ∧ BufOff m (a + 24#64) lo hi

/-- **Three `Form`s in a block of three headers** at `B`, named by the header `(3, B, 3)` at `h`, all in
    `[lo, hi)`. -/
theorem coords3 {M : MachineState} {h B lo hi : Word} {f0 f1 f2 : Form}
    (h0 : M.getMem h = 3#64) (h8 : M.getMem (h + 8#64) = B) (h16 : M.getMem (h + 16#64) = 3#64)
    (hl : lo.toNat ≤ B.toNat) (hh : B.toNat + 72 ≤ hi.toNat)
    (g0 : FormIn lo hi M B f0) (g1 : FormIn lo hi M (B + 24#64) f1) (g2 : FormIn lo hi M (B + 48#64) f2) :
    CoordsIn lo hi M h [f0, f1, f2] := by
  have := hi.isLt
  refine ⟨B, 3, ⟨by rw [vecPtr_eq, h8], by rw [vecCap_eq, h0], by rw [vecLen_eq, h16]; rfl, by simp,
    by norm_num, ⟨by simp only [List.length_cons, List.length_nil, Layouts.Vec.byteSize]; omega, fun k hk => ?_⟩⟩,
    .inr ⟨hl, by simp only [Layouts.Vec.byteSize]; omega⟩⟩
  simp only [List.length_cons, List.length_nil] at hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simpa using g0
  · exact g1
  · exact g2

/-- `BufOff` from `Below`. -/
theorem bufOff_of_below {m : MachineState} {v lo hi : Word} (h : Below m v lo) : BufOff m v lo hi := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (.inr h)

/-- `BufOff` read from a memory keeping the vector's header. -/
theorem bufOff_eq {m M : MachineState} {v lo hi : Word} (h : BufOff m v lo hi) (h0 : M.getMem v = m.getMem v)
    (h8 : M.getMem (v + 8#64) = m.getMem (v + 8#64)) : BufOff M v lo hi := by
  unfold BufOff at h ⊢
  rwa [vecCap_eq, vecPtr_eq, h0, h8, ← vecCap_eq, ← vecPtr_eq]

/-- A buffer of the entry's lies below `NEXT`, so below any `lo` at or above it. -/
theorem bufOff_of_vecT {m : MachineState} {v lo hi : Word} (hV : VecT env m v 24)
    (hl : (env.next m).toNat ≤ lo.toNat) : BufOff m v lo hi := by
  rcases vecT_bufCap hV with h | ⟨-, h, -⟩
  · exact .inl h
  · unfold Env.Live at h; exact .inr (.inr (by rw [Nat.mul_comm]; omega))

/-- **A `Flushes`' value is kept** by a memory agreeing below `NEXT` and on its 48 bytes, `NEXT` no lower. -/
theorem flushesIn_keep {m M : MachineState} {a : Word} {fl : Flushes} (hV1 : VecT env m a 24)
    (hV2 : VecT env m (a + 24#64) 24) (h : FlushesIn env m a fl) (hn : (env.next m).toNat ≤ (env.next M).toNat)
    (hk : ∀ x : Word, x.toNat < (env.next m).toNat → M.getMem x = m.getMem x)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → M.getMem b = m.getMem b) :
    FlushesIn env M a fl := by
  have hlt := vecT_lt hV1
  have hlt2 := vecT_lt hV2
  have e24 : (a + 24#64).toNat = a.toNat + 24 := toNat_add_ofNat (by omega)
  obtain ⟨w0, w8, w16, w24, w32, w40⟩ := kept48 (by omega) hs
  have a8 : a + 24#64 + 8#64 = a + 32#64 := add_add rfl
  have a16 : a + 24#64 + 16#64 = a + 40#64 := add_add rfl
  have ep1 : vecPtr M a = vecPtr m a := by rw [vecPtr_eq, vecPtr_eq, w8]
  have el1 : vecLen M a = vecLen m a := by rw [vecLen_eq, vecLen_eq, w16]
  have ep2 : vecPtr M (a + 24#64) = vecPtr m (a + 24#64) := by rw [vecPtr_eq, vecPtr_eq, a8, w32]
  have el2 : vecLen M (a + 24#64) = vecLen m (a + 24#64) := by rw [vecLen_eq, vecLen_eq, a16, w40]
  have held : ∀ (v : Word) (i : Nat) (fs : List Form), VecT env m v 24 → i < (vecLen m v).toNat →
      HeldIn env m a (vecPtr m v + BitVec.ofNat 64 (24 * i)) fs →
      HeldIn env M a (vecPtr m v + BitVec.ofNat 64 (24 * i)) fs := by
    intro v i fs hV hi hH
    obtain ⟨lo, hi', hc, hh, hA, hB⟩ := hH
    obtain ⟨eb, hb⟩ := FromElemVecFormT.buf_word hV hi
    refine ⟨lo, hi', coordsIn_move hc (fun j hj => hk _ ?_) fun x l1 l2 => hk x (by omega), by omega,
      bufOff_eq hA w0 w8, bufOff_eq hB w24 (by rw [a8]; exact w32)⟩
    have : 24 * i + 24 ≤ 24 * (vecLen m v).toNat := by omega
    rw [toNat_add_ofNat (by omega), eb]
    omega
  obtain ⟨f1, f2, f3, f4⟩ := h
  refine ⟨by rw [el1]; exact f1, by rw [el2]; exact f2, fun i hi => ?_, fun i hi => ?_⟩
  · rw [ep1]; exact held a i _ hV1 (by omega) (f3 i hi)
  · rw [ep2]; exact held (a + 24#64) i _ hV2 (by omega) (f4 i hi)

/-- `chain1`'s memory, for the entry's registers. -/
abbrev C1 (m3 : MachineState) (b top : Word) (regs : Reg → Word) : MachineState :=
  chain1 m3 b top (m3.getMem (regs .x11)) (m3.getMem (regs .x11 + 8#64)) (m3.getMem (regs .x11 + 16#64))
    (m3.getMem (regs .x12)) (m3.getMem (regs .x12 + 8#64)) (m3.getMem (regs .x12 + 16#64))

/-- **The pushed vector at instruction 34**: `[constant(1), npc, nfp]` at `top - 112` in `[lo, NEXT)`, apart from
    `self`'s buffers. -/
theorem blk1F {m m1 m3 : MachineState} {top ret b : Word} {regs R3 : Reg → Word} {f3 fn fp : Form}
    (hpre : PreT env regs m) (hA : ArgsIn env fn fp regs m) (h2 : regs .x2 = top) (hW : Windows env top m)
    (hstk : env.stackLimit.toNat + 112 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hS : env.Static m)
    (a1 : env.Frame (top + 18446744073709551504#64) (fun _ => False) (PairT.saved m top ret regs) m1)
    (a2 : (env.next m).toNat ≤ b.toNat) (a4 : b.toNat + (72#64).toNat = (env.next m1).toNat)
    (c1 : env.Frame (top + 18446744073709551504#64) (Term.Out R3 m1) m1 m3)
    (c2 : FormIn (env.next m1) (env.next m3) m3 b f3) (r3 : R3 .x10 = b) :
    PushV m (C1 m3 b top regs) (regs .x10) (top + 18446744073709551504#64) [f3, fn, fp]
      (env.next (C1 m3 b top regs)).toNat := by
  generalize hC : C1 m3 b top regs = C
  obtain ⟨⟨-, -, ⟨ha1, -⟩, -⟩, -, -, ⟨hn1, hn2⟩, ⟨hp1, hp2⟩, -, -, -, -⟩ := hpre
  obtain ⟨lo, hlo, gN, gP, bA, bB⟩ := hA
  rw [h2] at ha1 hn1 hp1
  have hlay := env.layout
  have hge := hW.next_ge
  have hE := hW.heapEnd_le
  have htl := hW.top_le
  have n3 := c1.1
  have x3 := c1.2.1
  simp only [BitVec.toNat_ofNat] at a4
  obtain ⟨S1, -, S3, -⟩ := PairT.saved_ok (top := top) (ret := ret) (regs := regs) (out := Tactic.F) (by omega) hnx hS
  have n1 := a1.1
  rw [S3] at n1
  obtain ⟨cg, c24, c32, c40, c48, c56, c64, s0, s8, s16⟩ := chain1_get (M := m3) (B := b) (top := top)
    (v0 := m3.getMem (regs .x11)) (v8 := m3.getMem (regs .x11 + 8#64)) (v16 := m3.getMem (regs .x11 + 16#64))
    (w0 := m3.getMem (regs .x12)) (w8 := m3.getMem (regs .x12 + 8#64)) (w16 := m3.getMem (regs .x12 + 16#64))
    (by omega) (by omega)
  simp only [C1] at hC
  rw [hC] at cg c24 c32 c40 c48 c56 c64 s0 s8 s16
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have o3 : ∀ x : Word, Term.Out R3 m1 x → (env.next m).toNat ≤ x.toNat ∧ x.toNat < (env.next m1).toNat :=
    fun x hx => by unfold Term.Out InRange at hx; rw [r3] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have F3 : env.Frame top Tactic.F m m3 := (S1.trans a1 (by rw [t112]; omega) fun _ h => h.elim).trans
    c1 (by rw [t112]; omega) fun x hx => .inr (.inl (by have := o3 x hx; rw [S3] at *; omega))
  have hnC : env.next C = env.next m3 := cg _ (by omega) (by omega)
  have k3 : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) → m3.getMem x = m.getMem x :=
    fun x hx => F3.2.2 x fun hw => by
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at hx; omega
      · exact hw
  have kC : ∀ x : Word, x.toNat < (env.next m).toNat → C.getMem x = m.getMem x := fun x hx => by
    rw [cg x (by omega) (by omega), k3 x (.inl hx)]
  have en : ∀ x : Word, ∀ k, k ≤ 16 → top.toNat ≤ x.toNat → x.toNat + 24 ≤ 0xc0000000 →
      m3.getMem (x + BitVec.ofNat 64 k) = m.getMem (x + BitVec.ofNat 64 k) := fun x k hk h1 h2 =>
    k3 _ (.inr (by rw [toNat_add_ofNat (by omega)]; omega))
  have eb : ∀ k, k ≤ 64 → (b + BitVec.ofNat 64 k).toNat = b.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have g0 : FormIn lo (env.next C) C b f3 := by
    refine formIn_mono (formIn_lo (formIn_keep c2 (fun j hj => cg _ ?_ ?_) fun x l1 l2 => cg x ?_ ?_) ?_) ?_
    · rw [eb _ (by omega)]; omega
    · rw [eb _ (by omega)]; omega
    · omega
    · omega
    · omega
    · rw [hnC]
  have mv : ∀ (a : Word) (f : Form) (d : Word), top.toNat ≤ a.toNat → a.toNat + 24 ≤ 0xc0000000 →
      FormIn lo (env.next m) m a f → C.getMem d = m3.getMem a → C.getMem (d + 8#64) = m3.getMem (a + 8#64) →
      C.getMem (d + 16#64) = m3.getMem (a + 16#64) → FormIn lo (env.next C) C d f := by
    intro a f d h1 h2 hf w0 w8 w16
    refine formIn_mono (formIn_move hf (fun j hj => ?_) fun x l1 l2 => kC x l2) (by rw [hnC]; exact F3.1)
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simpa [w0] using en a 0 (by omega) h1 h2
    · rw [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl, w8]; exact en a 8 (by omega) h1 h2
    · rw [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl, w16]; exact en a 16 (by omega) h1 h2
  have g1 := mv _ fn (b + 24#64) (by omega) (by omega) gN c24 (by rw [add_add rfl]; exact c32)
    (by rw [add_add rfl]; exact c40)
  have g2 := mv _ fp (b + 48#64) (by omega) (by omega) gP c48 (by rw [add_add rfl]; exact c56)
    (by rw [add_add rfl]; exact c64)
  exact ⟨lo, env.next C, coords3 s0 (by rw [add_add rfl]; exact s8) (by rw [add_add rfl]; exact s16) (by omega)
    (by rw [hnC]; omega) g0 g1 g2, Nat.le_refl _, bufOff_of_below bA, bufOff_of_below bB⟩

/-- **The values at instruction 53**: the pushed vector kept, below the second block `b`; `constant(1)`'s `Form`
    in `b` and the two `col`s' at `top - 88` and `top - 64`, each in `[b + 72, NEXT)`. -/
theorem blk2F {m M m1 m3 m4 m5 : MachineState} {top b : Word} {regs R3 R4 R5 : Reg → Word}
    {f3 f4 f5 : Form} {ps : List Form} (hW : Windows env top m)
    (hstk : env.stackLimit.toNat + 112 ≤ top.toNat) (hF : env.Frame top Tactic.F m M)
    (hP : PushV m M (regs .x10) (top + 18446744073709551504#64) ps (env.next M).toNat)
    (a1 : env.Frame (top + 18446744073709551504#64) (fun _ => False) M m1) (a2 : (env.next M).toNat ≤ b.toNat)
    (a4 : b.toNat + (72#64).toNat = (env.next m1).toNat)
    (c1 : env.Frame (top + 18446744073709551504#64) (Term.Out R3 m1) m1 m3)
    (c2 : FormIn (env.next m1) (env.next m3) m3 b f3)
    (d1 : env.Frame (top + 18446744073709551504#64) (Term.Out R4 m3) m3 m4)
    (d2 : FormIn (env.next m3) (env.next m4) m4 (top + 18446744073709551528#64) f4)
    (e1 : env.Frame (top + 18446744073709551504#64) (Term.Out R5 m4) m4 m5)
    (e2 : FormIn (env.next m4) (env.next m5) m5 (top + 18446744073709551552#64) f5)
    (r3 : R3 .x10 = b) (r4 : R4 .x10 = top + 18446744073709551528#64)
    (r5 : R5 .x10 = top + 18446744073709551552#64) :
    PushV m m5 (regs .x10) (top + 18446744073709551504#64) ps b.toNat ∧
      FormIn (b + 72#64) (env.next m5) m5 b f3 ∧
      FormIn (b + 72#64) (env.next m5) m5 (top + 18446744073709551528#64) f4 ∧
      FormIn (b + 72#64) (env.next m5) m5 (top + 18446744073709551552#64) f5 := by
  have hlay := env.layout
  have hge := hW.next_ge
  have hE := hW.heapEnd_le
  have htl := hW.top_le
  have hnM := hF.2.1
  have n1 := a1.1
  have n3 := c1.1
  have n4 := d1.1
  have n5 := e1.1
  have x5 := e1.2.1
  simp only [BitVec.toNat_ofNat] at a4
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t88 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have o3 : ∀ x : Word, Term.Out R3 m1 x → (env.next M).toNat ≤ x.toNat ∧ x.toNat < (env.next m1).toNat :=
    fun x hx => by unfold Term.Out InRange at hx; rw [r3] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have o4 : ∀ x : Word, Term.Out R4 m3 x → top.toNat - 88 ≤ x.toNat ∧ x.toNat < top.toNat - 64 :=
    fun x hx => by unfold Term.Out InRange at hx; rw [r4] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have o5 : ∀ x : Word, Term.Out R5 m4 x → top.toNat - 64 ≤ x.toNat ∧ x.toNat < top.toNat - 40 :=
    fun x hx => by unfold Term.Out InRange at hx; rw [r5] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have kAll : ∀ x : Word, (x.toNat < (env.next M).toNat ∨ (top.toNat - 112 ≤ x.toNat ∧ x.toNat < top.toNat - 88)) →
      m5.getMem x = M.getMem x := fun x hx => by
    have hna : x ≠ env.nextAddr := fun e => by rw [e] at hx; omega
    rw [fkeep e1 (by omega) (by omega) hna (fun h => by have := o5 x h; omega),
      fkeep d1 (by omega) (by omega) hna (fun h => by have := o4 x h; omega),
      fkeep c1 (by omega) (by omega) hna (fun h => by have := o3 x h; omega),
      fkeep a1 (by omega) (by omega) hna id]
  have k35 : ∀ x : Word, x.toNat < (env.next m3).toNat → m5.getMem x = m3.getMem x := fun x hx => by
    have hna : x ≠ env.nextAddr := fun e => by rw [e] at hx; omega
    rw [fkeep e1 (by omega) (by omega) hna (fun h => by have := o5 x h; omega),
      fkeep d1 (by omega) (by omega) hna (fun h => by have := o4 x h; omega)]
  have k45 : ∀ x : Word, (x.toNat < (env.next m4).toNat ∨ (top.toNat - 112 ≤ x.toNat ∧ x.toNat < top.toNat - 64)) →
      m5.getMem x = m4.getMem x := fun x hx => by
    have hna : x ≠ env.nextAddr := fun e => by rw [e] at hx; omega
    exact fkeep e1 (by omega) (by omega) hna (fun h => by have := o5 x h; omega)
  have e72 : (b + 72#64).toNat = b.toNat + 72 := toNat_add_ofNat (by omega)
  obtain ⟨lo, hi, hc, hh, hA, hB⟩ := hP
  refine ⟨⟨lo, hi, coordsIn_move hc (fun j hj => kAll _ (.inr ?_)) fun x l1 l2 => kAll x (.inl (by omega)),
    by omega, hA, hB⟩, ?_, ?_, ?_⟩
  · rw [toNat_add_ofNat (by omega), t112]; omega
  · refine formIn_mono (formIn_lo (formIn_keep c2 (fun j hj => k35 _ ?_) fun x l1 l2 => k35 x (by omega))
      (by omega)) (by omega)
    rw [toNat_add_ofNat (by omega)]; omega
  · refine formIn_mono (formIn_lo (formIn_keep d2 (fun j hj => k45 _ (.inr ?_)) fun x l1 l2 => k45 x (.inl
      (by omega))) (by omega)) (by omega)
    rw [toNat_add_ofNat (by omega), t88]; omega
  · exact formIn_lo e2 (by omega)

/-- **`pair`'s values at instruction 72**: `self` holding `fl`, the pushed vector at `top - 112` and the pulled one
    `[f3, f4, f5]` at `top - 64` held. -/
theorem pairF_pre {m M : MachineState} {top B : Word} {regs : Reg → Word} {fl : Flushes} {ps : List Form}
    {f3 f4 f5 : Form} (hpre : PreT env regs m) (h2 : regs .x2 = top) (hW : Windows env top m)
    (hstk : env.stackLimit.toNat + 112 ≤ top.toNat) (hF : env.Frame top Tactic.F m M) (hB : Blk2 env m M B top)
    (hFl : FlushesIn env m (regs .x10) fl) (hP : PushV m M (regs .x10) (top + 18446744073709551504#64) ps B.toNat)
    (q0 : FormIn (B + 72#64) (env.next M) M B f3)
    (q1 : FormIn (B + 72#64) (env.next M) M (top + 18446744073709551528#64) f4)
    (q2 : FormIn (B + 72#64) (env.next M) M (top + 18446744073709551552#64) f5) :
    FlushesIn env (chain2 M B top) (regs .x10) fl ∧
      HeldIn env (chain2 M B top) (regs .x10) (top + 18446744073709551504#64) ps ∧
      HeldIn env (chain2 M B top) (regs .x10) (top + 18446744073709551552#64) [f3, f4, f5] := by
  obtain ⟨⟨hV1, hV2, ⟨ha1, ha2⟩, -⟩, -, -⟩ := hpre
  obtain ⟨b1, -, b3, -⟩ := hB
  rw [h2] at ha1
  have hlay := env.layout
  have hge := hW.next_ge
  have htl := hW.top_le
  have hnM := hF.2.1
  have hmM := hF.1
  have hlt := vecT_lt hV1
  have hB' : B.toNat + 72 ≤ top.toNat - 112 := by omega
  obtain ⟨cg, c24, c32, c40, c48, c56, c64, s0, s8, s16⟩ := chain2_get (M := M) (by omega) hB'
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t88 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have kM : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) → M.getMem x = m.getMem x :=
    fun x hx => hF.2.2 x fun hw => by
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at hx; omega
      · exact hw
  have kC : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) →
      (chain2 M B top).getMem x = m.getMem x := fun x hx => by
    rw [cg x (by omega) (by omega), kM x hx]
  have hnC : env.next (chain2 M B top) = env.next M := cg _ (by omega) (by omega)
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e32 : (regs .x10 + 24#64 + 8#64).toNat = (regs .x10).toNat + 32 := by
    rw [add_add (d := 32#64) rfl]; exact toNat_add_ofNat (by omega)
  have w0 := kC (regs .x10) (.inr (by omega))
  have w8 := kC (regs .x10 + 8#64) (.inr (by omega))
  have w24 := kC (regs .x10 + 24#64) (.inr (by omega))
  have w32 := kC (regs .x10 + 24#64 + 8#64) (.inr (by omega))
  have e72 : (B + 72#64).toNat = B.toNat + 72 := toNat_add_ofNat (by omega)
  refine ⟨flushesIn_keep hV1 hV2 hFl (by rw [hnC]; exact hmM) (fun x hx => kC x (.inl hx))
    (fun x l1 l2 => kC x (.inr (by omega))), ?_, ?_⟩
  · obtain ⟨lo, hi, hc, hh, hA, hB⟩ := hP
    refine ⟨lo, hi, coordsIn_move hc (fun j hj => cg _ ?_ ?_) fun x l1 l2 => cg x (.inl (by omega)) (.inl ?_),
      by rw [hnC]; omega, bufOff_eq hA w0 w8, bufOff_eq hB w24 w32⟩
    · rw [toNat_add_ofNat (by omega), t112]; omega
    · rw [toNat_add_ofNat (by omega), t112]; omega
    · omega
  · have kT : KeepsIn M (chain2 M B top) (B + 72#64) (env.next M) := fun x l1 l2 => cg x (by omega) (by omega)
    have eB : ∀ k, k ≤ 16 → (B + BitVec.ofNat 64 k).toNat = B.toNat + k := fun k hk => toNat_add_ofNat (by omega)
    have g0 : FormIn (B + 72#64) (env.next M) (chain2 M B top) B f3 := by
      refine formIn_keep q0 (fun j hj => cg _ (.inl ?_) (.inl ?_)) kT
      all_goals rw [eB _ (by omega)]; omega
    have mv : ∀ (a d : Word) (f : Form), FormIn (B + 72#64) (env.next M) M a f →
        (chain2 M B top).getMem d = M.getMem a → (chain2 M B top).getMem (d + 8#64) = M.getMem (a + 8#64) →
        (chain2 M B top).getMem (d + 16#64) = M.getMem (a + 16#64) →
        FormIn B (env.next (chain2 M B top)) (chain2 M B top) d f := by
      intro a d f hf v0 v8 v16
      rw [hnC]
      refine formIn_lo (formIn_move hf (fun j hj => ?_) kT) (by omega)
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simpa using v0
      · exact v8
      · exact v16
    have G1 := mv _ (B + 24#64) f4 q1 c24 (by rw [add_add rfl, add_add rfl]; exact c32)
      (by rw [add_add rfl, add_add rfl]; exact c40)
    have G2 := mv _ (B + 48#64) f5 q2 c48 (by rw [add_add rfl, add_add rfl]; exact c56)
      (by rw [add_add rfl, add_add rfl]; exact c64)
    have G0 : FormIn B (env.next (chain2 M B top)) (chain2 M B top) B f3 := by
      rw [hnC]; exact formIn_lo g0 (by omega)
    refine ⟨B, env.next (chain2 M B top), coords3 s0 (by rw [add_add rfl]; exact s8)
      (by rw [add_add rfl]; exact s16) (Nat.le_refl _) (by rw [hnC]; omega) G0 G1 G2, Nat.le_refl _,
      bufOff_eq (bufOff_of_vecT hV1 (by omega)) w0 w8, bufOff_eq (bufOff_of_vecT hV2 (by omega)) w24 w32⟩

/-! ## The body, cut as `StateDerivedT`'s -/

/-- `pair`'s precondition with the values, sealed. -/
@[irreducible] def PPreF (env : Env) (fl : Flushes) (ps qs : List Form) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  PairFormT.PreT env regs m ∧ FlushesIn env m (regs .x10) fl ∧ HeldIn env m (regs .x10) (regs .x11) ps ∧
    HeldIn env m (regs .x10) (regs .x12) qs

/-- `pair`'s postcondition with the values, sealed. -/
@[irreducible] def PPostF (env : Env) (fl : Flushes) (ps qs : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PairFormT.PostT env regs m r' m' ∧ FlushesIn env m' (regs .x10) (Model.FlushesRust.pair fl ps qs)

/-- **`pair`'s two contracts as one.** -/
theorem pairF_of {p : Lprog (Op Reg) Reg} {i need : Nat} (h : PairFormT.SpecT env p i need)
    (h' : PairW.SpecF env p i need) (fl : Flushes) (ps qs : List Form) :
    HoldsT env p i need (PPreF env fl ps qs) (PPostF env fl ps qs) PairT.OutT AbortStop := by
  unfold PPreF PPostF
  exact Isa.TContract.mono (h.and_both (h' fl ps qs))
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hF, hA, hB⟩, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, ⟨hP, hP.1, hF, hA, hB⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨h1, h2⟩⟩, hc⟩ => ⟨⟨ha, hf, hs, ⟨h1, h2.2⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

theorem pPostF_post {fl : Flushes} {ps qs : List Form} {regs r' : Reg → Word} {m m' : MachineState}
    (h : PPostF env fl ps qs regs m r' m') : PPost env regs m r' m' := by
  unfold PPostF at h; unfold PPost; exact h.1

theorem pPostF_flushes {fl : Flushes} {ps qs : List Form} {regs r' : Reg → Word} {m m' : MachineState} {a : Word}
    (h : PPostF env fl ps qs regs m r' m') (ha : regs .x10 = a) :
    FlushesIn env m' a (Model.FlushesRust.pair fl ps qs) := by
  unfold PPostF at h; rw [← ha]; exact h.2

/-- The pulled vector's values. -/
abbrev qsV : List Form := [Model.constantRust 1, Model.colRust 0 0, Model.colRust 1 0]

set_option rv_sym.heap true in
/-- **From instruction 53 to the return**, with the values: `StateDerivedT.fin`. -/
theorem finF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {needP : Nat} {fl : Flushes} {fn fp : Form}
    (hpair : HoldsT env p L.pair.idx needP (PPreF env fl [Model.constantRust 1, fn, fp] qsV)
      (PPostF env fl [Model.constantRust 1, fn, fp] qsV) PairT.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env fl fn fp) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + 112 + needP ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (hFl : FlushesIn env m (regs .x10) fl) :
    ∀ R M, Regs top regs R → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      HeldT env M (regs .x10) (top + 18446744073709551504#64) → Blk2 env m M (R .x9) top →
      PushV m M (regs .x10) (top + 18446744073709551504#64) [Model.constantRust 1, fn, fp] (R .x9).toNat →
      FormIn (R .x9 + 72#64) (env.next M) M (R .x9) (Model.constantRust 1) →
      FormIn (R .x9 + 72#64) (env.next M) M (top + 18446744073709551528#64) (Model.colRust 0 0) →
      FormIn (R .x9 + 72#64) (env.next M) M (top + 18446744073709551552#64) (Model.colRust 1 0) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd hH hB hPV q0 q1 q2
  have b1 := hB.1
  have b2 := hB.2.1
  have b3 := hB.2.2.1
  have hlay := env.layout
  have hnM := hF.2.1
  have hge := hW.next_ge
  have hE := hW.heapEnd_le
  obtain ⟨v1, v2, v3⟩ := pairF_pre hpre h2 hW (by omega) hF hB hFl hPV q0 q1 q2
  clear hFl hPV q0 q1 q2
  rv_introT hR
  replace hpre : True → PreT env regs m := fun _ => hpre
  replace hH : True → HeldT env M (regs .x10) (top + 18446744073709551504#64) := fun _ => hH
  replace hB : True → Blk2 env m M (R .x9) top := fun _ => hB
  replace hsl : True → Slots M top ret regs := fun _ => hsl
  replace v1 : True → FlushesIn env (chain2 M (R .x9) top) (regs .x10) fl := fun _ => v1
  replace v2 : True → HeldIn env (chain2 M (R .x9) top) (regs .x10) (top + 18446744073709551504#64)
    [Model.constantRust 1, fn, fp] := fun _ => v2
  replace v3 : True → HeldIn env (chain2 M (R .x9) top) (regs .x10) (top + 18446744073709551552#64) qsV :=
    fun _ => v3
  rv_symT hp with [_hL] using [hpair]
  · unfold PPreF
    exact ⟨pair_pre (hpre trivial) h2 hW h16 (by omega) hF (hH trivial) (hB trivial) rfl rfl rfl rfl, v1 trivial,
      v2 trivial, v3 trivial⟩
  all_goals
    obtain ⟨⟨s1, s2, s3, s4, s5⟩, F2, hP⟩ :=
      fin_post (hpre trivial) h2 hW (by omega) hF (hsl trivial) (hB trivial) hret1_14 (pPostF_post hret1_16) rfl
  · exact s1
  · exact ⟨⟨rfl, s2, s3, s4, s5, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F2, hret1_15, hP _,
      pPostF_flushes hret1_16 rfl⟩

set_option rv_sym.heap true in
/-- **From instruction 34 to 53**, with the values: `StateDerivedT.mid`. -/
theorem midF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needC needP : Nat} {fl : Flushes} {fn fp : Form}
    (hal : HoldsT env p L.alloc.idx 0 AllocPre (AllocPost env) (Stop := AbortStop))
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0)
    (hpair : HoldsT env p L.pair.idx needP (PPreF env fl [Model.constantRust 1, fn, fp] qsV)
      (PPostF env fl [Model.constantRust 1, fn, fp] qsV) PairT.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env fl fn fp) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + 112 + needP ≤ top.toNat) (hstC : env.stackLimit.toNat + 112 + needC ≤ top.toNat)
    (hstK : env.stackLimit.toNat + 112 + Constant.need ≤ top.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hFl : FlushesIn env m (regs .x10) fl) :
    ∀ R M, Regs top regs R → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      HeldT env M (regs .x10) (top + 18446744073709551504#64) →
      (∀ x, InFoot M (top + 18446744073709551504#64) x → x.toNat < (env.next M).toNat) →
      PushV m M (regs .x10) (top + 18446744073709551504#64) [Model.constantRust 1, fn, fp] (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd hH hft hPV
  have hlay := env.layout
  have hnM := hF.2.1
  have hmM := hF.1
  have hge := hW.next_ge
  have hE := hW.heapEnd_le
  rv_introT hR
  replace hpre : True → PreT env regs m := fun _ => hpre
  replace hH : True → HeldT env M (regs .x10) (top + 18446744073709551504#64) := fun _ => hH
  replace hsl : True → Slots M top ret regs := fun _ => hsl
  replace hft : True → ∀ x, InFoot M (top + 18446744073709551504#64) x → x.toNat < (env.next M).toNat :=
    fun _ => hft
  replace hFl : True → FlushesIn env m (regs .x10) fl := fun _ => hFl
  replace hPV : True → PushV m M (regs .x10) (top + 18446744073709551504#64) [Model.constantRust 1, fn, fp]
    (env.next M).toNat := fun _ => hPV
  rv_symT hp stop [106] with [hL] using [hal, hconst 1, hcol, hpanic]
  obtain ⟨s5, F5, hH5, hB5⟩ := blk2_of (hpre trivial) h2 hW h16 (by omega) hF (hsl trivial) (hH trivial) (hft trivial)
    hret1_14 hret1_16 hret1_17 hret1_18 hret3_14 hret3_16 ⟨hret3_17, hret3_18⟩ hret4_14 hret4_16
    ⟨hret4_17, hret4_18⟩ hret5_14 hret5_16 ⟨hret5_17, hret5_18⟩ rfl rfl rfl
  obtain ⟨hP5, q0, q1, q2⟩ := blk2F hW (by omega) hF (hPV trivial) hret1_14 hret1_16 hret1_18 hret3_14 hret3_16
    hret4_14 hret4_16 hret5_14 hret5_16 rfl rfl rfl
  exact finF hp hL hpair hk hstop hstk hW h16 (hpre trivial) h2 (hFl trivial) _ _
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ s5 F5 hret5_15
    (by rw [hret5_19, hret4_19, hret3_19, hret1_19, hcd]) hH5 hB5 hP5 q0 q1 q2

/-- The functional precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreFS (env : Env) (fl : Flushes) (fn fp : Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env fl fn fp regs m

theorem preFS_eq {fl : Flushes} {fn fp : Form} : PreFS env fl fn fp = PreF env fl fn fp := by unfold PreFS; rfl

set_option rv_sym.heap true in
/-- **`Flushes::state_derived` returns `Model.FlushesRust.stateDerived`.** -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needP : Nat} (hnC : 112 + needC ≤ need) (hnK : 112 + Constant.need ≤ need)
    (hnP : 112 + needP ≤ need)
    (halloc : AllocSpecT env p L.alloc.idx 0) (hconst : ConstantAlT.specT env p L.constant.idx)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hpair : PairFormT.SpecT env p L.pair.idx needP)
    (hpairF : PairW.SpecF env p L.pair.idx needP) (hpanic : Aborts env p L.panicNounwindFmt.idx 0) :
    SpecF env p i need := by
  intro fl fn fp
  have hal' : HoldsT env p L.alloc.idx 0 AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  have hpair' := pairF_of hpair hpairF fl [Model.constantRust 1, fn, fp] qsV
  suffices h : HoldsT env p i need (PreFS env fl fn fp) (PostF env fl fn fp) OutT AbortStop by rwa [preFS_eq] at h
  rv_autoT hp stop [68] with [hL, hnC, hnK, hnP] using [hal', hconst 1, hpanic]
  all_goals
    have hP0 : PreF env fl fn fp regs m := by rw [← preFS_eq]; exact hpre_6
    have hP : PreT env regs m := hP0.1
    have hlay := env.layout
    have hA := hpre_8.nextAddr_ge
    have hE := hpre_8.heapEnd_le
    have hw1 : InWin env (regs .x11) 24 := hP.2.2.2.2.2.1.1.1
    have ha1 : (regs .x11).toNat % 8 = 0 := hP.2.2.2.2.2.1.1.2.1.2.1
    have hw2 : InWin env (regs .x12) 24 := hP.2.2.2.2.2.2.1.1.1
    have ha2 : (regs .x12).toNat % 8 = 0 := hP.2.2.2.2.2.2.1.1.2.1.2.1
    unfold InWin at hw1 hw2
    have e : ∀ x : Word, ∀ k, k ≤ 16 → x.toNat + 24 ≤ 0xc0000000 → (x + BitVec.ofNat 64 k).toNat = x.toNat + k :=
      fun x k hk hx => toNat_add_ofNat (by omega)
    have e18 := e (regs .x11) 8 (by omega) (by omega)
    have e116 := e (regs .x11) 16 (by omega) (by omega)
    have e28 := e (regs .x12) 8 (by omega) (by omega)
    have e216 := e (regs .x12) 16 (by omega) (by omega)
  all_goals try (apply inWindow_iff.2; first | (simp only [e18, e116, e28, e216]; omega) | omega)
  all_goals try (first | (simp only [e18, e116, e28, e216]; omega) | omega)
  obtain ⟨s1, F1, S1, H1⟩ := blk1_of hP hpre_2 hpre_8 hpre_7 (by omega) hpre_5 hpre_4 hret1_14 hret1_16 hret1_17
    hret1_18 hret3_14 hret3_16 ⟨hret3_17, hret3_18⟩ hret3_15 rfl
  have hPV := blk1F hP hP0.2.2 hpre_2 hpre_8 (by omega) hpre_5 hpre_4 hret1_14 hret1_16 hret1_18 hret3_14 hret3_16 rfl
  refine midF hp hL hal' (hconst := hconst) hcol hpanic hpair' hk hstop (by omega) (by omega) (by omega) hpre_8
    hpre_7 hP hpre_2 hP0.2.1 _ _ ?_ s1 F1 S1 ?_ H1 (fun x hx => VecFormT.foot_lt H1.1 hx) hPV
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [MachineState.code_setMem, hret3_19, hret1_19]

end Rv64mc.Proof.Layout.StateDerivedF

/-- info: 'Rv64mc.Proof.Layout.StateDerivedF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.StateDerivedF.totalF
