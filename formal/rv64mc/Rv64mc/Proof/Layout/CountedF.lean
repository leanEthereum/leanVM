/-
  Rv64mc.Proof.Layout.CountedF

  `Flushes::counted(&mut self, a, form, col, b)` returns `Model.FlushesRust.counted`: `CountedT`'s total contract
  with `self` holding `fl` (`PairW.FlushesIn`), `a`, `form` and `b` holding `pre`, `counter` and `suffix`, every
  buffer below `NEXT` (`ArgsV`), in its precondition, and `self` holding `counted fl pre counter col suffix` in its
  postcondition (`col` the value of `a3`). The proof is `CountedT`'s three parts with `concat` and
  `pair` taken by their functional contracts (`ConcatFormF`, `PairW`): the pushed vector `pre ++ [counter] ++ suffix`
  at `top - 192` and the pulled one `pre ++ [col(col, 0)] ++ suffix` at `top - 168` are fresh, so held in regions
  above both of `self`'s buffers.

  ## Main definitions

  * `ArgsV`, `PreF`, `PostF`, `SpecF`, `specW`, `CPreF`, `CPostF`, `psV`, `qsV`

  ## Main results

  * `pre_call1F`, `pre_call2F`, `pairF_vals`, `finF`, `midF`, `totalF`
-/

import Rv64mc.Proof.Layout.CountedT
import Rv64mc.Proof.Layout.ConcatFormF
import Rv64mc.Proof.Layout.StateDerivedF

namespace Rv64mc.Proof.Layout.CountedF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Layout.FormReprT (FormT vecT_lt)
open Rv64mc.Proof.Layout.PairT (FlushesT OutT)
open Rv64mc.Proof.Layout.PairFormT (HeldT vecT_bufCap)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.ConcatFormT (SliceFT keepM)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn CoordsIn coordsIn_move formIn_move formIn_keep)
open Rv64mc.Proof.Layout.AddScaledVals (formIn_mono)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV SlicesV sliceV_keep formIn_lo)
open Rv64mc.Proof.Layout.PairW (BufOff HeldIn FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedF (flushesIn_keep bufOff_of_vecT PPreF PPostF pairF_of pPostF_post
  pPostF_flushes)
open Rv64mc.Proof.Layout.CountedT
open Rv64mc.Gen.Verifier.Layout.Flushes.Counted (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **`a` (`a1`, two `Form`s), `form` (`a2`) and `b` (`a4`, `a5`) hold `pre`, `counter` and `suffix`**, every
    buffer below `NEXT`. -/
def ArgsV (env : Env) (pre : List Form) (counter : Form) (suffix : List Form) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SliceV env m (regs .x11) 2#64 pre ∧ FormIn 0#64 (env.next m) m (regs .x12) counter ∧
    SliceV env m (regs .x14) (regs .x15) suffix

/-- **The functional precondition**: `PreT`, `self` holding `fl`, the arguments holding `pre`, `counter`,
    `suffix`. -/
def PreF (env : Env) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreT env regs m ∧ FlushesIn env m (regs .x10) fl ∧ ArgsV env pre counter suffix regs m

/-- **The functional postcondition**: `StateDerivedT.PostT`, `self` holding `counted fl pre counter col suffix`. -/
def PostF (env : Env) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  StateDerivedT.PostT env regs m r' m' ∧
    FlushesIn env m' (regs .x10) (Model.FlushesRust.counted fl pre counter (regs .x13).toNat suffix)

/-- **The functional total contract of `Flushes::counted`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl pre counter suffix, HoldsT env p i need (PreF env fl pre counter suffix) (PostF env fl pre counter suffix)
    OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl pre counter suffix, HoldsW env p i need (PreF env fl pre counter suffix) (PostF env fl pre counter suffix)
    OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun fl pre counter suffix => (h fl pre counter suffix).holds_abort_code

/-! ## Values across the body -/

/-- A held vector's region with a larger end. -/
theorem coordsIn_mono {lo hi hi' a : Word} {M : MachineState} {fs : List Form} (h : CoordsIn lo hi M a fs)
    (hh : hi.toNat ≤ hi'.toNat) : CoordsIn lo hi' M a fs := by
  obtain ⟨q, cap, hv, hb⟩ := h
  refine ⟨q, cap, ⟨hv.ptr_eq, hv.cap_eq, hv.len_eq, hv.len_le, hv.cap_lt, hv.elems.1,
    fun k hk => formIn_mono (hv.elems.2 k hk) hh⟩, ?_⟩
  rcases hb with hb | ⟨hb1, hb2⟩
  · exact .inl hb
  · exact .inr ⟨hb1, by omega⟩

/-- A held vector's region with a lower start. -/
theorem coordsIn_lo {lo lo' hi a : Word} {M : MachineState} {fs : List Form} (h : CoordsIn lo hi M a fs)
    (hl : lo'.toNat ≤ lo.toNat) : CoordsIn lo' hi M a fs := by
  obtain ⟨q, cap, hv, hb⟩ := h
  refine ⟨q, cap, ⟨hv.ptr_eq, hv.cap_eq, hv.len_eq, hv.len_le, hv.cap_lt, hv.elems.1,
    fun k hk => formIn_lo (hv.elems.2 k hk) hl⟩, ?_⟩
  rcases hb with hb | ⟨hb1, hb2⟩
  · exact .inl hb
  · exact .inr ⟨by omega, hb2⟩

/-- **A slice's values kept and widened**: from the entry `m` to `M`, which agrees below `NEXT` at entry and at or
    above `top`. -/
theorem sliceV_mono {m M : MachineState} {top q l : Word} {fs : List Form} (hs : SliceFT env m top q l)
    (hv : SliceV env m q l fs)
    (hkM : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) → M.getMem x = m.getMem x)
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : SliceV env M q l fs :=
  ⟨hv.1, (sliceV_keep hs hv hkM).1, fun k hk => formIn_mono ((sliceV_keep hs hv hkM).2 k hk) hn⟩

/-- **One `Form` at `a` as a slice of length one.** -/
theorem sliceV_one {M : MachineState} {a : Word} {f : Form} (ha : a.toNat + 24 < 2 ^ 64)
    (h : FormIn 0#64 (env.next M) M a f) : SliceV env M a 1#64 [f] :=
  ⟨rfl, by simpa using ha, fun k hk => by
    have : k = 0 := by simpa using hk
    subst this
    simpa using h⟩

/-- **`concat`'s slices**, from the array at `top - 144` holding `(q0, l0, q1, l1, q2, l2)`. -/
theorem slicesV_of {M : MachineState} {top q0 l0 q1 l1 q2 l2 : Word} {R : Reg → Word} {fs0 fs1 fs2 : List Form}
    (r11 : R .x11 = top + 18446744073709551472#64)
    (g0 : M.getMem (top + 18446744073709551472#64) = q0) (g8 : M.getMem (top + 18446744073709551480#64) = l0)
    (g16 : M.getMem (top + 18446744073709551488#64) = q1) (g24 : M.getMem (top + 18446744073709551496#64) = l1)
    (g32 : M.getMem (top + 18446744073709551504#64) = q2) (g40 : M.getMem (top + 18446744073709551512#64) = l2)
    (s0 : SliceV env M q0 l0 fs0) (s1 : SliceV env M q1 l1 fs1) (s2 : SliceV env M q2 l2 fs2) :
    SlicesV env fs0 fs1 fs2 R M := by
  have a8 : top + 18446744073709551472#64 + 8#64 = top + 18446744073709551480#64 := by rw [BitVec.add_assoc]; rfl
  have a16 : top + 18446744073709551472#64 + 16#64 = top + 18446744073709551488#64 := by rw [BitVec.add_assoc]; rfl
  have a24 : top + 18446744073709551472#64 + 24#64 = top + 18446744073709551496#64 := by rw [BitVec.add_assoc]; rfl
  have a32 : top + 18446744073709551472#64 + 32#64 = top + 18446744073709551504#64 := by rw [BitVec.add_assoc]; rfl
  have a40 : top + 18446744073709551472#64 + 40#64 = top + 18446744073709551512#64 := by rw [BitVec.add_assoc]; rfl
  unfold SlicesV
  rw [r11, g0, a8, g8, a16, g16, a24, g24, a32, g32, a40, g40]
  exact ⟨s0, s1, s2⟩

/-- Reads through stores at other addresses, by `omega` over the context's facts about the addresses. -/
local macro "rd" : tactic => `(tactic| repeat (first
  | rw [MachineState.getMem_setMem_eq]
  | rw [MachineState.getMem_setMem_ne (fun h => by have h' := congrArg BitVec.toNat h; omega)]))

/-- `concat`'s functional precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def CPreF (env : Env) (fs0 fs1 fs2 : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  ConcatFormF.PreF env fs0 fs1 fs2 regs m

/-- `concat`'s functional postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def CPostF (env : Env) (fs0 fs1 fs2 : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  ConcatFormF.PostF env fs0 fs1 fs2 regs m r' m'

theorem c_specF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ConcatFormF.SpecF env p i need)
    (fs0 fs1 fs2 : List Form) :
    HoldsT env p i need (CPreF env fs0 fs1 fs2) (CPostF env fs0 fs1 fs2) SretVecOut AbortStop := by
  unfold CPreF CPostF; exact h fs0 fs1 fs2

theorem cPostF_post {fs0 fs1 fs2 : List Form} {R r : Reg → Word} {M M' : MachineState}
    (h : CPostF env fs0 fs1 fs2 R M r M') : CPost env R M r M' := by
  unfold CPostF at h; unfold CPost; exact h.1

theorem cPostF_val {fs0 fs1 fs2 : List Form} {R r : Reg → Word} {M M' : MachineState}
    (h : CPostF env fs0 fs1 fs2 R M r M') : CoordsIn (env.next M) (env.next M') M' (R .x10) (fs0 ++ fs1 ++ fs2) := by
  unfold CPostF at h; exact h.2

/-- **`concat`'s functional precondition at its first call**: the arguments' values moved into the frame. -/
theorem pre_call1F {m : MachineState} {top ret : Word} {regs R : Reg → Word} {pre suffix : List Form}
    {counter : Form} (hP : PreT env regs m) (hA : ArgsV env pre counter suffix regs m)
    (h2 : regs .x2 = top) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (r2 : R .x2 = top + 18446744073709551424#64) (r10 : R .x10 = top + 18446744073709551424#64)
    (r11 : R .x11 = top + 18446744073709551472#64) :
    CPreF env pre [counter] suffix R (chainA m top ret regs) := by
  have hT := pre_call1 (ret := ret) hP h2 hW h16 hlim hnx r2 r10 r11
  unfold CPre at hT
  unfold CPreF ConcatFormF.PreF
  refine ⟨hT, ?_⟩
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e88, e96, e104, e112, e120, e128, e136, e144, -, -⟩ :=
    offs (top := top) (by omega)
  obtain ⟨hFA, -, -⟩ := chainA_ok (ret := ret) (regs := regs) hlim hnx
  have kA := keepM (by omega) hFA
  have hw12 := hP.2.2.2.2.2.1.1.1
  have hso := hP.2.2.2.2.1
  unfold InWin at hw12
  unfold StackObj at hso
  rw [h2] at hso
  simp only [Layouts.Vec.byteSize] at hw12
  have x8 : (regs .x12 + 8#64).toNat = (regs .x12).toNat + 8 := toNat_add_ofNat (by omega)
  have x16 : (regs .x12 + 16#64).toNat = (regs .x12).toNat + 16 := toNat_add_ofNat (by omega)
  obtain ⟨v0, vc, v2⟩ := hA
  obtain ⟨-, -, -, sa, -, -, sb⟩ := hP
  rw [h2] at sa sb
  have hc : FormIn 0#64 (env.next (chainA m top ret regs)) (chainA m top ret regs) (top + 18446744073709551520#64)
      counter := by
    refine formIn_mono (formIn_move vc (fun j hj => ?_) fun x _ h2 => kA x (.inl h2)) hFA.1
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · show (chainA m top ret regs).getMem (top + 18446744073709551520#64 + 0#64) = m.getMem (regs .x12 + 0#64)
      rw [BitVec.add_zero, BitVec.add_zero]
      unfold chainA; rd
      rw [saved_get (by omega) (.inr (by omega))]
    · show (chainA m top ret regs).getMem (top + 18446744073709551520#64 + 8#64) = m.getMem (regs .x12 + 8#64)
      rw [show top + 18446744073709551520#64 + 8#64 = top + 18446744073709551528#64 by rw [BitVec.add_assoc]; rfl]
      unfold chainA; rd
      rw [saved_get (by omega) (.inr (by omega))]
    · show (chainA m top ret regs).getMem (top + 18446744073709551520#64 + 16#64) = m.getMem (regs .x12 + 16#64)
      rw [show top + 18446744073709551520#64 + 16#64 = top + 18446744073709551536#64 by rw [BitVec.add_assoc]; rfl]
      unfold chainA; rd
      rw [saved_get (by omega) (.inr (by omega))]
  refine slicesV_of r11 ?_ ?_ ?_ ?_ ?_ ?_ (sliceV_mono sa v0 kA hFA.1) (sliceV_one (by omega) hc)
    (sliceV_mono sb v2 kA hFA.1)
  all_goals (unfold chainA; rd)

/-- **`concat`'s functional precondition at its second call**, `col`'s `Form` at `top - 96`. -/
theorem pre_call2F {m M : MachineState} {top : Word} {regs R : Reg → Word} {pre suffix : List Form} {cf : Form}
    (hP : PreT env regs m) (hv0 : SliceV env m (regs .x11) 2#64 pre) (hv2 : SliceV env m (regs .x14) (regs .x15) suffix)
    (h2 : regs .x2 = top) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (hF : env.Frame top Tactic.F m M)
    (hf : FormT env M (top + 18446744073709551520#64))
    (hcf : FormIn 0#64 (env.next M) M (top + 18446744073709551520#64) cf)
    (r2 : R .x2 = top + 18446744073709551424#64) (r10 : R .x10 = top + 18446744073709551448#64)
    (r11 : R .x11 = top + 18446744073709551472#64) : CPreF env pre [cf] suffix R (chainB M top regs) := by
  have hT := pre_call2 hP h2 hW h16 hlim hF hf r2 r10 r11
  unfold CPre at hT
  unfold CPreF ConcatFormF.PreF
  refine ⟨hT, ?_⟩
  have hlay := env.layout
  have htl := hW.top_le
  have hna := hW.nextAddr_ge
  have hx := hF.2.1
  have hm := hF.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, e96, e104, e112, e120, e128, e136, e144, e168, -⟩ :=
    offs (top := top) (by omega)
  have hnB : env.next (chainB M top regs) = env.next M := chainB_get (by omega) (.inl (by omega))
  have kB : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) →
      (chainB M top regs).getMem x = m.getMem x := fun x hx' => by
    rw [chainB_get (by omega) (by rcases hx' with h | h <;> [left; right] <;> omega), keepM (by omega) hF x hx']
  have hn : (env.next m).toNat ≤ (env.next (chainB M top regs)).toNat := by rw [hnB]; exact hF.1
  obtain ⟨-, -, -, sa, -, -, sb⟩ := hP
  rw [h2] at sa sb
  have hcB : FormIn 0#64 (env.next (chainB M top regs)) (chainB M top regs) (top + 18446744073709551520#64) cf := by
    rw [hnB]
    refine formIn_keep hcf (fun j hj => chainB_get (by omega) (.inr ?_)) fun x _ h2 => chainB_get (by omega)
      (.inl (by omega))
    rw [toNat_add_ofNat (by omega)]; omega
  refine slicesV_of r11 ?_ ?_ ?_ ?_ ?_ ?_ (sliceV_mono sa hv0 kB hn) (sliceV_one (by omega) hcB)
    (sliceV_mono sb hv2 kB hn)
  all_goals (unfold chainB; rd)

/-- **`pair`'s values at its call** (template step 53): `self` holding `fl`, the pushed and pulled vectors at
    `top - 192` and `top - 168` held, their regions above `self`'s buffers. -/
theorem pairF_vals {m M : MachineState} {top : Word} {regs : Reg → Word} {fl : Flushes} {ps qs : List Form}
    (hP : PreT env regs m) (h2 : regs .x2 = top) (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (hF : env.Frame top Tactic.F m M)
    (hFl : FlushesIn env m (regs .x10) fl)
    (c1 : CoordsIn (env.next m) (env.next M) M (top + 18446744073709551424#64) ps)
    (c2 : CoordsIn (env.next m) (env.next M) M (top + 18446744073709551448#64) qs) :
    FlushesIn env M (regs .x10) fl ∧ HeldIn env M (regs .x10) (top + 18446744073709551424#64) ps ∧
      HeldIn env M (regs .x10) (top + 18446744073709551448#64) qs := by
  obtain ⟨⟨hV1, hV2, ⟨ha1, ha2⟩, -⟩, -, -⟩ := hP
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  have hlt := vecT_lt hV1
  have kM := keepM (by omega) hF
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e32 : (regs .x10 + 24#64 + 8#64).toNat = (regs .x10).toNat + 32 := by
    rw [StateDerivedT.add_add (d := 32#64) rfl]; exact toNat_add_ofNat (by omega)
  have w0 := kM (regs .x10) (.inr (by omega))
  have w8 := kM (regs .x10 + 8#64) (.inr (by omega))
  have w24 := kM (regs .x10 + 24#64) (.inr (by omega))
  have w32 := kM (regs .x10 + 24#64 + 8#64) (.inr (by omega))
  have hA := StateDerivedF.bufOff_eq (bufOff_of_vecT (hi := env.next M) hV1 (Nat.le_refl _)) w0 w8
  have hB := StateDerivedF.bufOff_eq (bufOff_of_vecT (hi := env.next M) hV2 (Nat.le_refl _)) w24 w32
  exact ⟨flushesIn_keep hV1 hV2 hFl hF.1 (fun x hx => kM x (.inl hx)) (fun x l1 l2 => kM x (.inr (by omega))),
    ⟨env.next m, env.next M, c1, Nat.le_refl _, hA, hB⟩, ⟨env.next m, env.next M, c2, Nat.le_refl _, hA, hB⟩⟩

/-- The pushed vector's values. -/
abbrev psV (pre : List Form) (counter : Form) (suffix : List Form) : List Form := pre ++ [counter] ++ suffix

/-- The pulled vector's values. -/
abbrev qsV (pre : List Form) (c : Nat) (suffix : List Form) : List Form := pre ++ [Model.colRust c 0] ++ suffix

set_option rv_sym.heap true in
/-- **From the second `concat`'s return** (instruction 98), with the values: `CountedT.fin`. -/
theorem finF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {needP : Nat} {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs : Reg → Word}
    (hpair : HoldsT env p L.pair.idx needP (PPreF env fl (psV pre counter suffix) (qsV pre (regs .x13).toNat suffix))
      (PPostF env fl (psV pre counter suffix) (qsV pre (regs .x13).toNat suffix)) PairT.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env fl pre counter suffix) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + 192 + needP ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hP : True → PreT env regs m) (hFl : True → FlushesIn env m (regs .x10) fl) :
    ∀ R M, Regs top regs R → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      NewV env m M (top + 18446744073709551424#64) → NewV env m M (top + 18446744073709551448#64) →
      CoordsIn (env.next m) (env.next M) M (top + 18446744073709551424#64) (psV pre counter suffix) →
      CoordsIn (env.next m) (env.next M) M (top + 18446744073709551448#64) (qsV pre (regs .x13).toNat suffix) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd v1 v2 c1 c2
  have hnM := hF.2.1
  obtain ⟨w1, w2, w3⟩ := pairF_vals (hP trivial) h2 hW (by omega) hF (hFl trivial) c1 c2
  clear c1 c2
  rv_introT hR
  replace hsl : True → Slots M top ret regs := fun _ => hsl
  replace v1 : True → NewV env m M (top + 18446744073709551424#64) := fun _ => v1
  replace v2 : True → NewV env m M (top + 18446744073709551448#64) := fun _ => v2
  replace w1 : True → FlushesIn env M (regs .x10) fl := fun _ => w1
  replace w2 : True → HeldIn env M (regs .x10) (top + 18446744073709551424#64) (psV pre counter suffix) :=
    fun _ => w2
  replace w3 : True → HeldIn env M (regs .x10) (top + 18446744073709551448#64)
    (qsV pre (regs .x13).toNat suffix) := fun _ => w3
  rv_symT hp with [_hL] using [hpair]
  · unfold PPreF
    exact ⟨pair_pre (hP trivial) h2 hW h16 (by omega) hF (v1 trivial) (v2 trivial) rfl rfl rfl rfl, w1 trivial,
      w2 trivial, w3 trivial⟩
  all_goals
    obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩, F2, hPo⟩ :=
      fin_post (hP trivial) h2 hW (by omega) hF (hsl trivial) hret1_14 (pPostF_post hret1_16) rfl
  · exact s1
  · exact ⟨⟨rfl, s2, s3, s4, s5, s6, s7, s8, s9, rfl, rfl, rfl, rfl⟩, F2, hret1_15, hPo _,
      pPostF_flushes hret1_16 rfl⟩

set_option rv_sym.heap true in
/-- **From the first `concat`'s return** (instruction 68), with the values: `CountedT.mid`. -/
theorem midF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needL : Nat} (hnC : 192 + needC ≤ need) (hnL : 192 + needL ≤ need)
    (hc' : ∀ fs0 fs1 fs2, HoldsT env p L.concat.idx needC (CPreF env fs0 fs1 fs2) (CPostF env fs0 fs1 fs2)
      SretVecOut AbortStop)
    (hcol : ColAlT.colSpecT env p L.col.idx needL)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {pre suffix : List Form} {counter : Form}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hP : True → PreT env regs m)
    (hv0 : True → SliceV env m (regs .x11) 2#64 pre) (hv2 : True → SliceV env m (regs .x14) (regs .x15) suffix)
    (hfin : ∀ R M, Regs top regs R → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M →
      M.code = m.code → NewV env m M (top + 18446744073709551424#64) →
      NewV env m M (top + 18446744073709551448#64) →
      CoordsIn (env.next m) (env.next M) M (top + 18446744073709551424#64) (psV pre counter suffix) →
      CoordsIn (env.next m) (env.next M) M (top + 18446744073709551448#64) (qsV pre (regs .x13).toNat suffix) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Regs top regs R → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      NewV env m M (top + 18446744073709551424#64) →
      CoordsIn (env.next m) (env.next M) M (top + 18446744073709551424#64) (psV pre counter suffix) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd hV1 hC1
  have hlay := env.layout
  have htl := hW.top_le
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  replace hsl : True → Slots M top ret regs := fun _ => hsl
  replace hV1 : True → NewV env m M (top + 18446744073709551424#64) := fun _ => hV1
  replace hC1 : True → CoordsIn (env.next m) (env.next M) M (top + 18446744073709551424#64)
    (psV pre counter suffix) := fun _ => hC1
  rv_introT hR
  rv_symT hp stop [98] with [hL, hnC, hnL] using [hcol, hc' pre [Model.colRust (regs .x13).toNat 0] suffix]
  all_goals
    obtain ⟨e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e88, e96, e104, e112, e120, e128, e136, e144, e168,
      e192⟩ := offs (top := top) (by omega)
    obtain ⟨hF1, hsl1, kb1, ka1⟩ := thru hW hlim hF (hsl trivial) hret1_14 fun x hx => by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hx
      omega
  · have hf1 : FormT env m1 (top + 18446744073709551520#64) :=
      TermAlT.formT_of hret1_16 ⟨hret1_17, hret1_18⟩ (by have := hW.next_ge; have := hF.1; omega) (Nat.le_refl _)
        hret1_14.2.1 hW.heapEnd_le (.inr ⟨by omega, by omega⟩) (by omega)
    have hcf : FormIn 0#64 (env.next m1) m1 (top + 18446744073709551520#64) (Model.colRust (regs .x13).toNat 0) :=
      formIn_lo hret1_16 (by simp)
    refine pre_call2F (hP trivial) (hv0 trivial) (hv2 trivial) h2 hW h16 hlim hF1 hf1 hcf ?_ ?_ ?_ <;> rfl
  · have hnB : env.next (chainB m1 top regs) = env.next m1 := chainB_get (by omega) (.inl (by
      have := hW.nextAddr_ge; omega))
    have hFB := chainB_frame (regs := regs) hlim hF1
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := hsl1
    have hslB : Slots (chainB m1 top regs) top ret regs :=
      ⟨by rw [chainB_get (by omega) (.inr (by omega)), t1], by rw [chainB_get (by omega) (.inr (by omega)), t2],
        by rw [chainB_get (by omega) (.inr (by omega)), t3], by rw [chainB_get (by omega) (.inr (by omega)), t4],
        by rw [chainB_get (by omega) (.inr (by omega)), t5], by rw [chainB_get (by omega) (.inr (by omega)), t6],
        by rw [chainB_get (by omega) (.inr (by omega)), t7], by rw [chainB_get (by omega) (.inr (by omega)), t8],
        by rw [chainB_get (by omega) (.inr (by omega)), t9]⟩
    obtain ⟨hF2, hsl2, kb2, ka2⟩ := thru (M := chainB m1 top regs) hW hlim hFB hslB hret2_14 fun x hx => by
      unfold SretVecOut InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Vec.byteSize] at hx
      omega
    have hx1 := hret1_14.2.1
    have hk1 : ∀ b : Word, top.toNat - 192 ≤ b.toNat → b.toNat < top.toNat - 168 → m1.getMem b = M.getMem b :=
      fun b l1 l2 => ka1 b (by omega) fun hb => by
        unfold Spec.Layout.Term.Out InRange at hb
        simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hb
        omega
    have hk2 : ∀ b : Word, top.toNat - 192 ≤ b.toNat → b.toNat < top.toNat - 168 →
        m2.getMem b = (chainB m1 top regs).getMem b :=
      fun b l1 l2 => ka2 b (by omega) fun hb => by
        unfold SretVecOut InRange at hb
        simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Vec.byteSize] at hb
        omega
    have v1 : NewV env m m2 (top + 18446744073709551424#64) := by
      have w1 := (hV1 trivial).keep hret1_14.1 (fun b l1 l2 => hk1 b (by omega) (by omega)) fun x l1 l2 => kb1 x l2
      have w2 := w1.keep (M' := chainB m1 top regs) (by rw [hnB]) (fun b l1 l2 => chainB_get (by omega)
        (.inl (by omega))) fun x l1 l2 => chainB_get (by omega) (.inl (by omega))
      exact w2.keep hret2_14.1 (fun b l1 l2 => hk2 b (by omega) (by omega)) fun x l1 l2 => kb2 x l2
    have hn1 : (env.next M).toNat ≤ (env.next (chainB m1 top regs)).toNat := by rw [hnB]; exact hret1_14.1
    have hM1 := hret1_14.1
    have hnM := hF.2.1
    have hmM := hF.1
    have c1 : CoordsIn (env.next m) (env.next m2) m2 (top + 18446744073709551424#64) (psV pre counter suffix) := by
      refine coordsIn_mono (coordsIn_move (hC1 trivial) (fun j hj => ?_) fun x l1 l2 => ?_)
        (hn1.trans hret2_14.1)
      · have ej : (top + 18446744073709551424#64 + BitVec.ofNat 64 (8 * j)).toNat = top.toNat - 192 + 8 * j := by
          rw [toNat_add_ofNat (by omega), e192]
        rw [hk2 _ (by omega) (by omega), chainB_get (by omega) (.inl (by omega)), hk1 _ (by omega) (by omega)]
      · rw [kb2 x (by omega), chainB_get (by omega) (.inl (by omega)), kb1 x l2]
    have v2 := newV_of (m := m) (cPostF_post hret2_16) (by
      have := hF.1; have := hret1_14.1; have h' := hnB; unfold chainB at h'; rw [h']; omega)
    have c2 : CoordsIn (env.next m) (env.next m2) m2 (top + 18446744073709551448#64)
        (qsV pre (regs .x13).toNat suffix) :=
      coordsIn_lo (cPostF_val hret2_16) (by have h' := hnB; unfold chainB at h'; rw [h']; omega)
    exact hfin _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl2 hF2 hret2_15
      (by rw [hret2_17]; simp only [MachineState.code_setMem]; rw [hret1_19, hcd]) v1 v2 c1 c2

/-- The functional precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreFS (env : Env) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env fl pre counter suffix regs m

theorem preFS_eq {fl : Flushes} {pre : List Form} {counter : Form} {suffix : List Form} :
    PreFS env fl pre counter suffix = PreF env fl pre counter suffix := by unfold PreFS; rfl

set_option rv_sym.heap true in
/-- **`Flushes::counted` returns `Model.FlushesRust.counted`.** -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needL needP : Nat} (hnC : 192 + needC ≤ need) (hnL : 192 + needL ≤ need) (hnP : 192 + needP ≤ need)
    (hcat : ConcatFormF.SpecF env p L.concat.idx needC) (hcol : ColAlT.colSpecT env p L.col.idx needL)
    (hpr : PairFormT.SpecT env p L.pair.idx needP) (hpw : PairW.SpecF env p L.pair.idx needP) :
    SpecF env p i need := by
  intro fl pre counter suffix
  have hc' := c_specF hcat
  have hc1 := hc' pre [counter] suffix
  suffices h : HoldsT env p i need (PreFS env fl pre counter suffix) (PostF env fl pre counter suffix) OutT
      AbortStop by rwa [preFS_eq] at h
  rv_autoT hp stop [68] with [hL, hnC, hnL, hnP] using [hc1]
  all_goals
    have hP0 : PreF env fl pre counter suffix regs m := by rw [← preFS_eq]; exact hpre_6
    have hP := hP0.1
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
    have hw12 := hP.2.2.2.2.2.1.1.1
    have ha12 := hP.2.2.2.2.2.1.1.2.1.2.1
    have hso := hP.2.2.2.2.1
    unfold InWin at hw12
    unfold StackObj at hso
    rw [hpre_2] at hso
    simp only [Layouts.Vec.byteSize] at hw12
    have hE := hpre_8.heapEnd_le
    have htl := hpre_8.top_le
    have hna := hpre_8.nextAddr_ge
    have x8 : (regs .x12 + 8#64).toNat = (regs .x12).toNat + 8 := toNat_add_ofNat (by omega)
    have x16 : (regs .x12 + 16#64).toNat = (regs .x12).toNat + 16 := toNat_add_ofNat (by omega)
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  · refine pre_call1F (ret := ret) hP hP0.2.2 hpre_2 hpre_8 hpre_7 hlim hpre_5 ?_ ?_ ?_
    all_goals rfl
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, e192⟩ := offs (top := top) (by omega)
    obtain ⟨hFA, hslA, hcA⟩ := chainA_ok (ret := ret) (regs := regs) hlim hpre_5
    obtain ⟨hF1, hsl1, -, -⟩ := thru (M := chainA m top ret regs) hpre_8 hlim hFA hslA hret1_14 fun x hx => by
      unfold SretVecOut InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Vec.byteSize] at hx
      omega
    have v1 := newV_of (m := m) (cPostF_post hret1_16) hFA.1
    have c1 : CoordsIn (env.next m) (env.next m1) m1 (top + 18446744073709551424#64) (psV pre counter suffix) :=
      coordsIn_lo (cPostF_val hret1_16) hFA.1
    have hpair' := pairF_of hpr hpw fl (psV pre counter suffix) (qsV pre (regs .x13).toNat suffix)
    have hfin := finF hp hL hpair' hk hstop (by omega) hpre_8 hpre_7 hpre_2 (fun _ => hP) (fun _ => hP0.2.1)
    exact midF hp hL hnC hnL hc' hcol hstop hpre_3 hpre_8 hpre_7 hpre_2 (fun _ => hP) (fun _ => hP0.2.2.1)
      (fun _ => hP0.2.2.2.2) hfin _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl1 hF1
      hret1_15 (hret1_17.trans hcA) v1 c1

end Rv64mc.Proof.Layout.CountedF

/-- info: 'Rv64mc.Proof.Layout.CountedF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.CountedF.totalF
