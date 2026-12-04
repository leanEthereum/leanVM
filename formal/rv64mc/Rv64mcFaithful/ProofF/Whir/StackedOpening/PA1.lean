/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA1

  **Part A1 of `verify_stacked_opening`** (labels 0 to 146): from the entry's cut C0, the prologue, `values`' allocation
  and copy loop, the claims' check (to `XS` on a bad claim), the challenge drawn from the transcript, `scales` from
  `powers`, the target from `dot`, the config from `derive_config` (to `XC` on its `Err`), and the config's fields and
  the level's locals stored, to C2 at level 0 (label 147). Each segment is one executor run between two cuts (`s0` to
  `s9s`); a stop on the way (no room, `dot`'s panic) goes to the entry's `Stops` through one lemma per kind of site
  (`stop_pw`, `stop_cfg`, `stop_dot`).

  ## Main results

  * `a1_proof`: `A1Goal`, the segments chained.
  * `c2_of`: the whole C2 state at level 0 from the stores labels 97 to 146 make.
  * `rest_a1`, `prest_a1`: C2's `Rest` and `PRest` at level 0, the levels from the challenge's transcript.
  * `xc_of`: `XC` from `derive_config`'s `Err`.
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA2
import Rv64mcFaithful.ProofF.Whir.StackedOpening.LemmasF
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep
import Rv64mcFaithful.ProofF.Shared.Lemmas.Slice

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts keepA_out)
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH powersP PowersPre PowersPost)
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.ProofF.StackedOpening (blkS blkG)

namespace A1

/-! ## A1 lemmas -/

/-- The words of the entry's stack below its top. -/
def StkW (X : Ctx) (a : Word) : Prop := X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat

/-- The caller's transcript. -/
def TrR (X : Ctx) (a : Word) : Prop :=
  (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize

/-- The saved registers' slots. -/
def frSlots : List Nat :=
  [0x318, 0x320, 0x328, 0x330, 0x338, 0x340, 0x348, 0x350, 0x358, 0x360, 0x368, 0x370, 0x378]

theorem lohi {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat} {X : Ctx}
    {Q : State rvIsa → Prop} {ret top : Word} (hH : Hyp env p i L n need X Q ret top) :
    X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat ∧ (X.regs .x2).toNat ≤ 0xc0000000 := by
  obtain ⟨hXe, F, hE, -⟩ := hH
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  have := F.room
  have := F.al
  subst hXe
  rw [hx2]
  omega

theorem at_stk {X : Ctx} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o : Nat} (ho : o + 8 ≤ 0x380) : StkW X (X.sp + BitVec.ofNat 64 o) := by
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  unfold Ctx.at_ at e
  unfold StkW
  omega

theorem fws {P : Word → Prop} {M M' : MachineState} {q v : Word} (h : FrameW P M M') (hq : P q) :
    FrameW P M (M'.setMem q v) := fun a ha => by
  rw [MachineState.getMem_setMem_ne fun e => ha (by subst e; exact hq)]
  exact h a ha

/-- **The frame kept** by a change inside a step's write set at the entry's top or the caller's transcript, the saved
registers' slots alone. -/
theorem fr_keep {X : Ctx} {r r' : Reg → Word} {M M' : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hF : Fr X r M)
    (hk : FrameW (fun a => StepW X.env X.live (X.regs .x2) a ∨ TrR X a) M M')
    (hsl : ∀ o ∈ frSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    Fr X r' M' := by
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hD := hP.1.2.1
  unfold DstOk at hD
  simp only [GenF.Layouts.Transcript.byteSize] at hD
  have sl : ∀ o, o ∈ frSlots → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hS, hC⟩ := hF
  refine ⟨h2, (sl _ (by decide)).trans f1, (sl _ (by decide)).trans f2, (sl _ (by decide)).trans f3,
    (sl _ (by decide)).trans f4, (sl _ (by decide)).trans f5, (sl _ (by decide)).trans f6,
    (sl _ (by decide)).trans f7, (sl _ (by decide)).trans f8, (sl _ (by decide)).trans f9,
    (sl _ (by decide)).trans f10, (sl _ (by decide)).trans f11, (sl _ (by decide)).trans f12,
    (sl _ (by decide)).trans f13, ?_, ?_, hc.trans hC⟩
  · refine hFW.trans hk fun a ha => ?_
    unfold Ctx.Wr HeapW MayWriteH
    rcases ha with ha | ha
    · unfold StepW MayWriteH at ha
      rcases ha with h | h | h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact h.elim
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨h1, h2, h3⟩))
    · exact .inr (.inl (.inl ha))
  · refine X.env.static_frameW hS hk fun a ha => ?_
    rcases ha with ha | ⟨h1, h2⟩
    · unfold StepW MayWriteH at ha
      rcases ha with h | h | h | ⟨h1, h2, -⟩
      · omega
      · exact h.elim
      · omega
      · omega
    · simp only [GenF.Layouts.Transcript.byteSize] at h2; omega

/-- `StkW` is in a step's write set. -/
theorem stk_step {X : Ctx} {lv : List Hole} {a : Word} (h : StkW X a) : StepW X.env lv (X.regs .x2) a :=
  StepW.stack h.1 h.2

/-- **The memory after the prologue and the arguments' first stores** (labels 1 to 23). -/
def proM (X : Ctx) : MachineState :=
  ((((((((((((((((X.m.setMem (X.sp + 888#64) (X.regs .x1)).setMem (X.sp + 880#64) (X.regs .x8)).setMem
    (X.sp + 872#64) (X.regs .x9)).setMem (X.sp + 864#64) (X.regs .x18)).setMem (X.sp + 856#64) (X.regs .x19)).setMem
    (X.sp + 848#64) (X.regs .x20)).setMem (X.sp + 840#64) (X.regs .x21)).setMem (X.sp + 832#64) (X.regs .x22)).setMem
    (X.sp + 824#64) (X.regs .x23)).setMem (X.sp + 816#64) (X.regs .x24)).setMem (X.sp + 808#64) (X.regs .x25)).setMem
    (X.sp + 800#64) (X.regs .x26)).setMem (X.sp + 792#64) (X.regs .x27)).setMem (X.sp + 248#64) (X.regs .x12)).setMem
    (X.sp + 224#64) (X.regs .x11)).setMem (X.sp + 272#64) (X.regs .x15)).setMem (X.sp + 240#64) (X.regs .x15 <<< 4)

/-- The claims' count is small: their slice ends below `2^64`. -/
theorem n_lt {X : Ctx} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) : X.n < 2 ^ 58 := by
  have h := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  simp only [GenF.Layouts.StackClaim.byteSize] at h
  unfold Ctx.n
  omega

theorem x15_eq {X : Ctx} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) :
    X.regs .x15 = BitVec.ofNat 64 X.n := hP.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem shl4 {X : Ctx} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) :
    X.regs .x15 <<< 4 = BitVec.ofNat 64 (16 * X.n) := by
  have := n_lt hP
  rw [x15_eq hP]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : X.n < 2 ^ 64), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem pro_stk {X : Ctx} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) : FrameW (StkW X) X.m (proM X) := by
  unfold proM
  repeat refine fws ?_ (at_stk hlo hhi (by omega))
  exact FrameW.refl _ _

/-- **The frame after the prologue.** -/
theorem pro_fr {X : Ctx} {r : Reg → Word} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) (hS : X.env.Static X.m) (h2 : r .x2 = X.sp) : Fr X r (proM X) := by
  have hk := pro_stk hlo hhi
  have hl := X.env.layout
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 13
  · refine hk.mono fun a ha => ?_
    exact .inl ha
  · exact X.env.static_frameW hS hk fun a ha => .inr (by unfold StkW at ha; omega)
  · unfold proM; simp only [MachineState.code_setMem]
  all_goals unfold proM Ctx.at_; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq]

set_option linter.unusedSimpArgs false in
theorem pro_args {X : Ctx} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) :
    ArgsE X (proM X) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · rw [← shl4 hP]
    unfold proM Ctx.at_; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq]
  all_goals unfold proM Ctx.at_; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq]

/-- The transcript at the entry. -/
theorem tr0 {X : Ctx} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) : Tr X X.m X.t :=
  ⟨hP.1.1, rfl⟩

/-- The registers every A1 cut keeps: `a3`, `a4`, `a0`, the allocator's static. -/
def Rk (X : Ctx) (r : Reg → Word) : Prop :=
  r .x8 = X.regs .x13 ∧ r .x9 = X.regs .x14 ∧ r .x25 = X.regs .x10 ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap

/-- The root at `a1`, as at the entry. -/
def Dg (X : Ctx) (M : MachineState) : Prop := DigestAtH M (X.regs .x11) X.d

/-- **The copy loop's words** (labels 44 to 51): `values`' block at `q` (its pointer in `0x108`), the first `k`
values copied. -/
def Lw (X : Ctx) (q k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  0 < X.n ∧ k ≤ X.n ∧ Fr X r M ∧ ArgsE X M ∧ Tr X M X.t ∧ Rk X r ∧
    (∃ g g', GhostOk X.env.alloc g X.live ∧ g.list.hi ≤ X.τ ∧ AllocNew X.env g X.live X.τ (16 * X.n) 8 q g' M) ∧
    M.getMem (X.at_ 0x108) = BitVec.ofNat 64 q ∧
    EListAtH M (BitVec.ofNat 64 q) ((X.cs.take k).map fun c => Model.limbs c.2) ∧
    r .x18 = BitVec.ofNat 64 (X.env.alloc.heap + 8) ∧ r .x19 = BitVec.ofNat 64 (16 * X.n) ∧
    FrameW (StepW X.env X.live (X.regs .x2)) X.m M

/-- **The copy loop's head** (label 44) before claim `k`. -/
def Lp (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ q, Lw X q k r M ∧ k < X.n ∧ r .x10 = BitVec.ofNat 64 (q + 8 + 16 * k) ∧
    r .x11 = X.regs .x14 + BitVec.ofNat 64 (72 + 80 * k) ∧ r .x12 = BitVec.ofNat 64 (q + 8 + 16 * X.n)

/-- **After the copy loop** (label 51). -/
def VE (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop := ∃ q, Lw X q X.n r M

/-- **`values` built** (labels 64 to 80): `values` owning `bV`, the transcript at `t`. -/
def VV (X : Ctx) (bV : List Hole) (t : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  X.n ≤ 512 ∧ Fr X r M ∧ ArgsE X M ∧ Tr X M t ∧ Rk X r ∧ Hp X M bV (allocP (16 * X.n)) ∧ ValsAt X M bV ∧ Dg X M

/-- **The claims' check passed** (label 64): the transcript at the entry. -/
def V64 (X : Ctx) (bV : List Hole) (r : Reg → Word) (M : MachineState) : Prop := VV X bV X.t r M

/-- The transcript after the challenge. -/
def smp (t : Model.TState) : Model.TState := { t with sponge := t.sponge.sample.2 }

/-- **The challenge drawn** (label 75): its limbs in `a1`, `a2`, the transcript at `smp X.t`. -/
def V75 (X : Ctx) (bV : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  VV X bV (smp X.t) r M ∧ EReg r .x11 .x12 X.t.sponge.sample.1

/-- The scales: the challenge's first `n` powers. -/
def scOf (X : Ctx) : List E := (Model.powersM (Model.limbs X.t.sponge.sample.1) X.n).map Model.ofLimbsW

/-- **`scales` built** (label 81): at `0x1f0` owning `bS`, `n` in `x19`, its header's address in `x18`. -/
def V81 (X : Ctx) (bV bS : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  X.n ≤ 512 ∧ Fr X r M ∧ ArgsE X M ∧ Tr X M (smp X.t) ∧ Rk X r ∧
    Hp X M (bV ++ bS) (allocP (16 * X.n) + powersP X.n) ∧ ValsAt X M bV ∧
    EVecAtH M (X.at_ 0x1f0) ((scOf X).map Model.limbs) bS ∧ r .x19 = BitVec.ofNat 64 X.n ∧ r .x18 = X.at_ 0x1f0 ∧
    Dg X M

/-- **The target** (label 90): `scales` and closure 1's environment (`ScAt`), `dot`'s value in `a0`, `a1`. -/
def V90 (X : Ctx) (bV bS : List Hole) (target : E) (r : Reg → Word) (M : MachineState) : Prop :=
  X.n ≤ 512 ∧ Fr X r M ∧ ArgsE X M ∧ Tr X M (smp X.t) ∧ Rk X r ∧
    Hp X M (bV ++ bS) (allocP (16 * X.n) + powersP X.n) ∧ ValsAt X M bV ∧ ScAt X M (scOf X) bS ∧
    Model.dotRust (scOf X) (X.cs.map (·.2)) = some target ∧ EReg r .x10 .x11 target ∧ Dg X M

/-- **`dot`'s call** (label 89): closure 1's environment stored, `dot`'s arguments in `a0` to `a3`. -/
def V178 (X : Ctx) (bV bS : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  X.n ≤ 512 ∧ Fr X r M ∧ ArgsE X M ∧ Tr X M (smp X.t) ∧ Rk X r ∧
    Hp X M (bV ++ bS) (allocP (16 * X.n) + powersP X.n) ∧ ValsAt X M bV ∧ ScAt X M (scOf X) bS ∧
    r .x10 = M.getMem (X.at_ 0x1f8) ∧ r .x11 = M.getMem (X.at_ 0x200) ∧ r .x12 = M.getMem (X.at_ 0x108) ∧
    r .x13 = BitVec.ofNat 64 X.n ∧ Dg X M

/-- **`derive_config` returned** (label 97): the target in `x22`, `x20`, the config's result at `0x220` owning `bC`. -/
def V194 (X : Ctx) (bV bS bC : List Hole) (target : E) (r : Reg → Word) (M : MachineState) : Prop :=
  X.n ≤ 512 ∧ Fr X r M ∧ ArgsE X M ∧ Tr X M (smp X.t) ∧ Rk X r ∧ Hp X M (bV ++ bS ++ bC) (baseP X.n) ∧
    ValsAt X M bV ∧ ScAt X M (scOf X) bS ∧ Model.dotRust (scOf X) (X.cs.map (·.2)) = some target ∧
    EReg r .x22 .x20 target ∧ Dg X M

/-- `V194` with the config `cfg`. -/
def V194s (X : Ctx) (cfg : Model.WhirConfigRust) (bV bS bC : List Hole) (target : E) (r : Reg → Word)
    (M : MachineState) : Prop :=
  V194 X bV bS bC target r M ∧ Model.deriveConfigRust X.logN X.rate = some cfg ∧
    WhirConfigAtH X.env M (X.at_ 0x220) cfg bC

/-- `V194` with no config: `Err`'s tag and word. -/
def V194n (X : Ctx) (bV bS : List Hole) (target : E) (r : Reg → Word) (M : MachineState) : Prop :=
  V194 X bV bS [] target r M ∧ Model.deriveConfigRust X.logN X.rate = none ∧
    M.getMem (X.at_ 0x220) = BitVec.ofNat 64 GenF.Layouts.ResultWhirConfig.Err.tag ∧ ErrWordOk M (X.at_ 0x228)

theorem heap_eq {p : Lprog (Op Reg) Reg} {X : Ctx} {L : Link} (hL : L.WF p) (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hae : X.env.alloc = AllocEnv.image) :
    L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = BitVec.ofNat 64 X.env.alloc.heap := by
  rw [(hL.d_ALLOCATOR).trans hDA, hae]; rfl

theorem oadd (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

theorem e_at {X : Ctx} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o : Nat} (ho : o < 0x380) :
    (X.sp + BitVec.ofNat 64 o).toNat = (X.regs .x2).toNat - 0x380 + o := Ctx.at_toNat hlo hhi ho

/-- **What an inlined allocation from the frame wrote**, as a step's: its frame, a store at `0x108`-like slot `d`,
the `used` store. -/
theorem alloc_fw {X : Ctx} {m1 Mp : MachineState} {d : Nat} {v w : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap) (hd : d + 8 ≤ 0x380)
    (h : ∀ a, ¬(StepW X.env X.live X.sp a ∨ a = X.sp + 544#64 ∨ a = X.sp + 544#64 + 8 ∨ a = X.sp + 544#64 + 16) →
      m1.getMem a = Mp.getMem a) :
    FrameW (StepW X.env X.live (X.regs .x2)) Mp
      ((m1.setMem (X.sp + BitVec.ofNat 64 d) v).setMem (BitVec.ofNat 64 X.env.alloc.heap) w) := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hst := X.env.stat_le_stack
  have hS8 := Rv64mc.ProofF.StackedOpening.stat_ge (env := X.env)
  refine fws (fws (fun a ha => h a fun hw => ha ?_) (stk_step (at_stk hlo hhi hd)))
    (StepW.static (by omega) (by omega))
  rcases hw with hw | rfl | rfl | rfl
  · exact hw.mono (fun b hb => hb) (by omega)
  · exact stk_step (at_stk hlo hhi (o := 544) (by omega))
  · rw [BitVec.add_assoc]; exact stk_step (at_stk hlo hhi (o := 552) (by omega))
  · rw [BitVec.add_assoc]; exact stk_step (at_stk hlo hhi (o := 560) (by omega))

/-- **A frame slot after an inlined allocation**, the slot store at `d` and the `used` store. -/
theorem alloc_slot {X : Ctx} {m1 Mp : MachineState} {d : Nat} {v w : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap)
    (h : ∀ a, ¬(StepW X.env X.live X.sp a ∨ a = X.sp + 544#64 ∨ a = X.sp + 544#64 + 8 ∨ a = X.sp + 544#64 + 16) →
      m1.getMem a = Mp.getMem a) (hd : d + 8 ≤ 0x380) {o : Nat} (ho : o + 8 ≤ 0x380) (h544 : o ≠ 544)
    (h552 : o ≠ 552) (h560 : o ≠ 560) (hod : o ≠ d) :
    ((m1.setMem (X.sp + BitVec.ofNat 64 d) v).setMem (BitVec.ofNat 64 X.env.alloc.heap) w).getMem (X.at_ o) =
      Mp.getMem (X.at_ o) := by
  have hst := X.env.stat_le_stack
  have hS8 := Rv64mc.ProofF.StackedOpening.stat_ge (env := X.env)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have eo := e_at hlo hhi (o := o) (by omega)
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  rw [MachineState.getMem_setMem_ne fun e => by
    unfold Ctx.at_ at e; have := congrArg BitVec.toNat e; rw [eo, hA8] at this; omega]
  unfold Ctx.at_
  rw [sm_off (by omega) (by omega) hod]
  exact m1_slot (lv := X.live) (by omega) (by omega) X.env.stat_le_stack (by omega) h ho h544 h552 h560

/-- **The allocation failed: no room for `vsoP`** (`values`' buffer is its first term). -/
theorem stop_vals {X : Ctx} {g : LHeap} (hg : GhostOk X.env.alloc g X.live) (hhi : g.list.hi ≤ X.τ)
    (h0 : 0 < X.n) (hn : galloc g (16 * X.n) 8 = none) : ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  intro hR
  refine galloc_none_not_room hg (by omega : g.list.hi ≤ X.τ + 0) ⟨1, rfl⟩ hn ?_
  unfold Room at hR ⊢
  unfold vsoP at hR
  have : alignSize (16 * X.n) ≤ allocP (GenF.Layouts.E.byteSize * X.cs.length) := by
    unfold allocP Ctx.n at *; split_ifs with h1
    · simp only [GenF.Layouts.E.byteSize] at h1; omega
    · rfl
  omega

theorem ne_tn {a b : Word} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (congrArg BitVec.toNat e)

/-- A store in the heap keeps a frame slot. -/
theorem stk_get {X : Ctx} {M : MachineState} {a v : Word} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o : Nat} (ho : o < 0x380) (ha : a.toNat < X.env.alloc.top) :
    (M.setMem a v).getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have hl := X.env.layout
  have e := e_at hlo hhi ho
  refine MachineState.getMem_setMem_ne fun h => ?_
  unfold Ctx.at_ at h
  rw [h] at e
  omega

/-- **A claim's value word**, kept from the entry: claim `k`'s limb at offset `c`. -/
theorem cl_rd {X : Ctx} {M : MachineState} {g : LHeap} (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hAt : AllocAt X.env.alloc X.m g X.live) (hfr : FrameW (StepW X.env X.live (X.regs .x2)) X.m M) {k : Nat}
    (hk : k < X.n) {A : Word} :
    (A.toNat = (X.regs .x14).toNat + 80 * k + 64 → M.getMem A = (Model.limbs X.cs[k].2).1) ∧
    (A.toNat = (X.regs .x14).toNat + 80 * k + 72 → M.getMem A = (Model.limbs X.cs[k].2).2) := by
  have hS := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn : X.cs ≠ [] := fun h => by unfold Ctx.n at hk; simp [h] at hk
  obtain ⟨hal, hR, hO, -, -⟩ := hC.resolve_left hn
  obtain ⟨hlt, ebs, hl, -, hE⟩ := hS
  unfold Ctx.n at hk
  simp only [GenF.Layouts.StackClaim.byteSize] at hlt hR hO
  obtain ⟨-, e0, e1⟩ := hE k hk (by omega)
  have kp : ∀ {A : Word} c, c < 16 → A.toNat = (X.regs .x14).toNat + 80 * k + 64 + c →
      M.getMem A = X.m.getMem ((X.regs .x14) + BitVec.ofNat 64 (80 * k + 64) + BitVec.ofNat 64 c) := by
    intro A c hc hA
    have : (X.regs .x14) + BitVec.ofNat 64 (80 * k + 64) + BitVec.ofNat 64 c = A := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat, toNat_add_ofNat, hA] <;>
        (try rw [toNat_add_ofNat]) <;> omega
    rw [this]
    exact hfr A (proof_nW hAt hlo (fun b hb => hb) hae (by omega) hR hO (by omega) (by omega))
  exact ⟨fun hA => (kp 0 (by omega) (by omega)).trans e0, fun hA => (kp 8 (by omega) (by omega)).trans e1⟩

/-- `values`' block in the copy loop: in the heap, 8-aligned, `16 n` bytes. -/
theorem lw_q {X : Ctx} {q k : Nat} {r : Reg → Word} {M : MachineState} (h : Lw X q k r M) :
    q + 16 * X.n ≤ X.env.alloc.top ∧ q % 8 = 0 ∧ X.env.alloc.bottom ≤ q ∧ 0 < X.n := by
  obtain ⟨hn, -, -, -, -, -, ⟨g, g', -, -, hN⟩, -⟩ := h
  have hs' : alignSize (16 * X.n) = 16 * X.n := alignSize_eq ⟨2 * X.n, by ring⟩ (by unfold minSize; omega)
  have := hN.hi
  rw [hs'] at this
  exact ⟨this, hN.al8, hN.lo, hn⟩

/-- **The root kept** by a change inside a step's write set or the caller's transcript: the root is on the
caller's stack or in a block in use, apart from the transcript. -/
theorem dg_keep {X : Ctx} {g : LHeap} {lv : List Hole} {M M' : MachineState}
    (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hg : GhostOk X.env.alloc g lv)
    (hlv : ∀ b ∈ X.live, b ∈ lv) (hk : FrameW (fun a => StepW X.env lv (X.regs .x2) a ∨ TrR X a) M M')
    (h : Dg X M) : Dg X M' := by
  obtain ⟨-, -, -, -, -, h11a, -, hD11, hO11, hAp, -⟩ := hP
  refine ⟨h.1, BytesAt.keep h.2 fun k hk' => getByte_congr (hk _ ?_)⟩
  have hk32 : k < 32 := by simpa [h.1] using hk'
  have hn := h.2.1
  rw [h.1] at hn
  simp only [Layouts.Digest.byteSize] at hn
  have e : (alignToDword (X.regs .x11 + BitVec.ofNat 64 k)).toNat = ((X.regs .x11).toNat + k) / 8 * 8 := by
    rw [toNat_alignToDword, toNat_add_ofNat (by omega)]; omega
  rintro (hw | ⟨t1, t2⟩)
  · refine region_nWG hg hlo hlv (k := 32) (by decide) h11a hD11 hO11 ?_ ?_ hw <;> rw [e] <;> omega
  · unfold Apart at hAp
    simp only [GenF.Layouts.Digest.byteSize, GenF.Layouts.Transcript.byteSize] at hAp t2
    rw [e] at t1 t2
    omega

/-- **`values` built** (label 51 with at most 512 claims): its block owned, the claims' values in it. -/
theorem v64_of {X : Ctx} {q : Nat} {r r' : Reg → Word} {M : MachineState} (hae : X.env.alloc = AllocEnv.image)
    (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (h : Lw X q X.n r M) (h512 : X.n ≤ 512) (h2 : r' .x2 = X.sp) (hR : Rk X r') :
    V64 X [⟨q, alignSize (16 * X.n)⟩] r' M := by
  obtain ⟨hn, -, hF, hA, hT, -, ⟨g, g', hg, hgh, hN⟩, h108, hL, -, -, hk⟩ := h
  have hD := dg_keep hlo hP hg (fun b hb => hb) (hk.mono fun a ha => .inl ha) hP.2.2.2.2.1
  have hs' : alignSize (16 * X.n) = 16 * X.n := alignSize_eq ⟨2 * X.n, by ring⟩ (by unfold minSize; omega)
  have hq := hN.hi
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, i12⟩ := imgFacts hae
  have hqn : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcs : X.cs.take X.n = X.cs := List.take_of_length_le (by unfold Ctx.n; omega)
  rw [hcs] at hL
  refine ⟨h512, ⟨h2, hF.2⟩, hA, hT, hR, ⟨g', _, hN.mem, List.Perm.refl _, fun b hb => ?_, ?_⟩, ⟨?_, ?_, ?_⟩, hD⟩
  · simp only [List.mem_singleton] at hb; subst hb; exact hN.fresh
  · have := hN.top
    have h0 : GenF.Layouts.E.byteSize * X.n ≠ 0 := by simp only [GenF.Layouts.E.byteSize]; omega
    unfold allocP; simp only [h0, ↓reduceIte]
    simpa [GenF.Layouts.E.byteSize] using this
  · rw [h108]; exact .inr ⟨by simp only [GenF.Layouts.E.byteSize]; omega, _, rfl, hqn.symm, rfl⟩
  · rw [h108, hqn]; simp only [GenF.Layouts.E.byteSize]; omega
  · rw [h108]; exact hL

/-- **The copy loop's step** (labels 44 to 49): claim `k`'s value stored at `values[k]`. -/
theorem lw_step {X : Ctx} {q k : Nat} {r r' : Reg → Word} {M : MachineState} {g0 : LHeap} {A0 A1 : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hAt : AllocAt X.env.alloc X.m g0 X.live) (h : Lw X q k r M) (hk : k < X.n)
    (hA0 : A0.toNat = q + 16 * k) (hA1 : A1.toNat = q + 16 * k + 8) (h2 : r' .x2 = X.sp) (hR : Rk X r')
    (h18 : r' .x18 = BitVec.ofNat 64 (X.env.alloc.heap + 8)) (h19 : r' .x19 = BitVec.ofNat 64 (16 * X.n)) :
    Lw X q (k + 1) r' ((M.setMem A0 (Model.limbs X.cs[k].2).1).setMem A1 (Model.limbs X.cs[k].2).2) := by
  obtain ⟨hn, -, hF, hA, hT, -, ⟨g, g', hg, hgh, hN⟩, h108, hL, -, -, hfr⟩ := h
  have hq := hN.hi
  have hql := hN.lo
  have hs := le_alignSize (16 * X.n)
  have hs' : alignSize (16 * X.n) = 16 * X.n := alignSize_eq ⟨2 * X.n, by ring⟩ (by unfold minSize; omega)
  rw [hs'] at hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have m0 : (⟨q, alignSize (16 * X.n)⟩ : Hole).Mem A0.toNat := by
    simp only [Hole.Mem, Hole.stop, hs']; omega
  have m1 : (⟨q, alignSize (16 * X.n)⟩ : Hole).Mem A1.toNat := by
    simp only [Hole.Mem, Hole.stop, hs']; omega
  have hk1 : FrameW (fun a => a = A0 ∨ a = A1) M
      ((M.setMem A0 (Model.limbs X.cs[k].2).1).setMem A1 (Model.limbs X.cs[k].2).2) :=
    fws (fws (FrameW.refl _ _) (.inl rfl)) (.inr rfl)
  have hkS : FrameW (StepW X.env X.live (X.regs .x2)) M
      ((M.setMem A0 (Model.limbs X.cs[k].2).1).setMem A1 (Model.limbs X.cs[k].2).2) :=
    hk1.mono fun a ha => by rcases ha with rfl | rfl <;> [exact hN.stepW m0; exact hN.stepW m1]
  have sg : ∀ {o}, o < 0x380 → ((M.setMem A0 (Model.limbs X.cs[k].2).1).setMem A1
      (Model.limbs X.cs[k].2).2).getMem (X.at_ o) = M.getMem (X.at_ o) := fun ho =>
    (stk_get hlo hhi ho (by omega)).trans (stk_get hlo hhi ho (by omega))
  have hlt := hL.1
  simp only [List.length_map, List.length_take, GenF.Layouts.E.byteSize] at hlt
  have hq64 : q + 16 * X.n < 2 ^ 64 := by omega
  have hqn : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hn, by omega, fr_keep hlo hP hF (hkS.mono fun a ha => .inl ha) (fun o ho => sg ?_) h2 (by simp), ?_,
    tr_keep (by omega) hae hP hAt hkS hT, hR, ⟨g, g', hg, hgh, hN.keep hk1 fun a ha => ?_⟩,
    (sg (by omega)).trans h108, ⟨?_, fun j hj => ?_⟩, h18, h19, hfr.trans hkS fun a ha => ha⟩
  · simp only [frSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  · obtain ⟨a1, a2, a3, a4⟩ := hA
    exact ⟨(sg (by omega)).trans a1, (sg (by omega)).trans a2, (sg (by omega)).trans a3, (sg (by omega)).trans a4⟩
  · rcases ha with rfl | rfl <;> [exact hN.keepA m0; exact hN.keepA m1]
  · simp only [List.length_map, List.length_take, GenF.Layouts.E.byteSize, hqn]; omega
  · simp only [List.length_map, List.length_take] at hj
    have ej : ∀ c, c < 16 → (BitVec.ofNat 64 q + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) +
        BitVec.ofNat 64 c).toNat = q + 16 * j + c := fun c hc => by
      simp only [GenF.Layouts.E.byteSize]
      rw [oadd, oadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold EAtH
    simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, List.getElem_map, List.getElem_take]
    rcases Nat.lt_or_ge j k with hjk | hjk
    · obtain ⟨b0, b1⟩ := hL.2 j (by simp; omega)
      simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, List.getElem_map, List.getElem_take] at b0 b1
      have n0 := ej 0 (by omega)
      have n8 := ej 8 (by omega)
      refine ⟨?_, ?_⟩
      · rw [MachineState.getMem_setMem_ne (ne_tn (by rw [n0, hA1]; omega)),
          MachineState.getMem_setMem_ne (ne_tn (by rw [n0, hA0]; omega)), b0]
      · rw [MachineState.getMem_setMem_ne (ne_tn (by rw [n8, hA1]; omega)),
          MachineState.getMem_setMem_ne (ne_tn (by rw [n8, hA0]; omega)), b1]
    · obtain rfl : j = k := by omega
      have f0 : BitVec.ofNat 64 q + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) + BitVec.ofNat 64 0 = A0 :=
        BitVec.eq_of_toNat_eq (by rw [ej 0 (by omega), hA0]; omega)
      have f1 : BitVec.ofNat 64 q + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) + BitVec.ofNat 64 8 = A1 :=
        BitVec.eq_of_toNat_eq (by rw [ej 8 (by omega), hA1])
      rw [f0, f1, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne (ne_tn (by rw [hA0, hA1]; omega)),
        MachineState.getMem_setMem_eq]
      exact ⟨rfl, rfl⟩

/-- A frame slot is outside a step's write set from the frame. -/
theorem slot_nW1 {X : Ctx} {lv : List Hole} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o : Nat} (ho : o < 0x380) : ¬ StepW X.env lv X.sp (X.at_ o) := by
  have e := Ctx.at_toNat hlo hhi ho
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  unfold StepW MayWriteH
  rintro (h | h | h | ⟨h1, h2, -⟩)
  · omega
  · exact h
  · omega
  · omega

/-- **`deallocate`'s write set** freeing a block not among the caller's: a step's from the frame. -/
theorem dw_step {X : Ctx} {b : Hole} {regs : Reg → Word} {m : MachineState} {a : Word} (hb : b ∉ X.live)
    (h2 : regs .x2 = X.sp) (hw : Rv64mc.ProofF.StackedOpening.DeallocW X.env (b :: X.live) b regs m a) :
    StepW X.env X.live X.sp a := by
  unfold Rv64mc.ProofF.StackedOpening.DeallocW HeapW MayWriteH at hw
  rw [h2] at hw
  rcases hw with h | h | h | ⟨h1, h3, hp⟩
  · exact .inl h
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ⟨h1, h3, fun ⟨c, hc, _, hm⟩ => hp ⟨c, List.mem_cons_of_mem _ hc, ?_, hm⟩⟩))
    simp only [List.mem_singleton]
    rintro rfl
    exact hb hc

/-- **`XS`** (label 1446): more than 512 claims, `values` freed. -/
theorem xs_of {X : Ctx} {q : Nat} {r r' regs : Reg → Word} {M m1 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hw : Lw X q X.n r M) (h512 : 512 < X.n)
    (hr2 : regs .x2 = X.sp)
    (hk : ∀ a, ¬ Rv64mc.ProofF.StackedOpening.DeallocW X.env (⟨q, alignSize (16 * X.n)⟩ :: X.live)
      ⟨q, alignSize (16 * X.n)⟩ regs M a → m1.getMem a = M.getMem a)
    (hc : m1.code = M.code) (h2 : r' .x2 = X.sp) (h9 : r' .x9 = 29#64)
    (h11 : (r' .x11).toNat = alignSize (16 * X.n)) (h23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap)
    (hA : ∃ h, Rv64mc.ProofF.StackedOpening.AllocPend X.env.alloc m1 h
      ((⟨q, alignSize (16 * X.n)⟩ :: X.live).erase ⟨q, alignSize (16 * X.n)⟩) (alignSize (16 * X.n))) :
    XSAt X r' m1 := by
  obtain ⟨hn, -, hF, hAr, -, -, ⟨g, g', -, -, hN⟩, -⟩ := hw
  have hs' : alignSize (16 * X.n) = 16 * X.n := alignSize_eq ⟨2 * X.n, by ring⟩ (by unfold minSize; omega)
  have hnl := n_lt hP
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hkS : FrameW (StepW X.env X.live (X.regs .x2)) M m1 := fun a ha => hk a fun hw =>
    ha ((dw_step hN.fresh hr2 hw).mono (fun c hc => hc) (by omega))
  have sl : ∀ o, o < 0x380 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hk _ fun hw => slot_nW1 hlo hhi ho (dw_step hN.fresh hr2 hw)
  rw [List.erase_cons_head] at hA
  obtain ⟨a1, a2, a3, a4⟩ := hAr
  refine ⟨fr_keep hlo hP hF (hkS.mono fun a ha => .inl ha) (fun o ho => sl o ?_) h2 hc,
    ⟨(sl _ (by omega)).trans a1, (sl _ (by omega)).trans a2, (sl _ (by omega)).trans a3, (sl _ (by omega)).trans a4⟩,
    h9, ⟨fun h => ?_, fun _ => ?_, fun _ hf => ?_⟩, h512, ?_, h23, ?_⟩
  · simp only [frSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  · rw [h9] at h; exact absurd h (by decide)
  · have hn' : ¬ X.cs.length ≤ 512 := by unfold Ctx.n at h512; omega
    have e : StateT.run (Model.TM.require (X.cs.length ≤ 512)) X.t = none := by
      simp [StateT.run, Model.TM.require, hn']
    simp only [Ctx.run, vsoRun, Model.verifyStackedOpeningRust, StateT.run_bind, e]
    rfl
  · unfold Ctx.n at h512; have := hf.1; omega
  · rw [hs'] at h11
    simp only [GenF.Layouts.E.byteSize]
    exact BitVec.eq_of_toNat_eq (by rw [h11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  · rw [hs'] at hA; exact hA

/-- **A frame slot is outside the caller's transcript.** -/
theorem at_not_tr {X : Ctx} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o : Nat}
    (ho : o < 0x380) : ¬ TrR X (X.at_ o) := by
  have e := Ctx.at_toNat hlo hhi ho
  have hl := X.env.layout
  have hD := hP.1.2.1
  unfold DstOk at hD
  unfold TrR
  simp only [GenF.Layouts.Transcript.byteSize] at hD ⊢
  omega

/-- The write set of a call on the caller's transcript from the frame. -/
def TW (X : Ctx) (a : Word) : Prop := (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨ TrR X a

theorem tw_slot {X : Ctx} {M M' : MachineState} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hk : FrameW (TW X) M M') {o : Nat} (ho : o < 0x380) : M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
  hk _ fun h => by
    rcases h with ⟨-, h⟩ | h
    · have e := Ctx.at_toNat hlo hhi ho
      have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
      omega
    · exact at_not_tr hP hlo hhi ho h

theorem tw_step {X : Ctx} {lv : List Hole} {a : Word} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (h : TW X a) : StepW X.env lv (X.regs .x2) a ∨ TrR X a := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  rcases h with h | h
  · exact .inl (StepW.stack h.1 (by omega))
  · exact .inr h

/-- **`values` kept** by a call on the caller's transcript from the frame. -/
theorem vv_keep {X : Ctx} {bV : List Hole} {t t' : Model.TState} {r r' : Reg → Word} {M M' : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (h : VV X bV t r M)
    (hk : FrameW (TW X) M M') (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) (hR : Rk X r') (hT : Tr X M' t') :
    VV X bV t' r' M' := by
  obtain ⟨h512, hF, hA, -, -, ⟨g, lv, hAt, hperm, hfr, hgh⟩, ⟨hb, hlt, hL⟩, hD⟩ := h
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have sl := fun {o : Nat} (ho : o < 0x380) => tw_slot hP hlo hhi hk ho
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hkS : FrameW (fun a => StepW X.env lv (X.regs .x2) a ∨ TrR X a) M M' :=
    hk.mono fun a ha => tw_step hlo ha
  have hAt' : AllocAt X.env.alloc M' g lv := by
    have hl := X.env.layout
    have hss := X.env.stat_le_stack
    have hok := X.env.alloc_ok
    unfold AllocEnv.Ok at hok
    have hOT := hP.2.2.1
    have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
    refine Auto.allocAt_frame hAt hk fun a ha => ?_
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Auto.keepA_out hAt.1 ⟨by omega, by omega⟩
    · simp only [GenF.Layouts.Transcript.byteSize] at h2 hOT
      rcases hOT with h | ⟨h3, h4⟩ | ⟨b, hb, h3, h4⟩
      · omega
      · exact Auto.keepA_out hAt.1 ⟨by omega, by omega⟩
      · have hm := hAt.1.2.2.1.mem (List.mem_append_right _ (hlv b hb))
        have e1 := hAt.1.1
        have e2 := hAt.1.2.1
        simp only [Hole.stop] at hm
        exact Auto.keepA_live hAt.1 (by omega) (hlv b hb) (by simp only [Hole.Mem, Hole.stop]; omega)
  have hsl : ∀ o ∈ frSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => sl (by
    simp only [frSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
  obtain ⟨a1, a2, a3, a4⟩ := hA
  have e108 := sl (o := 0x108) (by omega)
  refine ⟨h512, fr_keep hlo hP hF (hk.mono fun a ha => tw_step hlo ha) hsl h2 hc, ⟨(sl (by omega)).trans a1,
    (sl (by omega)).trans a2, (sl (by omega)).trans a3, (sl (by omega)).trans a4⟩, hT, hR,
    ⟨g, lv, hAt', hperm, hfr, hgh⟩, ⟨?_, ?_, ?_⟩, dg_keep hlo' hP hAt.1 hlv hkS hD⟩
  · rw [e108]; exact hb
  · rw [e108]; exact hlt
  · rw [e108]
    refine elist_agree (by rw [List.length_map]; exact hb) (fun b hb' => own_agreeT hAt.1 hlo' hlv hP.2.2.1 hkS
      (hperm.symm.subset (List.mem_append_left _ hb')) (hfr b hb')) hL

theorem tw_static {X : Ctx} {M M' : MachineState} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hS : X.env.Static M) (hk : FrameW (TW X) M M') :
    X.env.Static M' := by
  have hl := X.env.layout
  have hD := hP.1.2.1
  unfold DstOk at hD
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  refine X.env.static_frameW hS hk fun a ha => ?_
  unfold TW TrR at ha
  simp only [GenF.Layouts.Transcript.byteSize] at hD ha
  omega

/-- **The proof's blocks lie apart from the caller's transcript.** -/
theorem tr_bs {X : Ctx} {M : MachineState} {t : Model.TState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hT : Tr X M t) :
    ∀ b ∈ X.bs, b.addr + b.size ≤ (X.regs .x10).toNat ∨
      (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr := fun b hb => by
  have h1 := hP.1.2.2.2 b hb
  have := hT.1.proof.heap b hb
  unfold InHeapB at this
  unfold Apart at h1
  have hl := X.env.layout
  have := X.env.stackLimit.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-- **The tag cleared where no challenge waits** keeps `Tr`. -/
theorem tr_clear {X : Ctx} {M : MachineState} {t : Model.TState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hT : Tr X M t)
    (hg : t.sponge.ground = none) : Tr X (M.setMem (X.regs .x10) 0#64) t := by
  have hn := hT.1.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  refine ⟨hT.1.take_none (tr_bs hP hT) hg, Eq.trans ?_ hT.2⟩
  unfold proofAddr
  rw [MachineState.getMem_setMem_ne fun e => by
    have := congrArg BitVec.toNat e
    rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] at this
    simp only [GenF.Layouts.Transcript.proof] at this
    omega]

/-- **The waiting challenge taken**: its limbs at `0x8`, `0x10`, the transcript at `smp t` after the tag's store. -/
theorem tr_take {X : Ctx} {M : MachineState} {t : Model.TState} {e : E}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hT : Tr X M t)
    (hg : t.sponge.ground = some e) :
    M.getMem (X.regs .x10 + 8#64) = (Model.limbs t.sponge.sample.1).1 ∧
    M.getMem (X.regs .x10 + 16#64) = (Model.limbs t.sponge.sample.1).2 ∧
    Tr X (M.setMem (X.regs .x10) 0#64) (smp t) := by
  have hn := hT.1.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  obtain ⟨-, h8, h16, hT'⟩ := hT.1.sample_take (tr_bs hP hT) hg
  refine ⟨h8, h16, ⟨hT', Eq.trans ?_ hT.2⟩⟩
  unfold proofAddr
  rw [MachineState.getMem_setMem_ne fun e => by
    have := congrArg BitVec.toNat e
    rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] at this
    simp only [GenF.Layouts.Transcript.proof] at this
    omega]

/-- A store to the transcript's first word is inside the transcript. -/
theorem fw_tr {X : Ctx} {M : MachineState} {v : Word} : FrameW (TW X) M (M.setMem (X.regs .x10) v) := fun a ha =>
  MachineState.getMem_setMem_ne fun e => ha (.inr (by
    subst e; unfold TrR; simp only [GenF.Layouts.Transcript.byteSize]; omega))

theorem tr_win {X : Ctx} {top : Word} {m : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hW : WindowsH X.env top m)
    (hx2 : X.regs .x2 = top) :
    (X.regs .x10).toNat % 8 = 0 ∧
    (top.toNat ≤ (X.regs .x10).toNat ∨ (X.regs .x10).toNat + 360 ≤ X.env.stackLimit.toNat) ∧
    (X.regs .x10).toNat + 360 ≤ 0xc0000000 ∧ (top.toNat ≤ (X.regs .x10).toNat ∨
      (0x10000000 ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 360 ≤ 0x78000000 ∧
        (X.regs .x10).toNat + 360 ≤ X.env.staticLo.toNat)) := by
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hsa := (TranscriptStep.sponge0 hP.1.1).aligned
  simp only [Layouts.Sponge.byteAlign] at hsa
  have hd := hP.1.2.1
  unfold DstOk at hd
  rw [hx2] at hd
  simp only [GenF.Layouts.Transcript.byteSize] at hd
  omega

/-- **`duplex` from the frame on the caller's transcript** where no challenge waits: the challenge in lanes `0`, `1`
and the transcript at `smp t`. -/
theorem tr_duplex {X : Ctx} {top : Word} {m M m1 : MachineState} {t : Model.TState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hW : WindowsH X.env top m)
    (hx2 : X.regs .x2 = top) (hsp : X.sp.toNat ≤ top.toNat) (hT : Tr X M t) (hg : t.sponge.ground = none)
    (hs : SpongeAt m1 (X.regs .x10) t.sponge.duplex)
    (hf : FrameW (StackW X.env X.sp fun a => (X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Sponge.byteSize) M m1) :
    m1.getMem (X.regs .x10 + 24#64) = (Model.limbs t.sponge.sample.1).1 ∧
    m1.getMem (X.regs .x10 + 32#64) = (Model.limbs t.sponge.sample.1).2 ∧ Tr X m1 (smp t) := by
  have hA := tr_win hP hW hx2
  have hn := hT.1.nowrap
  have hR := hP.1.2.2.1
  rw [← hT.2] at hR
  unfold ReadOk at hR
  have hl := X.env.layout
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Proof.byteSize] at hn hR ⊢
  have e328 : (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = (X.regs .x10).toNat + 328 :=
    toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)
  have hpa : proofAddr m1 (X.regs .x10) = proofAddr M (X.regs .x10) := hf _ fun h => by
    simp only [StackW, GenF.Layouts.Sponge.byteSize] at h
    rw [e328] at h
    omega
  have hx := congrArg BitVec.toNat hx2
  have hT1 := hT.1.of_duplex (tr_bs hP hT) hs hf (by simp only [GenF.Layouts.Transcript.byteSize]; omega) (by
    rcases hR with h | ⟨-, h | h⟩
    · simp at h
    · exact .inl (by simp only [GenF.Layouts.Proof.byteSize]; omega)
    · exact .inr (by omega))
  obtain ⟨h24, h32, hT2⟩ := hT1.sample_squeeze hg
  exact ⟨h24, h32, hT2, hpa.trans hT.2⟩

/-- **`duplex`'s arguments from the frame**: the sponge at the transcript, writable from `X.sp`. -/
theorem dx_pre {X : Ctx} {top : Word} {m M : MachineState} {t : Model.TState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hW : WindowsH X.env top m)
    (hx2 : X.regs .x2 = top) (hsp : X.sp.toNat ≤ top.toNat) (hT : Tr X M t) :
    SpongeAt M (X.regs .x10) t.sponge ∧ DstOk X.env X.sp (X.regs .x10) GenF.Layouts.Sponge.byteSize := by
  have hA := tr_win hP hW hx2
  have hd := hP.1.2.1
  rw [hx2] at hd
  refine ⟨TranscriptStep.sponge0 hT.1, ?_⟩
  unfold DstOk at hd ⊢
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Sponge.byteSize] at hd ⊢
  omega

/-- `duplex`'s frame inside the caller's stack and transcript. -/
theorem dx_frame {X : Ctx} {M m1 : MachineState}
    (hf : FrameW (StackW X.env X.sp fun a => (X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Sponge.byteSize) M m1) : FrameW (TW X) M m1 :=
  hf.mono fun a h => by
    unfold TW TrR
    simp only [StackW, GenF.Layouts.Sponge.byteSize, GenF.Layouts.Transcript.byteSize] at h ⊢
    omega

theorem bottom_le_hi {l : HoleList} {live : List Hole} (hc : Canon l live) (hbt : l.bottom ≤ l.top) :
    l.bottom ≤ l.hi := by
  unfold HoleList.hi topOf
  rcases holes_cases l.holes with he | ⟨init, last, he⟩
  · simp only [he, List.getLast?_nil]; exact hbt
  · simp only [he, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    have := hc.hole last (by rw [he]; simp)
    split <;> simp only [Hole.stop] at * <;> omega

/-- **A call's top**: at most its entry's bound plus its drift, with or without room. -/
theorem hi_post1 {ae : AllocEnv} {h h' : LHeap} {live own live' : List Hole} {τ D : Nat} (hg : GhostOk ae h live)
    (hτ : h.list.hi ≤ τ) (hg' : GhostOk ae h' live') (hr : PostRel live own τ D live') (hbt : ae.bottom ≤ ae.top) :
    h'.list.hi ≤ τ + D := by
  have hb : ae.bottom ≤ τ := by
    have := bottom_le_hi hg.2.2.1 (by rw [hg.1, hg.2.1]; exact hbt)
    rw [hg.1] at this; omega
  by_cases hroom : τ + D ≤ ae.top
  · exact hr.hi_le hg hτ hg' hroom hb
  · have := hg'.2.2.1.hi_le_top
    rw [hg'.2.1] at this; omega

/-- **A heap-allocating call's write set from the frame**, its output a frame slot of `w` bytes at `o1`: a step's. -/
theorem heapW_step {X : Ctx} {lv : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word}
    {M : MachineState} {o1 w : Nat} {a : Word} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) (hw : o1 + w ≤ 0x380) (hw0 : 0 < w) (h2 : regs .x2 = X.sp)
    (hout : ∀ a, Out regs M a → (X.at_ o1).toNat ≤ a.toNat ∧ a.toNat < (X.at_ o1).toNat + w)
    (h : HeapW X.env lv [] Out regs M a) : StepW X.env lv (X.regs .x2) a := by
  have e := Ctx.at_toNat hlo hhi (o := o1) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold HeapW MayWriteH at h
  rw [h2] at h
  rcases h with h | h | h | h
  · exact .inl ⟨h.1, by omega⟩
  · have := hout a h; exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **What a heap-allocating call from the frame keeps**: the frame, the transcript, every frame slot outside its
output, the function's blocks; its top at most the bound plus its drift. -/
theorem call_keep {X : Ctx} {own lv live' : List Hole} {δ D o1 w : Nat} {h h' g0 : LHeap} {r r' regs : Reg → Word}
    {M m1 : MachineState} {t : Model.TState} {Out : (Reg → Word) → MachineState → Word → Prop}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hE0 : AllocAt X.env.alloc X.m g0 X.live) (hF : Fr X r M) (hT : Tr X M t)
    (hAt : AllocAt X.env.alloc M h lv) (hperm : lv.Perm (own ++ X.live)) (hgh : h.list.hi ≤ X.τ + δ)
    (hw : o1 + w ≤ 0x318) (hw0 : 0 < w) (h2 : regs .x2 = X.sp)
    (hout : ∀ a, Out regs M a → (X.at_ o1).toNat ≤ a.toNat ∧ a.toNat < (X.at_ o1).toNat + w)
    (hk : ∀ a, ¬ HeapW X.env lv [] Out regs M a → m1.getMem a = M.getMem a)
    (hc : m1.code = M.code) (r2 : r' .x2 = X.sp)
    (hA' : AllocAt X.env.alloc m1 h' live') (hpr : PostRel lv [] (X.τ + δ) D live') (hD : Dg X M) :
    Fr X r' m1 ∧ Tr X m1 t ∧ h'.list.hi ≤ X.τ + δ + D ∧
      (∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ o1 ∨ o1 + w ≤ o) → m1.getMem (X.at_ o) = M.getMem (X.at_ o)) ∧
      (∀ b ∈ lv, b ∉ X.live → Agree M m1 (b.addr / 8 * 8) (b.addr + b.size)) ∧ Dg X m1 := by
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hkS : FrameW (StepW X.env lv (X.regs .x2)) M m1 := fun a ha =>
    hk a fun hw' => ha (heapW_step hlo hhi (by omega) hw0 h2 hout hw')
  have hkL : FrameW (StepW X.env X.live (X.regs .x2)) M m1 := hkS.mono fun a ha => ha.mono hlv le_rfl
  have sl : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ o1 ∨ o1 + w ≤ o) → m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho hs => hk _ fun hw' => by
      have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
      have e1 := Ctx.at_toNat hlo hhi (o := o1) (by omega)
      have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
      have hl := X.env.layout
      have hss := X.env.stat_le_stack
      unfold HeapW MayWriteH at hw'
      rw [h2] at hw'
      rcases hw' with h | h | h | ⟨h1, h3, -⟩
      · omega
      · have := hout _ h; omega
      · omega
      · omega
  refine ⟨fr_keep hlo hP hF (hkL.mono fun a ha => .inl ha) (fun o ho => sl o ?_ ?_) r2 hc,
    tr_keep hlo' hae hP hE0 hkL hT, hi_post1 hAt.1 hgh hA'.1 hpr hok.2.1, sl, fun b hb hbn =>
    own_agreeT hAt.1 hlo' hlv hP.2.2.1 (hkS.mono fun a ha => .inl ha) hb hbn,
    dg_keep hlo' hP hAt.1 hlv (hkS.mono fun a ha => .inl ha) hD⟩
  all_goals simp only [frSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega

/-- **`powers` stopped: no room for `vsoP`** (`scales`' buffer is its second term). -/
theorem stop_pw {X : Ctx} (h : ¬ Room X.env.alloc (X.τ + allocP (16 * X.n)) (powersP X.n)) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := fun hR => h (by
  unfold Room vsoP at *
  unfold Ctx.n at h ⊢
  simp only [GenF.Layouts.E.byteSize] at hR
  omega)

/-- **`derive_config` stopped: no room for `vsoP`** (its 256 bytes are `baseP`'s last term). -/
theorem stop_cfg {X : Ctx} (h : ¬ Room X.env.alloc (X.τ + (allocP (16 * X.n) + powersP X.n)) 256) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := fun hR => h (by
  unfold Room vsoP at *
  unfold Ctx.n at h ⊢
  simp only [GenF.Layouts.E.byteSize] at hR
  omega)

/-- **What a call on the caller's transcript from the frame keeps**: the frame, the allocator, every frame slot, the
function's blocks. -/
theorem tw_keep {X : Ctx} {own lv : List Hole} {g : LHeap} {r r' : Reg → Word} {M M' : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hF : Fr X r M)
    (hAt : AllocAt X.env.alloc M g lv) (hperm : lv.Perm (own ++ X.live)) (hk : FrameW (TW X) M M')
    (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) :
    Fr X r' M' ∧ AllocAt X.env.alloc M' g lv ∧ (∀ o, o < 0x380 → M'.getMem (X.at_ o) = M.getMem (X.at_ o)) ∧
      (∀ b ∈ own, b ∉ X.live → Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) := by
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have sl := fun (o : Nat) (ho : o < 0x380) => tw_slot hP hlo hhi hk ho
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hkS : FrameW (fun a => StepW X.env lv (X.regs .x2) a ∨ TrR X a) M M' :=
    hk.mono fun a ha => tw_step hlo ha
  have hAt' : AllocAt X.env.alloc M' g lv := by
    have hl := X.env.layout
    have hss := X.env.stat_le_stack
    have hok := X.env.alloc_ok
    unfold AllocEnv.Ok at hok
    have hOT := hP.2.2.1
    have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
    refine Auto.allocAt_frame hAt hk fun a ha => ?_
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Auto.keepA_out hAt.1 ⟨by omega, by omega⟩
    · simp only [GenF.Layouts.Transcript.byteSize] at h2 hOT
      rcases hOT with h | ⟨h3, h4⟩ | ⟨b, hb, h3, h4⟩
      · omega
      · exact Auto.keepA_out hAt.1 ⟨by omega, by omega⟩
      · have hm := hAt.1.2.2.1.mem (List.mem_append_right _ (hlv b hb))
        have e1 := hAt.1.1
        have e2 := hAt.1.2.1
        simp only [Hole.stop] at hm
        exact Auto.keepA_live hAt.1 (by omega) (hlv b hb) (by simp only [Hole.Mem, Hole.stop]; omega)
  refine ⟨fr_keep hlo hP hF (hk.mono fun a ha => tw_step hlo ha) (fun o ho => sl o (by
    simp only [frSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)) h2 hc, hAt', sl,
    fun b hb hbn => own_agreeT hAt.1 hlo' hlv hP.2.2.1 hkS (hperm.symm.subset (List.mem_append_left _ hb)) hbn⟩

/-- **`dot` panicked**: the lengths differ, the Model's panic. -/
theorem stop_dot {X : Ctx} (h512 : X.n ≤ 512) (h : Model.dotRust (scOf X) (X.cs.map (·.2)) = none) :
    vsoFail X.t X.d X.cs X.regs := by
  refine ⟨h512, _, _, rfl, ?_⟩
  simp only
  rw [show (Model.powersM (Model.limbs X.t.sponge.sample.1) X.cs.length).map Model.ofLimbsW = scOf X from rfl, h]
  trivial

/-- **`dot`'s slices** at label 89: `scales` and `values`. -/
theorem v178_sl {X : Ctx} {bV bS : List Hole} {r : Reg → Word} {M : MachineState} {sp : Word}
    (hae : X.env.alloc = AllocEnv.image) (h : V178 X bV bS r M) :
    ESliceH X.env sp (r .x10) (r .x11) (scOf X) M ∧ ESliceH X.env sp (r .x12) (r .x13) (X.cs.map (·.2)) M := by
  obtain ⟨-, -, -, -, -, ⟨g, lv, hAt, hperm, -, -⟩, ⟨hb, hlt, hL⟩, ⟨hev, -⟩, h10, h11, h12, h13, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hsub : ∀ b ∈ bV ++ bS, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_left _ hb)
  have hl := X.env.layout
  refine ⟨?_, ?_⟩
  · have := ESliceH.of_eVecAtH_allocAt (top := sp) hev hAt (fun b hb => hsub b (List.mem_append_right _ hb))
      (by omega)
    rw [X.at_add, X.at_add] at this
    rw [h10, h11]
    exact this
  · rw [h12, h13]
    refine ⟨by simp [Ctx.n], by rw [List.map_map]; exact hL, ?_⟩
    rcases Nat.eq_zero_or_pos X.n with h0 | hpos
    · exact .inl (by unfold Ctx.n at h0; simpa using h0)
    refine .inr ?_
    rcases hb with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · simp only [GenF.Layouts.E.byteSize] at h0; omega
    obtain ⟨hb1, hb2, hb3⟩ := allocAt_block hAt (hsub b (by simp))
    have hsz := le_alignSize (GenF.Layouts.E.byteSize * X.n)
    rw [← hbs] at hsz
    simp only [List.length_map, GenF.Layouts.E.byteSize] at hsz ⊢
    unfold Ctx.n at hsz
    exact ⟨by rw [← hba]; exact hb3, inWindow_iff.2 (.inl ⟨by omega, by omega⟩), .inl (by omega)⟩

/-- **The target** (label 90): what `dot`, writing only its stack, keeps. -/
theorem v90_of {X : Ctx} {bV bS : List Hole} {r r' : Reg → Word} {M m1 : MachineState} {v : E} {g0 : LHeap}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hE0 : AllocAt X.env.alloc X.m g0 X.live) (hV : V178 X bV bS r M)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) M m1) (hc : m1.code = M.code)
    (h2 : r' .x2 = X.sp) (hR : Rk X r') (hv : Model.dotRust (scOf X) (X.cs.map (·.2)) = some v)
    (e10 : r' .x10 = (Model.limbs v).1) (e11 : r' .x11 = (Model.limbs v).2) : V90 X bV bS v r' m1 := by
  obtain ⟨h512, hF, hA, hT, -, ⟨g, lv, hAt, hperm, hfr, hgh⟩, ⟨hb, hlt, hL⟩, ⟨hev, s8, s10, s18⟩, -, -, -, -, hD⟩ :=
    hV
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hD' := dg_keep hlo' hP hAt.1 hlv (hk.mono fun a ha => .inl (StepW.stack ha.1 (by omega))) hD
  obtain ⟨kF, kA, sl, ag⟩ := tw_keep hlo hhi hP hF hAt hperm (hk.mono fun a ha => .inl ha) hc h2
  have hkS : FrameW (StepW X.env X.live (X.regs .x2)) M m1 := hk.mono fun a ha => StepW.stack ha.1 (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := hA
  have e108 := sl 0x108 (by omega)
  refine ⟨h512, kF, ⟨(sl _ (by omega)).trans a1, (sl _ (by omega)).trans a2, (sl _ (by omega)).trans a3,
    (sl _ (by omega)).trans a4⟩, tr_keep hlo' hae hP hE0 hkS hT, hR, ⟨g, lv, kA, hperm, hfr, hgh⟩,
    ⟨by rw [e108]; exact hb, by rw [e108]; exact hlt, ?_⟩, ⟨?_, (sl _ (by omega)).trans s8, (sl _ (by omega)).trans s10,
    (sl _ (by omega)).trans s18⟩, hv, ⟨e10, e11⟩, hD'⟩
  · rw [e108]
    exact elist_agree (by rw [List.length_map]; exact hb) (fun b hb' => ag b (List.mem_append_left _ hb')
      (hfr b (List.mem_append_left _ hb'))) hL
  · refine EVecAtH.agree hev ?_ ?_ ?_ fun b hb' => ag b (List.mem_append_right _ hb')
      (hfr b (List.mem_append_right _ hb'))
    all_goals
      rw [X.at_add]
      exact sl _ (by simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]; omega)

/-- **What stores into the function's own frame keep**: the frame (its saved registers' slots untouched), the
allocator, the function's blocks. -/
theorem sk_keep {X : Ctx} {own lv : List Hole} {g : LHeap} {r r' : Reg → Word} {M M' : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hF : Fr X r M)
    (hAt : AllocAt X.env.alloc M g lv) (hperm : lv.Perm (own ++ X.live)) (hk : FrameW (StkW X) M M')
    (hsl : ∀ o ∈ frSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) :
    Fr X r' M' ∧ AllocAt X.env.alloc M' g lv ∧
      (∀ b ∈ own, b ∉ X.live → Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) := by
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hkS : FrameW (fun a => StepW X.env lv (X.regs .x2) a ∨ TrR X a) M M' :=
    hk.mono fun a ha => .inl (stk_step ha)
  have hAt' : AllocAt X.env.alloc M' g lv := by
    have hl := X.env.layout
    have hss := X.env.stat_le_stack
    have hok := X.env.alloc_ok
    unfold AllocEnv.Ok at hok
    refine Auto.allocAt_frame hAt hk fun a ha => ?_
    obtain ⟨h1, h2⟩ := ha
    exact Auto.keepA_out hAt.1 ⟨by omega, by omega⟩
  exact ⟨fr_keep hlo hP hF (hk.mono fun a ha => .inl (stk_step ha)) hsl h2 hc, hAt',
    fun b hb hbn => own_agreeT hAt.1 hlo' hlv hP.2.2.1 hkS (hperm.symm.subset (List.mem_append_left _ hb)) hbn⟩

/-- **Closure 1's environment stored** (label 88): `dot`'s arguments. -/
theorem v178_of {X : Ctx} {bV bS : List Hole} {r r' : Reg → Word} {M : MachineState} {g0 : LHeap}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hE0 : AllocAt X.env.alloc X.m g0 X.live) (hV : V81 X bV bS r M) (h2 : r' .x2 = X.sp) (hR : Rk X r')
    (e10 : r' .x10 = M.getMem (X.at_ 0x1f8)) (e11 : r' .x11 = M.getMem (X.at_ 0x200))
    (e12 : r' .x12 = M.getMem (X.at_ 0x108)) (e13 : r' .x13 = BitVec.ofNat 64 X.n) :
    V178 X bV bS r' (((M.setMem (X.at_ 0x208) (X.regs .x14)).setMem (X.at_ 0x210) (BitVec.ofNat 64 X.n)).setMem
      (X.at_ 0x218) (X.at_ 0x1f0)) := by
  obtain ⟨h512, hF, hA, hT, -, ⟨g, lv, hAt, hperm, hfr, hgh⟩, ⟨hb, hlt, hL⟩, hev, -, -, hD⟩ := hV
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hk : FrameW (StkW X) M (((M.setMem (X.at_ 0x208) (X.regs .x14)).setMem (X.at_ 0x210)
      (BitVec.ofNat 64 X.n)).setMem (X.at_ 0x218) (X.at_ 0x1f0)) :=
    fws (fws (fws (FrameW.refl _ _) (at_stk hlo hhi (by omega))) (at_stk hlo hhi (by omega)))
      (at_stk hlo hhi (by omega))
  have sl : ∀ o, o < 0x208 ∨ 0x218 < o → o < 0x380 → (((M.setMem (X.at_ 0x208) (X.regs .x14)).setMem (X.at_ 0x210)
      (BitVec.ofNat 64 X.n)).setMem (X.at_ 0x218) (X.at_ 0x1f0)).getMem (X.at_ o) = M.getMem (X.at_ o) := by
    intro o ho ho'
    unfold Ctx.at_
    simp (disch := omega) only [sm_off]
  obtain ⟨kF, kA, ag⟩ := sk_keep hlo hP hF hAt hperm hk (fun o ho => sl o (by
    simp only [frSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega) (by
    simp only [frSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega))
    (by simp only [MachineState.code_setMem]) h2
  have hkS : FrameW (StepW X.env X.live (X.regs .x2)) M _ := hk.mono fun a ha => stk_step ha
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hD' := dg_keep hlo' hP hAt.1 hlv (hk.mono fun a ha => .inl (stk_step ha)) hD
  obtain ⟨a1, a2, a3, a4⟩ := hA
  have e108 := sl 0x108 (by omega) (by omega)
  refine ⟨h512, kF, ⟨(sl _ (by omega) (by omega)).trans a1, (sl _ (by omega) (by omega)).trans a2,
    (sl _ (by omega) (by omega)).trans a3, (sl _ (by omega) (by omega)).trans a4⟩, tr_keep hlo' hae hP hE0 hkS hT,
    hR, ⟨g, lv, kA, hperm, hfr, hgh⟩, ⟨by rw [e108]; exact hb, by rw [e108]; exact hlt, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    by rw [sl _ (by omega) (by omega)]; exact e10, by rw [sl _ (by omega) (by omega)]; exact e11,
    by rw [sl _ (by omega) (by omega)]; exact e12, e13, hD'⟩
  · rw [e108]
    exact elist_agree (by rw [List.length_map]; exact hb) (fun b hb' => ag b (List.mem_append_left _ hb')
      (hfr b (List.mem_append_left _ hb'))) hL
  · refine EVecAtH.agree hev ?_ ?_ ?_ fun b hb' => ag b (List.mem_append_right _ hb')
      (hfr b (List.mem_append_right _ hb'))
    all_goals
      rw [X.at_add]
      exact sl _ (by simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]; omega)
        (by simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]; omega)
  · unfold Ctx.at_
    simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq]
  · rw [x15_eq hP]
    unfold Ctx.at_
    simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq]
  · unfold Ctx.at_
    simp (disch := omega) only [MachineState.getMem_setMem_eq]

/-- **What `derive_config` kept** (label 97): `V90`'s pieces, the target moved to `x22`, `x20`. -/
theorem v194_of {X : Ctx} {bV bS bC lv : List Hole} {target : E} {r' : Reg → Word} {M m1 : MachineState}
    (h512 : X.n ≤ 512) (hA : ArgsE X M) (hVa : ValsAt X M bV) (hSc : ScAt X M (scOf X) bS)
    (hperm : lv.Perm (bV ++ bS ++ X.live)) (hfr : ∀ b ∈ bV ++ bS, b ∉ X.live)
    (hdot : Model.dotRust (scOf X) (X.cs.map (·.2)) = some target) (kF : Fr X r' m1) (kT : Tr X m1 (smp X.t))
    (sl : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x220 ∨ 0x220 + 64 ≤ o) → m1.getMem (X.at_ o) = M.getMem (X.at_ o))
    (ag : ∀ b ∈ lv, b ∉ X.live → Agree M m1 (b.addr / 8 * 8) (b.addr + b.size)) (hR : Rk X r')
    (e22 : r' .x22 = (Model.limbs target).1) (e20 : r' .x20 = (Model.limbs target).2)
    (hHp : Hp X m1 (bV ++ bS ++ bC) (baseP X.n)) (hD : Dg X m1) : V194 X bV bS bC target r' m1 := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  obtain ⟨hb, hlt, hL⟩ := hVa
  obtain ⟨hev, s8, s10, s18⟩ := hSc
  have e108 := sl 0x108 (by omega) (by omega)
  refine ⟨h512, kF, ⟨(sl _ (by omega) (by omega)).trans a1, (sl _ (by omega) (by omega)).trans a2,
    (sl _ (by omega) (by omega)).trans a3, (sl _ (by omega) (by omega)).trans a4⟩, kT, hR, hHp,
    ⟨by rw [e108]; exact hb, by rw [e108]; exact hlt, ?_⟩, ⟨?_, (sl _ (by omega) (by omega)).trans s8,
    (sl _ (by omega) (by omega)).trans s10, (sl _ (by omega) (by omega)).trans s18⟩, hdot, ⟨e22, e20⟩, hD⟩
  · rw [e108]
    exact elist_agree (by rw [List.length_map]; exact hb) (fun b hb' => ag b
      (hperm.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb'))) (hfr b (List.mem_append_left _ hb')))
      hL
  · refine EVecAtH.agree hev ?_ ?_ ?_ fun b hb' => ag b
      (hperm.symm.subset (List.mem_append_left _ (List.mem_append_right _ hb'))) (hfr b (List.mem_append_right _ hb'))
    all_goals
      rw [X.at_add]
      exact sl _ (by simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]; omega)
        (by simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]; omega)

/-! ### The Model after `derive_config` -/

theorem sample_run (X : Ctx) : Model.TM.sample.run X.t = some (X.t.sponge.sample.1, smp X.t) := rfl

theorem require_run {X : Ctx} (h512 : X.n ≤ 512) :
    StateT.run (Model.TM.require (X.cs.length ≤ 512)) X.t = some ((), X.t) := by
  simp [StateT.run, Model.TM.require, show X.cs.length ≤ 512 from h512]

/-- **No config: the Model is `none`** (`XC`'s `ResErr`). -/
theorem run_none {X : Ctx} {target : E} (h512 : X.n ≤ 512)
    (hdot : Model.dotRust (scOf X) (X.cs.map (·.2)) = some target)
    (hd : Model.deriveConfigRust X.logN X.rate = none) : X.run = none := by
  have hdot' : Model.dotRust ((Model.powersM (Model.limbs X.t.sponge.sample.1) X.cs.length).map Model.ofLimbsW)
      (X.cs.map (·.2)) = some target := hdot
  have hd' : Model.deriveConfigRust (X.regs .x12).toNat (X.regs .x13).toNat = none := hd
  unfold Ctx.run vsoRun
  simp [Model.verifyStackedOpeningRust, Model.verifyWhirRust, StateT.run_bind, require_run h512, sample_run, hdot',
    hd', Model.TM.ofOption]
  intro a b h
  cases h

/-- **No config: no panic** (`XC`'s `ResNoFail`). -/
theorem fail_none {X : Ctx} {target : E}
    (hdot : Model.dotRust (scOf X) (X.cs.map (·.2)) = some target)
    (hd : Model.deriveConfigRust X.logN X.rate = none) : ¬ vsoFail X.t X.d X.cs X.regs := by
  rintro ⟨-, c, t₁, hc, hf⟩
  rw [sample_run] at hc
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hc)
  have hdot' : Model.dotRust ((Model.powersM (Model.limbs X.t.sponge.sample.1) X.cs.length).map Model.ofLimbsW)
      (X.cs.map (·.2)) = some target := hdot
  have hd' : Model.deriveConfigRust (X.regs .x12).toNat (X.regs .x13).toNat = none := hd
  simp only [hdot', hd'] at hf

/-- **The rest at level 0's head** (C2's `Rest`): the levels from the challenge's transcript. -/
theorem rest_a1 {X : Ctx} {target : E} {cfg : Model.WhirConfigRust} (h512 : X.n ≤ 512)
    (hdot : Model.dotRust (scOf X) (X.cs.map (·.2)) = some target)
    (hd : Model.deriveConfigRust X.logN X.rate = some cfg) :
    Rest X (levelRest X cfg (scOf X) 0 ⟨target, [], [], X.d⟩) (smp X.t) := by
  have hdot' : Model.dotRust ((Model.powersM (Model.limbs X.t.sponge.sample.1) X.cs.length).map Model.ofLimbsW)
      (X.cs.map (·.2)) = some target := hdot
  have hd' : Model.deriveConfigRust (X.regs .x12).toNat (X.regs .x13).toNat = some cfg := hd
  unfold Rest Ctx.run vsoRun levelRest
  simp [Model.verifyStackedOpeningRust, Model.verifyWhirRust, StateT.run_bind, require_run h512, sample_run, hdot',
    hd', Model.TM.ofOption]
  rfl

/-- **The panic at level 0's head** (C2's `PRest`, `BoolVerdict` only): the levels' from the challenge's
transcript. -/
theorem prest_a1 {X : Ctx} {target : E} {cfg : Model.WhirConfigRust} (h512 : X.n ≤ 512)
    (hdot : Model.dotRust (scOf X) (X.cs.map (·.2)) = some target)
    (hd : Model.deriveConfigRust X.logN X.rate = some cfg) :
    PRest X (levelFail X cfg (scOf X) 0 ⟨target, [], [], X.d⟩) (smp X.t) := by
  have hdot' : Model.dotRust ((Model.powersM (Model.limbs X.t.sponge.sample.1) X.cs.length).map Model.ofLimbsW)
      (X.cs.map (·.2)) = some target := hdot
  have hd' : Model.deriveConfigRust (X.regs .x12).toNat (X.regs .x13).toNat = some cfg := hd
  unfold PRest levelFail
  constructor
  · rintro ⟨-, c, t₁, hc, hf⟩
    rw [sample_run] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
    simp only [hdot', hd'] at hf
    exact hf
  · intro hf
    refine ⟨h512, _, _, sample_run X, ?_⟩
    simp only [hdot', hd']
    exact hf

/-- **`XC`** (label 1427): no config, `Err`'s word in `x9`, `scales` and `values` to free. -/
theorem xc_of {X : Ctx} {bV bS : List Hole} {target : E} {r r' : Reg → Word} {M : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (h : V194n X bV bS target r M)
    (h2 : r' .x2 = X.sp) (h9 : r' .x9 = M.getMem (X.at_ 0x228)) (h23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap) :
    XCAt X r' M := by
  obtain ⟨⟨h512, hF, ⟨-, -, a110, af0⟩, -, -, ⟨g, lv, hAt, hperm, -, -⟩, ⟨hvb, hvlt, -⟩, ⟨hsv, -⟩, hdot, -, -⟩, hd,
    -, herr⟩ := h
  have hF' : Fr X r' M := ⟨h2, hF.2⟩
  have eS : blkS M X.sp 0x1f0 0x1f8 4 = bS := pvecSl_blocks (sh := 4) hsv
  have eV : blkG M X.sp = bV := by
    unfold blkG
    rw [show X.sp + 0x110#64 = X.at_ 0x110 from rfl, show X.sp + 0x108#64 = X.at_ 0x108 from rfl,
      show X.sp + 0xf0#64 = X.at_ 0xf0 from rfl, a110, x15_eq hP, af0]
    simp only [GenF.Layouts.E.byteSize] at hvb hvlt af0 ⊢
    have := n_lt hP
    refine vecBlocks_of (by omega) ?_ (by omega) hvb
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlv : lv.Perm ((blkS M X.sp 0x1f0 0x1f8 4 ++ blkG M X.sp) ++ X.live) := by
    rw [eS, eV]
    refine hperm.trans (List.perm_iff_count.2 fun a => ?_)
    simp only [List.count_append, List.append_nil]
    omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSt, -⟩ := id hF
  refine ⟨r' .x8, r' .x22, ⟨hF', ⟨⟨h2, h23, FrameW.refl _ _, hSt, rfl⟩, rfl, rfl, rfl,
    ⟨_ ++ X.live, ⟨g, allocAt_perm hAt hlv⟩, (hlv.nodup_iff.1 (canon_nodup hAt.1.2.2.1)).of_append_left,
      fun b hb => List.mem_append_left _ hb, diff_append_self _ _⟩⟩, ?_, ?_, ?_⟩, hd⟩
  · intro hw
    exact absurd (h9.symm.trans hw) herr.ne_ok
  · exact fun _ => run_none h512 hdot hd
  · exact fun _ => fail_none hdot hd

/-! ### The config to the frame -/

/-- **The ladder's shape**: three lists of one length, level 0 folding six. -/
theorem cfg_facts {a b : Nat} {cfg : Model.WhirConfigRust} (hd : Model.deriveConfigRust a b = some cfg) :
    cfg.logInvRates.length = cfg.folds.length ∧ cfg.queries.length = cfg.folds.length ∧ cfg.folds[0]? = some 6 := by
  rw [Model.deriveConfigRust_eq] at hd
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.1 hd
  obtain ⟨-, hne, h6, -, -⟩ := Model.ladder_facts hls
  refine ⟨by simp [Model.configOf], by simp [Model.configOf], ?_⟩
  cases ls with
  | nil => exact absurd rfl hne
  | cons l ls => simpa [Model.configOf] using h6

/-- **A `Vec<usize>` with its header copied to frame slots** `c`, `q` (and `l`), its buffer kept. -/
theorem sv_of {X : Ctx} {M M' : MachineState} {o c q : Nat} {l : Option Nat} {xs : List Nat} {bs : List Hole}
    (h : UsizeVecAtH M (X.at_ o) xs bs) (hc : M'.getMem (X.at_ c) = M.getMem (X.at_ o))
    (hq : M'.getMem (X.at_ q) = M.getMem (X.at_ (o + 8)))
    (hl : ∀ l', l = some l' → M'.getMem (X.at_ l') = M.getMem (X.at_ (o + 16)))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) : SlotsVecH 8 UsizeAt X M' c q l xs bs := by
  obtain ⟨cap, ptr, buf, ebs, h0, h8, h16, hle, hlt, hw, hbuf, hlen, he, rfl⟩ := h
  have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    exact (he k (by omega) hk).2
  rw [hfl, List.append_nil] at hb ⊢
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Ctx.at_add] at h0 h8 h16
  have hB : BodyAtH 8 UsizeAt M cap ptr xs buf := ⟨hle, hlt, hw, hbuf, fun k hk => (he k hk (hlen ▸ hk)).1⟩
  refine ⟨cap, hc.trans h0, ?_, ?_⟩
  · rcases l with _ | l'
    · trivial
    · exact (hl l' rfl).trans h16
  · rw [hq, h8]
    exact hB.agree (by omega) hb fun p x _ h2 he => ⟨he.1, (h2 p (by omega) (by omega)).trans he.2⟩

/-- **A nonempty `Vec<usize>`'s first element**, its buffer a block of the allocator's. -/
theorem vec0 {X : Ctx} {M : MachineState} {g : LHeap} {lv : List Hole} {a : Word} {xs : List Nat}
    {bs : List Hole} (hae : X.env.alloc = AllocEnv.image) (h : UsizeVecAtH M a xs bs)
    (hAt : AllocAt X.env.alloc M g lv) (hsub : ∀ b ∈ bs, b ∈ lv) (hx : 0 < xs.length) :
    (M.getMem (a + 8#64)).toNat % 8 = 0 ∧ inWindow (M.getMem (a + 8#64)) 8 = true ∧
      (M.getMem (a + 8#64)).toNat + 8 ≤ X.env.alloc.top ∧ M.getMem (M.getMem (a + 8#64)) = BitVec.ofNat 64 xs[0] := by
  have he := h.elem hx
  obtain ⟨cap, ptr, buf, ebs, -, h8, -, hle, -, hw, hbuf, -, -, rfl⟩ := h
  simp only [GenF.Layouts.Vec.ptr] at h8 he
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, h8]
  rw [h8] at he
  obtain ⟨-, -, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at h0; omega
  obtain ⟨hb1, hb2, hb3⟩ := allocAt_block hAt (hsub b (by simp))
  have hsz := le_alignSize (usizeBytes * cap)
  rw [← hbs] at hsz
  simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at hsz he
  refine ⟨by rw [← hba]; exact hb3, inWindow_iff.2 (.inl ⟨by omega, by omega⟩), by omega, ?_⟩
  simpa using he.2

/-- The frame slots labels 97 to 146 write. -/
def a1Slots : List Nat :=
  [0xd8, 0x260, 0x268, 0x270, 0x278, 0x280, 0x288, 0xd0, 0x88, 0x98, 0xa0, 0xb8, 0xe8, 0x60, 0x90, 0x120, 0x100,
    0xb0]

/-- **C2 at level 0** (label 147): the config's fields in the frame, `alphas` and `glued` empty, the budget at
`baseP`, the rest the levels from the challenge's transcript. -/
theorem c2_of {X : Ctx} {cfg : Model.WhirConfigRust} {bV bS bC : List Hole} {target : E} {r r' : Reg → Word}
    {M M' : MachineState} {g0 : LHeap}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hE0 : AllocAt X.env.alloc X.m g0 X.live) (hV : V194s X cfg bV bS bC target r M)
    (hk : FrameW (StkW X) M M') (hc : M'.code = M.code)
    (hsl : ∀ o, o + 8 ≤ 0x380 → o ∉ a1Slots → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (wd8 : M'.getMem (X.at_ 0xd8) = M.getMem (X.at_ 0x228)) (wa0 : M'.getMem (X.at_ 0xa0) = M.getMem (X.at_ 0x220))
    (wd0 : M'.getMem (X.at_ 0xd0) = M.getMem (X.at_ 0x238)) (wb8 : M'.getMem (X.at_ 0xb8) = M.getMem (X.at_ 0x240))
    (wb0 : M'.getMem (X.at_ 0xb0) = M.getMem (X.at_ 0x248)) (w98 : M'.getMem (X.at_ 0x98) = M.getMem (X.at_ 0x250))
    (w88 : M'.getMem (X.at_ 0x88) = BitVec.ofNat 64 (min cfg.logInvRates.length cfg.folds.length))
    (w60 : M'.getMem (X.at_ 0x60) = M.getMem (X.at_ 0x248) + 0xffffffffffffffff#64)
    (w90 : M'.getMem (X.at_ 0x90) = M.getMem (X.at_ 0x258) + 1#64) (we8 : M'.getMem (X.at_ 0xe8) = 0#64)
    (w260 : M'.getMem (X.at_ 0x260) = 0#64) (w268 : M'.getMem (X.at_ 0x268) = 8#64)
    (w270 : M'.getMem (X.at_ 0x270) = 0#64) (w278 : M'.getMem (X.at_ 0x278) = 0#64)
    (w280 : M'.getMem (X.at_ 0x280) = 8#64) (w288 : M'.getMem (X.at_ 0x288) = 0#64)
    (w120 : M'.getMem (X.at_ 0x120) = BitVec.ofNat 64 X.env.alloc.heap)
    (w100 : M'.getMem (X.at_ 0x100) = X.regs .x10)
    (h2 : r' .x2 = X.sp) (r23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap) (r24 : r' .x24 = 0xffffffffffffffff#64)
    (r25 : r' .x25 = X.regs .x10) (r22 : r' .x22 = (Model.limbs target).1) (r20 : r' .x20 = (Model.limbs target).2)
    (r27 : r' .x27 = M.getMem (M.getMem (X.at_ 0x240))) (r16 : r' .x16 = M.getMem (M.getMem (X.at_ 0x228)))
    (r13 : r' .x13 = r' .x27 <<< 5) (r10 : r' .x10 = 1#64) (r14 : r' .x14 = M.getMem (X.at_ 0x258))
    (r9 : r' .x9 = 0x7ffffffffffffff8#64) :
    C2At X cfg (scOf X) 0 ⟨target, [], [], X.d⟩ (smp X.t) r' M' := by
  obtain ⟨⟨h512, hF, hA, hT, -, ⟨g, lv, hAt, hperm, hfr, hgh⟩, ⟨hvb, hvlt, hvL⟩, ⟨hev, s8, s10, s18⟩, hdot, -, hD⟩,
    hd, ⟨⟨bs₁, bs₂, hRv, hFv, rfl⟩, hql, hqd⟩⟩ := hV
  obtain ⟨hrl, hqL, h6⟩ := cfg_facts hd
  have hL0 : 0 < cfg.folds.length := by
    rcases hf : cfg.folds with _ | ⟨f, fs⟩
    · simp [hf] at h6
    · simp
  have hf0 : foldOf cfg 0 = 6 := by simp [foldOf, List.getD_eq_getElem?_getD, h6]
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have sl : ∀ o, o + 8 ≤ 0x380 → o ∉ a1Slots → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  obtain ⟨kF, kA, ag⟩ := sk_keep hlo hP hF hAt hperm hk (fun o ho => sl o (by
    simp only [frSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega) (by
    simp only [frSlots, List.mem_cons, List.not_mem_nil, or_false] at ho
    simp only [a1Slots, List.mem_cons, List.not_mem_nil, or_false]; omega)) hc h2
  have ag' : ∀ b ∈ bV ++ bS ++ (bs₁ ++ bs₂), Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := fun b hb => ag b hb
    (hfr b hb)
  have hkS : FrameW (StepW X.env X.live (X.regs .x2)) M M' := hk.mono fun a ha => stk_step ha
  rw [Ctx.at_add] at hRv hFv
  have hRv' : UsizeVecAtH M (X.at_ 0x220) cfg.logInvRates bs₁ := hRv
  have hFv' : UsizeVecAtH M (X.at_ 0x238) cfg.folds bs₂ := hFv
  obtain ⟨-, -, -, eR⟩ := vec0 hae hRv' hAt (fun b hb => hperm.symm.subset (by simp [hb])) (by omega)
  obtain ⟨-, -, -, eF⟩ := vec0 hae hFv' hAt (fun b hb => hperm.symm.subset (by simp [hb])) (by omega)
  rw [show X.at_ 0x238 + 8#64 = X.at_ 0x240 from X.at_add _ _] at eF
  rw [show X.at_ 0x220 + 8#64 = X.at_ 0x228 from X.at_add _ _] at eR
  obtain ⟨capF, ptrF, -, -, -, -, hF16, hFle, -, hFw, -⟩ := id hFv'
  have m248 : M.getMem (X.at_ 0x248) = BitVec.ofNat 64 cfg.folds.length := by
    simpa [GenF.Layouts.Vec.len, Ctx.at_add] using hF16
  have m258 : M.getMem (X.at_ 0x258) = BitVec.ofNat 64 cfg.queries.length := by
    simpa [GenF.Layouts.WhirConfig.queries, GenF.Layouts.SliceE.len, Ctx.at_add] using hql
  have hLt : cfg.folds.length < 2 ^ 61 := by
    simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at hFw
    omega
  have hn0 : (foldOf cfg 0) = cfg.folds[0] := by simp [foldOf, List.getD_eq_getElem?_getD, hL0]
  have hr0 : (rateOf cfg 0) = cfg.logInvRates[0]'(by omega) := by
    simp [rateOf, List.getD_eq_getElem?_getD, show 0 < cfg.logInvRates.length by omega]
  have e108 := sl 0x108 (by omega) (by decide)
  refine ⟨⟨⟨hd, hrl, hqL, hL0⟩, by simp, bV, bS, bs₁, bs₂, [], [], ⟨kF, ⟨⟨(sl _ (by omega) (by decide)).trans hA.1,
    (sl _ (by omega) (by decide)).trans hA.2.1, (sl _ (by omega) (by decide)).trans hA.2.2.1,
    (sl _ (by omega) (by decide)).trans hA.2.2.2⟩, w100, w120⟩, ⟨by rw [e108]; exact hvb, by rw [e108]; exact hvlt, ?_⟩,
    ⟨?_, (sl _ (by omega) (by decide)).trans s8, (sl _ (by omega) (by decide)).trans s10,
      (sl _ (by omega) (by decide)).trans s18⟩, ?_⟩, ?_, ⟨g, lv, kA, by simpa using hperm, by simpa using hfr, ?_⟩,
    tr_keep hlo' hae hP hE0 hkS hT⟩, .inl rfl, ⟨r23, r24, r25⟩, ⟨r22, r20⟩, ?_, ?_, r10, ?_, ?_, r9, by simp [aBefore],
    rfl, rest_a1 h512 hdot hd, prest_a1 h512 hdot hd⟩
  · rw [e108]
    exact elist_agree (by rw [List.length_map]; exact hvb) (fun b hb' => ag' b (by simp [hb'])) hvL
  · refine EVecAtH.agree hev ?_ ?_ ?_ fun b hb' => ag' b (by simp [hb'])
    all_goals
      rw [X.at_add]
      exact sl _ (by simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]; omega)
        (by simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, a1Slots]; decide)
  · refine ⟨sv_of hRv' wa0 wd8 (fun _ h => by cases h) fun b hb => ag' b (by simp [hb]),
      sv_of hFv' wd0 wb8 (fun _ h => by cases h; exact wb0) fun b hb => ag' b (by simp [hb]), ?_, w88, ?_, ?_, ?_⟩
    · intro k hk
      rw [w98]
      simpa [GenF.Layouts.WhirConfig.queries, GenF.Layouts.SliceE.ptr, Ctx.at_add] using hqd k hk
    · rw [w60, m248]
      obtain ⟨k, hk⟩ : ∃ k, cfg.folds.length = k + 1 := ⟨_, (Nat.sub_add_cancel hL0).symm⟩
      rw [hk, Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc]
      exact BitVec.add_zero _
    · rw [sl _ (by omega) (by decide), m258]
    · rw [w90, m258]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  · refine ⟨we8, ⟨0, 8#64, [], [], by rw [Ctx.at_add]; exact w260, by rw [Ctx.at_add]; exact w268,
      by rw [Ctx.at_add]; exact w270, le_refl _, by norm_num, by simp, BufH.nil _, rfl,
      fun k h => absurd h (by simp), rfl⟩, by rw [Ctx.at_add]; simp [GenF.Layouts.Vec.cap, w260, collectCap,
        collectCaps],
      ⟨0, 8#64, [], [], by rw [Ctx.at_add]; exact w278, by rw [Ctx.at_add]; exact w280,
      by rw [Ctx.at_add]; exact w288, le_refl _, by norm_num, by simp, BufH.nil _, rfl,
      fun k h => absurd h (by simp), rfl⟩, by rw [Ctx.at_add]; simp [GenF.Layouts.Vec.cap, w278, collectCap,
        collectCaps],
      dg_keep hlo' hP hAt.1 hlv (hk.mono fun a ha => .inl (stk_step ha)) hD⟩
  · have e : prefixP X.logN cfg X.cs 0 + grownP 0 0 = baseP X.n := by
      simp [prefixP, grownP, collectP, growGluedP, collectCaps, Ctx.n]
    simp only [List.length_nil, Nat.add_zero, e]
    exact hgh
  · rw [r27, eF, hn0]
  · rw [r16, eR, hr0]
  · rw [r13, r27, eF, ← hn0, hf0]
    apply BitVec.eq_of_toNat_eq
    simp [GenF.Layouts.FoldRound.byteSize]
  · rw [r14, m258, hqL]

/-- **What labels 97 to 146 read of the config**: `Ok`'s tag, the equal nonzero lengths, both buffers' first words. -/
theorem s9_facts {X : Ctx} {cfg : Model.WhirConfigRust} {bV bS bC : List Hole} {target : E} {r : Reg → Word}
    {M : MachineState} (hae : X.env.alloc = AllocEnv.image) (hV : V194s X cfg bV bS bC target r M) :
    M.getMem (X.at_ 0x220) ≠ 0xffffffffffffffff#64 ∧ 0 < cfg.folds.length ∧ cfg.folds.length < 2 ^ 61 ∧
      BitVec.ofNat 64 (min cfg.logInvRates.length cfg.folds.length) = BitVec.ofNat 64 cfg.folds.length ∧
      M.getMem (X.at_ 0x230) = BitVec.ofNat 64 cfg.folds.length ∧
      M.getMem (X.at_ 0x248) = BitVec.ofNat 64 cfg.folds.length ∧
      ((M.getMem (X.at_ 0x228)).toNat % 8 = 0 ∧ inWindow (M.getMem (X.at_ 0x228)) 8 = true ∧
        (M.getMem (X.at_ 0x228)).toNat + 8 ≤ X.env.alloc.top) ∧
      ((M.getMem (X.at_ 0x240)).toNat % 8 = 0 ∧ inWindow (M.getMem (X.at_ 0x240)) 8 = true ∧
        (M.getMem (X.at_ 0x240)).toNat + 8 ≤ X.env.alloc.top) ∧ M.getMem (M.getMem (X.at_ 0x240)) = 6#64 := by
  obtain ⟨⟨-, -, -, -, -, ⟨g, lv, hAt, hperm, -, -⟩, -⟩, hd, ⟨⟨bs₁, bs₂, hRv, hFv, rfl⟩, -, -⟩⟩ := hV
  obtain ⟨hrl, -, h6⟩ := cfg_facts hd
  have hL0 : 0 < cfg.folds.length := by
    rcases hf : cfg.folds with _ | ⟨f, fs⟩
    · simp [hf] at h6
    · simp
  rw [Ctx.at_add] at hRv hFv
  have hRv' : UsizeVecAtH M (X.at_ 0x220) cfg.logInvRates bs₁ := hRv
  have hFv' : UsizeVecAtH M (X.at_ 0x238) cfg.folds bs₂ := hFv
  obtain ⟨r1, r2, r3, -⟩ := vec0 hae hRv' hAt (fun b hb => hperm.symm.subset (by simp [hb])) (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := vec0 hae hFv' hAt (fun b hb => hperm.symm.subset (by simp [hb])) (by omega)
  rw [show X.at_ 0x238 + 8#64 = X.at_ 0x240 from X.at_add _ _] at f1 f2 f3 f4
  rw [show X.at_ 0x220 + 8#64 = X.at_ 0x228 from X.at_add _ _] at r1 r2 r3
  obtain ⟨capR, ptrR, -, -, hR0, -, hR16, -, -, hRw, -⟩ := id hRv'
  obtain ⟨capF, ptrF, -, -, -, -, hF16, hFle, -, hFw, -⟩ := id hFv'
  simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at hRw hFw
  have hR0' : M.getMem (X.at_ 0x220) = BitVec.ofNat 64 capR := by
    simpa [GenF.Layouts.Vec.cap] using hR0
  refine ⟨?_, hL0, by omega, by rw [hrl, Nat.min_self], by simpa [GenF.Layouts.Vec.len, Ctx.at_add, hrl] using hR16,
    by simpa [GenF.Layouts.Vec.len, Ctx.at_add] using hF16, ⟨r1, r2, r3⟩, ⟨f1, f2, f3⟩, ?_⟩
  · rw [hR0']
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (by rw [show (0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 from rfl]; omega)
  · rw [List.getElem?_eq_getElem hL0, Option.some.injEq] at h6
    rw [f4, h6]

/-- **A heap word kept** by a store to the frame. -/
theorem hp_get {X : Ctx} {M : MachineState} {a v : Word} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o : Nat} (ho : o < 0x380) (ha : a.toNat < X.env.alloc.top) :
    (M.setMem (X.sp + BitVec.ofNat 64 o) v).getMem a = M.getMem a := by
  have hl := X.env.layout
  have e := e_at hlo hhi ho
  refine MachineState.getMem_setMem_ne fun h => ?_
  have := congrArg BitVec.toNat h
  omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-- The registers at label 24. -/
def P48 (X : Ctx) (r : Reg → Word) : Prop :=
  r .x2 = X.sp ∧ r .x8 = X.regs .x13 ∧ r .x9 = X.regs .x14 ∧ r .x14 = X.regs .x14 ∧ r .x15 = X.regs .x15 ∧
    r .x19 = X.regs .x15 <<< 4 ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10

set_option rv_sym.heap true in
/-- **The prologue and the arguments' first stores** (labels 1 to 23). -/
theorem s1 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k48 : ∀ r, P48 X r → AtV p i Q ret top rest 48 r (proM X)) :
    AtV p i Q ret top rest 2 (updReg X.regs .x2 X.sp) X.m := by
  obtain ⟨hlo, hhi2⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hSt : X.env.Static X.m := hE.1.2.2.1
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hDA := heap_eq (X := X) hL F.hDA hae
  unfold AtV
  rv_symTH hp stop [48] with [hL]
  refine k48 _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Lprog.updReg_apply, hDA]

set_option rv_sym.heap true in
/-- **`values`' allocation** (labels 24 to 43): to the copy loop's head, or to label 64 with no claims. -/
theorem s2 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k64 : ∀ bV r M, V64 X bV r M → AtV p i Q ret top rest 128 r M)
    (k88 : ∀ r M, Lp X 0 r M → AtV p i Q ret top rest 88 r M) (g : LHeap) (hAt : AllocAt X.env.alloc X.m g X.live)
    (hhi : g.list.hi ≤ X.τ) (r : Reg → Word) (hr : P48 X r) : AtV p i Q ret top rest 48 r (proM X) := by
  obtain ⟨hlo, hhi2⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hSt : X.env.Static X.m := hE.1.2.2.1
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [hae]; rfl
  have ha := F.hA.site hae (g := g) (lv := X.live) hhi hA8
  have hH := F.hH
  have hAS := AllocAtS.intro hAt
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hW
  have hAS' : AllocAtS X.env (proM X) g X.live := ⟨allocAt_keep hAt (pro_stk hlo hhi2) fun a ha => by
    unfold StkW at ha; omega⟩
  clear hAS
  have hcode : (proM X).code = X.m.code := by unfold proM; simp only [MachineState.code_setMem]
  have hWM : WindowsH X.env top (proM X) := hW.after hcode
  have hStP : X.env.Static (proM X) := (pro_fr hlo hhi2 hSt (r := r) hr.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDA := heap_eq (X := X) hL F.hDA hae
  have hR := hr
  unfold P48 at hR
  unfold AtV
  rv_introT hR
  have hsh := shl4 hP
  have hnl := n_lt hP
  have h16 : (BitVec.ofNat 64 (16 * X.n)).toNat = 16 * X.n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rv_symTH hp stop [88, 128] with [hL] using [ha, hH]
  · -- no claims: to label 64
    have hn0 : X.n = 0 := by
      have := congrArg BitVec.toNat (hc.symm.trans (x15_eq hP))
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
    have hk : FrameW (StkW X) X.m ((proM X).setMem (X.sp + 264#64) 8#64) := fws (pro_stk hlo hhi2) (at_stk hlo hhi2
      (o := 264) (by omega))
    have hk' : FrameW (StepW X.env X.live (X.regs .x2)) X.m ((proM X).setMem (X.sp + 264#64) 8#64) :=
      hk.mono fun a ha => stk_step ha
    refine k64 [] _ ((proM X).setMem (X.sp + 264#64) 8#64) ⟨by omega, fr_keep hlo hP (pro_fr hlo hhi2 hSt (r := r) hr.1)
      (fws (FrameW.refl _ _) (.inl (stk_step (at_stk hlo hhi2 (o := 264) (by omega)))))
      (fun o ho => ?_) (Tactic.rf_get_x2 ..) (by simp only [MachineState.code_setMem]), ?_,
        tr_keep (by omega) hae hP hAt hk' (tr0 hP),
      ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x25 .., Tactic.rf_get_x23 ..⟩, ⟨g, X.live,
        allocAt_keep hAt hk fun a ha => by unfold StkW at ha; omega, by simp,
        by simp, by rw [hn0]; simpa [allocP] using hhi⟩, ?_,
      dg_keep (by omega) hP hAt.1 (fun b hb => hb) (hk'.mono fun a ha => .inl ha) hP.2.2.2.2.1⟩
    · simp only [frSlots, List.mem_cons, List.not_mem_nil, or_false] at ho
      unfold Ctx.at_
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact sm_off (by omega) (by omega) (by omega)
    · obtain ⟨a1, a2, a3, a4⟩ := pro_args hP
      exact ⟨(sm_off (c := 0xe0) (d := 264) (by omega) (by omega) (by omega)).trans a1,
        (sm_off (c := 0xf8) (d := 264) (by omega) (by omega) (by omega)).trans a2,
        (sm_off (c := 0x110) (d := 264) (by omega) (by omega) (by omega)).trans a3,
        (sm_off (c := 0xf0) (d := 264) (by omega) (by omega) (by omega)).trans a4⟩
    · have e8 : ((proM X).setMem (X.sp + 264#64) 8#64).getMem (X.at_ 0x108) = 8#64 :=
        MachineState.getMem_setMem_eq ..
      have hcs : X.cs = [] := List.length_eq_zero_iff.1 hn0
      refine ⟨?_, ?_, ?_⟩ <;> rw [e8]
      · exact .inl ⟨by simp [hn0], rfl⟩
      · simp [hn0]
      · simp [hcs, EListAtH]
  · rw [hsh, h16]; simp; omega
  · -- the allocation returned: the loop's head before claim 0
    rw [hsh, h16, show (8#64 : Word).toNat = 8 from rfl] at hret1_16
    have e544 := e_at hlo hhi2 (o := 544) (by omega)
    have e552 : (X.sp + 552#64).toNat = (X.sp + 544#64).toNat + 8 := by rw [e_at hlo hhi2 (o := 552) (by omega), e544]
    have e560 : (X.sp + 560#64).toNat = (X.sp + 544#64).toNat + 16 := by
      rw [e_at hlo hhi2 (o := 560) (by omega), e544]
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e552 hc
    have hD := (hN.done (X.sp + 560#64) e560).under (s' := X.sp + 264#64) (w := m1.getMem (X.sp + 544#64))
      (by rw [e_at hlo hhi2 (o := 264) (by omega)]; omega) (by rw [e_at hlo hhi2 (o := 264) (by omega)]; omega)
    have hq := hD.hi
    have hq8 := le_alignSize (16 * X.n)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, i12⟩ := imgFacts hae
    have hq64 : q < 2 ^ 64 := by omega
    have hQ : m1.getMem (X.sp + 544#64) = BitVec.ofNat 64 q :=
      BitVec.eq_of_toNat_eq (by rw [hN.ptr _ rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64])
    have hn : 0 < X.n := by
      rcases Nat.eq_zero_or_pos X.n with h0 | h0
      · exact absurd ((x15_eq hP).trans (by rw [h0])) hc_1
      · exact h0
    have hk := alloc_fw (d := 264) (v := m1.getMem (X.sp + 544#64))
      (w := m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) + m1.getMem (X.sp + 560#64)) hlo hhi2 hA8 (by omega)
      hret1_14
    have sl := fun {o : Nat} => alloc_slot (o := o) (d := 264) (v := m1.getMem (X.sp + 544#64))
      (w := m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) + m1.getMem (X.sp + 560#64)) hlo hhi2 hA8 hret1_14
      (by omega)
    have hFr0 := pro_fr hlo hhi2 hSt (r := r) hr.1
    have hk0 := pro_stk hlo hhi2
    have hA0 := pro_args hP
    refine k88 _ _ ⟨q, ⟨hn, by omega, ?_, ?_, ?_, ?_, ⟨g, g', hAt.1, hhi, hD⟩, ?_, ?_, ?_, ?_, ?_⟩, hn, ?_, ?_, ?_⟩
    · refine fr_keep hlo hP hFr0 (hk.mono fun a ha => .inl ha) (fun o ho => ?_) (Tactic.rf_get_x2 ..)
        (by simp only [MachineState.code_setMem]; exact hret1_17)
      simp only [frSlots, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact sl (by omega) (by omega) (by omega) (by omega) (by omega)
    · obtain ⟨a1, a2, a3, a4⟩ := hA0
      exact ⟨(sl (by omega) (by omega) (by omega) (by omega) (by omega)).trans a1,
        (sl (by omega) (by omega) (by omega) (by omega) (by omega)).trans a2,
        (sl (by omega) (by omega) (by omega) (by omega) (by omega)).trans a3,
        (sl (by omega) (by omega) (by omega) (by omega) (by omega)).trans a4⟩
    · exact tr_keep (by omega) hae hP hAt ((hk0.mono fun a ha => stk_step ha).trans hk fun a ha => ha) (tr0 hP)
    · exact ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x25 .., Tactic.rf_get_x23 ..⟩
    · have e2 := e_at hlo hhi2 (o := 264) (by omega)
      rw [MachineState.getMem_setMem_ne fun e => by
        unfold Ctx.at_ at e; have := congrArg BitVec.toNat e; rw [e2, hA8] at this; omega]
      exact (MachineState.getMem_setMem_eq ..).trans hQ
    · exact ⟨by simp; omega, by simp⟩
    · exact (Tactic.rf_get_x18 ..).trans (oadd _ _)
    · exact (Tactic.rf_get_x19 ..).trans hsh
    · exact (hk0.mono fun a ha => stk_step ha).trans hk fun a ha => ha
    · exact (Tactic.rf_get_x10 ..).trans (by rw [hQ, oadd])
    · exact Tactic.rf_get_x11 ..
    · exact (Tactic.rf_get_x12 ..).trans (by rw [hQ, hsh, oadd, oadd])
  · -- the allocation failed: `halt`
    rw [hsh, h16, show (8#64 : Word).toNat = 8 from rfl] at hret1_16
    have e544 := e_at hlo hhi2 (o := 544) (by omega)
    have hnz := AffErr.of_eq hret1_16 (w := X.sp + 552#64) (by rw [e_at hlo hhi2 (o := 552) (by omega), e544]) hc
    have hn : 0 < X.n := by
      rcases Nat.eq_zero_or_pos X.n with h0 | h0
      · exact absurd ((x15_eq hP).trans (by rw [h0])) hc_1
      · exact h0
    intro fr st r' m' h10 hac
    exact hS fr st r' m' ⟨h10, .inl (stop_vals hAt.1 hhi hn hnz)⟩ hac

/-- The claims' slice lies in one window. -/
theorem cl_win {X : Ctx} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hn : 0 < X.n) :
    (X.regs .x14).toNat % 8 = 0 ∧ ((0x10000000 ≤ (X.regs .x14).toNat ∧ (X.regs .x14).toNat + 80 * X.n ≤ 0x78000000) ∨
      (0xa0000000 ≤ (X.regs .x14).toNat ∧ (X.regs .x14).toNat + 80 * X.n ≤ 0xc0000000)) := by
  have hC := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlt := (hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1
  have hne : X.cs ≠ [] := fun h => by unfold Ctx.n at hn; simp [h] at hn
  obtain ⟨hal, hR, -⟩ := hC.resolve_left hne
  unfold Ctx.n at hn ⊢
  simp only [GenF.Layouts.StackClaim.byteSize] at hR hlt
  rcases hR with h | ⟨hw, -⟩
  · omega
  rw [inWindow_iff] at hw
  have e : (BitVec.ofNat 64 ((X.regs .x14).toNat / 8 * 8)).toNat = (X.regs .x14).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [e] at hw
  refine ⟨hal, ?_⟩
  omega

set_option rv_sym.heap true in
/-- **The copy loop** (labels 44 to 50), by induction on the claims left. -/
theorem s3 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top) (g0 : LHeap)
    (hAt0 : AllocAt X.env.alloc X.m g0 X.live) (kE : ∀ r M, VE X r M → AtV p i Q ret top rest 102 r M) :
    ∀ d k r M, X.n - k = d → Lp X k r M → AtV p i Q ret top rest 88 r M := by
  obtain ⟨hlo, hhi2⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hW
  intro d
  induction d with
  | zero => intro k r M hd hLp; obtain ⟨q, -, hk, -⟩ := hLp; omega
  | succ d ih =>
  intro k r M hd hLp
  have hLp' := hLp
  obtain ⟨q, hw, hk, h10, h11, h12⟩ := hLp'
  have hF := hw.2.2.1
  have hcode : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have hStM : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR : r .x10 = BitVec.ofNat 64 (q + 8 + 16 * k) ∧ r .x11 = X.regs .x14 + BitVec.ofNat 64 (72 + 80 * k) ∧
    r .x12 = BitVec.ofNat 64 (q + 8 + 16 * X.n) ∧ r .x2 = X.sp := ⟨h10, h11, h12, hF.1⟩
  obtain ⟨hq, hq0, hql, -⟩ := lw_q hw
  obtain ⟨c8, cw⟩ := cl_win hP (by omega)
  have hlt := (hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1
  simp only [GenF.Layouts.StackClaim.byteSize] at hlt
  have t11 : (X.regs .x14 + BitVec.ofNat 64 (72 + 80 * k) + 18446744073709551608#64).toNat =
      (X.regs .x14).toNat + 80 * k + 64 := by
    rw [toNat_neg (k := 8) rfl (by rw [toNat_add_ofNat (by unfold Ctx.n at hk; omega)]; omega),
      toNat_add_ofNat (by unfold Ctx.n at hk; omega)]; omega
  have t11' : (X.regs .x14 + BitVec.ofNat 64 (72 + 80 * k)).toNat = (X.regs .x14).toNat + 80 * k + 72 := by
    rw [toNat_add_ofNat (by unfold Ctx.n at hk; omega)]; omega
  have t10' : (BitVec.ofNat 64 (q + 8 + 16 * k)).toNat = q + 8 + 16 * k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have t10 : (BitVec.ofNat 64 (q + 8 + 16 * k) + 18446744073709551608#64).toNat = q + 16 * k := by
    rw [toNat_neg (k := 8) rfl (by omega), t10']; omega
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [88, 102] with [hL]
  all_goals
    obtain ⟨cl0, -⟩ := cl_rd (by omega) hae hP hAt0 hw.2.2.2.2.2.2.2.2.2.2.2 hk (A := X.regs .x14 +
      BitVec.ofNat 64 (72 + 80 * k) + 18446744073709551608#64)
    obtain ⟨-, cl1⟩ := cl_rd (by omega) hae hP hAt0 hw.2.2.2.2.2.2.2.2.2.2.2 hk (A := X.regs .x14 +
      BitVec.ofNat 64 (72 + 80 * k))
    rw [cl0 t11, cl1 t11']
    have hRk := hw.2.2.2.2.2.1
    have hst := lw_step hlo hhi2 hae hP hAt0 hw hk t10 (by rw [t10']; omega) (r' := Tactic.rf (r Reg.x0) (r Reg.x1)
      X.sp (r Reg.x3) (r Reg.x4) (r Reg.x5) (r Reg.x6) (r Reg.x7) (r Reg.x8) (r Reg.x9)
      (BitVec.ofNat 64 (q + 8 + 16 * k) + 16#64) (X.regs Reg.x14 + BitVec.ofNat 64 (72 + 80 * k) + 80#64)
      (BitVec.ofNat 64 (q + 8 + 16 * X.n)) (Model.limbs X.cs[k].2).1 (Model.limbs X.cs[k].2).2 (r Reg.x15)
      (r Reg.x16) (r Reg.x17) (r Reg.x18) (r Reg.x19) (r Reg.x20) (r Reg.x21) (r Reg.x22) (r Reg.x23) (r Reg.x24)
      (r Reg.x25) (r Reg.x26) (r Reg.x27) (r Reg.x28) (r Reg.x29) (r Reg.x30) (r Reg.x31))
      rfl ⟨hRk.1, hRk.2.1, hRk.2.2.1, hRk.2.2.2⟩ hw.2.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.2.1
  · have hk1 : k + 1 ≠ X.n := fun e => hc (by rw [oadd, show q + 8 + 16 * k + 16 = q + 8 + 16 * X.n by omega])
    refine ih (k + 1) _ _ (by omega) ⟨q, hst, by omega, ?_, ?_, rfl⟩
    · show _ + 16#64 = _
      rw [oadd, show q + 8 + 16 * k + 16 = q + 8 + 16 * (k + 1) by ring]
    · show _ + 80#64 = _
      rw [BitVec.add_assoc, oadd, show 72 + 80 * k + 80 = 72 + 80 * (k + 1) by ring]
  · have hk1 : k + 1 = X.n := by
      have e := congrArg BitVec.toNat hc
      rw [oadd, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
      omega
    rw [hk1] at hst
    exact kE _ _ ⟨q, hst⟩

set_option rv_sym.heap true in
/-- **The claims' check** (labels 51 to 63): at most 512 claims to label 64, else `values` freed to `XS`. -/
theorem s4 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k64 : ∀ bV r M, V64 X bV r M → AtV p i Q ret top rest 128 r M)
    (kS : ∀ r M, XSAt X r M → AtV p i Q ret top rest 2892 r M) (r : Reg → Word) (M : MachineState)
    (hV : VE X r M) : AtV p i Q ret top rest 102 r M := by
  obtain ⟨hlo, hhi2⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hW
  obtain ⟨q, hw⟩ := hV
  have hF := hw.2.2.1
  have hcode : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have hStM : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDs := Rv64mc.ProofF.StackedOpening.deallocSpecT_of_specTC hae F.hD
    (⟨q, alignSize (16 * X.n)⟩ :: X.live) ⟨q, alignSize (16 * X.n)⟩
  have hRk := hw.2.2.2.2.2.1
  have hR : r .x2 = X.sp ∧ r .x18 = BitVec.ofNat 64 (X.env.alloc.heap + 8) ∧
    r .x23 = BitVec.ofNat 64 X.env.alloc.heap :=
    ⟨hF.1, hw.2.2.2.2.2.2.2.2.2.1, hRk.2.2.2⟩
  unfold AtV
  rv_introT hR
  have hnl := n_lt hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, i12⟩ := imgFacts hae
  have hq := lw_q hw
  have h110 : M.getMem (X.sp + 272#64) = BitVec.ofNat 64 X.n := hw.2.2.2.1.2.2.1.trans (x15_eq hP)
  have h108 : M.getMem (X.sp + 264#64) = BitVec.ofNat 64 q := hw.2.2.2.2.2.2.2.1
  have hf0 : M.getMem (X.sp + 240#64) = BitVec.ofNat 64 (16 * X.n) := hw.2.2.2.1.2.2.2
  have hnt : (BitVec.ofNat 64 X.n).toNat = X.n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rv_symTH hp stop [128, 2892] with [hL] using [hDs]
  · rw [h110, BitVec.lt_def, hnt] at hc
    exact k64 _ _ _ (v64_of hae (by omega) hP hw (by simp at hc; omega) (Tactic.rf_get_x2 ..)
      ⟨(Tactic.rf_get_x8 ..).trans hRk.1, (Tactic.rf_get_x9 ..).trans hRk.2.1,
        (Tactic.rf_get_x25 ..).trans hRk.2.2.1, Tactic.rf_get_x23 ..⟩)
  · obtain ⟨-, -, -, -, -, -, ⟨g, g', -, -, hN⟩, -⟩ := hw
    exact ⟨g', hN.mem⟩
  · exact List.mem_cons_self ..
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [h108, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [hf0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [h110, BitVec.le_def, hnt] at hc
    exact kS _ _ (xs_of hlo hhi2 hP hw (by simp at hc; omega)
      (by simp only [updReg_apply, reduceCtorEq, ite_false]; exact Tactic.rf_get_x2 ..) hret1_14
      hret1_18 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) hret1_16 (Tactic.rf_get_x23 ..) hret1_17)

set_option rv_sym.heap true in
/-- **The challenge** (labels 64 to 74): the waiting one taken, or `duplex`'s. -/
theorem s5 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k75 : ∀ bV r M, V75 X bV r M → AtV p i Q ret top rest 150 r M) (bV : List Hole) (r : Reg → Word)
    (M : MachineState) (hV : V64 X bV r M) : AtV p i Q ret top rest 128 r M := by
  obtain ⟨hlo, hhi2⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hF := hV.2.1
  have hTr := hV.2.2.2.1
  have hRk := hV.2.2.2.2.1
  have h2 : r .x2 = X.sp := hF.1
  have hWM : WindowsH X.env top M := hW.after hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hA := tr_win hP hW hx2
  have hbs := tr_bs hP hTr
  have hR := And.intro h2 hRk.2.2.1
  have hRk' : ∀ r' : Reg → Word, r' .x8 = r .x8 → r' .x9 = r .x9 → r' .x25 = X.regs .x10 → r' .x23 = r .x23 →
      Rk X r' := fun r' a b c d => ⟨a.trans hRk.1, b.trans hRk.2.1, c, d.trans hRk.2.2.2⟩
  have hSt0 : X.env.Static (M.setMem (X.regs .x10) 0#64) :=
    tw_static hP hlo hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 fw_tr
  have kV := fun (t' : Model.TState) (r' : Reg → Word) (M' : MachineState) =>
    vv_keep (t' := t') (r' := r') (M' := M') hlo hhi2 hP hV
  unfold AtV
  rcases hTr.1.ground_cases with ⟨hg, g0⟩ | ⟨e, hg, g0, g8, g16⟩
  · have hpre := dx_pre hP hW hx2 (by omega) (tr_clear hP hTr hg)
    have kD := fun m1 : MachineState => tr_duplex (m1 := m1) hP hW hx2 (by omega) (tr_clear hP hTr hg) hg
    clear hV hE hS hP hTr hF
    rv_introT hR
    rv_symTH hp stop [150] with [hL] using [F.hDx X.t.sponge]
    · rw [g0] at hc; exact absurd hc (by decide)
    · exact hpre.1
    · obtain ⟨l24, l32, hT'⟩ := kD _ hret1_16 hret1_14
      exact k75 _ _ _ ⟨kV _ _ _ (fw_tr.trans (dx_frame hret1_14) fun a ha => ha)
        (hret1_17.trans (by simp only [MachineState.code_setMem])) (Tactic.rf_get_x2 ..)
        (hRk' _ (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x23 ..)) hT',
        (Tactic.rf_get_x11 ..).trans l24, (Tactic.rf_get_x12 ..).trans l32⟩
  · obtain ⟨t8, t16, hT'⟩ := tr_take hP hTr hg
    clear hV hE hS hP hTr hF
    rv_introT hR
    rv_symTH hp stop [150] with [hL]
    · exact k75 _ _ _ ⟨kV _ _ _ fw_tr (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
        (hRk' _ (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x23 ..)) hT',
        (Tactic.rf_get_x11 ..).trans t8, (Tactic.rf_get_x12 ..).trans t16⟩
    · rw [g0] at hc; exact absurd hc (by decide)

-- one executor run through `powers`' call, then the call's frame kept
set_option maxHeartbeats 530000 in
set_option rv_sym.heap true in
/-- **`powers`** (labels 75 to 80): `scales`, or the stop without room. -/
theorem s6 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k81 : ∀ bV bS r M, V81 X bV bS r M → AtV p i Q ret top rest 162 r M) (bV : List Hole) (r : Reg → Word)
    (M : MachineState) (hV : V75 X bV r M) : AtV p i Q ret top rest 150 r M := by
  obtain ⟨hlo, hhi2⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hae := F.hae
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨g0, hE0, -⟩ := hE.1.2.2.2.1.2
  obtain ⟨⟨h512, hF, hA, hTr, hRk, ⟨g, lv, hAt, hperm, hfr, hgh⟩, hVa, hD⟩, e11, e12⟩ := hV
  have h2 : r .x2 = X.sp := hF.1
  have hWM : WindowsH X.env top M := hW.after hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hStM : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hW
  have h110 : M.getMem (X.sp + 272#64) = BitVec.ofNat 64 X.n := hA.2.2.1.trans (x15_eq hP)
  have hR : r .x2 = X.sp ∧ r .x11 = (Model.limbs X.t.sponge.sample.1).1 ∧
      r .x12 = (Model.limbs X.t.sponge.sample.1).2 := ⟨h2, e11, e12⟩
  clear hE
  unfold AtV
  rv_introT hR
  have hnl := n_lt hP
  have hnt : (BitVec.ofNat 64 X.n).toNat = X.n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rv_symTH hp stop [162] with [hL] using [F.hPw lv [] (X.τ + allocP (16 * X.n))]
  · have hx2n := congrArg BitVec.toNat hx2
    refine .inl ⟨?_, ?_⟩ <;> rw [e_at hlo hhi2 (o := 496) (by omega)]
    · omega
    · simp only [GenF.Layouts.Vec.byteSize]; omega
  · exact ⟨g, hAt, by simp, hgh⟩
  · intro fr st r' m' hst hac
    obtain ⟨h10, hnr⟩ := hst
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, h110, hnt] at hnr
    exact hS fr st r' m' ⟨h10, .inl (stop_pw hnr)⟩ hac
  · obtain ⟨h', live', hA', hpr, bufs, ⟨hp', hfb⟩, hev⟩ := hret1_16
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, h110, hnt] at hpr hev
    have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
    obtain ⟨kF, kT, khi, sl, ag, kD⟩ := call_keep (own := bV) (o1 := 0x1f0) (w := 24) hlo hhi2 hae hP hE0 hF hTr hAt
      hperm hgh (by omega) (by omega) (by simp only [updReg_apply, reduceCtorEq, ite_false]; exact Tactic.rf_get_x2 ..)
      (fun a ha => by
        unfold SlotOut at ha
        simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, GenF.Layouts.Vec.byteSize] at ha
        exact ha) hret1_14 hret1_17 (Tactic.rf_get_x2 ..) hA' hpr hD
    obtain ⟨a1, a2, a3, a4⟩ := hA
    obtain ⟨hb, hlt, hL⟩ := hVa
    have e108 := sl 0x108 (by omega) (by omega)
    refine k81 bV bufs _ _ ⟨h512, kF, ⟨(sl _ (by omega) (by omega)).trans a1, (sl _ (by omega) (by omega)).trans a2,
      (sl _ (by omega) (by omega)).trans a3, (sl _ (by omega) (by omega)).trans a4⟩, kT,
      ⟨(Tactic.rf_get_x8 ..).trans hRk.1, (Tactic.rf_get_x9 ..).trans hRk.2.1, (Tactic.rf_get_x25 ..).trans hRk.2.2.1,
        (Tactic.rf_get_x23 ..).trans hRk.2.2.2⟩, ⟨h', live', hA', ?_, ?_, by omega⟩, ⟨?_, ?_, ?_⟩, ?_,
      (Tactic.rf_get_x19 ..).trans h110, Tactic.rf_get_x18 .., kD⟩
    · rw [List.diff_nil] at hp'
      refine hp'.trans ((hperm.append_left bufs).trans (List.perm_iff_count.2 fun a => ?_))
      simp only [List.count_append]
      omega
    · intro b hb'
      rcases List.mem_append.1 hb' with hb' | hb'
      · exact hfr b hb'
      · rcases hfb b hb' with h | h
        · exact fun hl => h (hlv b hl)
        · simp at h
    · rw [e108]; exact hb
    · rw [e108]; exact hlt
    · rw [e108]
      exact elist_agree (by rw [List.length_map]; exact hb) (fun b hb' => ag b
        (hperm.symm.subset (List.mem_append_left _ hb')) (hfr b hb')) hL
    · have e : (scOf X).map Model.limbs = Model.powersM (Model.limbs X.t.sponge.sample.1) X.n := by
        simp [scOf, List.map_map, Function.comp_def, Model.limbs_ofLimbsW]
      rw [e]; exact hev

set_option rv_sym.heap true in
/-- **`dot`** (labels 81 to 89): closure 1's environment stored, the target, or `dot`'s panic. -/
theorem s7 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k176 : ∀ bV bS r M, V178 X bV bS r M → AtV p i Q ret top rest 176 r M) (bV bS : List Hole)
    (r : Reg → Word) (M : MachineState) (hV : V81 X bV bS r M) : AtV p i Q ret top rest 162 r M := by
  obtain ⟨hlo, hhi2⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hae := F.hae
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨g0, hE0, -⟩ := hE.1.2.2.2.1.2
  have kV := fun r' : Reg → Word => v178_of (r' := r') hlo hhi2 hae hP hE0 hV
  obtain ⟨-, hF, -, -, hRk, -, -, -, h19, h18, -⟩ := hV
  have h2 : r .x2 = X.sp := hF.1
  have hWM : WindowsH X.env top M := hW.after hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hStM : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hW
  have hR : r .x2 = X.sp ∧ r .x9 = X.regs .x14 ∧ r .x19 = BitVec.ofNat 64 X.n ∧ r .x18 = X.at_ 0x1f0 :=
    ⟨h2, hRk.2.1, h19, h18⟩
  clear hE hS hP hE0 hF
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [176] with [hL]
  exact k176 _ _ _ _ (kV _ (Tactic.rf_get_x2 ..) ⟨(Tactic.rf_get_x8 ..).trans hRk.1, Tactic.rf_get_x9 ..,
    (Tactic.rf_get_x25 ..).trans hRk.2.2.1, (Tactic.rf_get_x23 ..).trans hRk.2.2.2⟩ (Tactic.rf_get_x10 ..)
    (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..))

set_option rv_sym.heap true in
/-- **`dot`'s call** (label 89): the target, or `dot`'s panic. -/
theorem s7b (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k90 : ∀ bV bS target r M, V90 X bV bS target r M → AtV p i Q ret top rest 180 r M) (bV bS : List Hole)
    (r : Reg → Word) (M : MachineState) (hV : V178 X bV bS r M) : AtV p i Q ret top rest 176 r M := by
  obtain ⟨hlo, hhi2⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hF := hV.2.1
  have h2 : r .x2 = X.sp := hF.1
  have hWM : WindowsH X.env top M := hW.after hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hStM : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hae := F.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨g0, hE0, -⟩ := hE.1.2.2.2.1.2
  have hRk := hV.2.2.2.2.1
  obtain ⟨hs1, hs2⟩ := v178_sl (sp := X.sp) hae hV
  generalize hsc : scOf X = sc at hs1
  generalize hvs : X.cs.map (·.2) = vs at hs2
  have hR := h2
  clear hE
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [180] with [hL] using [F.hDot sc vs]
  all_goals try first | exact hs1.2.1.2 | exact hs1.2.2 | exact hs2.2.1.2 | exact hs2.2.2
  · intro fr st r' m' hst hac
    obtain ⟨h10, hd⟩ := hst
    rw [← hsc, ← hvs] at hd
    exact hS fr st r' m' ⟨h10, .inr (stop_dot hV.1 hd)⟩ hac
  · obtain ⟨v, hv, e10, e11⟩ := hret1_16
    rw [← hsc, ← hvs] at hv
    simp only [StackW, or_false] at hret1_14
    exact k90 _ _ _ _ _ (v90_of hlo hhi2 hae hP hE0 hV (fun a ha => hret1_14 a ha) hret1_17 (Tactic.rf_get_x2 ..)
      ⟨(Tactic.rf_get_x8 ..).trans hRk.1, (Tactic.rf_get_x9 ..).trans hRk.2.1, (Tactic.rf_get_x25 ..).trans hRk.2.2.1,
        (Tactic.rf_get_x23 ..).trans hRk.2.2.2⟩ hv ((Tactic.rf_get_x10 ..).trans e10)
        ((Tactic.rf_get_x11 ..).trans e11))

-- one executor run through `derive_config`'s call, then both results' cuts
set_option maxHeartbeats 380000 in
set_option rv_sym.heap true in
/-- **`derive_config`** (labels 90 to 96): the config or its error, or no room. -/
theorem s8 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (kS : ∀ cfg bV bS bC target r M, V194s X cfg bV bS bC target r M → AtV p i Q ret top rest 194 r M)
    (kN : ∀ bV bS target r M, V194n X bV bS target r M → AtV p i Q ret top rest 194 r M) (bV bS : List Hole)
    (target : E) (r : Reg → Word) (M : MachineState) (hV : V90 X bV bS target r M) :
    AtV p i Q ret top rest 180 r M := by
  obtain ⟨hlo, hhi2⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hae := F.hae
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨g0, hE0, -⟩ := hE.1.2.2.2.1.2
  obtain ⟨h512, hF, hA, hTr, hRk, ⟨g, lv, hAt, hperm, hfr, hgh⟩, hVa, hSc, hdot, ⟨e10, e11⟩, hD⟩ := hV
  have h2 : r .x2 = X.sp := hF.1
  have hWM : WindowsH X.env top M := hW.after hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hStM : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hW
  have hf8 : M.getMem (X.sp + 248#64) = X.regs .x12 := hA.2.1
  have hR : r .x2 = X.sp ∧ r .x8 = X.regs .x13 := ⟨h2, hRk.1⟩
  clear hE
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [194] with [hL] using [F.hCfg lv [] (X.τ + (allocP (16 * X.n) + powersP X.n))]
  · exact ⟨g, hAt, by simp, hgh⟩
  · intro fr st r' m' hst hac
    obtain ⟨h10, hnr⟩ := hst
    simp only [configP] at hnr
    exact hS fr st r' m' ⟨h10, .inl (stop_cfg hnr)⟩ hac
  · obtain ⟨h', live', hA', hpr, hpost⟩ := hret1_16
    simp only [ConfigPost, configP, updReg_apply, reduceCtorEq, ite_false, Tactic.rf, hf8] at hpr hpost
    have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
    obtain ⟨kF, kT, khi, sl, ag, kD⟩ := call_keep (own := bV ++ bS) (o1 := 0x220) (w := 64) hlo hhi2 hae hP hE0 hF hTr
      hAt hperm hgh (by omega) (by omega)
      (by simp only [updReg_apply, reduceCtorEq, ite_false]; exact Tactic.rf_get_x2 ..)
      (fun a ha => by
        unfold SretOut at ha
        simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, GenF.Layouts.ResultWhirConfig.byteSize] at ha
        exact ha) hret1_14 hret1_17 (Tactic.rf_get_x2 ..) hA' hpr hD
    have hb : X.τ + (allocP (16 * X.n) + powersP X.n) + 256 = X.τ + baseP X.n := by
      simp only [baseP, GenF.Layouts.E.byteSize]; omega
    rcases hd : Model.deriveConfigRust X.logN X.rate with _ | cfg
    · have hd' : Model.deriveConfigRust (X.regs .x12).toNat (X.regs .x13).toNat = none := hd
      rw [hd'] at hpost
      obtain ⟨htag, herr, hl'⟩ := hpost
      subst live'
      refine kN bV bS target _ _ ⟨v194_of h512 hA hVa hSc hperm hfr hdot kF kT sl ag
        ⟨Tactic.rf_get_x8 .., (Tactic.rf_get_x9 ..).trans hRk.2.1,
        (Tactic.rf_get_x25 ..).trans hRk.2.2.1, (Tactic.rf_get_x23 ..).trans hRk.2.2.2⟩
        ((Tactic.rf_get_x22 ..).trans e10) ((Tactic.rf_get_x20 ..).trans e11)
        ⟨h', lv, hA', by simpa using hperm, by simpa using hfr, by omega⟩ kD, hd, ?_, ?_⟩
      · have e : X.sp + 544#64 + BitVec.ofNat 64 GenF.Layouts.ResultWhirConfig.tagOffset = X.at_ 0x220 := by
          unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
        rw [← e]; exact htag
      · have e : X.sp + 544#64 + BitVec.ofNat 64 GenF.Layouts.ResultWhirConfig.Err.f0 = X.at_ 0x228 := by
          unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
        rw [← e]; exact herr
    · have hd' : Model.deriveConfigRust (X.regs .x12).toNat (X.regs .x13).toNat = some cfg := hd
      rw [hd'] at hpost
      obtain ⟨bufs, hwc, hp', hfb⟩ := hpost
      have e : X.sp + 544#64 + BitVec.ofNat 64 GenF.Layouts.ResultWhirConfig.Ok.f0 = X.at_ 0x220 := by
        unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
      rw [e] at hwc
      refine kS cfg bV bS bufs target _ _ ⟨v194_of h512 hA hVa hSc hperm hfr hdot kF kT sl ag
        ⟨Tactic.rf_get_x8 .., (Tactic.rf_get_x9 ..).trans hRk.2.1,
        (Tactic.rf_get_x25 ..).trans hRk.2.2.1, (Tactic.rf_get_x23 ..).trans hRk.2.2.2⟩
        ((Tactic.rf_get_x22 ..).trans e10) ((Tactic.rf_get_x20 ..).trans e11)
        ⟨h', live', hA', ?_, ?_, by omega⟩ kD, hd, hwc⟩
      · refine hp'.trans ((hperm.append_left bufs).trans (List.perm_iff_count.2 fun a => ?_))
        simp only [List.count_append]
        omega
      · intro b hb'
        rcases List.mem_append.1 hb' with hb' | hb'
        · exact hfr b hb'
        · exact fun hl => hfb b hb' (hlv b hl)

set_option rv_sym.heap true in
/-- **No config** (labels 97 to 102): to `XC`. -/
theorem s9n (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (kC : ∀ r M, XCAt X r M → AtV p i Q ret top rest 2854 r M) (bV bS : List Hole) (target : E)
    (r : Reg → Word) (M : MachineState) (hV : V194n X bV bS target r M) : AtV p i Q ret top rest 194 r M := by
  obtain ⟨hlo, hhi2⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hF := hV.1.2.1
  have h2 : r .x2 = X.sp := hF.1
  have hWM : WindowsH X.env top M := hW.after hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hStM : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h220 : M.getMem (X.sp + 544#64) = 0xffffffffffffffff#64 := hV.2.2.1
  have h23 : r .x23 = BitVec.ofNat 64 X.env.alloc.heap := hV.1.2.2.2.2.1.2.2.2
  have hR := h2
  have kX := fun r' : Reg → Word => xc_of (r' := r') hP hV
  clear hV hE hS hP hF
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [206, 2854] with [hL]
  · exact absurd h220 hc
  · exact kC _ _ (kX _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x23 ..).trans h23))

set_option rv_sym.heap true in
/-- **The config** (labels 97 to 146): its fields to the frame, the locals' set-up, to C2 at level 0. -/
theorem s9s (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k294 : ∀ cfg sc s t' r M, C2At X cfg sc 0 s t' r M → AtV p i Q ret top rest 294 r M)
    (cfg : Model.WhirConfigRust) (bV bS bC : List Hole) (target : E) (r : Reg → Word) (M : MachineState)
    (hV : V194s X cfg bV bS bC target r M) : AtV p i Q ret top rest 194 r M := by
  obtain ⟨hlo, hhi2⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hF := hV.1.2.1
  have h2 : r .x2 = X.sp := hF.1
  have hWM : WindowsH X.env top M := hW.after hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hStM : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRk := hV.1.2.2.2.2.1
  have hER := hV.1.2.2.2.2.2.2.2.2.2.1
  have hR : r .x2 = X.sp ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10 :=
    ⟨h2, hRk.2.2.2, hRk.2.2.1⟩
  have hae := F.hae
  obtain ⟨g0, hE0, -⟩ := hE.1.2.2.2.1.2
  obtain ⟨h220, hL0, hLt, hmin, h230, h248, ⟨r1, r2, r3⟩, ⟨f1, f2, f3⟩, f6⟩ := s9_facts hae hV
  have kC := fun (r' : Reg → Word) (M' : MachineState) => c2_of (r' := r') (M' := M') hlo hae hP hE0 hV
  obtain ⟨e22, e20⟩ := hV.1.2.2.2.2.2.2.2.2.2.1
  unfold Ctx.at_ at h220 h230 h248 r1 r2 r3 f1 f2 f3 f6
  have g576 : ∀ (N : MachineState) o v, o < 0x380 →
      (N.setMem (X.sp + BitVec.ofNat 64 o) v).getMem (M.getMem (X.sp + 576#64)) = N.getMem (M.getMem (X.sp + 576#64)) :=
    fun _ _ _ ho => hp_get hlo hhi2 ho (by omega)
  have g552 : ∀ (N : MachineState) o v, o < 0x380 →
      (N.setMem (X.sp + BitVec.ofNat 64 o) v).getMem (M.getMem (X.sp + 552#64)) = N.getMem (M.getMem (X.sp + 552#64)) :=
    fun _ _ _ ho => hp_get hlo hhi2 ho (by omega)
  clear hV hS hE hP hER hRk hF
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [294, 2854, 2618, 3272] with [hL]
  all_goals try exact absurd hc_2 (by rw [h248, h230]; exact BitVec.lt_irrefl _)
  · exact f2
  · exact r2
  · refine k294 cfg (scOf X) _ (smp X.t) _ _ (kC _ _ ?_ (by simp only [MachineState.code_setMem]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) ((Tactic.rf_get_x22 ..).trans e22) ((Tactic.rf_get_x20 ..).trans e20)
      ((Tactic.rf_get_x27 ..).trans ?_) ((Tactic.rf_get_x16 ..).trans ?_)
      (by rw [Tactic.rf_get_x13, Tactic.rf_get_x27]) (Tactic.rf_get_x10 ..)
      (Tactic.rf_get_x14 ..) (Tactic.rf_get_x9 ..))
    · repeat refine fws ?_ (at_stk hlo hhi2 (by omega))
      exact FrameW.refl _ _
    · intro o ho hn
      simp only [a1Slots, List.mem_cons, List.not_mem_nil, or_false] at hn
      unfold Ctx.at_
      simp (disch := omega) only [sm_off]
    all_goals
      unfold Ctx.at_
      simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq, g576, g552, hmin, h230, h248]
  · simp (disch := omega) only [g576, f6] at hc
    exact absurd hc (by decide)
  · simp (disch := omega) only [g576, f6] at hc
    exact absurd hc (by decide)
  · rw [h230] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  · exact absurd hc h220

set_option rv_sym.heap true in
/-- **The frame's allocation** (label 0). -/
theorem s0 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k2 : AtV p i Q ret top rest 2 (updReg X.regs .x2 X.sp) X.m) : AtV p i Q ret top rest 0 X.regs X.m := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hx2 : X.regs .x2 = top := hE.1.1.2
  unfold AtV
  rv_symTH hp stop [2] with [hL]
  exact k2

end A1

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

open A1 in
/-- **Part A1**: from C0, to C2 at level 0, `XS` or `XC`. -/
theorem a1_proof : A1Goal env p i L n need := by
  intro X Q ret top rest hH k294 kS kC r M h0
  obtain ⟨rfl, rfl, -, g, hAt, hhi⟩ := h0
  have k180 := s8 X Q ret top rest hH (s9s X Q ret top rest hH k294) (s9n X Q ret top rest hH kC)
  have k128 := s5 X Q ret top rest hH (s6 X Q ret top rest hH (s7 X Q ret top rest hH
    (s7b X Q ret top rest hH k180)))
  have k88 := fun r M (h : Lp X 0 r M) => s3 X Q ret top rest hH g hAt (s4 X Q ret top rest hH k128 kS) _ 0 r M rfl h
  exact s0 X Q ret top rest hH (s1 X Q ret top rest hH (s2 X Q ret top rest hH k128 k88 g hAt hhi))

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a1_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Whir.StackedOpening.a1_proof

end Rv64mc.ProofF.Whir.StackedOpening
