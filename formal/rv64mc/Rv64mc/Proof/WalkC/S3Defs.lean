/-
  Rv64mc.Proof.WalkC.S3Defs

  What `walk`'s combined part `S3C` (template labels 138 to 251) shares between its three runs: the bus claims'
  points apart from their buffer in `I252C`'s form (`SQ`: the buffer's pointer at `sp + 0x90`, its count at
  `sp + 0x70`, its capacity given), kept by a memory keeping the heap below `NEXT` and those two words (`SQ.keepF`,
  the claims live by `F3`'s `CCs`); the calls' contracts with no abort and functional, each `WalkB.s3X`'s and
  `WalkW.s3W`'s at the call joined (`HoldsT.and_post`, `HoldsT.and_both`) and sealed; the runs' cuts, `WalkB`'s with
  `WalkW`'s functional facts and `SQ`.

  **The joins strengthened** (`I138D`, `I252D`, inside this worker's chain `P48`, `S3`, `S4`): `S4`'s `Sep5` reads the
  ghosts' `Layout` and out-of-domain point after pushes into the claims' buffer, so the functional fact carries, for
  its own ghosts `g`, that both lie apart from that buffer (`LKO`): the `Layout` `g.layout` kept by every memory
  `WalkB.RelB` to the state, the point's buffer ending at or below the buffer's pointer. `I138D.toC`, `I252D.toC`
  give `Defs.lean`'s joins back.

  ## Main definitions

  * `SQ`, `NcPostC`, `GbPostC`, `GcPreC`, `GcPostC`, `SaPostC`, `PwPreC`, `PwPostC`
  * `LKO`, `F3D`, `F138D`, `F252D`, `I138D`, `I252D` (the joins `I138C`, `I252C` strengthened), `L170C`, `C3C`, `TabIC`

  ## Main results

  * `sealT`, `sepQ_keep`, `cc_bound`, `SQ.keepF`, `ncC`, `gbC`, `gcC`, `saC`, `pwC`, `LKO.keep`, `F3D.keep`,
    `I138D.toC`, `I252D.toC`
-/

import Rv64mc.Proof.WalkC.Defs
import Rv64mc.Proof.WalkB.S3X
import Rv64mc.Proof.WalkW.S3

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript LeanVM.Parameters
open Rv64mc.Proof.WalkT (Inv FrameW)
open Rv64mc.Proof.WalkW (InvW CCs F3 OpW nCs)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## Sealing -/

/-- **A total contract restated**: a stronger precondition, a weaker postcondition. -/
theorem sealT {p : Lprog (Op Reg) Reg} {j n : Nat} {Pre Pre' : (Reg → Word) → MachineState → Prop}
    {Post Post' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : HoldsT env p j n Pre Post Out Stop) (hpre : ∀ r m, Pre' r m → Pre r m)
    (hpost : ∀ r m r' m', Post r m r' m' → Post' r m r' m') : HoldsT env p j n Pre' Post' Out Stop :=
  Isa.TContract.mono (h.pre_mono hpre) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, hpost _ _ _ _ hP⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)

/-! ## The bus claims apart from their buffer -/

/-- **`SepQ` kept** by a memory keeping the heap below a bound past the claims. -/
theorem sepQ_keep {M X : MachineState} {q c : Word} {n B : Nat} (h : SepQ M q c n) (hl : q.toNat + 48 * n ≤ B)
    (hB : B < 2 ^ 64) (hk : ∀ b : Word, b.toNat < B → X.getMem b = M.getMem b) : SepQ X q c n := by
  intro j hj
  have hp := h j hj
  have e : ∀ d, d < 48 → (q + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 d).toNat = q.toNat + 48 * j + d :=
    fun d hd => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have h1 : vecPtr X (q + BitVec.ofNat 64 (48 * j)) = vecPtr M (q + BitVec.ofNat 64 (48 * j)) :=
    hk _ (by rw [e 8 (by omega)]; omega)
  have h2 : vecLen X (q + BitVec.ofNat 64 (48 * j)) = vecLen M (q + BitVec.ofNat 64 (48 * j)) :=
    hk _ (by rw [e 16 (by omega)]; omega)
  unfold Bus.BusBalBS.PtA at hp ⊢
  rw [h1, h2]
  exact hp

/-- **Live column claims' bound**: the buffer from `q`, `n` of them, below `NEXT`. -/
theorem cc_bound {M : MachineState} {q n : Word} {cs : List LeanVM.Protocol.Verifier.ColumnClaim}
    (h : CCs env M q n cs) : q.toNat + 48 * n.toNat ≤ (env.next M).toNat := by
  obtain ⟨⟨hn, -⟩, hl⟩ := h
  unfold Env.Live at hl
  simp only [Layouts.ColumnClaim.byteSize] at hl
  have : n.toNat ≤ cs.length := by rw [hn, BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  omega

/-- **The bus claims (pointer `sp + 0x90`, count `sp + 0x70`) apart from their buffer of capacity `c`.** -/
def SQ (top c : Word) (M : MachineState) : Prop :=
  SepQ M (M.getMem (top + 18446744073709550496#64)) c (M.getMem (top + 18446744073709550464#64)).toNat

/-- **`SQ` kept** by a memory keeping the heap below `NEXT` and the two frame words, the claims live (`CCs`). -/
theorem SQ.keepC {top c : Word} {M X : MachineState} {cs : List LeanVM.Protocol.Verifier.ColumnClaim}
    (h : SQ top c M)
    (hcc : CCs env M (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550464#64)) cs)
    (hH : HeapKept env M X) (h90 : X.getMem (top + 18446744073709550496#64) = M.getMem (top + 18446744073709550496#64))
    (h70 : X.getMem (top + 18446744073709550464#64) = M.getMem (top + 18446744073709550464#64)) : SQ top c X := by
  unfold SQ at h ⊢
  rw [h90, h70]
  exact sepQ_keep h (cc_bound hcc) (env.next M).isLt hH.2

/-- **`SQ` kept** by an agreeing memory keeping `S3`'s frame words, the claims live by `F3`. -/
theorem SQ.keepF {top c : Word} {M X : MachineState} {bc : Model.BytecodeRust} {pi : List (BitVec 8)}
    {pf : LeanVM.Protocol.Compile.Proof} {R : Reg → Word} (h : SQ top c M) (hF : F3 env bc pi pf top R M)
    (hA : WalkT.Agree env top M X) (hlim : 1264 ≤ top.toNat)
    (hs : ∀ b : Word, FrameW top b → X.getMem b = M.getMem b) : SQ top c X := by
  obtain ⟨_, _, _, -, -, -, hG⟩ := hF
  have hcc := hG.2.1
  exact h.keepC hcc ⟨hA.next, hA.below⟩ (hs _ (.inl ⟨by tn, by tn⟩)) (hs _ (.inl ⟨by tn, by tn⟩))

/-! ## The calls -/

/-- `n_constraints`' postcondition, sealed: `s3X`'s and its value (`NcQ`). -/
@[irreducible] def NcPostC (env : Env) (r : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  (Spec.Layout.Table.NConstraintsPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) ∧
    WalkW.NcQ r m r' m'

/-- **`n_constraints` with no abort and its value.** -/
theorem ncC {p : Lprog (Op Reg) Reg} {j needK : Nat}
    (hnc : HoldsT env p j needK Layout.TableB.OpPre
      (fun r m r' m' => Spec.Layout.Table.NConstraintsPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hncT : Layout.TableT.nConstraintsSpecT env p j needK) :
    HoldsT env p j needK Layout.TableB.OpPre (NcPostC env) :=
  sealT (hnc.and_post ((WalkW.ncW hncT).pre_mono fun _ _ _ => trivial)) (fun _ _ h => h)
    fun _ _ _ _ h => by unfold NcPostC; exact h

/-- `grinding_bits`' postcondition, sealed: `s3X`'s and its value (`GbQ`). -/
@[irreducible] def GbPostC (env : Env) (r : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  (Spec.Transcript.GrindingBits.Post r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) ∧
    WalkW.GbQ r m r' m'

/-- **`grinding_bits` with no abort and its value.** -/
theorem gbC {p : Lprog (Op Reg) Reg} {j needG : Nat}
    (hgb : HoldsT env p j needG (fun _ _ => True)
      (fun regs m r' m' => Spec.Transcript.GrindingBits.Post regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hgbT : Transcript.GrindingBitsT.specT env p j needG) :
    HoldsT env p j needG (fun _ _ => True) (GbPostC env) :=
  sealT (hgb.and_post (WalkW.gbW hgbT)) (fun _ _ h => h) fun _ _ _ _ h => by unfold GbPostC; exact h

/-- `grind_check`'s arguments, sealed: `s3X`'s and `s3W`'s. -/
@[irreducible] def GcPreC (env : Env) (top : Word) (t : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  WalkB.GcPreB env top r M ∧ WalkW.GcPreW env top t r M

/-- `grind_check`'s postcondition, sealed: `s3X`'s and `s3W`'s. -/
@[irreducible] def GcPostC (env : Env) (top : Word) (t : Model.TState) (r : Reg → Word) (M : MachineState)
    (r' : Reg → Word) (M' : MachineState) : Prop :=
  WalkB.GcPostB env top r M r' M' ∧ WalkW.GcPostW env top t r M r' M'

/-- **`grind_check` with no abort, at `0` bits.** -/
theorem gcC {p : Lprog (Op Reg) Reg} {j needC : Nat}
    (hgc : HoldsT env p j needC (Transcript.GrindCheckB.PreBP env)
      (fun r m r' m' => Transcript.GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      GrindCheck.Out)
    (hgcT : Transcript.GrindCheckT.specT env p j needC) (hgcF : GrindCheck.spec env p j needC) {top : Word}
    (hlim : 1264 ≤ top.toNat) (t : Model.TState) :
    HoldsT env p j needC (GcPreC env top t) (GcPostC env top t) GrindCheck.Out :=
  sealT ((WalkB.gcSealedB hgc (top := top)).and_both (WalkW.gcW hgcT hgcF hlim t))
    (fun _ _ h => by unfold GcPreC at h; exact h) fun _ _ _ _ h => by unfold GcPostC; exact h

/-- `Sponge::sample`'s postcondition, sealed: `s3X`'s and `s3W`'s. -/
@[irreducible] def SaPostC (env : Env) (top : Word) (s : Model.SpongeRust) (r : Reg → Word) (M : MachineState)
    (r' : Reg → Word) (M' : MachineState) : Prop :=
  WalkB.SaPostB env top r M r' M' ∧ WalkW.SaPostW env top s r M r' M'

/-- **`Sponge::sample` with no abort and its challenge.** -/
theorem saC {p : Lprog (Op Reg) Reg} {j needS : Nat}
    (hsa : HoldsT env p j needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out)
    (hsaT : Transcript.SampleT.specT env p j needS) (hsaF : Sample.spec env p j needS) {top : Word}
    (hlim : 1264 ≤ top.toNat) (s : Model.SpongeRust) :
    HoldsT env p j needS (WalkW.SaPreW env top s) (SaPostC env top s) Sample.Out :=
  sealT ((WalkB.saSealedB hsa (top := top)).and_both (WalkW.saW hsaT hsaF hlim s))
    (fun _ _ h => ⟨by unfold WalkW.SaPreW at h; exact h.1, h⟩) fun _ _ _ _ h => by unfold SaPostC; exact h

/-- `powers`' arguments, sealed: `s3X`'s and `s3W`'s. -/
@[irreducible] def PwPreC (env : Env) (top : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  WalkB.PwPreB env top r M ∧ WalkW.PwPreW top r M

/-- `powers`' postcondition, sealed: `s3X`'s and `s3W`'s. -/
@[irreducible] def PwPostC (env : Env) (top : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  WalkB.PwPostB env top r M r' M' ∧ WalkW.PwPostW env top r M r' M'

/-- **`powers` with no abort and its powers.** -/
theorem pwC {p : Lprog (Op Reg) Reg} {j needW : Nat}
    (hpw : HoldsT env p j needW (Field.PowersB.PreB env)
      (fun regs m r' m' => Field.PowersT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Field.PowersB.powBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize))
    (hpwT : Field.PowersT.SpecT env p j needW) {top : Word}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needW (PwPreC env top) (PwPostC env top) (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  sealT ((WalkB.pwSealedB hpw hlim htop hal).and_both (WalkW.pwW hpwT hlim htop hal))
    (fun _ _ h => by unfold PwPreC at h; exact h) fun _ _ _ _ h => by unfold PwPostC; exact h

/-! ## The ghosts apart from the claims' buffer -/

/-- **`F252`'s ghosts apart from the claims' buffer** (capacity `c`, pointer `q`): the `Layout` `g.layout` kept by every
    memory `RelB` to `M`, and the out-of-domain point's buffer (pointer `p`) ending at or below `q`. -/
def LKO (env : Env) (bc : Model.BytecodeRust) (top : Word) (M : MachineState) (c q p : Word) (g : WalkW.Gh) : Prop :=
  (∀ X, WalkB.RelB env top M X c q → Spec.Layout.BuildLayout.BuiltLayoutAt env X (WalkW.lay top) g.layout bc) ∧
    (c.toNat = 0 ∨ p.toNat + 16 * g.oodPoint.length ≤ q.toNat)

theorem LKO.keep {bc : Model.BytecodeRust} {top c q p : Word} {M X : MachineState} {g : WalkW.Gh}
    (h : LKO env bc top M c q p g) (hr : WalkB.RelB env top M X c q) : LKO env bc top X c q p g :=
  ⟨fun Y hY => h.1 Y (hr.trans hY), h.2⟩

/-- **`F3` with `LKO`** of the claims' buffer (capacity `s7`, pointer `sp + 0x90`) and the point at `sp + 0x58`. -/
def F3D (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : LeanVM.Protocol.Compile.Proof)
    (top : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ (g : WalkW.Gh) (bus : Model.BusResultRust) (tk : Model.TState),
    (WalkW.Rest env bc pi pf top M (WalkW.kTab pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus) tk ∧
      WalkW.GhOk bc g ∧ WalkW.BusOk g.layout bc bus ∧ WalkW.G3 env bc top M g bus (R .x18) (R .x25) (R .x26)) ∧
    LKO env bc top M (R .x23) (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550440#64)) g

theorem F3D.toF3 {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : LeanVM.Protocol.Compile.Proof}
    {top : Word} {R : Reg → Word} {M : MachineState} (h : F3D env bc pi pf top R M) : F3 env bc pi pf top R M :=
  let ⟨g, bus, tk, h1, _⟩ := h
  ⟨g, bus, tk, h1⟩

/-- **`F3D` kept** by a call writing neither the frame from `sp + 0x40` to the root's end nor the heap below `NEXT`. -/
theorem F3D.keep {ret top c p0 t0 n0 : Word} {regs R R' : Reg → Word} {m M X : MachineState}
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : LeanVM.Protocol.Compile.Proof}
    (hC : WalkT.Ctx env top regs m) (hB : WalkT.BaseM env ret top regs m M) (hM3 : WalkT.M3 env top regs M c p0 t0 n0)
    (hA : WalkT.Agree env top M X) (hlim : 1264 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hk : ∀ a : Word, top.toNat ≤ a.toNat + 1200 → a.toNat + 336 < top.toNat → X.getMem a = M.getMem a)
    (e18 : R' .x18 = R .x18) (e25 : R' .x25 = R .x25) (e26 : R' .x26 = R .x26) (e23 : R' .x23 = R .x23)
    (h : F3D env bc pi pf top R M) : F3D env bc pi pf top R' X := by
  obtain ⟨g, bus, tk, ⟨⟨hRun, hT⟩, hGh, hBus, hG⟩, hL⟩ := h
  have hr : WalkB.RelB env top M X (R .x23) (M.getMem (top + 18446744073709550496#64)) :=
    ⟨hA.next, fun b hb _ => hA.below b hb, hA.above, fun b hb => by
      unfold InRange at hb
      rw [show (WalkW.lay top).toNat = top.toNat - 752 by tn] at hb
      exact hk b (by omega) (by omega)⟩
  unfold F3D
  rw [e18, e25, e26, e23, hk (top + 18446744073709550496#64) (by tn) (by tn),
    hk (top + 18446744073709550440#64) (by tn) (by tn)]
  exact ⟨g, bus, tk, ⟨⟨hRun, WalkW.trK hC hB hA hlim (fun b h1 h2 => hk b (by omega) (by omega)) hT⟩, hGh, hBus,
    WalkW.g3K hC hB hM3 hA hlim hal (fun a h1 h2 _ => hk a h1 h2) hG⟩, hL.keep hr⟩

section Facts

variable (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : LeanVM.Protocol.Compile.Proof)
  (top : Word) (R : Reg → Word) (M : MachineState)

/-- **`F138` with `LKO`** of the result's claims (capacity at the slot, pointer at `slot + 8`), the point in `s5`. -/
def F138D : Prop :=
  ∃ (g : WalkW.Gh) (bus : Model.BusResultRust) (tk : Model.TState),
    (WalkW.Rest env bc pi pf top M (WalkW.kTab pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus) tk ∧
      WalkW.GhOk bc g ∧ WalkW.FrR env bc top R M g ∧ WalkW.BusOk g.layout bc bus ∧
      Spec.Bus.ResultBusResultAt env M (WalkW.slot top) (some bus)) ∧
    LKO env bc top M (M.getMem (WalkW.slot top)) (M.getMem (top + 18446744073709551064#64)) (R .x21) g

/-- **`F252` with `LKO`** of the claims (capacity `s7`, pointer `sp + 0x90`), the point at `sp + 0x58`. -/
def F252D : Prop :=
  ∃ (g : WalkW.Gh) (bus : Model.BusResultRust) (xiPowers : List E) (tk : Model.TState),
    (WalkW.Rest env bc pi pf top M (WalkW.kDot pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus xiPowers)
        tk ∧
      WalkW.GhOk bc g ∧ WalkW.FrF env bc top M g ∧ WalkW.BusOk g.layout bc bus ∧
      Spec.Bus.EVecAt env M (top + 18446744073709551296#64) xiPowers ∧
      CCs env M (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550464#64)) bus.claims ∧
      Spec.Bus.TableSumcheck.ESlice env M (R .x18) (M.getMem (top + 18446744073709550488#64)) bus.point ∧
      Spec.Bus.TableSumcheck.ESlice env M (R .x25) (R .x26) bus.totals ∧
      SliceArgs (ArrayAt Layouts.Vec.byteSize (Spec.Bus.FormsAt env)) M (M.getMem (top + 18446744073709550472#64))
        (M.getMem (top + 18446744073709550480#64)) bus.forms ∧
      env.Live M (M.getMem (top + 18446744073709550472#64)) (Layouts.Vec.byteSize * bus.forms.length)) ∧
    LKO env bc top M (R .x23) (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550440#64)) g

end Facts

/-- **Step 276, strengthened**: `I138C` with `F138D` in place of `F138`. -/
def I138D : InvW := fun bc pi pf env ret top regs m R M =>
  WalkB.I138X env ret top regs m R M ∧ F138D env bc pi pf top R M ∧
    Bus.BusBalBS.SepAt M (WalkW.slot top) (vecLen M (WalkW.slot top)).toNat

/-- **Step 504, strengthened**: `I252C` with `F252D` in place of `F252`. -/
def I252D : InvW := fun bc pi pf env ret top regs m R M =>
  WalkB.I252X env ret top regs m R M ∧ F252D env bc pi pf top R M ∧
    SepQ M (M.getMem (top + 18446744073709550496#64)) (R .x23) (M.getMem (top + 18446744073709550464#64)).toNat

theorem I138D.toC {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : LeanVM.Protocol.Compile.Proof}
    {ret top : Word} {regs : Reg → Word} {m : MachineState} {R : Reg → Word} {M : MachineState}
    (h : I138D bc pi pf env ret top regs m R M) : I138C bc pi pf env ret top regs m R M :=
  let ⟨h1, ⟨g, bus, tk, ⟨a, b, c, d, e⟩, _⟩, h3⟩ := h
  ⟨h1, ⟨g, bus, tk, a, b, c, d, e⟩, h3⟩

theorem I252D.toC {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : LeanVM.Protocol.Compile.Proof}
    {ret top : Word} {regs : Reg → Word} {m : MachineState} {R : Reg → Word} {M : MachineState}
    (h : I252D bc pi pf env ret top regs m R M) : I252C bc pi pf env ret top regs m R M :=
  let ⟨h1, ⟨g, bus, xp, tk, a, _⟩, h3⟩ := h
  ⟨h1, ⟨g, bus, xp, tk, a⟩, h3⟩

/-! ## The cuts -/

/-- The tables' loop head: `WalkB.L170X` with `WalkW.L170W`'s functional facts and `SQ` of the capacity `s7`. -/
def L170C (P : Word) (j : Nat) : InvW := fun bc pi pf env ret top regs m R M =>
  WalkB.L170X P j env ret top regs m R M ∧
    (F3D env bc pi pf top R M ∧ OpW env P M ∧ R .x24 = BitVec.ofNat 64 (nCs j)) ∧ SQ top (R .x23) M

/-- Step 176: `WalkB.C3X` with `WalkW.C3W`'s functional facts and `SQ` of the capacity `s7`. -/
def C3C : InvW := fun bc pi pf env ret top regs m R M =>
  WalkB.C3X env ret top regs m R M ∧ (F3D env bc pi pf top R M ∧ R .x24 = 2#64) ∧ SQ top (R .x23) M

/-- The tables' loop with `k` tables left. -/
def TabIC (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : LeanVM.Protocol.Compile.Proof)
    (ret top : Word) (regs : Reg → Word) (m : MachineState) (P : Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  L170C P (6 - k) bc pi pf env ret top regs m R M ∧ 1 ≤ k ∧ k ≤ 6

end Rv64mc.Proof.WalkC
