module

public import NativeRustcVmX64.Whir.FinalLevel.Exec
public import NativeRustcVmX64.Whir.FinalLevel.Model
public import NativeRustcVmX64.Spec.Whir
public import NativeRustcVmX64.Sumcheck.Ctx
public meta import NativeRustcVmX64.Spec.Whir
public meta import NativeRustcVmX64.Whir.FinalLevel.Exec

namespace NativeRustcVmX64.Whir.Levels.FL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Sumcheck

open NativeRustcVm (BufWordsAt BufEWAt)
@[expose] public section

abbrev tA (m : MachineData) : BitVec 64 := reg m .rdi
abbrev bA (m : MachineData) : BitVec 64 := stackArg m 1
abbrev pA (m : MachineData) : BitVec 64 := stackArg m 2
abbrev qA (m : MachineData) : BitVec 64 := off (pA m) queriesOff
abbrev mA (m : MachineData) : BitVec 64 := off (pA m) merkleOff
abbrev mu (m : MachineData) : Nat := (reg m .r9).toNat
abbrev laneFolds (m : MachineData) : Nat := (stackArg m 0).toNat
abbrev alphaStart (m : MachineData) : Nat := (reg m .r8).toNat
abbrev fa (m : MachineData) : BitVec 64 := stackBelow m 2256
abbrev loc (m : MachineData) (j : Nat) : BitVec 64 := off (fa m) j

def outs (m : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange (pA m) whirBytes q ∨ NativeRustcVm.InRange (tA m) tstateBytes q

abbrev Sm (m d : MachineData) : Prop :=
  NativeRustcVm.SameOutside m.dmem d.dmem (fun q ↦
    NativeRustcVm.InRange (stackBelow m finalLevelStack) finalLevelStack q ∨ outs m q)

structure Fr (m : MachineData) (o : Nat) (d : MachineData) : Prop where
  frame : Frame m 2256 slots o d
  same : Sm m d

abbrev runF (level : Whir.Level) (b : BasisW) (w : WhirStateW) (alphas : Array EW)
    (m : MachineData) (s : TState) : Option (Unit × TState) :=
  (finalLevelM (reg m .rsi).toNat level (mu m) (laneFolds m) b w alphas).run s

structure Geo (sp t p aw al rc : Nat) : Prop where
  hN : 5232 ≤ sp
  hA : sp + 32 ≤ 2 ^ 64
  tW : t + 728 ≤ 2 ^ 64
  pW : p + 35344 ≤ 2 ^ 64
  aW : aw + al ≤ 2 ^ 64
  rW : rc + 192 ≤ 2 ^ 64
  tS : t + 728 ≤ sp - 5232 ∨ sp + 32 ≤ t
  pS : p + 35344 ≤ sp - 5232 ∨ sp + 32 ≤ p
  aS : aw + al ≤ sp - 5232 ∨ sp + 8 ≤ aw
  rS : rc + 192 ≤ sp - 5232 ∨ sp + 8 ≤ rc
  pT : p + 35344 ≤ t ∨ t + 728 ≤ p
  pA : p + 35344 ≤ aw ∨ aw + al ≤ p
  tA : t + 728 ≤ aw ∨ aw + al ≤ t
  tR : t + 728 ≤ rc ∨ rc + 192 ≤ t
  pR : p + 35344 ≤ rc ∨ rc + 192 ≤ p

section
variable [Labels]

/-- The entry's register and stack arguments, and the memory they describe. -/
structure Ctx (a : NativeRustcVm.Region) (s : TState) (level : Whir.Level)
    (ba : BasisAddrs) (b : BasisW) (w : WhirStateW) (alphas : Array EW) (m : MachineData) : Prop where
  wt : WhirT m (tA m) a finalLevelStack
  args : ArgsOk m 3
  ts : TStateAt m.dmem (tA m) a s
  oo : OpenOk a s
  wa : WhirAt m.dmem (pA m) w
  rate_reg : (reg m .rdx).toNat = level.logInvRate
  queries_reg : (reg m .rcx).toNat = level.queries
  alpha_size : alphaStart m + level.fold = w.alphas.size
  alpha_extract : alphas = w.alphas.extract (alphaStart m) w.alphas.size
  fold : level.fold ≤ roundCap
  folded : 2 ^ mu m ≤ foldedCap
  alphas : w.alphas.size + mu m ≤ stackCap
  lanes : laneFolds m ≤ w.alphas.size + mu m
  rate : level.logInvRate < 64
  qs : level.queries ≤ queryCap
  glued : ∀ g ∈ w.glued, g.foldStart ≤ w.alphas.size
  bw : BasisWAt m.dmem (bA m) ba b
  pout : WhirOut m (tA m) a (pA m) whirBytes finalLevelStack
  bp : BasisIn m (bA m) ba finalLevelStack (pA m) whirBytes
  bt : BasisIn m (bA m) ba finalLevelStack (tA m) tstateBytes
  bap : BasisApart (bA m) ba
  at' : NativeRustcVm.Apart (rspOf m + 8#64) 24 (tA m) tstateBytes
  ap : NativeRustcVm.Apart (rspOf m + 8#64) 24 (pA m) whirBytes
  got : GotAt m finalLevelStack
    ([(tA m, tstateBytes), (a.addr, a.size), (pA m, whirBytes), (rspOf m + 8#64, 24)] ++
      rodataAreas) ["memcpy", "memset"]
  gotBasis : GotAt m finalLevelStack (basisRingAreas ba) ["memset"]

abbrev Goal (a : NativeRustcVm.Region) (s : TState) (level : Whir.Level) (b : BasisW)
    (w : WhirStateW) (alphas : Array EW) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ FinalLevelPost a s level b w alphas m st.data

end

/-- At the openings call: the queries were sampled by the transcript, not supplied by the caller. -/
structure Queried (a : NativeRustcVm.Region) (m d : MachineData) (w : WhirStateW)
    (folded : Array EW) (qs : Array UInt64) (t : TState) : Prop where
  fr : Fr m 8 d
  whir : WhirAt d.dmem (pA m) w
  index : NativeRustcVm.WordAt d.dmem (loc m 32) (UInt64.ofBitVec (reg m .rsi))
  transcriptReg : reg d .r12 = tA m
  residual : reg d .rbx = reg m .r9
  start : reg d .rbp = reg m .r8
  len : (reg d .r15).toNat = 2 ^ mu m
  foldSize : folded.size = 2 ^ mu m
  foldAt : NativeRustcVm.EWsAt d.dmem (loc m 936) folded.toList
  queries : BufWordsAt d.dmem (qA m) queryCap qs.toList
  ts : TStateAt d.dmem (tA m) a t
  oo : OpenOk a t

/-- At the residual sumcheck: every authenticated row has passed its check. -/
structure RowsChecked (a : NativeRustcVm.Region) (m d : MachineData) (w : WhirStateW)
    (folded : Array EW) (t : TState) : Prop where
  fr : Fr m 8 d
  whir : WhirAt d.dmem (pA m) w
  workReg : reg d .rsi = pA m
  transcriptReg : reg d .r12 = tA m
  residual : reg d .rbx = reg m .r9
  len : NativeRustcVm.WordAt d.dmem (loc m 80) (2 ^ mu m).toUInt64
  base : NativeRustcVm.WordAt d.dmem (loc m 128) (UInt64.ofBitVec (off (pA m) 32))
  foldSize : folded.size = 2 ^ mu m
  foldAt : NativeRustcVm.EWsAt d.dmem (loc m 936) folded.toList
  ts : TStateAt d.dmem (tA m) a t

/-- At the successful end of sumcheck: the tail occupies the newly appended α slots. -/
structure TailDone (a : NativeRustcVm.Region) (m d : MachineData) (w : WhirStateW)
    (folded tail : Array EW) (claim : EW) (t : TState) : Prop where
  fr : Fr m 8 d
  point : BufEWAt d.dmem (off (pA m) alphasOff) stackCap (w.alphas ++ tail).toList
  gluedCount : NativeRustcVm.WordAt d.dmem (off (pA m) gluedOff) w.glued.size.toUInt64
  glued : ∀ i (hi : i < w.glued.size),
    GluedAt d.dmem (off (pA m) (gluedOff + 8 + gluedBytes * i)) w.glued[i]
  gluedLe : w.glued.size ≤ gluedCap
  outcome : OptEWAt d.dmem (loc m 208) (some claim)
  tailSize : tail.size = mu m
  tailPtr : reg d .r15 = off (pA m) (32 + 24 * w.alphas.size)
  pointLen : (reg d .rbp).toNat = w.alphas.size + mu m
  residual : reg d .rbx = reg m .r9
  len : NativeRustcVm.WordAt d.dmem (loc m 80) (2 ^ mu m).toUInt64
  base : NativeRustcVm.WordAt d.dmem (loc m 128) (UInt64.ofBitVec (off (pA m) 32))
  foldSize : folded.size = 2 ^ mu m
  foldAt : NativeRustcVm.EWsAt d.dmem (loc m 936) folded.toList
  ts : TStateAt d.dmem (tA m) a t

/-- The unrotated tail and the weight computed using the once-rotated basis point. -/
structure TerminalInputs (a : NativeRustcVm.Region) (m d : MachineData) (w : WhirStateW)
    (folded tail : Array EW) (claim weight : EW) (t : TState) : Prop where
  fr : Fr m 8 d
  tailAt : NativeRustcVm.EWsAt d.dmem (off (pA m) (32 + 24 * w.alphas.size)) tail.toList
  tailSize : tail.size = mu m
  tailPtr : NativeRustcVm.WordAt d.dmem (loc m 40)
    (UInt64.ofBitVec (off (pA m) (32 + 24 * w.alphas.size)))
  residual : reg d .rbx = reg m .r9
  len : NativeRustcVm.WordAt d.dmem (loc m 80) (2 ^ mu m).toUInt64
  foldSize : folded.size = 2 ^ mu m
  foldAt : NativeRustcVm.EWsAt d.dmem (loc m 936) folded.toList
  claim0 : NativeRustcVm.WordAt d.dmem (loc m 32) claim.c0
  claim1 : NativeRustcVm.WordAt d.dmem (loc m 120) claim.c1
  claim2 : NativeRustcVm.WordAt d.dmem (loc m 112) claim.c2
  weight0 : NativeRustcVm.WordAt d.dmem (loc m 24) weight.c0
  weight1 : NativeRustcVm.WordAt d.dmem (loc m 96) weight.c1
  weight2 : NativeRustcVm.WordAt d.dmem (loc m 104) weight.c2
  ts : TStateAt d.dmem (tA m) a t

theorem stack_eq : finalLevelStack = 5232 := by native_decide
theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 2256 := by native_decide
theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide
theorem slots_ge : ∀ p ∈ slots, 2208 ≤ p.1 := by native_decide

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {alphas : Array EW} {m : MachineData}

namespace Ctx

theorem of_pre (h : FinalLevelPre a s level ba b w alphas m) : Ctx a s level ba b w alphas m := by
  obtain ⟨hwt, hargs, hts, hoo, hwa, hrate, hqueries, hstart, hextract, hfold, hfolded, halphas,
    hlanes, hr, hq, hg, hb, hp, hbp, hbt, hapa, hat, hap, hgot, hgotBasis⟩ := h
  exact ⟨hwt, hargs, hts, hoo, hwa, hrate, hqueries, hstart, hextract, hfold, hfolded, halphas,
    hlanes, hr, hq, hg, hb, hp, hbp, hbt, hapa, hat, hap, hgot, hgotBasis⟩

variable (c : Ctx a s level ba b w alphas m)
include c

theorem stack : StackOk m finalLevelStack := c.wt.1

/-- The folded polynomial fits precisely the residual sizes checked by the pin. -/
theorem mu_le : mu m ≤ 5 :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp c.folded

theorem mu64 : mu m < 64 := by have := c.mu_le; omega

theorem geo : Geo (rspOf m).toNat (tA m).toNat (pA m).toNat a.addr.toNat a.size rcAddr.toNat := by
  have hN := c.stack.1
  have hsb := stackBelow_toNat hN
  have hA := c.args.2
  have harg : (rspOf m + 8#64).toNat = (rspOf m).toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have tS := c.wt.2.2.2.1.1
  have aS := c.wt.2.2.2.1.2.1
  have pS := c.pout.1.2.2.2.2.1
  have rS := c.wt.2.1.2.2
  unfold Apart at tS aS pS
  unfold NativeRustcVm.Apart at rS
  rw [hsb, stack_eq] at tS aS pS rS
  have tA := c.at'
  have pA := c.ap
  simp only [NativeRustcVm.Apart, harg, tstateBytes, whirBytes] at tA pA
  simp only [tstateBytes] at tS
  simp only [whirBytes] at pS
  refine ⟨?_, ?_, c.ts.footprint.1.2, c.pout.1.2.1, c.ts.footprint.2.1.2, c.wt.2.1.2.1,
    ?_, ?_, ?_, ?_, c.pout.1.2.2.1, c.pout.1.2.2.2.1, c.ts.footprint.2.2,
    c.wt.2.2.2.1.2.2, c.pout.1.2.2.2.2.2⟩ <;> rw [stack_eq] at hN <;> omega

end Ctx
end
end

end NativeRustcVmX64.Whir.Levels.FL
