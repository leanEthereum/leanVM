module

public import Bridge.NativeRustcVmArm.Code.Vm.EachRowOfNextLevel.Names
public import NativeRustcVmArm.Whir.NextLevel.Zero
public meta import Bridge.NativeRustcVmArm.Code.Vm.NextLevel
public meta import NativeRustcVmArm.Whir.NextLevel.Exec

/-! Run the authenticated row iterator, preserving the inputs of the final glue call. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.NextLevel
open NativeRustcVm (EWAt)

@[expose] public section

/-- The non-failing row path has produced the batched row value. -/
structure Batch (a : NativeRustcVm.Region) (m0 : MachineData) (w : WhirStateW)
    (point : Array EW) (v lam : EW) (qs : Array UInt64) (batched : EW) (t : TState)
    (m : MachineData) : Prop where
  fr : NFr m0 m
  work : m.regs.X20.toBitVec = pA m0
  payload : Payload m0 w point qs m.dmem
  ood : EWAt m.dmem (loc m0 0) v
  lambda : EWAt m.dmem (loc m0 24) lam
  value : EWAt m.dmem (loc m0 144) batched
  ts : TStateAt m.dmem (tA m0) a t

end

set_option Elab.async false
sym_block suffix_b17 := exec b17 fS

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData} {k : Nat} {point : Array EW} {qs : Array UInt64} {v lam : EW}

/-- A successful row call supplies the exact weighted batch; a failed leaf finishes with zero. -/
theorem batchRows (hp : Placed code k) (h : NextLevelPre a s level w m0)
    (her : ∀ a q rows, Spec (Labels.label NativeRustcVmArm.Vm.EachRowOfNextLevel.entryLabel)
      (EachRowNextPre a q rows) (EachRowNextPost rows))
    {st : MachineState} {rws : RowsW} {s' : TState}
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.EachRowOfNextLevel.entryLabel ∧
      retOf st.data = Host.addrOf (k + b17Offset))
    (ho : RowCall a m0 w point v lam qs rws s' st.data)
    (hmodel : runN level w m0 s = rowTail m0 w point v lam qs rws s')
    (cont : ∀ (st' : MachineState) (batched : EW), st'.pc = Host.addrOf (k + b18Offset) →
      Batch a m0 w point v lam qs batched s' st'.data →
      runN level w m0 s = some (glueLevel w lam point v qs batched, s') →
      Eventually (step1 Host.exe) (Goal a s level w m0) st') :
    Eventually (step1 Host.exe) (Goal a s level w m0) st := by
  have c := ctx h
  have hle : 272 + eachRowNextStack ≤ nextLevelStack := by native_decide
  have hc : ∀ m', EachRowNextPost rws st.data m' →
      SameOutside st.data.dmem m'.dmem (fun q ↦ InRange (stackBelow st.data eachRowNextStack) eachRowNextStack q ∨
        InRange (loc m0 144) 48 q) := by
    intro m' hpost
    have hs := hpost.2.2.1
    change ChangesIn st.data m' eachRowNextStack [⟨(eachRowEnv st.data 0).toBitVec, 24⟩,
      ⟨(eachRowEnv st.data 1).toBitVec, 24⟩] at hs
    rw [ho.batch, ho.weight] at hs
    refine NativeRustcVm.SameOutside.mono hs fun p hp ↦ ?_
    rcases hp with hp | hp
    · right
      simp only [NativeRustcVm.inAny_cons_iff, NativeRustcVm.inAny_nil, or_false,
        NativeRustcVm.Region.Holds] at hp
      have hn := NativeRustcVm.NoWrap.sub (frNoWrap h) (by decide : 144 + 48 ≤ 272)
      rcases hp with hp | hp
      · exact NativeRustcVm.InRange.mono hp (NativeRustcVm.NoWrap.mono hn (by native_decide)) hn le_rfl (by omega)
      · rw [show loc m0 168 = off (loc m0 144) 24 from by rw [loc, loc, off_off]] at hp
        exact NativeRustcVm.InRange.of_sub hp hn (by native_decide)
    · exact .inl hp
  refine ncall c ho.fr (N' := eachRowNextStack) (o := 144) (n := 48) hle (by native_decide)
    (her a (merkleA m0) rws) hpc ho.pre (fun m' hpost ↦
      ⟨NativeRustcVm.SameOutside.mono (hc m' hpost) (fun _ hp ↦ hp.elim .inl (.inr ∘ .inl)), hpost.2.2.2⟩)
    fun m2 hf2 hpost _ hregs ↦ ?_
  have hs := hc m2 hpost
  have hsN : ∀ q, (InRange (stackBelow st.data eachRowNextStack) eachRowNextStack q ∨
      InRange (loc m0 144) 48 q) → InRange (stackBelow m0 nextLevelStack) nextLevelStack q := by
    intro q hq
    rcases hq with hq | hq
    · exact suffixStack h ho.fr hle hq
    · exact suffixLocal h (by decide : 144 + 48 ≤ 272) hq
  have hk := hpost.2.2.2.2.2
  have ht := ho.ts.frame hk (fun q hq ↦ stackAway h (hsN q hq)) hs
  have hpay := payload_keep h hs (fun q hq ↦ .inl (hsN q hq)) ho.payload
  have hV := localEW_keep h ho.fr hle (by decide : 144 + 48 ≤ 272) (by decide : 0 + 24 ≤ 272)
    (by native_decide) hs (fun _ hq ↦ hq.elim .inl (.inr ∘ .inl)) ho.ood
  have hL := localEW_keep h ho.fr hle (by decide : 144 + 48 ≤ 272) (by decide : 24 + 24 ≤ 272)
    (by native_decide) hs (fun _ hq ↦ hq.elim .inl (.inr ∘ .inl)) ho.lambda
  have hw := (congrArg UInt64.toBitVec (hregs .X20 rfl)).trans ho.work
  obtain ⟨hok, hval, -, -⟩ := hpost
  change m2.regs.X0 = okWord ((wordSlice st.data st.data.regs.X1.toBitVec st.data.regs.X2.toNat).mapM rws.leaf).isSome at hok
  change ∀ words, (wordSlice st.data st.data.regs.X1.toBitVec st.data.regs.X2.toNat).mapM rws.leaf = some words →
    EWAt m2.dmem (eachRowEnv st.data 0).toBitVec
      (batchedOf st.data.regs.X0.toNat (slice st.data st.data.regs.X4 st.data.regs.X5) words
        (NativeRustcVm.ewOf st.data.dmem (eachRowEnv st.data 2).toBitVec)) at hval
  rw [ho.queries] at hok
  rw [ho.queries, ho.batch, ho.index, ho.alpha, ho.challenge, NativeRustcVm.ewOf_of_ewAt ho.lambda] at hval
  let hm := mF (rs := []) h hf2
  refine blk hp h b17_in_code (by simp [b17]) suffix_b17 (wfF h hf2) hm
    (by native_decide) rfl (by native_decide) hf2 rfl fun st3 hm3 hpc3 hf3 _ ↦ ?_
  have hd := hm3.dmem_eq (wfF h hf2) rfl
  have hw3 := (congrArg UInt64.toBitVec (Match.reg_eq hm hm3 (r := .X20) (v := .reg .X20) rfl rfl)).trans hw
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, Env.ofMachine_regs,
    show m2.regs.getXReg .X0 = m2.regs.X0 from rfl] at hpc3
  cases hwords : qs.mapM rws.leaf with
  | none =>
    rw [hwords] at hok
    have hnone : runN level w m0 s = none := by rw [hmodel, rowTail, hwords]; rfl
    rw [hok] at hpc3
    have hpc20 : st3.pc = Host.addrOf (k + b20Offset) := by
      have hzero : (low .W32 (okWord false).toBitVec == low .W32 0#64) = true := by native_decide
      simpa only [Option.isSome_none, hzero, ↓reduceIte, lbl_10 hp] using hpc3
    exact none_exit hp h hf3 hpc20 hnone
  | some words =>
    rw [hwords] at hok
    have hpc18 : st3.pc = Host.addrOf (k + b18Offset) := by
      rw [hok] at hpc3
      have hone : (low .W32 (okWord true).toBitVec == low .W32 0#64) = false := by native_decide
      simpa only [Option.isSome_some, hone, Bool.false_eq_true, ↓reduceIte,
        Nat.add_assoc, b17_next] using hpc3
    have hres := hval words (by rw [hwords])
    have he : runN level w m0 s = some (glueLevel w lam point v qs
        (batchedOf m0.regs.X1.toNat (alphas m0 w) words lam), s') := by
      rw [hmodel, rowTail, hwords]; rfl
    exact cont st3 _ hpc18 ⟨hf3, hw3, hd ▸ hpay, hd ▸ hV, hd ▸ hL, hd ▸ hres, hd ▸ ht⟩ he

end

end NativeRustcVmArm.Whir.NextLevel
