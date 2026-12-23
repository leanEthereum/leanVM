module

public import NativeRustcVmArm.Tables.PublicInputPhase.Limbs

/-! The two interpolation blocks use the same cubic ABI, differing only in digest offsets. -/

namespace NativeRustcVmArm.Tables.PublicInputPhase

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PublicInputPhase
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Layout (claimsBytes ClaimsWAt claimCap)
set_option linter.concreteInstances false

@[expose] public section

abbrev limbIndex (second : Bool) : Nat := if second then 1 else 0
abbrev interpBlock (second : Bool) : List Directive := if second then b7 else b4
abbrev interpOffset (second : Bool) : Nat := if second then b7Offset else b4Offset
abbrev pushOffset (second : Bool) : Nat := if second then b8Offset else b5Offset
abbrev pointWords (second : Bool) (ch : EW) : List (Nat × UInt64) := if second then ptWords ch else ptTail

end

private theorem load_frame [Labels] (m : MachineData) (b p : BitVec 64) (o : Nat) :
    (Sym.load 0 o 8).eval (Env.ofMachine m [(b, 896), (p, 32)]) =
      (NativeRustcVm.wordOf m.dmem (b + BitVec.ofNat 64 o)).toBitVec := by
  show Env.load _ 0 o 8 = _
  rw [load_eq_wordOf]
  rfl

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {L : LayoutW}
  {pub : Vector UInt64 4} {cs cur : Array ColumnClaimW} {m0 : MachineData}

/-- The selected digest pair is interpolated at the sampled element. The point and challenge
survive the call, and the next block sees the interpolant at frame offset 776. -/
theorem interpolate (hp : Placed code k) (hpre : PublicInputPhasePre a s L pub cs m0)
    (hmle : Spec (Labels.label NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    (second : Bool) {m : MachineData} (hi : Body a s L cur m0 m)
    (hch : NativeRustcVm.EWAt m.dmem (base m0 896 + 8#64) s.sponge.squeeze.1)
    (hpt : Bus.FrameWords m.dmem (base m0 896) (pointWords second s.sponge.squeeze.1))
    {R : MachineState → Prop}
    (cont : ∀ m', Body a s L cur m0 m' →
      NativeRustcVm.EWAt m'.dmem (base m0 896 + 8#64) s.sponge.squeeze.1 →
      Bus.FrameWords m'.dmem (base m0 896) (ptWords s.sponge.squeeze.1) →
      NativeRustcVm.EWAt m'.dmem (base m0 896 + 776#64) (limbValue pub s.sponge.squeeze.1 (limbIndex second)) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + pushOffset second)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + interpOffset second)⟩ := by
  obtain ⟨hS, -, hts, htok, hco, -, -, -, -, hPin, hpub, -⟩ := hpre
  have hS1 := StackOk.rebase hS hi.kept
  have hPR : Readable (reb m0 m.dmem) m0.regs.X2.toBitVec 32 :=
    ⟨fun i h ↦ hi.kept _ (hPin.1.1 i h), hPin.1.2⟩
  have hpub' : NativeRustcVm.WordsAt m.dmem m0.regs.X2.toBitVec pub.toList :=
    NativeRustcVm.Tables.WordsAt.of_same hpub (input_same hS hi.same hPin.1.2 hPin.2.1
      (hPin.2.2 ⟨m0.regs.X0.toBitVec, tstateBytes⟩ (by simp)) hts.footprint.1.2
      (hPin.2.2 ⟨m0.regs.X3.toBitVec, claimsBytes⟩ (by simp)) hco.2.1) (by simp)
  have hwf := Bus.wf_frame2 hS1 le_N hi.fr.kept hPR hPin.2.1
  have hm := Bus.Gkr.match_frameW (n := 32) hS1 le_N rfl hi.fr.sp (congrArg UInt64.toBitVec hi.args.x21)
  have hin : (interpBlock second).IsInfixAt Host.prog (k + interpOffset second) := by
    cases second
    · exact b4_in_code.trans hp.1 (by simp [b4])
    · exact b7_in_code.trans hp.1 (by simp [b7])
  have hex : exec (interpBlock second) pubS = some (Bus.after (interpBlock second) pubS,
      .call NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel) := by
    cases second
    · exact Bus.after_eq run_b4 ▸ run_b4
    · exact Bus.after_eq run_b7 ▸ run_b7
  have hnext : k + interpOffset second + (interpBlock second).length = k + pushOffset second := by
    cases second <;> simp [interpOffset, interpBlock, pushOffset, b4, b7, b4Offset, b5Offset, b7Offset, b8Offset]
  refine exec_then hin hex hwf hm fun st hm' hpc ↦ ?_
  rw [hnext] at hpc
  have hok : InterpOk (Bus.after (interpBlock second) pubS) (limbIndex second) := by
    cases second
    · exact ok_b4.1
    · exact ok_b7.1
  obtain ⟨hsp, hfw, hkeep, hregs, w0, w1, w2, w3, w4, w5, n8, n16, n24⟩ := hok
  have hf := Bus.Fr.block hi.fr hS.2.1 le_N hm' hwf hsp hfw hkeep slots_le
  have hw (i : Nat) (h : i < 4) : NativeRustcVm.wordOf m.dmem
      (m0.regs.X2.toBitVec + BitVec.ofNat 64 (8 * i)) = pub[i]! := by
    rw [NativeRustcVm.wordOf_of_wordAt (NativeRustcVm.wordsAt_getElem hpub' (i := i) (by simpa using h))]
    simp [getElem!_pos, h]
  have hl (o : Nat) (ho : o + 8 ≤ 896) (i : Nat) (hi : i < 4)
      (hh : WordW (Bus.after (interpBlock second) pubS) o (.load 1 (8 * i) 8)) :
      NativeRustcVm.WordAt st.data.dmem (base m0 896 + BitVec.ofNat 64 o) pub[i]! := by
    have h := Bus.wordAt_write hm' (r := 0) rfl ho hh
    rwa [Bus.load_r1, hw i hi] at h
  have hn : limbIndex second < 2 := by cases second <;> native_decide
  have hv0 := hl 800 (by native_decide) (limbIndex second) (by omega) w0
  rw [show 8 * (limbIndex second) + 16 = 8 * (2 + limbIndex second) by omega] at w3
  have hv3 := hl 824 (by native_decide) (2 + limbIndex second) (by omega) w3
  have zero (o : Nat) (ho : o + 8 ≤ 896) (hw : WordW (Bus.after (interpBlock second) pubS) o (.lit 0)) :
      NativeRustcVm.WordAt st.data.dmem (base m0 896 + BitVec.ofNat 64 o) 0 := by
    have h := Bus.wordAt_write hm' (r := 0) (b := base m0 896) (sz := 896) rfl ho hw
    simp only [Sym.eval] at h
    rw [show UInt64.ofBitVec 0#64 = 0 by native_decide] at h
    exact h
  have hxy : NativeRustcVm.EWsAt st.data.dmem (base m0 896 + 800#64)
      [EW.ofK pub[limbIndex second]!, EW.ofK pub[2 + limbIndex second]!] := by
    rw [NativeRustcVm.ewsAt_iff]
    intro i hi
    simp only [NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add]
    cases i with
    | zero =>
      change NativeRustcVm.WordAt st.data.dmem (base m0 896 + 800#64) pub[limbIndex second]! ∧
        NativeRustcVm.WordAt st.data.dmem (base m0 896 + 808#64) 0 ∧
        NativeRustcVm.WordAt st.data.dmem (base m0 896 + 816#64) 0
      exact ⟨hv0, zero 808 (by omega) w1, zero 816 (by omega) w2⟩
    | succ i =>
      have he : i = 0 := by simp at hi; omega
      subst i
      change NativeRustcVm.WordAt st.data.dmem (base m0 896 + 824#64) pub[2 + limbIndex second]! ∧
        NativeRustcVm.WordAt st.data.dmem (base m0 896 + 832#64) 0 ∧
        NativeRustcVm.WordAt st.data.dmem (base m0 896 + 840#64) 0
      exact ⟨hv3, zero 832 (by omega) w4, zero 840 (by omega) w5⟩
  obtain ⟨c0, c1, c2⟩ := NativeRustcVm.ewAt_iff.mp hch
  rw [NativeRustcVm.addr_add_add] at c1 c2
  have hch' : NativeRustcVm.EWAt st.data.dmem (base m0 896 + 8#64) s.sponge.squeeze.1 := by
    rw [NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
    exact ⟨Bus.wordAt_keep hm' (r := 0) rfl (by native_decide) n8 c0,
      Bus.wordAt_keep hm' (r := 0) rfl (by native_decide) n16 c1,
      Bus.wordAt_keep hm' (r := 0) rfl (by native_decide) n24 c2⟩
  have hpt' : Bus.FrameWords st.data.dmem (base m0 896) (ptWords s.sponge.squeeze.1) := by
    cases second
    · obtain ⟨-, p0, p1, p2, hz⟩ := ok_b4
      have copyW (o i : Nat) (ho : o + 8 ≤ 896) (x : UInt64)
          (hi : NativeRustcVm.WordAt m.dmem (base m0 896 + BitVec.ofNat 64 i) x)
          (hw : WordW (Bus.after b4 pubS) o (.load 0 i 8)) :
          NativeRustcVm.WordAt st.data.dmem (base m0 896 + BitVec.ofNat 64 o) x := by
        have h := Bus.wordAt_write hm' (r := 0) (b := base m0 896) (sz := 896) rfl ho hw
        rw [load_frame, show base (reb m0 m.dmem) 896 = base m0 896 from rfl,
          NativeRustcVm.wordOf_of_wordAt hi] at h
        exact h
      intro p hp
      simp only [ptWords, List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | hp
      · exact copyW 32 8 (by native_decide) _ c0 p0
      · exact copyW 40 16 (by native_decide) _ c1 p1
      · exact copyW 48 24 (by native_decide) _ c2 p2
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        exact Bus.wordAt_keep hm' (r := 0) rfl (by have := List.mem_range.mp hj; omega)
          (hz j (List.mem_range.mp hj)) (hpt _ (List.mem_map.mpr ⟨j, hj, rfl⟩))
    · refine Bus.FrameWords.block hpt hm' fun p hp ↦ ?_
      obtain ⟨j, hj, e⟩ := ptWords_off _ p hp
      exact ⟨by omega, by rw [e]; exact ok_b7.2 j hj⟩
  have rptr (r : XReg) (o : Nat) (hr : (Bus.after (interpBlock second) pubS).reg r = some (.ptr 0 o)) :
      (st.data.regs.getXReg r).toBitVec = base m0 896 + BitVec.ofNat 64 o := by
    rw [hm'.regs r _ hr, eval_ptr0]; rfl
  have rlit (r : XReg) (u : Nat) (hu : u < 2 ^ 64)
      (hr : (Bus.after (interpBlock second) pubS).reg r = some (.lit u)) :
      (st.data.regs.getXReg r).toNat = u := by
    rw [← UInt64.toNat_toBitVec, Bus.Gkr.reg_lit hm' hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]
  refine mle_call hmle hS1 hf hpc (rptr .X0 776 (hregs (.X0, .ptr 0 776) (by simp)))
    (rlit .X1 2 (by native_decide) (hregs (.X1, .lit 2) (by simp)))
    (rptr .X2 800 (hregs (.X2, .ptr 0 800) (by simp)))
    (rlit .X3 2 (by native_decide) (hregs (.X3, .lit 2) (by simp)))
    (rptr .X4 8 (hregs (.X4, .ptr 0 8) (by simp)))
    (rlit .X5 1 (by native_decide) (hregs (.X5, .lit 1) (by simp))) hxy hch'
    fun m' hf' he hcs hs ↦ ?_
  have hry : ∀ j < 24, ¬InRange (base m0 896 + 776#64) 24 (base m0 896 + BitVec.ofNat 64 (8 + j)) :=
    fun j hj ↦ Bus.Gkr.not_loc (le_trans le_N hS.2.1) (by native_decide) (by omega) (.inl (by omega))
  have hpt'' : Bus.FrameWords m'.dmem (base m0 896) (ptWords s.sponge.squeeze.1) := by
    intro p hp
    obtain ⟨j, hj, ej⟩ := ptWords_off _ p hp
    refine Bus.Gkr.keep_frame hf.sp (le_trans le_mle hS.2.1) hs
      (by rw [NativeRustcVm.length_wordBytes]; omega) (fun i hi ↦ ?_) (hpt' p hp)
    rw [NativeRustcVm.length_wordBytes] at hi
    exact Bus.Gkr.not_loc (le_trans le_N hS.2.1) (by native_decide) (by omega) (.inl (by omega))
  refine cont m' ⟨Fr.rebase (m0 := reb m0 m.dmem) hf', ⟨?_, ?_, ?_⟩, ?_, ?_,
    fun p h ↦ hf'.kept p (hi.kept p h), extend_same hi.same
      (NativeRustcVm.SameOutside.mono hf'.same fun _ h ↦ h.elim Or.inl False.elim)⟩
    (Bus.Gkr.keep_frame hf.sp (le_trans le_mle hS.2.1) hs (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (by rw [NativeRustcVm.length_ewBytes]; exact hry) hch') hpt'' he
  · rw [hcs .X19 rfl, Bus.Gkr.reg_of hm' (hregs (.X19, .reg .X19) (by simp)), hi.args.x19]
  · rw [hcs .X20 rfl, Bus.Gkr.reg_of hm' (hregs (.X20, .reg .X20) (by simp)), hi.args.x20]
  · apply UInt64.toBitVec_inj.mp
    rw [hcs .X21 rfl, hm'.regs .X21 _ (hregs (.X21, .ptr 1 0) (by simp))]; simp [Sym.eval]
  · exact NativeRustcVm.Tables.ClaimsWAt.of_same hi.claims (same_fr hf' hS1 hco.2.1 hco.2.2.2.2.1)
  · exact tstate_fr hf' hS1 htok (fun _ h ↦ h.elim) hi.ts

end

end NativeRustcVmArm.Tables.PublicInputPhase
