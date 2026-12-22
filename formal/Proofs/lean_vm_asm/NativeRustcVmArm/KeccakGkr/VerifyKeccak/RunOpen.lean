module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.RunLayers.Copies
public import Bridge.NativeRustcVmArm.Code.Vm.KeccakOpen.Names
public import NativeRustcVm.Tables.Same
public import NativeRustcVmArm.Bus.Common
public import NativeRustcVm.Arrays.ReadLemmas

/-! The final `keccak_open` call and jump to `verify_keccak`'s epilogue. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
open NativeRustcVm (Region InAny)
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.KeccakGkr (WeightsAt KeccakOutAt claimBytes weightsOff
  weightsBytes scratchBytes outBytes eqOff rowsOff wordWeightsOff)
open LeanVM.Protocol.Verifier (keccakOutputWords keccakInputWords)

private abbrev scr (m0 : MachineData) : Region := ⟨scA m0, scratchBytes⟩
private abbrev frm (m0 : MachineData) : Region := ⟨base m0 3648, 3648⟩
private abbrev tRegion (m0 : MachineData) : Region := ⟨tA m0, tstateBytes⟩
private abbrev oRegion (m0 : MachineData) : Region := ⟨outA m0, outBytes⟩
private abbrev subR (r : Region) (o n : Nat) : Region := ⟨off r.addr o, n⟩
private abbrev wordInputOff : Nat := wordWeightsOff + 24 * keccakOutputWords
private abbrev wordInputLen : Nat := 24 * keccakInputWords

private abbrev openW (m0 : MachineData) : List Region :=
  [tRegion m0, oRegion m0] ++ openScratchWrites (scA m0)

private abbrev frameReads (m0 : MachineData) : List Region :=
  [⟨loc m0 104, claimBytes⟩, ⟨loc m0 1248, claimBytes⟩,
    ⟨loc m0 3544, 24⟩, ⟨loc m0 56, 24⟩, ⟨base m0 3648, 8⟩]

private abbrev openR [Labels] (a : Region) (inst : Array EW) (m0 : MachineData) : List Region :=
  [a, ewsRegion (instA m0) inst.size, ⟨loc m0 104, claimBytes⟩, ⟨loc m0 1248, claimBytes⟩,
    ⟨scA m0, weightsBytes⟩, subR (scr m0) weightsOff weightsBytes,
    subR (scr m0) wordInputOff wordInputLen, rcRegion, inputWindowsRegion,
    ⟨loc m0 3544, 24⟩, ⟨loc m0 56, 24⟩, ⟨base m0 3648, 8⟩]

private def Within (r s : Region) : Prop :=
  s.addr.toNat ≤ r.addr.toNat ∧ r.addr.toNat + r.size ≤ s.addr.toNat + s.size

private theorem Within.refl (r : Region) : Within r r := ⟨le_rfl, le_rfl⟩

private theorem subWithin {a : BitVec 64} {N o n : Nat} (hw : NativeRustcVm.NoWrap a N)
    (ho : o < N) (hn : o + n ≤ N) : Within ⟨off a o, n⟩ ⟨a, N⟩ := by
  have h := NativeRustcVm.toNat_add_ofNat (a := a) (i := o) (by
    unfold NativeRustcVm.NoWrap at hw
    omega)
  change a.toNat ≤ (off a o).toNat ∧ (off a o).toNat + n ≤ a.toNat + N
  rw [h]
  omega

private theorem apartWithin {r s r' s' : Region} (h : Apart r.addr r.size s.addr s.size)
    (hr : Within r' r) (hs : Within s' s) : Apart r'.addr r'.size s'.addr s'.size :=
  NativeRustcVm.Apart.mono h hr.1 hr.2 hs.1 hs.2

private theorem openWriteCover {m0 : MachineData} (hn : NativeRustcVm.NoWrap (scA m0) scratchBytes)
    {w : Region} (hw : w ∈ openW m0) : ∃ r ∈ outputs m0, Within w r := by
  simp only [List.cons_append, List.nil_append, openScratchWrites, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨tRegion m0, by simp [outputs], Within.refl _⟩
  · exact ⟨oRegion m0, by simp [outputs], Within.refl _⟩
  · exact ⟨scr m0, by simp [outputs], subWithin hn (by native_decide) (by native_decide)⟩
  · exact ⟨scr m0, by simp [outputs], subWithin hn (by native_decide) (by native_decide)⟩

private theorem openWriteDisjoint [Labels] {a : Region} {inst values : Array EW} {m0 : MachineData}
    (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0))
    (hsn : NativeRustcVm.NoWrap (scA m0) scratchBytes) : NativeRustcVm.Disjoint (openW m0) := by
  have tO : Apart (tA m0) tstateBytes (outA m0) outBytes :=
    KeccakGkr.Areas.apart_ws ha (i := 0) (j := 2) (by simp [outputs]) (by simp [outputs]) (by native_decide)
  have tS : Apart (tA m0) tstateBytes (scA m0) scratchBytes :=
    KeccakGkr.Areas.apart_ws ha (i := 0) (j := 1) (by simp [outputs]) (by simp [outputs]) (by native_decide)
  have oS : Apart (outA m0) outBytes (scA m0) scratchBytes :=
    KeccakGkr.Areas.apart_ws ha (i := 2) (j := 1) (by simp [outputs]) (by simp [outputs]) (by native_decide)
  have cut {b : BitVec 64} {k o n : Nat} (h : Apart b k (scA m0) scratchBytes)
      (hp : o < scratchBytes) (hn : o + n ≤ scratchBytes) : Apart b k (off (scA m0) o) n :=
    let hw := subWithin hsn (n := n) hp hn
    NativeRustcVm.Apart.mono_right h hw.1 hw.2
  simp only [List.cons_append, List.nil_append, openScratchWrites,
    NativeRustcVm.disjoint_cons_iff, NativeRustcVm.disjoint_nil, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, and_true]
  exact ⟨⟨tO, cut tS (o := eqOff) (n := 1536) (by native_decide) (by native_decide),
      cut tS (o := rowsOff) (n := 3072) (by native_decide) (by native_decide)⟩,
    ⟨cut oS (o := eqOff) (n := 1536) (by native_decide) (by native_decide),
      cut oS (o := rowsOff) (n := 3072) (by native_decide) (by native_decide)⟩,
    NativeRustcVm.apart_of_le (o := eqOff) (n := 1536) (o' := rowsOff) (n' := 3072) hsn
      (by native_decide) (by native_decide) (by native_decide)⟩

private theorem openAreas [Labels] {a : Region} {s : TState} {inst values : Array EW}
    {m0 m : MachineData} (hpre : VerifyKeccakPre a s inst values m0) (hf : Body m0 m) :
    Areas m keccakOpenStack (openW m0) (openR a inst m0) := by
  have hs : StackOk m0 verifyKeccakStack := hpre.1
  have ha := mainAreas hpre
  have hn := hs.2.1
  have hOpen : 3648 + keccakOpenStack ≤ verifyKeccakStack := by native_decide
  have hsok : (scr m0).Ok m0.dmem := KeccakGkr.Areas.ok ha (.inl (by simp [outputs]))
  have hsn := hsok.2
  have hfrn : NativeRustcVm.NoWrap (base m0 3648) 3648 := base_noWrap (by omega)
  have hframe : (frm m0).Ok m0.dmem := ⟨frame_mapped hs frame_le, hfrn⟩
  have callee {r : Region} (h : Apart (stackBelow m0 verifyKeccakStack) verifyKeccakStack r.addr r.size) :
      Apart (stackBelow m keccakOpenStack) keccakOpenStack r.addr r.size :=
    (hf.apart hn h.symm hOpen).symm
  have callee_frame : Apart (stackBelow m keccakOpenStack) keccakOpenStack (frm m0).addr (frm m0).size := by
    simpa only [loc, NativeRustcVm.addr_add_zero] using
      stack_apart_loc (o := 0) (k := 3648) hs hf hOpen (by native_decide)
  have scratchApart {o n o' n' : Nat} (h0 : o + n ≤ scratchBytes) (h1 : o' + n' ≤ scratchBytes)
      (hd : o + n ≤ o' ∨ o' + n' ≤ o) :
      Apart (off (scA m0) o) n (off (scA m0) o') n' :=
    NativeRustcVm.apart_of_le hsn h0 h1 hd
  have tS : Apart (tA m0) tstateBytes (scA m0) scratchBytes :=
    KeccakGkr.Areas.apart_ws ha (i := 0) (j := 1) (by simp [outputs]) (by simp [outputs]) (by native_decide)
  have oS : Apart (outA m0) outBytes (scA m0) scratchBytes :=
    KeccakGkr.Areas.apart_ws ha (i := 2) (j := 1) (by simp [outputs]) (by simp [outputs]) (by native_decide)
  have subOk {a : BitVec 64} {N o n : Nat} (h : (⟨a, N⟩ : Region).Ok m0.dmem) (hn' : o + n ≤ N) :
      (⟨off a o, n⟩ : Region).Ok m0.dmem := sub_ok h hn'
  have scratchR {r : Region} (hr : r = ⟨scA m0, weightsBytes⟩ ∨
      r = subR (scr m0) weightsOff weightsBytes ∨ r = subR (scr m0) wordInputOff wordInputLen) :
      r.Ok m0.dmem ∧ Within r (scr m0) := by
    rcases hr with rfl | rfl | rfl
    · have h0 : subR (scr m0) 0 weightsBytes = (⟨scA m0, weightsBytes⟩ : Region) := by
        simp [NativeRustcVm.Transcript.off]
      rw [← h0]
      exact ⟨subOk hsok (by native_decide), subWithin hsn (by native_decide) (by native_decide)⟩
    · exact ⟨subOk hsok (by native_decide), subWithin hsn (by native_decide) (by native_decide)⟩
    · exact ⟨subOk hsok (by native_decide), subWithin hsn (by native_decide) (by native_decide)⟩
  have frameR {r : Region} (hr : r ∈ frameReads m0) : r.Ok m0.dmem ∧ Within r (frm m0) := by
    simp only [frameReads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨subOk hframe (by native_decide), subWithin hfrn (by native_decide) (by native_decide)⟩
    · exact ⟨subOk hframe (by native_decide), subWithin hfrn (by native_decide) (by native_decide)⟩
    · exact ⟨subOk hframe (by native_decide), subWithin hfrn (by native_decide) (by native_decide)⟩
    · exact ⟨subOk hframe (by native_decide), subWithin hfrn (by native_decide) (by native_decide)⟩
    · have hlen : 8 ≤ 3648 := by native_decide
      exact ⟨⟨hframe.1.mono hlen, hframe.2.mono hlen⟩, le_rfl, Nat.add_le_add_left hlen _⟩
  have readClass {r : Region} (hr : r ∈ openR a inst m0) :
      r ∈ inputs a inst values m0 ∨ r ∈ frameReads m0 ∨
      (r = ⟨scA m0, weightsBytes⟩ ∨ r = subR (scr m0) weightsOff weightsBytes ∨
        r = subR (scr m0) wordInputOff wordInputLen) := by
    simp only [openR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [inputs, frameReads]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have ok : r.Ok m0.dmem := by
      rcases List.mem_append.mp hr with hw | hr
      · simp only [List.cons_append, List.nil_append, openScratchWrites, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact KeccakGkr.Areas.ok ha (.inl (by simp [outputs]))
        · exact KeccakGkr.Areas.ok ha (.inl (by simp [outputs]))
        · exact subOk hsok (by native_decide)
        · exact subOk hsok (by native_decide)
      · rcases readClass hr with hr | hr | hr
        · exact KeccakGkr.Areas.ok ha (.inr hr)
        · exact (frameR hr).1
        · exact (scratchR hr).1
    exact ⟨fun i hi ↦ hf.kept _ (ok.1 i hi), ok.2⟩
  · rw [NativeRustcVm.disjoint_cons_iff]
    refine ⟨fun w hw ↦ ?_, ?_⟩
    · obtain ⟨r, hr, hwr⟩ := openWriteCover hsn hw
      exact apartWithin (callee (KeccakGkr.Areas.apart_stack ha hr).symm) (Within.refl _) hwr
    · exact openWriteDisjoint ha hsn
  · intro w hw r hr
    rcases readClass hr with hr | hr | hr
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact callee (KeccakGkr.Areas.stack_rs ha hr)
      · obtain ⟨x, hx, hw⟩ := openWriteCover hsn hw
        exact apartWithin (KeccakGkr.Areas.apart_rs ha hx hr) hw (Within.refl _)
    · have hrf := (frameR hr).2
      rcases List.mem_cons.mp hw with rfl | hw
      · exact apartWithin callee_frame (Within.refl _) hrf
      · obtain ⟨x, hx, hw⟩ := openWriteCover hsn hw
        exact apartWithin (apart_frame hn frame_le (KeccakGkr.Areas.apart_stack ha hx)) hw hrf
    · have hrs := (scratchR hr).2
      rcases List.mem_cons.mp hw with rfl | hw
      · exact apartWithin (callee (KeccakGkr.Areas.apart_stack ha
          (w := scr m0) (by simp [outputs])).symm) (Within.refl _) hrs
      · simp only [List.cons_append, List.nil_append, openScratchWrites, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact NativeRustcVm.Apart.mono_right tS hrs.1 hrs.2
        · exact NativeRustcVm.Apart.mono_right oS hrs.1 hrs.2
        · rcases hr with rfl | rfl | rfl
          · have h := scratchApart (o := eqOff) (n := 24 * 64) (o' := 0) (n' := weightsBytes)
              (by native_decide) (by native_decide) (by native_decide)
            simpa only [off_zero, ewsRegion] using h
          · exact scratchApart (n := 1536) (n' := weightsBytes) (by native_decide) (by native_decide) (by native_decide)
          · exact scratchApart (n := 1536) (n' := wordInputLen) (by native_decide) (by native_decide) (by native_decide)
        · rcases hr with rfl | rfl | rfl
          · have h := scratchApart (o := rowsOff) (n := 24 * (2 * 64)) (o' := 0) (n' := weightsBytes)
              (by native_decide) (by native_decide) (by native_decide)
            simpa only [off_zero, ewsRegion] using h
          · exact scratchApart (n := 3072) (n' := weightsBytes) (by native_decide) (by native_decide) (by native_decide)
          · exact scratchApart (n := 3072) (n' := wordInputLen) (by native_decide) (by native_decide) (by native_decide)

private theorem weights_keep {d d' : DataMem} {p : BitVec 64} {c : KeccakClaimW}
    (h : WeightsAt d p c) (hs : NativeRustcVm.Layout.Same d d' p weightsBytes) : WeightsAt d' p c :=
  ⟨h.1, NativeRustcVm.Tables.EWsAt.of_same h.2 hs (by rw [Array.length_toList, h.1]; native_decide)⟩

public section

variable [Host] {k : Nat}

/-- Call `keccak_open` with the accumulated claims and return to the shared epilogue. -/
theorem runOpen (hp : Placed code k)
    {a : Region} {s : TState} {inst values : Array EW} {m0 m : MachineData}
    (hpre : VerifyKeccakPre a s inst values m0)
    (hko : ∀ a s inst first claim weights, Spec (Labels.label NativeRustcVmArm.Vm.KeccakOpen.entryLabel)
      (KeccakOpenPre a s inst first claim weights) (KeccakOpenPost a s inst first claim weights))
    {s' : TState} {first claim : KeccakClaimW} {iw : Array EW} {committed input : EW}
    (hl : AfterLayers a inst m0 m s' first claim iw input committed)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' →
      m'.regs.X0 = okWord ((keccakOpen inst.size inst first claim committed (iw, input)).run s').isSome →
      (∀ pt sl s'', (keccakOpen inst.size inst first claim committed (iw, input)).run s' =
        some ((pt, sl), s'') → TStateAt m'.dmem (tA m0) a s'' ∧ KeccakOutAt m'.dmem (outA m0) pt sl) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b43Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b39Offset)⟩ := by
  have hs : StackOk m0 verifyKeccakStack := hpre.1
  have ha := mainAreas hpre
  have hN := hs.2.1
  have hOpen : 3648 + keccakOpenStack ≤ verifyKeccakStack := by native_decide
  have hfn : NativeRustcVm.NoWrap (base m0 3648) 3648 := base_noWrap (frame_le.trans hN)
  have hAn : NativeRustcVm.NoWrap (base m0 3648) 8 := hfn.mono (by native_decide)
  have hwf := body_wf hs hl.body
  refine exec_then (b39_in_code.trans hp.1 (by simp [b39])) e39 hwf (body_match hs hl.body)
    fun st hm hpc ↦ ?_
  have hf' : Body m0 st.data :=
    body_step hs hl.body hwf hm rfl (by native_decide) (keeps_frame (S := bodyS) (by native_decide))
  have x0 : st.data.regs.X0.toBitVec = tA m0 :=
    congrArg UInt64.toBitVec ((Bus.Gkr.reg_of (r := .X0) (r' := .X20) hm rfl).trans hl.regs.x20)
  have x1 : st.data.regs.X1.toBitVec = instA m0 :=
    congrArg UInt64.toBitVec ((Bus.Gkr.reg_of (r := .X1) (r' := .X22) hm rfl).trans hl.regs.x22)
  have x2 : st.data.regs.X2.toNat = inst.size := by
    obtain ⟨-, -, -, -, -, -, -, -, hsz, -⟩ := hpre
    exact (congrArg UInt64.toNat ((Bus.Gkr.reg_of (r := .X2) (r' := .X21) hm rfl).trans hl.regs.x21)).trans hsz.symm
  have x3 : st.data.regs.X3.toBitVec = loc m0 104 := match_loc (r := .X3) (o := 104) hm rfl
  have x4 : st.data.regs.X4.toBitVec = loc m0 1248 := match_loc (r := .X4) (o := 1248) hm rfl
  have x5 : st.data.regs.X5.toBitVec = loc m0 3544 := match_loc (r := .X5) (o := 3544) hm rfl
  have x6 : st.data.regs.X6.toBitVec = loc m0 56 := match_loc (r := .X6) (o := 56) hm rfl
  have osc : openScratch st.data = scA m0 :=
    congrArg UInt64.toBitVec ((Bus.Gkr.reg_of (r := .X7) (r' := .X19) hm rfl).trans hl.regs.x19)
  have oo : openOut st.data = outA m0 := by
    have h := Sumcheck.Match.wordAt_write hm (r := 0) (o := 0) (v := .reg .X25) rfl
      (by native_decide) (by native_decide)
    have hw : NativeRustcVm.WordAt st.data.dmem (base m0 3648) m0.regs.X7 := by
      have h25 : m.regs.getXReg .X25 = m0.regs.X7 := hl.regs.x25
      simpa only [NativeRustcVm.addr_add_zero, Sym.eval, Env.ofMachine_regs, h25,
        UInt64.ofBitVec_toBitVec] using h
    unfold openOut
    rw [hf'.sp, NativeRustcVm.wordOf_of_wordAt hw]
    rfl
  have hsame : SameOutside m.dmem st.data.dmem (InRange (base m0 3648) 8) :=
    NativeRustcVm.SameOutside.mono (hm.sameOutside hwf) fun _ hq ↦
      KeccakGkr.Written.inRange_le (r := 0) rfl (hwf.noWrap 0 _ _ rfl) (by native_decide) (by native_decide) hq
  have outside {r : Region} (hw : r ∈ outputs m0 ∨ r ∈ inputs a inst values m0) :
      Apart r.addr r.size (base m0 3648) 8 := by
    have hr : Apart r.addr r.size (stackBelow m0 verifyKeccakStack) verifyKeccakStack :=
      hw.elim (KeccakGkr.Areas.apart_stack ha) fun h ↦ (KeccakGkr.Areas.stack_rs ha h).symm
    exact NativeRustcVm.Apart.mono_right (apart_frame hN frame_le hr) le_rfl (by omega)
  have unchanged {r : Region} (hnw : NativeRustcVm.NoWrap r.addr r.size)
      (hap : Apart r.addr r.size (base m0 3648) 8) :
      NativeRustcVm.Layout.Same m.dmem st.data.dmem r.addr r.size :=
    NativeRustcVm.Layout.Same.of_sameOutside hsame fun j hj hq ↦
      NativeRustcVm.Apart.not_inRange hap hnw hAn
        (NativeRustcVm.inRange_add hj (by unfold NativeRustcVm.NoWrap at hnw; omega)) hq
  have keepOut {r : Region} (hr : r ∈ outputs m0) :
      NativeRustcVm.Layout.Same m.dmem st.data.dmem r.addr r.size :=
    unchanged (KeccakGkr.Areas.ok ha (.inl hr)).2 (outside (.inl hr))
  have keepLocal {o n : Nat} (hlen : o + n ≤ 3648) (hlo : 8 ≤ o) :
      NativeRustcVm.Layout.Same m.dmem st.data.dmem (loc m0 o) n := by
    have hr : Apart (loc m0 o) n (base m0 3648) 8 := by
      change Apart (base m0 3648 + BitVec.ofNat 64 o) n (base m0 3648) 8
      have h := NativeRustcVm.apart_of_le (o' := 0) (n' := 8) hfn hlen (by native_decide) (.inr hlo)
      rw [NativeRustcVm.addr_add_zero] at h
      exact h
    exact unchanged (r := ⟨loc m0 o, n⟩) (NativeRustcVm.NoWrap.sub hfn hlen) hr
  have committed' : openCommitted st.data = committed := by
    unfold openCommitted
    rw [x5]
    exact NativeRustcVm.ewOf_of_ewAt
      (NativeRustcVm.Layout.EWAt.of_same hl.committedAt (keepLocal (by native_decide) (by native_decide)) le_rfl)
  have input' : openInputValue st.data = input := by
    unfold openInputValue
    rw [x6]
    exact NativeRustcVm.ewOf_of_ewAt
      (NativeRustcVm.Layout.EWAt.of_same hl.inputAt (keepLocal (by native_decide) (by native_decide)) le_rfl)
  have keptRead {r : Region} {bs : List UInt8} (hr : r ∈ inputs a inst values m0)
      (hl : bs.length ≤ r.size) (hd : NativeRustcVm.BytesAt m0.dmem r.addr bs) :
      NativeRustcVm.BytesAt st.data.dmem r.addr bs :=
    NativeRustcVm.Layout.BytesAt.of_same hd (body_read hs ha hf' hr) hl
  have hts' : TStateAt st.data.dmem (tA m0) a s' := by
    have ht : tRegion m0 ∈ outputs m0 := by simp [outputs]
    have hap : a ∈ inputs a inst values m0 := by simp [inputs]
    refine hl.ts.frame (hm.kept hwf) (fun q hq ↦ ⟨?_, ?_⟩) hsame
    · exact NativeRustcVm.Apart.not_inRange (outside (.inl ht)).symm hAn
        (KeccakGkr.Areas.ok ha (.inl ht)).2 hq
    · exact NativeRustcVm.Apart.not_inRange (outside (.inr hap)).symm hAn
        (KeccakGkr.Areas.ok ha (.inr hap)).2 hq
  have scm : NativeRustcVm.Layout.Same m.dmem st.data.dmem (scA m0) scratchBytes :=
    keepOut (r := scr m0) (by simp [outputs])
  have hin := hpre
  obtain ⟨-, hrc, -, -, -, -, hii, -, _, _, hmin, hmax, hi, -⟩ := hin
  have hpre' : KeccakOpenPre a s' inst first claim iw st.data := by
    unfold KeccakOpenPre
    simp only [x0, x1, x2, x3, x4, x5, x6, osc, oo, hf'.sp]
    refine ⟨body_stack hs hf' hOpen, ?_, ?_, hts', trivial, hmin, hmax, ?_,
      claim_same hl.firstAt (keepLocal (by native_decide) (by native_decide)),
      claim_same hl.claimAt (keepLocal (by native_decide) (by native_decide)), hl.muSize, hl.firstSize, hl.claimSize,
      weights_keep hl.firstWeights (by
        simpa only [NativeRustcVm.addr_add_zero] using scm.sub (o := 0) (k := weightsBytes) (by native_decide)),
      weights_keep hl.claimWeights (scm.sub (o := weightsOff) (k := weightsBytes) (by native_decide)),
      hl.inputSize, ?_, openAreas hpre hf'⟩
    · refine ⟨keptRead (r := rcRegion) (by simp [inputs]) ?_ hrc.1,
        hrc.2.1, hf'.apart hN hrc.2.2 hOpen⟩
      change _ ≤ 192
      native_decide
    · exact keptRead (r := inputWindowsRegion) (bs := NativeRustcVm.Data.Item.bytes .keccakInputWindows)
        (by simp [inputs]) le_rfl hii
    · exact keptRead (r := ewsRegion (instA m0) inst.size) (by simp [inputs])
        (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; rfl) hi
    · exact NativeRustcVm.Tables.EWsAt.of_same hl.inputsAt (scm.sub (o := wordInputOff) (k := wordInputLen) (by native_decide))
        (by rw [Array.length_toList, hl.inputSize])
  have hpc' : st.pc = Labels.label NativeRustcVmArm.Vm.KeccakOpen.entryLabel ∧
      retOf st.data = Host.addrOf (k + b40Offset) := by
    have hnext : k + b39Offset + b39.length = k + b40Offset := by rw [Nat.add_assoc, b39_next]
    simpa only [PcOk, hnext] using hpc
  refine Fr.leafAt hf' hN (N' := keccakOpenStack) hOpen keep_cs slots_fit
    (fun _ hq ↦ body_outside hs ha hq) (hko a s' inst first claim iw) hpc' hpre'
    (fun m' hq ↦ ?_) fun m' hf'' hq _ ↦ ?_
  · refine ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 (fun q hw ↦ ?_), hq.2.2.2⟩
    have hwr : InAny (stackRegion st.data keccakOpenStack :: openW m0) q := by
      simpa only [x0, oo, osc] using hw
    rcases NativeRustcVm.inAny_cons_iff.mp hwr with hw | hw
    · exact .inl hw
    · obtain ⟨w, hw, hp⟩ := hw
      have hsc := (KeccakGkr.Areas.ok ha (r := scr m0) (.inl (by simp [outputs]))).2
      obtain ⟨r, hr, hw'⟩ := openWriteCover hsc hw
      have hwok := (KeccakGkr.Areas.ok (openAreas hpre hf') (.inl hw)).2
      have hrok := (KeccakGkr.Areas.ok ha (.inl hr)).2
      refine .inr ⟨r, hr, (NativeRustcVm.inRange_iff hrok).mpr ?_⟩
      have hb := (NativeRustcVm.inRange_iff hwok).mp hp
      rcases hw' with ⟨hlo, hhi⟩
      exact ⟨by omega, by omega⟩
  · obtain ⟨hr, hres, -, -⟩ := hq
    simp only [committed', input'] at hr
    simp only [x0, oo, committed', input'] at hres
    refine exec_then (b40_in_code.trans hp.1 (by simp [b40])) e40 (Env.wf_nil _)
      (body_regs_match m') fun next hm' hpc45 ↦ ?_
    have hd := hm'.dmem_eq (Env.wf_nil _) rfl
    have hx : next.data.regs.X0 = m'.regs.X0 := UInt64.toBitVec_inj.mp (hm'.regs .X0 _ rfl)
    have hn' := hf''.ofBlock (body_regs_match m') hm' (Env.wf_nil _) rfl rfl rfl (by
      intro r hr
      simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨_, rfl, rfl⟩)
    simp only [PcOk] at hpc45
    rw [hp.label label_20_at] at hpc45
    obtain ⟨d, pc⟩ := next
    have hpc' : pc = Host.addrOf (k + b43Offset) := hpc45
    subst pc
    exact cont d hn' (hx.trans hr) (by rw [hd]; exact hres)

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak

