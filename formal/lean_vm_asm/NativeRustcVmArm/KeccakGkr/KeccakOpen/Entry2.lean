module

public import NativeRustcVmArm.Code.Vm.SumcheckOfSumcheckPlain.Names
public import NativeRustcVmArm.Code.Vm.TStateReadScalars.Names
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Entry1
public import NativeRustcVmArm.Transcript.Glue
public import NativeRustcVm.Top.Phases
public import NativeRustcVm.Sumcheck.RoundPoly

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region InAny)
open NativeRustcVm.Transcript (OptEWAt TStateAt tstateBytes)
open NativeRustcVm.KeccakGkr (off outBytes outPointCap slicesOff)
open LeanVM.Protocol.Verifier

@[expose] public section

abbrev pointA (m : MachineData) := off (oA m) 8
abbrev sliceA (m : MachineData) := off (oA m) slicesOff
abbrev coords (m : MachineData) := m.regs.X2.toNat + qkeccakSlotBits
abbrev sumRun (inst : Array EW) (m : MachineData) (claim : KeccakClaimW) (t : TState) (gamma : EW) :=
  (sumcheckPlain (startClaim gamma claim m) 3 (inst.size + qkeccakSlotBits)).run t

/-- The state after `sumcheck_plain`, at `b7`. -/
structure SumAt (a : Region) (m0 : MachineData) (gamma : EW)
    (r : Option ((Array EW × EW) × TState)) (st : MachineData) : Prop where
  body : Body m0 st
  words : BatchWords m0 gamma st
  len : NativeRustcVm.WordAt st.dmem (oA m0) (coords m0).toUInt64
  result : SumcheckOut st.dmem (tA m0) a (loc m0 152) (pointA m0) r
  x19 : st.regs.X19 = m0.regs.X2
  x22 : st.regs.X22.toBitVec = oA m0
  x24 : st.regs.X24.toBitVec = pointA m0
  x25 : st.regs.X25 = m0.regs.X0

end

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData}

private theorem coordsBound (h : KeccakOpenPre a s inst first claim iw m0) :
    inst.size = m0.regs.X2.toNat ∧ coords m0 ≤ outPointCap := by
  obtain ⟨_, _, _, _, hn, _, hlen, _⟩ := h
  exact ⟨hn, by unfold outPointCap coords; have : qkeccakSlotBits = 6 := rfl; omega⟩

private theorem subOut (h : KeccakOpenPre a s inst first claim iw m0) {o n : Nat}
    (hon : o + n ≤ outBytes) (hn : 0 < n) :
    OutOk m0 (tA m0) a (off (oA m0) o) n keccakOpenStack := by
  have ha := pre_areas h
  have ho : Region.Ok m0.dmem ⟨oA m0, outBytes⟩ := Areas.ok ha (.inl mem_out)
  have hap : Apart (oA m0) outBytes (tA m0) tstateBytes :=
    Areas.apart_ws ha (i := 1) (j := 0) (by simp [wsOf, openScratchWrites])
      (by simp [wsOf, openScratchWrites]) (by decide)
  have hsub := sub_ok ho hon
  have hmono {p : BitVec 64} {N : Nat} (hA : Apart (oA m0) outBytes p N) :
      Apart (off (oA m0) o) n p N := by
    have hwn : (oA m0).toNat + outBytes ≤ 2 ^ 64 := ho.2
    have hoff : (off (oA m0) o).toNat = (oA m0).toNat + o := NativeRustcVm.toNat_add_ofNat (by omega)
    unfold Apart at hA ⊢
    rw [hoff]
    omega
  refine ⟨?_, ?_, hmono hap, ?_, ?_, ?_⟩
  · exact hsub.1
  · exact hsub.2
  · have hm : a ∈ rsOf a inst.size m0 := List.mem_cons_self
    have hap : Apart (oA m0) outBytes a.addr a.size :=
      Areas.apart_rs ha (w := ⟨oA m0, outBytes⟩) (r := a) mem_out hm
    exact hmono hap
  · have hap : Apart (oA m0) outBytes (stackBelow m0 keccakOpenStack) keccakOpenStack :=
      Areas.apart_stack ha (w := ⟨oA m0, outBytes⟩) mem_out
    exact hmono hap
  · have hr : rcRegion ∈ rsOf a inst.size m0 := mem_rc
    exact hmono (Areas.apart_rs ha (w := ⟨oA m0, outBytes⟩) (r := rcRegion) mem_out hr)

private theorem keepOutput {d d' : DataMem} {o n : Nat} {bs : List UInt8}
    (h : KeccakOpenPre a s inst first claim iw m0) (hw : NativeRustcVm.BytesAt d (off (oA m0) o) bs)
    (hn : o + bs.length ≤ n) (hn' : n ≤ outBytes) {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hR : ∀ q, R q → ¬ InRange (oA m0) n q) :
    NativeRustcVm.BytesAt d' (off (oA m0) o) bs := by
  have hwn : (oA m0).toNat + outBytes ≤ 2 ^ 64 := (Areas.ok (pre_areas h) (.inl mem_out)).2
  refine NativeRustcVm.BytesAt.of_sameOutside hw hs fun i hi hq ↦ hR _ hq ?_
  change InRange (oA m0) n (oA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  rw [NativeRustcVm.addr_add_add]
  exact NativeRustcVm.inRange_add (by omega) (by omega)

private theorem out_not_stack (h : KeccakOpenPre a s inst first claim iw m0)
    {q : BitVec 64} (ho : InRange (oA m0) outBytes q) :
    ¬ InRange (stackBelow m0 keccakOpenStack) keccakOpenStack q :=
  NativeRustcVm.Apart.not_inRange (Areas.apart_stack (pre_areas h) mem_out)
    (Areas.ok (pre_areas h) (.inl mem_out)).2 (noWrap_stackBelow h.1) ho

/-- Write the point length and run the plain sumcheck. -/
theorem sum_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s) (SumcheckPlainPost a s))
    {st : MachineState} {t : TState} {gamma : EW}
    (hpc : st.pc = Host.addrOf (k + b6Offset)) (B : BatchAt a m0 t gamma claim st.data) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = Host.addrOf (k + b7Offset) ∧
      SumAt a m0 gamma (sumRun inst m0 claim t gamma) z.data) st := by
  have hc := ctx h
  have hA := pre_areas h
  have ho := Areas.ok hA (.inl (mem_out (m0 := m0)))
  have hws := wsOff_of_areas hA h.1
  have hn := coordsBound h
  have ht := (subOut h (o := 0) (n := 8) (by decide) (by decide))
  have h8 : off (oA m0) 0 = oA m0 := NativeRustcVm.addr_add_zero _
  rw [h8] at ht
  have hwf := wf_frame_extra h B.body ⟨ht.1, ht.2.1⟩ ht.2.2.2.2.1
  have hm : Match (Env.ofMachine st.data [(fbA m0, 272), (oA m0, 8)]) outS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, trivial⟩
      (by rw [B.body.sp]; simp [Sym.eval])
      ⟨by change st.data.regs.X28.toBitVec = oA m0 + 0#64; rw [BitVec.add_zero, B.x28], trivial⟩
      trivial trivial trivial
  refine exec_at (b6_in_code.trans hp.1 (by simp [b6])) e6 hwf hpc hm fun z6 hm6 pc6 ↦ ?_
  have hout (q) (hq : Written (Env.ofMachine st.data [(fbA m0, 272), (oA m0, 8)]) (after b6 outS) q) :
      InRange (oA m0) 8 q :=
    Written.inRange_le (r := 1) rfl ht.2.1 (by decide) (by decide +kernel) hq
  have hb6 := B.body.write h.1 frame_le (fun p hp ↦ (slots_le p hp).2) hws hm hm6 hwf rfl
    all_slots (by decide) fun q hq ↦ ⟨_, mem_out, range_mono (hout q hq) (show 8 ≤ outBytes by decide)⟩
  have hs6 : SameOutside st.data.dmem z6.data.dmem (InRange (oA m0) 8) :=
    fun q hq ↦ hm6.sameOutside hwf q fun hh ↦ hq (hout q hh)
  have ts6 := B.ts.frame (hm6.kept hwf) (fun q hq ↦ ⟨
    NativeRustcVm.Apart.not_inRange ht.2.2.1 ht.2.1 B.ts.footprint.1.2 hq,
    NativeRustcVm.Apart.not_inRange ht.2.2.2.1 ht.2.1 B.ts.footprint.2.1.2 hq⟩) hs6
  have keepWord {o : Nat} {v : UInt64} (hw : NativeRustcVm.WordAt st.data.dmem (loc m0 o) v)
      (hb : o + 8 ≤ 272) : NativeRustcVm.WordAt z6.data.dmem (loc m0 o) v := by
    refine NativeRustcVm.BytesAt.of_sameOutside hw hs6 fun i hi hq ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hi
    change InRange (oA m0) 8 (fbA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) at hq
    rw [NativeRustcVm.addr_add_add] at hq
    exact slot_not h.1 frame_le hws (show o + i < 272 by omega)
      ⟨_, mem_out, range_mono hq (show 8 ≤ outBytes by decide)⟩
  have x60 : z6.data.regs.X0.toBitVec = loc m0 152 := hm6.regs .X0 (.ptr 0 152) rfl
  have x61 : z6.data.regs.X1.toBitVec = tA m0 :=
    congrArg UInt64.toBitVec ((copyReg hm6 .X1 .X25 rfl).trans B.x25)
  have x65 : z6.data.regs.X5.toBitVec = pointA m0 := hm6.regs .X5 (.ptr 1 8) rfl
  have x64 : z6.data.regs.X4.toNat = 3 := congrArg BitVec.toNat (hm6.regs .X4 (.lit 3) rfl)
  have n6 : z6.data.regs.X6 = (coords m0).toUInt64 := by
    apply UInt64.toBitVec_inj.mp
    change (z6.data.regs.getXReg .X6).toBitVec = _
    rw [hm6.regs .X6 _ rfl]
    sym_simp
    change st.data.regs.X23.toBitVec + 6#64 = _
    rw [B.x23]
    apply BitVec.eq_of_toNat_eq
    have hlt : coords m0 < 2 ^ 64 := by unfold outPointCap at hn; omega
    simp only [BitVec.toNat_add, UInt64.toNat_toBitVec, Nat.toUInt64, UInt64.toNat_ofNat']
    rfl
  have x66 : z6.data.regs.X6.toNat = coords m0 := by
    rw [n6, Nat.toUInt64, UInt64.toNat_ofNat_of_lt']
    have := hn.2
    unfold outPointCap UInt64.size at *
    omega
  have x6val : (⟨z6.data.regs.X2, z6.data.regs.X3⟩ : EW) = startClaim gamma claim m0 := by
    have hx2 := hm6.regs .X2 _ rfl
    have hx3 := hm6.regs .X3 _ rfl
    sym_simp at hx2 hx3
    have e0 := congrArg EW.c0 B.product
    have e1 := congrArg EW.c1 B.product
    change z6.data.regs.X2.toBitVec = st.data.regs.X0.toBitVec ^^^ st.data.regs.X21.toBitVec at hx2
    change z6.data.regs.X3.toBitVec = st.data.regs.X1.toBitVec ^^^ st.data.regs.X20.toBitVec at hx3
    rw [show st.data.regs.X0 = _ from e0, B.x21] at hx2
    rw [show st.data.regs.X1 = _ from e1, B.x20] at hx3
    exact ew_eq (UInt64.toBitVec_inj.mp (hx2.trans (BitVec.xor_comm _ _)))
      (UInt64.toBitVec_inj.mp (hx3.trans (BitVec.xor_comm _ _)))
  have hwlen : NativeRustcVm.WordAt z6.data.dmem (oA m0) (coords m0).toUInt64 := by
    have hw := Sumcheck.Match.wordAt_write hm6 (r := 1) (o := 0)
      (v := .bin .add .W64 (.reg .X23) (.lit 6)) rfl (by decide) (by decide +kernel)
    rw [NativeRustcVm.addr_add_zero, ← hm6.regs .X6 _ rfl, UInt64.ofBitVec_toBitVec] at hw
    change NativeRustcVm.WordAt z6.data.dmem (oA m0) z6.data.regs.X6 at hw
    rwa [n6] at hw
  have hat6 := atBody h hb6
  have hle : 272 + sumcheckPlainStack ≤ keccakOpenStack := by decide
  have hptlen : 8 + 16 * coords m0 ≤ slicesOff := by unfold slicesOff outPointCap at *; omega
  have hpt : OutOk m0 (tA m0) a (pointA m0) (16 * coords m0) keccakOpenStack :=
    subOut h (by unfold slicesOff outBytes at *; omega) (by unfold coords; have : qkeccakSlotBits = 6 := rfl; omega)
  refine call_then pc6 (hsc a t) ?_ fun z7 pc7 hpost ↦ ?_
  · unfold SumcheckPlainPre SumcheckOk
    rw [x60, x61, x64, x65, x66]
    exact ⟨hc.stackOk hat6 hle, hc.rcAt hat6 hle, ts6, hc.tstateOk hat6 hle, by decide, by decide,
      hc.outOk hat6 hle (by decide), hc.outOk_sub hat6 hle hpt,
      hc.apart_of_stack (by decide : 152 + 24 ≤ 272) hpt.2.2.2.2.1⟩
  obtain ⟨ho7, hs7, hsv7⟩ := hpost
  have rr : (sumcheckPlain ⟨z6.data.regs.X2, z6.data.regs.X3⟩ z6.data.regs.X4.toNat
      z6.data.regs.X6.toNat).run t = sumRun inst m0 claim t gamma := by
    rw [x6val, x64, x66, sumRun, hn.1]
  rw [rr, x61, x60, x65] at ho7
  rw [x60, x65, x66, x61] at hs7
  have hnPt := hpt.2.1
  have hno : (oA m0).toNat + outBytes ≤ 2 ^ 64 := ho.2
  have hpn : (pointA m0).toNat = (oA m0).toNat + 8 := NativeRustcVm.toNat_add_ofNat (by unfold outBytes at hno; omega)
  have pt_in (q) (hq : InRange (pointA m0) (16 * coords m0) q) : InRange (oA m0) outBytes q := by
    rw [Sym.inRange_iff hnPt, hpn] at hq
    exact (Sym.inRange_iff hno).mpr (by unfold outBytes slicesOff at *; omega)
  have loc_in {q : BitVec 64} (hq : InRange (loc m0 152) 24 q) : InRange (fbA m0) 176 q := by
    rw [Sym.inRange_iff (show NoWrap (loc m0 152) 24 from hc.noWrap_frame (by decide))] at hq
    exact (Sym.inRange_iff (NativeRustcVm.NoWrap.mono hc.noWrap_fr (by decide))).mpr (by
      rw [show (loc m0 152).toNat = _ from hc.frame_toNat (by decide)] at hq
      rw [hc.fr]
      omega)
  have hshape : ∀ q, InRange (loc m0 152) 24 q ∨ InRange (pointA m0) (16 * coords m0) q ∨
      InRange (tA m0) tstateBytes q ∨ InRange (stackBelow z6.data sumcheckPlainStack) sumcheckPlainStack q →
      InRange (stackBelow z6.data sumcheckPlainStack) sumcheckPlainStack q ∨ InAny (wsOf m0) q ∨
        InRange (loc m0 152) 24 q := by
    intro q hq
    rcases hq with hq | hq | hq | hq
    · exact .inr (.inr hq)
    · exact .inr (.inl ⟨_, mem_out, pt_in q hq⟩)
    · exact .inr (.inl (writes_ts hq))
    · exact .inl hq
  have hb7 := hb6.call_local (lo := 176) h.1 hle slots_le (by decide) hws hs7
    (fun q hq ↦ (hshape q hq).imp id (Or.imp id loc_in)) hsv7
  have hlen7 : NativeRustcVm.WordAt z7.data.dmem (oA m0) (coords m0).toUInt64 := by
    have hw : NativeRustcVm.WordAt z6.data.dmem (off (oA m0) 0) (coords m0).toUInt64 := by rw [h8]; exact hwlen
    have hout' : NativeRustcVm.WordAt z7.data.dmem (off (oA m0) 0) (coords m0).toUInt64 :=
      keepOutput h hw (n := 8) (by rw [NativeRustcVm.length_wordBytes]) (by decide) hs7 fun q hq hi ↦ by
        have hwo : InRange (oA m0) outBytes q := range_mono hi (by decide)
        rcases hq with hh | hh | hh | hh
        · exact out_not_stack h hwo (local_inStack h.1 frame_le (by decide) (loc_in hh))
        · rw [Sym.inRange_iff hnPt, hpn] at hh
          rw [Sym.inRange_iff (show NoWrap (oA m0) 8 from ht.2.1)] at hi
          omega
        · exact NativeRustcVm.Apart.not_inRange ht.2.2.1 ht.2.1 ts6.footprint.1.2 hi hh
        · exact out_not_stack h hwo (hb6.stack_in h.1 hle hh)
    rwa [h8] at hout'
  have keepWord7 {o : Nat} {v : UInt64} (hw : NativeRustcVm.WordAt z6.data.dmem (loc m0 o) v)
      (hh : o + 8 ≤ 152) : NativeRustcVm.WordAt z7.data.dmem (loc m0 o) v := by
    refine NativeRustcVm.BytesAt.of_sameOutside hw hs7 fun i hi hq ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hi
    rcases hshape _ hq with hk | hw | hl
    · change InRange _ _ (fbA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) at hk
      rw [NativeRustcVm.addr_add_add] at hk
      unfold stackBelow at hk
      rw [hb6.sp] at hk
      have hsm : sumcheckPlainStack < 2 ^ 63 := by decide
      exact not_inRange_below (by omega) hk
    · change InAny _ (fbA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) at hw
      rw [NativeRustcVm.addr_add_add] at hw
      exact slot_not h.1 frame_le hws (show o + i < 272 by omega) hw
    · change InRange (fbA m0 + BitVec.ofNat 64 152) 24
        (fbA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) at hl
      rw [NativeRustcVm.addr_add_add] at hl
      exact not_inRange_off (by omega) (by decide) (by omega) hl
  refine .done _ ⟨pc7.trans (by rw [Nat.add_assoc, b6_next]), hb7, ?_, hlen7, ho7, ?_, ?_, ?_, ?_⟩
  · exact ⟨keepWord7 (keepWord B.words.w112 (by decide)) (by decide),
      keepWord7 (keepWord B.words.w120 (by decide)) (by decide),
      keepWord7 (keepWord B.words.w128 (by decide)) (by decide),
      keepWord7 (keepWord B.words.w136 (by decide)) (by decide),
      keepWord7 (keepWord B.words.w144 (by decide)) (by decide)⟩
  · exact (hsv7.1 .X19 rfl).trans ((copyReg hm6 .X19 .X19 rfl).trans B.x19)
  · exact (congrArg UInt64.toBitVec ((hsv7.1 .X22 rfl).trans (copyReg hm6 .X22 .X22 rfl))).trans B.x22
  · exact (congrArg UInt64.toBitVec (hsv7.1 .X24 rfl)).trans (hm6.regs .X24 (.ptr 1 8) rfl)
  · exact (hsv7.1 .X25 rfl).trans ((copyReg hm6 .X25 .X25 rfl).trans B.x25)

/-- Read the slices after a successful sumcheck, or return failure from either transcript step. -/
theorem slices_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    {st : MachineState} {t : TState} {gamma : EW}
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (B : SumAt a m0 gamma (sumRun inst m0 claim t gamma) st.data)
    (hrun : runOpen s inst first claim iw m0 = (sumRun inst m0 claim t gamma).bind (fun r ↦
      ((readScalars 64).run r.2).bind fun sl ↦ if checkValue inst first claim iw gamma r.1.1 sl.1 == r.1.2
        then some ((r.1.1, sl.1), sl.2) else none))
    (cont : ∀ z t' p sl value, z.pc = Host.addrOf (k + b10Offset) →
      ReadAt a m0 t' p sl gamma value z.data →
      runOpen s inst first claim iw m0 =
        (if checkValue inst first claim iw gamma p sl == value then some ((p, sl), t') else none) →
      Eventually (step1 Host.exe) (OpenGoal a s inst first claim iw m0) z) :
    Eventually (step1 Host.exe) (OpenGoal a s inst first claim iw m0) st := by
  have hc := ctx h
  have hA := pre_areas h
  have hws := wsOff_of_areas hA h.1
  obtain ⟨hwf, hm⟩ := match_body h B.body
  let env := Env.ofMachine st.data [(fbA m0, 296)]
  refine exec_at (b7_in_code.trans hp.1 (by simp [b7])) e7 hwf hpc hm fun z7 hm7 pc7 ↦ ?_
  have hb7 := B.body.of_block hm hm7 hwf rfl all_slots (by decide)
  have hd7 : z7.data.dmem = st.data.dmem := hm7.dmem_eq hwf rfl
  have htag (w : UInt64) (hw : w = 0 ∨ w = 1) (hm : NativeRustcVm.WordAt st.data.dmem (loc m0 152) w) :
      SBool.eval env (.not (.bit .W32 (.load 0 152 4) 0)) = (w == 0) := by
    change (!(low .W32 (env.load 0 152 4)).getLsbD 0) = (w == 0)
    rw [Transcript.load4_of_tag hw hm]
    rcases hw with rfl | rfl <;> rfl
  cases hsum : sumRun inst m0 claim t gamma with
  | none =>
    have hw : NativeRustcVm.WordAt st.data.dmem (loc m0 152) 0 := by
      have hh := B.result.1
      rw [hsum] at hh
      exact hh
    have he := htag 0 (.inl rfl) hw
    simp only [PcOk] at pc7
    rw [he] at pc7
    exact reject hp h (pc7.trans (label_at hp b20_in_code rfl)) hb7 (by rw [hrun, hsum]; rfl)
  | some r =>
    obtain ⟨⟨p, value⟩, t'⟩ := r
    have hpt : p.size = coords m0 := by
      have hlen := (NativeRustcVm.Top.sumcheck_size (startClaim gamma claim m0) 3
        (Array.replicate (inst.size + qkeccakSlotBits) none)).gives t _ t' hsum
      simpa only [Array.size_replicate, (coordsBound h).1] using hlen
    have opt : OptEWAt st.data.dmem (loc m0 152) (some value) := by
      have hh := B.result.1
      rw [hsum] at hh
      exact hh
    have he := htag 1 (.inr rfl) opt.1
    simp only [PcOk] at pc7
    rw [he] at pc7
    have pc8 : z7.pc = Host.addrOf (k + b8Offset) := pc7.trans (by rw [Nat.add_assoc, b7_next]; rfl)
    have tv7 : TStateAt z7.data.dmem (tA m0) a t' := by rw [hd7]; exact B.result.2.2 _ _ hsum
    have hv7 : NativeRustcVm.EWAt z7.data.dmem (loc m0 160) value := by
      have hv := opt.2
      change NativeRustcVm.EWAt st.data.dmem (fbA m0 + BitVec.ofNat 64 152 + BitVec.ofNat 64 8) value at hv
      rw [NativeRustcVm.addr_add_add] at hv
      rw [hd7]
      exact hv
    have keep7 := KeccakGkr.Match.regs_keep hm hm7 [.X19, .X22, .X24, .X25] (by decide)
    obtain ⟨he7, hM7⟩ := match_body h hb7
    refine exec_at (b8_in_code.trans hp.1 (by simp [b8])) e8 he7 pc8 hM7 fun z8 hm8 pc8call ↦ ?_
    have hnf := (frame_args h).2
    have hb8 := hb7.write_local (lo := 176) h.1 frame_le slots_le (by decide) hws hM7 hm8 he7 rfl
      all_slots (by decide) fun _ hh ↦ Or.inr (Written.inRange_le (r := 0) rfl hnf (by decide) (by decide +kernel) hh)
    have hs8 := local_change hm8 he7 hnf (lo := 104) (hi := 112) (by decide) (by decide +kernel)
    have ts8 := ts_frame h (by decide : 104 + 8 ≤ 272) tv7 (hm8.kept he7) hs8
    have lx := load_ew (env := Env.ofMachine z7.data [(fbA m0, 296)]) (r := 0) (o := 160) hv7
    have w104 : NativeRustcVm.WordAt z8.data.dmem (loc m0 104) value.c0 := by
      have hw := Sumcheck.Match.wordAt_write hm8 (r := 0) (o := 104) (v := .load 0 160 8) rfl (by decide) (by decide +kernel)
      change NativeRustcVm.WordAt z8.data.dmem (loc m0 104) (UInt64.ofBitVec
        ((Env.ofMachine z7.data [(fbA m0, 296)]).load 0 160 8)) at hw
      rwa [lx.1, UInt64.ofBitVec_toBitVec] at hw
    have x820 : z8.data.regs.X20 = value.c1 := valueReg hm8 .X20 rfl lx.2
    have x822 : z8.data.regs.X22.toBitVec = oA m0 :=
      (congrArg UInt64.toBitVec ((copyReg hm8 .X22 .X22 rfl).trans (keep7 .X22 (by simp)))).trans B.x22
    have x80 : z8.data.regs.X0.toBitVec = tA m0 :=
      congrArg UInt64.toBitVec ((copyReg hm8 .X0 .X25 rfl).trans ((keep7 .X25 (by simp)).trans B.x25))
    have x81 : z8.data.regs.X1.toBitVec = sliceA m0 := by
      change (z8.data.regs.getXReg .X1).toBitVec = _
      rw [hm8.regs .X1 _ rfl]
      sym_simp
      rw [show (Env.ofMachine z7.data [(fbA m0, 296)]).regs .X22 = oA m0 from
        (congrArg UInt64.toBitVec (keep7 .X22 (by simp))).trans B.x22]
      rfl
    have x82 : z8.data.regs.X2.toNat = 64 := congrArg BitVec.toNat (hm8.regs .X2 _ rfl)
    have hmapped := subOut h (o := slicesOff) (n := 16 * 64) (by decide) (by decide)
    have hle : 272 + readScalarsStack ≤ keccakOpenStack := by decide
    have ha8 := atBody h hb8
    refine call_then pc8call (hrs a t') ?_ fun z9 pc9 hq9 ↦ ?_
    · unfold ReadScalarsPre
      rw [x80, x81, x82]
      exact ⟨hc.stackOk ha8 hle, hc.rcAt ha8 hle, ts8, hc.tstateOk ha8 hle, hc.outOk_sub ha8 hle hmapped⟩
    obtain ⟨x90, ho9, ht9, hs9, hsv9⟩ := hq9
    rw [x82] at x90
    rw [x81, x82] at ho9
    rw [x80, x82] at ht9
    rw [x81, x82, x80] at hs9
    have hout : ∀ q, InRange (sliceA m0) (16 * 64) q → InRange (oA m0) outBytes q := by
      have hf : (oA m0).toNat + outBytes ≤ 2 ^ 64 := (Areas.ok hA (.inl mem_out)).2
      have he : (sliceA m0).toNat = (oA m0).toNat + slicesOff := NativeRustcVm.toNat_add_ofNat
        (by unfold outBytes slicesOff at *; omega)
      intro q hq
      rw [Sym.inRange_iff hmapped.2.1, he] at hq
      exact (Sym.inRange_iff hf).mpr (by unfold outBytes slicesOff at *; omega)
    have hr9 : ∀ q, InRange (sliceA m0) (16 * 64) q ∨ InRange (tA m0) tstateBytes q ∨
        InRange (stackBelow z8.data readScalarsStack) readScalarsStack q →
        InRange (stackBelow z8.data readScalarsStack) readScalarsStack q ∨ InAny (wsOf m0) q := by
      intro q hq
      rcases hq with hq | hq | hq
      · exact .inr ⟨_, mem_out, hout q hq⟩
      · exact .inr (writes_ts hq)
      · exact .inl hq
    have hb9 := hb8.call h.1 hle (fun p hp ↦ (slots_le p hp).2) hws hs9 hr9 hsv9
    have pc9' : z9.pc = Host.addrOf (k + b9Offset) := pc9.trans (by rw [Nat.add_assoc, b8_next])
    refine exec_at (b9_in_code.trans hp.1 (by simp [b9])) e9 (Env.wf_nil _) pc9' (match_nil _)
      fun z10 hm10 pc10 ↦ ?_
    have hb10 := hb9.of_block (match_nil _) hm10 (Env.wf_nil _) rfl all_slots (by decide)
    have hd10 : z10.data.dmem = z9.data.dmem := hm10.dmem_eq (Env.wf_nil _) rfl
    cases hsl : (readScalars 64).run t' with
    | none =>
      simp only [PcOk] at pc10
      sym_simp at pc10
      have hx : z9.data.regs.X0 = 0 := by rw [x90, hsl]; rfl
      rw [show (Env.ofMachine z9.data []).regs .X0 = 0#64 from congrArg UInt64.toBitVec hx] at pc10
      exact reject hp h (pc10.trans (label_at hp b20_in_code rfl)) hb10
        (by rw [hrun, hsum, Option.bind_some, hsl]; rfl)
    | some r =>
      obtain ⟨sl, t''⟩ := r
      simp only [PcOk] at pc10
      sym_simp at pc10
      have hx : z9.data.regs.X0 = 1 := by rw [x90, hsl]; rfl
      rw [show (Env.ofMachine z9.data []).regs .X0 = 1#64 from congrArg UInt64.toBitVec hx] at pc10
      have pc : z10.pc = Host.addrOf (k + b10Offset) := pc10.trans (by rw [Nat.add_assoc, b9_next]; rfl)
      have keepPt {o : Nat} {bs : List UInt8}
          (hw : NativeRustcVm.BytesAt st.data.dmem (off (oA m0) o) bs) (hl : o + bs.length ≤ slicesOff) :
          NativeRustcVm.BytesAt z10.data.dmem (off (oA m0) o) bs := by
        have hf : (oA m0).toNat + outBytes ≤ 2 ^ 64 := (Areas.ok hA (.inl mem_out)).2
        have hN : NoWrap (oA m0) slicesOff := NativeRustcVm.NoWrap.mono hf (by decide)
        have hno : (sliceA m0).toNat = (oA m0).toNat + slicesOff := NativeRustcVm.toNat_add_ofNat
          (by unfold outBytes slicesOff at *; omega)
        have hw7 : NativeRustcVm.BytesAt z7.data.dmem (off (oA m0) o) bs := hd7.symm ▸ hw
        have hw8 := keepOutput h hw7 hl (by decide) hs8 fun q hq hq' ↦ by
          have hloc : InRange (fbA m0) 112 q := by
            rw [Sym.inRange_iff (show NoWrap (loc m0 104) 8 from hc.noWrap_frame (by decide))] at hq
            rw [Sym.inRange_iff (show NoWrap (fbA m0) 112 from NativeRustcVm.NoWrap.mono hc.noWrap_fr (by decide)),
              show (fbA m0).toNat = _ from hc.fr]
            rw [show (loc m0 104).toNat = _ from hc.frame_toNat (by decide)] at hq
            omega
          exact out_not_stack h (range_mono hq' (by decide))
            (local_inStack h.1 frame_le (by decide) hloc)
        rw [hd10]
        refine keepOutput h hw8 hl (by decide) hs9 fun q hq hq' ↦ ?_
        rcases hq with hq | hq | hq
        · rw [Sym.inRange_iff hmapped.2.1, hno] at hq
          rw [Sym.inRange_iff hN] at hq'
          omega
        · have hap : Apart (oA m0) outBytes (tA m0) tstateBytes :=
            Areas.apart_ws hA (i := 1) (j := 0) (by simp [wsOf, openScratchWrites])
              (by simp [wsOf, openScratchWrites]) (by decide)
          exact NativeRustcVm.Apart.not_inRange hap hf ts8.footprint.1.2
            (range_mono hq' (by decide)) hq
        · exact out_not_stack h (range_mono hq' (by decide)) (hb8.stack_in h.1 hle hq)
      have keepWord {o : Nat} {v : UInt64}
          (hw : NativeRustcVm.WordAt st.data.dmem (loc m0 o) v) (hh : 112 ≤ o) (hh' : o + 8 ≤ 272) :
          NativeRustcVm.WordAt z10.data.dmem (loc m0 o) v := by
        have hw7 : NativeRustcVm.WordAt z7.data.dmem (loc m0 o) v := hd7.symm ▸ hw
        have hw8 := local_block_keep hw7 hs8 hh' (by decide) (.inr hh)
        rw [hd10]
        exact local_call_keep hb8 hw8 hh' (by decide) hs9 hr9 h
      have hW : BatchWords m0 gamma z10.data :=
        ⟨keepWord B.words.w112 (by decide) (by decide), keepWord B.words.w120 (by decide) (by decide),
          keepWord B.words.w128 (by decide) (by decide), keepWord B.words.w136 (by decide) (by decide),
          keepWord B.words.w144 (by decide) (by decide)⟩
      have hbuf : NativeRustcVm.BufEWAt z10.data.dmem (oA m0) outPointCap p.toList := by
        have hsz := (coordsBound h).2
        have hp : NativeRustcVm.EWsAt st.data.dmem (pointA m0) p.toList := B.result.2.1 _ _ _ hsum
        have hw : NativeRustcVm.WordAt st.data.dmem (off (oA m0) 0) (coords m0).toUInt64 := by
          simpa only [off, NativeRustcVm.addr_add_zero] using B.len
        have hw' : NativeRustcVm.WordAt z10.data.dmem (off (oA m0) 0) (coords m0).toUInt64 :=
          keepPt hw (by rw [NativeRustcVm.length_wordBytes]; decide)
        refine ⟨by rwa [Array.length_toList, hpt], ?_, keepPt hp ?_⟩
        · simpa only [off, NativeRustcVm.addr_add_zero, Array.length_toList, hpt] using hw'
        · rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hpt]
          unfold slicesOff outPointCap at *
          omega
      refine cont z10 t'' p sl value pc ⟨hb10, ⟨hbuf, NativeRustcVm.Sumcheck.readScalars_size hsl, ?_⟩,
        ?_, hpt, hW, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
      · rw [hd10]; exact ho9 _ _ hsl
      · rw [hd10]; exact ht9 _ _ hsl
      · rw [hd10]; exact local_call_keep hb8 w104 (by decide) (by decide) hs9 hr9 h
      · exact (copyReg hm10 .X19 .X19 rfl).trans ((hsv9.1 .X19 rfl).trans
          ((copyReg hm8 .X19 .X19 rfl).trans ((keep7 .X19 (by simp)).trans B.x19)))
      · exact (copyReg hm10 .X20 .X20 rfl).trans ((hsv9.1 .X20 rfl).trans x820)
      · exact (congrArg UInt64.toBitVec ((copyReg hm10 .X22 .X22 rfl).trans (hsv9.1 .X22 rfl))).trans x822
      · exact (congrArg UInt64.toBitVec ((copyReg hm10 .X24 .X24 rfl).trans ((hsv9.1 .X24 rfl).trans
          ((copyReg hm8 .X24 .X24 rfl).trans (keep7 .X24 (by simp)))))).trans B.x24
      · exact (copyReg hm10 .X25 .X25 rfl).trans ((hsv9.1 .X25 rfl).trans
          ((copyReg hm8 .X25 .X25 rfl).trans ((keep7 .X25 (by simp)).trans B.x25)))
      · rw [hrun, hsum, Option.bind_some, hsl]; rfl

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
