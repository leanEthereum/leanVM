module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.State
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Challenge
public import NativeRustcVmX64.Bus.GkrModel
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfVerifyLayer.Names

/-! The equality-mode sumcheck borrows the old claim's point and mutates the local cubic
claim returned by `poly_eval`. Its challenge buffer is reused by the final point copy. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (TStateAt tstateBytes off)
open NativeRustcVm (EWAt EWsAt WordAt)

@[expose] public section

abbrev ScWrites (m : MachineData) (o n cp : Nat) (q : BitVec 64) : Prop :=
  Local m 576 32 q ∨ Local m o (24 * n) q ∨ InRange (tA m) tstateBytes q ∨ Local m cp 24 q

/-- The state before copying the equality sumcheck result into the plain sumcheck's claim. -/
structure C3 (m : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW) (ch : EW)
    (pt : Array EW) (v : EW) (s : TState) (d : MachineData) : Prop where
  body : Body m (wFront m) 8 d
  tape : TStateAt d.dmem (tA m) a s
  args : BackArgs m d.dmem
  mu : NativeRustcVm.BufEWAt d.dmem (backLoc m 2352) 16 (keccakInstanceWeights ch).toList
  kappa : EWAt d.dmem (backLoc m 288) (sumE (keccakInstanceWeights ch))
  point : EWsAt d.dmem (backLoc m 1368) pt.toList
  psz : pt.size = c.point.size
  value : EWAt d.dmem (backLoc m 584) v
  tapeReg : reg d .rbp = tA m
  pointLen : reg d .r12 = BitVec.ofNat 64 c.point.size
  pointCount : WordAt d.dmem (backLoc m 120) (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size))

end

public section

variable [Labels] {m : MachineData} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}

/-- The old point survived the front's writes to the transcript and slice factors. -/
theorem claimPt (hpre : VerifyLayerPre a s c m) {o : Nat} {d : MachineData}
    (hb : Body m (wFront m) o d) :
    c.point.size ≤ 30 ∧ EWsAt d.dmem (off (cA m) 424) c.point.toList := by
  have g := geo_of hpre
  obtain ⟨-, -, hlen, -, hp⟩ := pre_claim hpre
  have hn : c.point.size ≤ 30 := by simpa [NativeRustcVm.KeccakGkr.claimPointCap] using hlen
  refine ⟨hn, ?_⟩
  have he : NativeRustcVm.KeccakGkr.off (cA m) NativeRustcVm.KeccakGkr.pointOff + 8#64 =
      off (cA m) 424 := by
    unfold NativeRustcVm.KeccakGkr.off NativeRustcVm.KeccakGkr.pointOff off
    bv_omega
  rw [he] at hp
  refine NativeRustcVm.BytesAt.of_sameOutside hp hb.same fun i hi hq ↦ ?_
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList] at hi
  have hw : InRange (cA m) 1144 (off (cA m) 424 + BitVec.ofNat 64 i) :=
    inRange_of_off g.hc (show 424 + 24 * c.point.size ≤ 1144 by omega)
      (NativeRustcVm.inRange_add hi (by omega))
  have hm := (Sym.inRange_iff g.hc).mp hw
  rcases hq with hq | hq
  · have hh := g.hcs
    have := g.top; have := g.hN
    have hs0 : (stackBelow m 5240).toNat = (rspOf m).toNat - 5240 := g.sbN
    rw [stack_eq, Sym.inRange_iff (by rw [hs0]; omega), hs0] at hq
    omega
  · rcases hq with hx | hx
    · have hh := g.htc
      change InRange (tA m) 728 _ at hx
      have hx' := (Sym.inRange_iff g.ht).mp hx
      omega
    · have hh := g.hcsc
      change InRange (off (sA m) 161280) 1536 _ at hx
      have hx' := (Sym.inRange_iff g.hs).mp (inRange_of_off g.hs (by decide : 161280 + 1536 ≤ 167400) hx)
      omega

/-- Sumcheck writes confined to its actual three local outputs and the transcript. -/
theorem sc_body (hpre : VerifyLayerPre a s c m) {mc d : MachineData}
    (hb : Body m (wFront m) 0 mc) {N o n cp : Nat} (hN : 3920 + N ≤ verifyLayerStack)
    (ho : 8 ≤ o) (hon : o + 24 * n ≤ 3872) (hcp : 8 ≤ cp) (hcn : cp + 24 ≤ 3872)
    (hs : Saved mc d) (hsp : rspOf d = rspOf mc + 8#64)
    (hso : SameOutside mc.dmem d.dmem (fun q ↦ InRange (stackBelow mc N) N q ∨ ScWrites m o n cp q)) :
    Body m (wFront m) 8 d := by
  have g := geo_of hpre
  refine hb.backCall hpre (front_outs hpre) hN hs hsp hso fun _ h ↦ ?_
  rcases h with h | h | h | h
  · exact .inr (back_sub g (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) h)
  · exact .inr (back_sub g (by omega) (by native_decide) ho (by omega) (by native_decide) h)
  · exact .inl (.inl h)
  · exact .inr (back_sub g (by omega) (by native_decide) hcp (by omega) (by native_decide) h)

/-- Frame slices outside the sumcheck's three local outputs are preserved. -/
theorem sc_keep (hpre : VerifyLayerPre a s c m) {mc : MachineData} {d : DataMem}
    (hb : Body m (wFront m) 0 mc) {N o n cp : Nat} (hN : 3920 + N ≤ verifyLayerStack)
    (hon : o + 24 * n ≤ 3920) (hcn : cp + 24 ≤ 3920)
    (hso : SameOutside mc.dmem d (fun q ↦ InRange (stackBelow mc N) N q ∨ ScWrites m o n cp q))
    {j l : Nat} (hj : 8 ≤ j) (hjl : j + l ≤ 3920)
    (h1 : j + l ≤ 576 ∨ 608 ≤ j) (h2 : j + l ≤ o ∨ o + 24 * n ≤ j)
    (h3 : j + l ≤ cp ∨ cp + 24 ≤ j) : FrSame m mc.dmem d j l := by
  have g := geo_of hpre
  refine frSame_call g hb (by rw [← stack_eq]; omega) hso hj (by omega) fun q hq hq' ↦ ?_
  rcases hq with hq | hq | hq | hq
  · exact back_miss g (by omega) (by native_decide) h1 hq' hq
  · exact back_miss g (by omega) (by omega) h2 hq' hq
  · exact ((ctx hpre (F := 3920) (by native_decide)).stack_not_t (back_stack hpre hjl hq')).1 hq
  · exact back_miss g (by omega) (by omega) h3 hq' hq

end

public section

variable [Host] {m : MachineData} {a : NativeRustcVm.Region} {s : TState}
  {c : KeccakClaimW} {p : Array EW} {ch : EW} {ss : TState} {d : MachineData} {k : Nat}

/-- The equality-mode sumcheck, including the machine's rejection and the exact slot count. -/
theorem layer (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hsl : ∀ s x pt, Spec (Labels.label NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.entryLabel)
      (SumcheckLayerPre a s x pt) (SumcheckLayerPost a s x pt))
    (h : BeforeLayer m a c p ch ss d) (hrun : runL s c m = rest3 c p ch ss)
    (cont : ∀ pt v s' d', C3 m a c ch pt v s' d' → runL s c m = rest4 c ch pt v s' →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b44Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b42Offset)⟩ := by
  have g := geo_of hpre
  have hW := front_outs hpre
  have hS := pre_stack hpre
  have cx := ctx hpre (F := 3920) (by native_decide)
  have hN : 3920 + sumcheckLayerStack ≤ verifyLayerStack := by native_decide
  have hn := (claimPt hpre h.body).1
  refine back_block (o := 0) g hS h.body (blk hp b42_in_code (by simp [b42])) e42
    (by native_decide) (by native_decide) fun st hm hpc hb ↦ ?_
  have hwf := wf0 hS h.body (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b42Offset + b42.length)).toBitVec)
  have hloc : ∀ {o n : Nat}, 16 ≤ o → o + n ≤ 3928 → FrSame m d.dmem st.data.dmem o n := by
    intro o n ho hn'
    refine frSame_blk hwf hm (by native_decide) hn' ?_
    simp [missB, show 8 ≤ o by omega, ho]
  have hts := back_tape_blk hpre hwf hm (by native_decide) (by native_decide) h.tape
  have hArgs := h.args.keep (hloc (o := 48) (n := 168) (by native_decide) (by native_decide)) (by native_decide) (by native_decide)
  have hmu := (hloc (o := 2352) (n := 392) (by native_decide) (by native_decide)).buf h.mu
  have hcnt := (hloc (o := 120) (n := 8) (by native_decide) (by native_decide)).word h.pointCount (by native_decide)
  have hkap := (hloc (o := 288) (n := 24) (by native_decide) (by native_decide)).ew h.kappa
  have hval := (hloc (o := 2088) (n := 24) (by native_decide) (by native_decide)).ew h.value
  have hrbp : reg st.data .rbp = tA m := (hm.regs .rbp _ rfl).trans h.tapeReg
  have hr12 : reg st.data .r12 = BitVec.ofNat 64 c.point.size := (hm.regs .r12 _ rfl).trans h.pointLen
  have e0 : reg st.data .rdi = backLoc m 576 := by
    rw [show reg st.data .rdi = Sym.eval _ (.ptr 0 576) from hm.regs .rdi _ rfl]
    rfl
  have e1 : reg st.data .rsi = tA m := (hm.regs .rsi _ rfl).trans h.tapeReg
  have e2 : reg st.data .rdx = backLoc m 2088 := (hm.regs .rdx _ rfl).trans h.valueReg
  have e3 : reg st.data .rcx = off (cA m) 424 := (hm.regs .rcx _ rfl).trans h.pointPtr
  have e4 : (reg st.data .r8).toNat = c.point.size := by
    rw [show reg st.data .r8 = reg d .r12 from hm.regs .r8 _ rfl, h.pointLen, BitVec.toNat_ofNat]
    omega
  have e5 : reg st.data .r9 = backLoc m 1368 := (hm.regs .r9 _ rfl).trans h.slotsReg
  have hsp : rspOf st.data = stackBelow m frameBytes := by simpa [off] using hb.fr.sp
  have hw : WordAt st.data.dmem (backLoc m 8) (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size)) := by
    have hw := back_store hm (o := 8) (v := .reg .r12) (by native_decide) (by native_decide)
    simpa [Sym.eval, Env.ofMachine_regs, h.pointLen] using hw
  have est : (stackArg st.data 0).toNat = c.point.size := by
    unfold stackArg
    rw [hsp, show stackBelow m frameBytes + BitVec.ofNat 64 (8 + 8 * 0) = backLoc m 8 from rfl,
      NativeRustcVm.wordOf_of_wordAt hw, UInt64.toBitVec_ofBitVec, BitVec.toNat_ofNat]
    omega
  have hpt := (claimPt hpre hb).2
  have hptA := claimSlice hpre hW hb hN (o := 424) (n := 24 * c.point.size) (by native_decide) (by omega)
  have hca := g.ca (o := 424) (by native_decide)
  have hfa := g.fa (o := 1368) (by native_decide)
  have hfc := g.fa (o := 2088) (by native_decide)
  have hcs := g.hcs
  have hct := g.htc
  have hN0 := g.hN
  have htop := g.top
  have hfb := g.fbN
  have hin : SumcheckLayerPre a ss (polyEval p ch) c.point st.data := by
    unfold SumcheckLayerPre SumcheckClaimOk
    rw [e0, e1, e2, e3, e4, e5, est]
    refine ⟨?_, back_scOk hpre hb hts hN (by native_decide) (by native_decide) (by native_decide) (by native_decide)
      (by omega) (by native_decide) (.inl (by native_decide)) e2, ⟨hval, back_out hpre hW hb hN (by native_decide) (by native_decide),
        back_apart g (by native_decide) (by native_decide) (.inr (by native_decide)),
        back_apart g (by native_decide) (by native_decide) (.inr (by omega))⟩, rfl, hpt, hptA.2.1, hptA.2.2,
      ?_, ?_, ?_, ?_⟩
    · unfold ArgsOk
      refine ⟨?_, ?_⟩
      · rw [hsp, show stackBelow m frameBytes + 8#64 = backLoc m 8 from rfl]
        exact (back_out hpre hW hb hN (o := 8) (n := 8) (by native_decide) (by native_decide)).1
      · rw [hsp, hfb]; omega
    · unfold Apart tstateBytes; rw [hca]; omega
    · unfold Apart; rw [hca, hfa]; omega
    · unfold Apart; rw [hca, hfc]; omega
    · rw [hsp, show stackBelow m frameBytes + 8#64 = backLoc m 8 from rfl]
      exact back_apart g (by native_decide) (by native_decide) (.inr (by native_decide))
  refine call_then hpc (hsl ss (polyEval p ch) c.point) hin fun st' hpc' hspp hq ↦ ?_
  obtain ⟨hout, hso, hsv⟩ := hq
  rw [e0, e1, e5, est, NativeRustcVm.Sumcheck.sumcheckFn_getElem?] at hout
  rw [e0, e1, e2, e5, est] at hso
  have hso' : SameOutside st.data.dmem st'.data.dmem (fun q ↦
      InRange (stackBelow st.data sumcheckLayerStack) sumcheckLayerStack q ∨ ScWrites m 1368 c.point.size 2088 q) :=
    NativeRustcVm.SameOutside.mono hso fun _ h ↦ by
      rcases h with h | h | h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
      · exact .inl h
  have hb' := sc_body hpre hb hN (by native_decide) (by omega) (by native_decide) (by native_decide) hsv hspp hso'
  have hkeep {j l : Nat} := sc_keep hpre hb hN (by omega) (by native_decide) hso' (j := j) (l := l)
  have hArgs' := hArgs.keep (hkeep (j := 48) (l := 168) (by native_decide) (by native_decide)
    (by native_decide) (.inl (by native_decide)) (by native_decide)) (by native_decide) (by native_decide)
  have hmu' := (hkeep (j := 2352) (l := 392) (by native_decide) (by native_decide) (by native_decide)
    (.inr (by omega)) (by native_decide)).buf hmu
  have hcnt' := (hkeep (j := 120) (l := 8) (by native_decide) (by native_decide) (by native_decide)
    (.inl (by native_decide)) (by native_decide)).word hcnt (by native_decide)
  have hk' := (hkeep (j := 288) (l := 24) (by native_decide) (by native_decide) (by native_decide)
    (.inl (by native_decide)) (by native_decide)).ew hkap
  change st'.pc = Host.addrOf (k + b43Offset) at hpc'
  refine back_at_pc hpc' (back_block (o := 8) g hS hb' (blk hp b43_in_code (by simp [b43])) e43
    (by native_decide) (by native_decide) fun st'' hm' hpc'' hb'' ↦ ?_)
  have hd : st''.data.dmem = st'.data.dmem := hm'.dmem_eq (wf0 hS hb') rfl
  have ht4 (w : UInt64) (hw : w = 0 ∨ w = 1) (ha : WordAt st'.data.dmem (backLoc m 576) w) :
      (envB m st'.data [] (fun _ ↦ 0) (Host.addrOf (k + b43Offset + b43.length)).toBitVec).load 0 576 4 =
        BitVec.ofNat 64 w.toNat := load4_of_tag hw ha
  simp only [PcOk, SBool.eval, Sym.eval] at hpc''
  cases hr : (sumcheck (polyEval p ch) 3 (c.point.map some)).run ss with
  | none =>
    rw [hr] at hout
    simp only [ht4 0 (.inl rfl) hout.1] at hpc''
    change st''.pc = Labels.label ".LVerifyLayer_39" at hpc''
    have he : runL s c m = none := by rw [hrun, rest3, hr]; rfl
    exact back_at_pc (hpc''.trans (hp.label label_39_at)) (exit39 hp hpre hW hb'' he)
  | some out =>
    obtain ⟨⟨pt, v⟩, s'⟩ := out
    rw [hr] at hout
    simp only [ht4 1 (.inr rfl) hout.1.1] at hpc''
    change st''.pc = Host.addrOf (k + b44Offset) at hpc''
    have hn' := NativeRustcVmX64.Bus.Gkr.sumcheckFn_size (polyEval p ch) 3 (c.point[·]?) c.point.size
      (by rw [NativeRustcVm.Sumcheck.sumcheckFn_getElem?]; exact hr)
    have he : runL s c m = rest4 c ch pt v s' := by rw [hrun, rest3, hr]; rfl
    refine back_at_pc hpc'' (cont pt v s' st''.data ⟨hb'', by rw [hd]; exact hout.2.2 _ _ rfl,
      by rwa [hd], by rwa [hd], by rwa [hd], by rw [hd]; exact hout.2.1 _ _ _ rfl, hn', ?_,
      (hm'.regs .rbp _ rfl).trans ((hsv.1 .rbp rfl).trans hrbp),
      (hm'.regs .r12 _ rfl).trans ((hsv.1 .r12 rfl).trans hr12), by rwa [hd]⟩ he)
    have hv : EWAt st'.data.dmem (off (backLoc m 576) 8) v := hout.1.2
    rw [NativeRustcVm.Transcript.off_off] at hv
    rwa [hd]

end

end NativeRustcVmX64.KeccakGkr.VerifyLayer
