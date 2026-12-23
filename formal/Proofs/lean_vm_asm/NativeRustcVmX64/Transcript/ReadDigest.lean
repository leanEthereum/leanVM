module

public import NativeRustcVmX64.Transcript.ReadDigest.Exec
public import NativeRustcVmX64.Transcript.Callee
public import NativeRustcVm.Transcript.Bytes
import NativeVm.Equiv.Transcript
public meta import NativeRustcVmX64.Transcript.ReadDigest.Exec

namespace NativeRustcVmX64.Transcript.ReadDigest

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateReadDigest
open NativeRustcVm.Transcript NativeVm.Model

public section

private theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 96 := by native_decide

private abbrev t (m : MachineData) := reg m .rsi
private abbrev o (m : MachineData) := reg m .rdi
private abbrev fb (m : MachineData) := stackBelow m 96
private abbrev Stk (m : MachineData) := NativeRustcVm.InRange (stackBelow m readDigestStack) readDigestStack
private abbrev FrameBytes (m : MachineData) := NativeRustcVm.InRange (fb m) 96
private abbrev Trace (m : MachineData) := NativeRustcVm.InRange (t m) tstateBytes
private abbrev Writes (m : MachineData) := fun q ↦ Trace m q ∨ Stk m q
private abbrev Goal [Host] (a : NativeRustcVm.Region) (s : TState) (m : MachineData) (d : MachineState) :=
  d.pc = retOf m ∧ rspOf d.data = rspOf m + 8#64 ∧ ReadDigestPost a s m d.data

private structure Geo [Labels] (a : NativeRustcVm.Region) (m : MachineData) : Prop where
  st : StackOk m readDigestStack
  rc : RcAt m readDigestStack
  tm : Mapped m.dmem (t m) 728
  tn : NativeRustcVm.NoWrap (t m) 728
  an : NativeRustcVm.NoWrap a.addr a.size
  ta : NativeRustcVm.Apart (t m) 728 a.addr a.size
  tok : TStateOk m (t m) a readDigestStack
  out : OutOk m (t m) a (o m) 40 readDigestStack
  got : GotAt m readDigestStack [(t m, tstateBytes), (a.addr, a.size), (o m, 40), (rcAddr, 192)] ["memcpy"]

variable [Host] {k : Nat} {m : MachineData} {a : NativeRustcVm.Region}

private theorem Geo.fn (g : Geo a m) : NativeRustcVm.NoWrap (fb m) 104 := frame_noWrap g.st (by native_decide)

private theorem Geo.wf (g : Geo a m) {d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hk : Kept m.dmem d.dmem)
    (hm : ∀ b ∈ R, Mapped d.dmem b.1 b.2 ∧ NativeRustcVm.NoWrap b.1 b.2)
    (ha : ((fb m, 104) :: R).Pairwise (fun b c ↦ NativeRustcVm.Apart b.1 b.2 c.1 c.2)) :
    (frameEnv m d 96 R (fun _ ↦ 0) ret).WF :=
  frame_wf ⟨Mapped.keeps (frame_mapped g.st (by native_decide)) hk, g.fn⟩ hm ha

private theorem Geo.tF (g : Geo a m) : NativeRustcVm.Apart (t m) 728 (fb m) 104 :=
  apart_frame g.tok.1 g.st.1 (by native_decide)

private theorem Geo.aF (g : Geo a m) : NativeRustcVm.Apart a.addr a.size (fb m) 104 :=
  apart_frame g.tok.2.1 g.st.1 (by native_decide)

private theorem Geo.oF (g : Geo a m) : NativeRustcVm.Apart (o m) 40 (fb m) 104 :=
  apart_frame g.out.2.2.2.2.1 g.st.1 (by native_decide)

private theorem Geo.fstk (g : Geo a m) {q : BitVec 64} (h : FrameBytes m q) : Stk m q :=
  inRange_frame_stack g.st.2.1 g.st.1 (by native_decide) h

private theorem Geo.stkApart (g : Geo a m) {q : BitVec 64} (h : Stk m q) :
    ¬Trace m q ∧ ¬NativeRustcVm.InRange a.addr a.size q :=
  ⟨fun ht ↦ not_inRange_of_apart g.tok.1 g.tn (noWrap_stackBelow g.st) ht (inRange_mono h (by omega)),
   fun ha ↦ not_inRange_of_apart g.tok.2.1 g.an (noWrap_stackBelow g.st) ha (inRange_mono h (by omega))⟩

private theorem Geo.frameTrace (g : Geo a m) {d d' : MachineData} {s : TState}
    (h : TStateAt d.dmem (t m) a s) (hk : Kept d.dmem d'.dmem)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (FrameBytes m)) :
    TStateAt d'.dmem (t m) a s := h.frame hk (fun _ hq ↦ g.stkApart (g.fstk hq)) hs

private theorem Geo.resultWf (g : Geo a m) {d : MachineData} (hk : Kept m.dmem d.dmem) :
    (frameEnv m d 96 [(o m, 40)]).WF := g.wf hk
  (by intro b hb; obtain rfl := List.mem_singleton.mp hb; exact ⟨Mapped.keeps g.out.1 hk, g.out.2.1⟩)
  (List.pairwise_pair.mpr (Apart.symm' g.oF))

private theorem Geo.invoke (g : Geo a m) {s : TState} {x : EW} {d : MachineState}
    (hts : TStateAt d.data.dmem (t m) a s) (hW : NativeRustcVm.SameOutside m.dmem d.data.dmem (Writes m))
    (hf : Frame m 96 slots 0 d.data) (hrdi : reg d.data .rdi = t m)
    (hrsi : reg d.data .rsi = off (fb m) 16) (hrdx : reg d.data .rdx = 1#64)
    (harg : NativeRustcVm.EWAt d.data.dmem (off (fb m) 16) x)
    {env : Env} {next : Int64}
    (hpc : PcOk env (.call NativeRustcVmX64.Vm.SpongeWAbsorb.entryLabel) next d)
    (habs : Spec (Labels.label NativeRustcVmX64.Vm.SpongeWAbsorb.entryLabel) (AbsorbPre s.sponge x)
      (AbsorbPost s.sponge x)) {P : MachineState → Prop}
    (cont : ∀ d', d'.pc = next → Saved d.data d'.data → Frame m 96 slots 8 d'.data →
      TStateAt d'.data.dmem (t m) a { s with sponge := s.sponge.absorb x 1 } →
      (∀ q, NativeRustcVm.InRange (fb m) 104 q → d'.data.dmem.get? q = d.data.dmem.get? q) →
      NativeRustcVm.SameOutside d.data.dmem d'.data.dmem (Writes m) → Eventually (step1 Host.exe) P d') :
    Eventually (step1 Host.exe) P d := by
  have hrsp : rspOf d.data = fb m := by rw [hf.sp, off_zero]
  have htmp : OutOk d.data (t m) a (off (fb m) 16) 24 absorbStack :=
    OutOk.frame g.st (by native_decide) hrsp hf.kept (by native_decide) (by native_decide) g.tok g.rc
  have hx : NativeRustcVm.NoWrap (t m) 368 := Nat.le_trans (Nat.add_le_add_left (by decide : 368 ≤ 728) _) g.tn
  have hR : ∀ q, Writes m q → ¬ NativeRustcVm.InRange rcAddr 192 q := by
    rintro q (h | h) hr
    · exact not_inRange_of_apart (Apart.symm' g.tok.2.2) g.rc.2.1 g.tn hr h
    · exact not_inRange_of_apart g.rc.2.2 g.rc.2.1 (noWrap_stackBelow g.st) hr (inRange_mono h (by omega))
  have hg := got_keep g.got g.st (writes := [(t m, tstateBytes)])
    (by simp) (by intro b hb; obtain rfl := List.mem_singleton.mp hb; exact g.tn) (by simpa using hW)
  have hpre : AbsorbPre s.sponge x d.data := by
    unfold AbsorbPre
    rw [hrdi, hrsi]
    refine ⟨stackOk_callee g.st hf.kept hrsp (by native_decide), RcAt.callee g.rc (rc_keep hW hR) hrsp g.st.1 (by native_decide),
      ⟨fun i hi ↦ hts.footprint.1.1 i (Nat.lt_of_lt_of_le hi (show 368 ≤ 728 by native_decide)), hx,
        apart_callee (n' := absorbStack) (Apart.symm' (Apart.sub (Apart.symm' g.tok.1) le_rfl
          (Nat.add_le_add_left (by decide : 368 ≤ 728) _))) hrsp g.st.1 (by native_decide),
        Apart.symm' (Apart.sub (Apart.symm' g.tok.2.2) le_rfl (Nat.add_le_add_left (by decide : 368 ≤ 728) _))⟩,
      hts.sponge, harg, htmp.2.1, Apart.sub htmp.2.2.1 le_rfl (Nat.add_le_add_left (by decide : 368 ≤ 728) _),
      htmp.2.2.2.2.1, got_callee g.got hg hrsp g.st.1 (by native_decide) ?_⟩
    intro l hl b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact Apart.sub ((g.got.1 l hl).2.2.2 (t m, tstateBytes) (by simp)) le_rfl
        (Nat.add_le_add_left (by decide : 368 ≤ 728) _)
    · exact (g.got.1 l hl).2.2.2 (rcAddr, 192) (by simp)
  refine call_then hpc habs hpre fun d' hpc' hrsp' ⟨hsp, hs, hsv⟩ ↦ ?_
  rw [hrdi, hrdx] at hsp
  rw [hrdi] at hs
  have hcal : ∀ q, NativeRustcVm.InRange (stackBelow d.data absorbStack) absorbStack q →
      Stk m q ∧ ¬NativeRustcVm.InRange (fb m) 104 q :=
    fun q hq ↦ inRange_callee hrsp g.st.2.1 g.st.1 (by native_decide) hq
  have hframe : Frame m 96 slots 8 d'.data := by
    refine Frame.call hf hsv hrsp' hs (fun q hq ↦ ?_) g.fn slots_le
    rcases hq with hq | hq
    · exact not_inRange_of_apart g.tF g.tn g.fn (inRange_mono hq (by native_decide))
    · exact (hcal q hq).2
  refine cont d' hpc' hsv hframe ?_ ?_ ?_
  · refine hts.with_sponge hsv.2 (fun q hq ↦ g.stkApart (hcal q hq).1) (fun q hq ↦ hs q ?_) hsp
    rintro (h | h)
    · obtain ⟨i, hi, hw, rfl⟩ := touch_of_inRange (o := 0) (n := 368) g.tn (by native_decide) (by rwa [off_zero])
      exact hq (Or.inl ⟨i, hi, hw.2, rfl⟩)
    · exact hq (Or.inr h)
  · intro q hq
    exact hs q (fun h ↦ h.elim
      (fun h ↦ not_inRange_of_apart g.tF g.tn g.fn (inRange_mono h (by native_decide)) hq)
      (fun h ↦ (hcal q h).2 hq))
  · intro q hq
    exact hs q (fun h ↦ hq (h.elim (fun h ↦ Or.inl (inRange_mono h (by native_decide))) (fun h ↦ Or.inr (hcal q h).1)))

omit [Host] in
private theorem readDigest_none {s : TState}
    (h : s.sponge.ground.isSome = true ∨ s.proof.length < 32) : readDigest.run s = none := by
  rcases h with h | h
  · simp [NativeVm.Equiv.readDigest_run, h]
  · have hl : ¬32 ≤ s.proof.length := by omega
    simp [NativeVm.Equiv.readDigest_run, hl]

omit [Host] in
private theorem readDigest_some {s : TState} (hg : s.sponge.ground = none) (hl : 32 ≤ s.proof.length) :
    readDigest.run s = some (digestWords s.proof,
      { s with sponge := s.sponge.observeDigest (digestWords s.proof), proof := s.proof.drop 32 }) := by
  simp [NativeVm.Equiv.readDigest_run, hg, hl]

private theorem finish_none (hp : Placed code k) {s : TState} (g : Geo a m) (hr : readDigest.run s = none)
    {d : MachineState} (hpc : d.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TStateReadDigest.b5Offset))
    (hf : Frame m 96 slots 8 d.data) (hdi : reg d.data .rdi = o m)
    (hW : NativeRustcVm.SameOutside m.dmem d.data.dmem (Writes m)) :
    Eventually (step1 Host.exe) (Goal a s m) d := by
  have henv := g.resultWf hf.kept
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) run_b5 henv nofun hpc
    (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.rsp_eval, known_ptr rfl hdi, trivial⟩ trivial trivial trivial)
    fun d1 hm1 hpc1 ↦ ?_
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) (exec_after run_b5 run_b6n) henv nofun
    (hpc1.trans (by rw [Nat.add_assoc]; rfl)) hm1 fun d2 hm2 hpc2 ↦ ?_
  obtain ⟨hepi, hwr, hw0⟩ := after_eq run_b6n ▸ ok_none
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf henv hm2 hepi
  have hout := wordAt_write hm2 (r := 1) (b := o m) (sz := 40) (o := 0) rfl (by native_decide)
    (fun i hi ↦ by rw [Nat.zero_add]; exact hw0 i hi)
  change NativeRustcVm.WordAt d2.data.dmem (off (o m) 0) 0 at hout
  rw [off_zero] at hout
  have hs := sameOutside_region henv hm2 (r := 1) (b := o m) (N := 40) rfl
    fun w hw ↦ ⟨(hwr w hw).1, Nat.zero_le _, (hwr w hw).2⟩
  simp only [PcOk] at hpc2
  refine .done _ ⟨by rw [hpc2]; exact hf.load_ret g.st (by native_decide), hrsp, ?_, ?_, ?_, hsv⟩
  · change OptDigestAt _ _ ((readDigest.run s).map (·.1)); rw [hr]; exact hout
  · intro x s' h; rw [hr] at h; cases h
  · exact fun q hq ↦ (hs q fun h ↦ hq (Or.inl h)).trans (hW q fun h ↦ hq (Or.inr h))

private theorem finish_some (hp : Placed code k) {s s' : TState} (g : Geo a m)
    {a0 a1 a2 a3 : UInt64} (hr : readDigest.run s = some (#v[a0, a1, a2, a3], s'))
    {d : MachineState} (hpc : d.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TStateReadDigest.b4Offset))
    (hf : Frame m 96 slots 8 d.data) (ho : reg d.data .r14 = o m) (htag : reg d.data .rbp = 1#64)
    (ha0 : NativeRustcVm.WordAt d.data.dmem (off (fb m) 40) a0)
    (ha1 : reg d.data .r15 = a1.toBitVec) (ha2 : reg d.data .r12 = a2.toBitVec)
    (ha3 : reg d.data .r13 = a3.toBitVec) (hts : TStateAt d.data.dmem (t m) a s')
    (hW : NativeRustcVm.SameOutside m.dmem d.data.dmem (Writes m)) :
    Eventually (step1 Host.exe) (Goal a s m) d := by
  have henv := g.resultWf hf.kept
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 henv nofun hpc
    (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.rsp_eval, known_ptr rfl ho, trivial⟩ trivial trivial trivial)
    fun d1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) (exec_after run_b4 run_b6s) henv nofun
    (hpc1.trans (hp.label label_3_at)) hm1 fun d2 hm2 hpc2 ↦ ?_
  obtain ⟨hepi, hwr, hwTag, h0, h1, h2, h3⟩ := after_eq run_b6s ▸ ok_some
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf henv hm2 hepi
  have l0 : (frameEnv m d.data 96 [(o m, 40)]).load 0 40 8 = a0.toBitVec :=
    load_ofMachine (o := 40) rfl ha0
  have wt := wordAt_write hm2 (r := 1) (b := o m) (sz := 40) (o := 0) rfl (by native_decide)
    (fun i hi ↦ by rw [Nat.zero_add]; exact hwTag i hi)
  have wa := wordAt_write hm2 (r := 1) (b := o m) (sz := 40) (o := 8) rfl (by native_decide) h0
  have wb := wordAt_write hm2 (r := 1) (b := o m) (sz := 40) (o := 16) rfl (by native_decide) h1
  have wc := wordAt_write hm2 (r := 1) (b := o m) (sz := 40) (o := 24) rfl (by native_decide) h2
  have wd := wordAt_write hm2 (r := 1) (b := o m) (sz := 40) (o := 32) rfl (by native_decide) h3
  change NativeRustcVm.WordAt _ (off (o m) 0) (UInt64.ofBitVec (reg d.data .rbp)) at wt
  change NativeRustcVm.WordAt _ (off (o m) 16) (UInt64.ofBitVec (reg d.data .r15)) at wb
  change NativeRustcVm.WordAt _ (off (o m) 24) (UInt64.ofBitVec (reg d.data .r12)) at wc
  change NativeRustcVm.WordAt _ (off (o m) 32) (UInt64.ofBitVec (reg d.data .r13)) at wd
  rw [off_zero, htag] at wt
  rw [Sym.eval, l0, UInt64.ofBitVec_toBitVec] at wa
  rw [ha1, UInt64.ofBitVec_toBitVec] at wb
  rw [ha2, UInt64.ofBitVec_toBitVec] at wc
  rw [ha3, UInt64.ofBitVec_toBitVec] at wd
  have hs := sameOutside_region henv hm2 (r := 1) (b := o m) (N := 40) rfl
    fun w hw ↦ ⟨(hwr w hw).1, Nat.zero_le _, (hwr w hw).2⟩
  simp only [PcOk] at hpc2
  refine .done _ ⟨by rw [hpc2]; exact hf.load_ret g.st (by native_decide), hrsp, ?_, ?_, ?_, hsv⟩
  · change OptDigestAt _ _ ((readDigest.run s).map (·.1)); rw [hr]
    refine ⟨wt, wordsAt_iff.mpr fun i hi ↦ ?_⟩
    have hi' : i < 4 := by simpa using hi
    rw [off_off]
    interval_cases i
    · exact wa
    · exact wb
    · exact wc
    · exact wd
  · intro x ss he
    rw [hr] at he
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact hts.frame (hm2.kept henv) (fun q hq ↦ ⟨
      fun h ↦ not_inRange_of_apart g.out.2.2.1 g.out.2.1 g.tn hq h,
      fun h ↦ not_inRange_of_apart g.out.2.2.2.1 g.out.2.1 g.an hq h⟩) hs
  · exact fun q hq ↦ (hs q fun h ↦ hq (Or.inl h)).trans (hW q fun h ↦ hq (Or.inr h))

private theorem after_first (hp : Placed code k) {s s' : TState} (g : Geo a m)
    {a0 a1 a2 a3 : UInt64}
    (hr : readDigest.run s = some (#v[a0, a1, a2, a3],
      { s' with sponge := s'.sponge.absorb ⟨a2, a3, 0⟩ 1 }))
    (habs : ∀ sp x, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWAbsorb.entryLabel)
      (AbsorbPre sp x) (AbsorbPost sp x))
    {d : MachineState} (hpc : d.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TStateReadDigest.b3Offset))
    (hf : Frame m 96 slots 8 d.data) (ho : reg d.data .r14 = o m) (htag : reg d.data .rbp = 1#64)
    (ht : reg d.data .rbx = t m) (ha0 : NativeRustcVm.WordAt d.data.dmem (off (fb m) 40) a0)
    (ha1 : reg d.data .r15 = a1.toBitVec) (ha2 : reg d.data .r12 = a2.toBitVec)
    (ha3 : reg d.data .r13 = a3.toBitVec) (hts : TStateAt d.data.dmem (t m) a s')
    (hW : NativeRustcVm.SameOutside m.dmem d.data.dmem (Writes m)) :
    Eventually (step1 Host.exe) (Goal a s m) d := by
  let e := frameEnv m d.data 96 [] (fun _ ↦ 0)
    (Host.addrOf (k + NativeRustcVmX64.Vm.TStateReadDigest.b3Offset + b3.length)).toBitVec
  have hwf : e.WF := g.wf hf.kept (by simp) (List.pairwise_singleton _ _)
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf (fun _ _ ↦ rfl) hpc
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf.rsp_eval, trivial⟩ trivial trivial trivial) fun d1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hwr, hdi, hsi, hdx, hregs, h0, h1, h2⟩ := after_eq run_b3 ▸ ok_b3
  have hf1 : Frame m 96 slots 0 d1.data := Frame.of_block hf hwf hm1 hmid slots_le
  have hs : NativeRustcVm.SameOutside d.data.dmem d1.data.dmem (NativeRustcVm.InRange (fb m) 40) :=
    sameOutside_low hwf hm1 (r := 0) rfl (by native_decide) hwr
  have hts1 := g.frameTrace hts (hm1.kept hwf)
    (SameOutside.mono hs fun _ h ↦ inRange_mono h (by native_decide))
  have hW1 : NativeRustcVm.SameOutside m.dmem d1.data.dmem (Writes m) :=
    fun q hq ↦ (hs q fun h ↦ hq (Or.inr (g.fstk (inRange_mono h (by native_decide))))).trans (hW q hq)
  have hm0 := wordAt_write hm1 (r := 0) (b := fb m) (sz := 104) (o := 16) rfl (by native_decide) h0
  have hm1' := wordAt_write hm1 (r := 0) (b := fb m) (sz := 104) (o := 24) rfl (by native_decide) h1
  have hm2 := wordAt_write hm1 (r := 0) (b := fb m) (sz := 104) (o := 32) rfl (by native_decide) h2
  change NativeRustcVm.WordAt _ (off (fb m) 16) (UInt64.ofBitVec (reg d.data .r12)) at hm0
  change NativeRustcVm.WordAt _ (off (fb m) 24) (UInt64.ofBitVec (reg d.data .r13)) at hm1'
  rw [ha2, UInt64.ofBitVec_toBitVec] at hm0
  rw [ha3, UInt64.ofBitVec_toBitVec] at hm1'
  have harg : NativeRustcVm.EWAt d1.data.dmem (off (fb m) 16) (⟨a2, a3, 0⟩ : EW) :=
    ewAt_iff.mpr ⟨hm0, by rwa [off_off], by rw [off_off]; exact hm2⟩
  refine g.invoke hts1 hW1 hf1 ((hm1.regs .rdi _ hdi).trans ht)
    ((hm1.regs .rsi _ hsi).trans (eval_ptr0 16)) (hm1.regs .rdx _ hdx) harg hpc1 (habs _ _)
    (fun d2 hpc2 hsv hf2 hts2 hlocal hW2 ↦ ?_)
  have hreg (r : Reg64) (hc : calleeSaved r = true)
      (hm : r ∈ [.rbp, .rbx, .r12, .r13, .r14, .r15]) : reg d2.data r = reg d.data r :=
    (hsv.1 r hc).trans (hm1.regs r _ (hregs r hm))
  refine finish_some hp g hr (hpc2.trans (by rw [Nat.add_assoc]; rfl)) hf2
    ((hreg .r14 rfl (by simp)).trans ho) ((hreg .rbp rfl (by simp)).trans htag) ?_
    ((hreg .r15 rfl (by simp)).trans ha1) ((hreg .r12 rfl (by simp)).trans ha2)
    ((hreg .r13 rfl (by simp)).trans ha3) hts2 (fun q hq ↦ (hW2 q hq).trans (hW1 q hq))
  intro i hi
  have hi8 : i < 8 := by simpa only [NativeRustcVm.length_wordBytes] using hi
  have hq : NativeRustcVm.InRange (fb m) 104 (off (fb m) 40 + BitVec.ofNat 64 i) := by
    rw [off_add]
    have := g.fn
    exact inRange_off_self (by omega) (by unfold NativeRustcVm.NoWrap at this; omega)
  rw [hlocal _ hq, hs _ (fun h ↦ by
    rw [off_add, inRange_iff' (a := fb m) (n := 40) (by have := g.fn; unfold NativeRustcVm.NoWrap at *; omega),
      toNat_off (by have := g.fn; unfold NativeRustcVm.NoWrap at *; omega)] at h
    omega)]
  exact ha0 i hi

private theorem parse_some (hp : Placed code k) {s : TState} (g : Geo a m)
    (hg : s.sponge.ground = none) (hl : 32 ≤ s.proof.length)
    (habs : ∀ sp x, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWAbsorb.entryLabel)
      (AbsorbPre sp x) (AbsorbPost sp x))
    {d : MachineState} (hpc : d.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TStateReadDigest.b2Offset))
    (hf : Frame m 96 slots 8 d.data) (ho : reg d.data .rdi = o m) (ht : reg d.data .rsi = t m)
    (hax : reg d.data .rax = s.proof.length.toUInt64.toBitVec)
    (hts : TStateAt d.data.dmem (t m) a s) (hW : NativeRustcVm.SameOutside m.dmem d.data.dmem (Writes m)) :
    Eventually (step1 Host.exe) (Goal a s m) d := by
  have hend := hts.proof_end
  obtain ⟨p, hp0, hpw, hlw, hb, ha⟩ := hts.proof
  obtain ⟨hap, hpe⟩ := ha (by omega)
  have hpn : NativeRustcVm.NoWrap p 32 := by
    change p.toNat + 32 ≤ 2 ^ 64
    have := g.an
    unfold NativeRustcVm.NoWrap at this
    omega
  have hpF : NativeRustcVm.Apart p 32 (fb m) 104 := by
    have h := g.aF
    unfold NativeRustcVm.Apart at h ⊢
    omega
  have htP : NativeRustcVm.Apart (t m) 728 p 32 := by
    have h := g.ta
    unfold NativeRustcVm.Apart at h ⊢
    omega
  let e := frameEnv m d.data 96 [(t m, 728), (p, 32)] (fun _ ↦ 0)
    (Host.addrOf (k + NativeRustcVmX64.Vm.TStateReadDigest.b2Offset + b2.length)).toBitVec
  have hwf : e.WF := by
    refine g.wf hf.kept ?_ (List.Pairwise.cons ?_ (List.pairwise_pair.mpr ?_))
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro b (rfl | rfl)
      · exact ⟨hts.footprint.1.1, g.tn⟩
      · exact ⟨fun i hi ↦ by rw [hb i (by omega)]; rfl, hpn⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro b (rfl | rfl)
      · exact Apart.symm' g.tF
      · exact Apart.symm' hpF
    · exact htP
  have hlp : e.load 1 368 8 = p := load_ofMachine (o := 368) rfl hpw
  have hm : Match e parseS d.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hf.rsp_eval, known_ptr rfl ht, trivial⟩
      trivial trivial ⟨?_, trivial⟩
    change e.load 1 368 8 = p + 0#64
    rw [hlp, BitVec.add_zero]
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf (fun _ _ ↦ rfl) hpc hm
    fun d1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hwr, hdi, hsi, hdx, hbx, h14, hbp, h15, h12, h13, hw0, hw1, hw2, hw40, hwp, hwl⟩ :=
    after_eq run_b2 ▸ ok_b2
  have hf1 : Frame m 96 slots 0 d1.data := Frame.of_block hf hwf hm1 hmid slots_le
  have hso := sameOutside_W2 hwf hm1 (r := 1) (r' := 0) rfl rfl
    (W := fun j ↦ 368 ≤ j ∧ j < 384) (W' := fun j ↦ j < 48) fun w hw ↦ by
      rcases hwr w hw with ⟨hr, hle⟩ | ⟨hr, hlo, hhi⟩
      · exact Or.inr ⟨hr, by omega, fun _ _ _ ↦ by omega⟩
      · exact Or.inl ⟨hr, by omega, fun _ _ _ ↦ by omega⟩
  have hframe (q : BitVec 64) (hq : Touch (fb m) 104 (· < 48) q) : FrameBytes m q := by
    obtain ⟨i, hi, hlt, rfl⟩ := hq
    have := g.fn
    exact inRange_off_self (by omega) (by unfold NativeRustcVm.NoWrap at this; omega)
  have hso1 : NativeRustcVm.SameOutside d.data.dmem d1.data.dmem
      (fun q ↦ Touch (t m) tstateBytes (fun j ↦ 368 ≤ j ∧ j < 384) q ∨ FrameBytes m q) :=
    SameOutside.mono hso (fun q h ↦ h.elim Or.inl (fun h ↦ Or.inr (hframe q h)))
  have hW1 : NativeRustcVm.SameOutside m.dmem d1.data.dmem (Writes m) :=
    fun q hq ↦ (hso1 q fun h ↦ hq (h.elim (fun h ↦ Or.inl (inRange_of_touch g.tn h))
      (fun h ↦ Or.inr (g.fstk h)))).trans (hW q hq)
  have hp32 : (off p 32).toNat = p.toNat + 32 := toNat_off (by omega)
  have hp' := wordAt_write hm1 (r := 1) (o := 368) (b := t m) (sz := 728) rfl (by native_decide) hwp
  change NativeRustcVm.WordAt _ (off (t m) 368) (UInt64.ofBitVec (32#64 + e.load 1 368 8)) at hp'
  rw [hlp, BitVec.add_comm] at hp'
  have hl' := wordAt_write hm1 (r := 1) (o := 376) (b := t m) (sz := 728) rfl (by native_decide) hwl
  have hlen : s.proof.length < 2 ^ 64 := by
    have := g.an; unfold NativeRustcVm.NoWrap at this; omega
  have hlv : (take32.eval e) = (s.proof.drop 32).length.toUInt64.toBitVec := by
    change 18446744073709551584#64 + reg d.data .rax = _
    rw [hax, List.length_drop]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec]
    change (18446744073709551584 + s.proof.length % 2 ^ 64) % 2 ^ 64 =
      (s.proof.length - 32) % 2 ^ 64
    omega
  rw [hlv, UInt64.ofBitVec_toBitVec] at hl'
  have hslice : SliceAt d1.data.dmem (off (t m) 368) a (s.proof.drop 32) := by
    refine ⟨off p 32, fun h ↦ by rw [h] at hp32; simp at hp32, hp',
      by rwa [off_off], ?_, ?_⟩
    · have hdrop := bytesAt_drop hb 32
      intro i hi
      have hi' : i < s.proof.length - 32 := by simpa only [List.length_drop] using hi
      have hin : NativeRustcVm.InRange a.addr a.size (off p 32 + BitVec.ofNat 64 i) := by
        rw [off_add, inRange_iff' g.an, toNat_off (by
          have := g.an; unfold NativeRustcVm.NoWrap at this; omega)]
        omega
      rw [hso1 _ (fun h ↦ h.elim
        (fun h ↦ not_inRange_of_apart g.ta g.tn g.an (inRange_of_touch g.tn h) hin)
        (fun h ↦ (g.stkApart (g.fstk h)).2 hin))]
      exact hdrop i hi
    · rw [List.length_drop, InArea, hp32]
      omega
  let a0 := wordAt s.proof 0
  let a1 := wordAt s.proof 8
  let a2 := wordAt s.proof 16
  let a3 := wordAt s.proof 24
  have l0 : e.load 2 0 8 = a0.toBitVec := load_ofMachine (o := 0) rfl (wordAt_of_bytesAt hb (by omega))
  have l1 : e.load 2 8 8 = a1.toBitVec := load_ofMachine (o := 8) rfl (wordAt_of_bytesAt hb (by omega))
  have l2 : e.load 2 16 8 = a2.toBitVec := load_ofMachine (o := 16) rfl (wordAt_of_bytesAt hb (by omega))
  have l3 : e.load 2 24 8 = a3.toBitVec := load_ofMachine (o := 24) rfl (wordAt_of_bytesAt hb (by omega))
  let x : EW := ⟨a0, a1, 0⟩
  have w0 := wordAt_write hm1 (r := 0) (o := 16) (b := fb m) (sz := 104) rfl (by native_decide) hw0
  have w1 := wordAt_write hm1 (r := 0) (o := 24) (b := fb m) (sz := 104) rfl (by native_decide) hw1
  have w2 := wordAt_write hm1 (r := 0) (o := 32) (b := fb m) (sz := 104) rfl (by native_decide) hw2
  have w40 := wordAt_write hm1 (r := 0) (o := 40) (b := fb m) (sz := 104) rfl (by native_decide) hw40
  change NativeRustcVm.WordAt _ (off (fb m) 16) (UInt64.ofBitVec (e.load 2 0 8)) at w0
  change NativeRustcVm.WordAt _ (off (fb m) 24) (UInt64.ofBitVec (e.load 2 8 8)) at w1
  change NativeRustcVm.WordAt _ (off (fb m) 40) (UInt64.ofBitVec (e.load 2 0 8)) at w40
  rw [l0, UInt64.ofBitVec_toBitVec] at w0 w40
  rw [l1, UInt64.ofBitVec_toBitVec] at w1
  have harg : NativeRustcVm.EWAt d1.data.dmem (off (fb m) 16) x :=
    ewAt_iff.mpr ⟨w0, by rwa [off_off], by rw [off_off]; exact w2⟩
  have hts1 := hts.with_proof (hm1.kept hwf) (fun _ h ↦ g.stkApart (g.fstk h)) hso1 hslice
  have h14' : reg d1.data .r14 = o m := (hm1.regs .r14 _ h14).trans ho
  have hbp' : reg d1.data .rbp = 1#64 := hm1.regs .rbp _ hbp
  have hbx' : reg d1.data .rbx = t m := (hm1.regs .rbx _ hbx).trans (eval_ptr rfl)
  have h15' : reg d1.data .r15 = a1.toBitVec := (hm1.regs .r15 _ h15).trans l1
  have h12' : reg d1.data .r12 = a2.toBitVec := (hm1.regs .r12 _ h12).trans l2
  have h13' : reg d1.data .r13 = a3.toBitVec := (hm1.regs .r13 _ h13).trans l3
  refine g.invoke hts1 hW1 hf1 ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl))
    ((hm1.regs .rsi _ hsi).trans (eval_ptr0 16)) (hm1.regs .rdx _ hdx) harg hpc1 (habs _ _)
    (fun d2 hpc2 hsv hf2 hts2 hlocal hW2 ↦ ?_)
  refine after_first hp g (a0 := a0) ?_ habs (hpc2.trans (by rw [Nat.add_assoc]; rfl)) hf2
    ((hsv.1 .r14 rfl).trans h14') ((hsv.1 .rbp rfl).trans hbp') ((hsv.1 .rbx rfl).trans hbx') ?_
    ((hsv.1 .r15 rfl).trans h15') ((hsv.1 .r12 rfl).trans h12') ((hsv.1 .r13 rfl).trans h13')
    hts2 (fun q hq ↦ (hW2 q hq).trans (hW1 q hq))
  · rw [readDigest_some hg hl]
    rfl
  · intro i hi
    have hi8 : i < 8 := by simpa only [NativeRustcVm.length_wordBytes] using hi
    have hq : NativeRustcVm.InRange (fb m) 104 (off (fb m) 40 + BitVec.ofNat 64 i) := by
      rw [off_add]
      have := g.fn
      exact inRange_off_self (by omega) (by unfold NativeRustcVm.NoWrap at this; omega)
    rw [hlocal _ hq]
    exact w40 i hi

/-- The native front digest reader consumes precisely four words, feeds two tagged scalars to
the sponge, and leaves the roots unchanged. -/
theorem readDigest_spec (hp : Placed code k)
    (habs : ∀ sp x, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWAbsorb.entryLabel)
      (AbsorbPre sp x) (AbsorbPost sp x))
    (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmX64.Vm.TStateReadDigest.entryLabel) (ReadDigestPre a s)
      (ReadDigestPost a s) := by
  rintro m ⟨hst, hrc, hts, htok, hout, hgot⟩
  obtain ⟨⟨htm, htn⟩, ⟨ham, han⟩, hta⟩ := hts.footprint
  let g : Geo a m := ⟨hst, hrc, htm, htn, han, hta, htok, hout, hgot⟩
  have hwf (d : MachineData) (hk : Kept m.dmem d.dmem) : (frameEnv m d 96 [(t m, 728)]).WF :=
    g.wf hk (by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact ⟨Mapped.keeps htm hk, htn⟩)
      (List.pairwise_pair.mpr (Apart.symm' g.tF))
  unfold NativeRustcVmX64.Vm.TStateReadDigest.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.TStateReadDigest.entry_at]
  have h0 := hwf m (fun _ h ↦ h)
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 h0 nofun
    (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, known_ptr rfl rfl, trivial⟩ trivial trivial trivial)
    fun d1 hm1 hpc1 ↦ ?_
  obtain ⟨hpro, hwr, hrs, hrd⟩ := after_eq run_b0 ▸ ok_b0
  have hf1 : Frame m 96 slots 8 d1.data := Frame.of_prologue Frame.entry h0 hm1 hpro slots_le (by native_decide)
  have hs : NativeRustcVm.SameOutside m.dmem d1.data.dmem (FrameBytes m) :=
    sameOutside_low h0 hm1 (r := 0) rfl (by native_decide) hwr
  have hts1 := g.frameTrace hts hf1.kept hs
  have hW1 : NativeRustcVm.SameOutside m.dmem d1.data.dmem (Writes m) :=
    SameOutside.mono hs (fun _ h ↦ Or.inr (g.fstk h))
  have hdi1 : reg d1.data .rdi = o m := hm1.regs .rdi _ hrd
  have hsi1 : reg d1.data .rsi = t m := (hm1.regs .rsi _ hrs).trans (eval_ptr rfl)
  simp only [PcOk] at hpc1
  sym_simp_at hpc1
  have hgr := hts.sponge.ground
  cases hg : s.sponge.ground with
  | some c =>
    rw [hg] at hgr
    have htag : (frameEnv m m 96 [(t m, 728)]).load 1 336 1 = 1#64 :=
      load1_of_tag (Or.inr rfl) hgr.1
    simp (config := {decide := true}) only [htag, ↓reduceIte] at hpc1
    exact finish_none hp g (readDigest_none (Or.inl (by simp [hg])))
      (hpc1.trans (hp.label label_2_at)) hf1 hdi1 hW1
  | none =>
    rw [hg] at hgr
    have htag : (frameEnv m m 96 [(t m, 728)]).load 1 336 1 = 0#64 :=
      load1_of_tag (Or.inl rfl) hgr
    simp (config := {decide := true}) only [htag, ↓reduceIte] at hpc1
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 (hwf _ hf1.kept) nofun
      (hpc1.trans (by rw [Nat.add_assoc]; rfl))
      (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf1.rsp_eval, known_ptr rfl hsi1, trivial⟩ trivial trivial trivial)
      fun d2 hm2 hpc2 ↦ ?_
    obtain ⟨hmid, hmem, hrax, hrsi, hrdi⟩ := after_eq run_b1 ▸ ok_b1
    have hf2 : Frame m 96 slots 8 d2.data := Frame.of_block hf1 (hwf _ hf1.kept) hm2 hmid slots_le
    have hd2 : d2.data.dmem = d1.data.dmem := hm2.dmem_eq (hwf _ hf1.kept) hmem
    have hsi2 : reg d2.data .rsi = t m := (hm2.regs .rsi _ hrsi).trans (eval_ptr rfl)
    have hdi2 : reg d2.data .rdi = o m := (hm2.regs .rdi _ hrdi).trans hdi1
    obtain ⟨p, hp0, hpw, hlw, hb, ha⟩ := hts1.proof
    have hlen : s.proof.length < 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos s.proof.length with h | h
      · omega
      · have hp' : 0 < p.toNat := Nat.pos_of_ne_zero (fun hh ↦ hp0 (BitVec.eq_of_toNat_eq hh))
        have := ha h; have := g.an; unfold NativeRustcVm.NoWrap at *; omega
    have hlv : (frameEnv m d1.data 96 [(t m, 728)]).load 1 376 8 =
        s.proof.length.toUInt64.toBitVec := by
      rw [off_off] at hlw
      exact load_ofMachine (o := 376) rfl hlw
    have hax2 : reg d2.data .rax = s.proof.length.toUInt64.toBitVec :=
      (hm2.regs .rax _ hrax).trans hlv
    have hnat : s.proof.length.toUInt64.toBitVec.toNat = s.proof.length := by
      rw [UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlen]
    have hlt : s.proof.length.toUInt64.toBitVec.ult 31#64 = decide (s.proof.length < 31) := by
      simp only [BitVec.ult, hnat]; rfl
    have heq : (s.proof.length.toUInt64.toBitVec == 31#64) = decide (s.proof.length = 31) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, hnat]
      rfl
    have htest : (decide (s.proof.length < 31) || decide (s.proof.length = 31)) =
        decide (s.proof.length < 32) := by
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
      omega
    simp only [PcOk] at hpc2
    sym_simp_at hpc2
    simp only [hlv, hlt, heq, htest] at hpc2
    have hW2 : NativeRustcVm.SameOutside m.dmem d2.data.dmem (Writes m) := hd2.symm ▸ hW1
    by_cases hshort : s.proof.length < 32
    · simp only [hshort, decide_true, ↓reduceIte] at hpc2
      exact finish_none hp g (readDigest_none (Or.inr hshort))
        (hpc2.trans (hp.label label_2_at)) hf2 hdi2 hW2
    · simp only [hshort, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
      exact parse_some hp g hg (by omega) habs (hpc2.trans (by rw [Nat.add_assoc]; rfl))
        hf2 hdi2 hsi2 hax2 (hd2.symm ▸ hts1) hW2

end

end NativeRustcVmX64.Transcript.ReadDigest
