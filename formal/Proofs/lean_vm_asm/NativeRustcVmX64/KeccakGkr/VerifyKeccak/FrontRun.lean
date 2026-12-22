module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Exit
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.CallGeometry
public import NativeRustcVmX64.Arrays.Common

/-! Frame, stack arguments and call transport for the Keccak entry blocks. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeRustcVmX64.Vm.VerifyKeccak NativeVm.Model NativeRustcVmX64.KeccakGkr
open NativeRustcVm (Region WordAt InAny)
open NativeRustcVm.Transcript (off off_add off_zero toNat_off inRange_iff' inRange_off_self bytesAt_congr)

@[expose] public section

abbrev frontEnv (m d : MachineData) (rs : List (BitVec 64 × Nat)) (ret : BitVec 64 := 0) :=
  frameEnv m d frameSize rs (fun _ ↦ 0) ret

abbrev argRest (m : MachineData) : List (BitVec 64 × Nat) := [((argsRegion m 2).addr, 16)]
abbrev fLocal (m : MachineData) (o n : Nat) : Region := ⟨off (frontBase m) o, n⟩

end

public section

variable {m d d' : MachineData} {a : Region} {s : TState} {inst values : Array EW} {o : Nat}

theorem frame_le : frameSize ≤ verifyKeccakStack := front_frame_le
theorem front_slots_low : ∀ p ∈ frontSlots, 3616 ≤ p.1 := by native_decide
theorem front_slots_saved : ∀ p ∈ frontSlots, calleeSaved p.2 = true := by native_decide

theorem frontNoWrap (h : StackOk m verifyKeccakStack) : NativeRustcVm.NoWrap (frontBase m) (frameSize + 8) :=
  frame_noWrap h frame_le

theorem front_sp (hf : FrontBody m o d) (ho : o ≤ frameSize) :
    rspOf d = stackBelow m (frameSize - o) := hf.fr.sp.trans (off_stackBelow ho)

section
variable [Labels]

theorem geom (h : VerifyKeccakPre a s inst values m) (hf : FrontBody m o d) {n : Nat}
    (ho : o ≤ frameSize) (hn : frameSize - o + n ≤ verifyKeccakStack) :
    CallGeometry (s := s) m d a inst values n o := ⟨hf, h, front_sp hf ho, hn⟩

/-- The complete frame and the caller's three stack arguments, for any memory keeping the caller's. -/
theorem frontWfArgsKept (h : VerifyKeccakPre a s inst values m) (hk : Kept m.dmem d.dmem) {ret : BitVec 64} :
    (frontEnv m d (argRest m) ret).WF := by
  let r := argsRegion m 2
  have hr : r ∈ outerReads m a inst values := by simp [r, outerReads]
  have hA := outer_areas h
  have hok := Areas.ok hA (List.mem_append_right _ hr)
  have hap := within_apart (r := ⟨frontBase m, frameSize + 8⟩)
    (p := outerStack m) (r' := r) (p' := r) (by
      have hs := h.1.1
      have := frame_le
      change (stackBelow m verifyKeccakStack).toNat ≤ (frontBase m).toNat ∧
        (frontBase m).toNat + (frameSize + 8) ≤ (stackBelow m verifyKeccakStack).toNat + (verifyKeccakStack + 8)
      rw [stackBelow_toNat hs, stackBelow_toNat (Nat.le_trans frame_le hs)]
      exact ⟨by omega, by omega⟩) (within_self r) (Areas.stack_read hA hr)
  exact frame_wf ⟨NativeRustcVm.Transcript.Mapped.keeps (frame_mapped h.1 frame_le) hk, frame_noWrap h.1 frame_le⟩
    (fun x hx ↦ by
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨NativeRustcVm.Transcript.Mapped.keeps hok.1 hk, hok.2⟩) (List.pairwise_pair.mpr hap)

/-- The complete frame and the caller's three stack arguments. -/
theorem frontWfArgs (h : VerifyKeccakPre a s inst values m) (hf : FrontBody m o d) {ret : BitVec 64} :
    (frontEnv m d (argRest m) ret).WF :=
  frontWfArgsKept h hf.fr.kept

theorem arg_alias {ret : BitVec 64} (i : Nat) :
    (Sym.ptr 0 ((3672 + 8 * i : Nat) : Int)).eval (frontEnv m d (argRest m) ret) =
      (frontEnv m d (argRest m) ret).base 1 + BitVec.ofInt 64 ((8 * i : Nat) : Int) := by
  rw [eval_ptr0, show 3672 + 8 * i = frameSize + (8 + 8 * i) by simp only [frameSize]; omega, frame_add]
  show _ = rspOf m + 8#64 + _
  rw [BitVec.add_assoc, BitVec.ofInt_natCast, ← BitVec.ofNat_add]

theorem frontMatchArgs (hf : FrontBody m bodyOff d) {ret : BitVec 64} :
    Match (frontEnv m d (argRest m) ret) argsS d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.fr.rsp_eval, trivial⟩ trivial trivial
    ⟨arg_alias 0, arg_alias 1, trivial⟩

theorem frontMatchBody (hf : FrontBody m bodyOff d) {ret : BitVec 64} :
    Match (frontEnv m d [] ret) bodyS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hf.fr.rsp_eval, trivial⟩ trivial trivial trivial

theorem frontLoadArgOf (h : VerifyKeccakPre a s inst values m)
    (hsame : NativeRustcVm.Layout.Same m.dmem d.dmem (argsRegion m 2).addr (argsRegion m 2).size) {ret : BitVec 64}
    {i : Nat} (hi : i < 2) (extra : List (BitVec 64 × Nat) := []) :
    (frontEnv m d (argRest m ++ extra) ret).load 1 (8 * i) 8 = stackArg m i := by
  let r := argsRegion m 2
  have hm : NativeRustcVm.Mapped m.dmem (off r.addr (8 * i)) 8 :=
    mapped_off h.2.1.1 (by omega)
  have hw := NativeRustcVm.wordAt_of_mapped hm
  have hw' : WordAt d.dmem (off r.addr (8 * i)) (NativeRustcVm.wordOf m.dmem (off r.addr (8 * i))) :=
    bytesAt_congr hw (fun j hj ↦ by
      rw [NativeRustcVm.length_wordBytes] at hj
      rw [off_add]
      exact hsame _ (by show 8 * i + j < 16; omega))
  rw [load_of_wordAt (w := NativeRustcVm.wordOf m.dmem (off r.addr (8 * i))) hw']
  unfold stackArg
  congr 2
  show rspOf m + 8#64 + BitVec.ofNat 64 (8 * i) = _
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]

theorem frontLoadArg (h : VerifyKeccakPre a s inst values m) (hf : FrontBody m o d) {ret : BitVec 64}
    {i : Nat} (hi : i < 2) (extra : List (BitVec 64 × Nat) := []) :
    (frontEnv m d (argRest m ++ extra) ret).load 1 (8 * i) 8 = stackArg m i :=
  frontLoadArgOf h (front_read h hf (r := argsRegion m 2) (by simp [outerReads])) hi extra

/-- A symbolic block's writes in a local offset interval. -/
theorem frontBlockSame {S : SState} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hwf : (frontEnv m d rs ret).WF) (hm : Match (frontEnv m d rs ret) S d')
    {lo hi : Nat} (hlh : lo ≤ hi) (hhi : hi ≤ frameSize + 8)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) :
    NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (off (frontBase m) lo) (hi - lo)) := by
  intro q hq
  apply hm.get?_mem0 hwf
  intro hwr
  obtain ⟨w, hw', b, sz, hb, j, hj1, hj2, rfl⟩ := written_off hwf hwr
  obtain ⟨hr, hlo, hhi'⟩ := hw w hw'
  rw [hr] at hb
  obtain ⟨rfl, rfl⟩ : b = frontBase m ∧ sz = frameSize + 8 := by simpa only [Env.ofMachine_regions,
    List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] using hb.symm
  apply hq
  rw [show j = lo + (j - lo) by omega, ← off_add]
  have hn := hwf.noWrap 0 (frontBase m) (frameSize + 8) hb
  exact inRange_off_self (by omega) (by omega)

theorem matchedReg {E : Env} {T : SState} (hm : Match E T d)
    {r : Reg64} {v : Sym} (h : T.reg r = some v) : reg d r = v.eval E :=
  hm.regs r v h

omit [Labels] in
theorem frameWithin (hst : StackOk m verifyKeccakStack) :
    Within ⟨frontBase m, frameSize + 8⟩ (outerStack m) := by
  have hs := hst.1
  have := frame_le
  change (stackBelow m verifyKeccakStack).toNat ≤ (frontBase m).toNat ∧
    (frontBase m).toNat + (frameSize + 8) ≤ (stackBelow m verifyKeccakStack).toNat + (verifyKeccakStack + 8)
  rw [stackBelow_toNat hs, stackBelow_toNat (Nat.le_trans frame_le hs)]
  exact ⟨by omega, by omega⟩

omit [Labels] in
theorem localWithin (hst : StackOk m verifyKeccakStack) {j n : Nat} (hj : j < frameSize + 8)
    (hn : j + n ≤ frameSize + 8) : Within (fLocal m j n) (outerStack m) := by
  have h := within_off (frontNoWrap hst) hj hn
  have hx := frameWithin hst
  exact ⟨hx.1.trans h.1, h.2.trans hx.2⟩

/-- The callee writes only the verifier's output regions, the locals below the saved registers,
or its nested stack. -/
theorem frontCallBody {n : Nat} (g : CallGeometry (s := s) m d a inst values n o) (ho : o ≤ 3616)
    {ws : List Region}
    (hw : ∀ r ∈ ws, Within r (fLocal m 0 3616) ∨ ∃ p ∈ frontWrites m, Within r p)
    (hso : Writes d d' n ws) (hsv : Saved d d') (hsp : rspOf d' = rspOf d + 8#64) :
    FrontBody m (o + 8) d' := by
  have hS := g.outer.1
  have hs := hS.1
  have hr := hS.2.1
  have hb : (frontBase m).toNat = (rspOf m).toNat - frameSize :=
    stackBelow_toNat (Nat.le_trans frame_le hs)
  have hd : (rspOf d).toNat = (rspOf m).toNat - (frameSize - o) := by
    rw [g.sp, stackBelow_toNat (by have := g.bound; omega)]
  have hsd := g.stack.1
  have hsB := stackBelow_toNat hsd
  have hk : NativeRustcVm.NoWrap (stackBelow d n) n := by unfold NativeRustcVm.NoWrap; rw [hsB]; omega
  have hk' : NativeRustcVm.NoWrap (frontBase m) 3616 :=
    NativeRustcVm.NoWrap.mono (frontNoWrap hS) (by show 3616 ≤ 3672; native_decide)
  have h_outer := frame_noWrap hS (Nat.le_refl _)
  have hA := outer_areas g.outer
  have hstack : ∀ q, NativeRustcVm.InRange (stackBelow d n) n q →
      NativeRustcVm.InRange (stackBelow m verifyKeccakStack) verifyKeccakStack q := by
    intro q hq
    have hno : NativeRustcVm.NoWrap (stackBelow m verifyKeccakStack) verifyKeccakStack :=
      NativeRustcVm.NoWrap.mono h_outer (Nat.le_add_right _ _)
    rw [inRange_iff' hk, hsB, hd] at hq
    rw [inRange_iff' hno, stackBelow_toNat hs]
    have := g.bound
    omega
  have cover : ∀ q, InAny (⟨stackBelow d n, n⟩ :: ws) q →
      InAny (frontWrites m) q ∨ NativeRustcVm.InRange (stackBelow m verifyKeccakStack) verifyKeccakStack q := by
    intro q hq
    obtain ⟨r, hr', hq'⟩ := hq
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact .inr (hstack _ hq')
    · rcases hw r hr' with hloc | ⟨p, hp, hpart⟩
      · have : NativeRustcVm.NoWrap (fLocal m 0 3616).addr 3616 := by simpa only [fLocal, off_zero] using hk'
        have hq'' := within_range hloc this hq'
        simp only [Region.Holds, off_zero] at hq''
        exact .inr (inRange_frame_stack hr hs frame_le (inRange_mono' hq'' (by show 3616 ≤ 3664; native_decide)))
      · exact .inl ⟨p, hp, within_range hpart (Areas.ok hA (List.mem_append_left _ hp)).2 hq'⟩
  have protect : ∀ j, 3616 ≤ j → j < frameSize + 8 →
      ¬ InAny (⟨stackBelow d n, n⟩ :: ws) (off (frontBase m) j) := by
    intro j hj hj' hq
    have ha := off_fb_toNat hS frame_le hj'
    obtain ⟨r, hr', hq'⟩ := hq
    rcases List.mem_cons.mp hr' with rfl | hr'
    · change NativeRustcVm.InRange (stackBelow d n) n _ at hq'
      rw [inRange_iff' hk, hsB, hd, ha] at hq'
      omega
    · rcases hw r hr' with hloc | ⟨p, hp, hpart⟩
      · have : NativeRustcVm.NoWrap (fLocal m 0 3616).addr 3616 := by simpa only [fLocal, off_zero] using hk'
        have hq'' := within_range hloc this hq'
        change NativeRustcVm.InRange (off (frontBase m) 0) 3616 _ at hq''
        rw [off_zero, inRange_iff' hk', hb, ha] at hq''
        omega
      · have hn := (Areas.ok hA (List.mem_append_left _ hp)).2
        have hin := within_range hpart hn hq'
        apply NativeRustcVm.Apart.not_inRange (Areas.apart_stack hA hp) hn h_outer hin
        rw [inRange_iff' h_outer, stackBelow_toNat hs, ha]
        have := frame_le
        omega
  refine ⟨NativeRustcVmX64.KeccakGkr.Frame.call_at g.frame.fr hsv hsp hso (fun p hp i hi ↦
    protect _ (by have := front_slots_low p hp; omega) (by have := front_slots_le p hp; omega))
    (fun j hj ↦ protect _ (by show 3616 ≤ 3664 + j; omega) (by omega)), ?_⟩
  exact fun q hq ↦ (hso q (fun h ↦ hq (cover q h))).trans (g.frame.same q hq)

end

section
variable [Host] {k : Nat} {Q : MachineState → Prop}

/-- Run one placed block and preserve the body, while retaining the exact symbolic post-state. -/
theorem frontBlock (hp : Placed code k) (hst : StackOk m verifyKeccakStack) (hf : FrontBody m o d)
    {j : Nat} {ds : List Directive} {S T : SState} {x : Exit} (hi : ds.IsInfixAt code j) (hn : ds ≠ [])
    (hx : exec ds S = some (T, x)) {rs : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hwf : (frontEnv m d rs ret).WF) (hm : Match (frontEnv m d rs ret) S d)
    (hret : ∀ l, x = .call l → ret = (Host.addrOf (k + (j + ds.length))).toBitVec)
    {o' : Nat} (hmid : MidOk frameSize o' frontSlots T = true)
    (hw : ∀ w ∈ T.mem, w.r = 0 ∧ w.off + w.n ≤ frameSize)
    (cont : ∀ st, FrontBody m o' st.data → Match (frontEnv m d rs ret) T st.data →
      PcOk (frontEnv m d rs ret) x (Host.addrOf (k + (j + ds.length))) st →
      Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + j)⟩ := by
  refine exec_then (hi.trans hp.1 hn) hx hwf (fun l hl ↦ ?_) hm ?_
  · show ret = (Host.addrOf (k + j + ds.length)).toBitVec
    rw [Nat.add_assoc]
    exact hret l hl
  intro st hm' hpc
  exact cont st (hf.of_block_frame hst frame_le hwf hm' hmid front_slots_le hw) hm'
    (by simpa only [Nat.add_assoc] using hpc)

end

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak
