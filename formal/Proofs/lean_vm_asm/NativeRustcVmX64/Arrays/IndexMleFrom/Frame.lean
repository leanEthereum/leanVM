module

public import NativeRustcVmX64.Arrays.IndexMleFrom.Exec
public import NativeRustcVmX64.Bus.GkrCommon
public import NativeRustcVm.Arrays.ReadLemmas
public meta import NativeRustcVmX64.Arrays.IndexMleFrom.Exec

namespace NativeRustcVmX64.Arrays.IndexMleFrom

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Bus.Gkr (Fr)
open NativeRustcVm.Transcript (off off_zero off_off off_add toNat_off Mapped.keeps inRange_off_self)
open NativeRustcVm (EWAt)

@[expose] public section

abbrev N := indexMleFromStack
abbrev fb (m : MachineData) := stackBelow m F
abbrev out (m : MachineData) := reg m .rdi
abbrev scratch (m : MachineData) := reg m .rsi
abbrev point (m : MachineData) := reg m .rdx
abbrev len (m : MachineData) := (reg m .rcx).toNat
abbrev stk (m : MachineData) := NativeRustcVm.InRange (stackBelow m N) N
abbrev dsts (m : MachineData) (p : BitVec 64) : Prop :=
  NativeRustcVm.InRange (out m) 24 p ∨ NativeRustcVm.InRange (scratch m) 24 p
abbrev St (m : MachineData) (o : Nat) (d : MachineData) := Fr m F N slots (dsts m) o d

structure Geo (m : MachineData) : Prop where
  stack : StackOk m N
  pts : SliceOk m (point m) (reg m .rcx) N
  dst : EWArgOk m (out m) N
  tmp : EWArgOk m (scratch m) N
  dstTmp : Apart (out m) 24 (scratch m) 24
  dstPts : Apart (out m) 24 (point m) (24 * len m)
  tmpPts : Apart (scratch m) 24 (point m) (24 * len m)

end

public section

variable {m d d' : MachineData}

theorem geo (h : IndexMleFromPre m) : Geo m := by
  obtain ⟨hs, hp, ho, hop, hg, hgs, hog, hgp⟩ := h
  exact ⟨hs, hp, ⟨ho.1.1, ho.1.2, ho.2⟩, ⟨hg.1, hg.2, hgs⟩, hog, hop, hgp⟩

theorem frame_le : F ≤ N := by native_decide
theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ F := by native_decide
theorem slots_hi : ∀ p ∈ slots, 64 ≤ p.1 := by native_decide
theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide

theorem Geo.frame_in (g : Geo m) {q : BitVec 64} (h : NativeRustcVm.InRange (fb m) F q) : stk m q :=
  inRange_frame_stack g.stack.2.1 g.stack.1 frame_le h

theorem Geo.outside_frame (g : Geo m) {q : BitVec 64} (hq : dsts m q) :
    ¬NativeRustcVm.InRange (fb m) (F + 8) q := by
  rcases hq with hq | hq
  · exact NativeRustcVm.Apart.not_inRange (apart_frame g.dst.2.2 g.stack.1 frame_le)
      g.dst.2.1 (frame_noWrap g.stack frame_le) hq
  · exact NativeRustcVm.Apart.not_inRange (apart_frame g.tmp.2.2 g.stack.1 frame_le)
      g.tmp.2.1 (frame_noWrap g.stack frame_le) hq

theorem Geo.wf (g : Geo m) (hk : Kept m.dmem d.dmem) {rs : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hr : ∀ r ∈ rs, Readable m r.1 r.2) (ha : ∀ r ∈ rs, OffStack m r.1 r.2 N)
    (hp : rs.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) :
    (frameEnv m d F rs (fun _ ↦ 0) ret).WF :=
  frame_wf ⟨Mapped.keeps (frame_mapped g.stack frame_le) hk, frame_noWrap g.stack frame_le⟩
    (fun r hm ↦ ⟨Mapped.keeps (hr r hm).1 hk, (hr r hm).2⟩)
    (.cons (fun r hm ↦ Apart.symm' (apart_frame (ha r hm) g.stack.1 frame_le)) hp)

theorem Geo.wfOut (g : Geo m) (hk : Kept m.dmem d.dmem) {ret : BitVec 64} :
    (frameEnv m d F [(out m, 24)] (fun _ ↦ 0) ret).WF :=
  g.wf hk (fun r hr ↦ by rw [List.mem_singleton] at hr; subst r; exact ⟨g.dst.1, g.dst.2.1⟩)
    (fun r hr ↦ by rw [List.mem_singleton] at hr; subst r; exact g.dst.2.2) (List.pairwise_singleton _ _)

theorem Geo.wfGen (g : Geo m) (hk : Kept m.dmem d.dmem) {ret : BitVec 64} :
    (frameEnv m d F [(scratch m, 24)] (fun _ ↦ 0) ret).WF :=
  g.wf hk (fun r hr ↦ by rw [List.mem_singleton] at hr; subst r; exact ⟨g.tmp.1, g.tmp.2.1⟩)
    (fun r hr ↦ by rw [List.mem_singleton] at hr; subst r; exact g.tmp.2.2) (List.pairwise_singleton _ _)

theorem Geo.wfBoth (g : Geo m) (hk : Kept m.dmem d.dmem) {ret : BitVec 64} :
    (frameEnv m d F [(out m, 24), (scratch m, 24)] (fun _ ↦ 0) ret).WF := by
  refine g.wf hk ?_ ?_ (List.pairwise_pair.mpr g.dstTmp)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨g.dst.1, g.dst.2.1⟩
    · exact ⟨g.tmp.1, g.tmp.2.1⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact g.dst.2.2
    · exact g.tmp.2.2

theorem matchMid [Labels] (h : St m 8 d) {ret : BitVec 64} :
    Match (frameEnv m d F [] (fun _ ↦ 0) ret) mid d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨h.frame.rsp_eval, trivial⟩ trivial trivial trivial

theorem matchGen [Labels] (h : St m 8 d) (hb : reg d .rbx = scratch m) {ret : BitVec 64} :
    Match (frameEnv m d F [(scratch m, 24)] (fun _ ↦ 0) ret) genS d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.frame.rsp_eval, trivial⟩ trivial trivial
    ⟨by show reg d .rbx = scratch m + 0#64; rw [hb, BitVec.add_zero], trivial⟩

theorem matchBoth [Labels] (h : St m 8 d) (hh : reg d .r14 = out m) (hb : reg d .rbx = scratch m) {ret : BitVec 64} :
    Match (frameEnv m d F [(out m, 24), (scratch m, 24)] (fun _ ↦ 0) ret) storeS d :=
  match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨h.frame.rsp_eval, trivial⟩ trivial trivial
    ⟨by show reg d .r14 = out m + 0#64; rw [hh, BitVec.add_zero],
      by show reg d .rbx = scratch m + 0#64; rw [hb, BitVec.add_zero], trivial⟩

theorem Geo.localArg (g : Geo m) (fr : St m 0 d) {C o : Nat} (hc : F + C ≤ N)
    (ho : 8 ≤ o) (hh : o + 24 ≤ F) : EWArgOk d (off (fb m) o) C := by
  have hn := frame_noWrap g.stack frame_le
  have hsp : rspOf d = fb m := by rw [fr.frame.sp, off_zero]
  have hs := g.stack.1
  have htop := g.stack.2.1
  have hfb := stackBelow_toNat (m := m) (n := F) (frame_le.trans hs)
  have hcal : (stackBelow d C).toNat = (rspOf m).toNat - (F + C) := by
    rw [stackBelow_callee hsp (hc.trans hs), stackBelow_toNat (hc.trans hs)]
  have hj : (off (fb m) o).toNat = (rspOf m).toNat - F + o := by
    rw [toNat_off (by rw [hfb]; omega), hfb]
  refine ⟨mapped_off (Mapped.keeps (frame_mapped g.stack frame_le) fr.frame.kept) (by omega),
    by show _ ≤ _; rw [hj]; omega, .inr (by rw [hj, hcal]; omega)⟩

theorem Geo.inputArg (g : Geo m) (fr : St m 0 d) {C : Nat} (hc : F + C ≤ N)
    {b : BitVec 64} (hr : Readable m b 24) (ha : OffStack m b 24 N) : EWArgOk d b C := by
  have hsp : rspOf d = fb m := by rw [fr.frame.sp, off_zero]
  exact ⟨Mapped.keeps hr.1 fr.frame.kept, hr.2, apart_callee ha hsp g.stack.1 hc⟩

theorem Geo.pointArg (g : Geo m) {i : Nat} (hi : i < len m) :
    Readable m (off (point m) (24 * i)) 24 ∧ OffStack m (off (point m) (24 * i)) 24 N := by
  have hw := g.pts.1.2
  change (point m).toNat + 24 * len m ≤ 2 ^ 64 at hw
  have hofs := toNat_off (b := point m) (j := 24 * i) (by omega)
  have hsize : 24 * i + 24 ≤ 24 * (reg m .rcx).toNat := by change _ ≤ 24 * len m; omega
  refine ⟨⟨mapped_off g.pts.1.1 hsize, by show _ ≤ _; rw [hofs]; omega⟩, ?_⟩
  have hp := g.pts.2
  change (point m).toNat + 24 * len m ≤ (stackBelow m N).toNat ∨
    (stackBelow m N).toNat + (N + 8) ≤ (point m).toNat at hp
  show _ ∨ _
  rw [hofs]
  omega

theorem Geo.keepEW (g : Geo m) {b : BitVec 64} {x : NativeVm.Model.EW}
    (hr : NoWrap b 24) (ha : OffStack m b 24 N)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (stk m)) (hv : EWAt d.dmem b x) : EWAt d'.dmem b x := by
  refine NativeRustcVm.Transcript.bytesAt_congr hv fun j hj ↦ hs _ (fun hq ↦ ?_)
  rw [NativeRustcVm.length_ewBytes] at hj
  exact NativeRustcVm.Apart.not_inRange_add ha hr (noWrap_stackBelow g.stack) hj (inRange_mono hq (by omega))

theorem Geo.callee_in (g : Geo m) (fr : St m 0 d) {C : Nat} (hc : F + C ≤ N) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (stackBelow d C) C q) : stk m q := by
  have hsp : rspOf d = fb m := by rw [fr.frame.sp, off_zero]
  exact (inRange_callee hsp g.stack.2.1 g.stack.1 hc hq).1

/-- Setup blocks may write the stack and sret, never the generator or point. -/
theorem Geo.writtenPair [Labels] (g : Geo m) {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    (wf : (frameEnv m d F ((out m, 24) :: rs) (fun _ ↦ 0) ret).WF)
    (hw : ∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ F) ∨ (w.r = 1 ∧ w.off + w.n ≤ 24))
    {q : BitVec 64} (hq : Written (frameEnv m d F ((out m, 24) :: rs) (fun _ ↦ 0) ret) S q) :
    NativeRustcVm.InRange (fb m) F q ∨ NativeRustcVm.InRange (out m) 24 q := by
  obtain ⟨w, hw', b, n, hb, j, hj, hj', rfl⟩ := written_off wf hq
  rcases hw w hw' with ⟨hr, hlim⟩ | ⟨hr, hlim⟩
  · rw [hr] at hb; cases hb
    have hn : (fb m).toNat + (F + 8) ≤ 2 ^ 64 := frame_noWrap g.stack frame_le
    exact .inl (inRange_off_self (by omega) (by omega))
  · rw [hr] at hb; cases hb
    have hn := g.dst.2.1
    exact .inr (inRange_off_self (by omega) (by omega))

theorem count_beq_zero {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = decide (n = 0) := by
  have he := NativeRustcVmX64.Arrays.beq_ofNat (BitVec.ofNat 64 n) (c := 0) (by native_decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at he
  exact he

section
variable [Host]

/-- A cubic call whose output is in the caller's frame, not either external slot. -/
theorem callLocal (g : Geo m) {st : MachineState} (fr : St m 0 st.data) {C o : Nat}
    (hc : F + C ≤ N) (ho : o + 24 ≤ 64) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    {l : Label} (hspec : Spec (Labels.label l) P Q) {next : Int64}
    (hpc : st.pc = Labels.label l ∧ retOf st.data = next) (hpre : P st.data)
    (hpost : ∀ d', Q st.data d' → Changes st.data d' C (off (fb m) o) 24 ∧ Saved st.data d')
    {R : MachineState → Prop}
    (cont : ∀ d', St m 8 d' → Q st.data d' → NativeRustcVm.SameOutside st.data.dmem d'.dmem (stk m) →
      (∀ r, calleeSaved r = true → reg d' r = reg st.data r) →
      Eventually (step1 Host.exe) R ⟨d', next⟩) : Eventually (step1 Host.exe) R st := by
  refine Fr.call g.stack frame_le (c := 0) (lo := o) (len := 24) (by omega) (by simpa using hc)
    (fun p hp ↦ ⟨Nat.zero_le _, ho.trans (slots_hi p hp), slots_le p hp⟩) (ho.trans (by native_decide))
    (fun _ hq ↦ g.outside_frame hq) (fun _ hq ↦ .inr hq) hspec fr hpc hpre
    (fun d' hq ↦ ⟨NativeRustcVm.SameOutside.mono (hpost d' hq).1 (fun _ hh ↦ hh.symm), (hpost d' hq).2⟩)
    fun d' fr' hq hs hsv ↦ ?_
  exact cont d' fr' hq (hs.mono fun _ hq ↦ hq.elim (g.callee_in fr hc)
    (fun hq ↦ g.frame_in (inRange_of_off ((frame_noWrap g.stack frame_le).mono (by omega)) (ho.trans (by native_decide)) hq))) hsv

end
end

end NativeRustcVmX64.Arrays.IndexMleFrom
