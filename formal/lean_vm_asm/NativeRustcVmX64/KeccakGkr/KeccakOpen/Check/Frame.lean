module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Check.Exec
public import NativeRustcVmX64.Whir.MathFrame
public import NativeRustcVmX64.Bus.Common

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model
open NativeRustcVm (Region)

@[expose] public section

abbrev checkEnv [Labels] (m0 d : MachineData) (rest : List (BitVec 64 × Nat)) (ret : BitVec 64) : Env :=
  frameEnv m0 d F rest (fun _ ↦ 0) ret

/-- The arithmetic tail touches only its stack, and only the lower local words of the frame. -/
structure CheckKeep (m0 : MachineData) (lo : Nat) (d d' : MachineData) : Prop where
  same : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (stackBelow m0 N) N)
  localWord : ∀ j, lo ≤ j → j < F + 8 → d'.dmem.get? (off (fbA m0) j) = d.dmem.get? (off (fbA m0) j)
  kept : Kept d.dmem d'.dmem

end

public section

variable {m0 d d' d'' : MachineData} {lo : Nat}

theorem CheckKeep.trans (h : CheckKeep m0 lo d d') (h' : CheckKeep m0 lo d' d'') : CheckKeep m0 lo d d'' :=
  ⟨fun q hq ↦ (h'.same q hq).trans (h.same q hq),
    fun j hj hj' ↦ (h'.localWord j hj hj').trans (h.localWord j hj hj'), kept_trans h.kept h'.kept⟩

theorem CheckKeep.mono {lo' : Nat} (h : CheckKeep m0 lo d d') (hle : lo ≤ lo') : CheckKeep m0 lo' d d' :=
  ⟨h.same, fun j hj ↦ h.localWord j (hle.trans hj), h.kept⟩

theorem CheckKeep.word (h : CheckKeep m0 lo d d') {o : Nat} {w : BitVec 64} (hlo : lo ≤ o + 8)
    (hhi : o + 16 ≤ F + 8) (hw : frameWord m0 d o w) : frameWord m0 d' o w := by
  refine bytesAt_congr hw fun i hi ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at hi
  rw [off_add]
  exact h.localWord _ (by omega) (by omega)

theorem CheckKeep.bytes (h : CheckKeep m0 lo d d') (hst : StackOk m0 N)
    {p : BitVec 64} {B : List UInt8} {n : Nat} (hB : NativeRustcVm.BytesAt d.dmem p B)
    (hn : B.length ≤ n) (hw : NativeRustcVm.NoWrap p n) (ha : OffStack m0 p n N) :
    NativeRustcVm.BytesAt d'.dmem p B := by
  refine bytesAt_congr hB fun i hi ↦ h.same _ fun hq ↦ ?_
  exact NativeRustcVm.Apart.not_inRange_add ha hw (noWrap_stackBelow hst) (lt_of_lt_of_le hi hn)
    (inRange_mono hq (by omega))

theorem check_sliceOk {a n : BitVec 64} {S : Nat} (hst : StackOk m0 N)
    (hb : BodyAt m0 0 d) (hS : F + S ≤ N) (hr : SliceOk m0 a n N) : SliceOk d a n S :=
  ⟨⟨Mapped.keeps hr.1.1 hb.fr.kept, hr.1.2⟩,
    apart_callee hr.2 (by simpa only [off_zero] using hb.fr.sp) hst.1 hS⟩

theorem check_region {rs : List Region} {p n : Nat} {sz : Nat}
    {base : BitVec 64} {ws : List Region} (h : Areas m0 N ws rs)
    (hr : (⟨base, sz⟩ : Region) ∈ ws ∨ (⟨base, sz⟩ : Region) ∈ rs)
    (hle : p + 16 * n ≤ sz) (hn : n < 2 ^ 64) : SliceOk m0 (off base p) (BitVec.ofNat 64 n) N := by
  have hok := Areas.ok h (List.mem_append.mpr hr)
  have hap : OffStack m0 base sz N := hr.elim (Areas.apart_stack h) (fun hr ↦ (Areas.stack_read h hr).symm)
  have hn' : (BitVec.ofNat 64 n).toNat = n := toNat_ofNat_lt hn
  unfold SliceOk
  rw [hn']
  exact ⟨Whir.Readable.sub hok hle, Whir.OffStack.sub hap hok.2 hle⟩

variable [Labels]

theorem check_load {rest : List (BitVec 64 × Nat)} {ret v : BitVec 64} {o : Nat}
    (h : frameWord m0 d o v) : (checkEnv m0 d rest ret).load 0 (o + 8) 8 = v := by
  rw [load_ofMachine (r := 0) (n := F + 8) (b := fbA m0) rfl h, UInt64.toBitVec_ofBitVec]

theorem check_match {ret : BitVec 64} (hb : Body m0 d) : Match (checkEnv m0 d [] ret) checkS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial

theorem check_write_low {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    (hst : StackOk m0 N) (hwf : (checkEnv m0 d rest ret).WF) (hm : Match (checkEnv m0 d rest ret) S d')
    (hhi : lo ≤ F) (hw : CheckWrites lo S) : CheckKeep m0 lo d d' := by
  refine ⟨fun q hq ↦ hm.get?_mem0 hwf fun hwq ↦ hq ?_, ?_, hm.kept hwf⟩
  · exact inRange_frame_stack hst.2.1 hst.1 (by decide : F ≤ N)
      (written_frame hwf (fun w h ↦ ⟨(hw w h).1, (hw w h).2.trans hhi⟩) hwq)
  · intro j hj hj'
    apply hm.get?_mem0 hwf
    rintro ⟨w, hw', b, sz, hb, hlo, hhi'⟩
    have hw0 := hw w hw'
    rw [hw0.1] at hb
    cases hb
    have hn : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := frame_noWrap hst (F := F) (by decide)
    rw [toNat_off (by omega)] at hhi'
    change (fbA m0).toNat + j < (fbA m0).toNat + w.off + w.n at hhi'
    omega

omit [Labels] in
theorem check_callee_keep (hst : StackOk m0 N) (hb : BodyAt m0 0 d) {S : Nat}
    (hle : F + S ≤ N) (hs : NativeRustcVm.SameOutside d.dmem d'.dmem
      (NativeRustcVm.InRange (stackBelow d S) S)) (hsv : Saved d d') :
    CheckKeep m0 0 d d' := by
  have hsp : rspOf d = fbA m0 := by simpa only [off_zero] using hb.fr.sp
  have hr {q : BitVec 64} (hq : NativeRustcVm.InRange (stackBelow d S) S q) :=
    inRange_callee hsp hst.2.1 hst.1 hle hq
  refine ⟨fun q hq ↦ hs q fun h ↦ hq (hr h).1, fun j _ hj ↦ hs _ fun h ↦ (hr h).2 ?_, hsv.2⟩
  have hn : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := frame_noWrap hst (F := F) (by decide)
  exact inRange_off_self hj (by omega)

omit [Labels] in
theorem check_changes {S : Nat} (h : Changes d d' S 0 0) :
    NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (stackBelow d S) S) := by
  intro q hq
  apply h q
  rintro (he | he)
  · obtain ⟨i, hi, -⟩ := he
  · exact hq he

theorem check_saved {rs : List Reg64} {env : Env} {T : SState} (hm : Match env T d)
    (hr : CheckRegs rs T) {r : Reg64} (h : r ∈ rs) :
    reg d r = env.regs r := hm.regs _ _ (hr _ h)

theorem check_spill {rest : List (BitVec 64 × Nat)} {ret v : BitVec 64} {T : SState}
    (hm : Match (checkEnv m0 d rest ret) T d') {o : Nat} (hle : o + 16 ≤ F + 8)
    (r : Reg64) (hw : ∀ i < 8, findWrite 0 (o + 8 + i) T.mem = some (.reg r, i))
    (hr : reg d r = v) : frameWord m0 d' o v := by
  have hw' := wordAt_write hm (r := 0) (o := o + 8) (b := fbA m0) (sz := F + 8) rfl hle hw
  simpa only [Sym.eval, Env.ofMachine_regs, hr] using hw'

end

public section

variable [Host] {m0 : MachineData} {lo : Nat}

/-- Run a block that sets up a read-only arithmetic call, then run that call. -/
theorem check_call {k j : Nat} {st : MachineState} {R : MachineState → Prop}
    {ds : List Directive} {l : Label} {B T : SState} {rest : List (BitVec 64 × Nat)}
    {Q : MachineData → MachineData → Prop} {P : MachineData → Prop} {S : Nat}
    (hst : StackOk m0 N) (hb : Body m0 st.data) (hS : F + S ≤ N)
    (hplace : ds.IsInfixAt Host.prog (k + j))
    (hpc : st.pc = Host.addrOf (k + j))
    (hexec : exec ds B = some (T, .call l)) (hmid : MidOk F 0 slots T = true)
    (hlo : lo ≤ F) (hw : CheckWrites lo T)
    (hwf : (checkEnv m0 st.data rest (Host.addrOf (k + j + ds.length)).toBitVec).WF)
    (hmatch : Match (checkEnv m0 st.data rest (Host.addrOf (k + j + ds.length)).toBitVec) B st.data)
    (hspec : Spec (Labels.label l) P Q)
    (hpre : ∀ mc, Match (checkEnv m0 st.data rest (Host.addrOf (k + j + ds.length)).toBitVec) T mc →
      BodyAt m0 0 mc → CheckKeep m0 lo st.data mc → P mc)
    (hpost : ∀ mc md, Q mc md → Saved mc md ∧ NativeRustcVm.SameOutside mc.dmem md.dmem
      (NativeRustcVm.InRange (stackBelow mc S) S))
    (cont : ∀ mc st', st'.pc = Host.addrOf (k + j + ds.length) → Body m0 st'.data →
      Match (checkEnv m0 st.data rest (Host.addrOf (k + j + ds.length)).toBitVec) T mc →
      CheckKeep m0 lo st.data st'.data → CheckKeep m0 0 mc st'.data →
      Saved mc st'.data → Q mc st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine exec_at hplace hexec hwf (fun _ _ ↦ rfl) hpc hmatch fun call hm hpc' ↦ ?_
  have hbc := hb.frameBlock hst hwf hm hmid fun w h ↦ ⟨(hw w h).1, (hw w h).2.trans hlo⟩
  have hkeep := check_write_low hst hwf hm hlo hw
  refine call_then hpc' hspec (hpre call.data hm hbc hkeep) fun st' hpc'' hsp hq ↦ ?_
  obtain ⟨hsv, hsm⟩ := hpost _ _ hq
  have hkc := check_callee_keep hst hbc hS hsm hsv
  have hb' := hbc.call hst hS hsv hsp (fun q hq ↦ hsm q fun hs ↦ hq (.inl hs))
    (W := fun _ ↦ False) (fun _ h ↦ h.elim)
  exact cont call.data st' hpc'' hb' hm (hkeep.trans (hkc.mono (Nat.zero_le _))) hkc hsv hq

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
