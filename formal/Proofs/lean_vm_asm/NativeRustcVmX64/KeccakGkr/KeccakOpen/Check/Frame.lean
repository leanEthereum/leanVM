module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Check.Exec
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Body
public import NativeRustcVmX64.Whir.MathFrame

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model
open NativeRustcVm (Region EWAt)
set_option linter.concreteInstances false

@[expose] public section

abbrev checkEnv [Labels] (m0 d : MachineData) (rest : List (BitVec 64 × Nat)) (ret : BitVec 64) : Env :=
  frameEnv m0 d F rest (fun _ ↦ 0) ret

abbrev slotA (m0 : MachineData) (o : Nat) : BitVec 64 := off (fbA m0) (o + 8)

abbrev SlotAt (m0 d : MachineData) (o : Nat) (v : EW) : Prop := EWAt d.dmem (slotA m0 o) v

/-- Besides callees' private stacks, only the return slot and the named cubic results may change. -/
structure CheckKeep (m0 : MachineData) (os : List Nat) (d d' : MachineData) : Prop where
  same : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (stackBelow m0 N) N)
  localByte : ∀ j, 8 ≤ j → j < F + 8 → (∀ o ∈ os, j < o + 8 ∨ o + 32 ≤ j) →
    d'.dmem.get? (off (fbA m0) j) = d.dmem.get? (off (fbA m0) j)
  kept : Kept d.dmem d'.dmem

abbrev ArithmeticPost (S : Nat) (v : EW) (m m' : MachineData) : Prop :=
  EWAt m'.dmem (reg m .rdi) v ∧ Changes m m' S (reg m .rdi) 24 ∧ Saved m m'

end

public section

variable {m0 d d' d'' : MachineData} {os os' : List Nat}

theorem CheckKeep.trans (h : CheckKeep m0 os d d') (h' : CheckKeep m0 os' d' d'') : CheckKeep m0 (os ++ os') d d'' :=
  ⟨fun q hq ↦ (h'.same q hq).trans (h.same q hq), fun j hj hj' hmiss ↦
    (h'.localByte j hj hj' fun o ho ↦ hmiss o (List.mem_append_right _ ho)).trans
      (h.localByte j hj hj' fun o ho ↦ hmiss o (List.mem_append_left _ ho)), kept_trans h.kept h'.kept⟩

/-- A frame word outside the arithmetic results is unchanged. -/
theorem CheckKeep.word (h : CheckKeep m0 os d d') {o : Nat} {w : BitVec 64}
    (hhi : o + 16 ≤ F + 8) (hmiss : ∀ p ∈ os, o + 16 ≤ p + 8 ∨ p + 32 ≤ o + 8)
    (hw : frameWord m0 d o w) : frameWord m0 d' o w :=
  frame_keep hw fun j hj hj' ↦ h.localByte j (by omega) (by omega) fun p hp ↦
    (hmiss p hp).elim (fun h ↦ .inl (by omega)) (fun h ↦ .inr (by omega))

/-- A cubic element at a different slot survives a call. -/
theorem CheckKeep.ew (h : CheckKeep m0 os d d') {o : Nat} {v : EW}
    (hhi : o + 32 ≤ F + 8) (hmiss : ∀ p ∈ os, o + 32 ≤ p + 8 ∨ p + 32 ≤ o + 8)
    (hw : SlotAt m0 d o v) : SlotAt m0 d' o v := by
  refine bytesAt_congr hw fun i hi ↦ ?_
  rw [NativeRustcVm.length_ewBytes] at hi
  rw [off_add]
  exact h.localByte _ (by omega) (by omega) fun p hp ↦
    (hmiss p hp).elim (fun h ↦ .inl (by omega)) (fun h ↦ .inr (by omega))

theorem CheckKeep.bytes (h : CheckKeep m0 os d d') (hst : StackOk m0 N)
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
    (hle : p + 24 * n ≤ sz) (hn : n < 2 ^ 64) : SliceOk m0 (off base p) (BitVec.ofNat 64 n) N := by
  have hok := Areas.ok h (List.mem_append.mpr hr)
  have hap : OffStack m0 base sz N := hr.elim (Areas.apart_stack h) (fun hr ↦ (Areas.stack_read h hr).symm)
  unfold SliceOk
  rw [toNat_ofNat_lt hn]
  exact ⟨Whir.Readable.sub hok hle, Whir.OffStack.sub hap hok.2 hle⟩

theorem check_slot_ok (hst : StackOk m0 N) (hb : BodyAt m0 0 d) {o S : Nat}
    (hS : F + S ≤ N) (ho : o + 32 ≤ F) : EWArgOk d (slotA m0 o) S := by
  have hF : F ≤ N := by omega
  have hframe := frame_mapped hst hF
  have hn : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := frame_noWrap hst hF
  have he := toNat_off (b := fbA m0) (j := o + 8) (by omega)
  have hsp : rspOf d = fbA m0 := by simpa only [off_zero] using hb.fr.sp
  have hcallee := stackBelow_callee (n' := S) hsp (by have := hst.1; omega)
  have hf : (fbA m0).toNat = (rspOf m0).toNat - F :=
    stackBelow_toNat (m := m0) (n := F) (le_trans hF hst.1)
  have hc := stackBelow_toNat (m := m0) (n := F + S) (le_trans hS hst.1)
  refine ⟨Mapped.keeps (mapped_off hframe (by omega)) hb.fr.kept, ?_, ?_⟩
  · unfold NoWrap
    rw [he]; omega
  · unfold Apart
    rw [hcallee, hc, he, hf]
    exact .inr (by have := hst.1; omega)

theorem check_slot_apart (hst : StackOk m0 N) {o : Nat} (ho : o + 32 ≤ F)
    {a n : BitVec 64} (h : SliceOk m0 a n N) : Apart (slotA m0 o) 24 a (24 * n.toNat) := by
  have hF : F ≤ N := by native_decide
  have hn : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := frame_noWrap hst hF
  have he := toNat_off (b := fbA m0) (j := o + 8) (by omega)
  have ha := apart_frame h.2 hst.1 hF
  change a.toNat + 24 * n.toNat ≤ (fbA m0).toNat ∨ (fbA m0).toNat + (F + 8) ≤ a.toNat at ha
  unfold Apart
  rw [he]
  omega

theorem check_match [Labels] {ret : BitVec 64} (hb : Body m0 d) : Match (checkEnv m0 d [] ret) checkS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial

private theorem check_write_ret [Labels] {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {T : SState}
    (hst : StackOk m0 N) (hwf : (checkEnv m0 d rest ret).WF) (hm : Match (checkEnv m0 d rest ret) T d')
    (hw : CheckWrites 8 T) : CheckKeep m0 [] d d' := by
  refine ⟨fun q hq ↦ hm.get?_mem0 hwf fun hwq ↦ hq ?_, ?_, hm.kept hwf⟩
  · exact inRange_frame_stack hst.2.1 hst.1 (by decide : F ≤ N)
      (written_frame hwf (fun w h ↦ ⟨(hw w h).1, (hw w h).2.trans (by native_decide)⟩) hwq)
  · intro j hj hj' _
    apply hm.get?_mem0 hwf
    rintro ⟨w, hw', b, sz, hb, _, hhi'⟩
    have hw0 := hw w hw'
    rw [hw0.1] at hb
    cases hb
    have hn : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := frame_noWrap hst (F := F) (by native_decide)
    rw [toNat_off (by omega)] at hhi'
    change (fbA m0).toNat + j < (fbA m0).toNat + w.off + w.n at hhi'
    omega

private theorem slot_noWrap (hs : StackOk m0 N) {o : Nat} (ho : o + 32 ≤ 400) :
    NativeRustcVm.NoWrap (slotA m0 o) 24 :=
  NativeRustcVm.NoWrap.sub (frame_noWrap hs (F := F) (by native_decide)) (by change o + 8 + 24 ≤ 456; omega)

private theorem slot_frame (hs : StackOk m0 N) {o : Nat} (ho : o + 32 ≤ 400) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (slotA m0 o) 24 q) :
    NativeRustcVm.InRange (fbA m0) F q ∧ ¬NativeRustcVm.InRange (off (fbA m0) 400) 56 q := by
  have hn : NativeRustcVm.NoWrap (fbA m0) (F + 8) := frame_noWrap hs (by native_decide)
  have hn' : (fbA m0).toNat + 456 ≤ 2 ^ 64 := hn
  have h0 := toNat_off (b := fbA m0) (j := o + 8) (by omega)
  have h1 := toNat_off (b := fbA m0) (j := 400) (by omega)
  rw [inRange_iff' (slot_noWrap hs ho), h0] at hq
  refine ⟨?_, fun he ↦ ?_⟩
  · rw [inRange_iff' (hn.mono (Nat.le_add_right F 8))]
    change (fbA m0).toNat ≤ q.toNat ∧ q.toNat < (fbA m0).toNat + 448
    omega
  · rw [inRange_iff' (NativeRustcVm.NoWrap.sub hn (by native_decide)), h1] at he
    omega

private theorem check_callee_keep (hst : StackOk m0 N) (hb : BodyAt m0 0 d) {S o : Nat}
    (hle : F + S ≤ N) (ho : o + 32 ≤ 400) (hs : NativeRustcVm.SameOutside d.dmem d'.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow d S) S q ∨ NativeRustcVm.InRange (slotA m0 o) 24 q))
    (hsv : Saved d d') : CheckKeep m0 [o] d d' := by
  have hsp : rspOf d = fbA m0 := by simpa only [off_zero] using hb.fr.sp
  have hc {q : BitVec 64} (hq : NativeRustcVm.InRange (stackBelow d S) S q) :=
    inRange_callee hsp hst.2.1 hst.1 hle hq
  have hn : (fbA m0).toNat + 456 ≤ 2 ^ 64 := frame_noWrap hst (F := F) (by native_decide)
  refine ⟨fun q hq ↦ hs q fun h ↦ ?_, fun j _ hj hm ↦ hs _ fun h ↦ ?_, hsv.2⟩
  · exact h.elim (fun h ↦ hq (hc h).1) (fun h ↦ hq (inRange_frame_stack hst.2.1 hst.1 (by native_decide)
      (slot_frame hst ho h).1))
  · change j < 456 at hj
    rcases h with h | h
    · exact (hc h).2 (inRange_off_self (N := F + 8) hj (by native_decide))
    · have h0 := toNat_off (b := fbA m0) (j := o + 8) (by omega)
      have hj' := toNat_off (b := fbA m0) (j := j) (by omega)
      rw [inRange_iff' (slot_noWrap hst ho), h0, hj'] at h
      have hd := hm o (by simp)
      omega

/-- The arithmetic call writes one cubic result in a local slot and otherwise only the stack. -/
theorem check_call [Host] {k j o : Nat} {st : MachineState} {R : MachineState → Prop}
    {ds : List Directive} {l : Label} {B T : SState} {rest : List (BitVec 64 × Nat)}
    {P : MachineData → Prop} {S : Nat} {v : EW}
    (hst : StackOk m0 N) (hb : Body m0 st.data) (hS : F + S ≤ N)
    (hplace : ds.IsInfixAt Host.prog (k + j)) (hpc : st.pc = Host.addrOf (k + j))
    (hexec : exec ds B = some (T, .call l)) (hmid : MidOk F 0 slots T = true) (hw : CheckWrites 8 T)
    (hwf : (checkEnv m0 st.data rest (Host.addrOf (k + j + ds.length)).toBitVec).WF)
    (hmatch : Match (checkEnv m0 st.data rest (Host.addrOf (k + j + ds.length)).toBitVec) B st.data)
    (hspec : Spec (Labels.label l) P (ArithmeticPost S v)) (ho : o + 32 ≤ 400)
    (hdi : ∀ mc, Match (checkEnv m0 st.data rest (Host.addrOf (k + j + ds.length)).toBitVec) T mc →
      reg mc .rdi = slotA m0 o)
    (hpre : ∀ mc, Match (checkEnv m0 st.data rest (Host.addrOf (k + j + ds.length)).toBitVec) T mc →
      BodyAt m0 0 mc → CheckKeep m0 [] st.data mc → P mc)
    (cont : ∀ mc st', st'.pc = Host.addrOf (k + j + ds.length) → Body m0 st'.data →
      Match (checkEnv m0 st.data rest (Host.addrOf (k + j + ds.length)).toBitVec) T mc →
      CheckKeep m0 [o] st.data st'.data → Saved mc st'.data → SlotAt m0 st'.data o v →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine exec_at hplace hexec hwf (fun _ _ ↦ rfl) hpc hmatch fun call hm hpc' ↦ ?_
  have hbc := hb.frameBlock hst hwf hm hmid fun w h ↦ ⟨(hw w h).1, (hw w h).2.trans (by native_decide)⟩
  have hkeep := check_write_ret hst hwf hm hw
  refine call_then hpc' hspec (hpre call.data hm hbc hkeep) fun st' hpc'' hsp ⟨hr, hs, hsv⟩ ↦ ?_
  unfold Changes at hs
  rw [hdi call.data hm] at hr hs
  have hs' := NativeRustcVm.SameOutside.mono hs (fun _ h ↦ h.elim Or.inr Or.inl)
  have hkc := check_callee_keep hst hbc hS ho hs' hsv
  have hb' := hbc.call hst hS hsv hsp hs' fun q hq ↦
    ⟨frame_inside hst (slot_frame hst ho hq).1, (slot_frame hst ho hq).2⟩
  exact cont call.data st' hpc'' hb' hm (hkeep.trans hkc) hsv hr

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
