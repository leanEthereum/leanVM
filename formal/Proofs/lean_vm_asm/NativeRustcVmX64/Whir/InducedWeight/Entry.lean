module

public import NativeRustcVmX64.Whir.InducedWeight.Fin
public import Bridge.NativeRustcVmX64.Code.Vm.SubspaceTable.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public meta import NativeRustcVmX64.Whir.InducedWeight.Inv

namespace NativeRustcVmX64.Whir.InducedWeight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.InducedWeight NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (EWAt WordAt BytesAt)
open NativeRustcVm.Transcript (off)
open NativeRustcVmX64.Field (midS frameEnv frame_wf match_frame)
open NativeRustcVmX64.Arrays (stackOk_mono wordAt_of_write wordAt_congr ewAt_of_writes eval_load eval_lit eval_reg)
open NativeRustcVmX64.Whir.Leaf (inRange_fb_iff inRange_low_of toNat_toUInt64)
open NativeRustcVmX64.Transcript (load4_of_tag)

public section

abbrev TableSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.SubspaceTable.entryLabel)
  (fun d ↦ SubspaceTablePre d ∧ mu d ≤ stackCap) SubspaceTablePost
abbrev MemSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost

private theorem tab_le : F + subspaceTableStack ≤ N := by native_decide
private theorem mem_le : F + 0 ≤ N := by native_decide

variable [Host] {k : Nat} {m : MachineData}

omit [Host] in
private theorem copyBytes {d d' : DataMem} {a b : BitVec 64} {n : Nat} {xs : List UInt8}
    (hc : NativeRustcVm.BytesAt d' a (bytesOf d b n)) (hx : NativeRustcVm.BytesAt d b xs) (hle : xs.length ≤ n) :
    NativeRustcVm.BytesAt d' a xs := by
  intro i hi
  rw [hc i (by simp [NativeRustcX64.bytesOf]; omega)]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hx i hi]
  rfl

private theorem initLoop (hp : Placed code k) (p : Pre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b3Offset)) (hf : Fr m st.data)
    (ho : WordAt st.data.dmem (loc m 64) (.ofBitVec (reg m .rdi)))
    (hpnt : WordAt st.data.dmem (loc m 72) (.ofBitVec (reg m .r9)))
    (hl : WordAt st.data.dmem (loc m 104) (.ofBitVec (reg m .r8)))
    (ht : PairsAt st.data.dmem (loc m 736) (tab m).toList) (htl : (tab m).size ≤ rootCap)
    (hr12 : reg st.data .r12 = (tab m).size.toUInt64.toBitVec)
    (hr14 : reg st.data .r14 = loc m 736) (hcnt : reg st.data .rbx = reg m .rcx)
    (hq : reg st.data .r15 = reg m .rdx)
    (cont : ∀ s : MachineState, s.pc = Host.addrOf (k + b8Offset) → Outer m 0 s.data →
      Eventually (step1 Host.exe) (Goal m) s) : Eventually (step1 Host.exe) (Goal m) st := by
  have hS := p.1.1
  have hwf := hf.wf (vars := fun _ ↦ 0) (ret := 0) hS frame_le
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hwf (by intro l h; cases h) hpc
    hf.mid_match fun s1 hm1 hp1 ↦ ?_
  have keep1 {o n : Nat} (hle : o + n ≤ F + 8)
      (hw : ∀ w ∈ (after b3 (midS F)).mem, w.r = 0 ∧ (w.off + w.n ≤ o ∨ o + n ≤ w.off)) :=
    keepBlock hm1 hwf (rfl : (frameEnv m st.data F).regions[0]? = some (fb m, F + 8)) hle
      (after_eq run_b3 ▸ hw)
  have hf1 : Fr m s1.data := hf.of_write hf.mid_match hm1 hwf rfl (by native_decide)
    (r := 0) rfl (by decide : 1232 ≤ F + 8) (by native_decide)
    (fun _ h ↦ .inr (inRange_frame hS frame_le (by native_decide) h))
    (fun q hq i hi ↦ by
      rw [addr_add]
      apply NativeRustcVmX64.Arrays.not_inRange_above (by have := (slots_ok q hq).1; omega)
      have hn := (frame_ok hS frame_le).2.1
      unfold NoWrap at hn
      have := (slots_ok q hq).2
      omega)
  have ho1 := kWord (keep1 (o := 64) (n := 8) (by native_decide) (by native_decide)) ho
  by_cases hz : (qs m).size = 0
  · have hc : reg st.data .rbx = 0#64 := BitVec.eq_of_toNat_eq (by rwa [hcnt, ← qs_size])
    have hp18 : s1.pc = Host.addrOf (k + b18Offset) := by
      have hb : (frameEnv m st.data F).regs .rbx = 0#64 := hc
      simp only [PcOk, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, hb] at hp1
      rw [show b18Offset = label_2Offset from rfl]
      simpa only [show ((0#64 &&& 0#64) == 0#64) = true from rfl, ↓reduceIte, hp.label label_2_at] using hp1
    have hwf1 := hf1.wf (vars := fun _ ↦ 0) (ret := 0) hS frame_le
    refine exec_at (b18_in_code.trans hp.1 (by simp [b18])) run_b18 hwf1 (by intro l h; cases h) hp18
      hf1.mid_match fun s2 hm2 hp2 ↦ ?_
    rw [Nat.add_assoc, b18_next] at hp2
    have hf2 := hf1.of_block hf1.mid_match hm2 hwf1 rfl (by native_decide)
    have hd := hm2.dmem_eq hwf1 rfl
    have hzero : (acc m (qs m).size).1 = 0 := by rw [hz]; rfl
    refine finish hp p hp2 hf2 (hd ▸ ho1) ?_ ?_ ?_ <;> rw [hzero]
    · exact hm2.regs .r13 (.lit 0) rfl
    · exact hm2.regs .r12 (.lit 0) rfl
    · exact hm2.regs .rbx (.lit 0) rfl
  · have hc : (reg st.data .rbx == 0#64) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro h; apply hz
      rw [qs_size, ← hcnt, h]; rfl
    have hp4 : s1.pc = Host.addrOf (k + b4Offset) := by
      have hb : ((frameEnv m st.data F).regs .rbx == 0#64) = false := hc
      simp only [PcOk, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64,
        BitVec.and_self, hb, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b3_next] at hp1
      exact hp1
    have htabn : (tab m).size.toUInt64.toBitVec.toNat = (tab m).size := by
      rw [UInt64.toNat_toBitVec, toNat_toUInt64 (by change (tab m).size ≤ 31 at htl; omega)]
    have htb1 : BufPairsAt s1.data.dmem (loc m 728) rootCap (tab m).toList := by
      refine ⟨by simpa only [Array.length_toList] using htl, ?_, ?_⟩
      · rw [Array.length_toList]
        have h := wordAt_of_write hm1 (r := 0) (o := 728) (b := fb m) (sz := F + 8) rfl (by native_decide)
          (v := .reg .r12) (by native_decide)
        change WordAt _ _ (.ofBitVec (reg st.data .r12)) at h
        rwa [hr12, UInt64.ofBitVec_toBitVec] at h
      · rw [show off (loc m 728) 8 = loc m 736 from addr_add _ 728 8]
        intro i hi
        rw [keep1 (o := 736) (n := 496) (by native_decide) (by native_decide) i (by
          have he : (NativeRustcVm.Whir.pairWords (tab m).toList).length = 2 * (tab m).size := by
            simp [pairWords, List.length_flatMap, List.sum_replicate, Nat.mul_comm]
          have := NativeRustcVm.length_wordsBytes (pairWords (tab m).toList)
          change i < ((pairWords (tab m).toList).flatMap NativeRustcVm.wordBytes).length at hi
          change (tab m).size ≤ 31 at htl
          omega)]
        exact ht i hi
    have hpow1 : EWAt s1.data.dmem (loc m 16) (1 : EW) :=
      ewAt_of_writes hm1 (r := 0) (o := 16) rfl (by native_decide) (u := .lit 1) (v := .lit 0) (w := .lit 0)
        (by native_decide) (by native_decide) (by native_decide)
    have hwf1 := hf1.wf (vars := fun _ ↦ 0) (ret := 0) hS frame_le
    refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) run_b4 hwf1 (by intro l h; cases h) hp4
      hf1.mid_match fun s2 hm2 hp2 ↦ ?_
    have hp8 : s2.pc = Host.addrOf (k + b8Offset) := by
      rw [show b8Offset = label_6Offset from rfl]
      simpa only [PcOk, hp.label label_6_at] using hp2
    have hf2 : Fr m s2.data := hf1.of_write hf1.mid_match hm2 hwf1 rfl (by native_decide)
      (r := 0) rfl (by decide : 1232 ≤ F + 8) (by native_decide)
      (fun _ h ↦ .inr (inRange_frame hS frame_le (by native_decide) h))
      (fun q hq i hi ↦ by
        rw [addr_add]
        apply NativeRustcVmX64.Arrays.not_inRange_above (by have := (slots_ok q hq).1; omega)
        have hn := (frame_ok hS frame_le).2.1
        unfold NoWrap at hn
        have := (slots_ok q hq).2
        omega)
    have keep2 {o n : Nat} (hle : o + n ≤ F + 8)
        (hw : ∀ w ∈ (after b4 (midS F)).mem, w.r = 0 ∧ (w.off + w.n ≤ o ∨ o + n ≤ w.off)) :=
      keepBlock hm2 hwf1 (rfl : (frameEnv m s1.data F).regions[0]? = some (fb m, F + 8)) hle
        (after_eq run_b4 ▸ hw)
    have hR12 : reg s1.data .r12 = (tab m).size.toUInt64.toBitVec := (hm1.regs .r12 _ rfl).trans hr12
    have hR14 : reg s1.data .r14 = loc m 736 := (hm1.regs .r14 _ rfl).trans hr14
    have hR15 : reg s1.data .r15 = reg m .rdx := (hm1.regs .r15 _ rfl).trans hq
    have hRBX : reg s1.data .rbx = reg m .rcx := (hm1.regs .rbx _ rfl).trans hcnt
    have hlt : (tab m).size.toUInt64.toBitVec.ult 32#64 = true := by
      rw [ult_ofNat (by decide : 32 < 2 ^ 64), htabn, decide_eq_true_eq]
      exact Nat.lt_succ_of_le htl
    have hdx : reg s2.data .rdx = (tab m).size.toUInt64.toBitVec := by
      refine (hm2.regs .rdx _ rfl).trans ?_
      simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, show (frameEnv m s1.data F).regs .r12 = _ from hR12,
        hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hptr : WordAt s2.data.dmem (loc m 80) (.ofBitVec (loc m 736)) := by
      have h := wordAt_of_write hm2 (r := 0) (o := 80) (b := fb m) (sz := F + 8) rfl (by native_decide)
        (v := .ite (.cmp .ult .W64 (.reg .r12) (.lit 32)) (.reg .r14) (.lit 8)) (by native_decide)
      simpa only [Sym.eval, SBool.eval, CmpOp.apply, low_W64,
        show (frameEnv m s1.data F).regs .r12 = _ from hR12,
        show (frameEnv m s1.data F).regs .r14 = _ from hR14, hlt, ↓reduceIte] using h
    have hend : WordAt s2.data.dmem (loc m 88) (.ofBitVec (off (reg m .rdx) (8 * (qs m).size))) := by
      have h := wordAt_of_write hm2 (r := 0) (o := 88) (b := fb m) (sz := F + 8) rfl (by native_decide)
        (v := .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .rbx) (.lit 8))) (by native_decide)
      rw [NativeRustcVmX64.Arrays.eval_add, NativeRustcVmX64.Arrays.eval_mul, eval_reg, eval_reg, eval_lit] at h
      change WordAt _ _ (.ofBitVec (reg s1.data .r15 + reg s1.data .rbx * 8#64)) at h
      rw [hR15, hRBX] at h
      rw [qs_size, off, Nat.mul_comm 8, BitVec.ofNat_mul, BitVec.ofNat_toNat]
      exact h
    have htn : WordAt s2.data.dmem (loc m 96) (tab m).size.toUInt64 := by
      have h := wordAt_of_write hm2 (r := 0) (o := 96) (b := fb m) (sz := F + 8) rfl (by native_decide)
        (v := .ite (.not (.cmp .ult .W64 (.reg .r12) (.lit 32))) (.lit 0) (.reg .r12)) (by native_decide)
      simpa only [Sym.eval, SBool.eval, CmpOp.apply, low_W64,
        show (frameEnv m s1.data F).regs .r12 = _ from hR12,
        hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, UInt64.ofBitVec_toBitVec] using h
    have htb2 : BufPairsAt s2.data.dmem (loc m 728) rootCap (tab m).toList := by
      refine ⟨htb1.1, kWord (keep2 (o := 728) (n := 8) (by native_decide) (by native_decide)) htb1.2.1, ?_⟩
      have htp := htb1.2.2
      rw [show off (loc m 728) 8 = loc m 736 from addr_add _ 728 8] at htp ⊢
      intro i hi
      have he : i < 496 := by
        have hs : ((pairWords (tab m).toList).flatMap NativeRustcVm.wordBytes).length = 16 * (tab m).size := by
          rw [NativeRustcVm.length_wordsBytes]
          simp [pairWords, List.length_flatMap, List.sum_replicate, Nat.mul_comm, Nat.mul_left_comm]
          omega
        change i < ((pairWords (tab m).toList).flatMap NativeRustcVm.wordBytes).length at hi
        change (tab m).size ≤ 31 at htl
        omega
      rw [keep2 (o := 736) (n := 496) (by native_decide) (by native_decide) i he]
      exact htp i hi
    refine cont s2 hp8 ⟨⟨hf2, kWord (keep2 (o := 64) (n := 8) (by native_decide) (by native_decide)) ho1,
      kWord (keep2 (o := 72) (n := 8) (by native_decide) (by native_decide))
        (kWord (keep1 (o := 72) (n := 8) (by native_decide) (by native_decide)) hpnt),
      hptr, hend, htn, kWord (keep2 (o := 104) (n := 8) (by native_decide) (by native_decide))
        (kWord (keep1 (o := 104) (n := 8) (by native_decide) (by native_decide)) hl), htb2⟩,
      by omega, ?_, hdx, hm2.regs .rbp _ rfl,
      kEW (keep2 (o := 16) (n := 24) (by native_decide) (by native_decide)) hpow1,
      hm2.regs .r13 _ rfl, hm2.regs .r12 _ rfl, hm2.regs .rbx _ rfl⟩
    simpa only [Nat.mul_zero, NativeRustcVm.addr_add_zero] using (hm2.regs .r15 _ rfl).trans hR15

private theorem copyTable (hp : Placed code k) (hmem : MemSpec) (p : Pre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b2Offset)) (hf : Fr m st.data)
    (hpnt : WordAt st.data.dmem (loc m 72) (.ofBitVec (reg m .r9)))
    (hl : WordAt st.data.dmem (loc m 104) (.ofBitVec (reg m .r8)))
    (ht : BufPairsAt st.data.dmem (loc m 224) rootCap (tab m).toList)
    (ho : reg st.data .r14 = reg m .rdi) (hc : reg st.data .rbx = reg m .rcx) (hq : reg st.data .r15 = reg m .rdx)
    (cont : ∀ s : MachineState, s.pc = Host.addrOf (k + b8Offset) → Outer m 0 s.data →
      Eventually (step1 Host.exe) (Goal m) s) : Eventually (step1 Host.exe) (Goal m) st := by
  have hS := p.1.1
  have hg := p.1.2.2.2.2.2.2.2
  have hg0 := hg.areas (areas' := []) (by simp)
  let e := gotEnv m st.data F "memcpy" (fun _ ↦ 0) (Host.addrOf (k + b3Offset)).toBitVec
  have hwf : e.WF := hf.got_wf hS frame_le hg (by simp)
  have hm0 : Match e (gotMidS F "memcpy") st.data :=
    hf.got_match fun i hi ↦ hf.got_byte hS hg0 (by simp) (by simp) (by simp) hi
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf
    (by intro _ _; show (Host.addrOf (k + b3Offset)).toBitVec = _; rw [Nat.add_assoc, b2_next])
    hpc hm0 fun s1 hm1 hp1 ↦ ?_
  rw [Nat.add_assoc, b2_next] at hp1
  have hfoot := after_eq run_b2 ▸ b2_foot
  have hsp := rsp_call hm1 hfoot.2.1
  have hk := fun p h ↦ hm1.kept hwf p (hf.kept p h)
  have h0 : reg s1.data .rdi = loc m 736 := hm1.regs .rdi (.ptr 0 736) rfl
  have h1 : reg s1.data .rsi = loc m 232 := hm1.regs .rsi (.ptr 0 232) rfl
  have h2 : (reg s1.data .rdx).toNat = 496 := by
    have h : reg s1.data .rdx = 496#64 := hm1.regs .rdx (.lit 496) rfl
    rw [h]; rfl
  have hpre : MemcpyPre s1.data := by
    rw [MemcpyPre, h0, h1, h2]
    obtain ⟨hmD, hnD⟩ := localReadable hS hk (o := 736) (n := 496) (by native_decide)
    obtain ⟨hmS, hnS⟩ := localReadable hS hk (o := 232) (n := 496) (by native_decide)
    refine ⟨stackOk_callee hS hk hsp mem_le, hmD, hmS, hnD, hnS,
      locApart hS (by native_decide) (by native_decide) (by native_decide), ?_⟩
    rw [hsp]
    simpa only [loc, off, NativeRustcVm.addr_add_zero] using
      locApart hS (a := 736) (n := 496) (b := 0) (q := 8) (by native_decide) (by native_decide) (by native_decide)
  refine callLocal hmem hf hS mem_le (o := 736) (n := 496) (by native_decide) hwf hm0 hm1 hp1
    hfoot hpre (fun _ ⟨_, _, hs, hv⟩ ↦ ⟨hv, by rw [h0, h2] at hs; exact fun p hp ↦ hs p (fun h ↦ hp (.inl h))⟩)
    fun s2 hp2 hf2 ⟨_, hcopy, hs, hsv⟩ ↦ ?_
  rw [h0, h1, h2] at hcopy
  rw [h0, h2] at hs
  have htabW : WordAt st.data.dmem (loc m 224) (tab m).size.toUInt64 := by simpa only [Array.length_toList] using ht.2.1
  have htabL : (tab m).size ≤ rootCap := by simpa only [Array.length_toList] using ht.1
  have htabS : PairsAt st.data.dmem (loc m 232) (tab m).toList := by
    have h := ht.2.2
    rwa [show off (loc m 224) 8 = loc m 232 from addr_add _ 224 8] at h
  have htabB : PairsAt s1.data.dmem (loc m 232) (tab m).toList := by
    intro i hi
    have hl : ((pairWords (tab m).toList).flatMap NativeRustcVm.wordBytes).length ≤ 496 := by
      rw [NativeRustcVm.length_wordsBytes]
      have h := htabL
      change (tab m).size ≤ 31 at h
      simp [pairWords, List.length_flatMap, List.sum_replicate, Nat.mul_comm, Nat.mul_left_comm]
      omega
    rw [keepBlock hm1 hwf (o := 232) (n := 496) rfl (by native_decide) (by native_decide) i (hi.trans_le hl)]
    exact htabS i hi
  have ht2 : PairsAt s2.data.dmem (loc m 736) (tab m).toList := by
    apply copyBytes hcopy htabB
    rw [NativeRustcVm.length_wordsBytes]
    have h := htabL
    change (tab m).size ≤ 31 at h
    simp [pairWords, List.length_flatMap, List.sum_replicate, Nat.mul_comm, Nat.mul_left_comm]
    omega
  have ho1 := wordAt_of_write hm1 (r := 0) (o := 64) (b := fb m) (sz := F + 8) rfl (by native_decide)
    (v := .reg .r14) (by native_decide)
  have ho' : WordAt s1.data.dmem (loc m 64) (.ofBitVec (reg m .rdi)) := by
    change WordAt _ _ (.ofBitVec (reg st.data .r14)) at ho1
    rwa [ho] at ho1
  have kc (o : Nat) (hle : o + 8 ≤ 736) : Keep m s1.data.dmem s2.data.dmem o 8 :=
    keepCall hS hsp mem_le (a := 736) (n := 496) (by native_decide) (by native_decide)
      (Nat.le_trans hle (by native_decide)) (.inr hle)
      (fun p hp ↦ hs p fun h ↦ hp (.inl h))
  have hr12 : reg s2.data .r12 = (tab m).size.toUInt64.toBitVec :=
    (hsv.1 .r12 rfl).trans ((hm1.regs .r12 _ rfl).trans (loadWord (show e.regions[0]? = some (fb m, F + 8) from rfl) htabW))
  exact initLoop hp p hp2 hf2 (kWord (kc 64 (by native_decide)) ho')
    (kWord ((keepBlock hm1 hwf (o := 72) (n := 8) rfl (by native_decide) (by native_decide)).trans (kc 72 (by native_decide))) hpnt)
    (kWord ((keepBlock hm1 hwf (o := 104) (n := 8) rfl (by native_decide) (by native_decide)).trans (kc 104 (by native_decide))) hl)
    ht2 htabL hr12 ((hsv.1 .r14 rfl).trans (hm1.regs .r14 (.ptr 0 736) rfl))
    ((hsv.1 .rbx rfl).trans ((hm1.regs .rbx (.reg .rbx) rfl).trans hc))
    ((hsv.1 .r15 rfl).trans ((hm1.regs .r15 (.reg .r15) rfl).trans hq)) cont

/-- The prologue obtains the bounded subspace table and initializes the query loop. -/
theorem entry (hp : Placed code k) (htab : TableSpec) (hmem : MemSpec) (p : Pre m)
    (cont : ∀ s : MachineState, s.pc = Host.addrOf (k + b8Offset) → Outer m 0 s.data →
      Eventually (step1 Host.exe) (Goal m) s) :
    Eventually (step1 Host.exe) (Goal m) ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  have hS := p.1.1
  have hg := p.1.2.2.2.2.2.2.2
  have hsplit : b0a.IsInfixAt Host.prog (k + b0Offset) ∧
      b0b.IsInfixAt Host.prog (k + b0Offset + b0a.length) := by
    have h := b0_in_code.trans hp.1 (by simp [b0])
    rw [← List.take_append_drop 8 b0] at h
    exact h.append
  have hwf := frame_wf (vars := fun _ ↦ 0) (ret := 0) (stackOk_mono hS frame_le) (fun _ h ↦ h)
  refine exec_then hsplit.1 run_b0a hwf (by intro l h; cases h) match_frame fun s hm hp0 ↦ ?_
  obtain ⟨hslots, hmemw, hsp, hregs⟩ := after_eq run_b0a ▸ entry_facts
  have hf : Fr m s.data := Frame.of_entry hS frame_le hm hsp hslots (by rw [freeRegs_nil]; simp) hmemw
  have hr (r : Reg64) (hr : r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9]) : reg s.data r = reg m r :=
    hm.regs r _ (hregs r hr)
  have hwf0 := hf.wf (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b1Offset)).toBitVec) hS frame_le
  have hnext : b0Offset + (b0a.length + b0b.length) = b1Offset := by native_decide
  refine exec_at hsplit.2 run_b0b hwf0
    (by intro _ _; rw [Env.ofMachine_ret, Nat.add_assoc (k + b0Offset), Nat.add_assoc k b0Offset, hnext])
    hp0 hf.mid_match fun s1 hm1 hp1 ↦ ?_
  rw [Nat.add_assoc (k + b0Offset), Nat.add_assoc k b0Offset, hnext] at hp1
  have hfoot := after_eq run_b0b ▸ b0b_foot
  have hsp1 := rsp_call hm1 hfoot.2.1
  have hk := fun p h ↦ hm1.kept hwf0 p (hf.kept p h)
  have h0 : reg s1.data .rdi = loc m 216 := hm1.regs .rdi _ rfl
  have h1 : reg s1.data .rsi = reg m .rsi := (hm1.regs .rsi _ rfl).trans (hr .rsi (by simp))
  have hpre : SubspaceTablePre s1.data := by
    rw [SubspaceTablePre, h0]
    refine ⟨stackOk_callee hS hk hsp1 tab_le, localIn hS hk hsp1 (by native_decide) (by native_decide) (by native_decide) tab_le, ?_⟩
    refine hf.got_after hS tab_le hg hwf0 hm1 (fun w h ↦ ⟨(hfoot.2.2 w h).1,
      le_trans (hfoot.2.2 w h).2 (by native_decide)⟩) hsp1 ?_
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    have hb : (fb m).toNat = (rspOf m).toNat - F := (frame_ok hS frame_le).2.2
    rw [show (loc m 216).toNat = (rspOf m).toNat - F + 216 from NativeRustcVmX64.Whir.Leaf.fb_toNat hS frame_le (by native_decide), hb]
    have h : 216 + (8 + tableBytes) ≤ F := by native_decide
    omega
  refine callLocal htab hf hS tab_le (o := 216) (n := 8 + tableBytes) (by native_decide) hwf0 hf.mid_match hm1 hp1
    hfoot ⟨hpre, by show (reg s1.data .rsi).toNat ≤ stackCap; rw [h1]; exact p.2⟩
    (fun _ ⟨_, hs, hv⟩ ↦ ⟨hv, fun p hp ↦ hs p fun h ↦ hp
      (h.elim (fun ⟨r, hr, h⟩ ↦ by rw [List.mem_singleton] at hr; subst r; exact .inl (h0 ▸ h)) .inr)⟩)
    fun s2 hp2 hf2 ⟨hv, hs, hsv⟩ ↦ ?_
  have hcap : (reg m .rsi).toNat ≤ stackCap := p.2
  rw [h0, h1, ite_eq_left hcap] at hv
  obtain ⟨htag, htabv⟩ := hv
  have hsc : SameOutside s1.data.dmem s2.data.dmem
      (fun p ↦ InRange (loc m 216) (8 + tableBytes) p ∨ InRange (stackBelow s1.data subspaceTableStack) subspaceTableStack p) :=
    fun p hp ↦ hs p fun h ↦ hp (h.elim (fun ⟨r, hr, h⟩ ↦ by rw [List.mem_singleton] at hr; subst r; exact .inl (h0 ▸ h)) .inr)
  have hpnt := wordAt_of_write hm1 (r := 0) (o := 72) (b := fb m) (sz := F + 8) rfl (by native_decide)
    (v := .reg .r9) (by native_decide)
  have hlam := wordAt_of_write hm1 (r := 0) (o := 104) (b := fb m) (sz := F + 8) rfl (by native_decide)
    (v := .reg .r8) (by native_decide)
  have hpnt2 : WordAt s2.data.dmem (loc m 72) (.ofBitVec (reg m .r9)) := by
    change WordAt _ _ (.ofBitVec (reg s.data .r9)) at hpnt
    rw [hr .r9 (by simp)] at hpnt
    exact kWord (keepCall hS hsp1 tab_le (by native_decide) (by native_decide) (by native_decide) (by native_decide) hsc) hpnt
  have hlam2 : WordAt s2.data.dmem (loc m 104) (.ofBitVec (reg m .r8)) := by
    change WordAt _ _ (.ofBitVec (reg s.data .r8)) at hlam
    rw [hr .r8 (by simp)] at hlam
    exact kWord (keepCall hS hsp1 tab_le (by native_decide) (by native_decide) (by native_decide) (by native_decide) hsc) hlam
  have hwf2 := hf2.wf (vars := fun _ ↦ 0) (ret := 0) hS frame_le
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 hwf2 (by intro l h; cases h) hp2 hf2.mid_match
    fun s3 hm3 hp3 ↦ ?_
  have ht : (frameEnv m s2.data F).load 0 216 4 = 1#64 := load4_of_tag (.inr rfl) htag
  simp only [PcOk, SBool.eval, eval_load, eval_lit, ht] at hp3
  change s3.pc = Host.addrOf (k + b1Offset + b1.length) at hp3
  rw [Nat.add_assoc, b1_next] at hp3
  have hf3 := hf2.of_block hf2.mid_match hm3 hwf2 rfl (by native_decide)
  have hd := hm3.dmem_eq hwf2 rfl
  rw [show off (loc m 216) 8 = loc m 224 from addr_add _ 216 8] at htabv
  exact copyTable hp hmem p hp3 hf3 (hd ▸ hpnt2) (hd ▸ hlam2) (hd ▸ htabv)
    ((hm3.regs .r14 _ rfl).trans ((hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ rfl).trans (hr .rdi (by simp)))))
    ((hm3.regs .rbx _ rfl).trans ((hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ rfl).trans (hr .rcx (by simp)))))
    ((hm3.regs .r15 _ rfl).trans ((hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ rfl).trans (hr .rdx (by simp))))) cont

end
end NativeRustcVmX64.Whir.InducedWeight
