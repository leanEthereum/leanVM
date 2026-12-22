module

public import NativeRustcVmX64.Whir.InducedWeight.Inv
public import Bridge.NativeRustcVmX64.Code.Vm.SubspaceAtTable.Names
public meta import NativeRustcVmX64.Whir.InducedWeight.Inv

namespace NativeRustcVmX64.Whir.InducedWeight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.InducedWeight NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (EWAt WordAt BufWordsAt)
open NativeRustcVm.Transcript (off)
open NativeRustcVmX64.Field (midS frameEnv)
open NativeRustcVmX64.Arrays (eval_load eval_lit ewAt_of_writes wordAt_of_write stackOk_mono wf_two)
open NativeRustcVmX64.Whir.Leaf (apart_frame' toNat_toUInt64)

public section

abbrev AtTableSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.SubspaceAtTable.entryLabel)
  SubspaceAtTablePre SubspaceAtTablePost

private theorem at_le : F + subspaceAtTableStack ≤ N := by native_decide

private theorem low8_merge (x y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x y) = low .W8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BinOp.apply]
  simp [BitVec.replaceLow, low, Width.bits] at hi ⊢
  rw [BitVec.getLsbD_append]
  simp [hi]

private theorem byteTest (a b : BitVec 64) (v : Bool) :
    (! CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 a (if v then 1#64 else 0#64))
      (BinOp.apply .merge .W8 b 0#64)) 0#64) = v := by
  simp only [CmpOp.apply, BinOp.apply]
  change (!(low .W8 (ext .W8 (low .W8 (BinOp.apply .merge .W8 a (if v then 1#64 else 0#64)) |||
    low .W8 (BinOp.apply .merge .W8 b 0#64))) == low .W8 0#64)) = v
  rw [low8_merge, low8_merge]
  cases v <;> native_decide

variable [Host] {k : Nat} {m : MachineData}

private theorem initProduct (hp : Placed code k) (p : Pre m) {st : MachineState} {j : Nat} {q : UInt64}
    (hpc : st.pc = Host.addrOf (k + b9Offset)) (h : ProdBase m j q st.data)
    (hr : reg st.data .rbp = loc m 152) (htl : (tab m).size ≤ rootCap)
    (onZero : ∀ s : MachineState, s.pc = Host.addrOf (k + b6Offset) → ProdBase m j q s.data →
      reg s.data .rbp = loc m 152 → EWAt s.data.dmem (loc m 40) (prod m j q (len m)) →
      Eventually (step1 Host.exe) (Goal m) s)
    (onProduct : ∀ s : MachineState, s.pc = Host.addrOf (k + b11Offset) → Inner m j q 0 s.data →
      Eventually (step1 Host.exe) (Goal m) s) : Eventually (step1 Host.exe) (Goal m) st := by
  have hS := p.1.1
  have hArgs := p.1.2.1
  have hf := h.fixed.fr
  have hsp8 : (rspOf m + 8#64).toNat = (rspOf m).toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt]
    have := hArgs.2; omega
  have hnr : NoWrap (rspOf m + 8#64) 8 := by unfold NoWrap; rw [hsp8]; exact hArgs.2
  have hread : Readable st.data (rspOf m + 8#64) 8 := ⟨fun i hi ↦ hf.kept _ (hArgs.1 i hi), hnr⟩
  have hap : Apart (fb m) (F + 8) (rspOf m + 8#64) 8 := by
    have hb := (frame_ok hS frame_le).2.2
    have hn := hS.1
    have hF := frame_le
    unfold Apart
    change (fb m).toNat = _ at hb
    change F ≤ inducedWeightStack at hF
    rw [hb, hsp8]; omega
  let e := Env.ofMachine st.data [(fb m, F + 8), (rspOf m + 8#64, 8)]
  have hwf : e.WF := wf_two (stackOk_mono hS frame_le) hf.kept hread hap
  have hm0 : Match e argS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.rsp, trivial⟩ trivial trivial
      ⟨by
        change fb m + BitVec.ofNat 64 1288 = rspOf m + 8#64 + 0#64
        rw [BitVec.add_zero]; exact NativeRustcVmX64.Field.frame_add F 8, trivial⟩
  have harg : e.load 1 0 8 = stackArg m 0 := by
    rw [NativeRustcVmX64.Arrays.load8_eq]
    change (NativeRustcVm.wordOf st.data.dmem (rspOf m + 8#64 + 0#64)).toBitVec = _
    rw [BitVec.add_zero]
    unfold stackArg
    apply congrArg UInt64.toBitVec
    apply NativeRustcVm.wordOf_congr
    intro i hi
    apply hf.get?_eq
    rintro (⟨r, hr, _⟩ | h)
    · cases hr
    · have hN : N ≤ (rspOf m).toNat := hS.1
      have hR : (rspOf m).toNat + 16 ≤ 2 ^ 64 := hArgs.2
      have hn : NoWrap (stackBelow m N) N :=
        NativeRustcVm.NoWrap.mono (stack_noWrap hS) (Nat.le_add_right _ _)
      have ha : ((rspOf m + 8#64) + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + 8 + i := by
        rw [toNat_add_ofNat _ _ (by rw [hsp8]; omega), hsp8]
      change InRange (stackBelow m N) N ((rspOf m + 8#64) + BitVec.ofNat 64 i) at h
      rw [Sym.inRange_iff hn, NativeRustcVmX64.Arrays.stackBelow_toNat hN, ha] at h
      omega
  have htab8 : (tab m).size.toUInt64.toBitVec.toNat = (tab m).size := by
    rw [UInt64.toNat_toBitVec, toNat_toUInt64 (by change (tab m).size ≤ 31 at htl; omega)]
  have hwhat : e.load 0 216 8 = (tab m).size.toUInt64.toBitVec := by
    have hw := h.what.2.1
    rw [Array.length_toList, what_size] at hw
    exact loadWord (show e.regions[0]? = some (fb m, F + 8) from rfl) hw
  have hlt : (e.load 0 216 8).ult 32#64 = true := by
    rw [hwhat, ult_ofNat (by decide : 32 < 2 ^ 64), htab8, decide_eq_true_eq]
    exact Nat.lt_succ_of_le htl
  let minSym := Sym.ite (.not (.cmp .ult .W64 (.load 0 216 8) (.load 1 0 8))) (.load 1 0 8) (.load 0 216 8)
  have hmin : minSym.eval e = BitVec.ofNat 64 (len m) := by
    simp only [minSym, Sym.eval, SBool.eval, CmpOp.apply, low_W64, harg, hwhat, bv_ult_toNat, htab8]
    unfold len
    rw [pt_size]
    by_cases h : (tab m).size < (stackArg m 0).toNat
    · have hlt : (tab m).size ≤ (stackArg m 0).toNat := Nat.le_of_lt h
      simp only [decide_eq_true h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right hlt]
      conv_rhs => rw [← htab8]
      rw [BitVec.ofNat_toNat]
      rfl
    · have hle : (stackArg m 0).toNat ≤ (tab m).size := Nat.le_of_not_gt h
      simp only [decide_eq_false h, Bool.not_false, ↓reduceIte, Nat.min_eq_left hle, BitVec.ofNat_toNat]
      rfl
  have hlen : len m ≤ 31 := le_trans (Nat.min_le_right _ _) htl
  have hlen0 : (BitVec.ofNat 64 (len m)).toNat = len m := NativeRustcVmX64.Arrays.toNat_ofNat_lt (by omega)
  refine exec_at (b9_in_code.trans hp.1 (by simp [b9])) run_b9 hwf (by intro l h; cases h) hpc hm0
    fun s1 hm1 hp1 ↦ ?_
  have hf1 : Fr m s1.data := stepWrite hS hf hm0 hm1 hwf rfl rfl (by native_decide) (by native_decide)
  have kb (o n : Nat) (he : o + n ≤ F + 8) (hsep : o + n ≤ 40 ∨ 64 ≤ o) :=
    keepBlock hm1 hwf (o := o) (n := n) (rfl : e.regions[0]? = some (fb m, F + 8)) he
      (by intro w hw; have hh : w.r = 0 ∧ 40 ≤ w.off ∧ w.off + w.n ≤ 64 := by
            have ok : ∀ w ∈ (after b9 argS).mem, w.r = 0 ∧ 40 ≤ w.off ∧ w.off + w.n ≤ 64 := by native_decide
            exact (after_eq run_b9 ▸ ok) w hw
          exact ⟨hh.1, by omega⟩)
  have fixed1 := h.fixed.keep hf1 (kb 64 48 (by native_decide) (by native_decide)) (kb 728 504 (by native_decide) (by native_decide))
  have base1 := h.keep fixed1 (kb 16 24 (by native_decide) (by native_decide)) (kb 112 32 (by native_decide) (by native_decide))
    (kb 216 256 (by native_decide) (by native_decide))
  have hpow : EWAt s1.data.dmem (loc m 40) (prod m j q 0) := by
    rw [show prod m j q 0 = (acc m j).2 from indProd_zero _ _ _]
    obtain ⟨hw0, hw1, hw2⟩ := NativeRustcVm.ewAt_iff.mp h.weight
    have h := ewAt_of_writes hm1 (r := 0) (o := 40) (b := fb m) (sz := F + 8) rfl (by native_decide)
      (u := .load 0 16 8) (v := .load 0 24 8) (w := .load 0 32 8)
      (by native_decide) (by native_decide) (by native_decide)
    have hw1' : WordAt st.data.dmem (loc m 24) (acc m j).2.c1 := by
      rw [show loc m 24 = loc m 16 + 8#64 from (addr_add _ 16 8).symm]; exact hw1
    have hw2' : WordAt st.data.dmem (loc m 32) (acc m j).2.c2 := by
      rw [show loc m 32 = loc m 16 + 16#64 from (addr_add _ 16 16).symm]; exact hw2
    have ld {o w} (hw : WordAt st.data.dmem (loc m o) w) :=
      loadWord (show e.regions[0]? = some (fb m, F + 8) from rfl) hw
    rw [eval_load, eval_load, eval_load, ld hw0, ld hw1', ld hw2'] at h
    generalize (acc m j).2 = a at h ⊢
    cases a; simpa [NativeRustcVmX64.ewArg] using h
  have hz : (BitVec.ofNat 64 (len m) == 0#64) = decide (len m = 0) := by
    rw [bv_beq_toNat, hlen0]; rfl
  let branch := (! CmpOp.apply .eq .W8
      (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (e.load 0 16 8)
        (if CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (minSym.eval e) (minSym.eval e)) 0#64 then 1#64 else 0#64))
        (BinOp.apply .merge .W8 (e.regs .rax)
          (if !CmpOp.apply .ult .W64 (e.load 0 216 8) 32#64 then 1#64 else 0#64))) 0#64)
  have hc : branch = decide (len m = 0) := by
    unfold branch
    rw [hmin]
    have he : CmpOp.apply .ult .W64 (e.load 0 216 8) 32#64 = true := hlt
    rw [he]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [byteTest]
    simpa only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] using hz
  have hpc1 : s1.pc = if len m = 0 then Host.addrOf (k + b6Offset) else Host.addrOf (k + b10Offset) := by
    have hpc0 : s1.pc = (if branch = true then Labels.label label_9 else Host.addrOf (k + b9Offset + b9.length)) := hp1
    rw [hc, Nat.add_assoc, b9_next, hp.label label_9_at, show label_9Offset = b6Offset from rfl] at hpc0
    simpa only [decide_eq_true_eq] using hpc0
  by_cases hzero : len m = 0
  · rw [ite_eq_left hzero] at hpc1
    exact onZero s1 hpc1 base1 ((hm1.regs .rbp (.reg .rbp) rfl).trans hr) (hzero ▸ hpow)
  · rw [ite_eq_right hzero] at hpc1
    let e1 := frameEnv m s1.data F
    have hwf1 : e1.WF := hf1.wf hS frame_le
    refine exec_at (b10_in_code.trans hp.1 (by simp [b10])) run_b10 hwf1 (by intro l h; cases h) hpc1
      hf1.mid_match fun s2 hm2 hp2 ↦ ?_
    rw [Nat.add_assoc, b10_next] at hp2
    have hf2 := hf1.of_block hf1.mid_match hm2 hwf1 rfl (by native_decide)
    have hd : s2.data.dmem = s1.data.dmem := hm2.dmem_eq hwf1 rfl
    have base2 := base1.keep (fixed1.keep hf2 (fun _ _ ↦ by rw [hd]) (fun _ _ ↦ by rw [hd]))
      (fun _ _ ↦ by rw [hd]) (fun _ _ ↦ by rw [hd]) (fun _ _ ↦ by rw [hd])
    have hr14 : reg s2.data .r14 = reg m .r9 :=
      (hm2.regs .r14 (.load 0 72 8) rfl).trans
        (loadWord (show e1.regions[0]? = some (fb m, F + 8) from rfl) fixed1.point)
    have hR15 : reg s2.data .r15 = BitVec.ofNat 64 (len m) :=
      (hm2.regs .r15 (.reg .r15) rfl).trans ((hm1.regs .r15 minSym rfl).trans hmin)
    refine onProduct s2 hp2 ⟨base2, Nat.pos_of_ne_zero hzero, ?_, ?_, by simpa only [Nat.sub_zero] using hR15, hd ▸ hpow⟩
    · simpa only [Nat.mul_zero, off, NativeRustcVm.addr_add_zero] using hr14
    · exact hm2.regs .r12 (.ptr 0 224) rfl

/-- Read one query and evaluate its subspace entries before the product loop. -/
theorem outerStep (hp : Placed code k) (hat : AtTableSpec) (p : Pre m) {st : MachineState} {j : Nat}
    (hpc : st.pc = Host.addrOf (k + b8Offset)) (h : Outer m j st.data)
    (onZero : ∀ q s, s.pc = Host.addrOf (k + b6Offset) → ProdBase m j q s.data →
      reg s.data .rbp = loc m 152 → EWAt s.data.dmem (loc m 40) (prod m j q (len m)) →
      Eventually (step1 Host.exe) (Goal m) s)
    (onProduct : ∀ q s, s.pc = Host.addrOf (k + b11Offset) → Inner m j q 0 s.data →
      Eventually (step1 Host.exe) (Goal m) s) : Eventually (step1 Host.exe) (Goal m) st := by
  have hS := p.1.1
  have hqIn := p.1.2.2.1
  have hg := p.1.2.2.2.2.2.2.2
  have hf := h.fixed.fr
  let qa := off (reg m .rdx) (8 * j)
  let q := (qs m)[j]'h.hj
  have hqSpan : WhirIn m qa 8 N := WhirIn.sub hqIn (by have hj := h.hj; rw [qs_size] at hj; omega)
  let env := Env.ofMachine st.data [(fb m, F + 8), (qa, 8)] (fun _ ↦ 0) (Host.addrOf (k + b9Offset)).toBitVec
  have hwf : env.WF := wf_two (stackOk_mono hS frame_le) hf.kept (hf.readable hqSpan.1)
    (NativeRustcVmX64.Arrays.apart_symm (apart_frame' hS frame_le hqSpan.2))
  have hm0 : Match env qS st.data := by
    change Match _ (init [1288, 8] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]) _
    exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.rsp,
      by change reg st.data .r15 = qa + 0#64; rw [BitVec.add_zero]; exact h.ptr, trivial⟩ trivial trivial trivial
  have hqVal : q = NativeRustcVm.wordOf m.dmem qa := by
    simp [q, qa, qs, wordSlice, NativeRustcVm.wordsOf, off]
  have hqW : WordAt st.data.dmem qa q := by
    rw [hqVal]
    exact NativeRustcVmX64.Arrays.wordAt_congr (NativeRustcVm.wordAt_of_mapped hqSpan.1.1)
      (hf.get?_arg hS hqSpan (by simp))
  have hts : (tab m).size ≤ rootCap := by simpa only [Array.length_toList] using h.fixed.table.1
  have htn : (tab m).size.toUInt64.toBitVec.toNat = (tab m).size := by
    rw [UInt64.toNat_toBitVec, toNat_toUInt64 (by change (tab m).size ≤ 31 at hts; omega)]
  have htsb : 736 + 16 * (tab m).size ≤ F := by
    change (tab m).size ≤ 31 at hts
    change 736 + 16 * (tab m).size ≤ 1280
    omega
  refine exec_at (b8_in_code.trans hp.1 (by simp [b8])) run_b8 hwf
    (by intro _ _; rw [Env.ofMachine_ret, Nat.add_assoc, b8_next]) hpc hm0 fun s1 hm1 hp1 ↦ ?_
  rw [Nat.add_assoc, b8_next] at hp1
  have hfoot : CallFoot qS (after b8 qS) := by unfold CallFoot; native_decide
  have hfoot1 := after_eq run_b8 ▸ hfoot
  have hsp := rsp_call hm1 hfoot1.2.1
  have hk := fun p h ↦ hm1.kept hwf p (hf.kept p h)
  have h0 : reg s1.data .rdi = loc m 216 := hm1.regs .rdi (.ptr 0 216) rfl
  have h1 : reg s1.data .rsi = loc m 736 := (hm1.regs .rsi (.load 0 80 8) rfl).trans
    (loadWord (show env.regions[0]? = some (fb m, F + 8) from rfl) h.fixed.tablePtr)
  have h2 : reg s1.data .rdx = (tab m).size.toUInt64.toBitVec := (hm1.regs .rdx (.reg .rdx) rfl).trans h.count
  have h3 : reg s1.data .rcx = q.toBitVec := (hm1.regs .rcx (.load 1 0 8) rfl).trans
    (loadWord (show env.regions[1]? = some (qa, 8) from rfl) (by
      change WordAt st.data.dmem (off qa 0) q
      rwa [off, NativeRustcVm.addr_add_zero]))
  have hpre : SubspaceAtTablePre s1.data := by
    rw [SubspaceAtTablePre, h0, h1, h2, htn]
    refine ⟨stackOk_callee hS hk hsp at_le, hts,
      localIn hS hk hsp (by native_decide) (by native_decide) (by omega) at_le,
      localIn hS hk hsp (by native_decide) (by native_decide) (by native_decide) at_le,
      locApart hS (by native_decide) (by native_decide) (.inl (by native_decide)), ?_⟩
    refine hf.got_after hS at_le hg hwf hm1 (fun w h ↦ ⟨(hfoot1.2.2 w h).1,
      le_trans (hfoot1.2.2 w h).2 (by native_decide)⟩) hsp ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · have hb := NativeRustcVmX64.Whir.Leaf.fb_toNat hS frame_le (j := 736) (by native_decide)
      have hf := (frame_ok hS frame_le).2.2
      change (fb m).toNat ≤ (loc m 736).toNat ∧ _
      rw [hb, hf]; omega
    · have hb := NativeRustcVmX64.Whir.Leaf.fb_toNat hS frame_le (j := 216) (by native_decide)
      have hf := (frame_ok hS frame_le).2.2
      change (fb m).toNat ≤ (loc m 216).toNat ∧ _
      have hle : 216 + whatBytes ≤ F := by native_decide
      change (fb m).toNat ≤ (loc m 216).toNat ∧
        (loc m 216).toNat + whatBytes ≤ (fb m).toNat + F
      rw [hb, hf]; omega
  have kb (o n : Nat) (he : o + n ≤ F + 8)
      (hw : ∀ w ∈ (after b8 qS).mem, w.r = 0 ∧ (w.off + w.n ≤ o ∨ o + n ≤ w.off)) :=
    keepBlock hm1 hwf (o := o) (n := n) (rfl : env.regions[0]? = some (fb m, F + 8)) he (after_eq run_b8 ▸ hw)
  have ht := h.fixed.table.2.2
  rw [show off (loc m 728) 8 = loc m 736 from addr_add _ 728 8] at ht
  have ht1 : PairsAt s1.data.dmem (loc m 736) (tab m).toList := by
    intro i hi
    have hsz : i < 496 := by
      have h := NativeRustcVm.length_wordsBytes (pairWords (tab m).toList)
      change i < ((pairWords (tab m).toList).flatMap NativeRustcVm.wordBytes).length at hi
      have hl : (pairWords (tab m).toList).length = 2 * (tab m).size := by simp [pairWords, List.length_flatMap, List.sum_replicate, Nat.mul_comm]
      change (tab m).size ≤ 31 at hts
      omega
    rw [kb 736 496 (by native_decide) (by native_decide) i hsz]
    exact ht i hi
  refine callLocal hat hf hS at_le (o := 216) (n := whatBytes) (by native_decide) hwf hm0 hm1 hp1 hfoot1 hpre
    (fun _ ⟨_, hs, hv⟩ ↦ ⟨hv, fun p hp ↦ hs p fun h ↦ hp
      (h.elim (fun ⟨r, hr, h⟩ ↦ by rw [List.mem_singleton] at hr; subst r; exact .inl (h0 ▸ h)) .inr)⟩)
    fun s2 hp2 hf2 ⟨hv, hs, hsv⟩ ↦ ?_
  rw [h0, h1, h2, htn, h3, UInt64.ofBitVec_toBitVec] at hv
  have htread := pairsOf_of_pairsAt ht1
  rw [Array.length_toList] at htread
  rw [htread, Array.toArray_toList] at hv
  have hs' : SameOutside s1.data.dmem s2.data.dmem
      (fun p ↦ InRange (loc m 216) whatBytes p ∨ InRange (stackBelow s1.data subspaceAtTableStack) subspaceAtTableStack p) :=
    fun p hp ↦ hs p fun h ↦ hp (h.elim (fun ⟨r, hr, h⟩ ↦ by rw [List.mem_singleton] at hr; subst r; exact .inl (h0 ▸ h)) .inr)
  have kc (o n : Nat) (he : o + n ≤ F + 8) (ha : 216 + whatBytes ≤ o ∨ o + n ≤ 216) :=
    keepCall hS hsp at_le (o := o) (l := n) (by native_decide) (by native_decide) he ha hs'
  have fixed2 := h.fixed.keep hf2 ((kb 64 48 (by native_decide) (by native_decide)).trans (kc 64 48 (by native_decide) (by native_decide)))
    ((kb 728 504 (by native_decide) (by native_decide)).trans (kc 728 504 (by native_decide) (by native_decide)))
  have hcur := wordAt_of_write hm1 (r := 0) (o := 136) (b := fb m) (sz := F + 8) rfl (by native_decide)
    (v := .ptr 1 0) (by native_decide)
  have hcur1 : WordAt s1.data.dmem (loc m 136) (.ofBitVec qa) := by
    change WordAt _ _ (.ofBitVec (qa + 0#64)) at hcur
    rwa [BitVec.add_zero] at hcur
  have htot := ewAt_of_writes hm1 (r := 0) (o := 112) (b := fb m) (sz := F + 8) rfl (by native_decide)
    (u := .reg .r13) (v := .reg .r12) (w := .reg .rbx) (by native_decide) (by native_decide) (by native_decide)
  have htot1 : EWAt s1.data.dmem (loc m 112) (acc m j).1 := by
    change EWAt _ _ (NativeRustcVmX64.ewArg (reg st.data .r13) (reg st.data .r12) (reg st.data .rbx)) at htot
    rw [h.sum0, h.sum1, h.sum2] at htot
    generalize (acc m j).1 = a at htot ⊢
    cases a; simpa [NativeRustcVmX64.ewArg] using htot
  refine initProduct hp p hp2 ⟨fixed2, h.hj, rfl, kWord (kc 136 8 (by native_decide) (by native_decide)) hcur1,
    kEW (kc 112 24 (by native_decide) (by native_decide)) htot1,
    kEW ((kb 16 24 (by native_decide) (by native_decide)).trans (kc 16 24 (by native_decide) (by native_decide))) h.weight, hv⟩
    ((hsv.1 .rbp rfl).trans ((hm1.regs .rbp (.reg .rbp) rfl).trans h.dest)) hts (onZero q) (onProduct q)

end
end NativeRustcVmX64.Whir.InducedWeight
