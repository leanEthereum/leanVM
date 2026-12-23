module

public import NativeRustcVmX64.Field.ScaledMul.Exec
public import NativeRustcVmX64.Spec.Scaled
import NativeRustcVmX64.Field.LinSound
public import NativeRustcVmX64.Arrays.Common
public meta import NativeRustcVmX64.Field.ScaledMul.Exec

/-! x86-64 cubic `Scaled::mul`: once per window, load one entry from each of three tables. -/

namespace NativeRustcVmX64.Field.ScaledMul

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Field
  NativeRustcVmX64.Vm.ScaledMul NativeRustcVmX64.Arrays NativeRustcVmX64.Field
open NativeRustcVm (EWAt WordAt)
open NativeVm.Model.Scaled (windowOf)

@[expose] public section

/-- The selected entry in window `j` of the `t`th group of tables. -/
def selected (s : Scaled) (t j : Nat) (c : UInt64) : EW :=
  (s.tables.getD (11 * t + j) #[]).getD (windowOf c j) 0

/-- The model's accumulator before window `j`. -/
def partialMul (s : Scaled) (a : EW) (j : Nat) : EW :=
  (List.range j).foldl (fun x i ↦ x + selected s 0 i a.c0 + selected s 1 i a.c1 +
    selected s 2 i a.c2) 0

end

public section

set_option linter.concreteInstances false

private theorem partial_model (s : Scaled) (a : EW) : partialMul s a 11 = s.mul a := by
  simp [partialMul, Scaled.mul, selected, scaledWindows]

private theorem partial_succ (s : Scaled) (a : EW) (j : Nat) :
    partialMul s a (j + 1) = partialMul s a j + selected s 0 j a.c0 +
      selected s 1 j a.c1 + selected s 2 j a.c2 := by
  rw [partialMul, List.range_succ, List.foldl_append]
  rfl

private theorem window_lt (c : UInt64) (j : Nat) : windowOf c j < 64 := by
  unfold windowOf
  rw [UInt64.toNat_mod]
  exact Nat.mod_lt _ (by native_decide)

private theorem shiftCount_eq (y : BitVec 64) (h : y.toNat < 64) : shiftCount .W64 y = y.toNat := by
  unfold shiftCount shiftMask
  rw [toNat_low, show Width.W8.bits = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) (by omega)

private theorem and63 (x : BitVec 64) :
    BinOp.apply .and .W32 x (BitVec.ofNat 64 63) = x &&& 63#64 :=
  Lin.and32_apply x (by native_decide)

private theorem window_eval [Labels] (env : Env) (r : Reg64) {j : Nat} (hj : j < 11)
    (hc : env.regs .rcx = BitVec.ofNat 64 (6 * j)) :
    ((windowS r).eval env).toNat = windowOf (UInt64.ofBitVec (env.regs r)) j := by
  have hcnt : shiftCount .W64 (env.regs .rcx) = 6 * j := by
    rw [hc, shiftCount_eq _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  show (BinOp.apply .and .W32 (BinOp.apply .shr .W64 (env.regs r) (env.regs .rcx)) 63#64).toNat = _
  rw [and63]
  simp only [BinOp.apply, low_W64, ext_W64, hcnt, BitVec.toNat_and,
    windowOf, UInt64.toNat_mod, UInt64.toNat_shiftRight, UInt64.toNat_ofBitVec, scaledWindow]
  rw [show (63#64).toNat = 2 ^ 6 - 1 by native_decide, Nat.and_two_pow_sub_one_eq_mod]
  have h64 : 6 * j < 64 := by omega
  have hcast : (6 * j).toUInt64.toNat = 6 * j := by
    change (6 * j) % 2 ^ 64 = 6 * j
    exact Nat.mod_eq_of_lt (by omega)
  change ((env.regs r) >>> (6 * j)).toNat % 64 =
    ((env.regs r).toNat >>> ((6 * j).toUInt64.toNat % 64)) % 64
  rw [BitVec.toNat_ushiftRight, hcast, Nat.mod_eq_of_lt h64]

private theorem triple_eval [Labels] (env : Env) (r : Reg64) {j : Nat} (hj : j < 11)
    (hc : env.regs .rcx = BitVec.ofNat 64 (6 * j)) :
    ((tripleS r).eval env).toNat = 3 * windowOf (UInt64.ofBitVec (env.regs r)) j := by
  have hw := window_lt (UInt64.ofBitVec (env.regs r)) j
  simp only [tripleS, Sym.eval, Lin.add_apply, Lin.mul_apply, BitVec.toNat_add, BitVec.toNat_mul,
    window_eval env r hj hc, show (2#64).toNat = 2 by native_decide]
  omega

private theorem index_eval [Labels] (env : Env) (r : Reg64) {j : Nat} (hj : j < 11)
    (hc : env.regs .rcx = BitVec.ofNat 64 (6 * j)) :
    ((indexS r).eval env).toNat = 24 * windowOf (UInt64.ofBitVec (env.regs r)) j := by
  have hw := window_lt (UInt64.ofBitVec (env.regs r)) j
  simp only [indexS, Sym.eval, Lin.mul_apply, BitVec.toNat_mul, triple_eval env r hj hc,
    show (8#64).toNat = 8 by native_decide]
  omega

private theorem entry_at {d : DataMem} {b : BitVec 64} {s : Scaled} (hs : ScaledAt d b s)
    {t j : Nat} (ht : t < 3) (hj : j < 11) (c : UInt64) :
    EWAt d (b + BitVec.ofNat 64 (1536 * (11 * t + j) + 24 * windowOf c j)) (selected s t j c) := by
  have htable : 11 * t + j < s.tables.size := by rw [hs.1]; change 11 * t + j < 33; omega
  obtain ⟨hsize, hentries⟩ := hs.2 _ htable
  have hn := window_lt c j
  have hentry : windowOf c j < s.tables[11 * t + j].toList.length := by
    rw [Array.length_toList, hsize]; exact hn
  have hget : selected s t j c = s.tables[11 * t + j].toList[windowOf c j] := by
    have hb : windowOf c j < s.tables[11 * t + j].size := by rw [hsize]; exact hn
    simp [selected, Array.getD, htable, hb]
  rw [hget]
  have he := hentries.getElem hentry
  rwa [NativeRustcVm.Transcript.off, Sym.addr_add] at he

private theorem load_selected [Labels] {env : Env} {s : Scaled} {b : BitVec 64} {j t : Nat}
    (hs : ScaledAt env.mem0 b s) (hb : env.base 0 = b + BitVec.ofNat 64 (1536 * j))
    (ht : t < 3) (hj : j < 11) (hc : env.regs .rcx = BitVec.ofNat 64 (6 * j)) {r : Reg64}
    {o : Nat} {pr : EW → UInt64}
    (hoff : ∀ a x d, EWAt d a x → WordAt d (a + BitVec.ofNat 64 o) (pr x)) :
    (Sym.loadx 0 (16896 * t + o) (indexS r) 8).eval env =
      (pr (selected s t j (UInt64.ofBitVec (env.regs r)))).toBitVec := by
  show env.load 0 (16896 * t + o + ((indexS r).eval env).toNat) 8 = _
  rw [index_eval env r hj hc]
  refine load_word (r := 0) ?_
  rw [hb, Sym.addr_add, show 1536 * j + (16896 * t + o + 24 * windowOf (UInt64.ofBitVec (env.regs r)) j) =
    (1536 * (11 * t + j) + 24 * windowOf (UInt64.ofBitVec (env.regs r)) j) + o by omega, ← Sym.addr_add]
  exact hoff _ _ _ (entry_at hs ht hj _)

private theorem eval_sum [Labels] {env : Env} {s : Scaled} {b : BitVec 64} {j : Nat}
    (hs : ScaledAt env.mem0 b s) (hb : env.base 0 = b + BitVec.ofNat 64 (1536 * j))
    (hj : j < 11) (hc : env.regs .rcx = BitVec.ofNat 64 (6 * j)) (r : Reg64)
    {o : Nat} {pr : EW → UInt64}
    (hoff : ∀ a x d, EWAt d a x → WordAt d (a + BitVec.ofNat 64 o) (pr x))
    {a : EW} (h0 : env.regs .r8 = a.c0.toBitVec) (h1 : env.regs .rdx = a.c1.toBitVec)
    (h2 : env.regs .rax = a.c2.toBitVec)
    (hacc : env.regs r = (pr (partialMul s a j)).toBitVec)
    (hadd : ∀ x y, pr (x + y) = pr x ^^^ pr y) :
    (sumS r o).eval env = (pr (partialMul s a (j + 1))).toBitVec := by
  have l0 := load_selected (r := .r8) hs hb (by decide : 0 < 3) hj hc hoff
  have l1 := load_selected (r := .rdx) hs hb (by decide : 1 < 3) hj hc hoff
  have l2 := load_selected (r := .rax) hs hb (by decide : 2 < 3) hj hc hoff
  rw [h0, UInt64.ofBitVec_toBitVec] at l0
  rw [h1, UInt64.ofBitVec_toBitVec] at l1
  rw [h2, UInt64.ofBitVec_toBitVec] at l2
  simp only [Nat.mul_zero, Nat.zero_add] at l0
  simp only [Nat.mul_one] at l1
  change (Sym.loadx 0 (33792 + o) (indexS .rax) 8).eval env = (pr (selected s 2 j a.c2)).toBitVec at l2
  change BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .xor .W64
    (env.regs r) ((Sym.loadx 0 o (indexS .r8) 8).eval env))
      ((Sym.loadx 0 (16896 + o) (indexS .rdx) 8).eval env))
        ((Sym.loadx 0 (33792 + o) (indexS .rax) 8).eval env) = _
  rw [Lin.xor_apply, Lin.xor_apply, Lin.xor_apply, hacc, l0, l1, l2, partial_succ, hadd, hadd, hadd]
  simp only [UInt64.toBitVec_xor]

private abbrev tabBase (m : MachineData) (j : Nat) := reg m .rsi + BitVec.ofNat 64 (1536 * j)

private abbrev free := [Reg64.rbp, .r12, .r13]

private theorem mem_free (r : Reg64) (h : calleeSaved r = true)
    (hn : r ∉ slots.map (·.2)) : r ∈ free := by
  cases r <;> simp_all [calleeSaved, free, slots]

private structure Inv (m0 : MachineData) (j : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = stackBelow m0 24
  out : reg m .rdi = reg m0 .rdi
  tab : reg m .rsi = tabBase m0 j + BitVec.ofNat 64 16904
  cnt : reg m .rcx = BitVec.ofNat 64 (6 * j)
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (InRange (stackBelow m0 24) 24)
  frame : SlotsAt m.dmem (stackBelow m0 24) m0 slots
  regs : ∀ r ∈ free, reg m r = reg m0 r
  arg : ∀ a, EWAt m0.dmem (reg m0 .rdx) a →
    reg m .r8 = a.c0.toBitVec ∧ reg m .rdx = a.c1.toBitVec ∧ reg m .rax = a.c2.toBitVec
  prod : ∀ s a, ScaledAt m0.dmem (reg m0 .rsi) s → EWAt m0.dmem (reg m0 .rdx) a →
    reg m .r11 = (partialMul s a j).c0.toBitVec ∧
      reg m .r10 = (partialMul s a j).c1.toBitVec ∧
      reg m .r9 = (partialMul s a j).c2.toBitVec


private theorem frame_rsp_at (m : MachineData) :
    rspOf m = stackBelow m 24 + BitVec.ofInt 64 24 := by
  rw [show (24 : Int) = ((24 + 0 : Nat) : Int) by rfl, frame_rsp 24 0]
  simp

variable [Host] {k : Nat}

private theorem enter (hp : Placed code k) {m : MachineData} (h : ScaledMulPre m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b1Offset) ∧ Inv m 0 st.data)
      ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  obtain ⟨hst, -, -, -, -, ha, hao⟩ := h
  let env := Env.ofMachine m [(stackBelow m 24, 32), (reg m .rdx, 24)]
  have e : env.WF := wf_two hst (fun _ hx ↦ hx) ha (apart_symm hao)
  have hm : Match env entryS m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨frame_rsp_at m,
      show reg m .rdx = reg m .rdx + BitVec.ofInt 64 0 by simp, trivial⟩ trivial trivial trivial
  obtain ⟨hex, hsp, htab, h0, h1, h2, hcnt, hx0, hx1, hx2, hout, hframe, hwr, hk⟩ := entry_cert
  have hb := b0_in_code.trans hp.1 (by simp [b0])
  refine exec_then hb start.run e (by rw [hex]; nofun) hm fun st hm' hpc ↦ ?_
  rw [hex] at hpc
  simp only [PcOk] at hpc
  have hsame := same01 hm' e (k0 := 24) (k1 := 0) (by native_decide) (by native_decide)
    (fun w hw ↦ Or.inl (hwr w hw))
  refine .done _ ⟨by rw [hpc, Nat.add_assoc, b0_next], ?_⟩
  refine ⟨by simpa [env, rspOf, Sym.eval] using hm'.regs .rsp _ hsp, hm'.regs .rdi _ hout,
    ?_, hm'.regs .rcx _ hcnt, hm'.kept e, fun p hp ↦ hsame p hp (by simp [InRange]), ?_,
    regs_eq_of hm hm' hk, ?_, ?_⟩
  · rw [NativeRustcX64.reg, hm'.regs .rsi _ htab, eval_add, BitVec.add_comm]
    change reg m .rsi + BitVec.ofNat 64 16904 = reg m .rsi + BitVec.ofNat 64 0 + BitVec.ofNat 64 16904
    rw [add_ofNat_zero]
  · intro p hp
    exact hm'.bytesAt_write (r := 0) rfl (by
      have hslot : ∀ p ∈ slots, p.1 + 8 ≤ 32 := by native_decide
      exact hslot p hp) (hframe p hp)
  · intro a ha'
    obtain ⟨p0, p1, p2⟩ := NativeRustcVm.ewAt_iff.mp ha'
    refine ⟨(hm'.regs .r8 _ h0).trans (load_word (r := 1) (o := 0)
      (show WordAt m.dmem (reg m .rdx + BitVec.ofNat 64 0) _ by rwa [add_ofNat_zero])),
      (hm'.regs .rdx _ h1).trans (load_word (r := 1) (o := 8) p1),
      (hm'.regs .rax _ h2).trans (load_word (r := 1) (o := 16) p2)⟩
  · exact fun _ _ _ _ ↦ ⟨hm'.regs .r11 _ hx0, hm'.regs .r10 _ hx1, hm'.regs .r9 _ hx2⟩

omit [Host] in
private theorem ptr_succ (m : MachineData) (j : Nat) :
    tabBase m j + BitVec.ofInt 64 18440 = tabBase m (j + 1) + BitVec.ofNat 64 16904 := by
  change reg m .rsi + BitVec.ofNat 64 (1536 * j) + BitVec.ofNat 64 18440 =
    reg m .rsi + BitVec.ofNat 64 (1536 * (j + 1)) + BitVec.ofNat 64 16904
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show 1536 * j + 18440 = 1536 * (j + 1) + 16904 by omega]

private theorem loop_step (hp : Placed code k) {m0 : MachineData} (h : ScaledMulPre m0)
    {j : Nat} (hj : j < 11) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b1Offset)) (hI : Inv m0 j st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (k + if j + 1 = 11 then b2Offset else b1Offset) ∧ Inv m0 (j + 1) st'.data)
      st := by
  have hsub : 1536 * j + 35328 ≤ scaledBytes := by rw [scaledBytes_val]; omega
  let env := Env.ofMachine st.data [(tabBase m0 j, 35328)]
  have hmap : Mapped st.data.dmem (reg m0 .rsi) scaledBytes :=
    fun p hp ↦ hI.kept _ (h.2.2.2.1.1 p hp)
  have e : env.WF :=
    Env.wf_of ⟨⟨NativeRustcVm.Mapped.sub hmap hsub, NativeRustcVm.NoWrap.sub h.2.2.2.1.2 hsub⟩,
      trivial⟩ (List.pairwise_singleton _ _)
  have hcnt : env.regs .rcx = BitVec.ofNat 64 (6 * j) := hI.cnt
  have hbound (r : Reg64) : ((tripleS r).eval env).toNat < 190 := by
    rw [triple_eval env r hj hcnt]
    have := window_lt (UInt64.ofBitVec (env.regs r)) j
    omega
  have hm : Match env loopS st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hI.tab, trivial⟩ trivial
    ⟨hbound .r8, hbound .rdx, hbound .rax, trivial⟩ trivial
  obtain ⟨hex, htab, hc, h11, h10, h9, hmem, hk⟩ := loop_cert
  have hb := b1_in_code.trans hp.1 (by simp [b1])
  refine exec_at hb loop.run e (by rw [hex]; nofun) hpc hm fun st' hm' hc' ↦ ?_
  have hdm := hm'.dmem_eq e hmem
  have hke := regs_eq_of hm hm' hk
  have hnext : (Sym.bin .add .W64 (.lit 6) (.reg .rcx)).eval env = BitVec.ofNat 64 (6 * (j + 1)) := by
    rw [eval_add, eval_reg, hcnt, eval_lit, ← BitVec.ofNat_add]
    congr 1
    omega
  refine .done _ ⟨?_, ?_⟩
  · rw [hex] at hc'
    simp only [PcOk, eval_not, eval_cmp_eq, hnext, eval_lit] at hc'
    by_cases hz : j + 1 = 11
    · rw [hz] at hc'
      simp only [hz, ↓reduceIte]
      have hh : ((BitVec.ofNat 64 (6 * 11)) == BitVec.ofNat 64 66) = true := by native_decide
      rw [hh] at hc'
      simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b1_next] using hc'
    · have hh : (BitVec.ofNat 64 (6 * (j + 1)) == BitVec.ofNat 64 66) = false := by
        rw [beq_ofNat _ (by native_decide), toNat_ofNat_lt (by omega)]
        exact decide_eq_false (by omega)
      rw [hh] at hc'
      simp only [Bool.not_false, ↓reduceIte] at hc'
      simpa only [hz, ↓reduceIte, show label_1Offset = b1Offset by native_decide]
        using hc'.trans (hp.label label_1_at)
  · refine ⟨(hke .rsp (by simp)).trans hI.rsp, (hke .rdi (by simp)).trans hI.out,
      (hm'.regs .rsi _ htab).trans (ptr_succ m0 j), (hm'.regs .rcx _ hc).trans hnext,
      by rw [hdm]; exact hI.kept, by rw [hdm]; exact hI.same, by rw [hdm]; exact hI.frame,
      fun r hr ↦ (hke r (by simpa [free] using List.mem_append_right [Reg64.rsp, .rdi, .rax, .rdx, .r8] hr)).trans
        (hI.regs r hr), ?_, ?_⟩
    · intro a ha
      obtain ⟨h0, h1, h2⟩ := hI.arg a ha
      exact ⟨(hke .r8 (by simp)).trans h0, (hke .rdx (by simp)).trans h1,
        (hke .rax (by simp)).trans h2⟩
    · intro s a hs ha
      obtain ⟨h0, h1, h2⟩ := hI.arg a ha
      obtain ⟨hacc0, hacc1, hacc2⟩ := hI.prod s a hs ha
      have hs' : ScaledAt env.mem0 (reg m0 .rsi) s :=
        hs.keep h.2.2.2.1.2 hI.same (fun p hin hstack ↦ by
          have hap := h.2.2.2.2.1
          have hs' := frame_noWrap (F := 24) h.1
          rw [NativeRustcVm.inRange_iff h.2.2.2.1.2] at hin
          rw [Sym.inRange_iff (by omega)] at hstack
          unfold OffStack Apart scaledMulStack at hap
          omega)
      refine ⟨(hm'.regs .r11 _ h11).trans (eval_sum (pr := EW.c0) hs' rfl hj hcnt .r11 ?_ h0 h1 h2 hacc0 (fun _ _ ↦ rfl)),
        (hm'.regs .r10 _ h10).trans (eval_sum (pr := EW.c1) hs' rfl hj hcnt .r10 ?_ h0 h1 h2 hacc1 (fun _ _ ↦ rfl)),
        (hm'.regs .r9 _ h9).trans (eval_sum (pr := EW.c2) hs' rfl hj hcnt .r9 ?_ h0 h1 h2 hacc2 (fun _ _ ↦ rfl))⟩
      · intro _ _ _ hw; simpa using (NativeRustcVm.ewAt_iff.mp hw).1
      · intro _ _ _ hw; exact (NativeRustcVm.ewAt_iff.mp hw).2.1
      · intro _ _ _ hw; exact (NativeRustcVm.ewAt_iff.mp hw).2.2

private theorem finish (hp : Placed code k) {m0 : MachineData} (h : ScaledMulPre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b2Offset)) (hI : Inv m0 11 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ ScaledMulPost m0 st'.data) st := by
  let env := Env.ofMachine st.data [(stackBelow m0 24, 32), (reg m0 .rdi, 24)]
  have ho : Readable st.data (reg m0 .rdi) 24 :=
    ⟨fun p hp ↦ hI.kept _ (h.2.1.1 p hp), h.2.1.2⟩
  have he : env.WF := wf_two h.1 hI.kept ho (apart_symm h.2.2.1)
  have hm : Match env resultS st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨show rspOf st.data = stackBelow m0 24 + BitVec.ofInt 64 0 by simpa using hI.rsp,
      show reg st.data .rdi = reg m0 .rdi + BitVec.ofInt 64 0 by simpa using hI.out, trivial⟩
    trivial trivial trivial
  obtain ⟨hex, hsp, hrestore, hk, hwr, h0, h1, h2⟩ := result_cert
  have hb := b2_in_code.trans hp.1 (by simp [b2])
  refine exec_at hb result.run he (by rw [hex]; nofun) hpc hm fun st' hm' hc ↦ ?_
  rw [hex] at hc
  simp only [PcOk] at hc
  refine .done _ ⟨hc.trans (load_ret2 h.1 (fun j hj ↦ hI.same _ (fun hs ↦ ?_))), ?_,
    ?_, ?_, ?_, fun p hp ↦ hm'.kept he p (hI.kept p hp)⟩
  · have hs' := frame_noWrap (F := 24) h.1
    have hr := h.1.2.1
    have hlo : 24 ≤ (rspOf m0).toNat := h.1.1
    rw [Sym.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), stackBelow_toNat (n := 24) h.1.1] at hs
    omega
  · exact (hm'.regs .rsp _ hsp).trans (frame_rsp 24 8)
  · intro s a hs ha
    obtain ⟨v0, v1, v2⟩ := hI.prod s a hs ha
    simp only [partial_model] at v0 v1 v2
    refine NativeRustcVm.ewAt_iff.mpr ⟨?_, ?_, ?_⟩
    · have hw := wordAt_of_write hm' (r := 1) rfl (by decide : 0 + 8 ≤ 24)
        (by simpa using h0)
      change WordAt st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 0) (UInt64.ofBitVec (reg st.data .r11)) at hw
      simpa only [add_ofNat_zero, v0, UInt64.ofBitVec_toBitVec] using hw
    · have hw := wordAt_of_write hm' (r := 1) rfl (by decide : 8 + 8 ≤ 24) h1
      change WordAt st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 8) (UInt64.ofBitVec (reg st.data .r10)) at hw
      simpa only [v1, UInt64.ofBitVec_toBitVec] using hw
    · have hw := wordAt_of_write hm' (r := 1) rfl (by decide : 16 + 8 ≤ 24) h2
      change WordAt st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 16) (UInt64.ofBitVec (reg st.data .r9)) at hw
      simpa only [v2, UInt64.ofBitVec_toBitVec] using hw
  · intro p hp'
    have hout := same01 hm' he (k0 := 0) (k1 := 24) (by native_decide) (by native_decide)
      (fun w hw ↦ Or.inr (hwr w hw)) p (by simp [InRange]) (fun h ↦ hp' (Or.inl h))
    exact hout.trans (hI.same p (fun h ↦ hp' (Or.inr h)))
  · intro r hs
    by_cases hr : r ∈ slots.map (·.2)
    · obtain ⟨⟨o, v⟩, hp', rfl⟩ := List.mem_map.mp hr
      exact (hm'.regs v _ (hrestore (o, v) hp')).trans (slot_load (r := 0) hI.frame hp')
    · have hr' := mem_free r hs hr
      exact (regs_eq_of hm hm' hk r hr').trans (hI.regs r hr')

private theorem iterate (hp : Placed code k) {m0 : MachineData} (h : ScaledMulPre m0)
    (remaining : Nat) (j : Nat) (hn : j + remaining = 11) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + if j = 11 then b2Offset else b1Offset))
    (hI : Inv m0 j st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ ScaledMulPost m0 st'.data) st := by
  induction remaining generalizing j st with
  | zero =>
    have hj : j = 11 := by omega
    subst hj
    exact finish hp h (by simpa using hpc) hI
  | succ n ih =>
    have hj : j < 11 := by omega
    refine Eventually.bind (loop_step hp h hj (by simpa [show j ≠ 11 by omega] using hpc) hI)
      fun s ⟨hpc', hi⟩ ↦ ih (j + 1) (by omega) hpc' hi

/-- **`Scaled::mul` writes the model's product to its cubic return slot.** -/
theorem scaledMul_spec (hp : Placed code k) :
    Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost := by
  intro m h
  rw [hp.label NativeRustcVmX64.Vm.ScaledMul.entry_at]
  exact Eventually.bind (enter hp h) fun st ⟨hpc, hi⟩ ↦ iterate hp h 11 0 rfl hpc hi

end

end NativeRustcVmX64.Field.ScaledMul
