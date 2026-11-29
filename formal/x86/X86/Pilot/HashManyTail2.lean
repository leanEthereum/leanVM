module

public import X86.Pilot.HashManyTail

/-!
# Pilot: `hash_many_from_state_uninit`, the tail's whole words (turns)

A tail word's turn (`wW`): word `i` of block `nb` of the four inputs into lane `i`, the same eight bounds checks as a
block's word refuted; to the next word, or past the tail's words once lane `i + 1` is lane `w` (`wturn`, `wtail`).
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit

@[expose] public section

/-- An equality test of two offsets from one base. -/
theorem fcmp (F : BitVec 64) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (F + BitVec.ofNat 64 a) (F + BitVec.ofNat 64 b) = decide (a = b) := by
  rw [← eqN ha hb]
  apply Bool.eq_iff_iff.mpr
  simp only [CmpOp.apply, low_W64, beq_iff_eq]
  constructor
  · intro h
    have h' := congrArg (· - F) h
    simp only [BitVec.add_comm F, BitVec.add_sub_cancel] at h'
    exact h'
  · intro h
    rw [h]

section
variable [Host]

/-- What a tail word's turn gives, whichever way it leaves. -/
structure WOut (k : Nat) (m : MachineData) (g i : Nat) (st : MachineState) : Prop where
  gc : GC m g st
  c2 : CallFrame m (G m) (gw2 m g) st.data
  r15 : st.data.regs.get64 .r15 = stOf m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (136 * nbOf m + 8 * (i + 1))
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (5 * lenOf m - 136 * nbOf m - 8 * (i + 1))
  rdx : st.data.regs.get64 .rdx = inp m (4 * g) + BitVec.ofNat 64 (136 * nbOf m + 8 * (i + 1))
  rdi : st.data.regs.get64 .rdi = F m + BitVec.ofNat 64 (1088 + 32 * (i + 1))
  r14 : st.data.regs.get64 .r14 = F m + BitVec.ofNat 64 (1088 + 32 * wOf m)
  z1 : st.data.zmms.get512 .mm1 = 0
  st : StAt m st.data.dmem fun s j => stK m (4 * g + s) (nbOf m) (i + 1) j

theorem wpt {k : Nat} {m : MachineData} {d : MachineData} {g i : Nat} :
    (Sym.ptr 2 32).eval (EK k m d g (nbOf m) i) = F m + BitVec.ofNat 64 (1088 + 32 * (i + 1)) :=
  (eval_ptr rfl 32).trans (by
    rw [← add_ofNat_add, fo, show 1024 + (1088 + 32 * (i + 1)) = 2112 + 32 * i + 32 by omega])

/-- A tail word's turn, at its state `S8`. -/
theorem wout {k : Nat} {m : MachineData} (hpre : Pre m) {g i : Nat} {st : MachineState} (hW : W117 k m g i st)
    {st' : MachineState} (hm' : Match (EK k m st.data g (nbOf m) i) wW.S8 st'.data) : WOut k m g i st' := by
  have hgc := hW.gc
  obtain ⟨hlim, hil⟩ := wlim hW
  have hwf := xwf k hpre hgc hil hlim
  ok_split wW_8 with hax' hcx' hdx' hdi' hsp hkp hv1 hxor hww hr
  have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf := xxt hpre hgc hil hlim hm' hww (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨rfl, by decide, by decide⟩
    · exact .inr ⟨rfl, by decide⟩)
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have g0 := (mapG hpre hgc.cf.kept (n := 2944) (by decide)).2
  unfold NoWrap at g0
  have eI : (G m + BitVec.ofNat 64 (2112 + 32 * i)).toNat = (G m).toNat + (2112 + 32 * i) :=
    toNat_add_ofNat _ _ (by omega)
  refine ⟨GC.step hpre hgc (hgc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap))
    (hgc.cc.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap))
    ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
    (hkq .r13 (by simp)) (hkq .rbx (by simp)) hf (fun p h => xt_T hpre (by omega) h),
    hW.c2.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap), (hkq .r15 (by simp)).trans hW.r15,
    (hm'.regs .rax _ hax').trans ?_, (hm'.regs .rcx _ hcx').trans ?_, (hm'.regs .rdx _ hdx').trans ?_,
    (hm'.regs .rdi _ hdi').trans wpt, (hkq .r14 (by simp)).trans hW.r14, (hm'.vregs _ _ hv1).trans eval_zeroLanes,
    xpost hpre hgc hil hlim hW.st hm' hxor hr hf⟩
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .rax) = _
    rw [hW.rax, bvAdd]; congr 1; omega
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (st.data.regs.get64 .rcx) = _
    rw [hW.rcx]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .rdx) = _
    rw [hW.rdx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2

/-- Back at the head, word `i + 1`. -/
theorem wloop {k : Nat} {m : MachineData} {g i : Nat} {st' : MachineState} (h : WOut k m g i st')
    (hi : i + 1 < wOf m) (hpc : st'.pc = Host.addrOf (k + 117)) : W117 k m g (i + 1) st' :=
  ⟨hpc, h.gc, h.c2, h.r15, hi, h.rax, h.rcx, h.rdx, h.rdi, h.r14, h.z1, h.st⟩

/-- Past the tail's words. -/
theorem wtail {k : Nat} {m : MachineData} {g i : Nat} {st' : MachineState} (h : WOut k m g i st')
    (hi : i + 1 = wOf m) (hpc : st'.pc = Host.addrOf (k + 147)) : B147 k m g st' :=
  ⟨hpc, h.gc, h.c2, h.r15, h.r14, h.z1, hi ▸ h.st⟩

/-- **A tail word**: word `i` of block `nb` of the four inputs into lane `i`; to the next word, or past the tail's
words. -/
theorem wturn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g i : Nat} (st : MachineState)
    (hW : W117 k m g i st) :
    Eventually (step1 Host.exe) (fun st' => W117 k m g (i + 1) st' ∨ B147 k m g st') st := by
  obtain ⟨hb17, hil⟩ := wlim hW
  obtain ⟨hgl, h4L, he, hmL⟩ := xplaces hpre hW.gc hb17
  have hwl : wOf m < 17 := by unfold wOf; omega
  have hiw := hW.il
  let E := EK k m st.data g (nbOf m) i
  have hax : (Sym.reg .rax).eval E = BitVec.ofNat 64 (136 * nbOf m + 8 * i) := hW.rax
  have h12 : (Sym.reg .r12).eval E = BitVec.ofNat 64 (lenOf m) := hW.gc.r12.trans (toN _)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (4 * lenOf m) := hW.gc.r13
  have hcx : (Sym.reg .rcx).eval E = BitVec.ofNat 64 (5 * lenOf m - 136 * nbOf m - 8 * i) := hW.rcx
  have h14 : (Sym.reg .r14).eval E = F m + BitVec.ofNat 64 (1088 + 32 * wOf m) := hW.r14
  have hX1 : (Sym.bin .add .W64 (.reg .rax) (.reg .r12)).eval E =
      BitVec.ofNat 64 (136 * nbOf m + 8 * i + lenOf m) := by
    show BinOp.apply .add .W64 _ _ = _; rw [hax, h12, bvAdd]
  have hX2 : (Sym.bin .add .W64 (.reg .rax) (.bin .add .W64 (.reg .r12) (.reg .r12))).eval E =
      BitVec.ofNat 64 (136 * nbOf m + 8 * i + (lenOf m + lenOf m)) := by
    show BinOp.apply .add .W64 _ (BinOp.apply .add .W64 _ _) = _; rw [hax, h12, bvAdd, bvAdd]
  have hX3 : (Sym.bin .add .W64 (.reg .rax) (.bin .add .W64 (.reg .r12) (.bin .add .W64 (.reg .r12) (.reg .r12)))).eval
      E = BitVec.ofNat 64 (136 * nbOf m + 8 * i + (lenOf m + (lenOf m + lenOf m))) := by
    show BinOp.apply .add .W64 _ (BinOp.apply .add .W64 _ (BinOp.apply .add .W64 _ _)) = _
    rw [hax, h12, bvAdd, bvAdd, bvAdd]
  have hZ1 : (Sym.bin .sub .W64 (.reg .rcx) (.reg .r12)).eval E =
      BitVec.ofNat 64 (5 * lenOf m - 136 * nbOf m - 8 * i - lenOf m) := by
    show BinOp.apply .sub .W64 _ _ = _; rw [hcx, h12, bvSub (by omega)]
  have hZ2 : (Sym.bin .sub .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r12)) (.reg .r12)).eval E =
      BitVec.ofNat 64 (5 * lenOf m - 136 * nbOf m - 8 * i - lenOf m - lenOf m) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 _ _) _ = _; rw [hcx, h12, bvSub (by omega), bvSub (by omega)]
  have hZ3 : (Sym.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r12)) (.reg .r12)) (.reg .r12)).eval
      E = BitVec.ofNat 64 (5 * lenOf m - 136 * nbOf m - 8 * i - lenOf m - lenOf m - lenOf m) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 _ _) _) _ = _
    rw [hcx, h12, bvSub (by omega), bvSub (by omega), bvSub (by omega)]
  have hZ4 : (Sym.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r12)) (.reg .r12))
      (.reg .r12)) (.reg .r12)).eval E =
      BitVec.ofNat 64 (5 * lenOf m - 136 * nbOf m - 8 * i - lenOf m - lenOf m - lenOf m - lenOf m) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 _ _) _) _) _ = _
    rw [hcx, h12, bvSub (by omega), bvSub (by omega), bvSub (by omega), bvSub (by omega)]
  have hex : (SBool.cmp .eq .W64 (.ptr 2 32) (.reg .r14)).eval E = decide (i + 1 = wOf m) := by
    show CmpOp.apply .eq .W64 ((Sym.ptr 2 32).eval E) ((Sym.reg .r14).eval E) = _
    rw [wpt, h14, fcmp _ (by omega) (by omega)]
    simp only [Nat.add_left_cancel_iff, Nat.mul_left_cancel_iff (show 0 < 32 by decide)]
  refine walk_then hp wW (xwf k hpre hW.gc hil hb17) (by walk_ret) hW.pc (ew_match hpre hW)
    ⟨fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hax h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ1 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hX1 h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ2 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hX2 h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ3 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hX3 h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ4 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl (wloop (wout hpre hW hm') ?_ hpc')),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (wtail (wout hpre hW hm') ?_ hpc')), trivial⟩
  · have hc1 : (!((SBool.cmp .eq .W64 (.ptr 2 32) (.reg .r14)).eval E)) = true := hc.1
    rw [hex] at hc1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    omega
  · have hc1 : (!((SBool.cmp .eq .W64 (.ptr 2 32) (.reg .r14)).eval E)) = false := hc.1
    rw [hex] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    exact hc1

/-- **The tail's whole words**: from word 0, past them. -/
theorem twords {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState)
    (hW : W117 k m g 0 st) : Eventually (step1 Host.exe) (B147 k m g) st :=
  Sym.loop (Q := B147 k m g) (fun j st => ∃ i, j = wOf m - i ∧ W117 k m g i st)
    (fun _ st ⟨i, hj, hW⟩ => Eventually.mono (wturn hp hpre st hW) fun st' h =>
      h.elim (fun hW' => .inr ⟨wOf m - (i + 1), by have := hW.il; omega, i + 1, rfl, hW'⟩) .inl)
    ⟨0, rfl, hW⟩

end

end

end X86.Pilot.HashMany
