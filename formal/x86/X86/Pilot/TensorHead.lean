module

public import X86.Pilot.TensorKit
public import X86.Pilot.TensorEntry

/-!
# `whir_induce::tensor`: the outer head

`x = s[i]`, then `grow_amortized`'s call when the capacity is short, else on to the copy.
-/

namespace X86.Pilot.Tensor

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel X86.Pilot.TensorWalks
open X86.Code.F.Whir_induce_tensor_7ea3d1ab

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- The frame's region at a point of the loop. -/
theorem frameAt {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 104 ∧ NoWrap (B m) 104 :=
  have hs96 : Stk 96 m := Stk.mono hpre.stk (by have := hpre.stk.sp; omega)
  ⟨hs96.frame.1.of_kept hk, hs96.frame.2⟩

/-- **The outer head**: on to `grow_amortized`'s call or to the copy. -/
theorem head {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {c : Nat}
    {st : MachineState} (hH : Hd k m i p c st) :
    Eventually (stepX) (fun st' => AtGrow k m i p c st' ∨ AtCpy k m i p c st') st := by
  have hc := hH.core
  have hk := hc.cf.kept
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  obtain ⟨hRm, hRn⟩ := frameAt hpre hk
  obtain ⟨hsm, hsn, hse⟩ := sElem hpre hc.lt hk
  have sW := hpre.sW
  unfold Apart at sW
  unfold NoWrap at hRn
  have hlt := hc.lt
  have hRn' : NoWrap (B m) 104 := hRn
  have aBs : Apart (B m) 104 (sOf m + BitVec.ofNat 64 (8 * i)) 8 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(B m, 104), (sOf m + BitVec.ofNat 64 (8 * i), 8)] (fun _ => 0)
    (Host.addrOf (k + 83)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hsm, hsn⟩, trivial⟩ (List.pairwise_pair.mpr aBs)
  have hm : Match E S27 st.data := by
    have h0 : Match E (init [104, 8] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st.data .r14 = E.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := sOf m + BitVec.ofNat 64 (8 * i)) (n := 8) rfl, hc.r14,
      show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  ok_split w27_ok with hspG hdiG hsiG hdxG hcxG h8G h13G h15G hkpG hwwG hrG hspC h13C h15C hkpC hmC hrC
  have hx : (Sym.load 1 0 8).eval E = xAt m i := by
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl hsm (by decide), BitVec.add_zero]
    exact x_of hpre hc.lt hc.fr
  have hc64 : c < 2 ^ 64 := by have := hc.blk.c63; omega
  have hcond : ∀ b, (SBool.and (.not (.cmp .ult .W64 (.reg .rbp) (.bin .sub .W64 (.reg .rbx) (.reg .rbp))))
      (.not (.cmp .eq .W64 (.reg .rbp) (.bin .sub .W64 (.reg .rbx) (.reg .rbp))))).eval E = b →
      (b = true ↔ c < 2 * 2 ^ i) := fun b h => grow_iff hc64 hH.le hH.rbx hH.rbp h
  refine walk_then hp w27 hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hlt : c < 2 * 2 ^ i := (hcond _ hc1.1).mp rfl
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := by
      have h := hm1.sameOutside_range hwf hwwG (r := 0) (b := B m) (sz := 104) (lo := 0) (hi := 8) rfl
        (hRn'.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hRG : Apart (B m) 104 base size := (Stk.mono hpre.stk (fr := 96) (by omega)).frameG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at hRG
    unfold NoWrap at b0
    have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_keep hf1 fun j hj h => by
      rw [inRange_iff (hRn'.mono (by decide)), toNat_add_ofNat _ _ (by omega)] at h
      omega
    have hcf1 : CallFrame m (B m) (ws m) st1.data :=
      X86.Cfg.CallFrame.walk1 hc.cf hm1 hwf hwwG (r := 0) (sz := 104) rfl rfl rfl
    exact ⟨hpc1.1, hpc1.2, hc.slot hpre hf1 hcf1 (hm1.regs .r14 _ (keeps_reg hkpG (q := .r14) (by simp))) hl1 hk1,
      (hm1.regs .rdi _ hdiG).trans (eval_ptr rfl 8), (hm1.regs .rsi _ hsiG).trans hH.rbp,
      (hm1.regs .rdx _ hdxG).trans hH.rbp, hm1.regs .rcx _ hcxG, hm1.regs .r8 _ h8G,
      (hm1.regs .rbp _ (keeps_reg hkpG (q := .rbp) (by simp))).trans hH.rbp, (hm1.regs .r15 _ h15G).trans hx,
      (hm1.regs .rsp _ hspG).trans (ptr0 rfl), hlt, hH.le,
      (vals_keep hc.blk hf1 (fun q hq => frame_in hpre (o := 8) (by decide) hq) hH.le).trans hH.vals⟩
  · have hge : 2 * 2 ^ i ≤ c := by
      have h := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff] at h
      omega
    have hw0 : writesWithin w27.S1 [] = true := by unfold writesWithin; rw [hmC]; rfl
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) :=
      (hm1.sameOutside_within hwf (lim := []) hw0).mono fun q ⟨_, hq, _⟩ => by simp at hq
    have hcf1 : CallFrame m (B m) (ws m) st1.data := X86.Cfg.CallFrame.walk1 hc.cf hm1 hwf (lim := []) hw0
      (r := 0) (sz := 104) rfl rfl rfl
    have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
      live_keep (hm1.sameOutside_within hwf (lim := []) hw0) fun _ _ ⟨_, hq, _⟩ => by simp at hq
    exact ⟨hpc1, hc.slot hpre hf1 hcf1 (hm1.regs .r14 _ (keeps_reg hkpC (q := .r14) (by simp))) hl1 (hm1.kept hwf),
      (hm1.regs .rbx _ (keeps_reg hkpC (q := .rbx) (by simp))).trans hH.rbx,
      (hm1.regs .r12 _ (keeps_reg hkpC (q := .r12) (by simp))).trans hH.r12, (hm1.regs .r13 _ h13C).trans hH.rbp,
      (hm1.regs .rbp _ (keeps_reg hkpC (q := .rbp) (by simp))).trans hH.rbp, (hm1.regs .r15 _ h15C).trans hx,
      (hm1.regs .rsp _ hspC).trans (eval_ptr rfl 8), hge, hH.le4,
      (vals_keep hc.blk hf1 (fun q hq => frame_in hpre (o := 8) (by decide) hq) hH.le).trans hH.vals⟩

end

end

end X86.Pilot.Tensor
