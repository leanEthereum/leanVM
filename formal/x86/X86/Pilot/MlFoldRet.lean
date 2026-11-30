module

public import X86.Pilot.MlFoldL

/-!
# `multilinear::fold`: the return

At 52 the vector's words go from the frame to `out`, the saves are popped and the function returns (`ret`).
-/

namespace X86.Pilot.MlFold

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_fold

@[expose] public section

section
variable [AllocModel]

/-- `Heap` through writes apart from the registry. -/
theorem Heap.step {m d d' : MachineData} {blk : BitVec 64} (h : Heap m blk d) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) (hk : Kept d.dmem d'.dmem) :
    Heap m blk d' := by
  have hl : ∀ q, live d'.dmem q = live d.dmem q := live_eq hf hX
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨h8, hS⟩ := h.h0 hc
    exact ⟨h8, fun q => (hl q).trans (hS q)⟩
  · obtain ⟨h0, h16, hF, hA⟩ := h.h1 hc
    exact ⟨h0, h16, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩, ⟨by rw [hl]; exact hA.1,
      fun q hq => (hl q).trans (hA.2 q hq), hA.3⟩⟩

omit [AllocModel] in
theorem len_le_cap (m : MachineData) : lenOf m ≤ capOf m := by
  have h := Nat.div_mul_le_self (nOf m) (2 * wOf m)
  unfold lenOf capOf pairsOf
  rw [← Nat.mul_assoc, Nat.mul_comm (nOf m / (2 * wOf m)) 2, Nat.mul_assoc] at h
  omega

variable [XHost]

/-- **The return**. -/
theorem ret {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {blk : BitVec 64} {st : MachineState}
    (hA : AtR k m blk st) :
    Eventually (stepX) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st := by
  have hs := hpre.stk
  have hk := hA.cf.kept
  obtain ⟨hRm, hRn⟩ := hs.frame
  have oW := hpre.oW
  have o0 := hpre.oNw
  have w0 := hs.wNw
  have hR := congrArg BitVec.toNat (r_eq 144 m)
  unfold Apart at oW
  unfold NoWrap at o0 w0 hRn
  rw [toNat_add_ofNat _ _ (by omega)] at hR
  have hBo : Apart (B m) 152 (outOf m) 24 := by
    unfold Apart B
    omega
  let E := Env.ofMachine st.data [(B m, 152), (outOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hRm.of_kept hk, hs.frame.2⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, trivial⟩
    (List.Pairwise.cons (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hBo)
      (List.pairwise_singleton _ _))
  have hl0 : ∀ o, o + 8 ≤ 152 → (Sym.load 0 o 8).eval E = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (hRm.of_kept hk) ho
  have hm : Match E SR st.data := by
    have h0 : Match E (init [152, 24] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [hl0 40 (by decide), Env.base_eq (b := outOf m) (n := 24) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    exact hA.cf.words (40, reg m .rdi) (by simp [ws])
  ok_split wR_ok with hsp hpop h0 h8 h16 hww hr
  refine walk_then hp wR hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m) 24) := by
    have h := hm'.sameOutside_range hwf hww (r := 1) (b := outOf m) (sz := 24) (lo := 0) (hi := 24) rfl hpre.oNw
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hwo : ∀ o (v : Sym), o + 8 ≤ 24 → loadSym wR.S0.mem 1 o 8 = v →
      word st'.data.dmem (outOf m + BitVec.ofNat 64 o) = v.eval E := fun o v ho hv => by
    rw [← hv]
    exact hm'.word hwf (r := 1) (sz := 24) (by rw [hr]; rfl) rfl ho
  have hb : word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = blk :=
    (hwo 8 _ (by decide) h8).trans ((hl0 16 (by decide)).trans (hA.vec (16, blk) (by simp)))
  have bnw := base_nw (self := ‹AllocModel›)
  have hcl := len_le_cap m
  have h152 : B m + BitVec.ofNat 64 152 = rspOf m + 8#64 := by
    rw [show (152 : Nat) = 144 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, B_add]
  refine ⟨exit_ret (r := 0) rfl (hRm.of_kept hk) (o := 144) (by decide)
      (hA.cf.words (144, word m.dmem (rspOf m)) (by simp [ws])) hpc', exit_rsp hm' rfl hsp (k := 152) h152, ?_⟩
  rw [Post, hb]
  refine ⟨?_, ?_, hA.body.heap.step hf (fun i hi hx => not_inRange_of_apart hpre.oG.symm bnw hpre.oNw hi hx) hk',
    hA.done.keep hf fun i hi hx => ?_, (hA.body.frame.trans hf).mono fun q hq => ?_,
    exit_saved hm' rfl (hRm.of_kept hk) hpop (fun p hp => ?_) (fun q hq hn => ?_), hk.trans hk',
    hm'.df.trans hA.cf.df⟩
  · have h := hwo 0 _ (by decide) h0
    rw [BitVec.add_zero] at h
    rw [h, hl0 8 (by decide)]
    exact hA.vec (8, BitVec.ofNat 64 (capOf m)) (by simp)
  · rw [hwo 16 _ (by decide) h16, hl0 24 (by decide)]
    exact hA.vec (24, BitVec.ofNat 64 (lenOf m)) (by simp)
  · by_cases hc : capOf m = 0
    · omega
    · obtain ⟨-, -, hF, -⟩ := hA.body.heap.h1 hc
      have hap := AllocZeroed.fresh_apart hF (show 0 < 16 * capOf m by omega) hpre.oMap (by decide) hpre.oNw
      have hi' : i < 16 * capOf m := by omega
      exact not_inRange_of_apart hap hF.1 hpre.oNw hi' hx
  · rcases hq with (hq | hq | hq) | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))
    · exact .inl hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hA.cf.words (96, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hA.cf.words (104, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hA.cf.words (112, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hA.cf.words (120, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hA.cf.words (128, reg m .r15) (by simp [ws])⟩
    · exact ⟨by decide, hA.cf.words (136, reg m .rbp) (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hn

end

end

end X86.Pilot.MlFold
