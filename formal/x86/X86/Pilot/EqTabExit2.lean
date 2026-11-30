module

public import X86.Pilot.EqTabExit1

/-!
# `multilinear::eq_table`: `free(low)`

From `A121`: `wF` calls `free(low)` (`low`'s capacity 1024 is not zero, so the skip is refuted); `A126`: back from
`free`, `low`'s bytes no longer data memory, the registry as at the entry but for the output's block.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt outOf rP nOf rV lenOf szOf blk)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Back from `free(low)`.** -/
structure A126 (D k : Nat) (m : MachineData) (o : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 126)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  cs : ∀ r ∈ [Reg64.rbp, .r13], reg st.data r = reg m r
  lv : ∀ p, (m.dmem.get? p).isSome → live st.data.dmem p = live m.dmem p
  frame : SameOutside m.dmem st.data.dmem (fun a => InRange (outOf m) 24 a ∨ Fr D m a)
  o0 : o ≠ 0
  oal : o.toNat % 16 = 0
  oF : Fresh m.dmem st.data.dmem o (szOf m)
  lo : live st.data.dmem o = some (szOf m)
  w0 : word st.data.dmem (outOf m) = BitVec.ofNat 64 (lenOf m)
  w8 : word st.data.dmem (outOf m + BitVec.ofNat 64 8) = o
  w16 : word st.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m)
  rows : TblAt st.data.dmem o (eqTab (rV m) (nOf m)) (lenOf m)

/-- **`free(low)`**: from `free(high)`'s return through `wF` and `free`. -/
theorem freeL {D k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m) {q o : BitVec 64} (st : MachineState)
    (hA : A121 D k m q o st) : Eventually (stepX) (A126 D k m o) st := by
  obtain ⟨-, hBm, hBn, -⟩ := frame hpre
  obtain ⟨bN, zR, r8, kN, zB, bg, hBG, hBo, oG, oW, oNw, wN⟩ := xn hpre h16
  have hk := hA.cf.kept
  have hsz : 0 < szOf m := by unfold szOf lenOf; have := Nat.two_pow_pos (nOf m); omega
  obtain ⟨qN, qK, qO, -⟩ := blkN hpre hA.qF (by decide)
  obtain ⟨oN, oK, oO, oGb⟩ := blkN hpre hA.oF hsz
  have oq := hA.oq
  have hBn' := hBn
  unfold Apart at oq
  unfold szOf lenOf at oN oK oO oGb oq
  unfold NoWrap at hBn'
  let E := Env.ofMachine st.data [(B m, 120)] (fun _ => 0) (Host.addrOf (k + 126)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hl8 : E.load 0 8 8 = BitVec.ofNat 64 1024 := (load_eq (r := 0) rfl (hBm.of_kept hk) (by decide)).trans hA.l8
  walk_open hp wF hwf hA.pc hm [hl8] [] as st1 hm1 hc1 hpc1
  ok_split wF_ok with d1 d2 d3 d4 d5 d6
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := by
    have h := hm1.sameOutside_range hwf d2 (r := 0) (sz := 120) (lo := 0) (hi := 8) rfl (hBn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hf1' : SameOutside st.data.dmem st1.data.dmem
      (fun a => (B m).toNat ≤ a.toNat ∧ a.toNat < (B m).toNat + 8) :=
    hf1.mono fun a ha => (inRange_iff (hBn.mono (by decide))).mp ha
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    hA.cf.walk hm1 hwf d2 (r := 0) (sz := 120) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hsp1 : rspOf st1.data = B m := (hm1.regs .rsp _ d4).trans (ptr0 rfl)
  have hdi : reg st1.data .rdi = q :=
    (hm1.regs .rdi _ d5).trans ((load_eq (r := 0) rfl (hBm.of_kept hk) (by decide)).trans hA.l16)
  have kr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r := fun r hr =>
    hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp d6 r hr))
  have hlv1 : ∀ p, live st1.data.dmem p = live st.data.dmem p := live_eq hf1' fun j hj hx => by
    rw [toNat_add_ofNat _ _ (by omega_only [bg, hj])] at hx
    omega_only [hx, hj, hBG]
  have hW : (win st1.data).toNat = (B m).toNat - stack := by
    unfold win
    rw [hsp1]
    exact toNat_below (by omega_only [bN, zR, zB])
  have hP : FreePre st1.data := ⟨baseAt hpre h16 hsp1 (hk.trans hk1) (hm1.df.trans hA.cf.df),
    .inr ⟨16384, by
      rw [hdi]
      exact ⟨by rw [hlv1]; exact hA.lq, hA.qF.2.2.1.of_kept hk1, hA.qF.1, hA.qF.2.2.2,
        by unfold Apart; rw [hW]; omega_only [qK, kN, zR, bN, zB]⟩⟩⟩
  have hlvq : live st1.data.dmem (reg st1.data .rdi) = some 16384 := by
    rw [hdi, hlv1]
    exact hA.lq
  have hnz : reg st1.data .rdi ≠ 0 := by rw [hdi]; exact hA.q0
  /- `free`'s changes, as numbers. -/
  have xN : ∀ a, (InRange (reg st1.data .rdi) 16384 a ∨ InRange base size a ∨ InRange (win st1.data) stack a) →
      (q.toNat ≤ a.toNat ∧ a.toNat < q.toNat + 16384) ∨ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + size) ∨
      ((B m).toNat - stack ≤ a.toNat ∧ a.toNat < (B m).toNat) := fun a ha => by
    rw [hdi] at ha
    rcases ha with ha | ha | ha
    · exact .inl ((inRange_iff qN).mp ha)
    · exact .inr (.inl ((inRange_iff bg).mp ha))
    · rw [inRange_iff (by rw [hW]; omega_only [bN, zR, zB, r8]), hW] at ha
      exact .inr (.inr ⟨ha.1, by omega_only [ha, bN, zR, zB]⟩)
  refine CallFrame.free hcf1 hpc1 hfree hP (X := fun a => InRange (reg st1.data .rdi) 16384 a ∨
    InRange base size a ∨ InRange (win st1.data) stack a) (Rf := InRange (reg st1.data .rdi) 16384)
    (fun d' hq => ⟨(hq.2 _ hlvq hnz).2.2.2.1, (hq.2 _ hlvq hnz).2.2.2.2⟩) (fun w hw j hj hx => ?_)
    fun st2 hpc2 hsp2 hq hcfo hcs2 => .done _ ?_
  · have ho : 80 ≤ w.1 ∧ w.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have hb : (B m + BitVec.ofNat 64 (w.1 + j)).toNat = (B m).toNat + (w.1 + j) :=
      toNat_add_ofNat _ _ (by omega_only [hBn', ho, hj])
    rcases xN _ hx with c | c | c <;> rw [hb] at c <;> omega_only [c, ho, hj, qK, hBG, kN, zR, bN, zB]
  obtain ⟨hnone, -, hlvo, hfr2, hso⟩ := hq.2 _ hlvq hnz
  have hf12 := hf1'.trans hfr2
  have hC : ∀ a, (((B m).toNat ≤ a.toNat ∧ a.toNat < (B m).toNat + 8) ∨
      (InRange (reg st1.data .rdi) 16384 a ∨ InRange base size a ∨ InRange (win st1.data) stack a)) →
      ((B m).toNat ≤ a.toNat ∧ a.toNat < (B m).toNat + 8) ∨ (q.toNat ≤ a.toNat ∧ a.toNat < q.toNat + 16384) ∨
      (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + size) ∨
      ((B m).toNat - stack ≤ a.toNat ∧ a.toNat < (B m).toNat) := fun a ha => by
    rcases ha with c | c
    · exact .inl c
    · exact .inr (xN a c)
  have nQ : ∀ x : BitVec 64, ¬(q.toNat ≤ x.toNat ∧ x.toNat < q.toNat + 16384) →
      ¬InRange (reg st1.data .rdi) 16384 x := fun x hx hi => by
    rw [hdi] at hi
    exact hx ((inRange_iff qN).mp hi)
  have hnm : ∀ p, (m.dmem.get? p).isSome → p ≠ q := fun p hp e => by
    have := hA.qF.2.1 0 (by decide)
    rw [BitVec.add_zero, ← e] at this
    rw [this] at hp
    exact absurd hp (by decide)
  have hkm2 : Kept m.dmem st2.data.dmem := fun a ha => hcfo.kept a (fun hr => by
    rw [hdi] at hr
    rw [fresh_none hA.qF hr] at ha
    exact absurd ha (by decide)) ha
  have oq' : o ≠ q := fun e => by
    rw [e] at oq
    have := Nat.two_pow_pos (nOf m)
    omega_only [oq, this]
  have o8 : (outOf m + BitVec.ofNat 64 8).toNat = (outOf m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [oNw])
  have o16 : (outOf m + BitVec.ofNat 64 16).toNat = (outOf m).toNat + 16 :=
    toNat_add_ofNat _ _ (by omega_only [oNw])
  refine ⟨hpc2, by rw [hsp2, hsp1], CallFrame.rebase hcfo rfl hkm2, fun r hr => ?_,
    fun p hpm => by rw [hlvo p (by rw [hdi]; exact hnm p hpm), hlv1]; exact hA.lv p (hnm p hpm) hpm,
    (hA.frame.trans hf12).mono fun a ha => ?_, hA.o0, hA.oal,
    ⟨hA.oF.1, hA.oF.2.1, mapped_out hso.2.1 (hA.oF.2.2.1.of_kept hk1) hA.oF.1
      (fun x x1 x2 => nQ x (by unfold szOf lenOf at x2; omega_only [x1, x2, oq])), hA.oF.2.2.2⟩,
    by rw [hlvo o (by rw [hdi]; exact oq'), hlv1]; exact hA.lo,
    (wkeep hf12 (by omega_only [oNw]) fun x x1 x2 hx => by
      rcases hC x hx with c | c | c | c <;> omega_only [c, x1, x2, hBo, qO, oG, oW, kN, zR, bN, zB]).trans hA.w0,
    (wkeep hf12 (by rw [o8]; omega_only [oNw]) fun x x1 x2 hx => by
      rw [o8] at x1 x2
      rcases hC x hx with c | c | c | c <;> omega_only [c, x1, x2, hBo, qO, oG, oW, kN, zR, bN, zB]).trans hA.w8,
    (wkeep hf12 (by rw [o16]; omega_only [oNw]) fun x x1 x2 hx => by
      rw [o16] at x1 x2
      rcases hC x hx with c | c | c | c <;> omega_only [c, x1, x2, hBo, qO, oG, oW, kN, zR, bN, zB]).trans hA.w16,
    tbl_keep hf12 (by unfold lenOf; omega_only [oN]) (fun x x1 x2 hx => by
      unfold lenOf at x2
      rcases hC x hx with c | c | c | c <;> omega_only [c, x1, x2, oK, oq, oGb, kN, zR, bN, zB]) hA.rows⟩
  · have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl
    have hr' : r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl <;> simp
    exact (hcs2 r hc).trans ((kr r hr').trans (hA.cs r hr))
  · have kw : (K D m).toNat + Z D (nOf m) ≤ 2 ^ 64 := by omega_only [wN]
    rcases ha with ha | (c | (c | c | c))
    · exact ha
    · refine .inr (.inl ((inRange_iff kw).mpr ?_))
      omega_only [c, kN, zR, bN, zB]
    · rw [hdi] at c
      exact .inr (.inr (.inr (fresh_none hA.qF c)))
    · exact .inr (.inr (.inl c))
    · rw [inRange_iff (by rw [hW]; omega_only [bN, zR, zB, r8]), hW] at c
      refine .inr (.inl ((inRange_iff kw).mpr ?_))
      omega_only [c, kN, zR, bN, zB]

end

end

end X86.Pilot.EqTab
