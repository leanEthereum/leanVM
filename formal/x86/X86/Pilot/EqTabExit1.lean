module

public import X86.Pilot.EqTabExitKit
public import X86.Cfg.Tac2Kit

/-!
# `multilinear::eq_table`: the output's length, `free(high)`

From `dispatch`'s return (`At116`): `wD` stores the output's length `1 << n` and calls `free(high)` (`high`'s capacity
`2^(n-10)` is not zero, so the skip is refuted); `A121`: back from `free`, `high`'s bytes no longer data memory.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt outOf rP nOf rV lenOf szOf blk)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Back from `free(high)`.** -/
structure A121 (D k : Nat) (m : MachineData) (q o : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 121)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  cs : ∀ r ∈ [Reg64.rbp, .r13], reg st.data r = reg m r
  q0 : q ≠ 0
  qF : Fresh m.dmem st.data.dmem q 16384
  lq : live st.data.dmem q = some 16384
  lv : ∀ p, p ≠ q → (m.dmem.get? p).isSome → live st.data.dmem p = live m.dmem p
  frame : SameOutside m.dmem st.data.dmem (fun a => InRange (outOf m) 24 a ∨ Fr D m a)
  l8 : word st.data.dmem (B m + BitVec.ofNat 64 8) = BitVec.ofNat 64 1024
  l16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = q
  o0 : o ≠ 0
  oal : o.toNat % 16 = 0
  oF : Fresh m.dmem st.data.dmem o (szOf m)
  lo : live st.data.dmem o = some (szOf m)
  oq : Apart o (szOf m) q 16384
  w0 : word st.data.dmem (outOf m) = BitVec.ofNat 64 (lenOf m)
  w8 : word st.data.dmem (outOf m + BitVec.ofNat 64 8) = o
  w16 : word st.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m)
  rows : TblAt st.data.dmem o (eqTab (rV m) (nOf m)) (lenOf m)

/-- **`free(high)`**: from `dispatch`'s return through `wD` and `free`. -/
theorem freeH {D k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m) {q h o : BitVec 64} (st : MachineState)
    (hA : At116 D k m q h o st) : Eventually (stepX) (A121 D k m q o) st := by
  obtain ⟨-, hBm, hBn, -⟩ := frame hpre
  obtain ⟨bN, zR, r8, kN, zB, bg, hBG, hBo, oG, oW, oNw, wN⟩ := xn hpre h16
  have hM := hA.mid
  have hk := hM.cf.kept
  have hs0 : 0 < 16 * 2 ^ (nOf m - 10) := by have := Nat.two_pow_pos (nOf m - 10); omega
  have hsz : 0 < szOf m := by unfold szOf lenOf; have := Nat.two_pow_pos (nOf m); omega
  obtain ⟨hN, hK, hO, -⟩ := blkN hpre hM.hF hs0
  obtain ⟨oN, oK, oO, oGb⟩ := blkN hpre hA.oF hsz
  have oh := hA.oh
  have qh := hM.qh
  have hBn' := hBn
  unfold Apart at oh qh
  unfold szOf lenOf at oN oK oO oGb oh
  unfold NoWrap at hBn'
  let E := Env.ofMachine st.data [(B m, 120), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 121)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm.of_kept hk, hBn⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩] [hBo]
  have h0 : Match E (init [120, 24] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hm : Match E SD st.data := h0.withAlias (by
      show st.data.regs.get64 .r15 = _
      rw [Env.base_eq (b := outOf m) (n := 24) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hA.r15)
  have hl56 : E.load 0 56 8 = BitVec.ofNat 64 (2 ^ (nOf m - 10)) :=
    (load_eq (r := 0) rfl (hBm.of_kept hk) (by decide)).trans hM.h0
  have hp0 : 0 < 2 ^ (nOf m - 10) := Nat.two_pow_pos _
  have hlt : 2 ^ (nOf m - 10) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := hpre.n58; omega)
  walk_open hp wD hwf hA.pc hm [hl56] [hp0, hlt] as st1 hm1 hc1 hpc1
  ok_split wD_ok with d1 d2 d3 d4 d5 d6 d7
  have hf1 : SameOutside st.data.dmem st1.data.dmem (fun a => ((B m).toNat ≤ a.toNat ∧ a.toNat < (B m).toNat + 8) ∨
      ((outOf m).toNat + 16 ≤ a.toNat ∧ a.toNat < (outOf m).toNat + 24)) :=
    (hm1.sameOutside_within hwf d3).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · have hb' : ([(B m, 120), (outOf m, 24)] : List (BitVec 64 × Nat))[0]? = some (b, sz) := hb
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inl ⟨by omega, h2⟩
      · have hb' : ([(B m, 120), (outOf m, 24)] : List (BitVec 64 × Nat))[1]? = some (b, sz) := hb
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inr ⟨h1, h2⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (B m) (ws m) st1.data := hM.cf.walk hm1 hwf d3 (r := 0) (sz := 120) rfl
    (by simp [wordsAvoid, ws]) fun q' hq' hne b sz' hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · exact absurd rfl hne
      · have hb' : ([(B m, 120), (outOf m, 24)] : List (BitVec 64 × Nat))[1]? = some (b, sz') := hb
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        show Apart (outOf m) 24 (B m) 120
        unfold Apart
        omega_only [hBo]
  have hsp1 : rspOf st1.data = B m := (hm1.regs .rsp _ d5).trans (ptr0 rfl)
  have hdi : reg st1.data .rdi = h :=
    (hm1.regs .rdi _ d6).trans ((load_eq (r := 0) rfl (hBm.of_kept hk) (by decide)).trans hM.h8)
  have kr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r := fun r hr =>
    hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp d7 r hr))
  have hlv1 : ∀ p, live st1.data.dmem p = live st.data.dmem p := live_eq hf1 fun j hj hx => by
    rw [toNat_add_ofNat _ _ (by omega_only [bg, hj])] at hx
    omega_only [hx, hj, hBG, oG]
  have hW : (win st1.data).toNat = (B m).toNat - stack := by
    unfold win
    rw [hsp1]
    exact toNat_below (by omega_only [bN, zR, zB])
  have hP : FreePre st1.data := ⟨baseAt hpre h16 hsp1 (hk.trans hk1) (hm1.df.trans hM.cf.df),
    .inr ⟨16 * 2 ^ (nOf m - 10), by
      rw [hdi]
      exact ⟨by rw [hlv1]; exact hM.lh, hM.hF.2.2.1.of_kept hk1, hM.hF.1, hM.hF.2.2.2,
        by unfold Apart; rw [hW]; omega_only [hK, kN, zR, bN, zB]⟩⟩⟩
  have hlvh : live st1.data.dmem (reg st1.data .rdi) = some (16 * 2 ^ (nOf m - 10)) := by
    rw [hdi, hlv1]
    exact hM.lh
  have hnz : reg st1.data .rdi ≠ 0 := by rw [hdi]; exact hM.hnz
  /- `free`'s changes, as numbers. -/
  have xN : ∀ a, (InRange (reg st1.data .rdi) (16 * 2 ^ (nOf m - 10)) a ∨ InRange base size a ∨
      InRange (win st1.data) stack a) → (h.toNat ≤ a.toNat ∧ a.toNat < h.toNat + 16 * 2 ^ (nOf m - 10)) ∨
      (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + size) ∨
      ((B m).toNat - stack ≤ a.toNat ∧ a.toNat < (B m).toNat) := fun a ha => by
    rw [hdi] at ha
    rcases ha with ha | ha | ha
    · exact .inl ((inRange_iff hN).mp ha)
    · exact .inr (.inl ((inRange_iff bg).mp ha))
    · rw [inRange_iff (by rw [hW]; omega_only [bN, zR, zB, r8]), hW] at ha
      exact .inr (.inr ⟨ha.1, by omega_only [ha, bN, zR, zB]⟩)
  refine CallFrame.free hcf1 hpc1 hfree hP (X := fun a => InRange (reg st1.data .rdi) (16 * 2 ^ (nOf m - 10)) a ∨
    InRange base size a ∨ InRange (win st1.data) stack a) (Rf := InRange (reg st1.data .rdi) (16 * 2 ^ (nOf m - 10)))
    (fun d' hq => ⟨(hq.2 _ hlvh hnz).2.2.2.1, (hq.2 _ hlvh hnz).2.2.2.2⟩) (fun w hw j hj hx => ?_)
    fun st2 hpc2 hsp2 hq hcfo hcs2 => .done _ ?_
  · have ho : 80 ≤ w.1 ∧ w.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have hb : (B m + BitVec.ofNat 64 (w.1 + j)).toNat = (B m).toNat + (w.1 + j) :=
      toNat_add_ofNat _ _ (by omega_only [hBn', ho, hj])
    rcases xN _ hx with c | c | c <;> rw [hb] at c <;> omega_only [c, ho, hj, hK, hBG, kN, zR, bN, zB]
  obtain ⟨hnone, -, hlvo, hfr2, hso⟩ := hq.2 _ hlvh hnz
  have hf12 := hf1.trans hfr2
  have hC : ∀ a, ((((B m).toNat ≤ a.toNat ∧ a.toNat < (B m).toNat + 8) ∨
      ((outOf m).toNat + 16 ≤ a.toNat ∧ a.toNat < (outOf m).toNat + 24)) ∨
      (InRange (reg st1.data .rdi) (16 * 2 ^ (nOf m - 10)) a ∨ InRange base size a ∨
        InRange (win st1.data) stack a)) →
      ((B m).toNat ≤ a.toNat ∧ a.toNat < (B m).toNat + 8) ∨
      ((outOf m).toNat + 16 ≤ a.toNat ∧ a.toNat < (outOf m).toNat + 24) ∨
      (h.toNat ≤ a.toNat ∧ a.toNat < h.toNat + 16 * 2 ^ (nOf m - 10)) ∨
      (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + size) ∨
      ((B m).toNat - stack ≤ a.toNat ∧ a.toNat < (B m).toNat) := fun a ha => by
    rcases ha with (c | c) | c
    · exact .inl c
    · exact .inr (.inl c)
    · exact .inr (.inr (xN a c))
  have nH : ∀ x : BitVec 64, ¬(h.toNat ≤ x.toNat ∧ x.toNat < h.toNat + 16 * 2 ^ (nOf m - 10)) →
      ¬InRange (reg st1.data .rdi) (16 * 2 ^ (nOf m - 10)) x := fun x hx hi => by
    rw [hdi] at hi
    exact hx ((inRange_iff hN).mp hi)
  have hnm : ∀ p, (m.dmem.get? p).isSome → p ≠ h := fun p hp e => by
    have := hM.hF.2.1 0 hs0
    rw [BitVec.add_zero, ← e] at this
    rw [this] at hp
    exact absurd hp (by decide)
  have hkm2 : Kept m.dmem st2.data.dmem := fun a ha => hcfo.kept a (fun hr => by
    rw [hdi] at hr
    rw [fresh_none hM.hF hr] at ha
    exact absurd ha (by decide)) ha
  have oh' : o ≠ h := fun e => by
    rw [e] at oh
    have := Nat.two_pow_pos (nOf m)
    omega_only [oh, this, hs0]
  have qh' : q ≠ h := fun e => by rw [e] at qh; omega_only [qh, hs0]
  have b8 := bo hpre (c := 8) (by decide)
  have b16 := bo hpre (c := 16) (by decide)
  have o8 : (outOf m + BitVec.ofNat 64 8).toNat = (outOf m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [oNw])
  have o16 : (outOf m + BitVec.ofNat 64 16).toNat = (outOf m).toNat + 16 :=
    toNat_add_ofNat _ _ (by omega_only [oNw])
  have w16 : word st1.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m) := by
    rw [hm1.word hwf (r := 1) (sz := 24) (by rw [d4]; rfl) rfl (by decide), d1]
    exact hA.rbx
  refine ⟨hpc2, by rw [hsp2, hsp1], CallFrame.rebase hcfo rfl hkm2, fun r hr => ?_, hM.q0,
    ⟨hM.qF.1, hM.qF.2.1, mapped_out hso.2.1 (hM.qF.2.2.1.of_kept hk1) hM.qF.1
      (fun x x1 x2 => nH x (by omega_only [x1, x2, qh])), hM.qF.2.2.2⟩,
    by rw [hlvo q (by rw [hdi]; exact qh'), hlv1]; exact hM.lq,
    fun p hpq hpm => by rw [hlvo p (by rw [hdi]; exact hnm p hpm), hlv1]; exact hM.lv p hpq (hnm p hpm) hpm,
    (hM.frame.trans hf12).mono fun a ha => ?_,
    (wkeep hf12 (by rw [b8]; omega_only [hBn']) fun x x1 x2 hx => by
      rw [b8] at x1 x2
      rcases hC x hx with c | c | c | c | c <;> omega_only [c, x1, x2, hBo, hK, hBG, kN, zR, bN, zB]).trans hA.l8,
    (wkeep hf12 (by rw [b16]; omega_only [hBn']) fun x x1 x2 hx => by
      rw [b16] at x1 x2
      rcases hC x hx with c | c | c | c | c <;> omega_only [c, x1, x2, hBo, hK, hBG, kN, zR, bN, zB]).trans hA.l16,
    hA.o0, hA.oal,
    ⟨hA.oF.1, hA.oF.2.1, mapped_out hso.2.1 (hA.oF.2.2.1.of_kept hk1) hA.oF.1
      (fun x x1 x2 => nH x (by unfold szOf lenOf at x2; omega_only [x1, x2, oh])), hA.oF.2.2.2⟩,
    by rw [hlvo o (by rw [hdi]; exact oh'), hlv1]; exact hA.lo, hA.oq,
    (wkeep hf12 (by omega_only [oNw]) fun x x1 x2 hx => by
      rcases hC x hx with c | c | c | c | c <;> omega_only [c, x1, x2, hBo, hO, oG, oW, kN, zR, bN, zB]).trans hA.w0,
    (wkeep hf12 (by rw [o8]; omega_only [oNw]) fun x x1 x2 hx => by
      rw [o8] at x1 x2
      rcases hC x hx with c | c | c | c | c <;> omega_only [c, x1, x2, hBo, hO, oG, oW, kN, zR, bN, zB]).trans hA.w8,
    (wkeep hfr2 (by rw [o16]; omega_only [oNw]) fun x x1 x2 hx => by
      rw [o16] at x1 x2
      rcases xN x hx with c | c | c <;> omega_only [c, x1, x2, hBo, hO, oG, oW, kN, zR, bN, zB]).trans w16,
    tbl_keep hf12 (by unfold lenOf; omega_only [oN]) (fun x x1 x2 hx => by
      unfold lenOf at x2
      rcases hC x hx with c | c | c | c | c <;> omega_only [c, x1, x2, oK, oO, oh, oGb, kN, zR, bN, zB]) hA.rows⟩
  · have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl
    have hr' : r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl <;> simp
    exact (hcs2 r hc).trans ((kr r hr').trans (hM.cs r hr))
  · have kw : (K D m).toNat + Z D (nOf m) ≤ 2 ^ 64 := by omega_only [wN]
    rcases ha with ha | ((c | c) | (c | c | c))
    · exact ha
    · refine .inr (.inl ((inRange_iff kw).mpr ?_))
      omega_only [c, kN, zR, bN, zB]
    · exact .inl ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)
    · rw [hdi] at c
      exact .inr (.inr (.inr (fresh_none hM.hF c)))
    · exact .inr (.inr (.inl c))
    · rw [inRange_iff (by rw [hW]; omega_only [bN, zR, zB, r8]), hW] at c
      refine .inr (.inl ((inRange_iff kw).mpr ?_))
      omega_only [c, kN, zR, bN, zB]

end

end

end X86.Pilot.EqTab
