module

public import X86.Pilot.TransposeProgPre

/-!
# `Folded::transpose`: after `dispatch`, the result and the return

From `dispatch`'s return (`exitPart`): `w63` writes `Folded { coefs, len, stride }` and returns; the chunks from the
join (`TransposeDispatch.rowsB`) over the entry's `v`, kept through the result's stores (fresh bytes against the
result's place).
-/

namespace X86.Pilot.TransposeProg

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.TransposeProgWalks X86.Pilot.TransposeDispatch
open X86.Code.F.Transpose
open X86.End (stackWin)

@[expose] public section

theorem keepR [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

/-- Every callee-saved register is popped. -/
theorem pops_all {q : Reg64} (hq : calleeSaved q = true) (hn : q ∉ pops.map Prod.fst) : False := by
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact hn (by simp only [pops, List.map_cons, List.map_nil, List.mem_cons]; simp)

theorem popsW {m d : MachineData} (hcf : CallFrame m (B0 m) (ws m) d) :
    ∀ x ∈ pops, x.2 + 8 ≤ 136 ∧ word d.dmem (B0 m + BitVec.ofNat 64 x.2) = m.regs.get64 x.1 := by
  intro x hx
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, hcf.words (80, reg m .rbx) (by simp [ws])⟩
  · exact ⟨by decide, hcf.words (88, reg m .r12) (by simp [ws])⟩
  · exact ⟨by decide, hcf.words (96, reg m .r13) (by simp [ws])⟩
  · exact ⟨by decide, hcf.words (104, reg m .r14) (by simp [ws])⟩
  · exact ⟨by decide, hcf.words (112, reg m .r15) (by simp [ws])⟩
  · exact ⟨by decide, hcf.words (120, reg m .rbp) (by simp [ws])⟩

section
variable [AllocModel] [XHost]

/-- **From `dispatch`'s return**: the result's stores, the pops, the return. -/
theorem exitPart {D k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre D m) {p : BitVec 64}
    {st : MachineState} (hJ : At49 D k m p st) {d4 : MachineData} (hA4 : AtCall D m p d4)
    (hf4 : SameOutside st.data.dmem d4.dmem (InRange (B0 m) 80)) (hk4 : Kept st.data.dmem d4.dmem)
    {st5 : MachineState}
    (hq5 : DispatchKit.Post D famB d4 st5.data) (hcf5 : CallFrame m (B0 m) (ws m) st5.data)
    (hpc5 : st5.pc = Host.addrOf (k + 63)) (hsp5 : rspOf st5.data = B0 m + BitVec.ofNat 64 8)
    (rbx5 : reg st5.data .rbx = outS m) (rbp5 : reg st5.data .rbp = p)
    (r135 : reg st5.data .r13 = BitVec.ofNat 64 (chunks m)) (r145 : reg st5.data .r14 = BitVec.ofNat 64 (tot m)) :
    Eventually (stepX) (Ret D m) st5 := by
  have hN := nums h
  have hV := vals h hA4
  have tb := hN.tb
  have ct := hN.ct
  have bN := hN.bN
  have zR := hN.zR
  have r8 := hN.r8
  have kN := hN.kN
  unfold Z at zR kN
  obtain ⟨b0m, b0n, b0g, b0o, -⟩ := reg0 h
  have b0m5 := b0m.of_kept hcf5.kept
  have om5 := h.oMap.of_kept hcf5.kept
  have b0o' := b0o
  unfold Apart at b0o'
  let E := Env.ofMachine st5.data [(B0 m, 136), (outS m, 40)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨b0m5, b0n⟩, ⟨om5, h.oNw⟩] [b0o']
  have hsp : st5.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hsp5
  have hbx : st5.data.regs.get64 .rbx = outS m := rbx5
  have hm : Match E S63 st5.data := by
    match_with using [S63] [hsp, hbx] []
  ok_split w63_ok with d_sp d_pop d0 d8 d16 d24 d32 d_ww d_rg
  refine walk_then hp w63 hwf (by walk_ret) hpc5 hm ⟨fun st6 ⟨hm6, _, hpc6⟩ ↦ .done _ ?_, trivial⟩
  have hW : ∀ o, o + 8 ≤ 40 → word st6.data.dmem (outS m + BitVec.ofNat 64 o) =
      (loadSym w63.S0.mem 1 o 8).eval E := fun o ho ↦ hm6.word hwf (r := 1) (sz := 40) (by rw [d_rg]; rfl) rfl ho
  have hf6 : SameOutside st5.data.dmem st6.data.dmem (InRange (outS m) 40) := by
    have h' := hm6.sameOutside_range hwf d_ww (r := 1) (sz := 40) (lo := 0) (hi := 40) rfl h.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hptr : ptrO m st6.data = p := by
    unfold ptrO
    rw [hW 8 (by decide), d8]
    exact rbp5
  have hown := hJ.own
  have hk6 : Kept st.data.dmem st6.data.dmem := (hk4.trans hq5.2.2.2.1).trans (hm6.kept hwf)
  -- What changed from the join to the return.
  have hX := (hf4.trans hq5.2.1).trans hf6
  obtain ⟨wm, wn, wg, -, -⟩ := sub h (b := stackWin (D + 320) d4) (n := D + 320)
    (by rw [kN]; unfold stackWin; rw [hA4.rsp, toNat_below (by omega), bN]; omega_only [zR])
    (by rw [kN]; unfold stackWin; rw [hA4.rsp, toNat_below (by omega), bN]; unfold Z; omega_only [zR])
  have hWn : (stackWin (D + 320) d4).toNat = (B0 m).toNat - (D + 320) := by
    unfold stackWin; rw [hA4.rsp]; exact toNat_below (by omega)
  have out0 : ∀ q, famB.out d4 0 (nOf d4) q → InRange p (16 * tot m) q := fun q hq ↦ by
    obtain ⟨-, h2⟩ := outR h hA4 hq
    rw [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, hV.n] at h2
    rwa [show 16 * tot m = 128 * chunks m by omega]
  have hlv : ∀ q, live st6.data.dmem q = live st.data.dmem q := live_eq hX fun i hi hx ↦ by
    rcases hx with (hx | hx | hx) | hx
    · exact not_inRange_of_apart (b0g.symm.mono (Nat.le_refl _) (by decide)) base_nw (b0n.mono (by decide)) hi hx
    · have hx' := out0 _ hx
      by_cases h0 : tot m = 0
      · unfold InRange at hx'; omega
      · exact not_inRange_of_apart (hown h0).2.1.2.2.2.symm base_nw (hown h0).2.1.1 hi hx'
    · exact not_inRange_of_apart wg.symm base_nw wn hi hx
    · exact not_inRange_of_apart h.oG.symm base_nw h.oNw hi hx
  refine ⟨exit_ret (r := 0) rfl b0m5 (o := 128) (by decide)
      (hcf5.words (128, word m.dmem (rspOf m)) (by simp [ws])) hpc6,
    exit_rsp hm6 rfl d_sp (k := 136) (by rw [← b0_add m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e := hW 0 (by decide)
    rw [BitVec.add_zero] at e
    rw [e, d0]
    show BinOp.apply .shl .W64 (st5.data.regs.get64 .r13) (BitVec.ofNat 64 3) = _
    rw [show st5.data.regs.get64 .r13 = _ from r135, shlK _ (by decide), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    congr 1
    omega
  · rw [hW 16 (by decide), d16]
    exact r145
  · rw [hW 24 (by decide), d24]
    show E.load 0 8 8 = _
    rw [load_eq (r := 0) rfl b0m5 (by decide)]
    exact hcf5.words (8, BitVec.ofNat 64 (lq m)) (by simp [ws])
  · rw [hW 32 (by decide), d32]
    show E.load 0 16 8 = _
    rw [load_eq (r := 0) rfl b0m5 (by decide)]
    exact hcf5.words (16, BitVec.ofNat 64 (strd m)) (by simp [ws])
  · intro h0
    obtain ⟨hp0, hF, hl⟩ := hJ.own h0
    rw [hptr, hlv]
    exact ⟨hp0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk6, hF.2.2.2⟩, hl⟩
  · rw [hptr]
    exact hJ.p8
  · intro i hi t ht
    rw [hptr]
    have h0 : tot m ≠ 0 := by omega
    have pn := (hown h0).2.1
    unfold NoWrap at pn
    have hrow := rowsB (atD h hA4) hq5.1 i (by rw [hV.n]; exact hi) t ht
    have hra : rowA d4 i = p + BitVec.ofNat 64 (128 * i) := by unfold rowA; rw [hV.outP]
    rw [hra] at hrow
    -- The chunk's words, kept through the result's stores.
    have hk : ∀ o, o + 8 ≤ 16 →
        word st6.data.dmem (p + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 (16 * t + o)) =
          word st5.data.dmem (p + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 (16 * t + o)) := fun o ho ↦
      hf6.word fun j hj hx ↦ by
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at hx
        have h1 : 128 * i + (16 * t + o + j) < 16 * tot m := by
          have : 128 * (i + 1) ≤ 128 * chunks m := Nat.mul_le_mul_left _ hi
          omega
        exact outNot (fun h0 ↦ ⟨(hown h0).1, (hown h0).2.1⟩) (mapped_in h.oMap hx)
          (inRange_self (hown h0).2.1.1 h1)
    -- The element as at the entry.
    have hx : TransposeDispatch.idx d4 i t = idx m i t := by
      unfold TransposeDispatch.idx TransposeDispatch.rOf TransposeDispatch.qOf idx
      rw [hV.W, hV.N]
    have hr : TransposeDispatch.rOf d4 i = 8 * i % strd m := by unfold TransposeDispatch.rOf; rw [hV.W]
    have hb := (atD h hA4).bnd i (by rw [hV.n]; exact hi) t ht
    rw [hr, hV.H, hx, hV.sLen] at hb
    have e1 : TransposeDispatch.eLo d4 i t = eLo m i t := by
      unfold TransposeDispatch.eLo eLo
      rw [hr, hV.H, hx, hV.srcP]
      by_cases hc : 8 * i % strd m + t < lq m
      · have := hb hc
        simp only [hc, ↓reduceIte]
        exact word_of_agree h.sNw (by omega) hA4.src
      · simp only [hc, ↓reduceIte]
    have e2 : TransposeDispatch.eHi d4 i t = eHi m i t := by
      unfold TransposeDispatch.eHi eHi
      rw [hr, hV.H, hx, hV.srcP]
      by_cases hc : 8 * i % strd m + t < lq m
      · have := hb hc
        simp only [hc, ↓reduceIte]
        exact word_of_agree h.sNw (by omega) hA4.src
      · simp only [hc, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · have := hk 0 (by decide)
      rw [Nat.add_zero] at this
      rw [this, hrow.1, e1]
    · rw [hk 8 (by decide), hrow.2, e2]
  · intro q hq
    rw [hptr] at hq
    rw [hlv]
    exact hJ.lv q hq
  · have kz : NoWrap (K D m) (Z D) := h.wNw.mono (by omega)
    have kz' := kz
    unfold NoWrap at kz'
    refine (hJ.f.trans hX).mono fun q hq ↦ ?_
    rcases hq with hq | ((hq | hq | hq) | hq)
    · exact hq.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)
    · have := (inRange_iff (b0n.mono (by decide))).mp hq
      refine .inr (.inr (.inl ((inRange_iff kz).mpr ?_)))
      rw [kN]
      unfold Z
      omega_only [this, bN, zR, r8]
    · have hx := out0 _ hq
      by_cases h0 : tot m = 0
      · unfold InRange at hx; omega
      · exact .inr (.inr (.inr (fresh_none (hown h0).2.1 hx)))
    · change InRange (stackWin (D + 320) d4) (D + 320) q at hq
      have := (inRange_iff wn).mp hq
      refine .inr (.inr (.inl ((inRange_iff kz).mpr ?_)))
      rw [kN]
      rw [hWn] at this
      have hb1 : (B0 m).toNat + 128 = (rspOf m).toNat := by omega_only [bN, zR]
      have hq1 : (B0 m).toNat - (D + 320) ≤ q.toNat := this.1
      have hq2 : q.toNat < (B0 m).toNat := by have h2 := this.2; omega_only [h2, hb1, zR]
      unfold Z
      omega_only [hq1, hq2, hb1, zR]
    · exact .inl hq
  · exact ⟨exit_saved hm6 rfl b0m5 d_pop (popsW hcf5) (fun q hq hn ↦ (pops_all hq hn).elim),
      hcf5.kept.trans (hm6.kept hwf), hm6.df.trans hcf5.df⟩

end

end

end X86.Pilot.TransposeProg
