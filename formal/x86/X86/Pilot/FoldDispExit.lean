module

public import X86.Pilot.FoldDispPre

/-!
# `Lanes::fold`: after `dispatch`, the result and the return

From `dispatch`'s return (`exitPart`): `w78` writes `Folded { coefs, len + 1, stride }` and returns; the chunks from
the join (`FoldDispFam.rows`) over the entry's values, kept through the result's stores.
-/

namespace X86.Pilot.FoldDisp

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldDispWalks X86.Pilot.FoldDispVal X86.Pilot.FoldDispFam
open X86.Pilot.TransposeProg (ofNatT mapped_in fresh_none inN shlK)
open X86.Code.F.Fold
open X86.End (stackWin)

@[expose] public section

/-- Every callee-saved register is popped. -/
theorem pops_all {q : Reg64} (hq : calleeSaved q = true) (hn : q ∉ pops.map Prod.fst) : False := by
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact hn (by simp only [pops, List.map_cons, List.map_nil, List.mem_cons]; simp)

theorem popsW {m d : MachineData} (hcf : CallFrame m (SA m) (wsS m) d) :
    ∀ x ∈ pops, x.2 + 8 ≤ 56 ∧ word d.dmem (SA m + BitVec.ofNat 64 x.2) = m.regs.get64 x.1 := by
  intro x hx
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, hcf.words (0, reg m .rbx) (by simp [wsS])⟩
  · exact ⟨by decide, hcf.words (8, reg m .r12) (by simp [wsS])⟩
  · exact ⟨by decide, hcf.words (16, reg m .r13) (by simp [wsS])⟩
  · exact ⟨by decide, hcf.words (24, reg m .r14) (by simp [wsS])⟩
  · exact ⟨by decide, hcf.words (32, reg m .r15) (by simp [wsS])⟩
  · exact ⟨by decide, hcf.words (40, reg m .rbp) (by simp [wsS])⟩

/-- `alpha`'s and `beta`'s copies as the task reads them. -/
theorem pr_ab {m d : MachineData} (hcf : CallFrame m (B m) (wsB m) d) {e : Nat} (he : e < 8) :
    NC33Model.pr d.dmem (B m + BitVec.ofNat 64 64) e = alE m ∧
      NC33Model.pr d.dmem (B m + BitVec.ofNat 64 192) e = beE m := by
  have hw : ∀ o v, (o, v) ∈ wsB m → word d.dmem (B m + BitVec.ofNat 64 o) = v := fun o v h' ↦ hcf.words (o, v) h'
  have mA : ∀ j < 16, (64 + 8 * j, if j % 2 = 0 then (alE m).1 else (alE m).2) ∈ wsB m := fun j hj ↦ by
    simp only [wsB, wsA, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
    exact .inr (.inl (.inr ⟨j, hj, rfl⟩))
  have mB : ∀ j < 16, (192 + 8 * j, if j % 2 = 0 then (beE m).1 else (beE m).2) ∈ wsB m := fun j hj ↦ by
    simp only [wsB, wsA, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
    exact .inr (.inr ⟨j, hj, rfl⟩)
  have e1 : ∀ c, B m + BitVec.ofNat 64 c + BitVec.ofNat 64 (16 * e) = B m + BitVec.ofNat 64 (c + 8 * (2 * e)) :=
    fun c ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * e = 8 * (2 * e) by omega]
  have e2 : ∀ c, B m + BitVec.ofNat 64 c + BitVec.ofNat 64 (16 * e + 8) =
      B m + BitVec.ofNat 64 (c + 8 * (2 * e + 1)) :=
    fun c ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add, show c + (16 * e + 8) = c + 8 * (2 * e + 1) by omega]
  have p0 : (2 * e) % 2 = 0 := by omega
  have p1 : (2 * e + 1) % 2 = 1 := by omega
  unfold NC33Model.pr
  refine ⟨?_, ?_⟩
  · rw [e1, e2, hw _ _ (mA (2 * e) (by omega)), hw _ _ (mA (2 * e + 1) (by omega))]
    simp only [p0, p1, ↓reduceIte, Nat.one_ne_zero]
  · rw [e1, e2, hw _ _ (mB (2 * e) (by omega)), hw _ _ (mB (2 * e + 1) (by omega))]
    simp only [p0, p1, ↓reduceIte, Nat.one_ne_zero]

section
variable [AllocModel] [XHost]

/-- **From `dispatch`'s return**: the result's stores, the pops, the return. -/
theorem exitPart {D k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre D m) {p : BitVec 64}
    {st : MachineState} (hJ : At63 D k m p st) {d4 : MachineData} (hA4 : AtCall D m p d4)
    (hf4 : SameOutside st.data.dmem d4.dmem (InRange (B m + BitVec.ofNat 64 24) 336)) (hk4 : Kept st.data.dmem d4.dmem)
    (cS4 : CallFrame m (SA m) (wsS m) d4) {st5 : MachineState}
    (hq5 : DispatchKit.Post D famB d4 st5.data) (hcf5 : CallFrame m (B m) (wsB m) st5.data)
    (hpc5 : st5.pc = Host.addrOf (k + 78)) (hsp5 : rspOf st5.data = B m + BitVec.ofNat 64 32)
    (rbx5 : st5.data.regs.get64 .rbx = BitVec.ofNat 64 (ln m + 1)) (r145 : st5.data.regs.get64 .r14 = p)
    (r135 : st5.data.regs.get64 .r13 = BitVec.ofNat 64 (tot m))
    (r155 : st5.data.regs.get64 .r15 = BitVec.ofNat 64 (cp m))
    (rbp5 : st5.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40) :
    Eventually (stepX) (Ret D m) st5 := by
  have hN := nums h
  have hV := vals h hA4
  have tb := hN.tb
  have ct := hN.ct
  have zR := hN.zR
  have r8 := hN.r8
  have kN := hN.kN
  have bL := hN.bLo
  have bH := hN.bHi
  have b32 := hN.b32
  have saN := hN.saN
  have lnb := hN.lnb
  obtain ⟨b0m, b0n, b0g, b0o, -, -, -, -, -⟩ := reg0 h
  obtain ⟨sm, sn, sg, so, -, -, -, -, -⟩ := regS h
  have kN' : (K D m).toNat + Z D = (rspOf m).toNat := by rw [kN]; exact Nat.sub_add_cancel zR
  clear kN
  have b0nw := b0n
  have snw := sn
  unfold NoWrap at b0nw snw
  have hown := hJ.own
  -- What `dispatch` wrote misses the saves.
  have hWn : (stackWin (D + 1376) d4).toNat + (D + 1376) = (B m).toNat + 24 := by
    have h24 : D + 1376 ≤ (B m + BitVec.ofNat 64 24).toNat := by
      rw [toNat_add_ofNat _ _ (by omega)]; unfold Z at zR; omega
    unfold stackWin
    rw [hA4.rsp, toNat_below h24, Nat.sub_add_cancel h24, toNat_add_ofNat _ _ (by omega)]
  have out0 : ∀ q, famB.out d4 0 (nOf d4) q → InRange p (16 * tot m) q := fun q hq ↦ by
    obtain ⟨-, h2⟩ := outR h hA4 hq
    rw [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, hV.n] at h2
    rwa [show 16 * tot m = 128 * chunks m by omega]
  have cS5 : CallFrame m (SA m) (wsS m) st5.data := cf_keep cS4 sn wsS_le hq5.2.1 (fun q hq hs ↦ by
    rcases hq with hq | hq
    · exact outNot hA4.own (mapped_in sm hs) (out0 q hq)
    · change InRange (stackWin (D + 1376) d4) (D + 1376) q at hq
      have := inN (by lia) hq
      have := (inRange_iff snw).mp hs
      lia) hq5.2.2.2.2 hq5.2.2.2.1
  have b0m5 := b0m.of_kept hcf5.kept
  have sm5 := sm.of_kept cS5.kept
  have om5 := h.oMap.of_kept hcf5.kept
  have a1 : Apart (B m) 384 (outS m) 40 := b0o
  have a2 : Apart (B m) 384 (SA m) 56 := by unfold Apart; omega
  have a3 : Apart (outS m) 40 (SA m) 56 := by have := so; unfold Apart at this ⊢; omega
  let E := Env.ofMachine st5.data [(B m, 384), (outS m, 40), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨b0m5, b0n⟩, ⟨om5, h.oNw⟩, ⟨sm5, sn⟩, trivial⟩ (by simp [E, a1, a2, a3])
  have w56 : word st5.data.dmem (B m + BitVec.ofNat 64 56) = outS m := hcf5.words (56, outS m) (by simp [wsB, wsA])
  have hm : Match E S78 st5.data := by
    have h0 : Match E (init [384, 40, 56] [(.rsp, .ptr 0 32), (.rbp, .ptr 2 40)]) st5.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hsp5.trans (eval_ptr rfl 32).symm, rbp5.trans (eval_ptr rfl 40).symm,
        trivial⟩ trivial trivial trivial
    have h1 := h0.withAlias (x := .load 0 56 8) (r := 1) (o := 0) (by
      show E.load 0 56 8 = _
      rw [load_eq (r := 0) rfl b0m5 (by decide), w56, Env.base_eq (b := outS m) (n := 40) rfl]
      simp)
    exact h1.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := B m) (n := 384) rfl]; omega)
  ok_split w78_ok with d_sp d_pop d0 d8 d16 d24 d32 d_ww d_rg
  refine walk_then hp w78 hwf (by walk_ret) hpc5 hm ⟨fun st6 ⟨hm6, _, hpc6⟩ ↦ .done _ ?_, trivial⟩
  have hW : ∀ o, o + 8 ≤ 40 → word st6.data.dmem (outS m + BitVec.ofNat 64 o) =
      (loadSym w78.S0.mem 1 o 8).eval E := fun o ho ↦ hm6.word hwf (r := 1) (sz := 40) (by rw [d_rg]; rfl) rfl ho
  have hf6 : SameOutside st5.data.dmem st6.data.dmem (InRange (outS m) 40) := by
    have h' := hm6.sameOutside_range hwf d_ww (r := 1) (sz := 40) (lo := 0) (hi := 40) rfl h.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hptr : ptrO m st6.data = p := by
    unfold ptrO
    rw [hW 8 (by decide), d8]
    exact r145
  have hk6 : Kept st.data.dmem st6.data.dmem := (hk4.trans hq5.2.2.2.1).trans (hm6.kept hwf)
  have hX := (hf4.trans hq5.2.1).trans hf6
  have hb24 : (B m + BitVec.ofNat 64 24).toNat = (B m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have bg := base_nw (self := ‹AllocModel›)
  have wg := h.wG
  have og := h.oG
  unfold NoWrap at bg
  unfold Apart at wg og
  have hw := h.wNw
  unfold NoWrap at hw
  -- Every byte `X` holds is in the stack, the buffer or the result's place.
  have hXs : ∀ q, ((InRange (B m + BitVec.ofNat 64 24) 336 q ∨ famB.out d4 0 (nOf d4) q ∨
      InRange (stackWin (D + famB.S) d4) (D + famB.S) q) ∨ InRange (outS m) 40 q) →
      InRange (K D m) (Z D) q ∨ InRange p (16 * tot m) q ∨ InRange (outS m) 40 q := fun q hq ↦ by
    rcases hq with (hq | hq | hq) | hq
    · refine .inl ((inRange_iff (x := K D m) (n := Z D) (by omega)).mpr ?_)
      have := inN (by rw [hb24]; omega) hq
      rw [hb24] at this
      unfold Z at kN' zR ⊢
      lia
    · exact .inr (.inl (out0 q hq))
    · change InRange (stackWin (D + 1376) d4) (D + 1376) q at hq
      refine .inl ((inRange_iff (x := K D m) (n := Z D) (by omega)).mpr ?_)
      have := inN (by lia) hq
      unfold Z at kN' zR ⊢
      lia
    · exact .inr (.inr hq)
  have hlv : ∀ q, live st6.data.dmem q = live st.data.dmem q := live_eq hX fun i hi hx ↦ by
    rcases hXs _ hx with hx | hx | hx
    · have := (inRange_iff (x := K D m) (n := Z D) (by omega)).mp hx
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega
    · by_cases h0 : tot m = 0
      · unfold InRange at hx; omega
      · exact not_inRange_of_apart (hown h0).2.1.2.2.2.symm base_nw (hown h0).2.1.1 hi hx
    · exact not_inRange_of_apart h.oG.symm base_nw h.oNw hi hx
  refine ⟨exit_ret (r := 2) rfl sm5 (o := 48) (by decide)
      (cS5.words (48, word m.dmem (rspOf m)) (by simp [wsS])) hpc6,
    exit_rsp hm6 rfl d_sp (k := 56) (by rw [← sa48 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e := hW 0 (by decide)
    rw [BitVec.add_zero] at e
    rw [e, d0]
    show BinOp.apply .shl .W64 (st5.data.regs.get64 .r15) (BitVec.ofNat 64 3) = _
    rw [r155, shlK _ (by decide), BitVec.toNat_ofNat]
    unfold cp
    by_cases h0 : tot m = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]
      congr 1
      omega
  · rw [hW 16 (by decide), d16]
    exact r135
  · rw [hW 24 (by decide), d24]
    exact rbx5
  · rw [hW 32 (by decide), d32]
    show E.load 0 48 8 = _
    rw [load_eq (r := 0) rfl b0m5 (by decide)]
    exact hcf5.words (48, BitVec.ofNat 64 (strd m)) (by simp [wsB])
  · intro h0
    obtain ⟨hp0, hF, hl⟩ := hJ.own h0
    rw [hptr, hlv]
    exact ⟨hp0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk6, hF.2.2.2⟩, hl⟩
  · rw [hptr]
    exact hJ.p8
  · intro i hi e he c hc
    rw [hptr]
    have h0 : tot m ≠ 0 := by omega
    have pn := (hown h0).2.1
    unfold NoWrap at pn
    have hrow := rows (atD h hA4) hq5.1 i (by rw [hV.n]; exact hi) e he c hc
    have hra : rowQ d4 i = p + BitVec.ofNat 64 (128 * i) := by unfold rowQ; rw [hV.out]
    rw [hra, val_lw (hV.lw 0 (by omega)) (hV.lw 8 (by omega)) (hV.lw 16 (by omega)) (hV.lw 24 (by omega))
      (hV.lw 32 (by omega)), hV.S, hV.al, hV.be, (pr_ab hA4.cfF he).1, (pr_ab hA4.cfF he).2] at hrow
    have hro : ∀ (a : BitVec 64) (n : Nat), Mapped m.dmem a n → NoWrap a n → Apart a n base size →
        Apart a n (K D m) (Z D + 8) → ∀ q, InRange a n q → d4.dmem.get? q = m.dmem.get? q :=
      fun a n hm hn hg hK q hq ↦ hA4.ro q (mapped_in hm hq) (fun hx ↦ by
        have hn' := hn
        unfold NoWrap at hn'
        have := (inRange_iff hn').mp hq
        have := (inRange_iff bg).mp hx
        unfold Apart at hg
        omega) fun hx ↦ by
        have hn' := hn
        unfold NoWrap at hn'
        have := (inRange_iff hn').mp hq
        have := (inRange_iff (x := K D m) (n := Z D) (by omega)).mp hx
        unfold Apart at hK
        omega
    rw [val_congr h.vNw (hro _ _ h.vMap h.vNw h.vG h.vW) h.xNw (hro _ _ h.xMap h.xNw h.xG h.xW)] at hrow
    rw [← hrow]
    refine hf6.word fun j hj hx ↦ ?_
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at hx
    have h1 : 128 * i + (16 * e + 8 * c + j) < 16 * tot m := by
      have : 128 * (i + 1) ≤ 128 * chunks m := Nat.mul_le_mul_left _ hi
      omega
    exact outNot (fun h0 ↦ ⟨(hown h0).1, (hown h0).2.1⟩) (mapped_in h.oMap hx)
      (DispatchKit.inRange_self (hown h0).2.1.1 h1)
  · intro q hq
    rw [hptr] at hq
    rw [hlv]
    exact hJ.lv q hq
  · refine (hJ.f.trans hX).mono fun q hq ↦ ?_
    rcases hq with hq | hq
    · exact hq.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)
    · rcases hXs q hq with hx | hx | hx
      · exact .inr (.inr (.inl hx))
      · by_cases h0 : tot m = 0
        · unfold InRange at hx; omega
        · exact .inr (.inr (.inr (fresh_none (hown h0).2.1 hx)))
      · exact .inl hx
  · exact ⟨exit_saved hm6 rfl sm5 d_pop (popsW cS5) (fun q hq hn ↦ (pops_all hq hn).elim),
      cS5.kept.trans (hm6.kept hwf), hm6.df.trans cS5.df⟩

end

end

end X86.Pilot.FoldDisp
