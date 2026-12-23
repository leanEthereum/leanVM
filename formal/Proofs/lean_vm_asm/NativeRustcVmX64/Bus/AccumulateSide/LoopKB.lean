module

public import NativeRustcVmX64.Bus.AccumulateSide.LoopKA
import all NativeRustcVmX64.Bus.AccumulateSide.Exec

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.AccumulateSide NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

private theorem known_select (hp : Placed code k) (h : Pre L rows bl Fm SL m0) (hee : EqSpec)
    {i : Nat} (hi : i < cA SL m0) {m : MachineData}
    (hst : St m0 noWrites (frontV SL m0 i 0) knownHead 8 m) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b3Offset) ∧
      St m0 noWrites (choiceV (frontV SL m0 i 0) (fpsBeta m0 i)) (KPart ++ KLocals) 8 d.data ∧
      NativeRustcVm.EWAt d.data.dmem (off (fb m0) 192) (fsel SL (ptA m0) i))
      ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have hif : i < SL.framework.size := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have hip : i < nA m0 := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hlen := h.fw.1
  let pa := off (stackArg m0 1) (16 + 16 * i)
  let fa := off (stackArg m0 2) (24 * i)
  let rs := [(rspOf m0 + 8#64, 80), (pa, 16), (fa, 24)]
  let ret := (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  let e := envRo m0 m rs ret
  let V := frontV SL m0 i 0
  let p := fpl SL i
  have hpl := fw_place h hif
  have hinP : In m0 pa 16 := In.sub h.slIn (by change 16 + 16 * i + 16 ≤ 968; omega) (by native_decide)
  have hfp := h.fp (by omega : 0 < nA m0)
  have hinF : In m0 fa 24 := In.sub hfp (by omega) (by native_decide)
  have hwf : e.WFRo := wfRo h hst.fr.kept (by
    intro q hq; simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h.argsIn.1
    · exact hinP.1
    · exact hinF.1)
  have h15 := hst.hd.reg (r := .r15) (i := 7) (by native_decide)
  have h13 := hst.hd.reg (r := .r13) (i := 21) (by native_decide)
  have h14 := hst.hd.reg (r := .r14) (i := 22) (by native_decide)
  have h11 := hst.hd.reg (r := .r11) (i := 8) (by native_decide)
  have h8 := hst.hd.reg (r := .rdi) (i := 9) (by native_decide)
  have hm : Match e knownS m := hst.mt ⟨rfl, rfl, rfl, rfl, trivial⟩ trivial trivial
    (allOf_append argAliases_ok ⟨by
      change m.regs.get64 .r15 + m.regs.get64 .r13 = pa + 0#64
      rw [h15, h13]; change off (stackArg m0 1) 16 + BitVec.ofNat 64 (16 * i) = _
      rw [BitVec.add_zero]; exact off_off _ _ _,
    ⟨by
      change m.regs.get64 .r14 = fa + 16#64
      rw [h14]
      change off (stackArg m0 2) (16 + 24 * i) = off (off (stackArg m0 2) (24 * i)) 16
      rw [off_off, Nat.add_comm (24 * i) 16], trivial⟩⟩)
  have x0 : e.load 2 0 8 = BitVec.ofNat 64 p.variableCount :=
    St.load h hst noWrites_outs h.slIn (rest := rs) (ret := ret) (r := 2)
      (j := 16 + 16 * i) (o' := 0) rfl (by change 16 + 16 * i + 0 + 8 ≤ 968; omega) hpl.2.2.1
  have x1 : e.load 2 8 8 = BitVec.ofNat 64 p.index :=
    St.load h hst noWrites_outs h.slIn (rest := rs) (ret := ret) (r := 2)
      (j := 16 + 16 * i) (o' := 8) rfl (by change 16 + 16 * i + 8 + 8 ≤ 968; omega)
      (by rw [← off_off]; exact hpl.2.2.2)
  have hx : NativeRustcVm.EWAt m0.dmem fa ((fpsA m0).getD i 0) := by
    have hl : i < (NativeRustcVm.ewsOf m0.dmem (stackArg m0 2) (nA m0)).length := by simpa using hip
    have he := NativeRustcVm.ewsAt_getElem (NativeRustcVm.ewsAt_of_mapped hfp.1.1.1) hl
    simpa [fpsA, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hl, fa] using he
  have hv := hst.ew_at_input h noWrites_outs hinF hx
  have hpv := loadEW (e := e) (r := 3) (j := 0) (x := (fpsA m0).getD i 0) (by
    change NativeRustcVm.EWAt m.dmem (off fa 0) _
    rw [off_zero]; exact hv)
  have hb0 : e.load 0 104 8 = (betaA m0).c0.toBitVec := hst.hd.load (r := 0) (o := 104) (i := 10) (by native_decide)
  have hb1 : e.load 0 96 8 = (betaA m0).c1.toBitVec := hst.hd.load (r := 0) (o := 96) (i := 11) (by native_decide)
  have hb2 : e.load 0 88 8 = (betaA m0).c2.toBitVec := hst.hd.load (r := 0) (o := 88) (i := 12) (by native_decide)
  have hr : exec b2 knownS = some (selKnown.out, .call eqLabel) := selKnown.run
  refine St.run h (rest := rs) (sz := [296, 80, 16, 24]) (vs := fun _ ↦ 0) (ret := ret)
    (D0 := knownHead) (D' := KPart) (o' := 0) rfl
    (infix_of b2_in_code (by simp [b2]) hp) hr (fun _ _ ↦ rfl) hst.fr hst.same
    (hst.hd.reg0 (by native_decide) rfl) (by native_decide) hwf hm
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    fun st hm' hpc hs hfresh ↦ ?_
  obtain ⟨gdi, gsi, gdx, gcx, gr8⟩ := selector_words (m0 := m0) hm' (z := .lit 0) (d := Rg .rdi)
    (j := 192) rfl (show e.regs .rdi = 8#64 from h8) rfl
    (hst.arg h noWrites_outs (i := 8) (by native_decide)) (show e.regs .r11 = stackArg m0 7 from h11)
    x0 x1 hpl.1 hpl.2.1 rfl rfl rfl rfl rfl
  have hl : Holds [(fb m0, F + 8)] (choiceV V (fpsBeta m0 i)) KLocals st.data := by
    refine holds_cons ?_ (holds_cons ?_ (holds_cons ?_ (holds_nil _ _ _)))
    · rw [hfresh (Rg .r12) (bxor (bits 3 0) (Lw 96)) rfl (by rfl)]
      change U (e.load 3 0 8 ^^^ e.load 0 104 8) = _
      rw [hpv.1, hb0, BitVec.xor_comm, ← UInt64.toBitVec_xor]; rfl
    · rw [hfresh (Rg .rbx) (bxor (bits 3 8) (Lw 88)) rfl (by rfl)]
      change U (e.load 3 8 8 ^^^ e.load 0 96 8) = _
      rw [hpv.2.1, hb1, BitVec.xor_comm, ← UInt64.toBitVec_xor]; rfl
    · rw [hfresh (Rg .rbp) (bxor (bits 3 16) (Lw 80)) rfl (by rfl)]
      change U (e.load 3 16 8 ^^^ e.load 0 88 8) = _
      rw [hpv.2.2, hb2, BitVec.xor_comm, ← UInt64.toBitVec_xor]; rfl
  have hs' := St.add hs (V' := choiceV V (fpsBeta m0 i)) (fun q hq ↦ by
    have hn : q.2 < 26 := (by decide : ∀ q ∈ KPart, q.2 < 26) q hq
    simp only [choiceV, show q.2 ≠ 26 by omega, show q.2 ≠ 27 by omega, show q.2 ≠ 28 by omega, ↓reduceIte]
    rfl) hl
  refine call_selector h hee hs' hpc (by native_decide) (by native_decide) (by native_decide) gdi gsi gdx gcx gr8
    fun d hd hx' ↦ .done _ ⟨?_, hd, hx'⟩
  change Host.addrOf (k + b2Offset + b2.length) = _
  rw [Nat.add_assoc, b2_next]

private theorem known_mul (hp : Placed code k) (h : Pre L rows bl Fm SL m0) (hmul : MulSpec)
    {i : Nat} {m : MachineData}
    (hst : St m0 noWrites (choiceV (frontV SL m0 i 0) (fpsBeta m0 i)) (KPart ++ KLocals) 8 m)
    (hsel : NativeRustcVm.EWAt m.dmem (off (fb m0) 192) (fsel SL (ptA m0) i)) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b4Offset) ∧
      St m0 noWrites (frontV SL m0 i 0) KPart 8 d.data ∧
      NativeRustcVm.EWAt d.data.dmem (off (fb m0) 168) (fsel SL (ptA m0) i * fpsBeta m0 i))
      ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  let ret := (Host.addrOf (k + b3Offset + b3.length)).toBitVec
  let e := envRo m0 m [] ret
  let V := frontV SL m0 i 0
  have hr : exec b3 fS = some (mulKnown.out, .call mulLabel) := mulKnown.run
  refine St.run h (rest := []) (sz := [296]) (vs := fun _ ↦ 0) (ret := ret) (D' := KPart ++ KLocals) (o' := 0) rfl
    (infix_of b3_in_code (by simp [b3]) hp) hr (fun _ _ ↦ rfl) hst.fr hst.same hst.hd (by native_decide)
    (wfRo h hst.fr.kept (by simp)) hst.mt_frame (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) fun st hm hpc hs hfresh ↦ ?_
  have gdi : reg st.data .rdi = off (fb m0) 168 := hm.regs .rdi _ rfl
  have gsi : reg st.data .rsi = off (fb m0) 192 := hm.regs .rsi _ rfl
  have gdx : reg st.data .rdx = off (fb m0) 32 := hm.regs .rdx _ rfl
  have hfactor : NativeRustcVm.ewOf st.data.dmem (reg st.data .rdx) = fpsBeta m0 i := by
    rw [gdx]
    let e' := envRo m0 st.data [] 0
    change NativeRustcVm.ewOf e'.mem0 (e'.base 0 + 32#64) = _
    rw [NativeRustcVmX64.Arrays.ewOf_loads e' 0 32]
    have r0 := hst.hd.reg (r := .r12) (i := 26) (by native_decide)
    have r1 := hst.hd.reg (r := .rbx) (i := 27) (by native_decide)
    have r2 := hst.hd.reg (r := .rbp) (i := 28) (by native_decide)
    have c0 := hfresh (Lw 24) (Rg .r12) rfl (by rfl)
    have c1 := hfresh (Lw 32) (Rg .rbx) rfl (by rfl)
    have c2 := hfresh (Lw 40) (Rg .rbp) rfl (by rfl)
    exact ew_ext (c0.trans (congrArg U r0)) (c1.trans (congrArg U r1)) (c2.trans (congrArg U r2))
  have hkeep : Same m.dmem st.data.dmem (off (fb m0) 192) 24 := by
    intro n hn
    apply hm.get?_mem0_ro (wfRo h hst.fr.kept (by simp))
    rintro ⟨w, hw, b, sz, hb, h1, h2⟩
    have hw' : ∀ w ∈ mulKnown.out.mem, w.r = 0 ∧ w.off + w.n ≤ 56 := by native_decide
    obtain ⟨hr, hlo⟩ := hw' _ hw
    rw [hr] at hb
    change some (fb m0, 296) = some (b, sz) at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb
    rw [show off (fb m0) 192 + BitVec.ofNat 64 n = off (fb m0) (192 + n) from off_off _ _ _]
      at h1 h2
    have hN : (fb m0).toNat + 296 ≤ 2 ^ 64 := h.frame_nw
    rw [toNat_off (by omega)] at h1 h2
    omega
  have hselected : NativeRustcVm.ewOf st.data.dmem (reg st.data .rsi) = fsel SL (ptA m0) i := by
    rw [gsi, NativeRustcVm.ewOf_congr hkeep, NativeRustcVm.ewOf_of_ewAt hsel]
  have hs' := St.sub hs (D' := KPart) (fun _ hp ↦ List.mem_append_left _ hp)
  have hP : EWMulPre st.data := by
    refine ⟨hs'.stackOk h le_mul, ?_, ?_, ?_⟩
    · rw [gdi]; exact hs'.slotArg h le_mul (by native_decide) (by native_decide)
    · rw [gsi]; exact hs'.slotArg h le_mul (by native_decide) (by native_decide)
    · rw [gdx]; exact hs'.slotArg h le_mul (by native_decide) (by native_decide)
  refine St.call h hs' le_mul (lo := 168) (n := 24) (by native_decide) (by native_decide) hmul hpc hP
    (W := noWrites) (fun _ h ↦ h.elim)
    (fun d hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 (fun _ hR ↦ hR.elim
      (fun hr ↦ .inr (.inl (gdi ▸ hr))) Or.inl), hq.2.2⟩) fun d hd hq ↦ ?_
  have hp' := hq.1
  rw [gdi, hselected, hfactor] at hp'
  have hd' : St m0 noWrites V KPart 8 d :=
    St.sub (D' := KPart) (St.add hd (E := []) (V' := V) (fun q hq ↦ by
      have hn : q.2 < 26 := (by decide : ∀ q ∈ KPart, q.2 < 26) q hq
      simp only [choiceV, show q.2 ≠ 26 by omega, show q.2 ≠ 27 by omega, show q.2 ≠ 28 by omega, ↓reduceIte]
      rfl)
      (holds_nil _ _ _)) (by simp)
  refine .done _ ⟨?_, hd', hp'⟩
  change Host.addrOf (k + b3Offset + b3.length) = _
  rw [Nat.add_assoc, b3_next]

private theorem known_add (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {i : Nat} (hi : i < cA SL m0) {m : MachineData}
    (hst : St m0 noWrites (frontV SL m0 i 0) KPart 8 m)
    (hmul : NativeRustcVm.EWAt m.dmem (off (fb m0) 168) (fsel SL (ptA m0) i * fpsBeta m0 i)) :
    Eventually (step1 Host.exe) (fun d ↦
      (d.pc = Host.addrOf (k + b2Offset) ∧ i + 1 < cA SL m0 ∧
        St m0 noWrites (frontV SL m0 (i + 1) 0) knownHead 8 d.data) ∨
      (d.pc = Host.addrOf (k + b5Offset) ∧ i + 1 = cA SL m0 ∧
        St m0 noWrites (frontV SL m0 (i + 1) 0) knownAfter 8 d.data))
      ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  let rs := [(rspOf m0 + 8#64, 80)]
  let e := envRo m0 m rs 0
  let V := frontV SL m0 i 0
  let W := frontV SL m0 (i + 1) 0
  have hr : exec b4 aS = some (stepKnown.out, .cond cKnown label_2) := stepKnown.run
  refine St.run h (rest := rs) (sz := [296, 80]) (vs := fun _ ↦ 0) (ret := 0)
    (D0 := KPart) (D' := knownFixed) (o' := 8) rfl
    (infix_of b4_in_code (by simp [b4]) hp) hr nofun hst.fr hst.same (hst.hd.reg0 (by native_decide) rfl)
    (by native_decide) (wfRo h hst.fr.kept (by intro q hq; cases List.mem_singleton.mp hq; exact h.argsIn.1))
    (hst.mt ⟨rfl, rfl, trivial⟩ trivial trivial argAliases_ok) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) fun st _ hpc hh hfresh ↦ ?_
  have hlim : cA SL m0 ≤ 3 := Nat.le_trans (Nat.min_le_right _ _) h.fw.1
  have h13 := hst.hd.reg (r := .r13) (i := 21) (by native_decide)
  have h14 := hst.hd.reg (r := .r14) (i := 22) (by native_decide)
  have hb : (Lw 8).eval e = BitVec.ofNat 64 (16 * cA SL m0) := hst.hd.load (r := 0) (o := 16) (i := 19) (by native_decide)
  have hb0 : e.load 0 128 8 = (knA SL m0 i).c0.toBitVec := hst.hd.load (r := 0) (o := 128) (i := 13) (by native_decide)
  have hb1 : e.load 0 112 8 = (knA SL m0 i).c1.toBitVec := hst.hd.load (r := 0) (o := 112) (i := 14) (by native_decide)
  have hb2 : e.load 0 120 8 = (knA SL m0 i).c2.toBitVec := hst.hd.load (r := 0) (o := 120) (i := 15) (by native_decide)
  have hprod := loadEW (e := e) (r := 0) (j := 168) hmul
  have hstep : knA SL m0 (i + 1) = knA SL m0 i + fsel SL (ptA m0) i * fpsBeta m0 i :=
    knownN_succ SL (ptA m0) (fpsA m0) (betaA m0) i
  have hInc : 16#64 + m.regs.get64 .r13 = BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [h13]; change 16#64 + BitVec.ofNat 64 (16 * i) = _
    rw [BitVec.add_comm, ← BitVec.ofNat_add, Nat.mul_succ]
  have hMore : cKnown.eval e = decide (i + 1 ≠ cA SL m0) := by
    change (!(decide ((Lw 8).eval e = 16#64 + m.regs.get64 .r13))) = _
    rw [hb, hInc, ← decide_not]
    congr 1
    apply propext
    constructor
    · intro he hEq; apply he; rw [hEq]
    · intro he heq
      have hn := congrArg BitVec.toNat heq
      rw [bvNat (by omega), bvNat (by omega)] at hn
      exact he (by omega)
  have hnew : Holds [(fb m0, F + 8)] W
      (knownCursor ++ knownSum ++ [(Rg .r11, 8), (Rg .rdi, 9)]) st.data := by
    refine holds_cons ?_ (holds_cons ?_ (holds_cons ?_ (holds_cons ?_ (holds_cons ?_
      (holds_cons ?_ (holds_cons ?_ (holds_nil _ _ _)))))))
    · rw [hfresh (Rg .r13) (plus (.lit 16) (Rg .r13)) rfl (by rfl)]; exact congrArg U hInc
    · rw [hfresh (Rg .r14) (plus (.lit 24) (Rg .r14)) rfl (by rfl)]
      change U (24#64 + m.regs.get64 .r14) = _
      rw [h14]; change U (24#64 + off (stackArg m0 2) (16 + 24 * i)) = _
      rw [BitVec.add_comm, show off (stackArg m0 2) (16 + 24 * i) + 24#64 =
        off (stackArg m0 2) (16 + 24 * (i + 1)) by
          change off (off (stackArg m0 2) (16 + 24 * i)) 24 = _
          rw [off_off]; congr 1]
      rfl
    · rw [hfresh (Rg .rax) (bxor (Lw 120) (bits 0 168)) rfl (by rfl)]
      change U (e.load 0 128 8 ^^^ e.load 0 168 8) = (knA SL m0 (i + 1)).c0
      rw [hb0, hprod.1, hstep, add_c0, ← UInt64.toBitVec_xor]
    · rw [hfresh (Rg .rdx) (bxor (Lw 104) (bits 0 176)) rfl (by rfl)]
      change U (e.load 0 112 8 ^^^ e.load 0 176 8) = (knA SL m0 (i + 1)).c1
      rw [hb1, hprod.2.1, hstep, add_c1, ← UInt64.toBitVec_xor]
    · rw [hfresh (Rg .rcx) (bxor (Lw 112) (bits 0 184)) rfl (by rfl)]
      change U (e.load 0 120 8 ^^^ e.load 0 184 8) = (knA SL m0 (i + 1)).c2
      rw [hb2, hprod.2.2, hstep, add_c2, ← UInt64.toBitVec_xor]
    · rw [hfresh (Rg .r11) (bits 1 56) rfl (by rfl)]
      exact congrArg U (hst.arg h noWrites_outs (i := 7) (by native_decide))
    · exact hfresh (Rg .rdi) (.lit 8) rfl (by rfl)
  have hadd := St.add hh (V' := W) (fun q hq ↦ by
    have hmem : q.2 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 19] :=
      (by decide : ∀ q ∈ knownFixed, q.2 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 19]) q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with he | he | he | he | he | he | he | he | he | he | he | he <;> rw [he] <;> rfl) hnew
  simp only [PcOk] at hpc
  rw [hMore] at hpc
  by_cases hn : i + 1 = cA SL m0
  · refine .done _ (.inr ⟨?_, hn, hadd.sub (D' := knownAfter) (by native_decide)⟩)
    have hc : decide (i + 1 ≠ cA SL m0) = false := decide_eq_false (not_not_intro hn)
    rw [hc] at hpc
    change st.pc = Host.addrOf (k + b4Offset + b4.length) at hpc
    rw [hpc]
    rw [Nat.add_assoc, b4_next]
  · refine .done _ (.inl ⟨?_, by omega, hadd.sub (D' := knownHead) (by native_decide)⟩)
    rw [hpc, decide_eq_true hn]; exact hp.label label_2_at

theorem known_turn (hp : Placed code k) (h : Pre L rows bl Fm SL m0) (hee : EqSpec) (hmul : MulSpec)
    {i : Nat} (hi : i < cA SL m0) {m : MachineData}
    (hst : St m0 noWrites (frontV SL m0 i 0) knownHead 8 m) :
    Eventually (step1 Host.exe) (fun d ↦
      (d.pc = Host.addrOf (k + b2Offset) ∧ i + 1 < cA SL m0 ∧
        St m0 noWrites (frontV SL m0 (i + 1) 0) knownHead 8 d.data) ∨
      (d.pc = Host.addrOf (k + b5Offset) ∧ i + 1 = cA SL m0 ∧
        St m0 noWrites (frontV SL m0 (i + 1) 0) knownAfter 8 d.data))
      ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  refine Eventually.bind (known_select hp h hee hi hst) fun ⟨d, pc⟩ ⟨hpc, hd, hx⟩ ↦ ?_
  simp only at hpc hd hx; subst pc
  refine Eventually.bind (known_mul hp h hmul hd hx) fun ⟨d, pc⟩ ⟨hpc, hd, hx⟩ ↦ ?_
  simp only at hpc hd hx; subst pc
  exact known_add hp h hi hd hx

end
end NativeRustcVmX64.Bus.AccumulateSide
