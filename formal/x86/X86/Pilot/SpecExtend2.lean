module

public import X86.Pilot.SpecExtend2After
public meta import X86.Sym

/-!
# Pilot: `<Vec<F128> as SpecExtend<&F128, slice::Iter<F128>>>::spec_extend`

`v.extend_from_slice(s)` for `Vec<F128>` (`stable_lean_vm_core`'s copy; `crates/stable_prover/lean_vm_core`):
`reserve(self, n)`, then `memcpy(ptr + 16 len, start, end - start)` when the slice is not empty, `len += n`. Walks
joined by `reserve`'s contract from allocators that succeed (`Reserve.PreNN`, `Reserve.Post`) and `memcpy`'s; the
room made stated by `ExtKit.Room`.
-/

namespace X86.Pilot.SpecExtend2

open X86.Sym X86.Code.F.Spec_extend_2 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit
open X86.Pilot.SpecExtend (apart_left apart_in nw_in)

@[expose] public section

section
variable [AllocModel] [Host]

omit [AllocModel] in
theorem eqB_eval {d m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (h15 : reg d .r15 = reg m .rdx) (h12 : reg d .r12 = reg m .rsi) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.reg .r15) (.reg .r12)).eval (Env.ofMachine d R vars ret) = b) :
    b = true ↔ bOf m = 0 := by
  rw [← h]
  show (CmpOp.apply .eq .W64 (reg d .r15) (reg d .r12)) = true ↔ _
  rw [h15, h12]
  simp only [CmpOp.apply, low_W64, beq_iff_eq]
  unfold bOf nB
  constructor
  · intro e; rw [e, BitVec.sub_self]; rfl
  · intro e
    have : reg m .rdx - reg m .rsi = 0 := BitVec.eq_of_toNat_eq e
    rw [← BitVec.sub_add_cancel (reg m .rdx) (reg m .rsi), this]
    simp

/-- **From `reserve`'s call** to the return. -/
theorem fromR {k : Nat} (hp : Placed code k) (hres : Spec (Labels.label rsL) (Reserve.PreNN 8 16) (Reserve.Post 8 16))
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (h : Pre m) (st1 : MachineState)
    (hA : AtR k m st1) : Eventually (step1 Host.exe) (Ret m) st1 := by
  have hpc0 : Stop.Ok (Env.ofMachine st1.data [] (fun _ => 0) 0) k st1 (.call rsL 14) := ⟨hA.pc, hA.ret⟩
  refine call_leaf hpc0 hres (resPre h hA) fun st2 hpc2 hsp2 hq => ?_
  have hB := afterR h hA hq
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  have hd2 : ∀ q, ¬Old m q → (m.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome :=
    fun q hq hs => hB.data q hq (hA.k1 q hs)
  have hFW1 : (WS m).toNat ≤ (F m).toNat := by omega
  have hFW2 : (F m).toNat + 56 ≤ (WS m).toNat + (stack + 272) := by omega
  have hSO : ∀ i < 24, ¬Old m (selfOf m + BitVec.ofNat 64 i) := not_old h h.hdr.sNw fun hc => by
    obtain ⟨-, -, -, -, -, -, hap⟩ := h.hdr.own hc
    exact hap.symm
  have hFO := win_not_old h hFW1 hFW2
  have hFmm : Mapped m.dmem (F m) 56 := mapped_sub h.wMap h.wNw hFW1 hFW2
  have hFn : NoWrap (F m) 56 := nw_in h.wNw hFW2
  have hFm : Mapped st2.data.dmem (F m) 56 := fun i hi => hd2 _ (hFO i hi) (hFmm i hi)
  have hSm : Mapped st2.data.dmem (selfOf m) 24 := fun i hi => hd2 _ (hSO i hi) (h.hdr.sMap i hi)
  have aFS : Apart (F m) 56 (selfOf m) 24 := apart_in h.hdr.sW.symm hFW1 hFW2
  have hNF := newNot hB.room hFmm hFn hFO
  have hNS := newNot hB.room h.hdr.sMap h.hdr.sNw hSO
  have sN := h.hdr.sNw
  have sW := h.hdr.sW
  have sG := h.hdr.sG
  have wGa := h.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at sN b0
  unfold Apart at sW sG wGa
  -- the frame's words and the length kept by `reserve`
  have hw2 : WordsAt st2.data.dmem (F m) (ws m) := hA.words.keep hB.f fun p hp i hi hx => by
    obtain ⟨h1, h2⟩ := fw hp
    have e1 : (F m + BitVec.ofNat 64 p.1).toNat = (F m).toNat + p.1 := toNat_add_ofNat _ _ (by omega)
    have ea : F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i = F m + BitVec.ofNat 64 (p.1 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have ea' : (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (F m).toNat + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by omega), e1]
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (by omega), ea'] at hx; omega
    · rw [ea] at hx; exact hFO _ (by omega) hx
    · rw [ea] at hx; exact hNF _ (by omega) hx
    · rw [inRange_iff (by omega), ea'] at hx; omega
    · rw [inRange_iff (h.wNw.mono (Nat.add_le_add_left (by decide) _)), ea'] at hx; omega
  have h16 : word st2.data.dmem (selfOf m + BitVec.ofNat 64 16) = word m.dmem (selfOf m + BitVec.ofNat 64 16) := by
    rw [← atR_hdr h hA (by decide)]
    refine hB.f.word fun j hj hx => ?_
    have ea : selfOf m + BitVec.ofNat 64 16 + BitVec.ofNat 64 j = selfOf m + BitVec.ofNat 64 (16 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have ea' : (selfOf m + BitVec.ofNat 64 16 + BitVec.ofNat 64 j).toNat = (selfOf m).toNat + 16 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (by omega), ea'] at hx; omega
    · rw [ea] at hx; exact hSO _ (by omega) hx
    · rw [ea] at hx; exact hNS _ (by omega) hx
    · rw [inRange_iff (by omega), ea'] at hx; omega
    · rw [inRange_iff (h.wNw.mono (Nat.add_le_add_left (by decide) _)), ea'] at hx; omega
  have hr15 : reg st2.data .r15 = reg m .rdx := (hB.regs .r15 rfl).trans hA.r15
  have hr12 : reg st2.data .r12 = reg m .rsi := (hB.regs .r12 rfl).trans hA.r12
  -- the walk back
  let EB := Env.ofMachine st2.data [(F m, 56), (selfOf m, 24)] (fun _ => 0) (Host.addrOf (k + 23)).toBitVec
  have hwf : EB.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hSm, h.hdr.sNw⟩, trivial⟩ (List.pairwise_pair.mpr aFS)
  have hm : Match EB SB st2.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨(hsp2.trans (by rw [hA.rsp])).trans (eval_ptr rfl 8).symm,
      ((hB.regs .rbx rfl).trans hA.rbx).trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wB_ok with hsp0 hpop0 hw0 hww0 hrg0 hdi1 hsi1 hdx1 hsp1 hbx1 h121 h131 h141 hbp1 hww1 hrg1
  have hsy : ∀ i < 16, ¬InRange (selfOf m + BitVec.ofNat 64 16) 8 (selfOf m + BitVec.ofNat 64 i) := by
    intro i hi hx
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hlen16 : lenW m.dmem (selfOf m) * 16 < 2 ^ 64 := by
    have := h.hdr.lenle
    have := h.hdr.capOk
    omega
  refine walk_then hp wB hwf (by walk_ret) hpc2 hm ⟨fun st3 ⟨hm3, hc, hpc3⟩ => .done _ ?_,
    fun st3 ⟨hm3, hc, hpc3⟩ => fromMc hp hmc h st3 ?_, trivial⟩
  · -- the slice empty: the return
    have hb0 : bOf m = 0 := (eqB_eval hr15 hr12 hc.1).mp rfl
    have hn0 : nOf m = 0 := by unfold nOf; rw [hb0]
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (selfOf m + BitVec.ofNat 64 16) 8) :=
      hm3.sameOutside_range hwf hww0 (r := 1) (sz := 24) (lo := 16) (hi := 24) rfl h.hdr.sNw (by decide)
    have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf
    have hp3 : ptrW st3.data.dmem (selfOf m) = ptrW st2.data.dmem (selfOf m) := by
      unfold ptrW
      refine hf3.word fun j hj => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsy _ (by omega)
    have hc3 : capW st3.data.dmem (selfOf m) = capW st2.data.dmem (selfOf m) := by
      unfold capW; rw [hf3.word fun j hj => hsy j (by omega)]
    refine ⟨exit_ret (r := 0) rfl hFm (o := 48) (by decide) (hw2 (48, word m.dmem (rspOf m)) (by simp [ws])) hpc3,
      exit_rsp hm3 rfl hsp0 (k := 56) (f56 m), ?_, ?_, by rw [hb0]; rfl, ?_, ?_⟩
    · refine hB.room.post hf3 hk3 hsy (fun i hi hx => ?_) (fun i hi hx => ?_)
      · have hc : capW st2.data.dmem (selfOf m) ≠ 0 := by
          have := hB.room.room
          omega
        obtain ⟨-, hnw, -, -, -⟩ := hB.room.buf hc
        have hA' := (hB.room.apart h.hdr.sMap h.hdr.sNw (by omega) (by omega) hSO)
        have hr := hB.room.room
        unfold NoWrap at hnw
        unfold Apart at hA'
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at hx
        omega
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at hx
        omega
    · rw [hm3.word hwf (r := 1) (sz := 24) (by rw [hrg0]; rfl) rfl (by decide), hw0]
      show reg st2.data .r14 + EB.load 1 16 8 = _
      rw [load_eq (r := 1) rfl hSm (by decide), h16, (hB.regs .r14 rfl).trans hA.r14, hn0]
      unfold lenOf lenW
      simp
    · refine ((hA.f.trans hB.f).trans hf3).mono fun q hq => ?_
      unfold Chg
      rw [hp3, hc3]
      rcases hq with (hq | hq | hq | hq | hq | hq) | hq
      · refine .inr (.inr (.inr (.inr ?_)))
        rw [inRange_iff (by omega), hF] at hq
        rw [inRange_iff (h.wNw.mono (Nat.add_le_add_left (by decide) _))]
        omega
      · exact .inl (hq.mono (by decide))
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr (hq.mono (Nat.add_le_add_left (by decide) _)))))
      · refine .inl ?_
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
        rw [inRange_iff (by omega)]
        omega
    · refine ⟨exit_saved hm3 rfl hFm hpop0 (fun p hp => ?_) (fun q hq hn => ?_),
        fun q hq hs => hk3 _ (hd2 q hq hs), ?_⟩
      · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, hw2 (8, reg m .rbx) (by simp [ws])⟩
        · exact ⟨by decide, hw2 (16, reg m .r12) (by simp [ws])⟩
        · exact ⟨by decide, hw2 (24, reg m .r13) (by simp [ws])⟩
        · exact ⟨by decide, hw2 (32, reg m .r14) (by simp [ws])⟩
        · exact ⟨by decide, hw2 (40, reg m .r15) (by simp [ws])⟩
      · have := calleeSaved_mem hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by simp [pops]) hn
        · exact (hB.regs .rbp rfl).trans hA.rbp
        · exact absurd (by simp [pops]) hn
        · exact absurd (by simp [pops]) hn
        · exact absurd (by simp [pops]) hn
        · exact absurd (by simp [pops]) hn
      · rw [hm3.df]
        show st2.data.df = m.df
        rw [hB.df, hA.df, h.df]
  · -- `memcpy`
    have hb0 : bOf m ≠ 0 := fun h0 => absurd ((eqB_eval hr15 hr12 hc.1).mpr h0) (by decide)
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (F m) 8) := by
      have h' := hm3.sameOutside_range hwf hww1 (r := 0) (sz := 56) (lo := 0) (hi := 8) rfl (hFn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf
    have hsx : ∀ i < 24, ¬InRange (F m) 8 (selfOf m + BitVec.ofNat 64 i) := fun i hi hx => by
      rw [inRange_iff (by omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega
    have hp3 : ptrW st3.data.dmem (selfOf m) = ptrW st2.data.dmem (selfOf m) := by
      unfold ptrW
      refine hf3.word fun j hj => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsx _ (by omega)
    have hc3 : capW st3.data.dmem (selfOf m) = capW st2.data.dmem (selfOf m) := by
      unfold capW; rw [hf3.word fun j hj => hsx j (by omega)]
    have hreg : ∀ q s, wB.S1.reg q = some s → reg st3.data q = s.eval EB := fun q s hq => hm3.regs q s hq
    refine ⟨hpc3.1, hpc3.2, hb0, (hreg _ _ hsp1).trans (ptr0 rfl), ?_, (hreg _ _ hsi1).trans hr12, ?_,
      (hreg _ _ hbx1).trans (ptr0 rfl), (hreg _ _ h121).trans hr12, ?_,
      (hreg _ _ h141).trans ((hB.regs .r14 rfl).trans hA.r14),
      (hreg _ _ hbp1).trans ((hB.regs .rbp rfl).trans hA.rbp), ?_,
      by rw [hf3.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsx _ (by omega)]; exact h16,
      ?_, hw2.keep hf3 fun p hp i hi hx => ?_, fun q hq hs => hk3 _ (hd2 q hq hs),
      by rw [hm3.df]; exact hB.df.trans hA.df⟩
    · rw [hreg _ _ hdi1, hp3]
      show EB.load 1 8 8 + BinOp.apply .shl .W64 (EB.load 1 16 8) (BitVec.ofNat 64 4) = _
      rw [load_eq (r := 1) rfl hSm (by decide), load_eq (r := 1) rfl hSm (by decide), h16]
      congr 1
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
        show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
      unfold lenB lenOf lenW at *
      omega
    · rw [hreg _ _ hdx1]
      show reg st2.data .r15 - reg st2.data .r12 = _
      rw [hr15, hr12]
      rfl
    · rw [hreg _ _ h131]
      show EB.load 1 16 8 = _
      rw [load_eq (r := 1) rfl hSm (by decide), h16]
    · refine hB.room.post hf3 hk3 (fun i hi => hsx i (by omega)) (fun i hi hx => ?_) (fun i hi hx => ?_)
      · have hc : capW st2.data.dmem (selfOf m) ≠ 0 := by
          have := hB.room.room
          unfold nOf at this
          omega
        obtain ⟨-, hnw, -, -, -⟩ := hB.room.buf hc
        have hA' := hB.room.apart hFmm hFn (by omega) (by omega) hFO
        have hr := hB.room.room
        unfold NoWrap at hnw
        unfold Apart at hA'
        rw [inRange_iff (by omega), hF, toNat_add_ofNat _ _ (by omega)] at hx
        omega
      · rw [inRange_iff (by omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega
    · refine ((hA.f.trans hB.f).trans hf3).mono fun q hq => ?_
      unfold Chg
      rw [hp3, hc3]
      rcases hq with (hq | hq | hq | hq | hq | hq) | hq
      · refine .inr (.inr (.inr (.inr ?_)))
        rw [inRange_iff (by omega), hF] at hq
        rw [inRange_iff (h.wNw.mono (Nat.add_le_add_left (by decide) _))]
        omega
      · exact .inl (hq.mono (by decide))
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr (hq.mono (Nat.add_le_add_left (by decide) _)))))
      · refine .inr (.inr (.inr (.inr ?_)))
        rw [inRange_iff (by omega), hF] at hq
        rw [inRange_iff (h.wNw.mono (Nat.add_le_add_left (by decide) _))]
        omega
    · obtain ⟨h1, h2⟩ := fw hp
      have e1 : (F m + BitVec.ofNat 64 p.1).toNat = (F m).toNat + p.1 := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), e1] at hx
      omega

/-- **The contract**: placed anywhere, `spec_extend` appends the slice's elements, making room by `reserve`. -/
theorem spec {k : Nat} (hp : Placed code k) (hres : Spec (Labels.label rsL) (Reserve.PreNN 8 16) (Reserve.Post 8 16))
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m h
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  have hFW1 : (WS m).toNat ≤ (F m).toNat := by omega
  have hFW2 : (F m).toNat + 56 ≤ (WS m).toNat + (stack + 272) := by omega
  have hFm : Mapped m.dmem (F m) 56 := mapped_sub h.wMap h.wNw hFW1 hFW2
  have hFn : NoWrap (F m) 56 := nw_in h.wNw hFW2
  have aFS : Apart (F m) 56 (selfOf m) 24 := apart_in h.hdr.sW.symm hFW1 hFW2
  let EA := Env.ofMachine m [(F m, 56), (selfOf m, 24)] (fun _ => 0) (Host.addrOf (k + 14)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨h.hdr.sMap, h.hdr.sNw⟩, trivial⟩ (List.pairwise_pair.mpr aFS)
  have hm : Match EA SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 48).trans (f48 m)).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hdi hsi hsp0 hbx h12 h13 h14 h15 hbp hw8 hw16 hw24 hw32 hw40 hw48 hww hrg
  refine walk_then hp wA hwf (by walk_ret) rfl hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => fromR hp hres hmc h st1 ?_, trivial⟩
  have hreg : ∀ q s, wA.S0.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (F m) 48) := by
    have h' := hm1.sameOutside_range hwf hww (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hFn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hw : ∀ o, o + 8 ≤ 56 →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval EA :=
    fun o ho => hm1.word hwf (r := 0) (sz := 56) (by rw [hrg]; rfl) rfl ho
  refine ⟨hpc1.1, hpc1.2, (hreg _ _ hsp0).trans (ptr0 rfl), (hreg _ _ hdi).trans (ptr0 rfl),
    (hreg _ _ hsi).trans nS_eval, (hreg _ _ hbx).trans (ptr0 rfl), hreg _ _ h12, (hreg _ _ h14).trans nS_eval,
    hreg _ _ h15, hreg _ _ hbp, hf1, hm1.kept hwf, fun p hp => ?_, by rw [hm1.df]; exact h.df⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hw 8 (by decide), hw8]; rfl
  · rw [hw 16 (by decide), hw16]; rfl
  · rw [hw 24 (by decide), hw24]; rfl
  · rw [hw 32 (by decide), hw32]; rfl
  · rw [hw 40 (by decide), hw40]; rfl
  · rw [hw 48 (by decide), hw48]
    show EA.load 0 48 8 = _
    rw [load_eq (r := 0) rfl hFm (by decide), f48]

end

end

end X86.Pilot.SpecExtend2
