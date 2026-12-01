module

public import X86.Pilot.SampleVec

/-!
# `ProverState::sample_vec`: the slot

From `sample`'s return (`After`), the walk `wC` stores the challenge in slot `i` and goes back to the head (`back`)
or writes `out` and returns (`exit`). Each step its own declaration, for the heartbeats.
-/

namespace X86.Pilot.SampleVec

open X86.Sym X86.Model.Keccak X86.Code.F.Sample_vec_3beaba58 X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.RustAllocKit X86.Pilot.SampleVecModel

@[expose] public section

theorem keeps_reg {S : SState} {qs : List Reg64} (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) :
    S.reg q = some (.reg q) :=
  beq_iff_eq.mp (List.all_eq_true.mp h q hq)

section
variable [AllocModel] [XHostV]

/-- The slot walk's environment: the frame, slot `i`, `out`. -/
abbrev EC (m : MachineData) (q : BitVec 64) (i : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(R 80 m, 88), (q + BitVec.ofNat 64 (16 * i), 16), (outOf m, 24)] (fun _ => 0) 0

/-- Slot `i`'s place, and the block apart from the frame, `out` and `self`. -/
theorem Inv.slot {m : MachineData} {q : BitVec 64} {i : Nat} {d : MachineData} (hpre : Pre m) (hI : Inv m q i d) :
    Mapped d.dmem (q + BitVec.ofNat 64 (16 * i)) 16 ∧ NoWrap (q + BitVec.ofNat 64 (16 * i)) 16 ∧
      (q + BitVec.ofNat 64 (16 * i)).toNat = q.toNat + 16 * i ∧ Apart q (16 * nOf m) (R 80 m) 88 ∧
      Apart q (16 * nOf m) (outOf m) 24 ∧ Apart q (16 * nOf m) (sfOf m) 232 := by
  have hF := hI.fresh
  have hlt := hI.lt
  have hFn := hF.1
  unfold NoWrap at hFn
  have hn : 0 < 16 * nOf m := by omega
  obtain ⟨hRm, hRn, -⟩ := hpre.stk.frame
  exact ⟨hF.2.2.1.shift (by omega), hF.1.shift (by omega) (by decide), toNat_add_ofNat _ _ (by omega),
    AllocZeroed.fresh_apart hF hn hRm (by decide) hRn, AllocZeroed.fresh_apart hF hn hpre.oMap (by decide) hpre.oNw,
    AllocZeroed.fresh_apart hF hn hpre.sMap (by decide) hpre.sNw⟩

theorem envC_wf {m : MachineData} {q : BitVec 64} {i : Nat} {d : MachineData} (hpre : Pre m) (hI : Inv m q i d) :
    (EC m q i d).WF := by
  obtain ⟨hsm, hsn, hpe, aRp, aop, -⟩ := hI.slot hpre
  obtain ⟨hRm, hRn, -⟩ := hpre.stk.frame
  obtain ⟨hW, hR, hT⟩ := hpre.nat
  have hk := hI.cf.kept
  have hlt := hI.lt
  have oT := hpre.oT
  have t0 := hpre.tNw
  have tSp := hpre.tSp
  unfold NoWrap at t0
  unfold Apart at oT aRp aop
  show (Env.ofMachine d [(R 80 m, 88), (q + BitVec.ofNat 64 (16 * i), 16), (outOf m, 24)] (fun _ => 0) 0).WF
  exact Env.wf_of ⟨⟨hRm.of_kept hk, hRn⟩, ⟨hsm, hsn⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, trivial⟩
    (by pairwise_apart)

theorem envC_match {m : MachineData} {q : BitVec 64} {i : Nat} {d : MachineData} (hI : Inv m q i d) :
    Match (EC m q i d) SC d := by
  have h0 : Match (EC m q i d) (init [88, 16, 24] [(.rsp, .ptr 0 8)]) d :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
      trivial
  refine (h0.withAlias ?_).withAlias ?_
  · show reg d .r12 = (EC m q i d).base 1 + BitVec.ofInt 64 8
    rw [Env.base_eq (b := q + BitVec.ofNat 64 (16 * i)) (n := 16) rfl, hI.r12,
      show (BitVec.ofInt 64 8 : BitVec 64) = BitVec.ofNat 64 8 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
  · show reg d .rbx = (EC m q i d).base 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, hI.rbx, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm

/-- The slots before `i`, kept by writes in the frame's `len`, slot `i` and `out`. -/
theorem slot_keep {m : MachineData} {q : BitVec 64} {i : Nat} {d d' : MachineData} (hpre : Pre m)
    (hI : Inv m q i d) (hf : SameOutside d.dmem d'.dmem (fun a => InRange (R 80 m + BitVec.ofNat 64 32) 8 a ∨
      InRange (q + BitVec.ofNat 64 (16 * i)) 16 a ∨ InRange (outOf m) 24 a)) {t : Nat} (ht : t < i) :
    word d'.dmem (q + BitVec.ofNat 64 (16 * t)) = (chal (s0 m) t).1 ∧
      word d'.dmem (q + BitVec.ofNat 64 (16 * t + 8)) = (chal (s0 m) t).2 := by
  obtain ⟨-, -, hpe, aRp, aop, -⟩ := hI.slot hpre
  obtain ⟨-, hRn, -⟩ := hpre.stk.frame
  have hFn := hI.fresh.1
  have hlt := hI.lt
  have r0 := hRn
  have o0 := hpre.oNw
  unfold NoWrap at hFn r0 o0
  unfold Apart at aRp aop
  obtain ⟨e0, e8⟩ := hI.done t ht
  refine ⟨(hf.word fun j hj => ?_).trans e0, (hf.word fun j hj => ?_).trans e8⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rintro (hx | hx | hx) <;> revert hx <;> range_omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rintro (hx | hx | hx) <;> revert hx <;> range_omega

/-- Slot `i` after the walk: the challenge. -/
theorem elem {k : Nat} {m : MachineData} {q : BitVec 64} {i : Nat} {st st' : MachineState} {S : SState}
    (hA : After k m q i st) (hwf : (EC m q i st.data).WF) (hm' : Match (EC m q i st.data) S st'.data)
    (h0 : loadSym S.mem 1 0 8 = .reg .rax) (h8 : loadSym S.mem 1 8 8 = .reg .rdx) (hr : S.regions = [88, 16, 24]) :
    word st'.data.dmem (q + BitVec.ofNat 64 (16 * i)) = (chal (s0 m) i).1 ∧
      word st'.data.dmem (q + BitVec.ofNat 64 (16 * i + 8)) = (chal (s0 m) i).2 := by
  constructor
  · rw [show q + BitVec.ofNat 64 (16 * i) = q + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 0 from
      (BitVec.add_zero _).symm, hm'.word hwf (r := 1) (sz := 16) (by rw [hr]; rfl) rfl (by decide), h0]
    exact hA.rax
  · rw [show q + BitVec.ofNat 64 (16 * i + 8) = q + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8 by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add], hm'.word hwf (r := 1) (sz := 16) (by rw [hr]; rfl) rfl (by decide),
      h8]
    exact hA.rdx

/-- Every slot to `i` after the walk. -/
theorem slots {k : Nat} {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i : Nat} {st st' : MachineState}
    {S : SState} (hA : After k m q i st) (hwf : (EC m q i st.data).WF) (hm' : Match (EC m q i st.data) S st'.data)
    (h0 : loadSym S.mem 1 0 8 = .reg .rax) (h8 : loadSym S.mem 1 8 8 = .reg .rdx) (hr : S.regions = [88, 16, 24])
    (hf : SameOutside st.data.dmem st'.data.dmem (fun a => InRange (R 80 m + BitVec.ofNat 64 32) 8 a ∨
      InRange (q + BitVec.ofNat 64 (16 * i)) 16 a ∨ InRange (outOf m) 24 a)) :
    ∀ t < i + 1, word st'.data.dmem (q + BitVec.ofNat 64 (16 * t)) = (chal (s0 m) t).1 ∧
      word st'.data.dmem (q + BitVec.ofNat 64 (16 * t + 8)) = (chal (s0 m) t).2 := by
  intro t ht
  rcases Nat.lt_or_ge t i with h | h
  · exact slot_keep hpre hA.inv hf h
  · obtain rfl : t = i := by omega
    exact elem hA hwf hm' h0 h8 hr

/-- **Back to the head**, slot `i` written. -/
theorem back {k : Nat} {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i : Nat} {st st' : MachineState}
    (hA : After k m q i st) (hwf : (EC m q i st.data).WF) (hm' : Match (EC m q i st.data) wC.S0 st'.data)
    (hne : i + 1 ≠ nOf m) (hpc' : st'.pc = Host.addrOf (k + 43)) : Head k m q (i + 1) st' := by
  have hI := hA.inv
  obtain ⟨hsm, hsn, hpe, aRp, aop, aqS⟩ := hI.slot hpre
  obtain ⟨hW, hR, hT⟩ := hpre.nat
  have tSp := hpre.tSp
  have hlt := hI.lt
  have hF := hI.fresh
  have hFn := hF.1
  have sN := hpre.sNw
  have t0 := hpre.tNw
  have hqG := hF.2.2.2
  unfold NoWrap at hFn sN t0
  ok_split wC_ok with hsp0 h120 h130 hkp0 hw0 hw8 hww0 hr0 hsp1 hpop1 hl0 hl8 hl16 hs0 hs8 hww1 hr1
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (q + BitVec.ofNat 64 (16 * i)) 16) := by
    have h := hm'.sameOutside_range hwf hww0 (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hsn (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk' := hm'.kept hwf
  have aGe : Apart base size (q + BitVec.ofNat 64 (16 * i)) 16 := by
    unfold Apart at hqG ⊢
    omega
  have hlv : ∀ a, live st'.data.dmem a = live st.data.dmem a := live_eq hf fun j hj h =>
    not_inRange_of_apart aGe base_nw hsn hj h
  have hRw : ∀ o, o + 8 ≤ 88 → word st'.data.dmem (R 80 m + BitVec.ofNat 64 o) =
      word st.data.dmem (R 80 m + BitVec.ofNat 64 o) := fun o ho => hf.word fun j hj hx => by
    have a1 := aRp
    unfold Apart at a1
    revert hx
    range_omega
  have h64 : nOf m < 2 ^ 64 := (reg m .rdx).isLt
  refine ⟨⟨by omega, ?_, ?_, (hm'.regs .r14 _ (keeps_reg hkp0 (by simp))).trans hI.r14,
    (hm'.regs .r15 _ (keeps_reg hkp0 (by simp))).trans hI.r15,
    (hm'.regs .rbx _ (keeps_reg hkp0 (by simp))).trans hI.rbx,
    (hm'.regs .rbp _ (keeps_reg hkp0 (by simp))).trans hI.rbp, (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 8),
    hI.cf.walk hm' hwf hww0 (r := 0) (sz := 88) rfl rfl fun a ha hne b sz' hb => ?_,
    (hRw 16 (by decide)).trans hI.l16, (hRw 24 (by decide)).trans hI.l24, (hRw 32 (by decide)).trans hI.l32,
    hI.q0, hI.al, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hI.adds.1, fun a ha => (hlv a).trans (hI.adds.2 a ha), hI.adds.3⟩,
    slots hpre hA hwf hm' hw0 hw8 hr0 (hf.mono fun a h => .inr (.inl h)),
    (hI.frame.trans hf).mono fun a h => h.elim id fun h => .inl (h.widen (by omega) hF.1 (by decide))⟩,
    hpc', ?_⟩
  · rw [show reg st'.data .r12 = _ from hm'.regs .r12 _ h120]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .r12) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hI.r12]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    omega
  · rw [show reg st'.data .r13 = _ from hm'.regs .r13 _ h130]
    show BinOp.apply .sub .W64 (reg st.data .r13) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hI.r13]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
    omega
  · simp only [List.mem_singleton] at ha
    subst ha
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    rw [← hb.1]
    show Apart (q + BitVec.ofNat 64 (16 * i)) 16 (R 80 m) 88
    unfold Apart at aRp ⊢
    omega
  · have a1 := aqS
    unfold Apart at a1
    rw [fsOf_congr fun j hj => hf _ (by range_omega), hA.fs]

/-- The exit walk's writes: `len`, slot `i`, `out`. -/
theorem exit_frame {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i : Nat} {st st' : MachineState}
    (hI : Inv m q i st.data) (hwf : (EC m q i st.data).WF) (hm' : Match (EC m q i st.data) wC.S1 st'.data) :
    SameOutside st.data.dmem st'.data.dmem (fun a => InRange (R 80 m + BitVec.ofNat 64 32) 8 a ∨
      InRange (q + BitVec.ofNat 64 (16 * i)) 16 a ∨ InRange (outOf m) 24 a) := by
  obtain ⟨-, hsn, hpe, -, -, -⟩ := hI.slot hpre
  obtain ⟨-, hRn, -⟩ := hpre.stk.frame
  have r0 := hRn
  unfold NoWrap at r0
  have hR32 : (R 80 m + BitVec.ofNat 64 32).toNat = (R 80 m).toNat + 32 := toNat_add_ofNat _ _ (by omega)
  have hnw : NoWrap (R 80 m + BitVec.ofNat 64 32) 8 := by rw [NoWrap, hR32]; omega
  ok_split wC_ok with hsp0 h120 h130 hkp0 hw0 hw8 hww0 hr0 hsp1 hpop1 hl0 hl8 hl16 hs0 hs8 hww1 hr1
  refine (hm'.sameOutside_within hwf hww1).mono fun a ⟨pr, hpr, b, sz, hb, h1, h2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    dsimp only at h1 h2
    exact .inl ((inRange_iff hnw).mpr ⟨by rw [hR32]; omega, by rw [hR32]; omega⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    dsimp only at h1 h2
    exact .inr (.inl ((inRange_iff hsn).mpr ⟨by omega, by omega⟩))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    dsimp only at h1 h2
    exact .inr (.inr ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩))

/-- The exit walk's writes miss the registry, `self`, and land in the function's frame. -/
theorem exit_misses {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i : Nat} {d : MachineData}
    (hI : Inv m q i d) :
    (∀ j < size, ¬(InRange (R 80 m + BitVec.ofNat 64 32) 8 (base + BitVec.ofNat 64 j) ∨
      InRange (q + BitVec.ofNat 64 (16 * i)) 16 (base + BitVec.ofNat 64 j) ∨
      InRange (outOf m) 24 (base + BitVec.ofNat 64 j))) ∧
    (∀ j < 232, ¬(InRange (R 80 m + BitVec.ofNat 64 32) 8 (sfOf m + BitVec.ofNat 64 j) ∨
      InRange (q + BitVec.ofNat 64 (16 * i)) 16 (sfOf m + BitVec.ofNat 64 j) ∨
      InRange (outOf m) 24 (sfOf m + BitVec.ofNat 64 j))) ∧
    (∀ a, InRange (R 80 m + BitVec.ofNat 64 32) 8 a → InRange (T m) 384 a) := by
  obtain ⟨-, -, hpe, -, -, aqS⟩ := hI.slot hpre
  obtain ⟨-, hRn, hRG⟩ := hpre.stk.frame
  obtain ⟨hW, hR, hT⟩ := hpre.nat
  have tSp := hpre.tSp
  have hlt := hI.lt
  have hFn := hI.fresh.1
  have hqG := hI.fresh.2.2.2
  have r0 := hRn
  have t0 := hpre.tNw
  have o0 := hpre.oNw
  have sN := hpre.sNw
  have b0 := base_nw (self := ‹AllocModel›)
  have oG := hpre.oG
  have sO := hpre.sO
  have sT := hpre.sT
  unfold NoWrap at r0 t0 o0 sN b0 hFn
  unfold Apart at hRG oG sO sT aqS hqG
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun a ha => ?_⟩
  · rintro (h | h | h) <;> revert h <;> range_omega
  · rintro (h | h | h) <;> revert h <;> range_omega
  · revert ha
    range_omega

/-- **The return**: slot `i` the last, `out` written. -/
theorem exit {k : Nat} {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i : Nat} {st st' : MachineState}
    (hA : After k m q i st) (hwf : (EC m q i st.data).WF) (hm' : Match (EC m q i st.data) wC.S1 st'.data)
    (hlast : i + 1 = nOf m) (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 80 8).eval (EC m q i st.data))) :
    Ret m st' := by
  have hI := hA.inv
  obtain ⟨-, hsn, -, -, -, -⟩ := hI.slot hpre
  obtain ⟨hRm, -, -⟩ := hpre.stk.frame
  have hk := hI.cf.kept
  have hF := hI.fresh
  have hRm1 : Mapped st.data.dmem (R 80 m) 88 := hRm.of_kept hk
  ok_split wC_ok with hsp0 h120 h130 hkp0 hw0 hw8 hww0 hr0 hsp1 hpop1 hl0 hl8 hl16 hs0 hs8 hww1 hr1
  have hf := exit_frame hpre hI hwf hm'
  obtain ⟨mG, mS, mT⟩ := exit_misses hpre hI
  have hk' := hm'.kept hwf
  have hlv : ∀ a, live st'.data.dmem a = live st.data.dmem a := live_eq hf mG
  have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wC.S1.mem 2 o 8).eval (EC m q i st.data) := fun o ho =>
    hm'.word hwf (r := 2) (sz := 24) (by rw [hr1]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 88 → (Sym.load 0 o 8).eval (EC m q i st.data) =
      word st.data.dmem (R 80 m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hRm1 ho
  have hb8 : blk m st'.data = q := by unfold blk; rw [hWo 8 (by decide), hl8, hL 24 (by decide)]; exact hI.l24
  refine ⟨exit_ret (r := 0) rfl hRm1 (o := 80) (by decide) (hI.cf.word_at (by simp [ws])) hpc',
    exit_rsp hm' rfl hsp1 (k := 88) (by rw [← r_add 80 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
  unfold Post
  rw [hb8]
  refine ⟨?_, by rw [hWo 16 (by decide), hl16]; exact hI.r14, ?_, fun h => absurd h (by omega),
    fun _ => ⟨hI.q0, hI.al, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
      fun t ht => slots hpre hA hwf hm' hs0 hs8 hr1 hf t (by omega),
      ⟨by rw [hlv]; exact hI.adds.1, fun a ha => (hlv a).trans (hI.adds.2 a ha), hI.adds.3⟩⟩,
    (hI.frame.trans hf).mono fun a ha => ?_,
    exit_saved hm' rfl hRm1 hpop1 (fun p hp => ?_) (fun r hr hr' => ?_), hk.trans hk', hm'.df.trans hI.cf.df⟩
  · have h := hWo 0 (by decide)
    rw [BitVec.add_zero] at h
    rw [h, hl0, hL 16 (by decide)]
    exact hI.l16
  · rw [fsOf_congr fun j hj => hf _ (mS j hj), hA.fs, hlast]
  · rcases ha with ha | ha | ha | ha
    · exact .inr ha
    · exact .inr (.inr (.inr (.inr (.inl (mT a ha)))))
    · have hlt := hI.lt
      exact .inr (.inl (ha.widen (by omega) hF.1 (by decide)))
    · exact .inl ha
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hI.cf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp [pops]) hr'
    · exact hI.rbp
    all_goals exact absurd (by simp [pops]) hr'

/-- **The slot**: the challenge into slot `i`; the head with `i + 1`, or `out` and the return. -/
theorem slotStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i : Nat}
    (st : MachineState) (hA : After k m q i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Head k m q (i + 1) st') st := by
  have hI := hA.inv
  have hwf := envC_wf hpre hI
  have hc0 : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r13) (.lit 1)) (.lit 0))).eval
      (EC m q i st.data) = b → (b = true ↔ i + 1 ≠ nOf m) := by
    intro b hb
    have hlt := hI.lt
    have e : (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r13) (.lit 1)) (.lit 0))).eval
        (EC m q i st.data) = !(BitVec.ofNat 64 (nOf m - i) - BitVec.ofNat 64 1 == BitVec.ofNat 64 0) := by
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
      rw [show (EC m q i st.data).regs .r13 = reg st.data .r13 from rfl, hI.r13]
    have h64 : nOf m < 2 ^ 64 := (reg m .rdx).isLt
    rw [← hb, e, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine walk_then hp wC hwf (by walk_ret) hA.pc (envC_match hI) ⟨fun st' ⟨hm', hc, hpc'⟩ =>
    .done _ (.inr (back hpre hA hwf hm' ((hc0 _ hc.1).mp rfl) hpc')),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl (exit hpre hA hwf hm' ?_ hpc')), trivial⟩
  have := hc0 _ hc.1
  simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
  exact this

end

end

end X86.Pilot.SampleVec
