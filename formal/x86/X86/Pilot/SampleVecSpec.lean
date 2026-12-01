module

public import X86.Pilot.SampleVecSlot

/-!
# `ProverState::sample_vec`: the slot, the block and the contract

`allocStep` runs `__rust_alloc(16 n, 8)` to the loop's head; `spec` joins it with `callStep` and `slotStep` by
`Sym.loop`.
-/

namespace X86.Pilot.SampleVec

open X86.Sym X86.Model.Keccak X86.Code.F.Sample_vec_3beaba58 X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.RustAllocKit X86.Pilot.SampleVecModel
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The block**: `__rust_alloc(16 n, 8)`, then the loop's head. -/
theorem allocStep {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    {st1 : MachineState} (hm1 : Match (Env.ofMachine m [(R 80 m, 88), (outOf m, 24)] (fun _ => 0)
      (Host.addrOf (k + 27)).toBitVec) wA.S2 st1.data)
    (hpc1 : st1.pc = Labels.label raL ∧ retOf st1.data = Host.addrOf (k + 27)) (hn : nOf m ≠ 0) :
    Eventually (stepX) (fun st => ∃ q, Head k m q 0 st) st1 := by
  have hs := hpre.stk
  obtain ⟨hW, hR, hT⟩ := hpre.nat
  obtain ⟨hRm, hRn, hRG⟩ := hs.frame
  have hs0 := hs.sp
  have w0 := hs.wNw
  have o0 := hpre.oNw
  have hn16 := hpre.n16
  have oT := hpre.oT
  have t0 := hpre.tNw
  have tSp := hpre.tSp
  have sN := hpre.sNw
  have sT := hpre.sT
  have sW := hpre.sW
  have sG := hpre.sG
  have nRG := hRG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 o0 t0 sN b0
  unfold Apart at oT sT sW sG nRG
  have aRo : Apart (R 80 m) 88 (outOf m) 24 := by unfold Apart; omega
  let EA := Env.ofMachine m [(R 80 m, 88), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 27)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hpre.oMap, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
  ok_split wA_ok with a0 a1 a2 a3 a4 a5 a6 hdi1 hsi1 hsp1 hbx1 h141 h151 hkp1 hw40 hw48 hw56 hw64 hw72 hw80 hww1
    hr1
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 80 m) 80) := by
    have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 88) (lo := 0) (hi := 80) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1' : rspOf st1.data = R 80 m := (hm1.regs .rsp _ hsp1).trans (ptr0 rfl)
  have hW1 : ∀ o, o + 8 ≤ 88 → word st1.data.dmem (R 80 m + BitVec.ofNat 64 o) =
      (loadSym wA.S2.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 88) (by rw [hr1]; rfl) rfl ho
  have hcf1 : CallFrame m (R 80 m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW1 40 (by decide)).trans (by rw [hw40]; rfl)
    · exact (hW1 48 (by decide)).trans (by rw [hw48]; rfl)
    · exact (hW1 56 (by decide)).trans (by rw [hw56]; rfl)
    · exact (hW1 64 (by decide)).trans (by rw [hw64]; rfl)
    · exact (hW1 72 (by decide)).trans (by rw [hw72]; rfl)
    · refine (hW1 80 (by decide)).trans ?_
      rw [hw80]
      show EA.load 0 80 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hRm (by decide), r_add]
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 8 := hm1.regs .rsi _ hsi1
  have hdi : (reg st1.data .rdi).toNat = 16 * nOf m := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi1]
    show (BinOp.apply .shl .W64 (reg m .rdx) (BitVec.ofNat 64 4)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    unfold nOf at hn16 ⊢
    omega
  have hpre1 := rustAllocPre hs hsp1' hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := EA) (k := k) (i := 27) hpc1 hra hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, hF, hal, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hs hsp1' hk1 hf1 hq
  rw [hdi] at hF hadd hfr hfr1
  rw [hsi] at hal
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 80 m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
    have ho : 40 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
    · revert hx
      range_omega
  have hsp2' : rspOf st2.data = R 80 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1'])
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  have hbx2 : reg st2.data .rbx = outOf m := (hreg .rbx rfl).trans (hm1.regs .rbx _ hbx1)
  have h142 : reg st2.data .r14 = reg m .rdx := (hreg .r14 rfl).trans (hm1.regs .r14 _ h141)
  have hRm2 : Mapped st2.data.dmem (R 80 m) 88 := hRm.of_kept hk2
  let EC := Env.ofMachine st2.data [(R 80 m, 88), (outOf m, 24)] (fun _ => 0) 0
  have hwfC : EC.WF :=
    Env.wf_of ⟨⟨hRm2, hRn⟩, ⟨hpre.oMap.of_kept hk2, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
  have hmC : Match EC SB st2.data := by
    have h0 : Match EC (init [88, 24] [(.rsp, .ptr 0 8)]) st2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st2.data .rbx = EC.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, hbx2, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  ok_split wB_ok with hspB h12B h13B hkpB hw16 hw24 hw32 hwwB hrB
  refine walk_then hp wB hwfC (by walk_ret) hpc2 hmC ⟨fun st3 ⟨_, hc, _⟩ => ?_, fun st3 ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ⟨reg st2.data .rax, ?_⟩, trivial⟩
  · exfalso
    exact hp0 ((zero_test .rax true hc.1).mp rfl)
  · exfalso
    have h := (zero_test .r14 true hc.1).mp rfl
    rw [show EC.regs .r14 = reg st2.data .r14 from rfl, h142] at h
    exact hn (by unfold nOf; rw [h]; rfl)
  have hfB : SameOutside st2.data.dmem st3.data.dmem (InRange (R 80 m + BitVec.ofNat 64 16) 24) :=
    hm3.sameOutside_range hwfC hwwB (r := 0) (sz := 88) (lo := 16) (hi := 40) rfl (hRn.mono (by omega))
      (by decide)
  have hW3 : ∀ o, o + 8 ≤ 88 → word st3.data.dmem (R 80 m + BitVec.ofNat 64 o) =
      (loadSym wB.S2.mem 0 o 8).eval EC := fun o ho => hm3.word hwfC (r := 0) (sz := 88) (by rw [hrB]; rfl) rfl ho
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwfC
  have hlv : ∀ a, live st3.data.dmem a = live st2.data.dmem a := live_eq hfB fun j hj h => by
    revert h
    range_omega
  have hnz : 0 < 16 * nOf m := by omega
  have aqS : Apart (reg st2.data .rax) (16 * nOf m) (sfOf m) 232 :=
    AllocZeroed.fresh_apart hF hnz hpre.sMap (by decide) hpre.sNw
  have hFn := hF.1
  unfold NoWrap at hFn
  unfold Apart at aqS
  have hfm := hfr.trans hfB
  refine ⟨⟨by omega, ?_, ?_, (hm3.regs .r14 _ (keeps_reg hkpB (by simp))).trans h142,
    (hm3.regs .r15 _ (keeps_reg hkpB (by simp))).trans ((hreg .r15 rfl).trans (hm1.regs .r15 _ h151)),
    (hm3.regs .rbx _ (keeps_reg hkpB (by simp))).trans hbx2,
    (hm3.regs .rbp _ (keeps_reg hkpB (by simp))).trans
      ((hreg .rbp rfl).trans (hm1.regs .rbp _ (keeps_reg hkp1 (by simp)))),
    (hm3.regs .rsp _ hspB).trans (eval_ptr rfl 8),
    hcf2.walk hm3 hwfC hwwB (r := 0) (sz := 88) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne,
    by rw [hW3 16 (by decide), hw16]; exact h142, by rw [hW3 24 (by decide), hw24]; rfl,
    by rw [hW3 32 (by decide), hw32]; rfl, hp0, hal,
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hadd.1, fun a ha => (hlv a).trans (hadd.2 a ha), hadd.3⟩, fun t ht => absurd ht (by omega),
    hfm.mono fun a ha => ?_⟩, hpc3, ?_⟩
  · rw [show reg st3.data .r12 = _ from hm3.regs .r12 _ h12B]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st2.data .rax) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm]
  · rw [show reg st3.data .r13 = _ from hm3.regs .r13 _ h13B]
    show reg st2.data .r14 = _
    rw [h142]
    unfold nOf
    rw [Nat.sub_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rcases ha with (ha | ha | ha) | ha
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl (ha.mono (by omega))))
    · exact .inr (.inr (.inr (.inl (by revert ha; range_omega))))
  · show fsOf st3.data.dmem (sfOf m) = fsOf m.dmem (sfOf m)
    exact fsOf_congr fun j hj => hfm _ (by rintro ((h | h | h) | h) <;> revert h <;> range_omega)

omit [AllocModel] in
/-- `16 n`'s zero test. -/
theorem s16_zero {E : Env} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 VecClone.s16 VecClone.s16) (.lit 0)).eval E = b) :
    b = true ↔ 16 * (E.regs .rdx).toNat % 2 ^ 64 = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, VecClone.s16, BinOp.apply, ext_W64, BitVec.and_self] at h
  rw [← h, beq_iff_eq, ← BitVec.toNat_inj]
  simp only [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, Width.bits]
  omega

/-- **The contract**: placed anywhere, `sample_vec(n)` returns the next `n` challenges and moves the state on. -/
theorem spec {k : Nat} (hp : Placed code k) (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hsmp : Spec (Labels.label smpL) Sample.Pre Sample.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hs := hpre.stk
  obtain ⟨hW, hR, hT⟩ := hpre.nat
  obtain ⟨hRm, hRn, hRG⟩ := hs.frame
  have hs0 := hs.sp
  have hn16 := hpre.n16
  have oT := hpre.oT
  have t0 := hpre.tNw
  have tSp := hpre.tSp
  have o0 := hpre.oNw
  have sN := hpre.sNw
  have sO := hpre.sO
  have sT := hpre.sT
  have oG := hpre.oG
  have nRG := hRG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at t0 o0 sN b0
  unfold Apart at oT sO sT oG nRG
  have aRo : Apart (R 80 m) 88 (outOf m) 24 := by unfold Apart; omega
  let EA := Env.ofMachine m [(R 80 m, 88), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 27)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hpre.oMap, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
  have hm : Match EA SA m := by
    have h0 : Match EA (init [88, 24] [(.rsp, .ptr 0 80)]) m := match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((eval_ptr rfl 80).trans (r_add 80 m)).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg m .rdi = EA.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  ok_split wA_ok with hsp0 hcs0 hl0 hl8 hl16 hww0 hr0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  have hz : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 VecClone.s16 VecClone.s16) (.lit 0)).eval EA = b →
      (b = true ↔ nOf m = 0) := fun b hb => by
    rw [s16_zero hb, show (EA.regs .rdx) = reg m .rdx from rfl]
    unfold nOf at hn16 ⊢
    omega
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · -- `n = 0`: the dangling vector.
    have hdx : reg m .rdx = 0 := (zero_test .rdx true hc.1).mp rfl
    have hn : nOf m = 0 := by unfold nOf; rw [hdx]; rfl
    have hf : SameOutside m.dmem st'.data.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (R 80 m) 80 q) :=
      (hm'.sameOutside_within hwf hww0).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inr ((inRange_iff (hRn.mono (by omega))).mpr ⟨by omega, by omega⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inl ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)
    have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wA.S0.mem 1 o 8).eval EA := fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [hr0]; rfl) rfl ho
    refine ⟨exit_ret (r := 0) rfl hRm (o := 80) (by decide) (by rw [r_add]) hpc',
      exit_rsp hm' rfl hsp0 (k := 88) (by rw [← r_add 80 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ?_, by rw [hWo 16 (by decide), hl16, hdx]; rfl, ?_,
      fun _ => ⟨by unfold blk; rw [hWo 8 (by decide), hl8]; rfl, live_eq hf fun i hi hx => ?_⟩,
      fun h => absurd hn h, hf.mono fun q hq => ?_, hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · have h := hWo 0 (by decide)
      rw [BitVec.add_zero] at h
      rw [h, hl0, hdx]
      rfl
    · rw [hn]
      exact fsOf_congr fun j hj => hf _ (by rintro (h | h) <;> revert h <;> range_omega)
    · rcases hx with hx | hx <;> revert hx <;> range_omega
    · rcases hq with hq | hq
      · exact .inl hq
      · exact .inr (.inr (.inr (.inr (.inl (by revert hq; range_omega)))))
  · -- The loop's head with `n ≠ 0` but `16 n = 0`: excluded.
    exfalso
    have h1 := (zero_test .rdx false hc.1)
    have h2 := (hz _ hc.2.1).mp rfl
    simp only [Bool.false_eq_true, false_iff] at h1
    exact h1 (BitVec.eq_of_toNat_eq h2)
  · -- `n ≠ 0`: the block and the loop.
    have hn : nOf m ≠ 0 := fun h => absurd ((hz _ hc.1).mpr h) (by decide)
    exact Eventually.bind (allocStep hp hra hpre hm1 hpc1 hn) fun st2 ⟨q, hH⟩ =>
      Sym.loop (Q := Ret m) (fun n st => ∃ i, n = nOf m - i ∧ Head k m q i st)
        (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (Eventually.bind (callStep hp hsmp hpre st hH)
          fun st2 hA => slotStep hp hpre st2 hA) fun st' h =>
            h.elim .inl fun hH' => .inr ⟨nOf m - (i + 1), by have := hH.inv.lt; omega, i + 1, rfl, hH'⟩)
        ⟨0, rfl, hH⟩
  · -- `16 n > isize::MAX - 7`: excluded.
    exfalso
    have h : VecClone.ovf.eval EA = false := hc.1
    rw [VecClone.ovf_true (env := EA) (by unfold nOf at hn16; exact hn16)] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.SampleVec
