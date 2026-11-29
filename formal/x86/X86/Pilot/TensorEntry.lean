module

public import X86.Pilot.TensorDefs

/-!
# `whir_induce::tensor`: the entry

The pushes, `malloc(8)` (a trap on null), the vector `[1]`, then the return for an empty `s` or the outer head.
-/

namespace X86.Pilot.Tensor

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel X86.Pilot.TensorWalks
open X86.Code.F.Whir_induce_tensor

@[expose] public section

section
variable [AllocModel] [Host]

omit [AllocModel] [Host] in
/-- `[1]` is the vector before any element. -/
theorem tAt_zero (m : MachineData) : tAt m 0 = [1] := by
  simp [tAt, tens]

omit [AllocModel] [Host] in
theorem tens_nil_of {m : MachineData} (h : nOf m = 0) : tens (xs m) = [1] := by
  simp [xs, vals, h, tens]

/-- **Back from `malloc`**: the vector `[1]`, then the return (`s` empty) or the outer head. -/
theorem back {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 13)) (hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 8)
    (hax0 : reg st2.data .rax ≠ 0) (hF : Fresh m.dmem st2.data.dmem (reg st2.data .rax) 8)
    (hadd : Adds m.dmem st2.data.dmem (reg st2.data .rax) 8)
    (hfr : SameOutside m.dmem st2.data.dmem (fun q => InRange (reg st2.data .rax) 8 q ∨ InRange base size q ∨
      InRange (W 96 m) (stack + 96) q))
    (hcf2 : CallFrame m (B m) (ws m) st2.data) (hbx2 : reg st2.data .rbx = outOf m)
    (h142 : reg st2.data .r14 = sOf m) (h152 : reg st2.data .r15 = reg m .rdx) (hdf : st2.data.df = m.df) :
    Eventually (step1 Host.exe) (fun st => Ret m st ∨ ∃ p c, Hd k m 0 p c st) st2 := by
  have hs := hpre.stk
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  have hs96 : Stk 96 m := Stk.mono hs (by omega)
  have hRm : Mapped m.dmem (B m) 104 := hs96.frame.1
  have hRn : NoWrap (B m) 104 := hs96.frame.2
  have hRG : Apart (B m) 104 base size := hs96.frameG
  have oW := hpre.oW
  have oG := hpre.oG
  have oN := hpre.oNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at oN b0
  unfold Apart at oW oG hRG
  have aBo : Apart (B m) 104 (outOf m) 24 := by unfold Apart; omega
  have hk2 : Kept m.dmem st2.data.dmem := hcf2.kept
  have hFn := hF.1
  unfold NoWrap at hFn
  have aRq : Apart (reg st2.data .rax) 8 (B m) 104 := born_apart hF.2.1 hF.1 hRm (by decide) (by decide)
  have aqo : Apart (reg st2.data .rax) 8 (outOf m) 24 := born_apart hF.2.1 hF.1 hpre.oMap (by decide) (by decide)
  unfold Apart at aRq aqo
  have hW96 : (W 96 m).toNat = (rspOf m).toNat - (stack + 96) := hs96.nat.1
  have hRm2 : Mapped st2.data.dmem (B m) 104 := hRm.of_kept hk2
  let EC := Env.ofMachine st2.data [(B m, 104), (reg st2.data .rax, 8), (outOf m, 24)] (fun _ => 0) 0
  have aBo' := aBo
  unfold Apart at aBo'
  have hwfC : EC.WF := by
    env_with [⟨hRm2, hRn⟩, ⟨hF.2.2.1, hF.1⟩, ⟨hpre.oMap.of_kept hk2, hpre.oNw⟩] [aRq, aqo, aBo']
  have hmC : Match EC S13 st2.data := by
    have h0 : Match EC (init [104, 8, 24] [(.rsp, .ptr 0 8)]) st2.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show reg st2.data .rax = EC.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := reg st2.data .rax) (n := 8) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      exact (BitVec.add_zero _).symm
    · show reg st2.data .rbx = EC.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := outOf m) (n := 24) rfl, hbx2, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      exact (BitVec.add_zero _).symm
  ok_split w13_ok with hspR hpops hO0 hO8 hO16 hQR hwwR hrR hsp3 hbx3 hbp3 h123 hkp3 h8 h16 h24 h32 h40 hQ3 hww3 hr3
  have qG := hF.2.2.2
  unfold Apart at qG
  have hfin : ∀ (S : SState) (st3 : MachineState) (lim : List (Nat × Nat × Nat)), Match EC S st3.data →
      writesWithin S lim = true → (∀ p ∈ lim, p = (0, 8, 48) ∨ p = (1, 0, 8) ∨ p = (2, 0, 24)) →
      SameOutside m.dmem st3.data.dmem (fun q => (InRange (outOf m) 24 q ∧ (2, 0, 24) ∈ lim) ∨ Fr m q) ∧
        (∀ q, live st3.data.dmem q = live st2.data.dmem q) ∧ Kept m.dmem st3.data.dmem := by
    intro S st3 lim hm3 hww hsub
    have hw := hm3.sameOutside_within hwfC hww
    refine ⟨(hfr.trans hw).mono fun q hq => ?_, live_keep hw fun i hi ⟨pr, hpr, b, sz, hb, h1, h2⟩ => ?_,
      hk2.trans (hm3.kept hwfC)⟩
    · rcases hq with (hq | hq | hq) | ⟨pr, hpr, b, sz, hb, h1, h2⟩
      · exact .inr (.inl (born_get hF.2.1 hq))
      · exact .inr (.inr (.inl hq))
      · refine .inr (.inr (.inr (inW_of hpre (a := W 96 m) (n := stack + 96) (by omega) (by omega) hq)))
      · rcases hsub pr hpr with rfl | rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inr (.inr (.inr (inW_of hpre (a := B m + BitVec.ofNat 64 8) (n := 40)
            (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
            ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
              ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩))))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inr (.inl (born_get hF.2.1 ((inRange_iff hF.1).mpr ⟨by omega, by omega⟩)))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inl ⟨(inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩, hpr⟩
    · have hbi : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
      rcases hsub pr hpr with rfl | rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb) <;>
        dsimp only at h1 h2 <;> omega
  have hlv2 : ∀ q, q ≠ reg st2.data .rax → live st2.data.dmem q = live m.dmem q := hadd.2
  refine walk_then hp w13 hwfC (by walk_ret) hpc2 hmC ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st3 ⟨hm3, hc, hpc3⟩ => ?_,
    fun st3 ⟨hm3, hc, hpc3⟩ => ?_, trivial⟩
  · exact absurd ((zero_test .rax true hc.1).mp rfl) hax0
  · -- `s` empty: `out` is the vector `[1]`.
    have hn : nOf m = 0 := by
      have h := (zero_test .r15 true hc.1).mp rfl
      rw [show EC.regs .r15 = reg st2.data .r15 from rfl, h152] at h
      unfold nOf; rw [h]; rfl
    obtain ⟨hf3, hl3, hk3⟩ := hfin _ st3 _ hm3 hwwR (by decide)
    have hWo : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym w13.S1.mem 2 o 8).eval EC := fun o ho => hm3.word hwfC (r := 2) (sz := 24) (by rw [hrR]; rfl) rfl ho
    have hq0 : word st3.data.dmem (reg st2.data .rax + BitVec.ofNat 64 0) = 1 :=
      (hm3.word hwfC (r := 1) (sz := 8) (by rw [hrR]; rfl) rfl (by decide)).trans (by rw [hQR]; rfl)
    have hp3 : ptrO m st3.data = reg st2.data .rax := (hWo 8 (by decide)).trans (by rw [hO8]; rfl)
    have hc3 : capO m st3.data = 1 := by
      unfold capO
      have h := hWo 0 (by decide)
      rw [BitVec.add_zero] at h
      rw [h, hO0]
      rfl
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl hRm2 (o := 96) (by decide)
        (hcf2.words (96, word m.dmem (rspOf m)) (by simp [ws])) hpc3,
      exit_rsp hm3 rfl hspR (k := 104) (b104 (by omega) hr8), ?_, ?_, by rw [hc3, hn]; decide, ?_,
      hf3.mono fun q hq => hq.elim (fun h => .inl h.1) .inr,
      ⟨exit_saved hm3 (r := 0) rfl hRm2 hpops (fun p hp => ?_) (fun q hq hn' => ?_), hk3,
        hm3.df.trans hdf⟩⟩)
    · rw [hWo 16 (by decide), hO16, hn]
      rfl
    · rw [hp3, hc3]
      exact ⟨by decide, hax0, by rw [hl3]; exact hadd.1, hF.2.2.1.of_kept (hm3.kept hwfC), hF.1, hF.2.2.2, hF.2.1,
        fun q hq => .inl ((hl3 q).trans (hlv2 q hq))⟩
    · rw [hp3, hn, tens_nil_of hn]
      exact vals_eq rfl fun j hj => by
        obtain rfl : j = 0 := by omega
        exact hq0
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hcf2.words (48, reg m .rbx) (by simp [ws])⟩
      · exact ⟨by decide, hcf2.words (56, reg m .r12) (by simp [ws])⟩
      · exact ⟨by decide, hcf2.words (64, reg m .r13) (by simp [ws])⟩
      · exact ⟨by decide, hcf2.words (72, reg m .r14) (by simp [ws])⟩
      · exact ⟨by decide, hcf2.words (80, reg m .r15) (by simp [ws])⟩
      · exact ⟨by decide, hcf2.words (88, reg m .rbp) (by simp [ws])⟩
    · cases q <;> simp [calleeSaved, pops] at hq hn'
  · -- The outer head with `[1]`.
    have hn : nOf m ≠ 0 := by
      have h := (zero_test .r15 false hc.1)
      rw [show EC.regs .r15 = reg st2.data .r15 from rfl, h152] at h
      intro h0
      have : reg m .rdx = 0 := by unfold nOf at h0; exact BitVec.eq_of_toNat_eq h0
      exact absurd (h.mpr this) (by decide)
    obtain ⟨hf3, hl3, hk3⟩ := hfin _ st3 _ hm3 hww3 (by decide)
    have hW3 : ∀ o, o + 8 ≤ 104 → word st3.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym w13.S2.mem 0 o 8).eval EC := fun o ho => hm3.word hwfC (r := 0) (sz := 104) (by rw [hr3]; rfl) rfl ho
    have hq0 : word st3.data.dmem (reg st2.data .rax + BitVec.ofNat 64 0) = 1 :=
      (hm3.word hwfC (r := 1) (sz := 8) (by rw [hr3]; rfl) rfl (by decide)).trans (by rw [hQ3]; rfl)
    have hcs : ∀ q, q ∈ [Reg64.r13, .r14, .r15] → reg st3.data q = reg st2.data q := fun q hq =>
      hm3.regs q _ (keeps_reg hkp3 hq)
    refine .done _ (.inr ⟨_, _, hpc3, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hm3.regs .rbx _ hbx3,
      (hm3.regs .r12 _ h123), hm3.regs .rbp _ hbp3, (hm3.regs .rsp _ hsp3).trans (eval_ptr rfl 8), by decide,
      by decide, ?_⟩)
    · rw [hcs .r14 (by simp), h142]
      simp
    · refine hcf2.walk hm3 hwfC hww3 (r := 0) (sz := 104) rfl rfl fun q hq hne b sz' hb => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact absurd rfl hne
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        unfold Apart; omega
    · rw [hW3 8 (by decide), h8] <;> rfl
    · rw [hW3 16 (by decide), h16] <;> rfl
    · rw [hW3 24 (by decide), h24] <;> rfl
    · rw [hW3 32 (by decide), h32]; exact hbx2
    · rw [hW3 40 (by decide), h40]
      show BinOp.apply .add .W64 (reg st2.data .r14) (BinOp.apply .mul .W64 (reg st2.data .r15) (BitVec.ofNat 64 8)) = _
      rw [h142, h152]
      simp only [BinOp.apply, low_W64, ext_W64]
      have h59 := hpre.n59
      unfold nOf at h59 ⊢
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod]
      omega
    · exact ⟨by decide, hax0, by rw [hl3]; exact hadd.1, hF.2.2.1.of_kept (hm3.kept hwfC), hF.1, hF.2.2.2, hF.2.1,
        fun q hq => .inl ((hl3 q).trans (hlv2 q hq))⟩
    · exact hf3.mono fun q hq => hq.elim (fun h => absurd h.2 (by decide)) id
    · rw [tAt_zero]
      exact vals_eq rfl fun j hj => by
        obtain rfl : j = 0 := by omega
        exact hq0

/-- **The entry**: `malloc(8)`, then the return (`s` empty) or the outer head with `[1]`. -/
theorem entry {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => Ret m st ∨ ∃ p c, Hd k m 0 p c st) ⟨m, Host.addrOf (k + 0)⟩ := by
  have hs := hpre.stk
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  have hs96 : Stk 96 m := Stk.mono hs (by omega)
  have hRm : Mapped m.dmem (B m) 104 := hs96.frame.1
  have hRn : NoWrap (B m) 104 := hs96.frame.2
  have hRG : Apart (B m) 104 base size := hs96.frameG
  have oW := hpre.oW
  have oG := hpre.oG
  have oN := hpre.oNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at oN b0
  unfold Apart at oW oG hRG
  have aBo : Apart (B m) 104 (outOf m) 24 := by unfold Apart; omega
  let EA := Env.ofMachine m [(B m, 104)] (fun _ => 0) (Host.addrOf (k + 13)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA S0 m := match_ofMachine ⟨rfl, trivial⟩
    ⟨((eval_ptr rfl 96).trans (r_add 96 m)).symm, trivial⟩ trivial trivial trivial
  ok_split w0_ok with hsp1 hdi1 hbx1 h141 h151 hkp1 hw48 hw56 hw64 hw72 hw80 hw88 hw96 hww1 hr1
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 96 m) 96) := by
    have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 104) (lo := 0) (hi := 96) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hsp1' : rspOf st1.data = R 96 m := (hm1.regs .rsp _ hsp1).trans (ptr0 rfl)
  have hW1 : ∀ o, o + 8 ≤ 104 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym w0.S0.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 104) (by rw [hr1]; rfl) rfl ho
  have hcf1 : CallFrame m (B m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW1 48 (by decide)).trans (by rw [hw48]; rfl)
    · exact (hW1 56 (by decide)).trans (by rw [hw56]; rfl)
    · exact (hW1 64 (by decide)).trans (by rw [hw64]; rfl)
    · exact (hW1 72 (by decide)).trans (by rw [hw72]; rfl)
    · exact (hW1 80 (by decide)).trans (by rw [hw80]; rfl)
    · exact (hW1 88 (by decide)).trans (by rw [hw88]; rfl)
    · refine (hW1 96 (by decide)).trans ?_
      rw [hw96]
      show EA.load 0 96 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hRm (by decide)]
      unfold B
      rw [r_add]
  have hpre1 : MallocPre st1.data := mallocPre hs96 hsp1' hk1 hm1.df
  refine call_leaf (env := EA) (k := k) (i := 13) hpc1 hmal hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hax0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterMalloc hs96 hsp1' hk1 hf1 hq
  have hdi : (reg st1.data .rdi).toNat = 8 := by rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi1]; rfl
  rw [hdi] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hFn := hF.1
  unfold NoWrap at hFn
  have aRq : Apart (reg st2.data .rax) 8 (B m) 104 := born_apart hF.2.1 hF.1 hRm (by decide) (by decide)
  have aqo : Apart (reg st2.data .rax) 8 (outOf m) 24 := born_apart hF.2.1 hF.1 hpre.oMap (by decide) (by decide)
  unfold Apart at aRq aqo
  have hW96 : (W 96 m).toNat = (rspOf m).toNat - (stack + 96) := hs96.nat.1
  have hcf2 : CallFrame m (B m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
    have ho : 48 ≤ p.1 ∧ p.1 ≤ 96 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact born_not hF.2.1 (hRm _ (by omega)) hx
    · exact not_inRange_of_apart (hs96.frameG) hRn base_nw (by omega) hx
    · revert hx
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
  have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1']; rfl)
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  exact back hp hpre hpc2 hsp2' hax0 hF hadd hfr hcf2 ((hreg .rbx rfl).trans (hm1.regs .rbx _ hbx1))
    ((hreg .r14 rfl).trans (hm1.regs .r14 _ h141)) ((hreg .r15 rfl).trans (hm1.regs .r15 _ h151))
    (hsv.2.2.trans hm1.df)

end

end

end X86.Pilot.Tensor
