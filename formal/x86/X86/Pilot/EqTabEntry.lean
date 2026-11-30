module

public import X86.Pilot.EqTabKit
public import X86.Cfg.Tac2Alloc

/-!
# `multilinear::eq_table`: the entry

The pushes, then below 16 variables the pops and the tail jump to `eq_table_serial` (its contract `Post` here, by
`eqTab_lt`), else `calloc(16384, 1)` for `low` (`AtB`).
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt outOf rP nOf rV lenOf szOf blk)

@[expose] public section

/-- The entry's test: more than 15 variables. -/
def c15 : SBool := .and (.not (.cmp .ult .W64 (.reg .rdx) (.lit 15))) (.not (.cmp .eq .W64 (.reg .rdx) (.lit 15)))

theorem c15_eval [Labels] (E : Env) : c15.eval E = decide (15 < (E.regs .rdx).toNat) := by
  simp only [c15, SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
  by_cases h1 : (E.regs .rdx).toNat < 15
  · simp only [show (E.regs .rdx).toNat < 15 % 2 ^ 64 from h1, decide_true, Bool.not_true, Bool.false_and]
    exact (decide_eq_false (by omega)).symm
  · have e1 : decide ((E.regs .rdx).toNat < 15 % 2 ^ 64) = false := decide_eq_false h1
    rw [e1, Bool.not_false, Bool.true_and]
    by_cases h2 : (E.regs .rdx).toNat = 15
    · have e2 : (E.regs .rdx == BitVec.ofNat 64 15) = true :=
        beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [h2]; rfl))
      rw [e2]
      exact (decide_eq_false (by omega)).symm
    · have e2 : (E.regs .rdx == BitVec.ofNat 64 15) = false :=
        beq_eq_false_iff_ne.mpr fun he => h2 (by rw [he]; rfl)
      rw [e2]
      exact (decide_eq_true (by omega)).symm

section
variable [XHost] [AllocModel]

/-- The entry's environment: the frame. -/
abbrev EA (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(B m, 120)] (fun _ => 0) (Host.addrOf (k + 22)).toBitVec

/-- The frame at the entry. -/
theorem match_E {D k : Nat} {m : MachineData} (hpre : Pre D m) : (EA k m).WF ∧ Match (EA k m) SE m := by
  obtain ⟨-, hBm, hBn, -⟩ := frame hpre
  exact ⟨Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 112).trans (b_add m)).symm, trivial⟩ trivial trivial trivial⟩

/-- **The tail case**: below 16 variables, at `eq_table_serial`'s entry after the pushes and pops, its contract gives
`Post`. -/
theorem tail {D k : Nat} {m : MachineData} (hpre : Pre D m) (hn : nOf m < 16)
    (hser : Spec (Labels.label serialL) EqTableSerial.Pre EqTableSerial.Post) {st1 : MachineState}
    (hm1 : Match (EA k m) wE.S1 st1.data) (hpc1 : st1.pc = Labels.label serialL) :
    Eventually (stepX) (Ret D m) st1 := by
  obtain ⟨hBN, hBm, hBn, hBG, hBo, hBr⟩ := frame hpre
  have hwf := (match_E (k := k) hpre).1
  have hN := nums hpre
  have zR := hN.zR
  have kN := hN.kN
  have zS := hN.zS
  have w0 := hpre.wNw
  unfold NoWrap at w0
  ok_split wE_ok with e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  obtain ⟨d1, pc1⟩ := st1
  dsimp only at hpc1 hm1
  subst hpc1
  have kr : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rbx, .rbp, .r12, .r13, .r14, .r15], reg d1 r = reg m r := fun r hr =>
    hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp e16 r hr))
  have hsp : rspOf d1 = rspOf m := (hm1.regs .rsp _ e15).trans ((eval_ptr rfl 112).trans (b_add m))
  have hk : Kept m.dmem d1.dmem := hm1.kept hwf
  have hf : SameOutside m.dmem d1.dmem (InRange (B m + BitVec.ofNat 64 80) 32) := by
    have h := hm1.sameOutside_range hwf e17 (r := 0) (sz := 120) (lo := 80) (hi := 112) rfl (hBn.mono (by omega))
      (by decide)
    exact h
  have hfX : ∀ (a : BitVec 64) (L : Nat), NoWrap a L → Apart a L (K D m) (Z D (nOf m) + 8) → ∀ o, o + 8 ≤ L →
      word d1.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := fun a L hn ha o ho =>
    hf.word fun j hj h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      have hB80 : (B m + BitVec.ofNat 64 80).toNat = (B m).toNat + 80 := toNat_add_ofNat _ _ (by omega)
      have hnw : NoWrap (B m + BitVec.ofNat 64 80) 32 := by unfold NoWrap; rw [hB80]; omega
      have ha' : Apart a L (B m + BitVec.ofNat 64 80) 32 := by
        unfold Apart at ha ⊢
        rw [hB80]
        omega
      exact not_inRange_of_apart ha' hn hnw (by omega) h
  have hdx : nOf d1 = nOf m := by unfold nOf; rw [kr .rdx (by simp)]
  have hdi : outOf d1 = outOf m := kr .rdi (by simp)
  have hsi : rP d1 = rP m := kr .rsi (by simp)
  have hcong : ∀ i < nOf m, rV d1 i = rV m i := fun i hi => by
    have e0 := hfX (rP m) (16 * nOf m) hpre.rNw hpre.rW (16 * i) (by omega)
    have e8 := hfX (rP m) (16 * nOf m) hpre.rNw hpre.rW (16 * i + 8) (by omega)
    unfold rV
    rw [hsi, e0, BitVec.add_assoc, ← BitVec.ofNat_add, e8]
  have hW48 : (W 48 d1).toNat = (rspOf m).toNat - (stack + 48) := by
    unfold W
    rw [hsp]
    exact toNat_below (by omega)
  obtain ⟨wm, wn, wg, wo, wr⟩ := sub hpre (b := W 48 d1) (n := stack + 48 + 8) (by rw [hW48, kN]; omega)
    (by rw [hW48, kN]; omega)
  have t1 := hpre.t1
  have tw0 := hfX T1 16 t1.nw t1.win 0 (by decide)
  have tw8 := hfX T1 16 t1.nw t1.win 8 (by decide)
  rw [BitVec.add_zero] at tw0
  have hP : EqTableSerial.Pre d1 := by
    refine ⟨⟨by rw [hsp]; omega, wm.of_kept hk, wn, wg, hm1.df.trans hpre.df⟩, by rw [hdx]; exact hpre.n58,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, t1.map.of_kept hk, t1.nw, t1.al, tw0.trans t1.w0, tw8.trans t1.w1,
      Tbl.sub t1 (b := W 48 d1) (n := stack + 48 + 8) (by rw [hW48, kN]; omega) (by rw [hW48, kN]; omega),
      t1.g, by rw [hdi]; exact t1.o⟩
    · rw [hdi]; exact hpre.oMap.of_kept hk
    · rw [hdi]; exact hpre.oNw
    · rw [hdi]; exact wo.symm
    · rw [hdi]; exact hpre.oG
    · rw [hsi, hdx]; exact hpre.rMap.of_kept hk
    · rw [hsi, hdx]; exact hpre.rNw
    · rw [hsi, hdx]; exact wr.symm
    · rw [hsi, hdx]; exact hpre.rG
    · rw [hsi, hdx, hdi]; exact hpre.rO
  have hlv : ∀ p, live d1.dmem p = live m.dmem p := live_eq hf fun j hj h => by
    have hB80 : (B m + BitVec.ofNat 64 80).toNat = (B m).toNat + 80 := toNat_add_ofNat _ _ (by omega)
    have hnw : NoWrap (B m + BitVec.ofNat 64 80) 32 := by unfold NoWrap; rw [hB80]; omega
    have ha : Apart base size (B m + BitVec.ofNat 64 80) 32 := by
      have := hBG
      unfold Apart at this ⊢
      rw [hB80]
      omega
    exact not_inRange_of_apart ha base_nw hnw hj h
  have hret : word d1.dmem (rspOf m) = word m.dmem (rspOf m) := by
    refine hf.word fun j hj h => ?_
    rw [show rspOf m = B m + BitVec.ofNat 64 112 from (b_add m).symm, BitVec.add_assoc, ← BitVec.ofNat_add] at h
    have hB80 : (B m + BitVec.ofNat 64 80).toNat = (B m).toNat + 80 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [hB80]; omega), hB80, toNat_add_ofNat _ _ (by omega)] at h
    omega
  refine Eventually.mono (hser d1 hP) fun st ⟨h1, h2, h3⟩ => ⟨?_, ?_, ?_⟩
  · rw [h1]
    show Int64.ofBitVec (word d1.dmem (rspOf d1)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hsp, hret]
  · rw [h2, hsp]
  · obtain ⟨p0, p16, pb, pal, pfr, pad, ptb, psf, psv⟩ := h3
    have hlen : lenOf d1 = lenOf m := by unfold lenOf; rw [hdx]
    have hsz : szOf d1 = szOf m := by unfold szOf; rw [hlen]
    have hblk : blk d1 st.data = blk m st.data := by unfold blk; rw [hdi]
    rw [hdi, hlen] at p0 p16
    rw [hblk] at pb pal pfr pad ptb psf
    rw [hsz] at pfr pad
    rw [hlen, hdx] at ptb
    refine ⟨p0, p16, pb, pal, ⟨pfr.1, fun i hi => ?_, pfr.2.2.1, pfr.2.2.2⟩, pad.1,
      fun p hp _ => (pad.2 p hp).trans (hlv p), fun j hj => ?_, fun a ha => ?_, ⟨fun r hr => ?_, hk.trans psv.2.1,
      psv.2.2.trans hm1.df⟩⟩
    · cases hm' : m.dmem.get? (blk m st.data + BitVec.ofNat 64 i) with
      | none => rfl
      | some v =>
        have h := hk _ (by rw [hm']; rfl)
        rw [pfr.2.1 i hi] at h
        exact absurd h (by decide)
    · rw [eqTab_lt _ hn, ← eqT_congr hcong]
      exact ptb j hj
    · rw [psf a fun h => ?_, hf a fun h => ?_]
      · exact ha (.inr (.inl (by
          have hB80 : (B m + BitVec.ofNat 64 80).toNat = (B m).toNat + 80 := toNat_add_ofNat _ _ (by omega)
          rw [inRange_iff (by rw [hB80]; omega), hB80] at h
          refine (inRange_iff (by omega)).mpr ⟨by omega, ?_⟩
          rw [kN]
          unfold Z
          omega)))
      · rcases h with h | h | h | h
        · rw [hdi] at h
          exact ha (.inl h)
        · refine ha (.inr (.inr (.inr ?_)))
          rw [hsz] at h
          cases hm' : m.dmem.get? a with
          | none => rfl
          | some v => exact absurd h (RustAlloc.not_fresh pfr (hk a (by rw [hm']; rfl)))
        · exact ha (.inr (.inr (.inl h)))
        · refine ha (.inr (.inl ?_))
          rw [inRange_iff (wn.mono (by omega)), hW48] at h
          refine (inRange_iff (by omega)).mpr ⟨by rw [kN]; omega, by rw [kN]; omega⟩
    · rw [psv.1 r hr]
      have := calleeSaved_mem hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact kr _ (by simp)

end

end

end X86.Pilot.EqTab
