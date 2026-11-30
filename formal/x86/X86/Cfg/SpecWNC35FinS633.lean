module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35FinS633
import all X86.Pilot.NC35FinWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35FinS633`

`step633`, `s633` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35FinS633

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinKit2
open X86.Pilot.NC35FinWalks
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **A pattern's head** (633 to 649, 633 or 702). -/
theorem step633W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat}
    {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} {p : Nat} (st : MachineState) (hA : C633 k m t d0 A rc rp p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C649 k m t d0 A rc rp p 0 st' ∨ C633 k m t d0 A rc rp (p + 1) st' ∨
      C702 k m t d0 A rc rp st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hA.fb
  have hB := hF.bd
  have hk0 := hB.k0
  have hk : Kept m.dmem st.data.dmem := hk0.trans hB.kp
  have hlt := hA.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmP, hnP⟩ := ro_map hP (o := .pats) trivial hk
  have zP := (hP.ro .pats trivial (by simp only [oAt]; omega_only [hlt])).2.2.1
  dsimp only [oAt] at zP hmP hnP
  unfold Apart at zP
  unfold NoWrap at hnP
  have hpt : (pat m p).toNat = (paP m).toNat + 1048 * p := toNat_add_ofNat _ _ (by omega_only [hnP, hlt])
  have hm1 : Mapped st.data.dmem (pat m p) 24 := mapped_sub hmP hnP (by omega_only [hpt])
    (by omega_only [hpt, hlt])
  have hn1 : NoWrap (pat m p) 24 := by unfold NoWrap; omega_only [hpt, hnP, hlt]
  let E := Env.ofMachine st.data [(F m, 5920), (pat m p, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hmF, hnF⟩, ⟨hm1, hn1⟩] [zP, hpt, hlt, f1, f2, g0, g1]
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have ld : ∀ o v, (o, v) ∈ tbl m t A ∨ (o, v) ∈ tbC m rp → E.load 0 (o + 32) 8 = v := fun o v h => by
    have ho : o + 32 + 8 ≤ 5920 := by
      rcases h with h | h <;> simp only [tbl, tbC, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
        omega
    rw [load_eq (r := 0) rfl hmF ho, f_g m o]
    exact h.elim (hB.ws (o, v)) (hA.wc (o, v))
  have l448 : E.load 0 448 8 = paP m := ld 416 _ (.inr (by simp [tbC]))
  have hm : Match E NC35FinWalks.S633 st.data := by
    match_with using [NC35FinWalks.S633] [hrsp] [hal]
    rw [Env.base_eq (r := 1) rfl]
    show BinOp.apply .add .W64 (E.load 0 448 8) (BinOp.apply .mul .W64 (st.data.regs.get64 .rax)
      (BitVec.ofNat 64 1048)) = _
    rw [l448, hA.rax, mulNX, lt64 (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
    unfold pat; rw [Nat.mul_comm]
  have hpw : ∀ j, j + 8 ≤ 24 → E.load 1 j 8 = ew m (pat m p) j := fun j hj => by
    rw [load_eq (r := 1) rfl hm1 hj]
    have := ro_word hpre hP (o := .pats) trivial hk0 hB.hi hB.h0 hB.fr (j := 1048 * p + j)
      (by dsimp only [oAt]; omega_only [hj, hlt])
    dsimp only [oAt] at this
    unfold ew pat
    rw [add_off, this]
  have l544 : E.load 0 544 8 = BitVec.ofNat 64 (paN m) := ld 512 _ (.inr (by simp [tbC]))
  have hpl : paN m < 2 ^ 64 := (ew m (tmP m) 40).isLt
  have hcl : pcN m p < 2 ^ 64 := (ew m (pat m p) 16).isLt
  have c1 : (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.load 0 544 8)).eval E =
      decide (p + 1 < paN m) := by
    show CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1))
      (E.load 0 544 8) = _
    rw [hA.rax, addN, l544]
    simp only [CmpOp.apply, low_W64, BitVec.ult, lt64 hpl, lt64 (show p + 1 < 2 ^ 64 by omega_only [hlt, hpl])]
  have c2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E =
      decide (pcN m p = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 1 16 8) (E.load 1 16 8)) (BitVec.ofNat 64 0) = _
    rw [andZ, hpw 16 (by decide), toN (ew m (pat m p) 16)]
    simp only [CmpOp.apply, low_W64]
    by_cases h : pcN m p = 0
    · simp [show (ew m (pat m p) 16).toNat = 0 from h]; exact h
    · have hne0 : BitVec.ofNat 64 (pcN m p) ≠ 0 := fun e =>
        h (by have := congrArg BitVec.toNat e; rwa [lt64 hcl] at this)
      simp only [h, decide_false]
      exact decide_eq_false hne0
  ok_split w633_ok with hnx s1sp s1bx s113 s114 s1kp s1w288 s1w128 s1ww s1rg
  simp only [nxOk, Bool.and_eq_true, beq_iff_eq] at hnx
  obtain ⟨⟨⟨⟨⟨n0ax, n0sp⟩, n0kp⟩, n0w288⟩, n0ww⟩, n0rg⟩ := hnx
  have kG := hpre.kG
  have hbw := AllocModel.base_nw
  unfold Apart at kG
  unfold NoWrap at hbw
  have hXw : ∀ q : BitVec 64, (∃ p ∈ [(0, 128, 136), (0, 288, 296)], (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → StkW m [(96, 104), (256, 264)] q := by
    intro q ⟨p, hp, a, b⟩
    have hin := inLim (lo := 128) (hi := 296) (by decide) ⟨p, hp, a, b⟩
    refine ⟨⟨by omega_only [hin, f1], by omega_only [hin, f2]⟩, .inl ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨(96, 104), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    · exact ⟨(256, 264), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
  have post : ∀ (S : SState) (st' : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st'.data →
      writesWithin S lim = true → lim.all (fun p => p.1 == 0) = true →
      (∀ p ∈ lim, p ∈ [(0, 128, 136), (0, 288, 296)]) → S.reg .rsp = some (.ptr 0 32) →
      (∀ q ∈ [Reg64.rbp, .r8, .r9, .r10, .r15], S.reg q = some (.reg q)) →
      FB m t d0 A rc rp st' ∧ WordsAt st'.data.dmem (G m) (tbC m rp) ∧
        RowAt m st'.data.dmem rp (rowP m t (fS m t).q p) ∧
        st'.data.regs.get64 .r8 = tmP m ∧ st'.data.regs.get64 .r9 = BitVec.ofNat 64 (bE m t) ∧
        st'.data.regs.get64 .r10 = BitVec.ofNat 64 (bS m t) := by
    intro S st' lim hm' hww hl hsub hsp hkp
    have hf' := frR hm' hwf hww (r := 0) rfl hl
    have hX' : ∀ q, (∃ p ∈ lim, (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) →
        StkW m [(96, 104), (256, 264)] q := fun q ⟨p, hp, h⟩ => hXw q ⟨p, hsub p hp, h⟩
    have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hlv' : ∀ q, live st'.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf' fun i hi h => by
      have := (hX' _ h).1
      rw [toNat_add_ofNat _ _ (by omega_only [hbw, hi])] at this
      omega_only [this, kG, hi, g0, g1]
    have hr : ∀ q ∈ [Reg64.rbp, .r8, .r9, .r10, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => (reg_of hm' (hkp q hq)).trans rfl
    exact ⟨fb_gen hpre hF hf' (fun q h => .inl (hX' q h)) (by decide) hk' (fun q _ => hlv' q) hm'.df
      ((reg_of hm' hsp).trans ((eval_ptr rfl 32).trans (f32 m))) ((hr .rbp (by simp)).trans hB.rbp)
      ((hr .r15 (by simp)).trans hB.r15),
      ws_keep hpre hA.wc hf' _ (fun q h => (hX' q h).2) [224, 128, 416, 512] rfl (by decide),
      row_gen hpre hk0 hf' (fun q h => .inl (hX' q h).1) hF.rcap hF.rb hA.row,
      (hr .r8 (by simp)).trans hA.r8, (hr .r9 (by simp)).trans hA.r9, (hr .r10 (by simp)).trans hA.r10⟩
  have hkp0 : ∀ q ∈ [Reg64.rbp, .r8, .r9, .r10, .r15], w633.S0.reg q = some (.reg q) := fun q hq =>
    beq_iff_eq.mp (List.all_eq_true.mp n0kp q (by simp only [List.mem_cons] at hq ⊢; rcases hq with h | h | h | h | h
      <;> simp_all))
  have hax1 : (Sym.bin .add .W64 (.reg .rax) (.lit 1)).eval E = BitVec.ofNat 64 (p + 1) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
    rw [hA.rax, addN]
  walk_openWX hp w633 hwf (allWithin_box w633 w633_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hA.pc
      hm [] [] as st1 hm1 hc1 hpc1
  · obtain ⟨hF1, hwc1, hrow1, h8, h9, h10⟩ := post _ _ _ hm1 n0ww (by decide) (by decide) n0sp hkp0
    have hp1 : p + 1 < paN m := by
      have h : (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.load 0 544 8)).eval E = true := hc1.1
      rw [c1] at h; exact of_decide_eq_true h
    have h0 : pcN m p = 0 := by
      have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = true :=
        hc1.2.1
      rw [c2] at h; exact of_decide_eq_true h
    refine .done _ (.inr (.inl ⟨hpc1, hF1, hp1, (reg_of hm1 n0ax).trans hax1, h8, h9, h10, hwc1, ?_⟩))
    rw [rowP_succ, h0, rowPI_zero]; exact hrow1
  · obtain ⟨hF1, hwc1, hrow1, h8, h9, h10⟩ := post _ _ _ hm1 n0ww (by decide) (by decide) n0sp hkp0
    have hp1 : p + 1 = paN m := by
      have h : (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.load 0 544 8)).eval E = false := hc1.1
      rw [c1] at h; have := of_decide_eq_false h; omega_only [this, hlt]
    have h0 : pcN m p = 0 := by
      have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = true :=
        hc1.2.1
      rw [c2] at h; exact of_decide_eq_true h
    refine .done _ (.inr (.inr ⟨hpc1, hF1, h8, ?_⟩))
    rw [rowClaims_eq, ← hp1, rowP_succ, h0, rowPI_zero]; exact hrow1
  · have hkp1 : ∀ q ∈ [Reg64.rbp, .r8, .r9, .r10, .r15], w633.S1.reg q = some (.reg q) := fun q hq =>
      beq_iff_eq.mp (List.all_eq_true.mp s1kp q (by simp only [List.mem_cons] at hq ⊢; rcases hq with h | h | h | h | h
        <;> simp_all))
    obtain ⟨hF1, hwc1, hrow1, h8, h9, h10⟩ := post _ _ _ hm1 s1ww (by decide) (by decide) s1sp hkp1
    have h0 : pcN m p ≠ 0 := by
      have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = false := hc1.1
      rw [c2] at h; exact of_decide_eq_false h
    have hw1 : ∀ o, o + 8 ≤ 5920 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym w633.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 5920) (by rw [s1rg]; rfl) rfl ho
    refine .done _ (.inl ⟨hpc1, hF1, hlt, Nat.pos_of_ne_zero h0, h8, h9, h10,
      (reg_of hm1 s113).trans (hpw 8 (by decide)), (reg_of hm1 s114).trans rfl, ?_, hwc1, ?_, hrow1⟩)
    · rw [reg_of hm1 s1bx]
      show BinOp.apply .shl .W64 (E.load 1 16 8) (BitVec.ofNat 64 3) = _
      rw [hpw 16 (by decide)]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      unfold pcN; omega
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show word _ (G m + BitVec.ofNat 64 96) = _
        rw [← f_g m 96, hw1 _ (by decide), show 96 + 32 = 128 from rfl, s1w128]
        show BinOp.apply .add .W64 (E.load 0 88 8) (BinOp.apply .shl .W64 (BinOp.apply .mul .W64
          (st.data.regs.get64 .rax) (E.load 0 112 8)) (BitVec.ofNat 64 4)) = _
        rw [show E.load 0 88 8 = A.qp from ld 56 _ (.inl (by simp [tbl])),
          show E.load 0 112 8 = BitVec.ofNat 64 (bL m t) from ld 80 _ (.inl (by simp [tbl])), hA.rax]
        apply BitVec.eq_of_toNat_eq
        simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
          BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]
        have hb64 : bL m t < 2 ^ 64 := by
          have := hP.ne t hB.lo hB.hi; have := (nbW m).isLt; unfold bL bE at *; omega_only [this]
        rw [Nat.mod_eq_of_lt (show p < 2 ^ 64 by omega_only [hlt, hpl]), Nat.mod_eq_of_lt hb64]
        generalize p * bL m t = x
        generalize A.qp.toNat = y
        omega
      · show word _ (G m + BitVec.ofNat 64 256) = _
        rw [← f_g m 256, hw1 _ (by decide), show 256 + 32 = 288 from rfl, s1w288]
        exact hA.rax

/-- **`S633`**. -/
theorem s633W {k : Nat} (hp : Placed code k) : S633W k := fun _ hpre hP _ _ _ _ _ _ st h => step633W hp hpre hP st h

end

end X86.Pilot.NC35FinS633

end
