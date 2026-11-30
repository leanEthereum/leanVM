module

public import X86.Pilot.ExecScalarsSetupSKit
public import X86.Pilot.ExecScalarsSetupWalks2
public import X86.Pilot.ExecScalarsReadPre
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: `malloc(8)` (`S58Ok`)

`w50` from the check's end: `max(B + 2, main_frame)` into R12 (`r12_eval`), EBP 8, `malloc(8)` from `F8`; after it
(`afterMalloc`) the powers' buffer at RAX, fresh, and `SC` with that one block (`SC.chg`).
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel]

section
variable {m : MachineData} (hs : Stk (1736 + cStk) m)
include hs

/-- `malloc`'s stack from `F8` lies in the window, below `F8`. -/
theorem wm_win {q : BitVec 64} (h : InRange (W 1744 m) stack q) :
    InRange (Wn m) nWn q ∧ q.toNat < (F8 m).toNat := by
  have hs' := ExecScalarsRead.stk_le hs (by decide : 1744 ≤ 1736 + cStk)
  obtain ⟨hW, -⟩ := hs'.nat
  have w0 := hs'.wNw
  unfold NoWrap at w0
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  rw [X86.Sym.inRange_iff (by omega)] at h
  exact ⟨win_of hs (by omega) (by omega), by omega⟩

/-- The frame's bytes past `F8 + 8` are not `malloc`'s stack. -/
theorem fr_notWm {o : Nat} (ho : o < 1744) : ¬InRange (W 1744 m) stack (at' (Fr m) o) := fun h => by
  have := (wm_win hs h).2
  have e := fb_nat hs (o := o) (i := 0) (by omega)
  rw [BitVec.add_zero] at e
  have e1 := f8_nat hs
  have e2 := fr_nat hs
  have hsp := hs.sp
  omega

end

variable [XHost]

omit [AllocModel] in
theorem r12_eval {E : Env} {b f : Nat} (hl : E.load 0 48 8 = BitVec.ofNat 64 b) (hr : E.regs .r12 = BitVec.ofNat 64 f)
    (hb : b + 2 < 2 ^ 64) (hf : f < 2 ^ 64) : r12S.eval E = BitVec.ofNat 64 (max (b + 2) f) := by
  have t1 : (BitVec.ofNat 64 (b + 2)).toNat = b + 2 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb
  have t2 : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hf
  have ea : aS.eval E = BitVec.ofNat 64 (b + 2) := by
    simp only [aS, Sym.eval, BinOp.apply, low_W64, ext_W64, hl]
    rw [Nat.add_comm, BitVec.ofNat_add]
  simp only [r12S, Sym.eval, SBool.eval, CmpOp.apply, low_W64, ea, hr, BitVec.ult, t1, t2]
  by_cases h1 : b + 2 < f
  · rw [Nat.max_eq_right (Nat.le_of_lt h1)]
    simp [h1]
  · by_cases h2 : b + 2 = f
    · subst h2
      rw [Nat.max_self]
      simp
    · rw [Nat.max_eq_left (by omega)]
      have h4 : BitVec.ofNat 64 (b + 2) ≠ BitVec.ofNat 64 f := by
        intro h
        have := congrArg BitVec.toNat h
        rw [t1, t2] at this
        exact h2 this
      simp [h1, h4]

/-- **`malloc(8)`** (`S58Ok`). -/
theorem s58Ok {k : Nat} (hp : Placed code k) (hlibc : Alloc.Libc) : S58Ok k := by
  intro m st hbp h50
  have he := hbp.ep
  have hs := he.stk
  have P := h50.pro
  have sc0 := sc_of_pro hs P
  obtain ⟨hmF, hnF⟩ := f8_ok hs
  have e1 := f8_nat hs
  have e2 := fr_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 58)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF.of_kept P.cf.kept, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := P.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by match_with using [SF] [hrsp8] []
  have f := w50_f
  simp only [Bool.and_eq_true, beq_iff_eq] at f
  obtain ⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := f
  walk_open hp w50 hwf h50.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hr1 : rspOf st1.data = F8 m := (reg_of hm1 g0).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem fun q => InRange (F8 m) 8 q := by
    refine (frR hm1 hwf g1 (r := 0) rfl (by decide)).mono fun q hq => ?_
    obtain ⟨p, hp, h1, h2⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp only at h1 h2
    rw [X86.Sym.inRange_iff (by unfold NoWrap at hnF; omega)]
    omega
  have hs' := ExecScalarsRead.stk_le hs (by decide : 1744 ≤ 1736 + cStk)
  have hkm : Kept m.dmem st1.data.dmem := P.cf.kept.trans hk1
  have hdf1 : st1.data.df = m.df := hm1.df.trans P.cf.df
  have hfm : SameOutside m.dmem st1.data.dmem (InRange (R 1744 m) 1744) := fun q hq => by
    have hq' : ¬InRange (F8 m) 8 q := fun h => hq (by
      unfold F8 at h
      unfold NoWrap at hnF
      rw [X86.Sym.inRange_iff (by unfold F8 at hnF; omega)] at h ⊢
      omega)
    refine (hf1 q hq').trans (P.same q fun h => hq ?_)
    have h : InRange (Fr m) 1736 q := h
    unfold F8 at e1
    rw [X86.Sym.inRange_iff (by unfold F8 at hnF; unfold NoWrap at hnF; omega)]
    rw [X86.Sym.inRange_iff (by omega)] at h
    omega
  have hdi : (reg st1.data .rdi).toNat = 8 := by rw [reg, reg_of hm1 g3]; rfl
  refine call_leaf hpc1 hlibc.mallocOk (mallocPre hs' hr1 hkm hdf1) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨h0, hF, -, hadd, -, hf2, hsv⟩ := afterMalloc hs' hr1 hkm hfm hq
  rw [hdi] at hF hadd hf2
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := hsv.1
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have kp : ∀ q ∈ [Reg64.r15, .rbx, .r14], reg st2.data q = reg st.data q := fun q hq => by
    rw [hcs q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> rfl)]
    exact hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp g6 q hq))
  have hwX : ∀ o, (24 ≤ o ∧ o < 48 ∨ 1688 ≤ o ∧ o < 1744) → ¬(InRange (F8 m) 8 (at' (Fr m) o) ∨
      InRange (reg st2.data .rax) 8 (at' (Fr m) o) ∨ InRange base size (at' (Fr m) o) ∨
      InRange (W 1744 m) stack (at' (Fr m) o)) := by
    intro o ho hx
    have e := fb_nat hs (o := o) (i := 0) (by omega)
    rw [BitVec.add_zero] at e
    have hb := fb_ok hs (o := o) (i := 0) (by omega)
    rw [BitVec.add_zero] at hb
    rcases hx with hx | hx | hx | hx
    · unfold NoWrap at hnF
      rw [X86.Sym.inRange_iff (by omega)] at hx
      omega
    · obtain ⟨-, hn, -, -⟩ := hF
      obtain ⟨hi, hq⟩ := inRange_eq hx
      have h1 := hn _ hi
      rw [hq] at h1
      rw [h1] at hb
      exact absurd hb.1 (by decide)
    · exact hb.2 hx
    · exact fr_notWm hs (by omega) hx
  have hX : ∀ q, (InRange (F8 m) 8 q ∨ InRange (reg st2.data .rax) 8 q ∨ InRange base size q ∨
      InRange (W 1744 m) stack q) → InRange (Wn m) nWn q ∨ InRange base size q ∨ m.dmem.get? q = none := by
    intro q hx
    rcases hx with hx | hx | hx | hx
    · refine .inl (f8_win hs ?_)
      unfold NoWrap at hnF
      rw [X86.Sym.inRange_iff (by omega)] at hx ⊢
      omega
    · obtain ⟨-, hn, -, -⟩ := hF
      obtain ⟨hi, hq⟩ := inRange_eq hx
      have h1 := hn _ hi
      rw [hq] at h1
      exact .inr (.inr h1)
    · exact .inr (.inl hx)
    · exact .inl (wm_win hs hx).1
  have hf : SameOutside st.data.dmem st2.data.dmem fun q => InRange (F8 m) 8 q ∨
      InRange (reg st2.data .rax) 8 q ∨ InRange base size q ∨ InRange (W 1744 m) stack q :=
    fun q hq => (hf2 q fun h => hq (.inr h)).trans (hf1 q fun h => hq (.inl h))
  have hl : E.load 0 48 8 = BitVec.ofNat 64 (nB m) := by
    rw [load_eq (r := 0) rfl (hmF.of_kept P.cf.kept) (by decide),
      show F8 m + BitVec.ofNat 64 48 = at' (Fr m) 40 from f8_at hs 40, P.w40]
    show _ = BitVec.ofNat 64 (word m.dmem (at' (progP m) 16)).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsm : nB m + 2 < 2 ^ 30 := hbp.prog.small
  have hmf : mfOf m < maxCells := he.mf
  have h12 : E.regs .r12 = BitVec.ofNat 64 (mfOf m) := P.r12
  refine ⟨hpc2, SC.chg sc0 hf hX hwX (P.cf.kept.trans (hk1.trans hk2)) (hsv.2.2.trans hm1.df)
    (hsp2.trans (by rw [hr1]; exact f8_add hs)) (own_one hF), ⟨(kp .r15 (by simp)).trans P.r15,
    (kp .rbx (by simp)).trans P.rbx, (kp .r14 (by simp)).trans P.r14⟩, h0, hadd.new, ?_, ?_⟩
  · rw [hcs .rbp rfl, reg, reg_of hm1 g4]
    rfl
  · rw [hcs .r12 rfl, reg, reg_of hm1 g5, r12_eval hl h12 (by omega) (by unfold maxCells at hmf; omega)]
    rfl

end

end X86.Pilot.ExecScalarsSetup
