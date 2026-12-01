module

public import X86.Pilot.AHxDgGP

/-!
# `apply_hint`, arm 11: the loop

`step125`: the loop's head (`w125`): the return after `ndigits` digits, or `g_pow(digit)` and `callGPd`. `loop`: from
the head at `j`, the return (`LRetd`).
-/

namespace X86.Pilot.AHxDg

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N fr_win fr_map exit_regsW)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.ExecScalarsDerefA (gpL)

@[expose] public section

theorem ult1 {x : Nat} (hx : x < 2 ^ 32) :
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1) = decide (x = 0) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  omega

theorem sub1_32 {x : Nat} (hx : x < 2 ^ 32) (h1 : 1 ≤ x) :
    BinOp.apply .sub .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

variable [AllocModel] [XHostV]

/-- `LKd` through writes in the return slot. -/
theorem LKd.keep8 {m : MachineData} (hb : BP m) {e : DataMem} {lo hi : BitVec 64} {sv K i : Nat}
    (hL : LCd m e lo hi sv K) {d d' : MachineData} (hK : LKd m e lo hi sv K i d)
    (hf : SameOutside d.dmem d'.dmem (InRange (R 208 m) 8)) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) :
    LKd m e lo hi sv K i d' := by
  obtain ⟨mw, hmw, he⟩ := hK.eff
  obtain ⟨g1, g2, g3, g4⟩ := AHxLimb.geo hb.mem
  have hNc : N = 4296 := rfl
  have hkb : ∀ t, 8 ≤ t → t < 216 → d'.dmem.get? (R 208 m + BitVec.ofNat 64 t) =
      d.dmem.get? (R 208 m + BitVec.ofNat 64 t) := fun t h1 h2 => hf _ fun h => by
    rw [X86.Sym.inRange_iff (by omega_only [g1, g2, g3, g4, hNc]), toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4,
      h2, hNc])] at h
    omega
  have hwk : ∀ t, 8 ≤ t → t + 8 ≤ 216 → word d'.dmem (R 208 m + BitVec.ofNat 64 t) =
      word d.dmem (R 208 m + BitVec.ofNat 64 t) := fun t h1 h2 => word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hkb _ (by omega) (by omega)
  refine ⟨(hwk 16 (by decide) (by decide)).trans hK.w16, (hwk 24 (by decide) (by decide)).trans hK.w24,
    (wordN_congr fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hkb _ (by omega) (by omega)).trans
      hK.w56, fun p hp => ?_, hdf.trans hK.df, hK.le, ⟨mw, hmw, hL.mem.walk he hf (fun q h => by
        obtain ⟨hk', he'⟩ := inRange_eq h
        rw [← he']
        exact fr_win hb.mem (by omega)) hk⟩⟩
  have hp1 : 160 ≤ p.1 ∧ p.1 ≤ 208 := by
    simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact (hwk _ (by omega) (by omega)).trans (hK.ws p hp)

theorem step125 {k : Nat} (hp : Placed code k) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hput : PutSpec) {m : MachineData} (hb : BP m) {e : DataMem} {lo hi : BitVec 64} {sv K j : Nat}
    (hL : LCd m e lo hi sv K) {st : MachineState} (hI : I125 k m e lo hi sv K st j) :
    Eventually (stepX) (fun s => LRetd m e lo hi sv K s ∨ I125 k m e lo hi sv K s (j + 1)) st := by
  have hK := hI.lk
  obtain ⟨mw, hmw, he⟩ := hK.eff
  have mF : Mapped st.data.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 := fr_map (m := withMem m e) hL.mem he.kept
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 138)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨mF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hI.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w125_ok with ax0 sp0 pop0 ww0 rg0 di1 bx1 sp1 bp1 r121 r131 r141 r151 ra1 ww1 rg1
  have hnd : ndOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 12) (n' := 4) (by decide))
  have hle := hK.le
  have hcd : (SBool.cmp .ult .W32 (.reg .rbx) (.lit 1)).eval E = decide (ndOf m - j = 0) := by
    show CmpOp.apply .ult .W32 (reg st.data .rbx) (BitVec.ofNat 64 1) = _
    rw [hI.rbx, ult1 (by omega)]
  walk_open hp w125 hwf hI.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the return
    have h0 : ndOf m - j = 0 := by
      have h : (SBool.cmp .ult .W32 (.reg .rbx) (.lit 1)).eval E = true := hc1.1
      rw [hcd] at h
      simpa using h
    have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    obtain ⟨hpops, hkeep⟩ := exit_regsW hK.ws
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl mF.1 (o := 208) (by decide)
        (hK.ws (208, word m.dmem (rspOf m)) (by simp [ApplyHint.ws])) hpc1,
      exit_rsp hm1 rfl sp0 (k := 216) (by rw [← r_add 208 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun mw' h => ?_, ⟨exit_saved hm1 rfl mF.1 pop0 hpops hkeep, hm1.df.trans hK.df⟩⟩)
    have hj : j = ndOf m := by omega
    unfold runD at h
    rw [show ndOf m = j from hj.symm, show putsF (fD lo hi (mkB (dbW m)) sv (dbOf m) K) _ j = _ from hmw] at h
    cases h
    exact ⟨(hm1.regs .rax _ ax0).trans hI.r15, hL.mem.walk he hf (fun _ h => h.elim) (hm1.kept hwf)⟩
  -- a digit
  have hlt : j < ndOf m := by
    have h : (SBool.cmp .ult .W32 (.reg .rbx) (.lit 1)).eval E = false := hc1.1
    rw [hcd] at h
    have : ndOf m - j ≠ 0 := by simpa using h
    omega
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 8) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      cases hb'
      dsimp only at h1 h2
      rw [X86.Sym.inRange_iff (by have := mF.2; unfold NoWrap at this; omega)]
      omega
  refine (callGPd hp hgp hput hb hL hpc1 ((hm1.regs .rsp _ sp1).trans (ptr0 rfl))
    ((hm1.regs .rdi _ di1).trans (dig_eval hI.r12 hI.r13 hI.r14 hI.r15
      ((load_eq (r := 0) rfl mF.1 (by decide)).trans hK.w16)))
    ((hm1.regs .rbp _ bp1).trans hI.rbp) ((hm1.regs .rbx _ bx1).trans ?_)
    ((hm1.regs .r12 _ r121).trans hI.r12) ((hm1.regs .r13 _ r131).trans hI.r13)
    ((hm1.regs .r14 _ r141).trans hI.r14) ((hm1.regs .r15 _ r151).trans hI.r15)
    (hK.keep8 hb hL hf (hm1.kept hwf) hm1.df) hlt).mono fun _ h => .inr h
  show BinOp.apply .sub .W32 (reg st.data .rbx) (BitVec.ofNat 64 1) = _
  rw [hI.rbx, sub1_32 (by omega) (by omega)]
  congr 1

/-- **The loop**: from the head at digit `j`, the return. -/
theorem loop {k : Nat} (hp : Placed code k) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hput : PutSpec) {m : MachineData} (hb : BP m) {e : DataMem} {lo hi : BitVec 64} {sv K : Nat}
    (hL : LCd m e lo hi sv K) :
    ∀ {μ : Nat} {st : MachineState}, (∃ j, μ = ndOf m - j ∧ I125 k m e lo hi sv K st j) →
      Eventually (stepX) (LRetd m e lo hi sv K) st :=
  Sym.loop (fun μ st => ∃ j, μ = ndOf m - j ∧ I125 k m e lo hi sv K st j) fun μ st ⟨j, hμ, hI⟩ =>
    (step125 hp hgp hput hb hL hI).mono fun s h => h.elim .inl fun h' =>
      .inr ⟨ndOf m - (j + 1), by have := h'.lk.le; omega, j + 1, rfl, h'⟩

end

end X86.Pilot.AHxDg
