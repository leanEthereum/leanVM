module

public import X86.Pilot.AHxWeGP

/-!
# `apply_hint`, arm 12: the loops

`step240`: a bit of the window (`w240`), back at 240 or, after the window's last bit, `callGP`. `inner`: the window's
loop to the outer head at `i + 1`. `step232`: the outer head (`w232`): the return at `i = count`, the window's loop, or
for `width = 0` `callGP` directly. `loop`: from the outer head, the return (`LRet`).
-/

namespace X86.Pilot.AHxWe

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N fr_win fr_map exit_regsW)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.ExecScalarsDerefA (gpL)

@[expose] public section

theorem eqW32 {x y : BitVec 64} {a b : Nat} (hx : x.toNat % 2 ^ 32 = a) (hy : y.toNat % 2 ^ 32 = b) :
    CmpOp.apply .eq .W32 x y = decide (a = b) := by
  unfold CmpOp.apply
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [low, BitVec.toNat_setWidth, Width.bits]
  omega

theorem and32 (x : BitVec 64) : (BinOp.apply .and .W32 x x).toNat % 2 ^ 32 = x.toNat % 2 ^ 32 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.and_self, BitVec.toNat_setWidth]
  omega

theorem add1_32 {j : Nat} (hj : j + 1 < 2 ^ 32) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem cell32 (C i : Nat) :
    UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 C) (BitVec.ofNat 64 i)) =
      BitVec.ofNat 64 ((C + i) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

variable [AllocModel] [XHostV]

/-- `LK` through writes in the return slot. -/
theorem LK.keep8 {m : MachineData} (hb : BP m) {e : DataMem} {C i : Nat} (hL : LC m e C) {d d' : MachineData}
    (hK : LK m e C i d) (hf : SameOutside d.dmem d'.dmem (InRange (R 208 m) 8)) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) : LK m e C i d' := by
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

/-- `LK` through a walk with no write. -/
theorem LK.keep0 {m : MachineData} (hb : BP m) {e : DataMem} {C i : Nat} (hL : LC m e C) {d d' : MachineData}
    (hK : LK m e C i d) (hf : SameOutside d.dmem d'.dmem (fun _ => False)) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) : LK m e C i d' :=
  hK.keep8 hb hL (hf.mono fun _ h => h.elim) hk hdf

theorem step240 {k : Nat} (hp : Placed code k) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hput : PutSpec) {m : MachineData} (hb : BP m) {e : DataMem} {C i j : Nat} (hL : LC m e C)
    {st : MachineState} (hI : I240 k m e C st i j) :
    Eventually (stepX) (fun s => I240 k m e C s i (j + 1) ∨ I232 k m e C s (i + 1)) st := by
  have hK := hI.lk
  obtain ⟨mw, hmw, he⟩ := hK.eff
  have mF : Mapped st.data.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 := fr_map (m := withMem m e) hL.mem he.kept
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 259)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨mF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hI.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w240_ok with ax0 di0 sp0 bx0 r80 r120 r130 r140 r150 bp0 ww0 rg0 di1 sp1 bp1 r151 bx1 r121 r131 r141 ra1
    ww1 rg1
  have hwd : wdOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 16) (n' := 4) (by decide))
  have hcn : cnOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 20) (n' := 4) (by decide))
  have hj1 : j + 1 < 2 ^ 32 := by have := hI.jlt; omega
  have hwin : winS.eval E = winM (vE m).1 (vE m).2 (sI m i) (j + 1) :=
    win_eval hI.rbx hI.rax hI.rdi hI.r14 hI.r13
  have hcond : CmpOp.apply .eq .W32 (E.regs .r12) (BinOp.apply .add .W32 (E.regs .rax) (BitVec.ofNat 64 1)) =
      decide (wdOf m = j + 1) := by
    show CmpOp.apply .eq .W32 (reg st.data .r12) (BinOp.apply .add .W32 (reg st.data .rax) (BitVec.ofNat 64 1)) = _
    rw [hI.r12, hI.rax, add1_32 hj1]
    exact eqW32 (Nat.mod_eq_of_lt hwd) (by rw [BitVec.toNat_ofNat]; omega)
  walk_open hp w240 hwf hI.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hne : wdOf m ≠ j + 1 := by
      have h : (!CmpOp.apply .eq .W32 (E.regs .r12) (BinOp.apply .add .W32 (E.regs .rax) (BitVec.ofNat 64 1))) =
        true := hc1.1
      rw [hcond] at h
      simpa using h
    have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    refine .done _ (.inl ⟨hpc1, (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 8), ?_, (hm1.regs .rdi _ di0).trans hwin,
      (hm1.regs .r8 _ r80).trans hI.r8, (hm1.regs .r15 _ r150).trans hI.r15, (hm1.regs .rbx _ bx0).trans hI.rbx,
      (hm1.regs .r12 _ r120).trans hI.r12, (hm1.regs .r13 _ r130).trans hI.r13, (hm1.regs .r14 _ r140).trans hI.r14,
      by have := hI.jlt; omega, hI.ilt, hK.keep0 hb hL hf (hm1.kept hwf) hm1.df⟩)
    exact (hm1.regs .rax _ ax0).trans (by
      show BinOp.apply .add .W32 (reg st.data .rax) (BitVec.ofNat 64 1) = _
      rw [hI.rax, add1_32 hj1])
  have heq : wdOf m = j + 1 := by
    have h : (!CmpOp.apply .eq .W32 (E.regs .r12) (BinOp.apply .add .W32 (E.regs .rax) (BitVec.ofNat 64 1))) =
      false := hc1.1
    rw [hcond] at h
    simpa using h
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 8) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      cases hb'
      dsimp only at h1 h2
      rw [X86.Sym.inRange_iff (by have := mF.2; unfold NoWrap at this; omega)]
      omega
  have hi1 : i + 1 < 2 ^ 32 := by have := hI.ilt; omega
  refine (callGP hp hgp hput hb hL hpc1 ((hm1.regs .rsp _ sp1).trans (ptr0 rfl))
    ((hm1.regs .rdi _ di1).trans (hwin.trans (by rw [heq]))) ((hm1.regs .rbp _ bp1).trans ?_)
    ((hm1.regs .r15 _ r151).trans ?_) ((hm1.regs .rbx _ bx1).trans hI.rbx) ((hm1.regs .r12 _ r121).trans hI.r12)
    ((hm1.regs .r13 _ r131).trans hI.r13) ((hm1.regs .r14 _ r141).trans hI.r14)
    (hK.keep8 hb hL hf (hm1.kept hwf) hm1.df) hI.ilt).mono fun _ h => .inr h
  · show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (reg st.data .r8) (reg st.data .r15)) = _
    rw [hI.r8, hI.r15]
    exact cell32 C i
  · show BinOp.apply .add .W32 (reg st.data .r15) (BitVec.ofNat 64 1) = _
    rw [hI.r15, add1_32 hi1]

/-- **The window's loop**: from bit `j` of window `i`, the outer head at `i + 1`. -/
theorem inner {k : Nat} (hp : Placed code k) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hput : PutSpec) {m : MachineData} (hb : BP m) {e : DataMem} {C i : Nat} (hL : LC m e C) :
    ∀ {ν : Nat} {st : MachineState}, (∃ j, ν = wdOf m - j ∧ I240 k m e C st i j) →
      Eventually (stepX) (fun s => I232 k m e C s (i + 1)) st :=
  Sym.loop (fun ν st => ∃ j, ν = wdOf m - j ∧ I240 k m e C st i j) fun ν st ⟨j, hν, hI⟩ =>
    (step240 hp hgp hput hb hL hI).mono fun s h => h.elim
      (fun h' => .inr ⟨wdOf m - (j + 1), by have := hI.jlt; have := h'.jlt; omega, j + 1, rfl, h'⟩) .inl

theorem step232 {k : Nat} (hp : Placed code k) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hput : PutSpec) {m : MachineData} (hb : BP m) {e : DataMem} {C i : Nat} (hL : LC m e C)
    {st : MachineState} (hI : I232 k m e C st i) :
    Eventually (stepX) (fun s => LRet m e C s ∨ I240 k m e C s i 0 ∨ I232 k m e C s (i + 1)) st := by
  have hK := hI.lk
  obtain ⟨mw, hmw, he⟩ := hK.eff
  have mF : Mapped st.data.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 := fr_map (m := withMem m e) hL.mem he.kept
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 259)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨mF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hI.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w232_ok with ax0 sp0 pop0 ww0 rg0 di1 sp1 bp1 r151 bx1 r121 r131 r141 ra1 ww1 rg1 ax2 di2 sp2 r82 bx2 r122
    r132 r142 r152 bp2 ww2 rg2
  have hwd : wdOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 16) (n' := 4) (by decide))
  have hcn : cnOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 20) (n' := 4) (by decide))
  have hle := hK.le
  have hcI : CmpOp.apply .eq .W32 (E.regs .r15) (E.load 0 56 4) = decide (i = cnOf m) := by
    show CmpOp.apply .eq .W32 (reg st.data .r15) _ = _
    rw [hI.r15, load_eqN (r := 0) rfl mF.1 (by decide), hK.w56]
    exact eqW32 (by rw [BitVec.toNat_ofNat]; omega) (Nat.mod_eq_of_lt hcn)
  have hcW : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (E.regs .r12) (E.regs .r12)) (BitVec.ofNat 64 0) =
      decide (wdOf m = 0) := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st.data .r12) (reg st.data .r12)) _ = _
    rw [hI.r12]
    exact eqW32 ((and32 _).trans (Nat.mod_eq_of_lt hwd)) (by rw [BitVec.toNat_ofNat])
  have ev : ∀ {c : SBool} {b : Bool} {P : Prop} [Decidable P], c.eval E = b → c.eval E = decide P →
      (b = true → P) ∧ (b = false → ¬P) := fun h1 h2 => by
    rw [h1] at h2
    exact ⟨fun hb => of_decide_eq_true (hb ▸ h2.symm), fun hb => of_decide_eq_false (hb ▸ h2.symm)⟩
  walk_open hp w232 hwf hI.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the return at `i = count`
    have hic : i = cnOf m := (ev hc1.1 hcI).1 rfl
    have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    obtain ⟨hpops, hkeep⟩ := exit_regsW hK.ws
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl mF.1 (o := 208) (by decide)
        (hK.ws (208, word m.dmem (rspOf m)) (by simp [ApplyHint.ws])) hpc1,
      exit_rsp hm1 rfl sp0 (k := 216) (by rw [← r_add 208 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun mw' h => ?_, ⟨exit_saved hm1 rfl mF.1 pop0 hpops hkeep, hm1.df.trans hK.df⟩⟩)
    rw [← hic, hmw] at h
    cases h
    exact ⟨(hm1.regs .rax _ ax0).trans rfl, hL.mem.walk he hf (fun _ h => h.elim) (hm1.kept hwf)⟩
  · -- `width = 0`: `g_pow(0)`
    have hw0 : wdOf m = 0 := (ev hc1.1 hcW).1 rfl
    have hic : i ≠ cnOf m := (ev hc1.2.1 hcI).2 rfl
    have hf : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 8) :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        cases hb'
        dsimp only at h1 h2
        rw [X86.Sym.inRange_iff (by have := mF.2; unfold NoWrap at this; omega)]
        omega
    have hi1 : i + 1 < 2 ^ 32 := by omega
    refine (callGP hp hgp hput hb hL hpc1 ((hm1.regs .rsp _ sp1).trans (ptr0 rfl))
      ((hm1.regs .rdi _ di1).trans (by rw [hw0]; rfl)) ((hm1.regs .rbp _ bp1).trans ?_)
      ((hm1.regs .r15 _ r151).trans ?_) ((hm1.regs .rbx _ bx1).trans hI.rbx) ((hm1.regs .r12 _ r121).trans hI.r12)
      ((hm1.regs .r13 _ r131).trans hI.r13) ((hm1.regs .r14 _ r141).trans hI.r14)
      (hK.keep8 hb hL hf (hm1.kept hwf) hm1.df) (by omega)).mono fun _ h => .inr (.inr h)
    · show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (E.load 0 16 8) (reg st.data .r15)) = _
      rw [load_eq (r := 0) rfl mF.1 (by decide), hK.w16, hI.r15]
      exact cell32 C i
    · show BinOp.apply .add .W32 (reg st.data .r15) (BitVec.ofNat 64 1) = _
      rw [hI.r15, add1_32 hi1]
  · -- the window's loop
    have hw0 : wdOf m ≠ 0 := (ev hc1.1 hcW).2 rfl
    have hic : i ≠ cnOf m := (ev hc1.2.1 hcI).2 rfl
    have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww2).mono fun q ⟨p, hp, _⟩ => by simp at hp
    exact .done _ (.inr (.inl ⟨hpc1, (hm1.regs .rsp _ sp2).trans (eval_ptr rfl 8), (hm1.regs .rax _ ax2).trans rfl,
      (hm1.regs .rdi _ di2).trans rfl, (hm1.regs .r8 _ r82).trans ((load_eq (r := 0) rfl mF.1 (by decide)).trans
        hK.w16), (hm1.regs .r15 _ r152).trans hI.r15, (hm1.regs .rbx _ bx2).trans hI.rbx,
      (hm1.regs .r12 _ r122).trans hI.r12, (hm1.regs .r13 _ r132).trans hI.r13, (hm1.regs .r14 _ r142).trans hI.r14,
      Nat.pos_of_ne_zero hw0, by omega, hK.keep0 hb hL hf (hm1.kept hwf) hm1.df⟩))

/-- **The loop**: from the outer head at `i`, the return. -/
theorem loop {k : Nat} (hp : Placed code k) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hput : PutSpec) {m : MachineData} (hb : BP m) {e : DataMem} {C : Nat} (hL : LC m e C) :
    ∀ {μ : Nat} {st : MachineState}, (∃ i, μ = cnOf m - i ∧ I232 k m e C st i) →
      Eventually (stepX) (LRet m e C) st :=
  Sym.loop (fun μ st => ∃ i, μ = cnOf m - i ∧ I232 k m e C st i) fun μ st ⟨i, hμ, hI⟩ =>
    (step232 hp hgp hput hb hL hI).bind fun s h => by
      rcases h with h | h | h
      · exact .done _ (.inl h)
      · exact (inner hp hgp hput hb hL ⟨0, rfl, h⟩).mono fun s' h' =>
          .inr ⟨cnOf m - (i + 1), by have := h.ilt; omega, i + 1, rfl, h'⟩
      · exact .done _ (.inr ⟨cnOf m - (i + 1), by have := h.lk.le; omega, i + 1, rfl, h⟩)

end

end X86.Pilot.AHxWe
