module

public import X86.Pilot.AHxLimbKit
public import X86.Pilot.AHxInvKit

/-!
# `apply_hint`, arm 13: after `word_at`

`step480`: `w480`'s leaves: `word_at`'s box returned, the `Fault::OutOfMemory` tail (`oom`) past `MAX_CELLS`, the
`Ok` return at `len = 0` (refuted), or the first limb's `put` (`callPut`), back at `A502 1`.
-/

namespace X86.Pilot.AHxLimb

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.PushKit
open X86.Pilot.PBits (MemAt WinN putsF putsF_le putsF_succ winN_call memEff_trans cstk8 effOf putOk)

@[expose] public section

variable [AllocModel] [XHostV]

/-- `w480`'s conditions: `word_at`'s tag, `fp + base + len` past `MAX_CELLS`. -/
def tagS : SBool := .cmp .eq .W32 (.load 0 72 4) (.lit 1)
def oomS : SBool := .and (.not (.cmp .ult .W64 runS (.lit 268435456))) (.not (.cmp .eq .W64 runS (.lit 268435456)))

/-- The arm's return with its postcondition. -/
def Ret (m : MachineData) (s : MachineState) : Prop := s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data

theorem step480 {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) (hput : PutSpec) {m : MachineData}
    (hpre : ApplyHint.Pre m) (hb : BP m) {st : MachineState} (hA : A480 k m st) :
    Eventually (stepX) (fun s => Ret m s ∨ A502 k m s 1) st := by
  have hs := hpre.stk
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have hM := mem8 hb.mem
  have hBm : Mapped st.data.dmem (R 208 m) 216 := hBm0.of_kept hA.cf.kept
  have hBn' := hBn
  unfold NoWrap at hBn'
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 502)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S480 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, hA.r14.trans (eval_ptr rfl 72).symm, trivial⟩ trivial trivial trivial
  ok_split w480_ok with a0 sp0 pop0 ww0 rg0 sp1 ww1 rg1 di3 si3 dx3 cx3 sp3 r143 r153 bx3 bp3 r123 r133 ra3 m152
    ww3 rg3
  have hm72 : Mapped st.data.dmem (R 208 m + BitVec.ofNat 64 72) 8 :=
    (frame_part hBm hBn (Kept.refl _) (o := 72) (n := 8) (by decide) (by decide)).1
  have hl72 : (Sym.load 0 72 4).eval E = wordN st.data.dmem (R 208 m + BitVec.ofNat 64 72) 4 :=
    load_eqN (r := 0) rfl hBm (by decide)
  have htag : tagS.eval E = decide (2 ^ 28 ≤ c1 m) := by
    by_cases h : c1 m < 2 ^ 28
    · rw [tagS, tag_eval hm72 (v := 0) (by decide) (hA.ok h).1 hl72, decide_eq_false (by decide),
        decide_eq_false (Nat.not_le.mpr h)]
    · rw [tagS, tag_eval hm72 (v := 1) (by decide) (hA.err (Nat.le_of_not_lt h)).1 hl72, decide_eq_true rfl,
        decide_eq_true (Nat.le_of_not_lt h)]
  have hl80 : (Sym.load 0 80 8).eval E = word st.data.dmem (R 208 m + BitVec.ofNat 64 80) :=
    load_eq (r := 0) rfl hBm (by decide)
  have hl88 : (Sym.load 0 88 8).eval E = word st.data.dmem (R 208 m + BitVec.ofNat 64 88) :=
    load_eq (r := 0) rfl hBm (by decide)
  have hl32 : lenOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 12) (n' := 4) (by decide))
  have hb32 : (baseOf m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 8) (n' := 4) (by decide))
  have hf32 : fpOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hrun : runS.eval E = BitVec.ofNat 64 (runE m) := run_eval hA.rbx hA.r15 hA.r12 hl32 hb32 hf32
  have hoom : oomS.eval E = decide (2 ^ 28 < runE m) := oom_eval (E := E) (by unfold runE; omega) hrun
  have hk1 : ∀ {st1 : MachineState} {S : SState}, Match E S st1.data → Kept m.dmem st1.data.dmem :=
    fun hm1 => hA.cf.kept.trans (hm1.kept hwf)
  obtain ⟨hpops, hkeep⟩ := exit_regs hA.cf
  walk_open hp w480 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hge : 2 ^ 28 ≤ c1 m := by
      have h : tagS.eval E = true := hc1.1; rw [htag] at h; exact of_decide_eq_true h
    obtain ⟨-, hbox⟩ := hA.err hge
    have hfw : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hax : reg st1.data .rax = word st.data.dmem (R 208 m + BitVec.ofNat 64 80) := (hm1.regs .rax _ a0).trans hl80
    exact .done _ (.inl ⟨exit_ret (r := 0) rfl hBm (o := 208) (by decide)
        (hA.cf.word_at (by simp [ApplyHint.ws])) hpc1,
      exit_rsp hm1 rfl sp0 (k := 216) (by rw [← r_add 208 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun _ => by rw [hax]; exact BoxW.toN hb.mem (hbox.keep hfw (hm1.kept hwf)),
      fun h => absurd h (Nat.not_lt.mpr hge), fun h => absurd h (Nat.not_lt.mpr hge),
      exit_saved hm1 rfl hBm pop0 hpops hkeep, hm1.df.trans hA.cf.df⟩)
  · have hlt1 : c1 m < 2 ^ 28 := by
      have h : tagS.eval E = false := hc1.2.1; rw [htag] at h; exact Nat.lt_of_not_le (of_decide_eq_false h)
    have hgt : 2 ^ 28 < runE m := by
      have h : oomS.eval E = true := hc1.1; rw [hoom] at h; exact of_decide_eq_true h
    have hfw : SameOutside st.data.dmem st1.data.dmem (Win m) :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        cases hb'
        dsimp only at h1 h2
        exact frW hb.mem (by omega) (by omega)
    have hcf1 : CallFrame m (R 208 m) (ApplyHint.ws m) st1.data :=
      hA.cf.walk hm1 hwf ww1 (r := 0) (sz := 216) rfl rfl fun q hq hne => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        exact absurd rfl hne
    have hsp1 : rspOf st1.data = R 208 m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8)
    have hf1 : SameOutside m.dmem st1.data.dmem (Win m) :=
      ((hA.ok hlt1).2.2.2.trans hfw).mono fun q h => h.elim id id
    exact (oom hp hfault hs hpc1 hsp1 hcf1).mono fun st' ⟨hpc', hsp', ho⟩ => .inl ⟨hpc', hsp',
      fun h => absurd hlt1 (Nat.not_lt.mpr h), fun _ _ => BoxW.toN hb.mem (oomW hM (hk1 hm1) hf1 ho),
      fun _ h => absurd hgt (Nat.not_lt.mpr h), ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2⟩
  · exfalso
    have hc : CmpOp.apply .eq .W64 (lenW m) (BitVec.ofNat 64 0) = true := by rw [← hA.rbx]; exact hc1.1
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at hc
    have hj := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat] at hj
    have := hb.len1
    unfold lenOf at this
    omega
  have hlt1 : c1 m < 2 ^ 28 := by
    have h : tagS.eval E = false := hc1.2.2.1; rw [htag] at h; exact Nat.lt_of_not_le (of_decide_eq_false h)
  have hle : runE m ≤ 2 ^ 28 := by
    have h : oomS.eval E = false := hc1.2.1; rw [hoom] at h; exact Nat.le_of_not_lt (of_decide_eq_false h)
  obtain ⟨-, h80, h88, hfo⟩ := hA.ok hlt1
  have hcB : cB m < 2 ^ 32 := by have := hb.len1; unfold runE at hle; unfold cB; omega
  have hcS : cS.eval E = BitVec.ofNat 64 (cB m) := cS_eval hA.r12 hA.r15 hcB
  have hfw : SameOutside st.data.dmem st1.data.dmem (WinN N m) :=
    (hm1.sameOutside_within hwf ww3).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> cases hb' <;> dsimp only at h1 h2 <;> exact frN hb.mem (by omega) (by omega)
  have hcf1 : CallFrame m (R 208 m) (ApplyHint.ws m) st1.data :=
    hA.cf.walk hm1 hwf ww3 (r := 0) (sz := 216) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact absurd rfl hne
  have he1 : MemEff m.dmem st1.data.dmem (MOf m) (WinN N m) (memOf m.dmem (MOf m)) :=
    hb.mem.walk hb.mem.refl ((hfo.trans hfw).mono fun q h => h.elim (win_n hb.mem) id) (fun _ h => h)
      (hk1 hm1)
  have h152 : word st1.data.dmem (R 208 m + BitVec.ofNat 64 152) = (vE m).2 := by
    rw [hm1.word hwf (r := 0) (sz := 216) (by rw [rg3]; rfl) rfl (by decide), m152, hl88, h88]
  have hl0 : limb m 0 = (vE m).1 := by unfold limb; simp
  refine (callPut (j := 0) hput hb hpc1 ((hm1.regs .rsp _ sp3).trans (ptr0 rfl))
    ((hm1.regs .rdi _ di3).trans hA.rbp)
    ((hm1.regs .rsi _ si3).trans (add_lit_eval hcS (by omega)))
    ((hm1.regs .rdx _ dx3).trans ((hl80.trans h80).trans hl0.symm))
    ((hm1.regs .rcx _ cx3).trans rfl) ((hm1.regs .r14 _ r143).trans rfl) ((hm1.regs .rbx _ bx3).trans hA.rbx)
    ((hm1.regs .r15 _ r153).trans hcS) ((hm1.regs .rbp _ bp3).trans hA.rbp) hcf1.words h152
    (hm1.df.trans hA.cf.df) hb.len1 hlt1 hle ⟨_, rfl, he1⟩).mono fun _ h => .inr h

end

end X86.Pilot.AHxLimb
