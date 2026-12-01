module

public import X86.Pilot.AHxBdTail
public import X86.Pilot.AHxBhTail2
public import X86.Pilot.AHxInvKit

/-!
# `cpu::execute::apply_hint`, arm 9 (`BitDecompose`)

`stepW` (`word_at`), `step287` (`w287`: `word_at`'s box returned, or `.L_50` with the word, `nbits`, `bits`' tag and
offset set, `H564`), then the shared `tail` (`bits_base` on the stack destination, `put_bits`) or, for the heap,
`AHxBh.tailH1` and `AHxBh.tailH2`. `body`: the arm's `BodyOk`, given its callees' contracts.
-/

namespace X86.Pilot.AHxBd

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N BoxN BoxW.toN win_n mem8)

@[expose] public section

variable [AllocModel] [XHostV]

theorem step287 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : ApplyHint.Pre m) (hb : BP m)
    {st : MachineState} (hA : A287 k m st) :
    Eventually (stepX) (fun s => Ret m s ∨ (c1 m < 2 ^ 28 ∧
      H564 k m m (vE m).1 (vE m).2 (nbW m) (offW m) (tagW m) s ∧
      reg s.data .rsi = word m.dmem (MOf m + BitVec.ofNat 64 8) ∧
      reg s.data .rdx = word m.dmem (MOf m + BitVec.ofNat 64 16) ∧ reg s.data .rcx = reg m .rcx)) st := by
  have hs := hpre.stk
  have hra : rspOf m = rspOf m := rfl
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hb.mem hra
  have hF := fr240 hb.mem hra hA.cf.kept
  have hFn := hF.2
  unfold NoWrap at hFn
  let E := Env.ofMachine st.data [(R 240 m, 248)] (fun _ => 0) (Host.addrOf (k + 564)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S287 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨(hA.rsp.trans (r32 m 8).symm).trans (eval_ptr rfl 40).symm,
      (hA.r15.trans (r32 m 72).symm).trans (eval_ptr rfl 104).symm, trivial⟩ trivial trivial trivial
  ok_split w287_ok with a0 sp0 pop0 ww0 rg0 cx1 dx1 si1 di1 sp1 r81 r91 r151 bx1 bp1 r121 r131 r141 m64 m72 m56 m88
    ww1 rg1
  have hl : ∀ o, o + 8 ≤ 216 → (Sym.load 0 (o + 32) 8).eval E = word st.data.dmem (R 208 m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 0) rfl hF.1 (by omega)).trans (by rw [r32])
  have hl104 : (Sym.load 0 104 4).eval E = wordN st.data.dmem (R 208 m + BitVec.ofNat 64 72) 4 :=
    (load_eqN (r := 0) rfl hF.1 (by decide)).trans (by rw [show (104 : Nat) = 72 + 32 from rfl, r32])
  have hm72 : Mapped st.data.dmem (R 208 m + BitVec.ofNat 64 72) 8 := by
    have h := (frame_part hF.1 hF.2 (Kept.refl _) (o := 104) (n := 8) (by decide) (by decide)).1
    rwa [show (104 : Nat) = 72 + 32 from rfl, r32] at h
  have hcf32 := cf32 hA.cf
  obtain ⟨hpops, hkeep⟩ := exit32 hcf32.words
  walk_open hp w287 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hge : 2 ^ 28 ≤ c1 m := by
      refine Nat.le_of_not_lt fun hlt => ?_
      have t0 := GrowAmortized.wordN4 hm72 (v := 0) (by decide) (hA.ok hlt).1
      exact absurd ((tag0 (hl104.trans t0)).symm.trans hc1.1) (by decide)
    obtain ⟨-, hbox⟩ := hA.err hge
    have hfw : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hax : reg st1.data .rax = word st.data.dmem (R 208 m + BitVec.ofNat 64 80) :=
      (hm1.regs .rax _ a0).trans (hl 80 (by decide))
    exact .done _ (.inl ⟨exit_ret (r := 0) rfl hF.1 (o := 240) (by decide) (hcf32.word_at (by simp [ws32])) hpc1,
      exit_rsp hm1 rfl sp0 (k := 248) (by rw [← r_add 240 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ⟨fun _ => by rw [hax]; exact BoxW.toN hb.mem (AHxInv.BoxW.keep hbox hfw (hm1.kept hwf)),
        fun _ h => absurd h (Nat.not_lt.mpr hge), fun _ h => absurd h (Nat.not_lt.mpr hge),
        fun _ h => absurd h (Nat.not_lt.mpr hge), exit_saved hm1 rfl hF.1 pop0 hpops hkeep,
        hm1.df.trans hA.cf.df⟩⟩)
  have hlt : c1 m < 2 ^ 28 := by
    refine Nat.lt_of_not_le fun hge => ?_
    have t1 := GrowAmortized.wordN4 hm72 (v := 1) (by decide) (hA.err hge).1
    exact absurd ((tag1 (hl104.trans t1)).symm.trans hc1.1) (by decide)
  obtain ⟨-, h80, h88, hfo⟩ := hA.ok hlt
  have hfw : SameOutside st.data.dmem st1.data.dmem (WinN N m) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      unfold WinN
      rw [X86.Sym.inRange_iff g4, g2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> cases hb' <;> dsimp only at h1 h2 <;> omega_only [h1, h2, g1, g3, hc]
  have hw1 : ∀ o, o + 8 ≤ 248 → word st1.data.dmem (R 240 m + BitVec.ofNat 64 o) =
      (loadSym w287.S1.mem 0 o 8).eval E := fun o ho =>
    hm1.word hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl ho
  have hfp : (Sym.un .trunc .W32 (.reg .r14)).eval E = BitVec.ofNat 64 (fpOf m) := by
    have h14 : E.regs .r14 = UnOp.apply .trunc .W32 (reg m .rsi) := hA.r14
    simp only [Sym.eval, h14, Store.trunc32]
    congr 1
    rw [BitVec.toNat_ofNat]
    unfold fpOf
    omega
  have hst1 : st1.pc = Host.addrOf (k + 564) := hpc1
  refine .done _ (.inr ⟨hlt, ⟨hst1, (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24),
    (hm1.regs .rdi _ di1).trans (eval_ptr rfl 104), (hm1.regs .r15 _ r151).trans (eval_ptr rfl 104),
    (hm1.regs .r8 _ r81).trans hfp,
    (hm1.regs .r9 _ r91).trans ((load_eqN (r := 0) rfl hF.1 (by decide)).trans
      (by rw [show (48 : Nat) = 16 + 32 from rfl, r32]; exact hA.w16)),
    (hm1.regs .rbp _ bp1).trans hA.rbp,
    (hw1 56 (by decide)).trans (by rw [m56]; exact (hl 24 (by decide)).trans hA.w24),
    (hw1 64 (by decide)).trans (by rw [m64]; exact (hl 88 (by decide)).trans h88),
    (hw1 72 (by decide)).trans (by rw [m72]; exact (hl 80 (by decide)).trans h80),
    (hw1 88 (by decide)).trans (by rw [m88]; exact (hl 56 (by decide)).trans hA.w56),
    hcf32.walk hm1 hwf ww1 (r := 0) (sz := 248) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact absurd rfl hne,
    hb.mem, rfl, (hfo.trans hfw).mono fun q h => h.elim (win_n hb.mem) id, hA.cf.kept.trans (hm1.kept hwf),
    hs.df⟩, (hm1.regs .rsi _ si1).trans hA.r13, (hm1.regs .rdx _ dx1).trans hA.r12,
    (hm1.regs .rcx _ cx1).trans hA.rbx⟩)

/-- **Arm 9**: `BitDecompose` puts the bits of the cell's word into `nbits` cells from its base. -/
theorem body {k : Nat} (hp : Placed code k) (hwa : Spec (Labels.label KWordAt.waL) WordAt.Pre WordAt.Post)
    (hbb : Spec (Labels.label bbL) BitsBase.Pre BitsBase.Post) (hpb : Spec (Labels.label pbL) PBits.Pre PBits.Post) :
    BodyOk k 9 BP Q := fun m hpre hb _ ha => (stepW hp hwa hpre hb ha).bind fun _ hA =>
  (step287 hp hpre hb hA).bind fun _ h => h.elim (fun h => .done _ h) fun ⟨hlt, hH, hsi, hdx, hcx⟩ => by
    have hnb : (nbW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 8) (n' := 4) (by decide))
    have hoff : (offW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 16) (n' := 4) (by decide))
    have htg : (tagW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 12) (n' := 4) (by decide))
    by_cases ht : (tagW m).toNat = 1
    · have hP := hb.heap ht hlt
      refine ((AHxBh.tailH1 hp hbb hH (by rw [Nat.mod_eq_of_lt htg]; exact ht) hnb hoff rfl hsi hdx hcx hP.lp
        hP.sep).bind fun _ h1 => AHxBh.tailH2 hp hpb h1 rfl hH.df0 hnb rfl fun K hK => hP.fit K hK).mono
        fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun h => absurd hlt (Nat.not_lt.mpr h), fun h => absurd ht h,
          fun h => absurd ht h, fun _ _ => h3, h4⟩
    · refine (tail hp hbb hpb hH (by rw [Nat.mod_eq_of_lt htg]; exact ht) hnb hoff
        (fun hle => hb.fit ht hlt hle)).mono fun s ⟨h1, h2, h3, h4, h5⟩ =>
          ⟨h1, h2, fun h => absurd hlt (Nat.not_lt.mpr h), fun _ _ => h3, fun _ _ => h4, fun h => absurd h ht, h5⟩

end

end X86.Pilot.AHxBd
