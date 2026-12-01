module

public import X86.Pilot.AHxBeKit
public import X86.Pilot.AHxBhTail2
public import X86.Pilot.AHxInvKit

/-!
# `cpu::execute::apply_hint`, arm 10 (`BitDecomposeExp`)

`stepD` (`dlog_at`), `step548` (`w548`: `dlog_at`'s box returned, or `.L_50` with its `u128`, `nbits`, `bits`' tag and
offset set, `H564` at the machine with `dlog_at`'s memory, `MemAt.chg`), then the shared `AHxBd.tail` or, for the
heap, `AHxBh.tailH1` and `AHxBh.tailH2`. `body`: the arm's `BodyOk`, given its callees' contracts.
-/

namespace X86.Pilot.AHxBe

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.AHxBd
open X86.Pilot.PBits (MemAt WinN putsF memEff_trans)
open X86.Pilot.AHxLimb (N)

@[expose] public section

theorem byte_eval [Labels] {E : Env} {v : Nat} (hv : v < 2) (h : (Sym.load 0 104 1).eval E = BitVec.ofNat 64 v) :
    (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 104 1) (.lit 0))).eval E = decide (v ≠ 0) := by
  show (!(CmpOp.apply .eq .W8 ((Sym.load 0 104 1).eval E) (BitVec.ofNat 64 0))) = _
  rw [h]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

variable [AllocModel] [XHostV]

theorem step548 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : ApplyHint.Pre m) (hb : BP m)
    {st : MachineState} (hA : A548 k m st) :
    Eventually (stepX) (fun s => Ret m s ∨ ∃ a j, ∃ d e : MachineData, c1 m < 2 ^ 28 ∧ (vE m).2 = 0 ∧
      Dlog.dlogM (vE m).1 (nbOf m) = some (a, j) ∧ DCall m d ∧ ExecDlogAt.Post d e ∧
      H564 k m (withMem m e.dmem) (loN a j) (hiN a) (nbW m) (offW m) (tagW m) s ∧
      reg s.data .rsi = word m.dmem (MOf m + BitVec.ofNat 64 8) ∧
      reg s.data .rdx = word m.dmem (MOf m + BitVec.ofNat 64 16) ∧ reg s.data .rcx = reg m .rcx) st := by
  obtain ⟨d, hD, hq⟩ := hA.call
  have hra : rspOf m = rspOf m := rfl
  have hF := fr240 hb.mem hra (hD.kp.trans hq.2.2.2.2.2.1)
  have hFn := hF.2
  unfold NoWrap at hFn
  let E := Env.ofMachine st.data [(R 240 m, 248)] (fun _ => 0) (Host.addrOf (k + 564)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S548 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, hA.r15.trans (eval_ptr rfl 104).symm, trivial⟩ trivial trivial trivial
  ok_split w548_ok with a0 sp0 pop0 ww0 rg0 di1 sp1 r81 r91 r151 bp1 m64 m72 m56 m88 ww1 rg1 si1 dx1 cx1
  have hout : ExecDlogAt.outOf d = R 240 m + BitVec.ofNat 64 104 := hD.rdi
  have hm104 : Mapped st.data.dmem (R 240 m + BitVec.ofNat 64 104) 8 :=
    (frame_part hF.1 hF.2 (Kept.refl _) (o := 104) (n := 8) (by decide) (by decide)).1
  have hl104 : (Sym.load 0 104 1).eval E = wordN st.data.dmem (R 240 m + BitVec.ofNat 64 104) 1 :=
    load_eqN (r := 0) rfl hF.1 (by decide)
  have hc := cD_eq hb hD
  have hn := nbD_eq hb hD
  have hres := hq.1
  unfold ExecDlogAt.ResD at hres
  rw [hc, hout] at hres
  have hbyte : ∀ v, v < 2 → word st.data.dmem (R 240 m + BitVec.ofNat 64 104) = BitVec.ofNat 64 v →
      (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 104 1) (.lit 0))).eval E = decide (v ≠ 0) := fun v hv h =>
    byte_eval hv (hl104.trans (wordN1_of_word hm104 (by omega) h))
  have e112 : R 240 m + BitVec.ofNat 64 104 + BitVec.ofNat 64 8 = R 240 m + BitVec.ofNat 64 112 := by
    rw [BitVec.add_assoc]; rfl
  have e120 : R 240 m + BitVec.ofNat 64 104 + BitVec.ofNat 64 16 = R 240 m + BitVec.ofNat 64 120 := by
    rw [BitVec.add_assoc]; rfl
  have e128 : R 240 m + BitVec.ofNat 64 104 + BitVec.ofNat 64 24 = R 240 m + BitVec.ofNat 64 128 := by
    rw [BitVec.add_assoc]; rfl
  obtain ⟨hpops, hkeep⟩ := exit32 hA.cf.words
  walk_open hp w548 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `dlog_at`'s box
    have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk := hm1.kept hwf
    have hax : reg st1.data .rax = word st.data.dmem (R 240 m + BitVec.ofNat 64 112) :=
      (hm1.regs .rax _ a0).trans (load_eq (r := 0) rfl hF.1 (by decide))
    have hret : st1.pc = retOf m ∧ rspOf st1.data = rspOf m + 8#64 ∧ Regs m st1.data :=
      ⟨exit_ret (r := 0) rfl hF.1 (o := 240) (by decide) (hA.cf.word_at (by simp [ws32])) hpc1,
        exit_rsp hm1 rfl sp0 (k := 248) (by rw [← r_add 240 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
        exit_saved hm1 rfl hF.1 pop0 hpops hkeep, hm1.df.trans hA.cf.df⟩
    refine .done _ (.inl ⟨hret.1, hret.2.1, ?_, ?_, ?_, ?_, hret.2.2⟩)
    · intro hge
      obtain ⟨-, bx⟩ := hres.1 hge
      rw [e112] at bx
      rw [hax]
      exact boxG_of hb hD hq bx hf hk
    · intro hlt hhi
      obtain ⟨-, bx⟩ := hres.2.1 hlt (by rw [(cell_eq hb hD hlt).2]; exact hhi)
      rw [e112] at bx
      rw [hax]
      exact boxG_of hb hD hq bx hf hk
    · intro hlt hhi hdl
      obtain ⟨-, bx⟩ := hres.2.2.2 hlt (by rw [(cell_eq hb hD hlt).2]; exact hhi)
        (by rw [(cell_eq hb hD hlt).1, hn]; exact hdl)
      rw [e112] at bx
      rw [hax]
      exact boxG_of hb hD hq bx hf hk
    · intro hlt hhi a j hdl
      obtain ⟨w0, -, -⟩ := hres.2.2.1 hlt (by rw [(cell_eq hb hD hlt).2]; exact hhi) a j
        (by rw [(cell_eq hb hD hlt).1, hn]; exact hdl)
      exact absurd ((hbyte 0 (by decide) w0).symm.trans hc1.1) (by decide)
  -- `.L_50`
  have hok : c1 m < 2 ^ 28 ∧ (vE m).2 = 0 ∧ ∃ a j, Dlog.dlogM (vE m).1 (nbOf m) = some (a, j) := by
    have hc1' : (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 104 1) (.lit 0))).eval E = false := hc1.1
    by_cases hlt : c1 m < 2 ^ 28
    · have ⟨lo, hi⟩ := cell_eq hb hD hlt
      by_cases hhi : (vE m).2 = 0
      · rcases hdl : Dlog.dlogM (vE m).1 (nbOf m) with _ | ⟨a, j⟩
        · obtain ⟨w1, -⟩ := hres.2.2.2 hlt (by rw [hi]; exact hhi) (by rw [lo, hn]; exact hdl)
          exact absurd ((hbyte 1 (by decide) w1).symm.trans hc1') (by decide)
        · exact ⟨hlt, hhi, a, j, rfl⟩
      · obtain ⟨w1, -⟩ := hres.2.1 hlt (by rw [hi]; exact hhi)
        exact absurd ((hbyte 1 (by decide) w1).symm.trans hc1') (by decide)
    · obtain ⟨w1, -⟩ := hres.1 (Nat.le_of_not_lt hlt)
      exact absurd ((hbyte 1 (by decide) w1).symm.trans hc1') (by decide)
  obtain ⟨hlt, hhi, a, j, hdl⟩ := hok
  have ⟨lo, hi⟩ := cell_eq hb hD hlt
  obtain ⟨-, w16, w24⟩ := hres.2.2.1 hlt (by rw [hi]; exact hhi) a j (by rw [lo, hn]; exact hdl)
  rw [e120] at w16
  rw [e128] at w24
  obtain ⟨hso, hlv, hke⟩ := after hb hD hq
  obtain ⟨hma, -, -⟩ := MemAt.chg hb.mem (G := GW m) hb.gw hso hlv hke
  have hw1 : ∀ o, o + 8 ≤ 248 → word st1.data.dmem (R 240 m + BitVec.ofNat 64 o) =
      (loadSym w548.S1.mem 0 o 8).eval E := fun o ho =>
    hm1.word hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl ho
  have hfp : (Sym.un .trunc .W32 (.reg .r14)).eval E = BitVec.ofNat 64 (fpOf m) := by
    have h14 : E.regs .r14 = UnOp.apply .trunc .W32 (reg m .rsi) := hA.r14
    simp only [Sym.eval, h14, Store.trunc32]
    congr 1
    rw [BitVec.toNat_ofNat]
    unfold fpOf
    omega
  have hst1 : st1.pc = Host.addrOf (k + 564) := hpc1
  refine .done _ (.inr ⟨a, j, d, st.data, hlt, hhi, hdl, hD, hq, ⟨hst1, (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24),
    (hm1.regs .rdi _ di1).trans (eval_ptr rfl 104), (hm1.regs .r15 _ r151).trans (eval_ptr rfl 104),
    (hm1.regs .r8 _ r81).trans hfp, (hm1.regs .r9 _ r91).trans ((load_eqN (r := 0) rfl hF.1 (by decide)).trans hA.w48),
    (hm1.regs .rbp _ bp1).trans hA.rbp,
    (hw1 56 (by decide)).trans (by rw [m56]; exact (load_eq (r := 0) rfl hF.1 (by decide)).trans hA.w56),
    (hw1 64 (by decide)).trans (by rw [m64]; exact (load_eq (r := 0) rfl hF.1 (by decide)).trans w24),
    (hw1 72 (by decide)).trans (by rw [m72]; exact (load_eq (r := 0) rfl hF.1 (by decide)).trans w16),
    (hw1 88 (by decide)).trans (by rw [m88]; exact (load_eq (r := 0) rfl hF.1 (by decide)).trans hA.w88),
    hA.cf.walk hm1 hwf ww1 (r := 0) (sz := 248) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact absurd rfl hne,
    hma, rfl, (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      rw [← inR_eq (p := R 240 m) (q := q)]
      refine win240 hb.mem hra ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      have e : (q - R 240 m).toNat = q.toNat - (R 240 m).toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rcases hp with rfl | rfl <;> cases hb' <;> omega))
      rcases hp with rfl | rfl <;> cases hb' <;> dsimp only at h1 h2 <;> omega,
    hm1.kept hwf, hpre.stk.df⟩, (hm1.regs .rsi _ si1).trans hA.r13, (hm1.regs .rdx _ dx1).trans hA.r12,
    (hm1.regs .rcx _ cx1).trans hA.rbx⟩)

/-- **Arm 10**: `BitDecomposeExp` puts the bits of the discrete log of the cell's word into `nbits` cells from
`fp + off`. -/
theorem body {k : Nat} (hp : Placed code k) (hdl : Spec (Labels.label dlL) ExecDlogAt.Pre ExecDlogAt.Post)
    (hbb : Spec (Labels.label bbL) BitsBase.Pre BitsBase.Post) (hpb : Spec (Labels.label pbL) PBits.Pre PBits.Post) :
    BodyOk k 10 BP Q := fun m hpre hb _ ha => (stepD hp hdl hpre hb ha).bind fun _ hA =>
  (step548 hp hpre hb hA).bind fun _ h => h.elim (fun h => .done _ h)
    fun ⟨a, j, d, e, hlt, hhi, hdl', hD, hq, hH, hsi, hdx, hcx⟩ => by
    have hnb : (nbW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 8) (n' := 4) (by decide))
    have hoff : (offW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 16) (n' := 4) (by decide))
    have htg : (tagW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 12) (n' := 4) (by decide))
    obtain ⟨hso, hlv, hke⟩ := after hb hD hq
    obtain ⟨-, hO, hE⟩ := MemAt.chg hb.mem (G := GW m) hb.gw hso hlv hke
    by_cases ht : (tagW m).toNat = 1
    · have hP := hb.heap ht hlt hhi
      refine ((AHxBh.tailH1 hp hbb hH (by rw [Nat.mod_eq_of_lt htg]; exact ht) hnb hoff rfl hsi hdx hcx
        (hP.lp d e hD hq) fun q h => hP.sep d e hD hq q h).bind fun _ h1 => AHxBh.tailH2 hp hpb h1 rfl hH.df0 hnb hO
          fun K hK => by show (putsF _ (memOf e.dmem (MOf m)) _).isSome; rw [hO]; exact hP.fit a j hdl' K hK).mono
        fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun h => absurd hlt (Nat.not_lt.mpr h), fun _ h => absurd hhi h,
          fun _ _ h => by rw [hdl'] at h; exact absurd h (by simp), fun _ _ a' j' h' => ?_, h4⟩
      have e' := h'.symm.trans hdl'
      simp only [Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact ⟨fun h => absurd ht h, fun _ => ⟨d, e, hD, hq, hO, h3⟩⟩
    refine (tail hp hbb hpb hH (by rw [Nat.mod_eq_of_lt htg]; exact ht) hnb hoff
      (fun hle => by
        show (putsF _ (memOf e.dmem (MOf m)) _).isSome; rw [hO]; exact hb.fit ht hlt hhi a j hdl' hle)).mono
      fun s ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, fun h => absurd hlt (Nat.not_lt.mpr h), fun _ h => absurd hhi h,
        fun _ _ h => by rw [hdl'] at h; exact absurd h (by simp), fun _ _ a' j' h' => ?_, h5⟩
    have e' := h'.symm.trans hdl'
    simp only [Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    refine ⟨fun _ => ⟨fun h => boxG_ofM hb hD hq (h3 h), fun hle mw hmw => ?_⟩, fun h => absurd h ht⟩
    obtain ⟨hax, he⟩ := h4 hle mw (by show putsF _ (memOf e.dmem (MOf m)) _ = _; rw [hO]; exact hmw)
    exact ⟨hax, memEff_trans hE he fun q h => .inl h⟩

end

end X86.Pilot.AHxBe
