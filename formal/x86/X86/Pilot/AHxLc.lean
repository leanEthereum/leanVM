module

public import X86.Pilot.AHxLcRef
public import X86.Pilot.AHxWe
public import X86.Pilot.AHxDg76

/-!
# `cpu::execute::apply_hint`, arm 8 (`Log2Ceil`)

`step585` (`bits_base`), then `step603`: `bits_base`'s box (or `log_at`'s) returned; else, from the reference memory
and base of `refOk`, the destination check at once for `nbits = 0`, or the loop over the cells (`loop`), the log
(`step651`), the destination check, `g_pow` and the tail jump to `put` (`step690`). `body`: the arm's `BodyOk`, given
its callees' contracts.
-/

namespace X86.Pilot.AHxLc

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem ws32 r32 exit32 g240 fr240 bbL inR_eq win240)
open X86.Pilot.ExecScalarsDerefA (gpL)
open X86.Pilot.ExecScalarsCellCall (cellL)

@[expose] public section

variable [AllocModel] [XHostV]

theorem step603 {k : Nat} (hp : Placed code k) (hcl : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post) (hput : PutSpec)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hb : BP m)
    {st : MachineState} (hA : A603 k m st) : Eventually (stepX) (Ret m) st := by
  have hra : rspOf m = rspOf m := rfl
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hb.mem hra
  have hF : Mapped st.data.dmem (R 240 m) 248 ∧ NoWrap (R 240 m) 248 :=
    ⟨hA.mp, (fr240 hb.mem hra (Kept.refl _)).2⟩
  have hFn := hF.2
  unfold NoWrap at hFn
  let E := Env.ofMachine st.data [(R 240 m, 248)] (fun _ => 0) (Host.addrOf (k + 624)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S603 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, hA.r15.trans (eval_ptr rfl 104).symm, trivial⟩ trivial trivial trivial
  ok_split w603_ok with sp0 bx0 bp0 r120 r130 r140 ww0 rg0 ax1 bx1 bp1 sp1 r141 r151 m48 m56 m64 m84 m160 ww1 rg1
    ax2 sp2 pop2 ww2 rg2
  have h4m : Mapped st.data.dmem (R 240 m + BitVec.ofNat 64 104) 4 :=
    (frame_part hA.mp hF.2 (Kept.refl _) (o := 104) (n := 4) (by decide) (by decide)).1
  have hct : (SBool.cmp .eq .W8 (.load 0 104 1) (.lit 0)).eval E =
      decide (wordN st.data.dmem (R 240 m + BitVec.ofNat 64 104) 1 = 0) := by
    show CmpOp.apply .eq .W8 (E.load 0 104 1) (BitVec.ofNat 64 0) = _
    rw [load_eqN (r := 0) rfl hA.mp (by decide), AHxDg.tag8 (AHxDg.wordN1_lt (h4m.mono (by decide)))]
  have t0b : wordN st.data.dmem (R 240 m + BitVec.ofNat 64 104) 4 = 0 →
      wordN st.data.dmem (R 240 m + BitVec.ofNat 64 104) 1 = 0 := fun h =>
    AHxWh.wordN1_of_wordN4 h4m (v := 0) (by decide) h
  have hnb32 : nbOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 8) (n' := 4) (by decide))
  have hfl32 : (flW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 12) (n' := 4) (by decide))
  have hcn : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (E.regs .rbx) (E.regs .rbx)) (BitVec.ofNat 64 0) =
      decide (nbOf m = 0) := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st.data .rbx) (reg st.data .rbx)) _ = _
    rw [hA.rbx]
    exact eqW32 ((AHxWe.and32 _).trans (Nat.mod_eq_of_lt hnb32)) (by rw [BitVec.toNat_ofNat])
  have hfpE : UnOp.apply .trunc .W32 (reg m .rsi) = BitVec.ofNat 64 (fpOf m) := by rw [Store.trunc32]; rfl
  have hws : ∀ {d : DataMem}, (∀ t, 192 ≤ t → t < 248 → d.get? (R 240 m + BitVec.ofNat 64 t) =
      st.data.dmem.get? (R 240 m + BitVec.ofNat 64 t)) → WordsAt d (R 208 m) (ApplyHint.ws m) := fun {d} hk p hp => by
    have hp1 : 160 ≤ p.1 ∧ p.1 ≤ 208 := by
      simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hw : word d (R 240 m + BitVec.ofNat 64 (p.1 + 32)) =
        word st.data.dmem (R 240 m + BitVec.ofNat 64 (p.1 + 32)) :=
      word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk _ (by omega) (by omega)
    rw [← r32 m p.1, hw]
    exact hA.ws (p.1 + 32, p.2) (by
      simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h | h | h | h | h | h <;> rw [h] <;> simp [ws32])
  have hwin : ∀ q, InRange (R 240 m) 248 q → WinN N m q := fun q h => by
    rw [← inR_eq (p := R 240 m) (q := q)]
    exact win240 hb.mem hra h
  obtain ⟨hpops, hkeep⟩ := exit32 hA.ws
  walk_open hp w603 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `nbits = 0`: the destination check with `floor`
    have h0 : wordN st.data.dmem (R 240 m + BitVec.ofNat 64 104) 1 = 0 := by
      have h : (SBool.cmp .eq .W8 (.load 0 104 1) (.lit 0)).eval E = true := hc1.2.1
      rw [hct] at h
      simpa using h
    have hnb0 : nbOf m = 0 := by
      have h : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (E.regs .rbx) (E.regs .rbx)) (BitVec.ofNat 64 0) =
        true := hc1.1
      rw [hcn] at h
      simpa using h
    obtain ⟨e, K, hL, -, hso, hkp, hq⟩ := refOk hb hA h0
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hH : H690 k m e K st1 := ⟨hpc1, (hm1.regs .rsp _ sp0).trans ((eval_ptr rfl 40).trans (r32 m 8)),
      (hm1.regs .r12 _ r120).trans hA.r12, (hm1.regs .r13 _ r130).trans (hA.r13.trans (by
        unfold lgM wdM; rw [hnb0, logF_zero])), (hm1.regs .r14 _ r140).trans (hA.r14.trans hfpE),
      (hm1.regs .rbp _ bp0).trans hA.rbp, hws fun t _ _ => hf1 _ id, hm1.df.trans hA.df,
      (hso.trans hf1).mono fun q h => h.elim id False.elim, hkp.trans (hm1.kept hwf)⟩
    exact (step690 hp hgp hput hfault hb hL hH).mono fun s h => hq s h
  · -- the loop from `j = 0`
    have h0 : wordN st.data.dmem (R 240 m + BitVec.ofNat 64 104) 1 = 0 := by
      have h : (SBool.cmp .eq .W8 (.load 0 104 1) (.lit 0)).eval E = true := hc1.2.1
      rw [hct] at h
      simpa using h
    have hnb0 : nbOf m ≠ 0 := by
      have h : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (E.regs .rbx) (E.regs .rbx)) (BitVec.ofNat 64 0) =
        false := hc1.1
      rw [hcn] at h
      simpa using h
    obtain ⟨e, K, hL, hv, hso, hkp, hq⟩ := refOk hb hA h0
    have hkb1 : ∀ t, t < 248 → (t < 48 ∨ 72 ≤ t) → (t < 84 ∨ 88 ≤ t) → (t < 160 ∨ 168 ≤ t) →
        st1.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) = st.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) :=
      fun t ht a1 a2 a3 => (hm1.sameOutside_within hwf ww1) _ fun ⟨p, hp, b, sz, hb', h1, h2⟩ => by
        have et := toNat_add_ofNat (R 240 m) t (by omega_only [hFn, ht])
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> cases hb' <;> dsimp only at h1 h2 <;> rw [et] at h1 h2 <;> omega
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 240 m) 248) :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
        rw [X86.Sym.inRange_iff hFn]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> cases hb' <;> dsimp only at h1 h2 <;> omega
    have hw1 : ∀ o, o + 8 ≤ 248 → word st1.data.dmem (R 240 m + BitVec.ofNat 64 o) =
        (loadSym w603.S1.mem 0 o 8).eval E := fun o ho =>
      hm1.word hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl ho
    have hI : I624 k m e K st1 0 := by
      refine ⟨hpc1, (hm1.regs .rsp _ sp1).trans ((eval_ptr rfl 40).trans (r32 m 8)),
        (hm1.regs .rax _ ax1).trans hA.rbx, (hm1.regs .rbx _ bx1).trans
          ((load_eq (r := 0) rfl hA.mp (by decide)).trans hA.w72), (hm1.regs .r15 _ r151).trans rfl,
        (hm1.regs .r14 _ r141).trans rfl, (hm1.regs .rbp _ bp1).trans rfl, Nat.pos_of_ne_zero hnb0,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, hws fun t h1 h2 => hkb1 t h2 (by omega) (by omega) (by omega), hm1.df.trans hA.df,
          (hso.trans hf1).mono fun q h => h.elim id (hwin q), hkp.trans (hm1.kept hwf)⟩⟩
      · rw [← r32 m 16, hw1 48 (by decide), m48]
        exact (load_eqN (r := 0) rfl hA.mp (by decide)).trans hv
      · rw [← r32 m 24, hw1 56 (by decide), m56]
        exact hA.rbp
      · rw [← r32 m 32, AHxBd.match_wordN4 hm1 hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl (by decide), m64]
        show UnOp.apply .trunc .W32 (reg st.data .r14) = _
        rw [hA.r14, hfpE, trunc_n (show fpOf m < 2 ^ 32 from Nat.mod_lt _ (by decide))]
      · rw [← r32 m 52, AHxBd.match_wordN4 hm1 hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl (by decide), m84]
        show UnOp.apply .trunc .W32 (reg st.data .r13) = _
        rw [hA.r13, Store.trunc32, Nat.mod_eq_of_lt hfl32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · have hw : word st1.data.dmem (R 240 m + BitVec.ofNat 64 88) =
            word st.data.dmem (R 240 m + BitVec.ofNat 64 88) :=
          word_congr fun i hi => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hkb1 _ (by omega) (by omega) (by omega) (by omega)
        rw [← r32 m 56, hw]
        exact hA.w88
      · rw [← r32 m 128, hw1 160 (by decide), m160]
        exact hA.r12
    exact (loop hp hcl hb hL ⟨0, (Nat.sub_zero _).symm, hI⟩).bind fun _ h => (step651 hp hL h).bind fun _ h' =>
      (step690 hp hgp hput hfault hb hL h').mono fun s h'' => hq s h''
  · -- a box returned
    have hne : wordN st.data.dmem (R 240 m + BitVec.ofNat 64 104) 1 ≠ 0 := by
      have h : (SBool.cmp .eq .W8 (.load 0 104 1) (.lit 0)).eval E = false := hc1.1
      rw [hct] at h
      simpa using h
    have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww2).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk := hm1.kept hwf
    have hax : reg st1.data .rax = word st.data.dmem (R 240 m + BitVec.ofNat 64 112) :=
      (hm1.regs .rax _ ax2).trans (load_eq (r := 0) rfl hA.mp (by decide))
    refine .done _ ⟨exit_ret (r := 0) rfl hA.mp (o := 240) (by decide) (hA.ws (240, word m.dmem (rspOf m))
        (by simp [ws32])) hpc1,
      exit_rsp hm1 rfl sp2 (k := 248) (by rw [← r_add 240 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun ht hgt => ?_, fun ht hle => absurd (t0b ((hA.stack ht).1 hle).1) hne, fun ht => ?_,
      exit_saved hm1 rfl hA.mp pop2 hpops hkeep, hm1.df.trans hA.df⟩
    · obtain ⟨-, bx, so, -, lv⟩ := (hA.stack ht).2 hgt
      rw [hax]
      exact AHxWe.box_ret bx so lv hf hk
    · obtain ⟨b, dl, e, hBB, hat, hpost, -, hO, hHF, -, -⟩ := hA.heap ht
      refine ⟨b, dl, e, hBB, hat, hpost, hO, fun t1 => ?_, fun t0 => ⟨fun hgt => ?_, fun hle => ?_⟩⟩
      · obtain ⟨-, o2, o3, o4⟩ := hHF.2.2.2 t1
        exact ⟨hax.trans o2, (o3.trans hf).mono fun q h => h.elim id False.elim, o4.trans hk⟩
      · obtain ⟨-, bx, so, -, lv⟩ := hHF.2.2.1 t0 hgt
        rw [hax]
        exact AHxWe.box_ret bx so lv hf hk
      · exact absurd (t0b (hHF.2.1 t0 hle).1) hne

/-- **Arm 8**: `Log2Ceil` puts `g_word(max(log2_ceil(word), floor))` of the word of `nbits` cells' nonzero bits. -/
theorem body {k : Nat} (hp : Placed code k) (hbb : Spec (Labels.label bbL) BitsBase.Pre BitsBase.Post)
    (hcl : Spec (Labels.label cellL) MemCell.Pre MemCell.Post) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hput : PutSpec) (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) :
    BodyOk k 8 BP Q := fun _ hpre hb _ ha =>
  (step585 hp hbb hpre hb ha).bind fun _ hA => step603 hp hcl hgp hput hfault hb hA

end

end X86.Pilot.AHxLc
