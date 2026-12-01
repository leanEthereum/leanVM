module

public import X86.Pilot.AHxAdCall
public import X86.Pilot.AHxWhS365
public import X86.Pilot.AHxArT

/-!
# `cpu::execute::apply_hint`, arm 3 (`AllocDyn`)

`step333`: from `H333`, `w333`: `log_at`'s box returned, or the tail jump to `alloc` with `log_at`'s `K` as the size
(`AHxAr.tail343` against the machine with `log_at`'s memory, `alloc`'s precondition from `BP.pre` by
`AHxAr.tailPre`). `body`: the arm's `BodyOk`, given its callees' contracts.
-/

namespace X86.Pilot.AHxAd

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Cfg X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.AHxWh (logL ws16 r16 g224 fr224 Kof tagL exit16 beval88)
open X86.Pilot.AHxAr (ptW szW tmA allocL)

@[expose] public section

variable [AllocModel] [XHostV]

theorem step333 {k : Nat} (hp : Placed code k) (halloc : Spec (Labels.label allocL) AHxAl.Pre AHxAl.Post)
    {m : MachineData} (hpre : ApplyHint.Pre m) (hb : BP m) {st : MachineState} (hH : H333 k m st) :
    Eventually (stepX) (fun s => s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data) st := by
  obtain ⟨d, hL, hpost, hA, hO⟩ := hH.log
  have hM := hb.mem
  obtain ⟨g1, g2, g3, g4, hc⟩ := g224 hM
  have hF := hH.mp
  have hFn : NoWrap (R 224 m) 232 := (fr224 hM (Kept.refl _)).2
  let E := Env.ofMachine st.data [(R 224 m, 232)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hF, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S333 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hH.rsp.trans (eval_ptr rfl 8).symm, hH.r13.trans (eval_ptr rfl 88).symm, trivial⟩ trivial trivial trivial
  ok_split w333_ok with a0 sp0 pop0 ww0 rg0 cx1 dx1 si1 di1 sp1 r81 r91 ww1 rg1
  have e88 : R 224 m + BitVec.ofNat 64 88 = R 208 m + BitVec.ofNat 64 72 := r16 m 72
  have e92 : R 224 m + BitVec.ofNat 64 92 = R 208 m + BitVec.ofNat 64 76 := r16 m 76
  have e96 : R 224 m + BitVec.ofNat 64 96 = R 208 m + BitVec.ofNat 64 80 := r16 m 80
  have hbyte : ∀ v, v < 2 → tagL m st.data.dmem = BitVec.ofNat 64 v →
      (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 88 1) (.lit 0))).eval E = decide (v ≠ 0) := fun v hv h => by
    refine beval88 hv ((load_eqN (r := 0) rfl hF (by decide)).trans ?_)
    rw [e88]
    refine AHxWh.wordN1_of_wordN4 ?_ (by omega) h
    rw [← e88]
    exact (frame_part hF hFn (Kept.refl _) (o := 88) (n := 4) (by decide) (by decide)).1
  obtain ⟨hpops, hkeep⟩ := exit16 hH.ws
  have hdf0 : m.df = false := hpre.stk.df
  walk_open hp w333 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `log_at`'s box
    have t1 : tagL m st.data.dmem = 1 := hH.tg.elim (fun t0 => by
      have := (hbyte 0 (by decide) t0).symm.trans hc1.1
      exact absurd this (by decide)) id
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hax : reg st1.data .rax = word st.data.dmem (R 208 m + BitVec.ofNat 64 80) :=
      (hm1.regs .rax _ a0).trans ((load_eq (r := 0) rfl hF (by decide)).trans (by rw [e96]))
    refine .done _ ⟨exit_ret (r := 0) rfl hF (o := 224) (by decide)
      (hH.ws (224, word m.dmem (rspOf m)) (by simp [ws16])) hpc1,
      exit_rsp hm1 rfl sp0 (k := 232) (by rw [← r_add 224 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ⟨⟨d, st.data, hL, hpost, hO, fun _ => ⟨hax, (hf1.mono fun _ h => h.elim), hm1.kept hwf⟩,
        fun t0 => absurd (t0.symm.trans t1) (by decide)⟩,
        exit_saved hm1 rfl hF pop0 hpops hkeep, hm1.df.trans (hH.df.trans hdf0.symm)⟩⟩
  · -- the tail jump to `alloc`
    have t0 : tagL m st.data.dmem = 0 := hH.tg.elim id fun t1 => by
      have := (hbyte 1 (by decide) t1).symm.trans hc1.1
      exact absurd this (by decide)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hS0 : Stk 224 (withMem m st.data.dmem) :=
      (hA.sub (n' := 224) (hA.refl (X := fun _ => False)) rfl (BitVec.sub_zero _).symm (by unfold N cStk; omega)
        (by decide)).stk
    have hcf1 : CallFrame (withMem m st.data.dmem) (R 208 m) (ApplyHint.ws (withMem m st.data.dmem)) st1.data := by
      refine ⟨fun p hp => ?_, hm1.df.trans (hH.df.trans hdf0.symm), hk1⟩
      rw [hf1.word fun _ _ h => h]
      simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [← r16]; exact hH.ws (176, reg m .rbx) (by simp [ws16])
      · rw [← r16]; exact hH.ws (184, reg m .r12) (by simp [ws16])
      · rw [← r16]; exact hH.ws (192, reg m .r13) (by simp [ws16])
      · rw [← r16]; exact hH.ws (200, reg m .r14) (by simp [ws16])
      · rw [← r16]; exact hH.ws (208, reg m .r15) (by simp [ws16])
      · rw [← r16]; exact hH.ws (216, reg m .rbp) (by simp [ws16])
      · show word st.data.dmem (R 208 m + BitVec.ofNat 64 208) = word st.data.dmem (rspOf m)
        rw [r_add 208 m]
    have hsp1 : rspOf st1.data = R 208 m + BitVec.ofNat 64 8 :=
      (hm1.regs .rsp _ sp1).trans ((eval_ptr rfl 24).trans (r16 m 8))
    have hret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
      have e := hH.ws (224, word m.dmem (rspOf m)) (by simp [ws16])
      rwa [r_add 224 m] at e
    have hp32 : (ptW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 4) (n' := 4) (by decide))
    have hK : (Sym.load 0 92 4).eval E = BitVec.ofNat 64 (Kof m st.data.dmem) := by
      show E.load 0 92 4 = _
      rw [load_eqN (r := 0) rfl hF (by decide), e92]
      unfold Kof
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hT := fun t (ht : AHxAr.At (withMem m st.data.dmem) st1.data t) =>
      AHxAr.tailPre (m := withMem m st.data.dmem) (hb.pre d st.data hL hpost t0)
        ((hm1.regs .r8 _ r81).trans (by
          show UnOp.apply .trunc .W32 (reg st.data .r15) = _
          have e : ptW m = BitVec.ofNat 64 (ptW m).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
          rw [hH.r15, e]
          exact GPowN.trunc_ofNat hp32))
        ((hm1.regs .r9 _ r91).trans hK) ((hm1.regs .rdi _ di1).trans hH.rbp)
        ((hm1.regs .rsi _ si1).trans hH.rbx)
        ((hm1.regs .rdx _ dx1).trans (by show BinOp.apply .add .W64 _ (reg st.data .r12) = _; rw [hH.r12]; rfl))
        ((hm1.regs .rcx _ cx1).trans (by show UnOp.apply .trunc .W32 (reg st.data .r14) = _; rw [hH.r14]; rfl))
        (hf1.mono fun _ h => h.elim) hk1 ht
    refine (AHxAr.tail343 hp halloc hS0 hpc1 hsp1 hcf1 fun t ht => (hT t ht).1).mono
      fun s ⟨h1, h2, ⟨t, ht, hq⟩, hr⟩ => ⟨?_, h2, ⟨d, st.data, hL, hpost, hO,
        fun t1 => absurd (t0.symm.trans t1) (by decide),
        fun _ => ⟨t, (hT t ht).2.1, (hT t ht).2.2.1, (hT t ht).2.2.2, hq⟩⟩, hr⟩
    rw [h1]
    show Int64.ofBitVec (word st.data.dmem (rspOf m)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hret]

/-- **Arm 3 (`AllocDyn`)**: `log_at`'s cell count, then `alloc` as a tail call. -/
theorem body {k : Nat} (hp : Placed code k) (hlog : Spec (Labels.label logL) ExecLogAt.Pre ExecLogAt.PostM)
    (halloc : Spec (Labels.label allocL) AHxAl.Pre AHxAl.Post) : BodyOk k 3 BP Q := fun _ hpre hb _ ha =>
  (step321 hp hlog hpre hb ha).bind fun _ hH => step333 hp halloc hpre hb hH

end

end X86.Pilot.AHxAd
