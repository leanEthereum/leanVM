module

public import X86.Pilot.BitsBaseH

/-!
# `cpu::execute::bits_base`: the contract

`spec`: the walk to the bounds check (`Stack`, then `tailT`) or to `log_at` (`Heap`: its contract with the result
slot kept, `ExecLogAt.specM`, then `tailH`).
-/

namespace X86.Pilot.BitsBase

open X86.Sym X86.Code.F.Execute_bits_base_be8da4c4 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GPowX

@[expose] public section

def logL : Label := "_RNvNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7execute6log_at"

theorem r120 (m : MachineData) : R 112 m + BitVec.ofNat 64 120 = rspOf m + BitVec.ofNat 64 8 := rtop m 8
theorem r128 (m : MachineData) : R 112 m + BitVec.ofNat 64 128 = rspOf m + BitVec.ofNat 64 16 := rtop m 16
theorem r136 (m : MachineData) : R 112 m + BitVec.ofNat 64 136 = rspOf m + BitVec.ofNat 64 24 := rtop m 24
theorem r144 (m : MachineData) : R 112 m + BitVec.ofNat 64 144 = rspOf m + BitVec.ofNat 64 32 := rtop m 32

section
variable [XHostV] [AllocModel]

/-- **The contract**: placed anywhere, `bits_base` gives `run_at(fp, offset, len)` for a frame run, and for a heap
run `log_at`'s fault passed on or `run_at` on its exponent. -/
theorem spec {k : Nat} (hp : Placed code k) (hlog : Spec (Labels.label logL) ExecLogAt.Pre ExecLogAt.PostM)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  obtain ⟨hFn, -, hFG⟩ := places hpre
  have hFm : Mapped m.dmem (R 112 m) 152 := by
    have := (frame_ok hpre.sp hpre.wNw hpre.wMap (o := 0) (n := 152) (by decide) (by decide)).1
    rwa [BitVec.add_zero] at this
  let E := Env.ofMachine m [(R 112 m, 152)] (fun _ => 0) (Host.addrOf (k + 16)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SA m := match_ofMachine ⟨rfl, trivial⟩
    ⟨((eval_ptr rfl 112).trans (r_add 112 m)).symm, trivial⟩ trivial trivial trivial
  have hcnd : (SBool.not (SBool.cmp .eq .W32 (t32 .r9) (.lit 1))).eval E =
      decide ((reg m .r9).toNat % 2 ^ 32 ≠ 1) := heapC
  have hks0 : KS m m := fun _ _ _ => rfl
  have hl := len_lt hpre
  have hof := off_lt hpre
  ok_split wA_ok0 with hax0 hbx0 hbp0 hsp0 hpu0 hra0 hww0 hk30 hr0
  ok_split wA_ok1 with hdi1 hsi1 hdx1 hcx1 h81 h91 hbx1 hbp1 h141 hsp1 hpu1 hw81 hw161 hra1 hww1 hk31 hr1
  simp only [pushes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hpu0 hpu1
  obtain ⟨p88, p96, p104⟩ := hpu0
  obtain ⟨q88, q96, q104⟩ := hpu1
  have hlen : ∀ {S : SState} {d : MachineData}, S.reg .rbp = some (.load 0 128 4) → Match E S d →
      reg d .rbp = lenW m := fun h hm' => by
    refine (hm'.regs .rbp _ h).trans ?_
    show E.load 0 128 4 = _
    rw [load_eqN (r := 0) rfl hFm (by decide), r128]
    rfl
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- `Stack`: the bounds check on `fp + offset`.
    have hnh : ¬heap m := by
      have h : (SBool.not (SBool.cmp .eq .W32 (t32 .r9) (.lit 1))).eval E = true := hc1.1
      rw [hcnd] at h
      have h' := of_decide_eq_true h
      exact h'
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 112 m + BitVec.ofNat 64 88) 24) := by
      have h := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 152) (lo := 88) (hi := 112) rfl
        (hFn.mono (by decide)) (by decide)
      simp only [Nat.reduceSub] at h
      exact h
    have hW1 : ∀ o, o + 8 ≤ 152 → word st1.data.dmem (R 112 m + BitVec.ofNat 64 o) =
        (loadSym wA.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (by rw [hr0]; rfl) rfl ho
    have hw1 : WordsAt st1.data.dmem (R 112 m) (ws m) := fun p hp => by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · rw [hW1 88 (by decide), p88]; rfl
      · rw [hW1 96 (by decide), p96]; rfl
      · rw [hW1 104 (by decide), p104]; rfl
      · rw [hW1 112 (by decide), hra0]
        show E.load 0 112 8 = _
        rw [load_eq (r := 0) rfl hFm (by decide), r_add]
    have hax1 : reg st1.data .rax = BitVec.ofNat 64 (fpOf m + offOf m) := by
      refine (hm1.regs .rax _ hax0).trans ?_
      show BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (reg m .r8)) (E.load 0 120 4) = _
      rw [load_eqN (r := 0) rfl hFm (by decide), r120]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      have := hof
      unfold offOf offW at this
      unfold fpOf offOf offW
      omega
    have hXb : ∀ i < size, ¬InRange (R 112 m + BitVec.ofNat 64 88) 24 (base + BitVec.ofNat 64 i) := fun i hi h =>
      not_inRange_of_apart (frame_apart hpre.sp hpre.wNw hpre.wG (o := 88) (n := 24) (by decide) (by decide)).symm
        base_nw (frame_ok hpre.sp hpre.wNw hpre.wMap (o := 88) (n := 24) (by decide) (by decide)).2 hi h
    have hX : ∀ q, InRange (R 112 m + BitVec.ofNat 64 88) 24 q → Wb m q := fun _ h =>
      inWb hpre.sp hpre.wNw (o := 88) (n := 24) (by decide) h
    exact Eventually.mono (tailT hp hfault hpre hpc1 ((hm1.regs .rsp _ hsp0).trans (eval_ptr rfl 24))
      (hm1.regs .rbx _ hbx0) (by unfold fpOf; omega_only [hof]) hax1 (hlen hbp0 hm1) hw1
      (hks0.walk hm1 hk30) (hm1.df) (hpre.wMap.of_kept hk1) (hpre.oMap.of_kept hk1))
      fun st' ⟨hpc', hsp', hok, hoom, hcs', hdf'⟩ => ⟨hpc', hsp', ⟨fun _ h => (hok h).pre hf1 hX hk1,
        fun _ h => (hoom h).pre hf1 hX hXb hk1, fun h => absurd h hnh, hcs', hdf'⟩⟩
  · -- `Heap`: `log_at`, then `tailH`.
    have hh : heap m := by
      have h : (SBool.not (SBool.cmp .eq .W32 (t32 .r9) (.lit 1))).eval E = false := hc1.1
      rw [hcnd] at h
      have h' := of_decide_eq_false h
      exact Classical.byContradiction fun hn => h' hn
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hsp1' : rspOf st1.data = R 112 m := (hm1.regs .rsp _ hsp1).trans (ptr0 rfl)
    have hW1 : ∀ o, o + 8 ≤ 152 → word st1.data.dmem (R 112 m + BitVec.ofNat 64 o) =
        (loadSym wA.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (by rw [hr1]; rfl) rfl ho
    have hat : AtLog m st1.data := by
      refine ⟨(hm1.regs .rdi _ hdi1).trans ((eval_ptr rfl 32).trans (r80 m)), hm1.regs .rsi _ hsi1,
        hm1.regs .rdx _ hdx1, hm1.regs .rcx _ hcx1, hm1.regs .r8 _ h81, (hm1.regs .r9 _ h91).trans ?_, hsp1', ?_, ?_,
        ?_, hk1, hm1.df⟩
      · show E.load 0 120 4 = _
        rw [load_eqN (r := 0) rfl hFm (by decide), r120]
        rfl
      · rw [hW1 8 (by decide), hw81]
        show E.load 0 136 8 = _
        rw [load_eq (r := 0) rfl hFm (by decide), r136]
      · rw [hW1 16 (by decide), hw161]
        show E.load 0 144 8 = _
        rw [load_eq (r := 0) rfl hFm (by decide), r144]
      · have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 152) (lo := 0) (hi := 112) rfl
          (hFn.mono (by decide)) (by decide)
        simp only [BitVec.add_zero, Nat.sub_zero] at h
        exact h
    obtain ⟨hLP, haw, hap, hao⟩ := hpre.lp hh st1.data hat
    have hw1 : WordsAt st1.data.dmem (R 112 m) (ws m) := fun p hp => by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · rw [hW1 88 (by decide), q88]; rfl
      · rw [hW1 96 (by decide), q96]; rfl
      · rw [hW1 104 (by decide), q104]; rfl
      · rw [hW1 112 (by decide), hra1]
        show E.load 0 112 8 = _
        rw [load_eq (r := 0) rfl hFm (by decide), r_add]
    refine call_leaf hpc1 hlog hLP fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hpost, hOd⟩ := hq
    have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hpost.2.2.2.2.1
    have hWm2 := (log_keep hLP hpost hOd haw hpre.wNw (hpre.wMap.of_kept hk1)).1
    have hOm2 := (log_keep hLP hpost hOd hao hpre.oNw (hpre.oMap.of_kept hk1)).1
    have e88 := frame_off hpre.sp hpre.wNw (o := 88) (by decide)
    have eW5 : (W 536 st1.data).toNat = (W 648 m).toNat := by
      rw [show W 536 st1.data = R 112 m - BitVec.ofNat 64 (stack + 536) by unfold W; rw [hsp1'],
        toNat_below (x := R 112 m) (c := stack + 536) (by rw [hR]; omega_only [sp]), hR, hW]
      omega_only [sp]
    have hFaw : Away st1.data.dmem (reg st1.data .rcx) (R 112 m + BitVec.ofNat 64 88) 32 :=
      ExecLogAt.away_sub haw (by rw [hW, e88]; omega_only [sp]) (by rw [hW, e88]; omega_only [sp])
    obtain ⟨-, hFn88⟩ := frame_ok hpre.sp hpre.wNw hpre.wMap (o := 88) (n := 32) (by decide) (by decide)
    have hkeep := (log_keep hLP hpost hOd hFaw hFn88
      (frame_ok hpre.sp hpre.wNw (hpre.wMap.of_kept hk1) (o := 88) (n := 32) (by decide) (by decide)).1).2
      (by unfold Apart; rw [eW5, e88, hW]; omega_only [sp])
      (by unfold Apart; rw [show ExecLogAt.outOf st1.data = R 80 m from hat.rdi, ← r80,
        frame_off hpre.sp hpre.wNw (o := 32) (by decide), e88]; omega_only [sp])
      (frame_apart hpre.sp hpre.wNw hpre.wG (o := 88) (n := 32) (by decide) (by decide))
      ((frame_apart hpre.sp hpre.wNw hap.symm (o := 88) (n := 32) (by decide) (by decide)).part hFn88 hLP.sNw
        (o := 88) (m := 8) (by omega_only []) (by omega_only []) (by omega_only []))
    have hw2 : WordsAt st2.data.dmem (R 112 m) (ws m) := hw1.keep (ExecLogAt.so_of hkeep) fun p hp i hi hx => hx (by
      obtain ⟨o1, o2⟩ := ws_off hp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [inRange_iff (x := R 112 m + BitVec.ofNat 64 88) (n := 32) (by rw [e88]; omega_only [sp, ht]),
        frame_off hpre.sp hpre.wNw (o := p.1 + i) (by omega_only [o2, hi]), e88]
      omega_only [o1, o2, hi, sp])
    refine Eventually.mono (tailH hp hfault hpre hpc2 (hsp2.trans (by rw [hsp1']))
      ((hcs .rbx rfl).trans (hm1.regs .rbx _ hbx1))
      ((hcs .r14 rfl).trans ((hm1.regs .r14 _ h141).trans (eval_ptr rfl 32)))
      ((hcs .rbp rfl).trans (hlen hbp1 hm1)) hw2 ((hks0.walk hm1 hk31).call hcs)
      (hpost.2.2.2.2.2.trans hm1.df) hWm2 hOm2)
      fun st' ⟨hpc', hsp', hfin, hcs', hdf'⟩ => ⟨hpc', hsp', fun h => absurd hh h, fun h => absurd hh h,
        fun _ => ⟨st1.data, st2.data, hat, ⟨hpost, hOd⟩, hfin⟩, hcs', hdf'⟩

end

end

end X86.Pilot.BitsBase
