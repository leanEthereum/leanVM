module

public import X86.Pilot.ApplyHintOom
public meta import X86.Pilot.ApplyHintOomWalks
public meta import X86.Code.F.Execute_apply_hint_73260f48
public meta import X86.Sym

/-!
# `cpu::execute::apply_hint`, the `Fault::NotAGPower` tails of arms 1 and 4

`.L_4` (660, arm 4's `"dispatch selector"`) and `.L_15` (665, arm 1's `"loop bound"`) write `Fault::NotAGPower { what,
value }` at frame offset 72 (tag 3, the value R15 at 80, `what` at 88 and 96) and call `fault` on it; the box goes to
RAX through the pops (`ApplyHint.wR`). `nag`: from either label, the box (`Nag`) against a memory `d0` the frame's
memory differs from only below the return address.
-/

namespace X86.Pilot.AHxAa

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint

@[expose] public section

sym_walk w660 := run code jumps [] 660 SF
sym_walk w665 := run code jumps [] 665 SF

theorem w660_ok : (w660.S0.reg .rdi == some (.ptr 0 72) && w660.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w660.S0.mem 0 72 4 == .lit 3 && loadSym w660.S0.mem 0 80 8 == .reg .r15 &&
    writesWithin w660.S0 [(0, 0, 8), (0, 72, 104)] && w660.S0.regions == [216]) = true := by decide +kernel

theorem w665_ok : (w665.S0.reg .rdi == some (.ptr 0 72) && w665.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w665.S0.mem 0 72 4 == .lit 3 && loadSym w665.S0.mem 0 80 8 == .reg .r15 &&
    writesWithin w665.S0 [(0, 0, 8), (0, 72, 104)] && w665.S0.regions == [216]) = true := by decide +kernel

variable [AllocModel]

/-- After a `Fault::NotAGPower` tail from memory `d` with value `x`: the box at RAX, a fresh 16-byte aligned block of
56 bytes in the registry with tag 3 and value `x`; every byte outside it, the registry and the stack below the return
address as in `d`; the callee-saved registers as at `m`. -/
def Nag (m : MachineData) (d : DataMem) (d' : MachineData) (x : BitVec 64) : Prop :=
  reg d' .rax ≠ 0 ∧ (reg d' .rax).toNat % 16 = 0 ∧ Fresh d d'.dmem (reg d' .rax) 56 ∧
    Adds d d'.dmem (reg d' .rax) 56 ∧ wordN d'.dmem (reg d' .rax) 4 = BitVec.ofNat 64 3 ∧
    word d'.dmem (reg d' .rax + BitVec.ofNat 64 8) = x ∧
    SameOutside d d'.dmem (fun q => InRange (reg d' .rax) 56 q ∨ InRange base size q ∨
      InRange (W 224 m) (stack + 224) q) ∧ Saved m d'

variable [XHostV]

/-- **The `Fault::NotAGPower` tails**: from 660 or 665, RSP 8 into the frame with the caller's words, the machine
returns with the box (`Nag`) against `d0`, value R15. -/
theorem nag {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hs : Stk 224 m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 660) ∨ st.pc = Host.addrOf (k + 665))
    (hsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8) (hcf : CallFrame m (R 208 m) (ws m) st.data) {d0 : DataMem}
    (hf0 : SameOutside d0 st.data.dmem (InRange (W 224 m) (stack + 224))) (hk0 : Kept d0 st.data.dmem) :
    Eventually (stepX) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      Nag m d0 st'.data (reg st.data .r15)) st := by
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have g := hs.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at g
  unfold NoWrap at b0
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 700)).toBitVec
  have hBm : Mapped st.data.dmem (R 208 m) 216 := hBm0.of_kept hcf.kept
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have cont : ∀ st1 : MachineState, Stop.Ok E k st1 (.call WordAt.faultL 700) → rspOf st1.data = R 208 m →
      reg st1.data .rdi = R 208 m + BitVec.ofNat 64 72 →
      SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 104) → Kept st.data.dmem st1.data.dmem →
      CallFrame m (R 208 m) (ws m) st1.data →
      Mem.loadInt st1.data.dmem (R 208 m + BitVec.ofNat 64 72) 4 = some (BitVec.ofNat 64 3).toInt →
      word st1.data.dmem (R 208 m + BitVec.ofNat 64 80) = reg st.data .r15 →
      Eventually (stepX) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
        Nag m d0 st'.data (reg st.data .r15)) st1 := by
    intro st1 hpc1 hsp1 hdi1 hf1 hk1 hcf1 htag1 hval1
    have hBm1 : Mapped st1.data.dmem (R 208 m) 216 := hBm.of_kept hk1
    have eW : (W 16 st1.data).toNat = (rspOf m).toNat - 208 - (stack + 16) := by
      unfold W
      rw [hsp1, toNat_below (by omega), hR]
    have e72 : (R 208 m + BitVec.ofNat 64 72).toNat = (rspOf m).toNat - 136 := by
      rw [frame_nat hBn (o := 72) (by decide), hR]
      omega
    have hWp : Mapped st1.data.dmem (W 16 st1.data) (stack + 24) ∧ NoWrap (W 16 st1.data) (stack + 24) :=
      part_ok hs.wMap hs.wNw (hcf.kept.trans hk1) (by omega) (by omega)
    have hP : ExecFault.Pre st1.data := by
      refine ⟨⟨by rw [hsp1, hR]; omega, hWp.1, hWp.2, ?_, hcf1.df.trans hs.df⟩, ?_, ?_, ?_, ?_⟩
      · unfold Apart; omega
      · unfold ExecFault.fOf
        rw [hdi1]
        exact (frame_part hBm1 hBn (Kept.refl _) (o := 72) (n := 56) (by decide) (by decide)).1
      · unfold ExecFault.fOf
        rw [hdi1]
        exact (frame_part hBm1 hBn (Kept.refl _) (o := 72) (n := 56) (by decide) (by decide)).2
      · unfold ExecFault.fOf Apart
        rw [hdi1]
        omega
      · unfold ExecFault.fOf Apart
        rw [hdi1]
        omega
    refine call_leaf hpc1 hfault hP fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hp0, h16, hF, hadd, hcp, hfr, hsv⟩ := hq
    have hcf2 : CallFrame m (R 208 m) (ws m) st2.data := hcf1.call hsv hfr fun p hp j hj hx => by
      obtain ⟨e, h1, h2⟩ := wnat hs hp hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx | hx
      · exact RustAlloc.not_fresh hF (hBm1 _ (by omega)) hx
      · rw [inRange_iff b0, e] at hx; omega
      · rw [inRange_iff (by omega), e, eW] at hx; omega
    have hsp2' : rspOf st2.data = R 208 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
    have hBm2 : Mapped st2.data.dmem (R 208 m) 216 := hBm0.of_kept hcf2.kept
    let EC := Env.ofMachine st2.data [(R 208 m, 216)] (fun _ => 0) 0
    have hwfC : EC.WF := Env.wf_of ⟨⟨hBm2, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hmC : Match EC SF st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    ok_split wR_ok with hspC hpopC haxC hwwC hrC
    refine walk_then hp wR hwfC (by walk_ret) hpc2 hmC ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
      (hm3.sameOutside_within hwfC hwwC).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hax3 : reg st3.data .rax = reg st2.data .rax := hm3.regs .rax _ haxC
    have hc3 : ∀ i < 56, st3.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (R 208 m + BitVec.ofNat 64 (72 + i)) := fun i hi => by
      rw [hf3 _ fun h => h, hcp i hi]
      unfold ExecFault.fOf
      rw [hdi1, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hk01 : Kept d0 st1.data.dmem := hk0.trans hk1
    have inW1 : ∀ q, InRange (R 208 m) 104 q → InRange (W 224 m) (stack + 224) q := fun q h =>
      inW0 hs (by decide) h
    have hf01 : SameOutside d0 st1.data.dmem (InRange (W 224 m) (stack + 224)) :=
      (hf0.trans hf1).mono fun q h => h.elim id (inW1 q)
    have hlv1 : ∀ q, live st1.data.dmem q = live d0 q := live_eq hf01 (base_out hs)
    have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf3 fun _ _ h => h
    obtain ⟨hpops, hkeep2⟩ := exit_regs hcf2
    refine ⟨exit_ret (r := 0) rfl hBm2 (o := 208) (by decide) (hcf2.word_at (by simp [ws])) hpc3,
      exit_rsp hm3 rfl hspC (k := 216) (by rw [← r_add 208 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
    unfold Nag
    rw [hax3]
    refine ⟨hp0, h16, KWordAt.fresh_of hk01 ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm3.kept hwfC), hF.2.2.2⟩,
      ⟨by rw [hlv3]; exact hadd.1, fun q hq => (hlv3 q).trans ((hadd.2 q hq).trans (hlv1 q)),
        (hlv1 _).symm.trans hadd.3⟩, ?_, ?_, ?_,
      exit_saved hm3 rfl hBm2 hpopC hpops hkeep2, hcf2.kept.trans (hm3.kept hwfC), hm3.df.trans hcf2.df⟩
    · rw [KWordAt.wordN_copy (frame_part hBm1 hBn (Kept.refl _) (o := 72) (n := 4) (by decide) (by decide)).1 hc3]
      unfold wordN
      rw [htag1]
      rfl
    · rw [KWordAt.word_copy (s := 72) (o := 8)
        (frame_part hBm1 hBn (Kept.refl _) (o := 80) (n := 8) (by decide) (by decide)).1 hc3 (by decide)]
      exact hval1
    · refine ((hf01.trans hfr).trans hf3).mono fun q h => ?_
      rcases h with (h | h | h | h) | h
      · exact .inr (.inr h)
      · exact .inl h
      · exact .inr (.inl h)
      · refine .inr (.inr ?_)
        rw [inRange_iff (by omega), eW] at h
        rw [inRange_iff (by omega)]
        omega
      · exact h.elim
  have fr104 : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data →
      writesWithin S [(0, 0, 8), (0, 72, 104)] = true →
      SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 104) := fun hm1 hww => by
    have h := hm1.sameOutside_within hwf hww
    refine h.mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => ?_
    rw [X86.Sym.inRange_iff (hBn.mono (by decide))]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> cases hb' <;> dsimp only at h1 h2 <;> omega
  rcases hpc with hpc | hpc
  · ok_split w660_ok with hdi hsp0 htag hval hww hr
    refine walk_then hp w660 hwf (by walk_ret) hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have htag1 := (hm1.loadSym hwf (r := 0) (o := 72) (n := 4) rfl (by decide) (by decide)).1
    rw [htag] at htag1
    exact cont st1 hpc1 ((hm1.regs .rsp _ hsp0).trans (ptr0 rfl)) ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 72))
      (fr104 hm1 hww) hk1 (hcf.walk hm1 hwf hww (r := 0) (sz := 216) rfl rfl fun q hq hne => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact absurd rfl hne) htag1
      ((hm1.word hwf (r := 0) (sz := 216) rfl rfl (o := 80) (by decide)).trans (by rw [hval]; rfl))
  · ok_split w665_ok with hdi hsp0 htag hval hww hr
    refine walk_then hp w665 hwf (by walk_ret) hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have htag1 := (hm1.loadSym hwf (r := 0) (o := 72) (n := 4) rfl (by decide) (by decide)).1
    rw [htag] at htag1
    exact cont st1 hpc1 ((hm1.regs .rsp _ hsp0).trans (ptr0 rfl)) ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 72))
      (fr104 hm1 hww) hk1 (hcf.walk hm1 hwf hww (r := 0) (sz := 216) rfl rfl fun q hq hne => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact absurd rfl hne) htag1
      ((hm1.word hwf (r := 0) (sz := 216) rfl rfl (o := 80) (by decide)).trans (by rw [hval]; rfl))

end

end X86.Pilot.AHxAa
