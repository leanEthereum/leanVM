module

public import X86.Pilot.ApplyHintOomWalks
public import X86.Pilot.ApplyHintSpec
public import X86.Pilot.KWordAt

/-!
# `cpu::execute::apply_hint`, the shared `Fault::OutOfMemory` tail

The frame's geometry under `Stk 224` (`nats`, `frame_ok`, `inW`, `wnat`), the exit's callee-saved registers
(`exit_regs`), and the tail every arm reaches when a cell index passes `MAX_CELLS` (`.L_6`, directive 695): tag 6 at
frame offset 72, `fault` boxes the 56 bytes, the box returned through the pops (`oom`, postcondition `Oom`).
-/

namespace X86.Pilot.ApplyHint

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

variable [AllocModel]

theorem nats {m : MachineData} (hs : Stk 224 m) :
    (R 208 m).toNat = (rspOf m).toNat - 208 ∧ (W 224 m).toNat = (rspOf m).toNat - (stack + 224) ∧
      stack + 224 ≤ (rspOf m).toNat ∧ (W 224 m).toNat + (stack + 232) ≤ 2 ^ 64 := by
  have := hs.sp
  have w := hs.wNw
  unfold NoWrap at w
  exact ⟨toNat_below (by omega), toNat_below (by omega), this, w⟩

theorem frame_ok {m : MachineData} (hs : Stk 224 m) : Mapped m.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 := by
  obtain ⟨hR, hW, h0, w⟩ := nats hs
  exact part_ok hs.wMap hs.wNw (Kept.refl _) (by omega) (by omega)

/-- A byte of the frame below the return address is a byte of the stack below it. -/
theorem inW {m : MachineData} (hs : Stk 224 m) {o n : Nat} (h : o + n ≤ 208) {q : BitVec 64}
    (hq : InRange (R 208 m + BitVec.ofNat 64 o) n q) : InRange (W 224 m) (stack + 224) q := by
  obtain ⟨hR, hW, h0, w⟩ := nats hs
  have e := frame_nat (frame_ok hs).2 (o := o) (by omega)
  rw [inRange_iff (by omega)] at hq
  rw [inRange_iff (by omega)]
  omega

theorem inW0 {m : MachineData} (hs : Stk 224 m) {n : Nat} (h : n ≤ 208) {q : BitVec 64}
    (hq : InRange (R 208 m) n q) : InRange (W 224 m) (stack + 224) q :=
  inW hs (o := 0) (n := n) (by omega) (by rwa [BitVec.add_zero])

/-- A caller's word, as a number. -/
theorem wnat {m : MachineData} (hs : Stk 224 m) {p : Nat × BitVec 64} (hp : p ∈ ws m) {j : Nat} (hj : j < 8) :
    (R 208 m + BitVec.ofNat 64 (p.1 + j)).toNat = (rspOf m).toNat - 208 + p.1 + j ∧ 160 ≤ p.1 ∧ p.1 ≤ 208 := by
  have ho : 160 ≤ p.1 ∧ p.1 ≤ 208 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨hR, -, h0, -⟩ := nats hs
  rw [frame_nat (frame_ok hs).2 (o := p.1 + j) (by omega), hR]
  exact ⟨by omega, ho⟩

/-- The registry misses the stack below the return address. -/
theorem base_out {m : MachineData} (hs : Stk 224 m) : ∀ i < size, ¬InRange (W 224 m) (stack + 224)
    (base + BitVec.ofNat 64 i) := fun _ hi =>
  not_inRange_of_apart (hs.wG.mono (by omega) (Nat.le_refl _)).symm base_nw (hs.wNw.mono (by omega)) hi

omit [AllocModel] in
/-- The exit's callee-saved registers: all six popped from the caller's words. -/
theorem exit_regs {m d : MachineData} {B : BitVec 64} (hcf : CallFrame m B (ws m) d) :
    (∀ p ∈ pushes, p.2 + 8 ≤ 216 ∧ word d.dmem (B + BitVec.ofNat 64 p.2) = reg m p.1) ∧
      ∀ q, calleeSaved q = true → q ∉ pushes.map Prod.fst → reg d q = reg m q := by
  refine ⟨fun p hp => ?_, fun q hq hn => ?_⟩
  · simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pushes]) hn

/-- After the `Fault::OutOfMemory` tail from `d`: the box at RAX, a fresh 16-byte aligned block of 56 bytes in the
registry with tag 6; every byte outside it, the registry and the stack below the return address as in `d`; the
callee-saved registers as at the entry `m`. -/
def Oom (m d d' : MachineData) : Prop :=
  reg d' .rax ≠ 0 ∧ (reg d' .rax).toNat % 16 = 0 ∧ Fresh d.dmem d'.dmem (reg d' .rax) 56 ∧
    Adds d.dmem d'.dmem (reg d' .rax) 56 ∧ wordN d'.dmem (reg d' .rax) 4 = BitVec.ofNat 64 6 ∧
    SameOutside d.dmem d'.dmem (fun q => InRange (reg d' .rax) 56 q ∨ InRange base size q ∨
      InRange (W 224 m) (stack + 224) q) ∧ Saved m d'

/-- A fresh block of 56 bytes at `b` with tag `t`, in the registry; every byte outside it, the registry and the stack
below the return address as at the entry. -/
def BoxAt (m d : MachineData) (b : BitVec 64) (t : Nat) : Prop :=
  b ≠ 0 ∧ b.toNat % 16 = 0 ∧ Fresh m.dmem d.dmem b 56 ∧ Adds m.dmem d.dmem b 56 ∧
    wordN d.dmem b 4 = BitVec.ofNat 64 t ∧
    SameOutside m.dmem d.dmem (fun q => InRange b 56 q ∨ InRange base size q ∨ InRange (W 224 m) (stack + 224) q)

/-- The tail's box against the entry, the memory before the tail changed only below the return address. -/
theorem Oom.box {m d d' : MachineData} (hs : Stk 224 m) (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (InRange (W 224 m) (stack + 224))) (h : Oom m d d') :
    BoxAt m d' (reg d' .rax) 6 := by
  obtain ⟨h0, h16, hF, hA, h6, hfr, -⟩ := h
  have hl : ∀ q, live d.dmem q = live m.dmem q := live_eq hf (base_out hs)
  exact ⟨h0, h16, KWordAt.fresh_of hk hF, ⟨hA.1, fun q hq => (hA.2 q hq).trans (hl q), (hl _).symm.trans hA.3⟩, h6,
    (hf.trans hfr).mono fun q h => h.elim (fun h => .inr (.inr h)) id⟩

variable [XHostV]

/-- **The `Fault::OutOfMemory` tail**: from `.L_6`, RSP 8 into the frame with the caller's words, the machine returns
with the box (`Oom`). -/
theorem oom {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hs : Stk 224 m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 695)) (hsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8)
    (hcf : CallFrame m (R 208 m) (ws m) st.data) :
    Eventually (stepX) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      Oom m st.data st'.data) st := by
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
  ok_split wO_ok with hdi hsp0 htag hww hr
  refine walk_then hp wO hwf (by walk_ret) hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hsp1 : rspOf st1.data = R 208 m := (hm1.regs .rsp _ hsp0).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = R 208 m + BitVec.ofNat 64 72 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 72)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 76) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 216) (lo := 0) (hi := 76) rfl (hBn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hBm1 : Mapped st1.data.dmem (R 208 m) 216 := hBm.of_kept hk1
  have hcf1 : CallFrame m (R 208 m) (ws m) st1.data :=
    hcf.walk hm1 hwf hww (r := 0) (sz := 216) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact absurd rfl hne
  have htag1 := (hm1.loadSym hwf (r := 0) (o := 72) (n := 4) rfl (by decide) (by decide)).1
  rw [htag] at htag1
  have eW : (W 16 st1.data).toNat = (rspOf m).toNat - 208 - (stack + 16) := by
    unfold W
    rw [hsp1, toNat_below (by omega), hR]
  have e72 : (R 208 m + BitVec.ofNat 64 72).toNat = (rspOf m).toNat - 136 := by
    rw [frame_nat hBn (o := 72) (by decide), hR]
    omega
  have hWp : Mapped st1.data.dmem (W 16 st1.data) (stack + 24) ∧ NoWrap (W 16 st1.data) (stack + 24) :=
    part_ok hs.wMap hs.wNw (hcf.kept.trans hk1) (by omega) (by omega)
  have hP : ExecFault.Pre st1.data := by
    refine ⟨⟨by rw [hsp1, hR]; omega, hWp.1, hWp.2, ?_, hm1.df.trans (hcf.df.trans hs.df)⟩, ?_, ?_, ?_, ?_⟩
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
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    live_eq (hf1.mono fun q h => inW0 hs (by decide) h) (base_out hs)
  have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf3 fun _ _ h => h
  obtain ⟨hpops, hkeep2⟩ := exit_regs hcf2
  refine ⟨exit_ret (r := 0) rfl hBm2 (o := 208) (by decide) (hcf2.word_at (by simp [ws])) hpc3,
    exit_rsp hm3 rfl hspC (k := 216) (by rw [← r_add 208 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
  unfold Oom
  rw [hax3]
  refine ⟨hp0, h16, KWordAt.fresh_of hk1 ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm3.kept hwfC), hF.2.2.2⟩,
    ⟨by rw [hlv3]; exact hadd.1, fun q hq => (hlv3 q).trans ((hadd.2 q hq).trans (hlv1 q)),
      (hlv1 _).symm.trans hadd.3⟩, ?_, ?_,
    exit_saved hm3 rfl hBm2 hpopC hpops hkeep2, hcf2.kept.trans (hm3.kept hwfC), hm3.df.trans hcf2.df⟩
  · rw [KWordAt.wordN_copy (frame_part hBm1 hBn (Kept.refl _) (o := 72) (n := 4) (by decide) (by decide)).1 hc3]
    unfold wordN
    rw [htag1]
    rfl
  · refine ((hf1.trans hfr).trans hf3).mono fun q h => ?_
    rcases h with (h | h | h | h) | h
    · exact .inr (.inr (inW0 hs (by decide) h))
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ?_)
      rw [inRange_iff (by omega), eW] at h
      rw [inRange_iff (by omega)]
      omega
    · exact h.elim

end

end X86.Pilot.ApplyHint
