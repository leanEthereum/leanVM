module

public import X86.Pilot.NC39DLeaf

/-!
# `eq_sums`' fold block task: a column's turn, the skip and the first term

The leaves of `w135` at 132 (the column ends at or before `z0`: `skipLeaf`) and at 160 (`termLeaf`), from the
walk's decided facts and its conditions.
-/

namespace X86.Pilot.NC39DLeaves

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model
open X86.Pilot.NC39DKit X86.Pilot.NC39DKeep X86.Pilot.NC39DEnv X86.Pilot.NC39DWalks X86.Pilot.NC39DLeaf

@[expose] public section

theorem regs_of {S : SState} {l : List (Reg64 × Sym)} (h : regsAre S l = true) {q : Reg64} {s : Sym}
    (hq : (q, s) ∈ l) : S.reg q = some s := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

theorem mem_of {S : SState} {r : Nat} {l : List (Nat × Sym)} (h : memIs S r l = true) {o : Nat} {s : Sym}
    (hq : (o, s) ∈ l) : loadSym S.mem r o 8 = s := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

theorem kps_of {S : SState} {qs : List Reg64} (h : kps S qs = true) {q : Reg64} (hq : q ∈ qs) :
    S.reg q = some (.reg q) := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

variable [AllocModel] [XHostV]

omit [AllocModel] in
/-- The frame's registers after a walk that leaves them. -/
theorem rg_of {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hr : R[0]? = some (G m, 336)) (h : regsAre S ptrs = true) : Rg m st.data := by
  have hR : (Env.ofMachine d R vars ret).regions[0]? = some (G m, 336) := hr
  exact ⟨(hm.regs .rsp _ (regs_of h (by simp [ptrs]))).trans (eval_ptr hR 16),
    (hm.regs .r12 _ (regs_of h (by simp [ptrs]))).trans (eval_ptr hR 264),
    (hm.regs .r13 _ (regs_of h (by simp [ptrs]))).trans (eval_ptr hR 80)⟩

/-- **The column ends at or before `z0`**: back to the test at `t + 1`. -/
theorem skipLeaf {k : Nat} {m : MachineData} (hpre : Pre m) {b i h t : Nat} {p : BitVec 64} {st st1 : MachineState}
    (hT : T135 k m b i h t p st) {ret : BitVec 64} {S : SState}
    (hm1 : Match (Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret) S st1.data)
    (hS : (kps S [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] && regsAre S ptrs &&
      regsAre S [(.rbx, .bin .add .W64 (.reg .rbx) (.lit 1)), (.rax, .bin .add .W64 (.lit 16) (.reg .rax))] &&
      S.mem == [] && S.regions == [336, 16, 24, 24, 16]) = true)
    (hc : (SBool.or (.cmp .ult .W64 (.load 1 8 8) (.reg .r9)) (.cmp .eq .W64 (.load 1 8 8) (.reg .r9))).eval
      (Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret) = true)
    (hpc : st1.pc = Host.addrOf (k + 132)) : T132 k m b i h (t + 1) p st1 := by
  have hcH := hT.tc.hc
  have hK := hcH.rw.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hK.lt
  have ht : t < colL m := Nat.lt_of_lt_of_le hT.t2 (Nat.min_le_left _ _)
  have hh : h < hiL m := Nat.lt_of_lt_of_le hcH.hlt (h1_le m i)
  have hwf := env135 hpre hK.bs.cf.kept ht hh ret
  obtain ⟨-, -, l18, -, -, -, -, -, -⟩ := ld135 hpre hb hK.bs ht hh ret
  ok_split hS with hkp hpt hrg hmem hreg
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hsk := skip_eval (E := Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret) l18 hT.tc.r9
  rw [hsk] at hc
  have hle : clt m t ≤ z0 m h := of_decide_eq_true hc
  have hrg1 : Rg m st1.data := rg_of hm1 rfl hpt
  have kr : ∀ q ∈ [Reg64.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14],
      st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => hm1.regs q _ (kps_of hkp hq)
  have hTc := hT.tc
  refine ⟨hpc, ⟨hc_eq hpre hd hm1.df hrg1 hcH, by unfold fwd; rw [hd]; exact hTc.w216,
    (kr .rdi (by simp)).trans hTc.rdi, (kr .rbp (by simp)).trans hTc.rbp, (kr .r8 (by simp)).trans hTc.r8,
    (kr .r9 (by simp)).trans hTc.r9, (kr .r10 (by simp)).trans hTc.r10, (kr .r11 (by simp)).trans hTc.r11,
    (kr .rsi (by simp)).trans hTc.rsi, (kr .r14 (by simp)).trans hTc.r14, ?_, ?_⟩, hT.t2,
    (kr .rdx (by simp)).trans hT.rdx, ?_⟩
  · rw [hm1.regs .rbx _ (regs_of hrg (s := .bin .add .W64 (.reg .rbx) (.lit 1)) (by simp))]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
    rw [hTc.rbx, addN]
  · rw [hd]
    exact vt_succ0 hTc.vals (term_skip hle)
  · rw [hm1.regs .rax _ (regs_of hrg (s := .bin .add .W64 (.lit 16) (.reg .rax)) (by simp))]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rax) = _
    rw [hT.rax, add_eq, BitVec.add_comm, BitVec.sub_add_cancel, show 16 * (t + 1) = 16 * t + 16 by omega,
      BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

/-- `skipLeaf`'s walk writes no memory. -/
theorem skip_dmem {k : Nat} {m : MachineData} (hpre : Pre m) {b i h t : Nat} {p : BitVec 64} {st st1 : MachineState}
    (hT : T135 k m b i h t p st) {ret : BitVec 64} {S : SState}
    (hm1 : Match (Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret) S st1.data)
    (hS : (kps S [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] && regsAre S ptrs &&
      regsAre S [(.rbx, .bin .add .W64 (.reg .rbx) (.lit 1)), (.rax, .bin .add .W64 (.lit 16) (.reg .rax))] &&
      S.mem == [] && S.regions == [336, 16, 24, 24, 16]) = true) : st1.data.dmem = st.data.dmem := by
  have hcH := hT.tc.hc
  have hK := hcH.rw.bk
  have ht : t < colL m := Nat.lt_of_lt_of_le hT.t2 (Nat.min_le_left _ _)
  have hh : h < hiL m := Nat.lt_of_lt_of_le hcH.hlt (h1_le m i)
  have hwf := env135 hpre hK.bs.cf.kept ht hh ret
  ok_split hS with hkp hpt hrg hmem hreg
  exact hm1.dmem_eq hwf hmem

end

end X86.Pilot.NC39DLeaves
