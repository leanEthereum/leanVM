module

public import X86.Pilot.FoldReduceEntry

/-!
# `fold_reduce`: the closure, `dispatch`, and the loop's first head

From `__rust_alloc`'s return (`At17`): `wB` writes the closure and calls `dispatch` (`AtCall`; the null trap is
excluded), whose contract over `famG` fills the slots (`slots`); `wC` sets up the combine loop (`Head` at slot 0).
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.Code.F.Stable_parallel_fold_reduce
open X86.End (stackWin)

@[expose] public section

/-- The first `j` slots combined. -/
noncomputable def accE (m : MachineData) (j : Nat) : Option Nat := blocksFirst (predB m) (blockAt (nE m) (nb m)) j

section
variable [AllocModel] [XHost]

/-- **At the combine loop's head** (36), slot `j` next: the slots `0..j` combined in `(R15, R12)`. -/
structure Head (D k : Nat) (m : MachineData) (p : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 36)
  lt : j < nb m
  rsp : rspOf st.data = B0 m + BitVec.ofNat 64 8
  rax : reg st.data .rax = p + BitVec.ofNat 64 (16 * j)
  rbx : reg st.data .rbx = p + BitVec.ofNat 64 (16 * nb m)
  r14 : reg st.data .r14 = p
  acc : Enc (accE m j) (reg st.data .r15) (reg st.data .r12)
  sl : ∀ b, b < nb m → Res m p b st.data.dmem
  cf : CallFrame m (B0 m) (wsA m) st.data
  p0 : p ≠ 0
  own : Fresh m.dmem st.data.dmem p (16 * nb m)
  lvp : live st.data.dmem p = some (16 * nb m)
  lv : ∀ q, q ≠ p → live st.data.dmem q = live m.dmem q
  f : SameOutside m.dmem st.data.dmem (Fr D m)
  cs : reg st.data .rbp = reg m .rbp ∧ reg st.data .r13 = reg m .r13

/-- What `dispatch` writes: the buffer, or its window below `B0`. -/
theorem dXo {D : Nat} {m d : MachineData} {p : BitVec 64} (h : Pre D m) (hA : AtCall D m p d) {q : BitVec 64}
    (hq : famG.out d 0 (nOf d) q) : InRange p (16 * nb m) q := by
  obtain ⟨-, hq⟩ := hq
  rw [slotR_eq h hA, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, (vals h hA).n] at hq
  exact hq

theorem dXw {D : Nat} {m d : MachineData} {p : BitVec 64} (h : Pre D m) (hA : AtCall D m p d) {q : BitVec 64}
    (hq : Win D famG d q) : (rspOf m).toNat - 112 - (D + 2928) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 112 := by
  have hN := nums h
  have zR := hN.zR
  have r8 := hN.r8
  have bN := hN.bN
  unfold Z at zR
  change InRange (stackWin (D + 2928) d) (D + 2928) q at hq
  have hrsp : (rspOf d).toNat = (rspOf m).toNat - 112 := by rw [hA.rsp, bN]
  have hW : (stackWin (D + 2928) d).toNat = (rspOf m).toNat - 112 - (D + 2928) := by
    unfold stackWin
    rw [toNat_below (by rw [hrsp]; lia), hrsp]
  have := inN (by rw [hW]; lia) hq
  rw [hW] at this
  lia

theorem dX {D : Nat} {m d : MachineData} {p : BitVec 64} (h : Pre D m) (hA : AtCall D m p d) {q : BitVec 64}
    (hq : famG.out d 0 (nOf d) q ∨ Win D famG d q) : InRange p (16 * nb m) q ∨ InRange (K D m) (Z D) q := by
  rcases hq with hq | hq
  · exact .inl (dXo h hA hq)
  · have hN := nums h
    have zR := hN.zR
    have kN := hN.kN
    have r8 := hN.r8
    unfold Z at zR kN
    have := dXw h hA hq
    refine .inr ((inRange_iff (x := K D m) (n := Z D) (by rw [kN]; unfold Z; lia)).mpr ?_)
    rw [kN]
    unfold Z
    lia

/-- **From `__rust_alloc`'s return to the loop's first head**: the closure, `dispatch`, the setup. -/
theorem toHead {D k : Nat} (hp : Placed code k) (hd : DispatchSpec D)
    (hG : Spec (Labels.label taskL) GrindTask.Pre GrindTask.Post) {m : MachineData} (h : Pre D m)
    {st : MachineState} (hA : At17 D k m st) :
    Eventually stepX (fun st' ↦ ∃ p, Head D k m p 0 st') st := by
  have hN := nums h
  have zR := hN.zR
  have r8 := hN.r8
  have kN := hN.kN
  have bN := hN.bN
  have nb128 := hN.nb128
  unfold Z at zR kN
  obtain ⟨b0m, b0n, b0g, -⟩ := reg0 h
  have b0nw := b0n
  unfold NoWrap at b0nw
  have hk := hA.cf.kept
  let E := Env.ofMachine st.data [(B0 m, 120)] (fun _ ↦ 0) (Host.addrOf (k + 33)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S17 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wB_ok with b_di b_si b_dx b_sp b_14 b_k b40 b48 b56 b64 b72 b_ww b_rg
  refine walk_then hp wB hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
  · -- The null trap: excluded.
    exfalso
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rax) (reg st.data .rax))
      (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h1
    exact hA.rax h1
  -- At `dispatch`'s call.
  have hW : ∀ o, o + 8 ≤ 120 → word st4.data.dmem (B0 m + BitVec.ofNat 64 o) = (loadSym wB.S1.mem 0 o 8).eval E :=
    fun o ho ↦ hm4.word hwf (r := 0) (sz := 120) (by rw [b_rg]; rfl) rfl ho
  have hk4 : Kept st.data.dmem st4.data.dmem := hm4.kept hwf
  have hf4 : SameOutside st.data.dmem st4.data.dmem (InRange (B0 m + BitVec.ofNat 64 0) (80 - 0)) :=
    hm4.sameOutside_range hwf b_ww (r := 0) (sz := 120) (lo := 0) (hi := 80) rfl (b0n.mono (by decide))
      (by decide)
  rw [BitVec.add_zero, Nat.sub_zero] at hf4
  have b80 : Apart base size (B0 m) 80 := (b0g.mono (m := 80) (by decide) (Nat.le_refl _)).symm
  have n80 : NoWrap (B0 m) 80 := b0n.mono (by decide)
  have hlv4 : ∀ q, live st4.data.dmem q = live st.data.dmem q :=
    live_eq hf4 fun i hi ↦ not_inRange_of_apart b80 base_nw n80 hi
  have hown := hA.own
  have cf4 : CallFrame m (B0 m) (wsA m) st4.data :=
    hA.cf.walk hm4 hwf b_ww (r := 0) (sz := 120) rfl rfl fun q hq hne ↦ by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl <;> exact absurd rfl hne
  have hfK : ∀ q, InRange (B0 m) 80 q → InRange (K D m) (Z D) q := fun q hq ↦ by
    have := inN n80 hq
    refine (inRange_iff (x := K D m) (n := Z D) (by rw [kN]; unfold Z; lia)).mpr ?_
    rw [kN]
    unfold Z
    lia
  have hz := h.z32
  have hA4 : AtCall D m (reg st.data .rax) st4.data := by
    refine ⟨(hm4.regs .rsp _ b_sp).trans (ptr0 rfl), (hm4.regs .rdi _ b_di).trans hA.r15,
      (hm4.regs .rdx _ b_dx).trans (eval_ptr rfl 40), (hW 48 (by decide)).trans ((congrArg (Sym.eval E) b48).trans
      (eval_ptr rfl 16)), (hW 56 (by decide)).trans ((congrArg (Sym.eval E) b56).trans (eval_ptr rfl 32)),
      (hW 64 (by decide)).trans ((congrArg (Sym.eval E) b64).trans (eval_ptr rfl 24)),
      (hW 72 (by decide)).trans (congrArg (Sym.eval E) b72), cf4, hA.rax,
      ⟨hown.1, hown.2.1, hown.2.2.1.of_kept hk4, hown.2.2.2⟩, (hlv4 _).trans hA.lvp,
      fun q hq ↦ (hlv4 q).trans (hA.lv q hq), (hA.f.trans hf4).mono fun q hq ↦ ?_,
      hm4.df.trans (hA.cf.df.trans h.df)⟩
    rcases hq with hq | hq
    · exact hq
    · exact .inl (hfK q hq)
  have hcall : callOf st4.data = Labels.label taskL := by
    unfold callOf
    rw [show reg st4.data .rsi = _ from hm4.regs .rsi _ b_si]
    have e : (Sym.un .trunc .W32 (.label taskL)).eval E = (Labels.label taskL).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (Labels.label taskL).toBitVec).toNat = _
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    rw [e]
    rfl
  -- The frame's words miss `dispatch`'s writes.
  have hX : ∀ w ∈ wsA m, ∀ j < 8, ¬ (famG.out st4.data 0 (nOf st4.data) (B0 m + BitVec.ofNat 64 w.1 +
      BitVec.ofNat 64 j) ∨ Win D famG st4.data (B0 m + BitVec.ofNat 64 w.1 + BitVec.ofNat 64 j)) := by
    intro w hw j hj hx
    have ho := wsA_le w hw
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx
    · exact RustAlloc.not_fresh hown (b0m _ (by omega)) (dXo h hA4 hx)
    · have := dXw h hA4 hx
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega
  refine dispatch_step hd famG cf4 hpc4 (preD h hA4 hG hcall) hX fun st5 hpc5 hsp5 hq5 hcf5 hcs5 ↦ ?_
  -- After `dispatch`: the setup.
  have hfK5 : SameOutside m.dmem st5.data.dmem (Fr D m) := (hA4.f.trans hq5.2.1).mono fun q hq ↦ by
    rcases hq with hq | hq
    · exact hq
    · rcases dX h hA4 hq with hq | hq
      · exact .inr (.inr (fresh_none hown hq))
      · exact .inl hq
  have hlv5 : ∀ q, live st5.data.dmem q = live st4.data.dmem q := live_eq hq5.2.1 fun i hi hx ↦ by
    rcases dX h hA4 hx with hx | hx
    · exact not_inRange_of_apart hown.2.2.2.symm base_nw hown.1 hi hx
    · have hw := h.wNw
      have hg := h.wG
      have bg := base_nw (self := ‹AllocModel›)
      unfold NoWrap at hw bg
      unfold Apart at hg
      have := (inRange_iff (x := K D m) (n := Z D) (by unfold Z at hw ⊢; lia)).mp hx
      rw [toNat_add_ofNat _ _ (by lia)] at this
      unfold Z at hg this
      lia
  have hk5 : Kept m.dmem st5.data.dmem := hcf5.kept
  let E5 := Env.ofMachine st5.data [(B0 m, 120)] (fun _ ↦ 0) 0
  have hwf5 : E5.WF := Env.wf_of ⟨⟨b0m.of_kept hk5, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hsp5' : rspOf st5.data = B0 m + BitVec.ofNat 64 8 := by rw [hsp5, hA4.rsp]
  have hm5 : Match E5 S33 st5.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp5'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wC_ok with c_ax c_15 c_bx c_sp c_k c_mem c_rg
  refine walk_then hp wC hwf5 (by walk_ret) hpc5 hm5 ⟨fun st6 ⟨hm6, _, hpc6⟩ ↦ .done _ ?_, trivial⟩
  have hd6 : st6.data.dmem = st5.data.dmem := Match.dmem_eq hm6 hwf5 c_mem
  have h14 : st5.data.regs.get64 .r14 = reg st.data .rax :=
    (hcs5 .r14 rfl).trans ((hm4.regs .r14 _ b_14))
  have hbx : st5.data.regs.get64 .rbx = BitVec.ofNat 64 (16 * nb m) :=
    (hcs5 .rbx rfl).trans ((keepR hm4 b_k (by simp)).trans hA.rbx)
  have sl := slots h hA4 hq5.1
  refine ⟨reg st.data .rax, hpc6, Nat.lt_of_lt_of_le (by decide) hN.nb1, (hm6.regs .rsp _ c_sp).trans (eval_ptr rfl 8),
    (hm6.regs .rax _ c_ax).trans (h14.trans (by rw [Nat.mul_zero, BitVec.add_zero])), ?_,
    (keepR hm6 c_k (by simp)).trans h14, ?_, fun b hb ↦ hd6 ▸ sl b hb,
    ⟨fun w hw ↦ hd6 ▸ hcf5.words w hw, hm6.df.trans hcf5.df, hd6 ▸ hcf5.kept⟩, hA.rax,
    ⟨hown.1, hown.2.1, hd6 ▸ (hown.2.2.1.of_kept hk4).of_kept hq5.2.2.2.1, hown.2.2.2⟩,
    by rw [hd6, hlv5, hlv4]; exact hA.lvp, fun q hq ↦ by rw [hd6, hlv5, hlv4]; exact hA.lv q hq, hd6 ▸ hfK5,
    (keepR hm6 c_k (by simp)).trans ((hcs5 .rbp rfl).trans ((keepR hm4 b_k (by simp)).trans hA.cs.1)),
    (keepR hm6 wC_r13 (by simp)).trans ((hcs5 .r13 rfl).trans ((keepR hm4 wB_r13 (by simp)).trans hA.cs.2))⟩
  · refine (hm6.regs .rbx _ c_bx).trans ?_
    show BinOp.apply .add .W64 (st5.data.regs.get64 .r14) (st5.data.regs.get64 .rbx) = _
    rw [h14, hbx]
    simp only [BinOp.apply, low_W64, ext_W64]
  · refine ⟨(hm6.regs .r15 _ c_15).trans rfl, fun i hi ↦ ?_⟩
    cases hi

end

end

end X86.Pilot.FoldReduce
