module

public import X86.Pilot.NodeAggSort1
public import X86.Pilot.NodeAggWalksSort
import all X86.Pilot.NodeAggWalksSort
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the sort check's walks `wT180`, `wT180e`, `wT187`

`step180`: list `s` (0 or 24) read, to 187; both done (`s = 48`), back to 174 (`wT180e`, no region). `step187`: a
list of fewer than two claims left done, to 180; else pair `t`'s compare, to 198.
-/

namespace X86.Pilot.NodeAggSort

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc : Nat} {m : MachineData}

omit [XHost] in
/-- `SBase` through a walk that keeps the memory, RSP, DF and the registers it names. -/
theorem SBase.next {j : Nat} {d0 : MachineData} {st st1 : MachineState} (h : SBase K m j d0 st)
    (hm : st1.data.dmem = st.data.dmem) (hsp : rspOf st1.data = rspOf st.data) (hdf : st1.data.df = st.data.df)
    (hk : ∀ q ∈ [Reg64.rax, .rcx, .rdx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q) :
    SBase K m j d0 st1 :=
  ⟨body_same h.bd hm hsp hdf, hm.trans h.mem, h.inv, h.lt, (hk .rax (by simp)).trans h.rax,
    (hk .r12 (by simp)).trans h.r12, (hk .r13 (by simp)).trans h.r13, (hk .r14 (by simp)).trans h.r14,
    (hk .r15 (by simp)).trans h.r15, (hk .rcx (by simp)).trans h.rcx, (hk .rdx (by simp)).trans h.rdx⟩

/-- The frame's environment alone. -/
abbrev E0 (k p : Nat) (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(R0 m, 1424)] (fun _ => 0) (Host.addrOf (k + p)).toBitVec

/-- **A pair's compare or a list done** (`wT187`). -/
theorem step187 (hp : Placed code k) (hpre : Pre K Kc F m) {j : Nat} {d0 : MachineData} {s t : Nat}
    {st : MachineState} (hA : A187 k K m j d0 s t st) :
    Eventually stepX (fun st' => A180 k K m j d0 (s + 24) st' ∨ A198 k K m j d0 s t 0 0 st') st := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hB := hA.bs.bd
  have hR := r0_map hpre hB.ko
  have hal := hpre.al
  have hv := (hA.bs.inv.2.2.ls.vec j hA.bs.lt s (by rcases hA.s2 with rfl | rfl <;> simp)).1
  have hcap := hv.capOk
  have hle := hv.le
  have hN : cN m d0 j s < 2 ^ 58 := by
    unfold cN Lp; unfold capAt at hcap hle; unfold lenAt at hle ⊢; omega_only [hcap, hle]
  have htl := hA.tl
  let E := E0 k 187 m st
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hm : Match E T187 st.data := by match_with using [T187] [hrsp] [hr, hal, h1, h2]
  have hr8 := hA.r8
  ok_split wT187_ok with k0 r80 sp0 m0 k1 r81 r91 r101 r111 sp1 m1
  walk_open hp wT187 hwf hA.pc hm [hr8] [hN, htl] as st1 hm1 hc1 hpc1
  · have hsp1 : rspOf st1.data = rspOf st.data := (reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans hrsp.symm)
    refine .done _ (.inl ⟨hpc1, hA.bs.next (hm1.dmem_eq hwf m0) hsp1 hm1.df fun q hq => reg_all hm1 k0 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp), ?_, ?_⟩)
    · rcases hA.s2 with rfl | rfl <;> simp
    · rw [reg_of hm1 r80]; exact hA.rsi
  · have ht2 : t + 1 < cN m d0 j s := by leaf_only hc1 [hr8] [hN, htl]
    have hsp1 : rspOf st1.data = rspOf st.data := (reg_of hm1 sp1).trans ((eval_ptr rfl 32).trans hrsp.symm)
    refine .done _ (.inr ⟨hpc1, hA.bs.next (hm1.dmem_eq hwf m1) hsp1 hm1.df fun q hq => reg_all hm1 k1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp), hA.s2,
      (reg_all hm1 k1 (q := .rsi) (by simp)).trans hA.rsi, ht2, ?_,
      (reg_all hm1 k1 (q := .rdi) (by simp)).trans hA.rdi, Nat.zero_le _, Nat.zero_le _, ?_, ?_, ?_,
      fun i hi => absurd hi (by omega)⟩)
    · rw [reg_of hm1 r81]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r8) (BitVec.ofNat 64 1) = _
      rw [hr8, subN (by omega_only [ht2])]
    · rw [reg_of hm1 r91]
      show st.data.regs.get64 .rdi = _
      rw [hA.rdi]
      rfl
    · rw [reg_of hm1 r101]; rfl
    · rw [reg_of hm1 r111]; rfl

end

end X86.Pilot.NodeAggSort
