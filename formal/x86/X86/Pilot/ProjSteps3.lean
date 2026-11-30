module

public import X86.Pilot.ProjSteps2
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: from `__rust_alloc`'s return to the join

`w63`: the parts' buffer to R15, `Sequences` back to R8, the capacity stored; the null trap refuted (`step63`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project
open X86.Pilot.ProjWalks

@[expose] public section

/-- A word of a walk's table. -/
theorem wAt [Labels] {d : DataMem} {B : BitVec 64} {E : Env} {tbl : List (Nat × Sym)}
    (h : WordsAt d B (tbl.map fun p => (p.1, p.2.eval E))) {o : Nat} {s : Sym} (hs : (o, s) ∈ tbl) :
    word d (B + BitVec.ofNat 64 o) = s.eval E :=
  h _ (List.mem_map.mpr ⟨(o, s), hs, rfl⟩)

section
variable [AllocModel] [XHost]

/-- **From `__rust_alloc`'s return to the join.** -/
theorem step63 {D k : Nat} {X : PIx} (hp : Placed code k) {m : MachineData} (h : Pre D X m) {st : MachineState}
    (hA : A63 D k X m st) : Eventually stepX (A72 D k X m) st := by
  obtain ⟨b0m, b0n, -, -, -⟩ := reg0 h
  have hk := hA.fx.cf.kept
  let E := Env.ofMachine st.data [(B m, 168)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := hA.fx.rsp
  have hm : Match E S63 st.data := by match_with using [S63] [hrsp] []
  ok_split w63_ok with c_k c_sp c_8 c_15 c_ld c_ww c_rg
  walk_open hp w63 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rax) (E.regs .rax)) (BitVec.ofNat 64 0) =
      true := hc1.1
    rw [andZ, eqN, decide_eq_true_eq] at c1
    exact hA.rax (BitVec.eq_of_toNat_eq c1)
  · have hww : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) (16 - 8)) :=
      hm1.sameOutside_range hwf c_ww (r := 0) (sz := 168) (lo := 8) (hi := 16) rfl (b0n.mono (by decide))
        (by decide)
    obtain ⟨hf1, hl1⟩ := fx_walk h (by decide) hA.fx.f hA.fx.lv hww
    have hcf := hA.fx.cf.walk hm1 hwf c_ww (r := 0) (sz := 168) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      subst hq
      exact absurd rfl hne
    have hW := words_walk hm1 hwf (r := 0) (sz' := 168) (by rw [c_rg]; rfl) rfl s63_ok
    have e15 : st1.data.regs.get64 .r15 = st.data.regs.get64 .rax := reg_of hm1 c_15
    have hlv : ∀ p, live st1.data.dmem p = live st.data.dmem p := live_eq hww fun i hi hx =>
      notK h hi (inK0 h (by decide) hx)
    refine .done _ ⟨hpc1, ⟨(reg_of hm1 c_sp).trans (eval_ptr rfl 8), ⟨fun w hw => ?_, hcf.df, hcf.kept⟩, hf1, hl1⟩,
      fun _ => ?_, (reg_all hm1 c_k (by simp)).trans hA.rbx, (reg_all hm1 c_k (by simp)).trans hA.rbp,
      (reg_all hm1 c_k (by simp)).trans hA.r13, (reg_all hm1 c_k (by simp)).trans hA.r12,
      (reg_all hm1 c_k (by simp)).trans hA.r14, (reg_of hm1 c_8).trans hA.r15⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact (wAt (o := 8) (s := .reg .r14) hW (by simp)).trans hA.r14
      · exact hcf.words w hw
    · rw [e15, hlv]
      exact ⟨hA.rax, ⟨hA.own.1, hA.own.2.1, hA.own.2.2.1.of_kept (hm1.kept hwf), hA.own.2.2.2⟩, hA.lvp⟩

end

end

end X86.Pilot.Proj
