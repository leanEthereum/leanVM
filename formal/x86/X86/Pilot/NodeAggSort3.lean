module

public import X86.Pilot.NodeAggSort2
import all X86.Pilot.NodeAggWalksSort
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the sort check's walks from 180

`step180`: list `s` (0 or 24) read, to 187. `step180e`: both lists done, back to 174 with child `j + 1` next
(`l174_next`).
-/

namespace X86.Pilot.NodeAggSort

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc : Nat} {m : MachineData}

omit [XHost] in
/-- `L174` at the next element, over the memory and registers of the machine at 174. -/
theorem l174_next {j : Nat} {d0 d : MachineData} (h : L174 m j d0) (hm : d.dmem = d0.dmem)
    (hax : d.regs.get64 .rax = d0.regs.get64 .rax) (h12 : d.regs.get64 .r12 = d0.regs.get64 .r12)
    (h13 : d.regs.get64 .r13 = d0.regs.get64 .r13) (h14 : d.regs.get64 .r14 = d0.regs.get64 .r14)
    (h15 : d.regs.get64 .r15 = d0.regs.get64 .r15) (hdx : d.regs.get64 .rdx = lvA (Lp m d0) (j + 1) 0) :
    L174 m (j + 1) d := by
  obtain ⟨-, a, b, c, e, f, g, i, l, n, o⟩ := h
  refine ⟨?_, ?_, h12.trans b, h13.trans c, h14.trans e, h15.trans f, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hm]
  · rw [hdx]; simp [lvA, Lp]
  · exact hax.trans a
  all_goals assumption

/-- **Both lists done** (`wT180e`): back at 174, child `j + 1` next. -/
theorem step180e (hp : Placed code k) (hpre : Pre K Kc F m) {j : Nat} {d0 : MachineData} {st : MachineState}
    (hA : A180 k K m j d0 48 st) : Eventually stepX (At k K m 174 (ISort m (j + 1))) st := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hb := hA.bs
  have hR := r0_map hpre hb.bd.ko
  have hal := hpre.al
  let E := NodeAggSort.E0 k 180 m st
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hb.bd.rsp.trans (r0_g m).symm
  have hm : Match E T180e st.data := by match_with using [T180e] [hrsp] [hr, hal, h1, h2]
  have hr8 := hA.r8
  ok_split wT180e_ok with k0 sp0 m0
  walk_open hp wT180e hwf hA.pc hm [hr8] [] as st1 hm1 hc1 hpc1
  rotate_left
  · exfalso
    have h := hc1
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, eqN] at h
    simp at h
    exact h (by rw [show E.regs .r8 = st.data.regs.get64 .r8 from rfl, hr8]; rfl)
  have hsp1 : rspOf st1.data = rspOf st.data := (reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans hrsp.symm)
  have hmem : st1.data.dmem = d0.dmem := (hm1.dmem_eq hwf m0).trans hb.mem
  have hk : ∀ q ∈ [Reg64.rax, .rdx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 k0 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hj := hb.lt
  have hI := hb.inv
  refine .done _ ⟨hpc1, body_same hb.bd (hm1.dmem_eq hwf m0) hsp1 hm1.df, by rw [nC_eq]; omega, fun i hi => ?_,
    l174_next hI.2.2 hmem ((hk _ (by simp)).trans hb.rax) ((hk _ (by simp)).trans hb.r12)
      ((hk _ (by simp)).trans hb.r13) ((hk _ (by simp)).trans hb.r14) ((hk _ (by simp)).trans hb.r15)
      ((hk _ (by simp)).trans hb.rdx)⟩
  have hc : childOf m i ∈ (inOf m).children := by
    simp only [inOf, List.mem_map, List.mem_range]; exact ⟨i, by omega, rfl⟩
  have := ok_sorted hpre.ok _ hc
  rw [this.1, this.2]; rfl

/-- **List `s` read** (`wT180`, `s` 0 or 24): to 187, pair 0 next. -/
theorem step180 (hp : Placed code k) (hpre : Pre K Kc F m) {j : Nat} {d0 : MachineData} {s : Nat}
    {st : MachineState} (hA : A180 k K m j d0 s st) (hs : s = 0 ∨ s = 24) :
    Eventually stepX (A187 k K m j d0 s 0) st := by
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hb := hA.bs
  have hB := hb.bd
  have hj := hb.lt
  have hn16 := nch_le hpre
  have hl : Blk m d0.dmem (Lp m d0) (48 * nCh m) := hb.inv.2.2.blk (by omega)
  have hR := r0_map hpre hB.ko
  have hal := hpre.al
  have hs2 : s ≤ 24 := by omega
  have hln := hl.nw
  unfold NoWrap at hln
  have hBj : (Lp m d0 + BitVec.ofNat 64 (48 * j + s)).toNat = (Lp m d0).toNat + (48 * j + s) :=
    toNat_add_ofNat _ _ (by omega_only [hln, hj, hs2])
  have hL1 := part_ok (d := st.data.dmem) hl.map hl.nw (by rw [hb.mem]; exact Kept.refl _)
    (b := Lp m d0 + BitVec.ofNat 64 (48 * j + s)) (n := 24)
    (by omega_only [hBj]) (by omega_only [hBj, hj, hs2])
  have aB : (Lp m d0).toNat + 48 * nCh m ≤ (R0 m).toNat ∨ (R0 m).toNat + 1424 ≤ (Lp m d0).toNat := by
    have := apart_fresh hl.fr (r0_map hpre (Kept.refl m.dmem)).1 hl.nw (by omega_only [hj]) (by decide : 0 < 1424)
    unfold Apart at this
    exact this
  let E := Env.ofMachine st.data [(R0 m, 1424), (Lp m d0 + BitVec.ofNat 64 (48 * j + s), 24)] (fun _ => 0)
    (Host.addrOf (k + 180)).toBitVec
  have hwf : E.WF := by env_with [hR, hL1] [h1, h2, h3, hr, aB, hln, hBj, hj, hs2]
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hcx : st.data.regs.get64 .rcx = Lp m d0 + BitVec.ofNat 64 (48 * j) := hb.rcx.trans (by simp [lvA])
  have hr8 := hA.r8
  have hm : Match E T180 st.data := by
    match_with using [T180] [hrsp] [hr, hal, h1, h2]
    rw [Env.base_eq (b := Lp m d0 + BitVec.ofNat 64 (48 * j + s)) (n := 24) rfl]
    simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (st.data.regs.get64 .r8) = _
    rw [hcx, hr8]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_assoc, ← BitVec.ofNat_add]
  ok_split wT180_ok with k0 sp0 m0 rg0 k1 si1 di1 r81 sp1 m1 rg1
  walk_open hp wT180 hwf hA.pc hm [hr8] [hs2] as st1 hm1 hc1 hpc1
  have hsp1 : rspOf st1.data = rspOf st.data := (reg_of hm1 sp1).trans ((eval_ptr rfl 32).trans hrsp.symm)
  have hmap1 : Mapped st.data.dmem (Lp m d0 + BitVec.ofNat 64 (48 * j + s)) 24 := hL1.1
  have hld : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word d0.dmem (lvA (Lp m d0) j s + BitVec.ofNat 64 o) :=
    fun o ho => by rw [load_eq (r := 1) rfl hmap1 ho, hb.mem]; rfl
  refine .done _ ⟨hpc1, hb.next (hm1.dmem_eq hwf m1) hsp1 hm1.df fun q hq => reg_all hm1 k1 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp), hs, ?_, ?_, ?_, .inr rfl⟩
  · rw [reg_of hm1 si1]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r8) (BitVec.ofNat 64 24) = _
    rw [hr8, addN]
  · rw [reg_of hm1 di1]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (E.load 1 8 8) = _
    rw [hld 8 (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64, cP, BitVec.add_comm (BitVec.ofNat 64 64)]
    rfl
  · rw [reg_of hm1 r81]
    show E.load 1 16 8 = _
    rw [hld 16 (by decide), Nat.sub_zero]
    simp only [cN, PushKit.lenAt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end X86.Pilot.NodeAggSort
