module

public import X86.Pilot.NC35Steps3
import all X86.Pilot.NC35Walks
public meta import X86.Code.F.New_call_35
public meta import X86.Sym

/-!
# `Terms::project`'s pool task (`New_call_35`): the store

From a task's end (852), its vector moved to output slot `task` (`wS`), then the next task's head or the exit
(`sstep`), the invariant by `NC35Steps3.inv_store`.
-/

namespace X86.Pilot.NC35Steps4

open X86.Sym X86.Cfg X86.Code.F.New_call_35 X86.Pilot.NC35Walks X86.Pilot.NC35Model X86.Pilot.NC35Steps1
open X86.Pilot.NC35Steps2 X86.Pilot.NC35Steps3 X86.Alloc X86.AllocModel

@[expose] public section

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `out[task]`'s address, as the binary computes it. -/
theorem oA_val (x i : BitVec 64) :
    BinOp.apply .add .W64 x (BinOp.apply .mul .W64 (BinOp.apply .add .W64 i (BinOp.apply .mul .W64 i
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = x + BitVec.ofNat 64 (24 * i.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

theorem inc_val (n : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

variable [AllocModel] [Host]

/-- **The store of `out[task]`**: the next task's head, or the exit. -/
theorem sstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m)
    {V : MachineData → Nat → Nat → BitVec 64} {task : Nat} {d0 : DataMem} (hlo : sOf m ≤ task) (hhi : task < eOf m)
    (hD0 : Done m V d0 task) (hF0 : SameOutside m.dmem d0 (XT m task)) (hK0 : Kept m.dmem d0) (st : MachineState)
    (hA : At852 k m V task d0 st) :
    Eventually (step1 Host.exe) (fun st' => At32 k m V (task + 1) st' ∨ EX k m V st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨o0, k0, b0, oK, oG, kG⟩ := nums hpre
  have eT := out_nat hpre hlo hhi
  have hsp := hpre.sp
  have hr := (rspOf m).isLt
  have hkm := hA.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hpre hkm
  have hmO : Mapped st.data.dmem (outE m task) 24 :=
    (mapped_sub hpre.oMap hpre.oNw (b := outE m task) (n' := 24) (by omega_only [eT])
      (by omega_only [eT, hlo, hhi])).of_kept hkm
  have hnO : NoWrap (outE m task) 24 := by unfold NoWrap; omega_only [o0, eT, hlo, hhi]
  have aGOn : (G m).toNat + 5888 ≤ (outE m task).toNat ∨ (outE m task).toNat + 24 ≤ (G m).toNat := by
    omega_only [oK, eT, g0, g1, g3, g4, hsp, hlo, hhi]
  have aGO : Apart (G m) 5888 (outE m task) 24 := aGOn
  let E := Env.ofMachine st.data [(G m, 5888), (outE m task, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmO, hnO⟩, trivial⟩ (List.pairwise_pair.mpr aGO)
  have hld : ∀ o, o + 8 ≤ 5888 → E.load 0 o 8 = fwd m st.data.dmem o := fun o ho => load_eq (r := 0) rfl hmG ho
  have he64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hm : Match E SS st.data := by
    have h0 : Match E (init [5888, 24] [(.rsp, .ptr 0 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 5888) rfl]; omega_only [g2])).withAlias
      ?_
    rw [Env.base_eq (b := outE m task) (n := 24) rfl]
    show BinOp.apply .add .W64 (E.load 0 328 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      (st.data.regs.get64 .rbx) (BinOp.apply .mul .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8)) = _
    rw [hld 328 (by decide), hA.cst.c328, hA.rbx, oA_val, ofNat_toNat_lt (by omega_only [hhi, he64]),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 task := hA.rbx
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (m.regs.get64 .rdx).toNat := hA.r13.trans (toN _)
  have hhi' : task < (m.regs.get64 .rdx).toNat := hhi
  have hr64 : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  ok_split wS_ok with skp sbx sax sr8 ssp sm0 sm8 sm16 sww srg
  have after : ∀ st1 : MachineState, Match E wS.S0 st1.data →
      Done m V st1.data.dmem (task + 1) ∧ SameOutside m.dmem st1.data.dmem (XT m (task + 1)) ∧
        SameOutside st.data.dmem st1.data.dmem (InRange (outE m task) 24) := by
    intro st1 hm1
    have hf : SameOutside st.data.dmem st1.data.dmem (InRange (outE m task) 24) :=
      (hm1.sameOutside_range hwf sww (r := 1) (sz := 24) (lo := 0) (hi := 24) rfl hnO (by decide)).mono
        fun q h => by rwa [BitVec.add_zero] at h
    have hw1 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (outE m task + BitVec.ofNat 64 o) =
        (loadSym wS.S0.mem 1 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 1) (o := o) (sz := 24) (by rw [srg]; rfl) rfl ho
    have h0 : word st1.data.dmem (outE m task) = fwd m st.data.dmem 1696 := by
      have := hw1 0 (by decide)
      rw [BitVec.add_zero, sm0] at this
      exact this.trans (hld 1696 (by decide))
    have h8 : word st1.data.dmem (outE m task + BitVec.ofNat 64 8) = fwd m st.data.dmem 1704 := by
      rw [hw1 8 (by decide), sm8]
      exact hld 1704 (by decide)
    have h16 : word st1.data.dmem (outE m task + BitVec.ofNat 64 16) = fwd m st.data.dmem 1712 := by
      rw [hw1 16 (by decide), sm16]
      exact hld 1712 (by decide)
    obtain ⟨hD, hF⟩ := inv_store hpre hlo hhi hD0 hF0 hK0 hA.fr hA.kp hA.lv hA.res hf (hm1.kept hwf) h0 h8 h16
    exact ⟨hD, hF, hf⟩
  -- The frame's words: not the slot's.
  have fwK : ∀ (st1 : MachineState), SameOutside st.data.dmem st1.data.dmem (InRange (outE m task) 24) →
      ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun st1 hf o ho => by
    have e := g_add hpre (o := o) (by omega_only [ho])
    refine keepW hf (by rw [e]; omega_only [g4, g0, hr, ho]) fun p hp => ?_
    rw [inRange_iff hnO] at hp
    rw [e]
    omega_only [hp, aGOn, ho]
  have svX : ∀ p ∈ svWs m, ∀ j < 8,
      ¬ InRange (outE m task) 24 (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    intro p hp j hj h
    have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e1 : (SA m + BitVec.ofNat 64 p.1).toNat = (SA m).toNat + p.1 :=
      toNat_add_ofNat _ _ (by omega_only [g0, hr, hp1])
    have e2 : (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (SA m).toNat + p.1 + j := by
      rw [toNat_add_ofNat _ _ (by omega_only [e1, g0, g1, g5, hsp, hp1, hj]), e1]
    rw [inRange_iff hnO, e2] at h
    omega_only [h, oK, eT, g0, g1, hsp, hp1, hj, hlo, hhi]
  have hcf : ∀ (st1 : MachineState), Match E wS.S0 st1.data →
      SameOutside st.data.dmem st1.data.dmem (InRange (outE m task) 24) → CallFrame m (SA m) (svWs m) st1.data :=
    fun st1 hm1 hf => hA.cf.keep hf svX hm1.df (hm1.kept hwf)
  refine walk_then hp wS hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hne : (m.regs.get64 .rdx).toNat ≠ task + 1 := by leaf_only hc [hrbx, hr13] [hhi', hr64]
    obtain ⟨hD, hF, hf⟩ := after st1 hm1
    have hw := fwK st1 hf
    have hlt1 : task + 1 < eOf m := by
      show task + 1 < (m.regs.get64 .rdx).toNat
      omega_only [hhi', hne]
    refine ⟨⟨hpc1, by omega_only [hlo], hlt1, ?_, (keep_reg hm1 skp .r13 (by simp)).trans hA.r13,
      ?_, ?_, (keep_reg hm1 skp .r14 (by simp)).trans hA.r14, (keep_reg hm1 skp .r15 (by simp)).trans hA.r15,
      (reg_of hm1 ssp).trans (ptr0 rfl), (keep_reg hm1 skp .rbp (by simp)).trans hA.rbp, hcf st1 hm1 hf,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hF⟩, hD⟩
    · rw [reg_of hm1 sbx]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
      rw [hrbx, inc_val]
    · rw [reg_of hm1 sax]
      exact (hld 320 (by decide)).trans hA.cst.c320
    · rw [reg_of hm1 sr8]
      exact (hld 16 (by decide)).trans hA.cst.c16
    · exact (hw 16 (by decide)).trans hA.cst.c16
    · exact (hw 48 (by decide)).trans hA.cst.c48
    · exact (hw 320 (by decide)).trans hA.cst.c320
    · exact (hw 328 (by decide)).trans hA.cst.c328
    · exact (hw 344 (by decide)).trans hA.cst.c344
    · exact (hw 352 (by decide)).trans hA.cst.c352
    · exact (hw 360 (by decide)).trans hA.cst.c360
  · have heq : (m.regs.get64 .rdx).toNat ≤ task + 1 := by leaf_only hc [hrbx, hr13] [hhi', hr64]
    have he : task + 1 = eOf m := by show task + 1 = (m.regs.get64 .rdx).toNat; omega_only [heq, hhi']
    obtain ⟨hD, hF, hf⟩ := after st1 hm1
    rw [he] at hD hF
    exact ⟨hpc1, (keep_reg hm1 skp .rbp (by simp)).trans hA.rbp, hcf st1 hm1 hf, hD, hF⟩

end

end X86.Pilot.NC35Steps4
