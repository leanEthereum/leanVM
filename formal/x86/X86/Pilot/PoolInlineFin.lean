module

public import X86.Pilot.PoolInlineStart
public meta import X86.Code.F.Stable_parallel_dispatch_b14088d6
public meta import X86.Sym

/-!
# `dispatch`'s inline path: from directive 197 to the return

`movb $0, %fs:IN_TASK`, then `w198`: `addq $88, %rsp`, the pops, `retq`.
-/

namespace X86.Pilot.PoolInline

open X86 X86.Sym X86.Cfg X86.End X86.Pilot.DispatchKit X86.Pilot.PoolInlineWalks X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

theorem code197 : code.drop 197 = movbFsD inTaskLabel 0 :: code.drop 198 := by rfl

/-- `IN_TASK` cleared. -/
def clr (d : DataMem) (a : BitVec 64) : DataMem := Mem.storeInt d a 1 ((0 : Int64).toBitVec.truncate 8).toInt

theorem clr_at (d : DataMem) (a : BitVec 64) : (clr d a).get? a = some 0 := by
  rw [clr, get?_store1, ite_eq_left_iff.mpr fun h => absurd rfl h]
  rfl

variable [XHostV]

/-- **From directive 197 to the return**: the callee-saved registers and DF restored, `IN_TASK` cleared and nothing
else written. -/
theorem fin [TrapHost] {k : Nat} (hp : Placed code k) (hx : ExtFs) {m : MachineData} (hg : Geo m)
    (hinB : ¬ InRange (B m) 152 (inTaskAddr m)) (hin : (m.dmem.get? (inTaskAddr m)).isSome) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 197)) (hrsp : rspOf st.data = B m + BitVec.ofNat 64 8)
    (hcf : CallFrame m (B m) (ws m) st.data) (hfs : st.data.regs.fsBase = m.regs.fsBase) :
    Eventually stepX (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) ∧ st'.data.df = m.df ∧
      st'.data.dmem = clr st.data.dmem (inTaskAddr m)) st := by
  obtain ⟨d, pc⟩ := st
  dsimp only at hpc hrsp hcf hfs ⊢
  subst hpc
  have hBn := hg.nw
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hfa : fsAddr d inTaskLabel = inTaskAddr m := by
    simp only [fsAddr, inTaskAddr, hfs]
  refine Eventually.bind (movbFs_ok (at_ hp code197) (by rw [hfa]; exact hcf.kept _ hin))
    fun ⟨d6, pc6⟩ ⟨hpc6, hd6⟩ => ?_
  dsimp only at hpc6 hd6
  subst hpc6 hd6
  rw [hfa]
  have hk6 := store1_kept d.dmem (inTaskAddr m) 0
  have hcf6 : CallFrame m (B m) (ws m) { d with dmem := clr d.dmem (inTaskAddr m) } :=
    hcf.keep (store1_frame _ _ _) (fun p hp i hi => ne_of_notIn hBn hinB (ws_in p hp) hi) rfl hk6
  have hmap6 : Mapped (clr d.dmem (inTaskAddr m)) (B m) 152 := Mapped.kept hg.map (hcf.kept.trans hk6)
  let E2 := Env.ofMachine { d with dmem := clr d.dmem (inTaskAddr m) } [(B m, 152)]
  have hwf2 : E2.WF := by env_with [⟨hmap6, hBn⟩] [hBn']
  have hm6 : Match E2 S8 { d with dmem := clr d.dmem (inTaskAddr m) } := by match_with using [S8] [hrsp] []
  ok_split w198_ok with h198pops h198sp h198mem
  refine walk_then_fs hx hp w198 hwf2 (by walk_ret) rfl hm6 ⟨fun ⟨d7, pc7⟩ ⟨hm7, _, hpc7⟩ _ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc7
  have hw : ∀ i (h : i < 7), word (clr d.dmem (inTaskAddr m)) (B m + BitVec.ofNat 64 ((ws m)[i]'h).1) =
      ((ws m)[i]'h).2 := fun i h => hcf6.words _ (List.getElem_mem h)
  refine .done _ ⟨exit_ret (r := 0) (o := 144) rfl hmap6 (by decide) (hw 6 (by decide)) hpc7,
    exit_rsp hm7 rfl h198sp (k := 152) (by rw [hg.rsp, BitVec.add_assoc]; rfl), ?_, hm7.df.trans hcf.df,
    Match.dmem_eq hm7 hwf2 h198mem⟩
  refine exit_saved hm7 rfl hmap6 h198pops (fun p hp => ?_) fun q hq hn => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hw 0 (by decide)⟩
    · exact ⟨by decide, hw 1 (by decide)⟩
    · exact ⟨by decide, hw 2 (by decide)⟩
    · exact ⟨by decide, hw 3 (by decide)⟩
    · exact ⟨by decide, hw 4 (by decide)⟩
    · exact ⟨by decide, hw 5 (by decide)⟩
  · exfalso
    cases q <;> simp_all [calleeSaved]

end

end X86.Pilot.PoolInline
