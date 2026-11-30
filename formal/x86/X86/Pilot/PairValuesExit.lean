module

public import X86.Pilot.PairValuesDefs
public import X86.Pilot.PairValuesWalks
public import X86.Spec.Kit
public import X86.Spec.EnvKit

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): the exit

From the restore (299, `X299`: the result's words and the rows written, nothing else but `Wr`) the pops and the
return (`exitStep`, the walk `wX` over the pushes and the return address through RBP).
-/

namespace X86.Pilot.PairValuesExit

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks

@[expose] public section

theorem sa_add (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

section
variable [XHost]

/-- **At the restore** (299): the result and the rows as the postcondition says, over this memory. -/
structure X299 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 299)
  fix : Fix m st
  frame : SameOutside m.dmem st.data.dmem (Wr m)
  out : ∀ j < 2, ∀ e < 4, word st.data.dmem (outP m + BitVec.ofNat 64 (32 * j + 8 * e)) =
    mulW (V m st.data.dmem j 0) (V m st.data.dmem j 1) (eqW m 0) (eqW m 1) e
  rows : RowsOk m st.data.dmem

theorem sa_nat {m : MachineData} (hpre : Pre m) : (SA m).toNat = (rspOf m).toNat - 48 := by
  have h := hpre.sp
  unfold SA
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem wb_nat {m : MachineData} (hpre : Pre m) : (Wb m).toNat = (rspOf m).toNat - 12224 := by
  have h := hpre.sp
  unfold Wb
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The pushes and the return address: 56 bytes from `SA`, part of the stack the precondition maps. -/
theorem sa_part {m : MachineData} (hpre : Pre m) : Mapped m.dmem (SA m) 56 ∧ NoWrap (SA m) 56 := by
  have k0 := hpre.kNw
  have hk := hpre.sp
  unfold NoWrap at k0
  have hT : SA m = Wb m + BitVec.ofNat 64 12176 := by
    unfold SA Wb
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hT]
  exact ⟨hpre.kMap.shift (by decide), hpre.kNw.shift (by decide) (by decide)⟩

/-- The return address is not written. -/
theorem ret_kept {m : MachineData} (hpre : Pre m) {d : DataMem} (h : SameOutside m.dmem d (Wr m)) :
    word d (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m) := by
  rw [sa_add]
  refine h.word fun i hi hw => ?_
  have hs := hpre.sp
  have hw0 := wb_nat hpre
  have k0 := hpre.kNw
  have ok := hpre.oK
  have rk := hpre.rK
  have rn := hpre.rNw
  have on := hpre.oNw
  unfold NoWrap at k0 rn on
  unfold Apart at ok rk
  have hi' : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rcases hw with hw | hw | hw <;> unfold InRange at hw <;> rw [BitVec.toNat_sub] at hw <;> rw [hi'] at hw
  · omega
  · by_cases hz : 16 * rowsN m = 0
    · omega
    · omega
  · omega

/-- **The exit**: the pops and the return. -/
theorem exitStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : X299 k m st) : Eventually (stepX) (Ret m) st := by
  obtain ⟨hmS, hnS⟩ := sa_part hpre
  have hmS' : Mapped st.data.dmem (SA m) 56 := hmS.of_kept hX.fix.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS', hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.fix.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with hsp hbx h12 h13 h14 h15 hbp hmem
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hok : popsOk wX.S0 0 [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)] = true := by
    simp [popsOk, popOf, hbx, h12, h13, h14, h15, hbp]
  refine ⟨exit_ret (r := 0) rfl hmS' (by decide) (ret_kept hpre hX.frame) hpc',
    exit_rsp hm' rfl hsp (by rw [← sa_add m, BitVec.add_assoc]; rfl), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact hX.out
  · rw [hd]
    exact hX.rows
  · rw [hd]
    exact hX.frame
  · refine ⟨exit_saved hm' rfl hmS' hok (fun p hp => ?_) (fun q hq hn => ?_), hd ▸ hX.fix.kept,
      hm'.df.trans hX.fix.df⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, by simpa using hX.fix.sv 0 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 1 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 2 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 3 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 4 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 5 (by decide)⟩
    · exfalso
      have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hn (by simp)

end

end

end X86.Pilot.PairValuesExit
