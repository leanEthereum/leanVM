module

public import X86.Pilot.ConcatDefs

/-!
# `concat`: the entry and the sum loop

The entry (`entry`) reaches the sum loop's head with nothing summed (`AtS`); each turn (`sumTurn`) adds a length and
loops, or, after the last, passes the capacity check (a trap otherwise, excluded by `Pre.tot`) and reaches the block
after the allocation (`AtB`): the dangling pointer for a zero total, else `malloc`'s block.
-/

namespace X86.Pilot.Concat

open X86.Sym X86.Code.F.Concat_3cd5b863 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ConcatWalks X86.Cfg

@[expose] public section

theorem shl4_eq (v : BitVec 64) : BinOp.apply .shl .W64 v (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [shl4, BitVec.toNat_ofNat]

theorem add_lenWord (a : Nat) (w : BitVec 64) : w + BitVec.ofNat 64 a = BitVec.ofNat 64 (a + w.toNat) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]

section
variable [AllocModel] [XHostV]

/-- The sum loop's head, after `j` slices. -/
structure AtS (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 15)
  jl : j < nOf m
  rsp : rspOf st.data = R 96 m + BitVec.ofNat 64 8
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (16 * j)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (pre m.dmem (srcOf m) j)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (16 * nOf m)
  r15 : st.data.regs.get64 .r15 = srcOf m
  rbx : st.data.regs.get64 .rbx = outOf m
  cf : CallFrame m (R 96 m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (InRange (R 96 m) 96)

/-- The block after the allocation, the vector's buffer `b`. -/
structure AtB (k : Nat) (m : MachineData) (b : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 43)
  rsp : rspOf st.data = R 96 m + BitVec.ofNat 64 8
  rax : st.data.regs.get64 .rax = b
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (T m)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (16 * nOf m)
  r15 : st.data.regs.get64 .r15 = srcOf m
  w40 : word st.data.dmem (R 96 m + BitVec.ofNat 64 40) = outOf m
  cf : CallFrame m (R 96 m) (ws m) st.data
  blk : Blk m b st.data.dmem
  fr : SameOutside m.dmem st.data.dmem (Out m b)

/-- **The entry**: the pushes, the sum loop's registers. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (AtS k m 0) ⟨m, Host.addrOf k⟩ := by
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn⟩ := hs.frame
  let E := Env.ofMachine m [(R 96 m, 104)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 96).trans (r_add 96 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hk hax hbx hsp h12 h14 h15 w48 w56 w64 w72 w80 w88 hww hrg
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st ⟨hm1, _, hpc⟩ => .done _ ?_, trivial⟩
  dsimp only at hm1 hpc
  have hf : SameOutside m.dmem st.data.dmem (InRange (R 96 m) 96) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 104) (lo := 0) (hi := 96) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hW1 : ∀ o, o + 8 ≤ 104 → word st.data.dmem (R 96 m + BitVec.ofNat 64 o) =
      (loadSym wE.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 104) (by rw [hrg]; rfl) rfl ho
  refine ⟨hpc, hpre.n1, by reg_auto [], by reg_auto [], by reg_auto [pre], ?_, by reg_auto [srcOf], by reg_auto [outOf],
    ⟨fun p hp => ?_, hm1.df, hm1.kept hwf⟩, hf⟩
  · rw [reg_of hm1 h14]
    exact shl4_eq _
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW1 48 (by decide)).trans (by rw [w48]; rfl)
    · exact (hW1 56 (by decide)).trans (by rw [w56]; rfl)
    · exact (hW1 64 (by decide)).trans (by rw [w64]; rfl)
    · exact (hW1 72 (by decide)).trans (by rw [w72]; rfl)
    · exact (hW1 80 (by decide)).trans (by rw [w80]; rfl)
    · exact (hW1 88 (by decide)).trans (by rw [w88]; rfl)
    · show word st.data.dmem (R 96 m + BitVec.ofNat 64 96) = word m.dmem (rspOf m)
      rw [← r_add 96 m]
      refine hf.word fun i hi h => ?_
      revert h
      have := hRn
      unfold NoWrap at this
      rw [inRange_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      omega

end

end

end X86.Pilot.Concat
