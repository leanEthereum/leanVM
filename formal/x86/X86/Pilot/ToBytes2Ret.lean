module

public import X86.Pilot.ToBytes2Tail

/-!
# `AggregateClaims::to_bytes`: the pushes and the return

`post_of`: the postcondition from the vector holding `enc m` and `out` holding its header. `ret106`: after the root's
`spec_extend`, `out` written and the return. `push96`: `1` pushed, the root appended, `ret106`. `p112`: `0` pushed,
`out` written and the return.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg X86.Pilot.MallocKit

@[expose] public section

theorem enc_ne (m : MachineData) : enc m ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [enc, encC, le8] at this

section
variable [AllocModel]

/-- `out` apart from region 0. -/
theorem out_frame {m : MachineData} (h : Pre m) : Apart (outOf m) 24 (B m) 192 := by
  obtain ⟨hW, hB, hE, -⟩ := geo h
  have oW := h.oW
  have h0 := h.sp
  unfold Apart at oW ⊢
  omega

end

section
variable [AllocModel] [XHostV]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

omit [XHostV] in
theorem b192 {m : MachineData} (h : Pre m) : B m + BitVec.ofNat 64 192 = rspOf m + 8#64 := by
  obtain ⟨hW, hB, hE, -⟩ := geo h
  have h0 := h.sp
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hB]
  omega

omit [XHostV] in
/-- The pops: the caller's callee-saved registers. -/
theorem pops_ok {m d : MachineData} {bs : List UInt8} (hM : Mid m bs d) :
    ∀ p ∈ pops, p.2 + 8 ≤ 192 ∧ word d.dmem (B m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
  intro p hp
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hM.cf.word_at (by simp [ws])⟩

omit [AllocModel] [XHostV] in
theorem pops_all : ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → False := by
  intro q hq hq'
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hq' (by simp [pops])

end

end

end X86.Pilot.ToBytes2
