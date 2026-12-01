module

public import X86.Pilot.FvPNodePre2

/-!
# `leanvm_fv_prove`: the node's precondition

`nodePre`: at the node's entry (`AtCall`) after 1480's facts (`NIn`: the program, the children, the signers, the heap
blocks) and what the call needs past them (`NodeXAt`), `NodeAggDefs.Pre` holds, the node's input is the model's and its
guest `guestOfC`. `NodeX`: that 1480's facts with `NXd` give `NodeXAt` at the call (to be proved).
-/

namespace X86.Pilot.FvPNode

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NodeAggModel
open X86.Pilot.NodeAggCallees X86.Pilot.NodeAggKit X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem
open X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- 1480's facts the node's precondition reads. -/
structure NIn (m : MachineData) (d : DataMem) (c : CompiledV) (r : InputW) : Prop where
  pg : ProgAt d (fa m 6152) (progOf c)
  ch : VecOf ChildAt 160 d (fa m 120) r.children
  x : VecOf SignerAt 2468 d (fa m 144) r.xmss
  s : VecOf SignerAt 7804 d (fa m 168) r.sphincs
  nf : NF m d

/-- **The decoded data at the node's call** (to be proved): from 1480's facts (`NIn`, `NXd`) and the frame, the call's
`NodeXAt`. -/
def NodeX (M : Ms) (K Kn : Nat) : Prop :=
  ∀ (m d mn : MachineData) (c : CompiledV) (r : InputW), Pre K Kn M m → AtCall m d.dmem mn → Kept m.dmem d.dmem →
    SameOutside m.dmem d.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none) →
    compiledOf (guestOf m) = some c → decodeW (varsOf c) (inputOf m) = some r → NIn m d.dmem c r → NXd M m d c r →
    NodeXAt M Kn mn c r

omit [XHostV] in
theorem vT_of {d : DataMem} {v : ProgV} (h : ProgAt d (fa m 6152) v) : VecAt d (fa m 6256) 8 := by
  have := h.1; rwa [show fa m 6152 + 104#64 = fa m 6256 from fa_add m 6152 104] at this

omit [XHostV] in
/-- **Every block of `hpL` a heap range** at the node's entry. -/
theorem hp_hr {d d' : DataMem} (hk : Kept d d') {c : CompiledV} {r : InputW} (hn : NIn m d c r) :
    ∀ b ∈ hpL m d, HR m d' b := by
  intro b hb
  have hfr := hn.nf.fresh b hb
  simp only [hpL, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hb
  rcases hb with ((rfl | rfl) | ⟨i, hi, hb⟩) | (rfl | rfl)
  · exact hr_of (vT_of hn.pg) hfr hk
  · exact hr_of hn.ch.1 hfr hk
  · have hi' : i < r.children.length := by rw [← hn.ch.2.1]; exact hi
    obtain ⟨v0, -, v1, -, -, -, v2, -⟩ := hn.ch.2.2 i hi'
    rcases hb with rfl | rfl | rfl
    · exact hr_of v0 hfr hk
    · exact hr_of v1 hfr hk
    · exact hr_of v2 hfr hk
  · exact hr_of hn.x.1 hfr hk
  · exact hr_of hn.s.1 hfr hk

/-- The walk's writes are within the stack below the return address. -/
theorem wr_in (hpre : Pre K Kn M m) {q : BitVec 64} (h : Wr m q) : InAny (wrL K m) q := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have := wr_nat hpre h
  have hk := hpre.kLo
  unfold frame at hk
  refine ⟨(MallocKit.W K m, stack + K), by simp [wrL], ?_⟩
  dsimp only
  rw [inRange_iff (by rw [n4]; omega), n4]
  omega

end

end

end X86.Pilot.FvPNode
