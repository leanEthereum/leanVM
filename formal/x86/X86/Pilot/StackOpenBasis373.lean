module

public import X86.Pilot.StackOpenBasis353Defs
public import X86.Pilot.StackOpenBasis353Model
public import X86.Pilot.StackOpenBasis331
public import X86.Pilot.StackOpenWalksK
public import X86.Pilot.StackOpenBasisBase

/-!
# `stack_open::open`'s basis: into the search and its patterns (`h373`, `h380`)

Walks `StackOpenWalksK.w373` (RBP the next slot, RDI `c + 1`, R14 the count `L` from frame 344, R13 `1048 L`, RAX the
patterns' end, RCX the first) and `w380` (the end: `At415`; else R15 the pattern, RCX 32). Neither writes memory:
`FixB.of_mem`, `Fix353.of_mem`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open_f2283302 X86.Pilot.StackOpenHead

@[expose] public section

theorem addPattern_len_le (ps : List Pattern) (c : Nat) (pi : List V) :
    (addPattern ps c pi).length ≤ ps.length + 1 := by
  unfold addPattern; split <;> simp

theorem patsTo_len_le (cl : List Claim) (c : Nat) : (patsTo cl c).length ≤ c := by
  induction c with
  | zero => simp [patsTo_zero]
  | succ c ih => rw [patsTo_succ]; have := addPattern_len_le (patsTo cl c) c (eqPart (cl.getD c ⟨0, []⟩).point
      (cl.getD c ⟨0, []⟩).offset 0 6); omega

section
variable [XHostV] [AllocModel]

/-- **`FixB` through a step that changes no memory, RSP or DF.** -/
theorem FixB.of_mem {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {st st' : MachineState}
    (h : FixB C K m lam phi st) (hd : st'.data.dmem = st.data.dmem) (hsp : rspOf st'.data = rspOf st.data)
    (hdf : st'.data.df = st.data.df) : FixB C K m lam phi st' :=
  ⟨Body.of_mem h.bd hd hsp hdf, by rw [hd]; exact h.cfg, by rw [hd]; exact h.clv, by rw [hd]; exact h.sep,
    by rw [hd]; exact h.ws, by rw [hd]; exact h.phiAt, by rw [hd]; exact h.w624, by rw [hd]; exact h.lams,
    by rw [hd]; exact h.lamO, by rw [hd]; exact h.w136, by rw [hd]; exact h.cont⟩

/-- **`Fix353` through a step that changes no memory, RSP or DF.** -/
theorem Fix353.of_mem {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {c : Nat}
    {st st' : MachineState} (h : Fix353 C K m lam phi c st) (hd : st'.data.dmem = st.data.dmem)
    (hsp : rspOf st'.data = rspOf st.data) (hdf : st'.data.df = st.data.df) : Fix353 C K m lam phi c st' :=
  ⟨h.fx.of_mem hd hsp hdf, h.lt, by rw [hd]; exact h.w8, by rw [hd]; exact h.w96, by rw [hd]; exact h.own,
    h.base.elim fun sb hb => ⟨sb, hb.of_mem hd⟩⟩

/-- The patterns' count before claim `c`, at frame 344. -/
theorem w344 {C : Callees} {K : Nat} {m : MachineData} {c : Nat} (hpre : Pre C K m) {d : DataMem}
    (ht : TermsAt d (at' (B m) 304) (tAt m c 0)) (hc : c < clN m + 1) :
    word d (at' (B m) 344) = BitVec.ofNat 64 (patL m c) := by
  have np := ht.np
  unfold lenAt at np
  rw [at2, atAdd] at np
  have hcl := nt_le hpre
  have hL := patsTo_len_le (claimsOf m) c
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold patL; omega)]
  exact np

omit [XHostV] [AllocModel] in
/-- Two places of the patterns' block are equal only at one index. -/
theorem at_inj {P : BitVec 64} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : (at' P a).toNat = (at' P b).toNat) :
    a = b := by
  have e := BitVec.eq_of_toNat_eq h
  simp only [at'] at e
  have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj P).mp e)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

end

end

end X86.Pilot.StackOpenBasis
