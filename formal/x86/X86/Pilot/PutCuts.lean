module

public import X86.Pilot.PutA
public import X86.Pilot.PutReg

/-!
# `Mem::put`: the loop's cuts and the returns

`Rg`: the registers and frame words at the cuts (RSP 8 above the frame, `self`, `v`, the work list's pointer, length
and capacity). `H36` (the outer loop's head, a nonempty list), `H85` (its test), `H56` (the inner loop's head at edge
`e`): the model's propagation from there, as the binary runs it, is the entry's (`R0`). `exitR`: a return restores
the caller's registers. `post_ok`, `post_err`: the postcondition's model part.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Code.F.Put_b99e3a94 X86.Pilot.PutWalks

@[expose] public section

variable [AllocModel]

/-- The registers and frame words at a cut. -/
structure Rg (m : MachineData) (st : MachineState) (P : BitVec 64) (cap n : Nat) : Prop where
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  r15 : reg st.data .r15 = MOf m
  r14 : reg st.data .r14 = (vOf m).1
  rbx : reg st.data .rbx = P
  rbp : reg st.data .rbp = BitVec.ofNat 64 n
  vhi : word st.data.dmem (F m + BitVec.ofNat 64 40) = (vOf m).2
  capw : word st.data.dmem (F m + BitVec.ofNat 64 16) = BitVec.ofNat 64 cap
  ptrw : word st.data.dmem (F m + BitVec.ofNat 64 24) = P
  cf : CallFrameOut m (F m) (ws m) (InMem m.dmem (MOf m)) st.data

variable [XHostV]

/-- The outer loop's head with spread fuel `f`. -/
def H36 (k : Nat) (m : MachineData) (st : MachineState) (f : Nat) : Prop :=
  st.pc = Host.addrOf (k + 36) ∧ ∃ P cap n mw, Rg m st P cap n ∧ Mm m st.data.dmem P cap n mw ∧ 1 ≤ n ∧
    spreadE (vOf m) f (todoL st.data.dmem P n) mw = R0 m

/-- The outer loop's test with spread fuel `f`. -/
def H85 (k : Nat) (m : MachineData) (st : MachineState) (f : Nat) : Prop :=
  st.pc = Host.addrOf (k + 85) ∧ ∃ P cap n mw, Rg m st P cap n ∧ Mm m st.data.dmem P cap n mw ∧
    spreadE (vOf m) f (todoL st.data.dmem P n) mw = R0 m

/-- The inner loop's head at edge `e`, walk fuel `g`, spread fuel `f` after the walk. -/
def H56 (k : Nat) (m : MachineData) (st : MachineState) (f g e : Nat) : Prop :=
  st.pc = Host.addrOf (k + 56) ∧ ∃ P cap n mw, Rg m st P cap n ∧ Mm m st.data.dmem P cap n mw ∧
    reg st.data .r12 = BitVec.ofNat 64 e ∧ e < 2 ^ 32 ∧ e ≠ noEdge ∧
    contW (vOf m) f (walkE (vOf m) g e (todoL st.data.dmem P n) mw) = R0 m

omit [AllocModel] [XHostV] in
/-- The frame's end. -/
theorem f120 (m : MachineData) : F m + BitVec.ofNat 64 120 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 120 = BitVec.ofNat 64 112 + 8#64 from rfl, ← BitVec.add_assoc]
  unfold F
  rw [r_add 112 m]

omit [AllocModel] in
/-- **A return restores the caller's registers.** -/
theorem exitR {m : MachineData} {st st' : MachineState} {S : SState} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {Rf : BitVec 64 → Prop} (hcf : CallFrameOut m (F m) (ws m) Rf st.data) (hFm : Mapped st.data.dmem (F m) 120)
    (hm : Match (Env.ofMachine st.data [(F m, 120)] vars ret) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 120))
    (hpops : popsOk S 0 pops = true)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 112 8).eval (Env.ofMachine st.data [(F m, 120)] vars ret))) :
    st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Regs m st'.data := by
  refine ⟨exit_ret (r := 0) (sz := 120) (o := 112) rfl hFm (by decide)
      (hcf.words (112, word m.dmem (rspOf m)) (by simp [ws])) hpc,
    exit_rsp hm (r := 0) rfl hrsp (f120 m),
    exit_saved hm (r := 0) rfl hFm hpops (fun p hp => ?_) (fun q hq hn => ?_), hm.df.trans hcf.df⟩
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hcf.words (64, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hcf.words (72, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hcf.words (80, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hcf.words (88, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hcf.words (96, reg m .r15) (by simp [ws])⟩
    · exact ⟨by decide, hcf.words (104, reg m .rbp) (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn

omit [XHostV] in
/-- **The postcondition's model part** when the binary's propagation ends with the decoded `Mem`. -/
theorem post_ok {m : MachineData} {d : DataMem} (hi : MemInv d (MOf m)) (he : Eff m.dmem d (MOf m) (X0 m))
    (hR : R0 m = some (.ok (memOf d (MOf m)))) : ∀ mw, (memOf m.dmem (reg m .rdi)).put (reg m .rsi).toNat
      (reg m .rdx, reg m .rcx) = .ok mw → MemEff m.dmem d (reg m .rdi) (Win m) mw := by
  intro mw h
  have h2 := putE_sound hR
  unfold MOf cOf vOf at h2
  rw [h] at h2
  cases h2
  exact he.mem hi fun q h => by
    rcases h with h | h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inl h)

omit [AllocModel] [XHostV] in
/-- The model fails where the binary's propagation fails. -/
theorem post_err {m : MachineData} {x : FaultW} (hR : R0 m = some (.error x)) :
    ∀ mw, (memOf m.dmem (reg m .rdi)).put (reg m .rsi).toNat (reg m .rdx, reg m .rcx) ≠ .ok mw := by
  intro mw h
  have h2 := putE_sound hR
  unfold MOf cOf vOf at h2
  rw [h] at h2
  cases h2

end

end X86.Pilot.Put
