module

public import X86.Pilot.PBitsTurn
public import X86.Pilot.PBitsEntry

/-!
# Pilot: `cpu::execute::put_bits`

`put_bits(m, base, nbits, v)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): the entry (`entry`), then the
loop at `H14` (`Sym.loop`, measured by the bits left): `step14` calls `put` or returns, `step27` goes back to the
head. `spec`: the contract, given `Mem::put`'s (`ExecScalarsMemSpec.PutSpec`).
-/

namespace X86.Pilot.PBits

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBitsWalks
  X86.Code.F.Execute_put_bits_5c09a072

@[expose] public section

variable [AllocModel] [XHostV]

theorem step27 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState} {j : Nat}
    (hA : A27 k m st j) : Eventually (stepX) (fun s => H14 k m s (j + 1)) st := by
  have hM := hpre.mem
  obtain ⟨mw, hmw, he⟩ := hA.eff
  have mF := fr_map hM he.kept
  have hlt := hA.lt
  have hn32 : nOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  let E := Env.ofMachine st.data [(B m, 72)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF] []
  have hm : Match E S27 st.data := by match_with using [S27] [hA.rsp] []
  ok_split w27_ok with cs0 k0 cx0 sp0 mem0 rg0 k1 bx1 cx1 bp1 sp1 r121 r131 r141 r151 mem1 rg1
  have hax : E.regs .rax = 0 := hA.rax
  have hbx : E.regs .rbx = BitVec.ofNat 64 (j + 1) := hA.rbx
  walk_open hp w27 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    refine .done _ ⟨hpc1, by reg_fast [] [], ?_, ?_, ?_, ?_, ?_, ?_, by rw [hd1]; exact hA.words,
      hm1.df.trans hA.df, hlt, ⟨mw, hmw, by rw [hd1]; exact he⟩⟩
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 cx0]
      simp only [Sym.eval, hbx, Store.trunc32]
      congr 1
      rw [BitVec.toNat_ofNat]
      omega
    · exact (show st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp by reg_fast [] []).trans hA.rbp
    · exact (show st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 by reg_fast [] []).trans hA.r12
    · exact (show st1.data.regs.get64 .r13 = st.data.regs.get64 .r13 by reg_fast [] []).trans hA.r13
    · exact (show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 by reg_fast [] []).trans hA.r14
    · exact (show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 by reg_fast [] []).trans hA.r15
  have hc := hc1.1
  simp only [SBool.eval, Sym.eval, hax, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at hc
  exact absurd hc (by decide)

/-- **The loop**: from its head, a return. -/
theorem loopRet {k : Nat} (hp : Placed code k) (hput : PutSpec) {m : MachineData} (hpre : Pre m) :
    ∀ {μ : Nat} {st : MachineState}, (∃ j, μ = nOf m - j ∧ H14 k m st j) → Eventually (stepX) (Ret m) st :=
  Sym.loop (fun μ st => ∃ j, μ = nOf m - j ∧ H14 k m st j) fun μ st ⟨j, hμ, hH⟩ =>
    (step14 hp hput hpre hH).bind fun s1 h => by
      rcases h with h | hA
      · exact .done _ (.inl h)
      · have hlt := hA.lt
        exact (step27 hp hpre hA).mono fun s h' => .inr ⟨nOf m - (j + 1), by omega, j + 1, rfl, h'⟩

/-- **`put_bits`' contract**, given `Mem::put`'s. -/
theorem spec {k : Nat} (hp : Placed code k) (hput : PutSpec) : Spec (Host.addrOf k) Pre Post := fun _ hpre =>
  (entry hp hpre).bind fun _ hH => loopRet hp hput hpre ⟨0, rfl, hH⟩

end

end X86.Pilot.PBits
