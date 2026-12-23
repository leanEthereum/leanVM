module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.TrBlock

/-!
# `fold_group`'s limb loop head (x86-64)

The limb loop's head (`head N`) clears the accumulators (`vpxor %xmm, %xmm, %xmm`), sets RAX to
the limb's nibble entries (`movq nibR, %rax`) and RCX to zero, and falls into the column loop.
`hdOk` checks a run of it; `hd_block` is the machine's.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The checks of the head's end: it falls through, RAX `nibR`, RCX zero, the other registers
kept, nothing written, the accumulators cleared, YMM0 kept. -/
def hdEndOk (nibR : Reg64) : Option (SState × Exit) → Bool
  | some (S, x) =>
    x == .fall && S.mem.isEmpty && S.reg .rax == some (.reg nibR) && S.reg .rcx == some (.lit 0) &&
    allRegs.all (fun r ↦ r == .rax || r == .rcx || S.reg r == some (.reg r)) &&
    S.vreg .mm0 == some (atomsL .mm0) &&
    (List.range 8).all fun i ↦ S.vreg (accReg i) == some zeroL
  | none => false

/-- **The check of the head** `blk`. -/
def hdOk (blk : List Directive) (nibR : Reg64) : Bool :=
  hdEndOk nibR (exec blk (withAtoms (initRo [] []) [.mm0]))

end

public section
variable [Host]

/-- **The limb loop's head**, checked by `hdOk`. -/
theorem hd_block {blk : List Directive} {off : Nat} {nibR : Reg64}
    (hk : blk.IsInfixAt Host.prog off) (hok : hdOk blk nibR = true) (st : MachineState)
    (hpc : st.pc = Host.addrOf off) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (off + blk.length) ∧
      reg st'.data .rax = reg st.data nibR ∧ reg st'.data .rcx = 0#64 ∧
      (∀ r, r ≠ .rax → r ≠ .rcx → reg st'.data r = reg st.data r) ∧
      st'.data.zmms.get512 .mm0 = st.data.zmms.get512 .mm0 ∧
      (∀ i < 8, st'.data.zmms.get512 (accReg i) = 0#512) ∧
      st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df) st := by
  unfold hdOk at hok
  generalize hres : exec blk (withAtoms (initRo [] []) [.mm0]) = res at hok
  match res, hok with
  | some (S, x), hok =>
    simp only [hdEndOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true,
      List.mem_range, Bool.or_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨hx, hm0⟩, hax⟩, hcx⟩, hr⟩, h0⟩, hz⟩ := hok
    subst hx
    set m := st.data
    let env : Env := { Env.ofMachine m [] with roRegions := [] }
    have hwf : env.WFRo := Env.wf_of_ro trivial fun r _ _ _ _ _ _ _ h1 _ ↦ by simp [env, Env.ofMachine] at h1
    have hm : Match env (withAtoms (initRo [] []) [.mm0]) m :=
      Match.withAtoms rfl _ (match_ofMachine_ro trivial trivial trivial trivial trivial)
    refine ProverX64V3Clmul.Pool.exec_at_ro hk hres hwf (fun l hl ↦ by cases hl) hpc hm
      fun st' hm' hpc' ↦ .done _ ⟨hpc', hm'.regs _ _ hax, hm'.regs _ _ hcx, fun r h1 h2 ↦ ?_,
        eq_of_vecOk_atoms (hm'.vregs .mm0 _ h0),
        fun i hi ↦ eq_zero_of_vecOk_zeroL (hm'.vregs _ _ (hz i hi)),
        Match.dmem_eq_ro hm' hwf hm0, hm'.df⟩
    rcases hr r (mem_allRegs r) with (h | h) | h
    · exact absurd (Reg64.eq_of_beq h) h1
    · exact absurd (Reg64.eq_of_beq h) h2
    · exact hm'.regs r _ h

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
