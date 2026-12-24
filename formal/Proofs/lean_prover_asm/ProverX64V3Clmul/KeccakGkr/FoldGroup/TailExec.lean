module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.HdBlock
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.F192Loop
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Cuts
public import Elf.X64.Sym.Cfg.Frame

/-!
# `fold_group`'s last two blocks, run by the symbolic executor (x86-64)

- `movq $-512, %rax` before the `F192` loop (`mvOk`, `mv_block`).
- The epilogue (`epOk`, `ep_block`): `addq $locals, %rsp`, the pops of the pushed registers,
  `vzeroupper`, `retq`. Its region is the top of the frame, the pushed registers' words and the
  return address, `locals N` above RSP: pushed register `i` at `8 (np - 1 - i)`, the return
  address at `8 np` (`np` the pushes).
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- **The check of `movq $-512, %rax`**: it falls through, RAX `-512`, the other registers kept,
nothing written. -/
def mvOk (blk : List Directive) : Bool :=
  match exec blk (initRo [] []) with
  | some (S, x) => x == .fall && S.mem.isEmpty && S.reg .rax == some (.lit (2 ^ 64 - 512)) &&
      allRegs.all fun r ↦ r == .rax || S.reg r == some (.reg r)
  | none => false

/-- The epilogue's start: region 0 the frame from RSP, `frameBytes N + 8` bytes (the return
address last), read-only; RSP its base. -/
def epS (N : Nat) : SState := initRo [0] [frameBytes N + 8] [(.rsp, .ptr 0 0)]

/-- **The check of the epilogue**: it returns to the frame's word at `frameBytes N`, writes
nothing, RSP `frameBytes N + 8` up the frame, pushed register `i` the word at
`locals N + 8 (np - 1 - i)`, the others kept. -/
def epOk (blk : List Directive) (N : Nat) : Bool :=
  match exec blk (epS N) with
  | some (S, x) =>
    x == .ret (.load 0 (frameBytes N) 8) && S.mem.isEmpty &&
    S.reg .rsp == some (.ptr 0 ((frameBytes N + 8 : Nat) : Int)) &&
    (List.range (pushed N).length).all (fun i ↦ S.reg ((pushed N).getD i .rax) ==
      some (.load 0 (locals N + 8 * ((pushed N).length - 1 - i)) 8)) &&
    allRegs.all fun r ↦ r == .rsp || (pushed N).any (· == r) || S.reg r == some (.reg r)
  | none => false

end

public section
variable [Host]

/-- **`movq $-512, %rax`**, checked by `mvOk`. -/
theorem mv_block {blk : List Directive} {off : Nat} (hk : blk.IsInfixAt Host.prog off)
    (hok : mvOk blk = true) (st : MachineState) (hpc : st.pc = Host.addrOf off) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (off + blk.length) ∧
      reg st'.data .rax = raxF 0 ∧ (∀ r, r ≠ .rax → reg st'.data r = reg st.data r) ∧
      st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df) st := by
  unfold mvOk at hok
  generalize hres : exec blk (initRo [] []) = res at hok
  match res, hok with
  | some (S, x), hok =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true,
      Bool.or_eq_true] at hok
    obtain ⟨⟨⟨hx, hm0⟩, hax⟩, hr⟩ := hok
    subst hx
    set m := st.data
    let env : Env := { Env.ofMachine m [] with roRegions := [] }
    have hwf : env.WFRo :=
      Env.wf_of_ro trivial fun r _ _ _ _ _ _ _ h1 _ ↦ by simp [env, Env.ofMachine] at h1
    have hm : Match env (initRo [] []) m :=
      match_ofMachine_ro trivial trivial trivial trivial trivial
    refine ProverX64V3Clmul.Pool.exec_at_ro hk hres hwf (fun l hl ↦ by cases hl) hpc hm
      fun st' hm' hpc' ↦ .done _ ⟨hpc', ?_, fun r h1 ↦ ?_, Match.dmem_eq_ro hm' hwf hm0, hm'.df⟩
    · rw [NativeRustcX64.reg, hm'.regs _ _ hax]
      rfl
    · rcases hr r (mem_allRegs r) with h | h
      · exact absurd (Reg64.eq_of_beq h) h1
      · exact hm'.regs r _ h

/-- **The epilogue**, checked by `epOk`: it returns to the word at `RSP + frameBytes N`, the
pushed registers the words below it. -/
theorem ep_block {blk : List Directive} {off N : Nat} (hk : blk.IsInfixAt Host.prog off)
    (hok : epOk blk N = true) (st : MachineState) (hpc : st.pc = Host.addrOf off)
    (hnw : NoWrap (reg st.data .rsp) (frameBytes N + 8))
    (hmap : Mapped st.data.dmem (reg st.data .rsp) (frameBytes N + 8)) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Int64.ofBitVec (BitVec.ofNat 64 (ProverAsm.Runtime.wordOf st.data.dmem
        (reg st.data .rsp + BitVec.ofNat 64 (frameBytes N)) 8)) ∧
      reg st'.data .rsp = reg st.data .rsp + BitVec.ofNat 64 (frameBytes N + 8) ∧
      (∀ i < (pushed N).length, reg st'.data ((pushed N).getD i .rax) =
        BitVec.ofNat 64 (ProverAsm.Runtime.wordOf st.data.dmem (reg st.data .rsp +
          BitVec.ofNat 64 (locals N + 8 * ((pushed N).length - 1 - i))) 8)) ∧
      (∀ r, r ≠ .rsp → r ∉ pushed N → reg st'.data r = reg st.data r) ∧
      st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df) st := by
  unfold epOk at hok
  generalize hres : exec blk (epS N) = res at hok
  match res, hok with
  | some (S, x), hok =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true,
      List.mem_range, Bool.or_eq_true] at hok
    obtain ⟨⟨⟨⟨hx, hm0⟩, hsp⟩, hpu⟩, hr⟩ := hok
    subst hx
    set m := st.data
    let env : Env :=
      { Env.ofMachine m [(reg m .rsp, frameBytes N + 8)] with roRegions := [0] }
    have hreg0 : env.regions[0]? = some (reg m .rsp, frameBytes N + 8) := rfl
    have hwf : env.WFRo := by
      refine Env.wf_of_ro ⟨⟨hmap, hnw⟩, trivial⟩ ?_
      intro r r' b b' l l' hro _ h1 _
      have := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, Env.ofMachine, List.length_cons, List.length_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hro this
      omega
    have hm : Match env (epS N) m := by
      refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
      show reg m .rsp = (Sym.ptr 0 ((0 : Nat) : Int)).eval env
      rw [eval_ptr hreg0, BitVec.add_zero]
    -- A load of the region is the word of memory there.
    have hld : ∀ o, (Sym.load 0 o 8).eval env = BitVec.ofNat 64 (ProverAsm.Runtime.wordOf m.dmem
        (reg m .rsp + BitVec.ofNat 64 o) 8) := fun o ↦ by
      show env.load 0 o 8 = _
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
      rfl
    refine ProverX64V3Clmul.Pool.exec_at_ro hk hres hwf (fun l hl ↦ by cases hl) hpc hm
      fun st' hm' hpc' ↦ .done _ ⟨?_, ?_, fun i hi ↦ ?_, fun r h1 h2 ↦ ?_,
        Match.dmem_eq_ro hm' hwf hm0, hm'.df⟩
    · simp only [PcOk] at hpc'
      rw [hpc', hld]
    · rw [NativeRustcX64.reg, hm'.regs _ _ hsp, eval_ptr hreg0]
    · rw [NativeRustcX64.reg, hm'.regs _ _ (hpu i hi), hld]
    · rcases hr r (mem_allRegs r) with (h | h) | h
      · exact absurd (Reg64.eq_of_beq h) h1
      · obtain ⟨x, hx, hxr⟩ := List.any_eq_true.mp h
        exact absurd (Reg64.eq_of_beq hxr ▸ hx) h2
      · exact hm'.regs r _ h

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
