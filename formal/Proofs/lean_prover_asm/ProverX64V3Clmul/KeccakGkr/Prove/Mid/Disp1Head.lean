module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Site

/-!
# `map_collect`'s `BitFold`s dispatch: its head (x86-64)

`head_of_c746`: at the head's cut (`c746`, `P746`) the machine is at the kit's head (`AtHead`) of
the site `kitK1`, `n` the groups' count, away from the cuts since `c746` itself, with the run's blocks
`blk731`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

public section

variable [Host] {k : Nat} {c : Call}

/-- The groups' count is a word. -/
theorem nG_lt {g : Nat → BitVec 64} {d : MachineData} (h : P702 c g d) : nG c < 2 ^ 64 :=
  lt_of_le_of_lt h.groupsLen.2 (g 100).isLt

/-- **The head**: at `c746` with `P746`, the run at `RunAt … lines (blk731 c g) … σc`, the machine
is at `kitK1`'s head, `n` the groups' count. -/
theorem head_of_c746 {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c746 (P746 c) g st) {lines : Nat → BitVec 64 × Nat}
    {σc : RtState} (hrun : RunAt c lines (blk731 c g) (sp1 c) σc st.data) :
    AtHead kitK1 k c c746 (P746 c) g st (fun _ ↦ False) lines (blk731 c g) σc (nG c) st := by
  have hP := hA.p
  have hb0 := region0 hA (A := c746) rfl
  have hrax : reg st.data .rax = g 113 := hA.m.regs .rax (.var 113) rfl
  have hr14 : reg st.data .r14 = g 102 := hA.m.regs .r14 (.var 102) rfl
  have hrsp : reg st.data .rsp = c.base + 16#64 := by
    rw [show reg st.data .rsp = _ from hA.m.regs .rsp (.ptr 0 16) rfl]
    show (c746.envAt k g st.data).base 0 + BitVec.ofInt 64 16 = _
    rw [Env.base_eq hb0]
    rfl
  have hrbp : reg st.data .rbp = g 105 := hA.m.regs .rbp (.var 105) rfl
  -- table 1's slots' buffer at code `0` (region `0`'s `16`), as RBP
  have hw16 : WordAt st.data.dmem (c.base + BitVec.ofNat 64 16) 8 (g 105).toNat := by
    refine ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun i hi ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    have hw : (⟨0, 16, 8, .var 105⟩ : Write) ∈ c746.words :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    have := hA.m.known _ hw i hi
    rw [Env.base_eq hb0] at this
    rw [add_add_ofNat]
    exact this
  refine ⟨hA.pc, hrsp, ?_, ?_, nG_lt hP.p.p.p, Away.of_at2 hA hrun hP.p.p.p.k.df, ?_,
    .inl (by simp [kitK1])⟩
  · show BinOp.apply .add .W64 (reg st.data .rax) (addrOf ProverX64V3Clmul.Mle.FillTab.inTaskDtpoff) =
      c.X.it
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hrax, hP.p.tb]
    rfl
  · show reg st.data .r14 = _
    rw [hr14]
    exact hP.p.p.p.groupsLen.1
  · intro r hr
    simp only [kitK1, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · -- `&groups`, region `0`'s `104`
      show reg st.data .r15 = c.base + BitVec.ofNat 64 104
      rw [show reg st.data .r15 = _ from hA.m.regs .r15 (.ptr 0 104) rfl]
      show (c746.envAt k g st.data).base 0 + BitVec.ofInt 64 104 = _
      rw [Env.base_eq hb0]
      rfl
    · show reg st.data .rbp = BitVec.ofNat 64 (wordOf st.data.dmem (c.base + BitVec.ofNat 64 16) 8)
      rw [hrbp, hw16.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end ProverX64V3Clmul.KeccakGkr.Prove
