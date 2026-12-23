module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsQuot
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsSpec
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitJoin
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispEnter

/-!
# `step_sums`' sums dispatch as a kit site (x86-64)

The dispatch from the head (`c1018`, `IN_TASK`'s test) to `IN_TASK` cleared (`1153`), as
`DispKitPub`'s site `K2` (directive indices of `WitnessProve.code`):

- the head `1018` (`cmpb $0, (%r13)`), `IN_TASK`'s address in R13, the task count in RBX;
- the inline path `1143` (`.LBB220_202`); `drain` returns to `1072`, the trampoline to `1151`;
  `IN_TASK` cleared from `1151` (`.LBB220_204`, also the inline path's `n = 0` branch), the
  dispatch's end `1153`;
- `data` the frame's word at code `168` (region `0`'s `184`), the vtable `sumsVt`, the trampoline
  `sumsTramp`;
- the one slot the publication writes and the join reads: the lock's address at code `296` (`1037`,
  read at `1131`); none before the inline path;
- RBP table 1's slots' buffer: the head's, which the pool path reloads from code `0` (`1134`), the
  frame's word at region `0`'s `16` (`headRegs`, `outRegs`); IN_TASK's address in R13 at the head
  and the inline path, the frame's word at region `0`'s `48` (`itO`) on the pool path; no register
  kept across `drain` (the wake loop clobbers R13 and RBP).

`AtHead` at `c1018`: `head_of_c1018`. `n2`, the task count: `n / 512`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

variable [Kraken.Labels]

/-- **The sums dispatch's site.** -/
def K2 : DispSite where
  head := 1018
  inl := 1143
  back := 1072
  tback := 1151
  clear := 1151
  done := 1153
  itS := .reg .r13
  nS := .reg .rbx
  data := 184
  vt := sumsVt
  tramp := sumsTramp
  slots := [(312, 8, .lock)]
  hslots := []
  headRegs := [(.rbp, .word 16)]
  callRegs := []
  outRegs := [(.rbp, .word 16)]
  itO := 48

/-- The task count, `⌈n / 512⌉ = n / 512`. -/
abbrev n2 (c : Call) : Nat := nM c / 512

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **The head** (`c1018`): the machine at `K2`'s head, away from the cuts since `c1018` itself,
the task count `n / 512`. -/
theorem head_of_c1018 (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st) {lines : Nat → BitVec 64 × Nat}
    {bl : List Region} {σc : RtState} (hrun : RunAt c lines bl (sp1 c) σc st.data) :
    AtHead K2 k c c1018 (P1018 c) g st (fun _ ↦ False) lines bl σc (n2 c) st := by
  have hP := hA.p
  have hb0 := region0 hA (A := c1018) rfl
  have hlt := nM_lt he
  refine ⟨hA.pc, ?_, ?_, ?_, by show nM c / 512 < 2 ^ 64; omega, Away.of_at2 hA hrun hP.p.1.p.k.df, fun r hr ↦ ?_, .inr ?_⟩
  · rw [show rspOf st.data = _ from hA.m.regs .rsp (.ptr 0 16) rfl]
    show (c1018.envAt k g st.data).base 0 + BitVec.ofInt 64 16 = _
    rw [Env.base_eq hb0]
    rfl
  · show reg st.data .r13 = c.X.it
    rw [show reg st.data .r13 = g 112 from hA.m.regs .r13 (.var 112) rfl]
    exact hP.p.1.p.tls.1
  · show reg st.data .rbx = _
    rw [show reg st.data .rbx = g 125 from hA.m.regs .rbx (.var 125) rfl]
    exact hP.tasks
  · simp only [K2, List.mem_singleton] at hr
    subst hr
    show reg st.data .rbp = BitVec.ofNat 64 (wordOf st.data.dmem (c.base + BitVec.ofNat 64 16) 8)
    rw [show reg st.data .rbp = g 105 from hA.m.regs .rbp (.var 105) rfl]
    have hmem : (⟨0, 16, 8, .var 105⟩ : Write) ∈ c1018.words := by
      simp [c1018, base, wordsHead, wordsDiv, words919, words883, groupWords]
    have hw : WordAt st.data.dmem (c.base + BitVec.ofNat 64 16) 8 (g 105).toNat := by
      refine ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun i hi ↦ ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      rw [add_add_ofNat]
      have := hA.m.known _ hmem i hi
      rwa [Env.base_eq hb0] at this
    exact (ProverX64V3Clmul.Pool.GPowers.ofNat_wordOf hw).symm
  · -- `IN_TASK`'s address, the frame word at code `32`
    show WordAt st.data.dmem (c.base + BitVec.ofNat 64 48) 8 c.X.it.toNat
    have hmem : (⟨0, 48, 8, .var 112⟩ : Write) ∈ c1018.words := by
      simp [c1018, base, wordsHead, wordsDiv, words919, words883, tlsWords]
    rw [← hP.p.1.p.tls.1]
    refine ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun i hi ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    rw [add_add_ofNat]
    have := hA.m.known _ hmem i hi
    rwa [Env.base_eq hb0] at this

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.head_of_c1018

end ProverX64V3Clmul.KeccakGkr.Prove
