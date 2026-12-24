module

public import ProverAsm.Layout.FillJob.Block.InitCall
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Bus.X64.LayoutTables.Contract

/-!
# The fills' block closures: `clmul` called from a cut

A block closure's `FillCtx::g_at` past `TABLES[0]` multiplies `TABLES[0][x mod 2^16]` by `TABLES[1][x / 2^16]` with
`verifier::field::clmul` (`ClmulSpec`), entered at the frame's base (the callees' return slot, `fsz = 8`). Its cut
proofs (`Block.Base`) take the call through `At2.call`; this module gives what that asks:

- `clmulPre_of`: `clmul`'s precondition at the call, its stack the block's below the frame and its tables as at
  the start;
- `clmulCall_step`: the call's leaf from a cut `A` to the cut `B` after it, its effect on the scratch stack below
  the frame (outer memory), apart from every region of `A` (`hap`; a born region, `TABLES`' buffers, is apart from
  the stack by the runtime's invariant, which the cut's facts give).
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Bus.X64.LayoutTables (ClmulPre ClmulPost ClmulSpec clmulLabel tablesAt_below)

@[expose] public section

section
variable [Host] {rt : Runtime} {S frameSize Sc : Nat} {T : Nat} {σ0 : RtState} {lines0 : Nat → BitVec 64 × Nat}
  {m0 : MachineData} {k : Nat}

/-- **`clmul`'s precondition** at `d1`, entered at the frame's base with `Sc + 8 ≤ S` bytes of stack: its stack
among the block's (kept mapped), its tables as at the start. -/
theorem clmulPre_of {d1 : MachineData} (hstk : StackOk m0 S) (hSc : Sc + 8 ≤ S)
    (htab : ProverAsm.Statement.TablesAt m0 S ProverAsm.Statement.Bus.clmulRodata)
    (hrsp : rspOf d1 = Fragment.fragBase m0) (hk : Kept m0.dmem d1.dmem)
    (hb : ∀ t ∈ ProverAsm.Statement.Bus.clmulRodata, ∀ i < t.2.length,
      d1.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) =
        m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)) :
    ClmulPre Sc d1 := by
  have hstk0 := hstk
  obtain ⟨hS0, hS1, hmapS⟩ := hstk
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat (x := rspOf m0) hS0
  have hsub1 : (rspOf d1 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 8 - Sc := by
    rw [Fragment.sub_toNat (by rw [hrsp, hfb]; omega), hrsp, hfb]
  refine ⟨⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; omega, fun i hi ↦ ?_⟩,
    tablesAt_below htab hS0 hSc hrsp hb⟩
  have hin : scratchRet d1 Sc (rspOf d1 - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i) := by
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsub1]; omega), hsub1,
      toNat_add_ofNat _ _ (by rw [hsub1]; omega), hsub1]
    omega
  obtain ⟨j, hj, he⟩ := Fragment.off_of_inRange (by unfold NoWrap; rw [hsub]; omega)
    (scratchRet_below hrsp hSc hstk0 hin)
  rw [he]
  exact hk _ (hmapS j hj)

variable {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A call of `clmul`** from cut `A` (region 0 the frame) to the cut `B` after it, with `Sc + 8 ≤ S` bytes of
stack: the leaf's state `st1` at the call (RSP the frame's base), `clmul`'s tables as at the start, every region of
`A` apart from `clmul`'s stack; `B`'s new regions, aliases, bounds, dirty ranges and facts from `clmul`'s
contract. -/
theorem clmulCall_step (hc : ClmulSpec Sc) (hSc : Sc + 8 ≤ S) (hstk : StackOk m0 S)
    (hnw : NoWrap (rspOf m0) frameSize)
    (htab : ProverAsm.Statement.TablesAt m0 S ProverAsm.Statement.Bus.clmulRodata)
    (hA : At2 k m0 8 (OutB S frameSize σ0 T lines0 m0) H A P g st)
    (h0 : A.rs[0]? = some (17, frameSize + 8)) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call clmulLabel i))
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res [] A B p Sy lim [] [] = true)
    (hb : ∀ t ∈ ProverAsm.Statement.Bus.clmulRodata, ∀ j < t.2.length,
      st1.data.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 j) =
        m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 j))
    (hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ j < n, ¬ scratch st1.data Sc (b + BitVec.ofNat 64 j))
    (hfr : ∀ st2 : MachineState, Saved st1.data st2.data →
      Fresh2 m0 st2.data (OutB S frameSize σ0 T lines0 m0) B (gC σ res [] (A.envAt k g st.data) st2.data) p)
    (hal : ∀ st2 : MachineState, ClmulPost Sc st1.data st2.data → ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ st2 : MachineState, ClmulPost Sc st1.data st2.data → ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2)
    (hcov : ∀ (d : MachineData) a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ []) a ∨ H g a →
      InLim (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d) B.dirty a ∨
        H' (gC σ res [] (A.envAt k g st.data) d) a ∨ OutB S frameSize σ0 T lines0 m0 a ∨ Unm m0 a)
    (hP : ∀ st2 : MachineState, ClmulPost Sc st1.data st2.data →
      P' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k m0 8 (OutB S frameSize σ0 T lines0 m0) H' B P' (gC σ res [] (A.envAt k g st.data) st2.data) st2)
      st1 := by
  have hr0 := Fragment.region0 hA h0 st.data
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr0]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hPc : ClmulPre Sc st1.data := clmulPre_of hstk hSc htab hrsp1 hk1 hb
  refine At2.call hA hm hpc hc hPc hi hok (Rc := scratch st1.data Sc) fun st2 hq ↦ ?_
  refine ⟨⟨hq.2.2.2.1.mono fun a h ↦ .inr (.inl h),
      fun a h ↦ .inl (scratch_outB hrsp1 hSc hstk.1 hnw h),
      fun r b n hr j hj h ↦ hap r b n hr j hj h, hq.1.2, hq.1.1⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, hfr st2 hq.1, hal st2 hq, hbd st2 hq, hcov st2.data, hP st2 hq⟩

end

end

end ProverAsm.Layout.FillJob.Block
