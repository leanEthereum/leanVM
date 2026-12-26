module

public import ProverAsm.Bus.X64.Products.Chunks.FoldScalar.Step
public import ProverAsm.Bus.X64.FoldWindow.Spec

/-!
# `fold_scalar`'s trampoline meets its job's contract (x86-64)

- `loop`: from task `t`'s head, each task (`task_step`) to the epilogue (`EpiAt`), or a stop entry.
- `claim_run`: a claim's run, the prologue, the task loop from the claim's first task and the
  epilogue: back at the return address with the claim's tasks done (`ChunksView.Done`) but on the
  trampoline's stack, the callee-saved registers and mapped memory kept, or a stop entry.
- `foldScalarJob_spec`: with the window placed (`foldWindowSpec`: `FoldWindowSpec S'` from
  `memcpy`'s contract on `Sm`, `Sm + 448 ≤ S'`) and `S' + 32 ≤ S`, the trampoline placed at `k`
  meets `FoldScalarJobSpec`; the claim's end is `JobSpec`'s postcondition by `ChunksView.Done.post`.
-/

namespace ProverAsm.Bus.X64.Products.FoldScalarTramp

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateClosure0
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Model.Gkr ProverAsm.Bus.X64.Products.ChunksArith
open ProverX64V3Clmul.Calib (stackBelow_toNat frame_noWrap)

public section

section
variable [Kraken.Labels] {S S' : Nat} {y : ChunksView} {inputs : BitVec 64 → Prop} {cl : Claim}
  {m : MachineData}

/-- The prologue's 24 bytes and the return address are the claim's stack. -/
theorem Ctx.stack24 (hx : Ctx S S' y inputs cl m) : StackOk m 24 := by
  have := hx.st.1
  have := hx.st.2.1
  have := hx.hS
  refine ⟨by omega, hx.st.2.1, fun i hi ↦ ?_⟩
  have h := hx.st.2.2 (S - 24 + i) (by omega)
  rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 24 + i) =
    rspOf m - BitVec.ofNat 64 24 + BitVec.ofNat 64 i by bv_omega] at h

/-- The environment's word is apart from the prologue's frame. -/
theorem Ctx.data_apart (hx : Ctx S S' y inputs cl m) :
    Apart (stackBelow m 24) 32 y.data 8 := by
  have hmem : (y.data, y.w0.toNat) ∈ y.words := by simp [ChunksView.words]
  have hst := hx.stack24
  have h24 := stackBelow_toNat (m0 := m) (F := 24) hst.1
  refine Or.symm (apart_of_bytes (hx.inv.1 _ hmem).2.1 (frame_noWrap hst) (by decide) (by decide)
    fun i hi hin ↦ hx.J _ ?_ (word_J hmem hi))
  have := hst.2.1
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h24]; omega), h24] at hin
  show scratchRet m S (y.data + BitVec.ofNat 64 i)
  rw [scratchRet_iff hx.st]
  have := hx.st.1
  have := hx.hS
  omega

end

variable [Host] {k : Nat} {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S S' : Nat} {y : ChunksView} {a b p c e : BitVec 64}
  {R fullRows : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E}
  {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

/-- **The task loop**: from task `t`'s head, `j` tasks before the claim's end, the epilogue or a
stop entry. -/
theorem loop (hp : Placed code k) (hfw : FoldWindowSpec S')
    (hx : Hyp rt σ T tbs dtp lines S S' y a b p c e R fullRows identity values r inputs cl m) :
    ∀ j t (st : MachineState), t + j = cl.stop →
      LoopAt k S y (vals values r identity R fullRows) cl m t st →
      Eventually (step1 Host.exe)
        (fun st' ↦ AtStop st' ∨ EpiAt k S y (vals values r identity R fullRows) cl m st') st
  | 0, _, _, hj, h => absurd h.ht.2 (by omega)
  | j + 1, t, st, hj, h => (task_step hp hfw hx h).bind fun st' h' ↦ by
    rcases h' with hs | ⟨-, hl⟩ | ⟨-, he⟩
    · exact .done _ (.inl hs)
    · exact loop hp hfw hx j (t + 1) st' (by omega) hl
    · exact .done _ (.inr he)

/-- **A claim's run**: the prologue, the task loop, the epilogue: back at the return address, the
claim's tasks done but on the trampoline's stack, the callee-saved registers and mapped memory
kept, the direction flag clear; or a stop entry. -/
theorem claim_run (hp : Placed code k) (hfw : FoldWindowSpec S')
    (hx : Hyp rt σ T tbs dtp lines S S' y a b p c e R fullRows identity values r inputs cl m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      y.Done (vals values r identity R fullRows) m.dmem cl (scratch m S) cl.stop st.data.dmem ∧
      Saved m st.data ∧ st.data.df = false) ∨ AtStop st) ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  have hst := hx.stack24
  have hS0 := hx.st.1
  have hS1 := hx.st.2.1
  have hSS := hx.hS
  have hmem : (y.data, y.w0.toNat) ∈ y.words := by simp [ChunksView.words]
  have hF := hx.valsFit
  have hnwD := hx.inv.2.2.1
  -- The prologue.
  refine (prologue hp hst hx.rdi (hx.inv.1 _ hmem).1 (hx.inv.1 _ hmem).2.1 hx.data_apart
    (by rw [hx.rsi, hx.rdx]; exact hx.lt)).bind
    fun st1 ⟨hpc1, hrbx1, hr141, hrsp1, hkp1, hso1, hk1, hsv1, hdf1⟩ ↦ ?_
  have h24 : ∀ q, InRange (stackBelow m 24) 24 q → scratch m S q := fun q hq ↦ by
    have h24 := stackBelow_toNat (m0 := m) (F := 24) hst.1
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h24]; omega), h24] at hq
    rw [scratch_iff hx.st]
    omega
  have hL : LoopAt k S y (vals values r identity R fullRows) cl m cl.start st1 := by
    refine ⟨hpc1, hrsp1, ?_, ?_, hr141, fun r hr ↦ hkp1 r (by simp at hr ⊢; tauto), hsv1,
      ⟨fun q hq ↦ (hso1 q fun h ↦ hq (h24 q h)).trans ((ChunksView.Done.start m.dmem cl _).1 q hq), hk1⟩,
      hdf1.trans hx.df, le_rfl, hx.lt⟩
    · rw [hkp1 .rsi (by simp), ← hx.rsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [hrbx1, ← hx.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine (loop hp hfw hx (cl.stop - cl.start) cl.start st1 (by have := hx.lt; omega) hL).bind
    fun st2 h2 ↦ ?_
  rcases h2 with hstop | he
  · exact .done _ (.inr hstop)
  -- The epilogue.
  have hret : ∀ j < 8, st2.data.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 j) := fun j hj ↦ by
    have hin : scratchRet m S (rspOf m + BitVec.ofNat 64 j) := by
      rw [scratchRet_iff hx.st, toNat_add_ofNat _ _ (by omega)]
      omega
    refine he.done.get? hF hnwD (fun h ↦ ?_) fun h ↦ hx.J _ hin (.inl (.inl h))
    rw [scratch_iff hx.st, toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hmap : Mapped st2.data.dmem (stackBelow m 24) 32 := fun i hi ↦ he.done.2 _ (hst.2.2 i hi)
  refine (epilogue hp hst he.pc he.sp he.sv hmap hret).mono
    fun st3 ⟨hpc3, hrsp3, hd3, hk3, hk3', hdf3⟩ ↦ .inl ⟨hpc3, hrsp3, ?_, ⟨fun r hr ↦ ?_, ?_⟩, hdf3.trans he.df⟩
  · rw [hd3]
    exact he.done
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact hk3 .rbx (by simp)
    · exact (hk3' .rbp (by simp)).trans (he.kp .rbp (by simp))
    · exact (hk3' .r12 (by simp)).trans (he.kp .r12 (by simp))
    · exact (hk3' .r13 (by simp)).trans (he.kp .r13 (by simp))
    · exact hk3 .r14 (by simp)
    · exact hk3 .r15 (by simp)
  · rw [hd3]
    exact he.done.2

/-- **`fold_scalar`'s trampoline meets its job's contract**: placed at `k`, with the window placed
at `kw` (`foldWindowSpec`, on a stack of `S'` bytes, `memcpy`'s contract on `Sm`, `Sm + 448 ≤ S'`),
`32` below the trampoline's own `S`. -/
theorem foldScalarJob_spec {kw Sm : Nat} (hp : Placed code k)
    (hpw : Placed ProverX64V3Clmul.Bus.FoldScalarClosure2.code kw) (hcpy : MemcpySpec Sm)
    (hSm : Sm + 448 ≤ S') (hS : S' + 32 ≤ S)
    (rt : Runtime) (dtp : Nat) (cell : BitVec 64) : FoldScalarJobSpec rt S dtp cell := by
  have hfw : FoldWindowSpec S' := ProverAsm.Bus.X64.FoldWindow.foldWindowSpec hpw hcpy hSm
  intro y vt a b p c e R fullRows identity values r inputs hch hnwb hw hl hd8 hsrt hR hvr hvs
    T tbs _ cl hcl σ lines m hpre
  obtain ⟨⟨hrdi, hrsi, hrdx, hst, hal, hJ, -, ⟨hinv, hro, hreads, hap⟩, -, hdf⟩, -, hrt, hts, hoff⟩ :=
    hpre
  have hx : Hyp rt σ T tbs dtp lines S S' y a b p c e R fullRows identity values r inputs cl m :=
    { hS := hS, st := hst, al := hal, rdi := hrdi, rsi := hrsi, rdx := hrdx, lt := hcl.1,
      le := hcl.2.1, inv := hinv, J := hJ, df := hdf, chain := hch, hw := hw, R0 := hR, hl := hl,
      dst8 := hd8, sorted := hsrt, vrows := hvr, vsz := hvs, nwb := hnwb, ro := hro,
      reads := hreads, ap := hap, rtat := hrt, offrt := hoff }
  have hentry : Kraken.label! (trampoline 4) = Host.addrOf (k + b0Offset) := hp.label entry_at
  show Eventually (step1 Host.exe) _ ⟨m, Kraken.label! (trampoline 4)⟩
  rw [hentry]
  refine (claim_run hp hfw hx).mono fun st h ↦ ?_
  rcases h with ⟨hpc, hrsp, hD, hsv, hdf'⟩ | hstop
  · exact .inl ⟨hpc, hrsp, ChunksView.Done.post hx.valsFit hx.inv.2.2.1 (J := JF y inputs)
      (fun _ hp ↦ .inl (.inl hp)) hx.inv.2.1 hst hrt hts hoff hD hsv hdf'⟩
  · exact .inr hstop

end

#guard_axioms foldScalarJob_spec

end ProverAsm.Bus.X64.Products.FoldScalarTramp
