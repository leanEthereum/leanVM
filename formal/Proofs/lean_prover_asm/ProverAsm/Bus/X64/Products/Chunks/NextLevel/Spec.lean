module

public import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Task
public import ProverAsm.Bus.X64.ProductsInto.Spec

/-!
# `next_level`'s trampoline meets its job's contract (x86-64)

- `loop`: from task `t`'s head, each task (`task_step`) to the epilogue (`EpiAt`), or a stop entry.
- `claim_run`: a claim's run, the prologue, the task loop from the claim's first task and the
  epilogue: back at the return address with the claim's tasks done (`ChunksView.Done`) but on the
  trampoline's stack, the callee-saved registers and mapped memory kept, or a stop entry.
- `nextLevelJob_spec`: with `products_into` and its kernel placed (`products_into_spec`, on `Spi`
  bytes of stack) and `memcpy`'s contract on `Sm`, each below the trampoline's frame within its `S`,
  the trampoline placed at `k` meets `NextLevelJobSpec`; the claim's end is `JobSpec`'s
  postcondition by `ChunksView.Done.post`.
-/

namespace ProverAsm.Bus.X64.Products.NextLevelTramp

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.NextLevelClosure0Closure0
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.FoldScalarTramp (JF)

public section

variable [Host] {k : Nat} {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S Spi Sm : Nat} {y : ChunksView} {a h cp : BitVec 64}
  {cur : List E} {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

/-- **The task loop**: from task `t`'s head, `j` tasks before the claim's end, the epilogue or a
stop entry. -/
theorem loop (hp : Placed code k) (hpi : ProductsIntoSpec Spi) (hmc : MemcpySpec Sm)
    (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) :
    ∀ j t (st : MachineState), t + j = cl.stop → LoopAt k S y (vals cur y) cl m t st →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ EpiAt k S y (vals cur y) cl m st') st
  | 0, _, _, hj, h => absurd h.ht.2 (by omega)
  | j + 1, t, st, hj, h => (task_step hp hpi hmc hx h).bind fun st' h' ↦ by
    rcases h' with hs | ⟨-, hl⟩ | ⟨-, he⟩
    · exact .done _ (.inl hs)
    · exact loop hp hpi hmc hx j (t + 1) st' (by omega) hl
    · exact .done _ (.inr he)

/-- **A claim's run**: the prologue, the task loop, the epilogue: back at the return address, the
claim's tasks done but on the trampoline's stack, the callee-saved registers and mapped memory
kept, the direction flag clear; or a stop entry. -/
theorem claim_run (hp : Placed code k) (hpi : ProductsIntoSpec Spi) (hmc : MemcpySpec Sm)
    (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      y.Done (vals cur y) m.dmem cl (scratch m S) cl.stop st.data.dmem ∧ Saved m st.data ∧
      st.data.df = false) ∨ AtStop st) ⟨m, Host.addrOf (k + 0)⟩ :=
  (prologue hp hx).bind fun st1 h1 ↦
    (loop hp hpi hmc hx (cl.stop - cl.start) cl.start st1 (by have := hx.lt; omega) h1).bind
      fun st2 h2 ↦ by
        rcases h2 with hs | he
        · exact .done _ (.inr hs)
        exact (epilogue hp hx he).mono fun st3 ⟨hpc, hrsp, hd, hsv, hdf⟩ ↦
          .inl ⟨hpc, hrsp, hd ▸ he.done, hsv, hdf⟩

/-- **`next_level`'s trampoline meets its job's contract**: placed at `k`, with `products_into`
placed at `kpi` and its kernel at `kk` (`products_into_spec`, on a stack of `Spi` bytes) and
`memcpy`'s contract on `Sm`, each within the trampoline's `S` below its frame. -/
theorem nextLevelJob_spec {kpi kk : Nat} (hp : Placed code k)
    (hpp : Placed ProverX64V3Clmul.Bus.GkrProductsInto.code kpi)
    (hpk : Placed ProverX64V3Clmul.Bus.ProductsIntoClosure0.code kk) (hmc : MemcpySpec Sm)
    (hSmi : Sm + 3704 ≤ Spi) (hSk : 4096 ≤ Spi)
    (hSpi : Spi + 12376 ≤ S) (hSm : Sm + 12376 ≤ S) (rt : Runtime) (dtp : Nat) (cell : BitVec 64) :
    NextLevelJobSpec rt S dtp cell := by
  have hpi : ProductsIntoSpec Spi := ProverAsm.Bus.X64.ProductsInto.products_into_spec hpp hpk hmc hSmi hSk
  intro y vt a h cp cur inputs hch hnwh hinro hw hd8 hl4 hcur T tbs _ cl hcl σ lines m hpre
  obtain ⟨⟨hrdi, hrsi, hrdx, hst, -, hJ, -, ⟨hinv, hro, hreads, hap⟩, -, hdf⟩, -, hrt, hts, hoff⟩ :=
    hpre
  have hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m :=
    { st := hst, hSpi := hSpi, hSm := hSm, rdi := hrdi, rsi := hrsi, rdx := hrdx, lt := hcl.1,
      le := hcl.2.1, inv := hinv, J := hJ, df := hdf, chain := hch, nwh := hnwh, w512 := hw,
      dst8 := hd8, len4 := hl4, cur63 := hcur, ro := hro, reads := hreads, ap := hap,
      inro := hinro, rtat := hrt, offrt := hoff }
  have hentry : Kraken.label! (trampoline 5) = Host.addrOf (k + b0Offset) := hp.label entry_at
  show Eventually (step1 Host.exe) _ ⟨m, Kraken.label! (trampoline 5)⟩
  rw [hentry]
  refine (claim_run hp hpi hmc hx).mono fun st hst' ↦ ?_
  rcases hst' with ⟨hpc, hrsp, hD, hsv, hdf'⟩ | hstop
  · exact .inl ⟨hpc, hrsp, ChunksView.Done.post (fits hx.len4) hx.inv.2.2.1 (J := JF y inputs)
      (fun _ hp ↦ .inl (.inl hp)) hx.inv.2.1 hst hrt hts hoff hD hsv hdf'⟩
  · exact .inr hstop

end

#guard_axioms nextLevelJob_spec

end ProverAsm.Bus.X64.Products.NextLevelTramp
