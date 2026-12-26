module

public import ProverX64V3Clmul.Pool.Leaves.BlockLoop
public import ProverX64V3Clmul.Pool.Leaves.Site
public import ProverAsm.Bus.X64.ProductsInto.Spec

/-!
# `build_leaves`' trampoline meets the pool's contract

`leaves_jobSpec`: placed at `k`, with `fill`, `products_into` and `memcpy` meeting their contracts
on a stack of `S'` bytes, and the frame's `fsz` bytes on top of that within the claim's `S`, the
trampoline meets `JobSpec` for `build_leaves`' job: on every claim, from its precondition, it
returns with memory its tasks' effect (`leavesEff`) outside the scratch stack and the memory the
runtime may change, the runtime as it was (`RtStep` to the same scratches' lines), or it stops
where the Rust panics. `buildLeaves_jobSpec` is `BuildLeavesJobSpec`, with `products_into` and its kernel
placed (`products_into_spec`, `memcpy`'s contract on `Sm`, `Sm + 3704 ≤ S'`, `4096 ≤ S'`).
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Bus.X64 (ProductsIntoSpec)
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0 (code)

public section

/-- The memory before task `t` is the claim's start's off the output. -/
theorem before_off {y : LeavesJob} (hf : LevelsFit y) {start t : Nat} {d : DataMem} {p : BitVec 64}
    (hp : ¬ y.Out p) : (before y start t d).get? p = d.get? p :=
  foldl_out hf _ d fun _ _ h ↦ hp (taskW_out h)

section
variable [Host] {k : Nat}

/-- **`build_leaves`' trampoline meets the pool's contract.** -/
theorem leaves_jobSpec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {S S' : Nat} (hS : S' + fsz ≤ S)
    (hfs : FillSpec rt S') (hps : ProductsIntoSpec S') (hms : MemcpySpec S') {T : Nat}
    {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64} {y : LeavesJob} {vt : BitVec 64}
    {Ready : Claim → DataMem → Prop} (hf : LeavesFilled y) :
    JobSpec rt S T tbs off (leavesJob y vt) cell (LeavesInv y) (LeavesJ y) Ready (leavesEff y) Eq
      (fun _ ↦ []) := by
  rintro - c ⟨hcs, hcn, -⟩ σ lines m ⟨⟨hrdi, hrsi, hrdx, hst, hal, hJ, -, hinv, -, hdf⟩, -, hrt, hts, hoff⟩
  let x : Ctx := ⟨m, rt, S, S', T, tbs, off, σ, lines, c.start, c.stop, y⟩
  have hx : Ok x := ⟨hrdi, hrsi, hrdx, hcs, hcn, hst, hal, hS, hJ, hinv, hf, hdf, hrt, hts, hoff⟩
  have hentry : (leavesJob y vt).entry = Host.addrOf (k + entry.i) :=
    hp.label (j := 0) ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0.entry_at
  rw [hentry]
  have hlf : LevelsFit y := levelsFit_of hinv
  refine (trampoline_run (x := x) hp hdk hx hfs hps hms).mono fun st h ↦ h.imp (fun h ↦ ?_) id
  obtain ⟨hpc, hsp, hsv, hso, ⟨σ', hrtσ, htls, hlive, hown, -, hhole, hthr⟩, hmem, hdf'⟩ := h
  have hnoNew : ∀ p, ¬ NewLive σ σ' T lines lines p := fun p ⟨b, hb, hnew, hnl, _⟩ ↦ by
    rw [hlive] at hb
    rcases hnew with h | ⟨i, hi, he⟩
    · exact h hb
    · exact hnl i hi he
  refine ⟨hpc, hsp, σ', lines, ⟨⟨leavesEff y c m.dmem, rfl, fun p hp ↦ ?_⟩,
      ⟨hsv.1, fun p hp ↦ hsv.2 p fun h ↦ hp (.inl h)⟩, hdf',
      hhole⟩,
    ⟨hrtσ, htls, fun i hi p hp ↦ .inr (.inr ⟨i, hi, hp⟩), fun b hb _ ↦ by rw [hlive]; exact hb,
      fun p hp ↦ (hown p hp).elim .inl fun h ↦ .inr (.inl h),
      fun b hb hn ↦ absurd (by rw [hlive] at hb; exact hb) hn, hthr⟩, fun _ h ↦ by cases h⟩
  rw [leavesEff_eq]
  by_cases ho : y.Out p
  · exact hmem p ho
  · have hlo : ∀ q, InRange x.lo (x.fb - x.lo).toNat q → scratch m S q := fun q h ↦ by
      have := hx.fb_toNat; have := hx.lo_toNat; have := hx.big; have := hx.rsp_toNat
      have e : (x.fb - x.lo).toNat = x.fb.toNat - x.lo.toNat := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      rw [e, inRange_iff (by omega)] at h
      exact hx.scratchOf h.1 (by have : fsz = 64752 := rfl; omega)
    rw [hso p fun h ↦ h.elim (fun h ↦ hp (.inl h)) fun h ↦ h.elim
        (fun h ↦ h.elim (fun h ↦ hp (.inl (hlo p h))) fun h ↦ h.elim (fun h ↦ hp (.inr ⟨.inl h, hnoNew p⟩)) ho)
        fun h ↦ hp (.inr ⟨.inr (.inl h), hnoNew p⟩),
      before_off hlf ho]

/-- **`BuildLeavesJobSpec`**, from the callees' contracts, `products_into` and its kernel placed at
`kpi` and `kk` (`products_into_spec`, with `memcpy`'s contract on `Sm`). -/
theorem buildLeaves_jobSpec {kpi kk Sm : Nat} (hp : Placed code k) (hdk : DfKept) {rt : Runtime}
    {S S' : Nat} (hS : S' + fsz ≤ S) (hfs : FillSpec rt S')
    (hpp : Placed ProverX64V3Clmul.Bus.GkrProductsInto.code kpi)
    (hpk : Placed ProverX64V3Clmul.Bus.ProductsIntoClosure0.code kk) (hcpy : MemcpySpec Sm)
    (hSmi : Sm + 3704 ≤ S') (hSk : 4096 ≤ S') (hms : MemcpySpec S')
    (off : Nat) (cell : BitVec 64) : BuildLeavesJobSpec rt S off cell :=
  fun _ _ _ _ _ hf ↦ leaves_jobSpec hp hdk hS hfs
    (ProverAsm.Bus.X64.ProductsInto.products_into_spec hpp hpk hcpy hSmi hSk) hms hf

end

end

#guard_axioms leaves_jobSpec
#guard_axioms buildLeaves_jobSpec

end ProverX64V3Clmul.Pool.Leaves
