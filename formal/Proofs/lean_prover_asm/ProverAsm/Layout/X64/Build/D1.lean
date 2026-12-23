module

public import ProverAsm.Layout.X64.Build.S1
public import ProverAsm.Layout.X64.Build.D1Walks
public import ProverAsm.Layout.X64.Build.WalkOk
public import Elf.X64.Sym.Cfg.Div

/-!
# `g_powers`' dispatch (D1): its steps

D1 begins at `cT`, which never mentions the `Pool`'s ghosts: `At2.update` pins them there (`pinPool`), the `Pool`
(83), `TOPOLOGY`'s counts (84, 85) and the workers (86), from `PoolReady` at the start. The facts from `cD` on
(`PD`) are `PT`'s with those ghosts: the runtime along the fragment (`RunB`) keeps the bytes the dispatch reads,
so the pool is ready there again (`poolReady_at`).

- `pool_off`, `lcpi_off`: the `Pool`'s 640 bytes and `.LCPI325_0`'s 16 are none of S1's regions at the start, and
  `.LCPI325_0` is not outer memory;
- `cT_step`: `wT` panics (`panic_fmt`, 1296) or sets `IN_TASK`, to `cDb`, the `Pool` and the constant new; the
  statics' and the `Pool`'s words, kept since the start, take it to `cD` (`At2.withWords`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (RtK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

section
variable [Host]

/-- The facts from `cD` on: `PT`'s; the `Pool` (ghost 83) at `pool`, the workers (86) at `wp`, `TOPOLOGY`'s
counts (84, 85) adding to `T`; `.LCPI325_0`'s base (87) its label. -/
def PD (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (tlsIndex : BitVec 64)
    (k : Nat) (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PT rt σs T pool wp cell sc tlsIndex k tb it m0 g d ∧ g 83 = pool ∧ g 86 = wp ∧
    (g 84).toNat + (g 85).toNat = T ∧ g 87 = addrOf ".LCPI325_0"

variable {rt : Runtime} {σs : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {tlsIndex : BitVec 64} {k : Nat} {tb it : BitVec 64} {m0 : MachineData} {d : MachineData}

/-- `PT` reads no ghost from 57 on. -/
theorem PT.congr {g g' : Nat → BitVec 64} (h : PT rt σs T pool wp cell sc tlsIndex k tb it m0 g d)
    (he : ∀ j < 57, g' j = g j) : PT rt σs T pool wp cell sc tlsIndex k tb it m0 g' d := by
  obtain ⟨⟨⟨hdf, h18, h19, h56, hσ, h26⟩, σ, hr, hb⟩, h23⟩ := h
  refine ⟨⟨⟨hdf, by rw [he 18 (by omega)]; exact h18, by rw [he 19 (by omega)]; exact h19,
    by rw [he 56 (by omega)]; exact h56, fun j h1 h2 => by rw [he j (by omega)]; exact hσ j h1 h2,
    by rw [he 26 (by omega)]; exact h26⟩, σ, hr, by rw [he 22 (by omega), he 26 (by omega)]; exact hb⟩,
    by rw [he 23 (by omega)]; exact h23⟩

end

/-! ## The new regions at the start -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- A byte of `labR`'s regions is none of the pool's memory. -/
theorem lab_notPool (h : BuildPre rt S σs T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0)
    {x : Label × Nat × Nat} (hx : x ∈ labR) {q : BitVec 64} (hq : InRange (addrOf x.1) x.2.2 q)
    (hp : PoolMem pool wp T m0.dmem q) : False := by
  have hsa := h.frame.sharedApart.1 q hp
  have ro : ∀ r, r ∈ ProverAsm.Statement.vtableRegions buildVtables → InRange r.1 r.2 q → False :=
    fun r hr hin => by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hin
      exact ((h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hr)))).2 j hj).2 hp
  have vt : ∀ l, l ∈ [arithVtableLabel, setVtableLabel, derefVtableLabel, jumpVtableLabel, keccakVtableLabel] →
      InRange (addrOf l) 56 q → False := fun l hl hin =>
    ro (addrOf l, 56) (List.mem_map_of_mem (f := fun v : Label × Nat => (addrOf v.1, v.2))
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun l => (l, 56)) hl)))) hin
  simp only [labR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hsa (.inl hq)
  · exact hsa (.inr (.inl hq))
  · exact hsa (.inr (.inr (.inr hq)))
  · -- `GLOBAL_COLUMN_BASES`: one of the tables
    have hts : (globalColumnBasesLabel, [6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes) ∈
        buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++
          tableFillTables ++ keccakPaddingTables :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    have hlen : ([6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes).length = 48 := by decide
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 =>
        ((Kraken.label! t.1).toBitVec, t.2.length)) hts)))).2 j (by rw [hlen]; exact hj)
    exact this.2 hp
  all_goals exact vt _ (by simp) hq

/-- **The `Pool`'s bytes are none of S1's regions** at the start. -/
theorem pool_off (h : BuildPre rt S σs T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) {q : BitVec 64}
    (hp : PoolMem pool wp T m0.dmem q) : ¬ InRegions (buildRegions (tb + dtpoff) m0) q := by
  obtain ⟨-, -, hga, hreg⟩ := h.frame.sharedApart.2.2.2 q (.inl hp)
  have got : ∀ l ∈ runtimeSyms, InRange (gotAddr l) 8 q → False := fun l hl hin => by
    obtain ⟨i, hi, rfl⟩ := inRange_eq hin
    exact hga l hl i hi (by unfold InRange; simp)
  have rd : ∀ {r}, r ∈ buildReads proveBuildLoc m0 → InRange r.1 r.2 q → False := fun hr hin =>
    hreg ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hr))),
      hin⟩
  rintro ⟨r, hr, hin⟩
  simp only [buildRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with (((((rfl | rfl | rfl) | (rfl | rfl)) | ⟨l, hl, rfl⟩) | ⟨x, hx, rfl⟩) | rfl)
  · exact hreg ⟨_, List.mem_append_right _ List.mem_cons_self, hin⟩
  · exact rd (by simp [buildReads]) hin
  · exact rd (by simp [buildReads]) hin
  · exact got "malloc" (by simp [runtimeSyms]) hin
  · exact hreg ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))), hin⟩
  · exact got l ((by decide : ∀ l ∈ gotS1, l ∈ runtimeSyms) l hl) hin
  · exact lab_notPool h hx hin hp
  · exact rd (by simp [buildReads]) hin

/-- **`.LCPI325_0`'s bytes are not outer memory**: not the stack, the runtime's, unmapped, the pool's memory or
a scratch's. -/
theorem lcpi_notOut (h : BuildPre rt S σs T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {i : Nat} (hi : i < 16) :
    ¬ OutB S σs pool wp T sc (tb + dtpoff) m0 (addrOf ".LCPI325_0" + BitVec.ofNat 64 i) := by
  obtain ⟨-, hmap, -, hby⟩ := lcpi0_ok (σ := σs) h hS
  have hts : (".LCPI325_0", nibbleReduceBytes) ∈ buildTables ++ blockLanesTables ++ runRodata ++
      ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))))
  have hro := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 =>
      ((Kraken.label! t.1).toBitVec, t.2.length)) hts)))).2 i hi
  have hrod : (addrOf ".LCPI325_0", 16) ∈ buildReads proveBuildLoc m0 ++ [(tb + dtpoff, 1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
      (ProverAsm.Statement.vtableRegions buildVtables ++ ProverAsm.Statement.tlsIndexRegions [tlsIndex] ++
        buildRod) :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun t : Label × List UInt8 => ((Kraken.label! t.1).toBitVec, t.2.length)) hts)))
  rintro ⟨hd, -⟩
  rcases hd with hs | ho | hn | hp | hf
  · exact (hby i hi).2 (scratchRet_of_scratch hs)
  · exact (hby i hi).1 ho
  · have := hmap i hi
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this
  · exact hro.2 hp
  · rcases hf with ⟨j, hj, hin⟩ | ho | hn
    · have hreg : InRegions (sc.regions T) (addrOf ".LCPI325_0" + BitVec.ofNat 64 i) := by
        rcases hin with hin | hin
        · exact ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩, hin⟩
        · exact ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
            List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩
      exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hreg ⟨_, hrod, inR _ hi⟩
    · exact (hby i hi).1 ho
    · have := hmap i hi
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this

end

end

end ProverAsm.Layout.X64.Build
