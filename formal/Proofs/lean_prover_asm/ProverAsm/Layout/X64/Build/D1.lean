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
  statics' and the `Pool`'s words, kept since the start, take it to `cD` (`At2.withWords`);
- `cD_step`: `wD` runs `g_powers` inline (`c377`, `PD`), stops (`slice_index_fail`, 1347) or publishes the job, to
  the wake loop's head (`cWH`, worker `1` new, apart from the `Pool` by `PoolPre.workers`) or `drain`'s call (`cS`).
  Past the publication the `Pool` and the parker words are written, so the facts there (`PW`) keep `KeptBytes`
  but those (`PoolW`, `RunW`).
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

/-- The dispatch's facts, the runtime along the fragment `R`: `PT`'s with `R` for `RunB`, but the buffer only empty
when `n = 0`; the `Pool` (ghost 83) at `pool`, the workers (86) at `wp`, `TOPOLOGY`'s counts (84, 85) adding to `T`;
`.LCPI325_0`'s base (87) its label.

The buffer's disjunct is `PT`'s weakened for `drain`: a zero-size block may be a scratch's empty line, which `drain`
may drop from the live blocks (`RtStep`). Strengthen it back once live blocks are nonempty (`a-rtdecide`). -/
def PR (R : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (k : Nat)
    (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ((PB k it m0 g d ∧ ∃ σ, R σ d ∧
    (g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d)) ∧ g 23 = tb) ∧
    g 83 = pool ∧ g 86 = wp ∧ (g 84).toNat + (g 85).toNat = T ∧ g 87 = addrOf ".LCPI325_0"

/-- The facts from `cD` on: `PR` with `RunB`. -/
def PD (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (k : Nat) (tb it : BitVec 64) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  PR (RunB rt σs T pool wp cell sc m0) σs T pool wp k tb it m0

variable {rt : Runtime} {σs : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {k : Nat} {tb it : BitVec 64} {m0 : MachineData} {d : MachineData}

/-- `PT` reads no ghost from 57 on. -/
theorem PT.congr {g g' : Nat → BitVec 64} (h : PT rt σs T pool wp cell sc k tb it m0 g d)
    (he : ∀ j < 57, g' j = g j) : PT rt σs T pool wp cell sc k tb it m0 g' d := by
  obtain ⟨⟨⟨hdf, h18, h19, h56, hσ, h26⟩, σ, hr, hb⟩, h23⟩ := h
  refine ⟨⟨⟨hdf, by rw [he 18 (by omega)]; exact h18, by rw [he 19 (by omega)]; exact h19,
    by rw [he 56 (by omega)]; exact h56, fun j h1 h2 => by rw [he j (by omega)]; exact hσ j h1 h2,
    by rw [he 26 (by omega)]; exact h26⟩, σ, hr, by rw [he 22 (by omega), he 26 (by omega)]; exact hb⟩,
    by rw [he 23 (by omega)]; exact h23⟩

end

/-! ## The new regions at the start -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **A byte of `labR`'s regions** is one of the statics a dispatch reads (`TOPOLOGY`'s 20 bytes, `POOL`'s 12,
`GLOBAL_PANIC_COUNT`) or of the vtables and tables the fragment keeps. -/
theorem lab_in {x : Label × Nat × Nat} (hx : x ∈ labR) {q : BitVec 64}
    (hq : InRange (addrOf x.1) x.2.2 q) :
    (InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
      InRange (addrOf globalPanicCountLabel) 8 q) ∨
    InRegions (ProverAsm.Statement.vtableRegions buildVtables ++ buildRod) q := by
  have vt : ∀ l, l ∈ [arithVtableLabel, setVtableLabel, derefVtableLabel, jumpVtableLabel, keccakVtableLabel] →
      InRange (addrOf l) 56 q → InRegions (ProverAsm.Statement.vtableRegions buildVtables ++ buildRod) q :=
    fun l hl hin => ⟨(addrOf l, 56), List.mem_append_left _ (List.mem_map_of_mem
      (f := fun v : Label × Nat => (addrOf v.1, v.2))
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun l => (l, 56)) hl)))), hin⟩
  simp only [labR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (.inl hq)
  · exact .inl (.inr (.inl hq))
  · exact .inl (.inr (.inr hq))
  · -- `GLOBAL_COLUMN_BASES`: one of the tables
    have hts : (globalColumnBasesLabel, [6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes) ∈
        buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++
          tableFillTables ++ keccakPaddingTables :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    have hlen : ([6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes).length = 48 := by decide
    refine .inr ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem
      (f := fun t : Label × List UInt8 => ((Kraken.label! t.1).toBitVec, t.2.length)) hts)), ?_⟩
    dsimp only
    rw [hlen]
    exact hq
  all_goals exact .inr (vt _ (by simp) hq)

/-- A byte of `labR`'s regions is none of the pool's memory. -/
theorem lab_notPool (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    {x : Label × Nat × Nat} (hx : x ∈ labR) {q : BitVec 64} (hq : InRange (addrOf x.1) x.2.2 q)
    (hp : PoolMem pool wp T m0.dmem q) : False := by
  rcases lab_in hx hq with hs | ⟨r, hr, hin⟩
  · exact h.frame.sharedApart.1 q hp (hs.imp_right fun hs => hs.imp_right .inr)
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    exact ((h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (rod_ro hr)).2 j hj).2 hp

/-- **The `Pool`'s bytes are none of S1's regions** at the start. -/
theorem pool_off (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hp : PoolMem pool wp T m0.dmem q) : ¬ InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) q := by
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
theorem lcpi_notOut (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {i : Nat} (hi : i < 16) :
    ¬ OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 (addrOf ".LCPI325_0" + BitVec.ofNat 64 i) := by
  obtain ⟨-, hmap, -, hby⟩ := lcpi0_ok (σ := σs) h hS
  have hts : (".LCPI325_0", nibbleReduceBytes) ∈ buildTables ++ blockLanesTables ++ runRodata ++
      ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))))
  have hro := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 =>
      ((Kraken.label! t.1).toBitVec, t.2.length)) hts)))).2 i hi
  have hrod : (addrOf ".LCPI325_0", 16) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
      (ProverAsm.Statement.vtableRegions buildVtables ++ ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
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

/-! ## Bytes -/

/-- A word of `n` bytes is below `256 ^ n`. -/
theorem wordOf_lt (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt d a n
    unfold wordOf at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hb := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 n)).getD 0)
    have hm := Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ hb)
    rw [Nat.pow_succ]
    omega

/-- Byte `i` of a word `v` that `x` holds. -/
theorem byte_of_word {d : DataMem} {a : BitVec 64} {n v : Nat} (hw : WordAt d a n v) {x : BitVec 64}
    (hx : x.toNat = v) {i : Nat} (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := by
  rw [hw.byte hi, ProverAsm.Commit.X64.Keep.byteOf_digit, hx]

/-- Byte `j + i` of a zero word. -/
theorem byte_of_zero {d : DataMem} {a : BitVec 64} {n : Nat} (hw : WordAt d a n 0) {j i : Nat} (h : j + i < n) :
    d.get? (a + BitVec.ofNat 64 (j + i)) = some (Sym.byteOf 0#64 i) := by
  rw [hw.byte h, ProverAsm.Commit.X64.Keep.byteOf_digit]
  simp

/-! ## The `Pool`'s ghosts at `cT` -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- The ghosts at `cT` with the `Pool`'s pinned: the `Pool` (83), `TOPOLOGY`'s counts (84, 85), the workers (86). -/
def pinG (g : Nat → BitVec 64) (pool perf eff wp : BitVec 64) : Nat → BitVec 64 :=
  setG (setG (setG (setG g 83 pool) 84 perf) 85 eff) 86 wp

/-- **`cT` with the `Pool`'s ghosts pinned**: `cT` mentions none of them. -/
theorem pinPool {Out : BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out (fun _ _ => False) cT (PT rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st)
    (perf eff : BitVec 64) :
    At2 k m0 8 Out (fun _ _ => False) cT (PT rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0)
      (pinG g pool perf eff wp) st := by
  have hrs : ∀ j, 83 ≤ j → j ≤ 86 → ∀ p ∈ cT.rs, p.1 ≠ j := by decide
  have hP : ∀ g', (∀ j < 57, g' j = g j) →
      PT rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 g' st.data := fun g' he => hA.p.congr he
  refine (((hA.update (j := 83) (x := pool) (by decide) (hrs 83 (by decide) (by decide)) (by decide)
    (fun _ => Iff.rfl) (hP _ fun j hj => setG_ne (by omega))).update (j := 84) (x := perf) (by decide)
    (hrs 84 (by decide) (by decide)) (by decide) (fun _ => Iff.rfl) (hP _ fun j hj => ?_)).update (j := 85)
    (x := eff) (by decide) (hrs 85 (by decide) (by decide)) (by decide) (fun _ => Iff.rfl) (hP _ fun j hj => ?_)).update
    (j := 86) (x := wp) (by decide) (hrs 86 (by decide) (by decide)) (by decide) (fun _ => Iff.rfl) (hP _ fun j hj => ?_)
  · rw [setG_ne (by omega), setG_ne (by omega)]
  · rw [setG_ne (by omega), setG_ne (by omega), setG_ne (by omega)]
  · simp only [setG_ne (show j ≠ 86 by omega), setG_ne (show j ≠ 85 by omega), setG_ne (show j ≠ 84 by omega),
      setG_ne (show j ≠ 83 by omega)]

end

/-! ## `cT` to `cD` -/

/-- `.LCPI325_0`'s bytes as its two words. -/
theorem nib_lo : ∀ i (h : i < 8), nibbleReduceBytes[i]'(by unfold nibbleReduceBytes; simp; omega) =
    Sym.byteOf (BitVec.ofNat 64 0x415a776c2d361b00) i := by
  decide

theorem nib_hi : ∀ i (h : i < 8), nibbleReduceBytes[8 + i]'(by unfold nibbleReduceBytes; simp; omega) =
    Sym.byteOf (BitVec.ofNat 64 0x9982afb4f5eec3d8) i := by
  decide

/-- `cT`'s regions are S1's 18. -/
theorem cT_len (g : Nat → BitVec 64) : (cT.regions g).length = 19 := by
  simp [Cut.regions, cT, rs1, labR]

/-- `cDb`'s regions: `cT`'s, the `Pool` and `.LCPI325_0`. -/
theorem regionsD {g g' : Nat → BitVec 64} (hg : ∀ j < 83, g' j = g j) :
    cDb.regions g' = cT.regions g ++ [(g' 83, 640), (g' 87, 16)] := by
  show (rs1 ++ [(83, 640), (87, 16)]).map (fun p : Nat × Nat => (g' p.1, p.2)) =
    rs1.map (fun p : Nat × Nat => (g p.1, p.2)) ++ _
  rw [List.map_append]
  congr 1
  exact List.map_congr_left fun (p : Nat × Nat) hp => by rw [hg p.1 ((by decide : ∀ p ∈ rs1, p.1 < 83) p hp)]

/-- S1's regions have bytes. -/
theorem rs1_pos {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat} (h : (cT.regions g)[r]? = some (b, n)) :
    0 < n := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp (List.mem_of_getElem? h)
  rw [← (Prod.mk.inj he).2]
  exact (by decide : ∀ p ∈ rs1, 0 < p.2) p hp

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- A word of the start that the fragment keeps, byte `j + i` of it at `d` byte `i` of `x`. -/
theorem kept_word {d : MachineData} (hK : ReadyKept pool wp T cell sc m0 d) {b : BitVec 64} {n v : Nat}
    (hw : WordAt m0.dmem b n v) (hk : ∀ i < n, KeptBytes pool wp T cell sc m0.dmem (b + BitVec.ofNat 64 i))
    {x : BitVec 64} (hx : x.toNat = v) {i : Nat} (hi : i < n) :
    d.dmem.get? (b + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := by
  rw [hK _ (hk i hi) (hw.1 i hi)]
  exact byte_of_word hw hx hi

/-- A zero word of the start that the fragment keeps: byte `j + i` of it at `d`. -/
theorem kept_zero {d : MachineData} (hK : ReadyKept pool wp T cell sc m0 d) {b : BitVec 64} {n : Nat}
    (hw : WordAt m0.dmem b n 0) (hk : ∀ i < n, KeptBytes pool wp T cell sc m0.dmem (b + BitVec.ofNat 64 i))
    {j i : Nat} (h : j + i < n) : d.dmem.get? (b + BitVec.ofNat 64 (j + i)) = some (Sym.byteOf 0#64 i) := by
  rw [hK _ (hk _ h) (hw.1 _ h)]
  exact byte_of_zero hw h

/-- `.LCPI325_0`'s bytes are none of the pool's memory. -/
theorem lcpi_notPool (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {i : Nat}
    (hi : i < 16) : ¬ PoolMem pool wp T m0.dmem (addrOf ".LCPI325_0" + BitVec.ofNat 64 i) := by
  have hts : (".LCPI325_0", nibbleReduceBytes) ∈ buildTables ++ blockLanesTables ++ runRodata ++
      ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))))
  exact ((h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 =>
      ((Kraken.label! t.1).toBitVec, t.2.length)) hts)))).2 i hi).2

/-- **`IN_TASK` set, to `cD`**: `wT` panics (`panic_fmt`, 1296) or reaches `cD`, the `Pool` and `.LCPI325_0` new;
the statics' and the `Pool`'s words, kept since the start, are its words. -/
theorem cT_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cT
      (PT rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cD
        (PD rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ AtStop st2) st := by
  obtain ⟨⟨perf, eff, ht0, ht8, ht16, hT, -⟩, hpool, -, -⟩ := h.2.2.2.2.1
  obtain ⟨hp0, hp8, hmp, hnwp, hl1, hl2, hpay, hwk, hwl, -, -, -, hnp⟩ := hpool.pool
  have hperf : (BitVec.ofNat 64 perf).toNat = perf := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ht0.2 ▸ wordOf_lt _ _ 8)]
  have heff : (BitVec.ofNat 64 eff).toNat = eff := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ht8.2 ▸ wordOf_lt _ _ 8)]
  have hA' := pinPool hA (BitVec.ofNat 64 perf) (BitVec.ofNat 64 eff)
  set g' := pinG g pool (BitVec.ofNat 64 perf) (BitVec.ofNat 64 eff) wp with hg'
  have hgl : ∀ j < 83, g' j = g j := fun j hj => by
    simp only [hg', pinG, setG_ne (show j ≠ 86 by omega), setG_ne (show j ≠ 85 by omega),
      setG_ne (show j ≠ 84 by omega), setG_ne (show j ≠ 83 by omega)]
  have hrs : cT.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨⟨hB, σ, hrb, hbuf⟩, h23⟩ := hA'.p
  have hit : g' 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  refine At2.walk (cuts := cutsD) (jt := jt) hp hA' wT ⟨trivial, trivial, trivial⟩
    ⟨fun s hl => (stop_leaf hp hA' hrs hl.1 stopsD_rsp.1 (by decide) hl.2.2).mono fun _ h => .inr h,
      fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hok := wT_d_ok.1
  have hw : writesWithin wT.S1 limT = true := by
    have := hok
    simp only [edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.2
  have hk1 : Kept m0.dmem st1.data.dmem := hA'.kept.trans (hm.kept_ro hA'.wf)
  -- the runtime and the kept bytes past `IN_TASK`'s write
  have hrb1 := RunB.walkT h hS8 hA' hrb hm hw fun q hq => by
    rcases inLim_append.mp hq with hq | hq
    · exact .inl (Fragment.inFrag_of_inLim (Fragment.region0 hA' hrs _) h.frame.noWrap (by decide) hq)
    · obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := hq
      rw [List.mem_singleton] at hq'
      subst hq'
      rw [show (cT.envAt k g' st.data).regions[4]? = some (g' 56, 1) from rfl, hit] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have hnw := hA'.wf.noWrap 4 (tb + addrOf inTaskDtpoffLabel) 1 (by rw [← hit]; rfl)
      exact .inr ((inRange_iff hnw).mpr ⟨by simpa using h1, by simpa using h2⟩)
  -- the ghosts at `cDb`
  set g'' := gOf σTD (cT.envAt k g' st.data) with hg''
  have hg2 : ∀ j, j ≠ 87 → g'' j = g' j := fun j hj => by
    show (sv σTD j).eval _ = _
    rw [show sv σTD j = .var j by simp [sv, σTD, List.lookup, show (j == 87) = false from by simpa using hj]]
    rfl
  have h83 : g'' 83 = pool := (hg2 83 (by decide)).trans (by simp [hg', pinG, setG])
  have h84 : g'' 84 = BitVec.ofNat 64 perf := (hg2 84 (by decide)).trans (by simp [hg', pinG, setG])
  have h85 : g'' 85 = BitVec.ofNat 64 eff := (hg2 85 (by decide)).trans (by simp [hg', pinG, setG])
  have h86 : g'' 86 = wp := (hg2 86 (by decide)).trans (by simp [hg', pinG, setG])
  have h87 : g'' 87 = addrOf ".LCPI325_0" := rfl
  have hlo : ∀ j < 83, g'' j = g j := fun j hj => (hg2 j (by omega)).trans (hgl j hj)
  have hregs : cDb.regions g'' = cT.regions g ++ [(pool, 640), (addrOf ".LCPI325_0", 16)] := by
    rw [regionsD hlo, h83, h87]
  have hregsT : cT.regions g' = cT.regions g := List.map_congr_left fun p hp => by
    rw [hgl p.1 ((by decide : ∀ p ∈ rs1, p.1 < 83) p hp)]
  have hlen := cT_len g
  have hlok := lcpi0_ok (σ := σs) h hS8
  have hnwL : NoWrap (addrOf ".LCPI325_0") 16 := hlok.1
  have hnwP : NoWrap pool 640 := hnwp
  have hs1 : ∀ r b n, (cT.regions g)[r]? = some (b, n) → ∀ i < n,
      InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) := fun r b n hr i hi =>
    s1_region hA rfl rfl ⟨(hgl 18 (by decide)).symm.trans hB.2.1, (hgl 19 (by decide)).symm.trans hB.2.2.1,
      (hgl 56 (by decide)).symm.trans hit⟩ hr hi
  have hS1 : ∀ r b n, r < 19 → (cDb.regions g'')[r]? = some (b, n) → (cT.regions g)[r]? = some (b, n) :=
    fun r b n hr hb => by rwa [hregs, List.getElem?_append_left (by rw [hlen]; exact hr)] at hb
  have hD18 : ∀ b n, (cDb.regions g'')[19]? = some (b, n) → b = pool ∧ n = 640 := fun b n hb => by
    rw [hregs, List.getElem?_append_right (by rw [hlen]), hlen] at hb
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    exact ⟨hb.1.symm, hb.2.symm⟩
  have hD19 : ∀ b n, (cDb.regions g'')[20]? = some (b, n) → b = addrOf ".LCPI325_0" ∧ n = 16 := fun b n hb => by
    rw [hregs, List.getElem?_append_right (by rw [hlen]; omega), hlen] at hb
    simp only [show 20 - 19 = 1 from rfl, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    exact ⟨hb.1.symm, hb.2.symm⟩
  have hD20 : ∀ r b n, 21 ≤ r → (cDb.regions g'')[r]? ≠ some (b, n) := fun r b n hr hb => by
    rw [hregs, List.getElem?_eq_none (by simp [hlen]; omega)] at hb
    cases hb
  have hapPL : Apart pool 640 (addrOf ".LCPI325_0") 16 :=
    Fragment.apart_of_disjoint (by decide) (by decide) hnwP hnwL fun p h1 h2 => by
      obtain ⟨j, hj, rfl⟩ := inRange_eq h2
      exact lcpi_notPool h hj (.inl h1)
  have hsym : ∀ {x y : BitVec 64} {n n' : Nat}, Apart x n y n' → Apart y n' x n := fun h => by
    unfold Apart at h ⊢; omega
  -- the frame and `IN_TASK`, S1's regions not read-only
  have hfr0 : ∀ b n, (cT.regions g)[0]? = some (b, n) → b = rspOf m0 - BitVec.ofNat 64 8 ∧ n = 2896 := fun b n hb => by
    have := Fragment.region0 hA hrs st.data
    rw [show (cT.envAt k g st.data).regions = cT.regions g from rfl, hb] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨this.1, this.2⟩
  have hfr4 : ∀ b n, (cT.regions g)[4]? = some (b, n) → b = tb + addrOf inTaskDtpoffLabel ∧ n = 1 := fun b n hb => by
    rw [show (cT.regions g)[4]? = some (g 56, 1) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
    exact ⟨hb.1.symm.trans ((hgl 56 (by decide)).symm.trans hit), hb.2.symm⟩
  have hfresh : Fresh2 m0 st1.data (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) cDb g'' rPool := by
    intro r hr b n hb
    rcases (show r = 19 ∨ r = 20 ∨ 21 ≤ r by have : rPool = 19 := rfl; omega) with rfl | rfl | hr2
    · obtain ⟨rfl, rfl⟩ := hD18 b n hb
      refine ⟨fun i hi => hk1 _ (hmp i hi), hnwP, fun r2 b2 n2 hne hb2 _ => ?_, fun hn => absurd (by decide) hn,
        fun _ i hi => .inl ⟨.inr (.inr (.inr (.inl (.inl (inR _ hi))))), pool_off h (.inl (inR _ hi))⟩⟩
      rcases (show r2 < 19 ∨ r2 = 19 ∨ r2 = 20 ∨ 21 ≤ r2 by omega) with hr2 | rfl | rfl | hr2
      · have hb2' := hS1 r2 b2 n2 hr2 hb2
        exact Fragment.apart_of_disjoint (by decide) (rs1_pos hb2') hnwP (hA.wf.noWrap r2 b2 n2 hb2')
          fun p h1 h2 => by
            obtain ⟨j, hj, rfl⟩ := inRange_eq h2
            exact pool_off h (.inl h1) (hs1 r2 b2 n2 hb2' j hj)
      · exact absurd rfl hne
      · obtain ⟨rfl, rfl⟩ := hD19 b2 n2 hb2
        exact hapPL
      · exact absurd hb2 (hD20 r2 b2 n2 hr2)
    · obtain ⟨rfl, rfl⟩ := hD19 b n hb
      refine ⟨fun i hi => hk1 _ (hlok.2.1 i hi), hnwL, fun r2 b2 n2 hne hb2 hro => ?_,
        fun _ i hi => lcpi_notOut h hS8 hi, fun hn => absurd hn (by decide)⟩
      have hro' : r2 ∉ roD := hro.resolve_left (by decide)
      rcases (show r2 < 19 ∨ r2 = 19 ∨ r2 = 20 ∨ 21 ≤ r2 by omega) with hr2 | rfl | rfl | hr2
      · have hb2' := hS1 r2 b2 n2 hr2 hb2
        have hnw2 := hA.wf.noWrap r2 b2 n2 hb2'
        rcases (show r2 = 0 ∨ r2 = 4 by
            simp only [roD, ro1, rLcpi0, rPool, rs1, labR, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false] at hro'
            omega) with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := hfr0 b2 n2 hb2'
          exact Fragment.apart_of_disjoint (by decide) (by decide) hnwL hnw2 fun p h1 h2 =>
            hlok.2.2.1 p ⟨_, List.mem_cons_self, h2⟩ ⟨_, List.mem_singleton_self _, h1⟩
        · obtain ⟨rfl, rfl⟩ := hfr4 b2 n2 hb2'
          exact Fragment.apart_of_disjoint (by decide) (by decide) hnwL hnw2 fun p h1 h2 =>
            hlok.2.2.1 p ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h2⟩ ⟨_, List.mem_singleton_self _, h1⟩
      · obtain ⟨rfl, rfl⟩ := hD18 b2 n2 hb2
        exact hsym hapPL
      · exact absurd rfl hne
      · exact absurd hb2 (hD20 r2 b2 n2 hr2)
    · exact absurd hb (hD20 r b n hr2)
  -- the aliases and the facts of the frame and the constant
  have hal : ∀ q ∈ cDb.aliases, q.1.eval (cDb.envAt k g'' st1.data) =
      (cDb.envAt k g'' st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    simp only [cDb, cD, aliasD, List.mem_cons, List.not_mem_nil, or_false] at hq
    have h0 : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
    rcases hq with rfl | rfl | rfl
    · show g'' 83 = g'' 83 + BitVec.ofInt 64 0
      rw [h0, BitVec.add_zero]
    · show _ = g'' 87 + BitVec.ofInt 64 0
      rw [h0, BitVec.add_zero]
      rfl
    · have e : (Sym.bin .add .W64 (.var 23) (.label inTaskDtpoffLabel)).eval (cT.envAt k g' st.data) =
          (cT.envAt k g' st.data).base 4 + BitVec.ofInt 64 0 := hA'.m.aliases _ 4 0 rfl
      show BinOp.apply .add .W64 (g'' 23) _ = g'' 56 + _
      rw [hg2 23 (by decide), hg2 56 (by decide)]
      exact e
  have hbd : ∀ q ∈ cDb.bounds, (q.1.eval (cDb.envAt k g'' st1.data)).toNat < q.2 := by
    intro q hq
    simp only [cDb, cD, boundsD, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · refine frameAligned_ok h.frame.1 h.frame.2.1 h.2.1 ?_ q hq
      show (cDb.regions g'')[0]? = _
      rw [hregs, List.getElem?_append_left (by rw [hlen]; decide)]
      exact Fragment.region0 hA hrs st.data
    · have h16 : (addrOf ".LCPI325_0").toNat % 16 = 0 := by
        have := (lcpi0_table h).2.2
        rwa [show ProverAsm.Statement.tableAlign ".LCPI325_0" = 16 by decide] at this
      show (BinOp.apply .and .W64 (g'' 87 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, h87]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
      rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
  have hP : PD rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 g'' st1.data := by
    refine ⟨⟨⟨⟨hm.df.trans hB.1, ?_, ?_, ?_, fun j h1 h2 => ?_, ?_⟩, σ, hrb1, ?_⟩, ?_⟩, h83, h86, ?_, h87⟩
    · rw [hg2 18 (by decide)]; exact hB.2.1
    · rw [hg2 19 (by decide)]; exact hB.2.2.1
    · rw [hg2 56 (by decide)]; exact hit
    · rw [hg2 j (by omega)]; exact hB.2.2.2.2.1 j h1 h2
    · rw [hg2 26 (by decide)]; exact hB.2.2.2.2.2
    · rw [hg2 22 (by decide), hg2 26 (by decide)]
      rcases hbuf with h0 | hf
      · exact .inl h0.1
      · exact .inr (hf.keep hf.1 (hm.kept_ro hA'.wf))
    · rw [hg2 23 (by decide)]; exact h23
    · rw [h84, h85, hperf, heff, hT]
  have hB1 := At2.next (B := cDb) (σ := σTD) (p := rPool) (lim := limT) (H' := fun _ _ => False)
    (P' := PD rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) hA' hm hpc hok hfresh hal hbd
    (fun x hx => .inl (hx.elim (fun hx => covered_all (fun _ _ => rfl) wT_d_ok.2 hx) False.elim)) hP
  -- the statics' and the `Pool`'s words, kept since the start
  have hK := hrb1.2.2
  have hbase : ∀ r < 19, (cDb.envAt k g'' st1.data).base r = (cT.envAt k g st.data).base r := fun r hr => by
    unfold Env.base
    show (((cDb.regions g'')[r]?).map (·.1)).getD 0 = (((cT.regions g)[r]?).map (·.1)).getD 0
    rw [hregs, List.getElem?_append_left (by rw [hlen]; exact hr)]
  have hb9 : (cDb.envAt k g'' st1.data).base 9 = addrOf topologyLabel :=
    (hbase 9 (by decide)).trans (hA.m.labels topologyLabel 9 rfl)
  have hb10 : (cDb.envAt k g'' st1.data).base 10 = addrOf poolLabel :=
    (hbase 10 (by decide)).trans (hA.m.labels poolLabel 10 rfl)
  have hb11 : (cDb.envAt k g'' st1.data).base 11 = addrOf globalPanicCountLabel :=
    (hbase 11 (by decide)).trans (hA.m.labels globalPanicCountLabel 11 rfl)
  have hb18 : (cDb.envAt k g'' st1.data).base rPool = pool := h83
  have hb19 : (cDb.envAt k g'' st1.data).base rLcpi0 = addrOf ".LCPI325_0" := rfl
  have hTl : T < 2 ^ 64 := hwl.2 ▸ wordOf_lt _ _ 8
  have pm : ∀ o n, o + n ≤ 640 → ∀ i < n,
      KeptBytes pool wp T cell sc m0.dmem (pool + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o n h i hi => .inl (.inl (.inl (.inl (inR2 pool (by unfold poolBytes; omega)))))
  have hL := (lcpi0_table h).1
  have hD := At2.withWords hB1 (ws := wStatics ++ wPool) fun w hw i hi => by
    simp only [wStatics, wPool, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      dsimp only at hi ⊢
    · rw [hb9, Nat.zero_add]
      exact kept_word hK ht0 (fun i hi => .inl (.inl (.inr (.inl (inR _ (by unfold topoBytes; omega))))))
        (by show (g'' 84).toNat = _; rw [h84, hperf]) hi
    · rw [hb9, ← add_ofNat_add]
      exact kept_word hK ht8 (fun i hi => .inl (.inl (.inr (.inl (inR2 _ (by unfold topoBytes; omega))))))
        (by show (g'' 85).toNat = _; rw [h85, heff]) hi
    · rw [hb9, ← add_ofNat_add]
      exact kept_word hK ht16 (fun i hi => .inl (.inl (.inr (.inl (inR2 _ (by unfold topoBytes; omega)))))) rfl hi
    · rw [hb10, Nat.zero_add]
      exact kept_word hK hp0 (fun i hi => .inl (.inl (.inr (.inr (.inl (inR _ (by unfold poolStaticBytes; omega)))))))
        (by show (g'' 83).toNat = _; rw [h83]) hi
    · rw [hb10, ← add_ofNat_add]
      exact kept_word hK hp8
        (fun i hi => .inl (.inl (.inr (.inr (.inl (inR2 _ (by unfold poolStaticBytes; omega))))))) rfl hi
    · rw [hb11, Nat.zero_add]
      exact kept_word hK hnp (fun i hi => .inl (.inl (.inr (.inr (.inr (.inr (inR _ hi))))))) rfl hi
    · rw [hb19, Nat.zero_add, hK _ (.inr (.inr (lcpi_rod (inR _ (by omega))))) (hlok.2.1 i (by omega))]
      exact (hL i (by unfold nibbleReduceBytes; simp; omega)).trans (congrArg some (nib_lo i hi))
    · rw [hb19, hK _ (.inr (.inr (lcpi_rod (inR _ (show 8 + i < 16 by omega))))) (hlok.2.1 (8 + i) (by omega))]
      exact (hL (8 + i) (by unfold nibbleReduceBytes; simp; omega)).trans (congrArg some (nib_hi i hi))
    · rw [hb18, ← add_ofNat_add]
      exact kept_word hK hl1 (fun i hi => pm 536 5 (by decide) i hi) rfl (by omega)
    · rw [hb18, show 540 + i = 536 + (4 + i) by omega, ← add_ofNat_add]
      exact kept_zero hK hl1 (fun i hi => pm 536 5 (by decide) i hi) (by omega)
    · rw [hb18, ← add_ofNat_add]
      exact kept_word hK hl2 (fun i hi => pm 544 5 (by decide) i hi) rfl (by omega)
    · rw [hb18, show 548 + i = 544 + (4 + i) by omega, ← add_ofNat_add]
      exact kept_zero hK hl2 (fun i hi => pm 544 5 (by decide) i hi) (by omega)
    · rw [hb18, ← add_ofNat_add]
      exact kept_word hK hpay (fun i hi => pm 552 8 (by decide) i hi) rfl hi
    · rw [hb18, ← add_ofNat_add]
      exact kept_word hK hwk (fun i hi => pm 576 8 (by decide) i hi)
        (by show (g'' 86).toNat = _; rw [h86]) hi
    · rw [hb18, ← add_ofNat_add]
      refine kept_word hK hwl (fun i hi => pm 584 8 (by decide) i hi) ?_ hi
      show (BinOp.apply .add .W64 (g'' 84) (g'' 85)).toNat = T
      rw [h84, h85]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, hperf, heff]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have e : ({ cDb with words := cDb.words ++ (wStatics ++ wPool) } : Cut2) = cD := by
    simp only [cDb, cD, List.append_assoc]
  exact .done _ (.inl ⟨_, e ▸ hD⟩)

end


/-! ## The dispatch's facts past the publication -/

section
variable [Kraken.Labels]

/-- The pool's memory a dispatch writes: the `Pool` and the started workers' parker words (`PoolMem` but the
workers' array). -/
def PoolW (pool wp : BitVec 64) (T : Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange pool poolBytes q ∨ ∃ i < T, WordAt d (onceAddr wp i) 4 0 ∧ InRange (parkerOf d wp i) 4 q

/-- **`KeptBytes` but `PoolW` kept since the start**: the publication, the wake loop and `drain` write the `Pool` and
the parker words. -/
def ReadyKeptW (pool wp : BitVec 64) (T : Nat) (cell : BitVec 64) (sc : Scratches)
    (m0 d : MachineData) : Prop :=
  ∀ q, KeptBytes pool wp T cell sc m0.dmem q → ¬ PoolW pool wp T m0.dmem q → (m0.dmem.get? q).isSome →
    d.dmem.get? q = m0.dmem.get? q

/-- **The start's live blocks live**, but a scratch's empty line, which a `drain` may drop (`RtStep`). Weaker than
`KeepsLive` for zero-size blocks only: strengthen it back once live blocks are nonempty (`a-rtdecide`). -/
def LiveKept (σs σ : RtState) (T : Nat) (sc : Scratches) : Prop :=
  ∀ b ∈ σs.live, b ∈ σ.live ∨ ∃ i < T, b = lineBlock (sc.lines i) ∧ (sc.lines i).2 = 0

/-- **The runtime along a dispatch**: `RunB` with the pool's memory written, the start's live blocks live but the
scratches' empty lines (`LiveKept`); after a `drain` too (`RunW.drain`). -/
def RunW (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (σ : RtState) (d : MachineData) : Prop :=
  RtK rt σs T sc m0 σ d ∧ LiveKept σs σ T sc ∧ ReadyKeptW pool wp T cell sc m0 d

end

section
variable [Host]

/-- The facts from the publication on: `PR` with the runtime along the dispatch (`RunW`). -/
def PW (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (k : Nat) (tb it : BitVec 64) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  PR (RunW rt σs T pool wp cell sc m0) σs T pool wp k tb it m0

/-- The wake loop's facts at worker `t + 1`: `PW`'s, the counter (ghost 89) `24 t`, the limit (90) `24 (T - 1)`. -/
def PWt (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (k : Nat) (tb it : BitVec 64) (m0 : MachineData) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PW rt σs T pool wp cell sc k tb it m0 g d ∧ t + 1 < T ∧ g 89 = BitVec.ofNat 64 (24 * t) ∧
    g 90 = BitVec.ofNat 64 (24 * (T - 1))

variable {R R' : RtState → MachineData → Prop} {σs : RtState} {T : Nat} {pool wp : BitVec 64} {k : Nat}
  {tb it : BitVec 64} {m0 : MachineData} {g g' : Nat → BitVec 64} {d d' : MachineData}

/-- **`PR` across a step to a runtime `σ'`** that keeps the ghosts below `88`, `R'` holding at `σ'` with the buffer. -/
theorem PR.move (hP : PR R σs T pool wp k tb it m0 g d) (he : ∀ j < 88, g' j = g j) (hdf : d'.df = d.df)
    {σ' : RtState} (hr : R' σ' d')
    (hbuf : g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ' m0 (g 22, 8 * (g 26).toNat) d') :
    PR R' σs T pool wp k tb it m0 g' d' := by
  obtain ⟨⟨⟨⟨hdf0, h18, h19, h56, hσ, h26⟩, -⟩, h23⟩, h83, h86, hT, h87⟩ := hP
  refine ⟨⟨⟨⟨hdf.trans hdf0, by rw [he 18 (by omega)]; exact h18, by rw [he 19 (by omega)]; exact h19,
    by rw [he 56 (by omega)]; exact h56, fun j h1 h2 => by rw [he j (by omega)]; exact hσ j h1 h2,
    by rw [he 26 (by omega)]; exact h26⟩, σ', hr, ?_⟩, by rw [he 23 (by omega)]; exact h23⟩,
    by rw [he 83 (by omega)]; exact h83, by rw [he 86 (by omega)]; exact h86,
    by rw [he 84 (by omega), he 85 (by omega)]; exact hT, by rw [he 87 (by omega)]; exact h87⟩
  rw [he 22 (by omega), he 26 (by omega)]
  exact hbuf

/-- **`PR` across a step** that keeps the ghosts below `88` and data memory, from `R` to `R'`. -/
theorem PR.step (hP : PR R σs T pool wp k tb it m0 g d) (he : ∀ j < 88, g' j = g j)
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) (hr : ∀ σ, R σ d → R' σ d') :
    PR R' σs T pool wp k tb it m0 g' d' := by
  obtain ⟨⟨⟨-, σ, hrb, hbuf⟩, -⟩, -⟩ := id hP
  exact hP.move he hdf (hr σ hrb) (hbuf.imp id fun hf => hf.keep hf.1 hk)

end

/-! ## Ghosts, bounds and aliases along the dispatch -/

/-- An edge's ghosts below `n`, its `σ` giving none of them, are the source's. -/
theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} {n : Nat} (hσ : ∀ q ∈ σ, n ≤ q.1) (env : Env) {j : Nat}
    (hj : j < n) : gOf σ env j = env.vars j := by
  have hl : σ.lookup j = none := by
    induction σ with
    | nil => rfl
    | cons q σ ih =>
      obtain ⟨a, b⟩ := q
      have ha := hσ (a, b) List.mem_cons_self
      have hne : (j == a) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [List.lookup, hne]
      exact ih fun q hq => hσ q (List.mem_cons_of_mem _ hq)
  simp only [gOf, sv, hl, Option.getD_none]
  rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **`boundsD`** at a cut whose region 0 is the frame and `rLcpi0` the constant. -/
theorem boundsD_at (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hA : At2 k m0 8 Out H A P g st) {B : Cut2} (hrs : B.rs[0]? = some (17, 2896))
    (hl : B.rs[rLcpi0]? = some (87, 16)) (hb : B.bounds = boundsD) {g' : Nat → BitVec 64} (h17 : g' 17 = g 17)
    (h87 : g' 87 = addrOf ".LCPI325_0") (d : MachineData) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  rw [hb]
  intro q hq
  simp only [boundsD, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · refine frameAligned_ok h.frame.1 h.frame.2.1 h.2.1 ?_ q hq
    show (B.regions g')[0]? = _
    rw [Cut.regions_get, hrs, Option.map_some, h17, Fragment.base17 hA]
  · have h16 : (addrOf ".LCPI325_0").toNat % 16 = 0 := by
      have := (lcpi0_table h).2.2
      rwa [show ProverAsm.Statement.tableAlign ".LCPI325_0" = 16 by decide] at this
    have hbase : (B.envAt k g' d).base rLcpi0 = addrOf ".LCPI325_0" := by
      unfold Env.base
      show (((B.regions g')[rLcpi0]?).map (·.1)).getD 0 = _
      rw [Cut.regions_get, hl]
      exact h87
    show (BinOp.apply .and .W64 ((B.envAt k g' d).base rLcpi0 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
    rw [hbase, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- **`aliasD`** at a cut with the dispatch's regions, from the source's: the `Pool` (83), the constant (87)
and `IN_TASK` (23, 56) are ghosts the edge keeps. -/
theorem aliasD_at (hA : At2 k m0 8 Out H A P g st) {rest : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest)
    (hAa : A.aliases.lookup inTaskS = some (4, 0)) {B : Cut2} {rest' : List (Nat × Nat)} (hBr : B.rs = rsD ++ rest')
    {g' : Nat → BitVec 64} (he : ∀ j < 88, g' j = g j) (h87 : g' 87 = addrOf ".LCPI325_0") (d : MachineData) :
    ∀ q ∈ aliasD, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have h0 : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
  have base : ∀ r j n, rsD[r]? = some (j, n) → (B.envAt k g' d).base r = g' j := fun r j n hr => by
    unfold Env.base
    show (((B.regions g')[r]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, hBr, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1, hr]
    rfl
  have baseA : (A.envAt k g st.data).base 4 = g 56 := by
    unfold Env.base
    show (((A.regions g)[4]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, hAr]
    rfl
  have e := hA.m.aliases inTaskS 4 0 hAa
  rw [baseA, h0, BitVec.add_zero] at e
  intro q hq
  simp only [aliasD, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · rw [base rPool 83 640 rfl, h0, BitVec.add_zero]
    rfl
  · rw [base rLcpi0 87 16 rfl, h0, BitVec.add_zero]
    exact h87.symm
  · rw [base 4 56 1 rfl, h0, BitVec.add_zero]
    show BinOp.apply .add .W64 (g' 23) _ = g' 56
    rw [he 23 (by decide), he 56 (by decide)]
    exact e

end

/-! ## Across the publication -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- `RunB` is `RunW`. -/
theorem RunB.toW {σ : RtState} {d : MachineData} (hr : RunB rt σs T pool wp cell sc m0 σ d) :
    RunW rt σs T pool wp cell sc m0 σ d :=
  ⟨hr.1, fun b hb => .inl (hr.2.1 b hb), fun q hq _ hs => hr.2.2 q hq hs⟩

omit [Host] in
/-- A byte of `PoolW` is the pool's memory. -/
theorem PoolW.mem {d : DataMem} {q : BitVec 64} (h : PoolW pool wp T d q) : PoolMem pool wp T d q :=
  h.elim .inl fun ⟨i, hi, ho, hq⟩ => .inr (.inr ⟨i, hi, ho, hq⟩)

/-- **`RunW` across a walk that writes only frame bytes, `IN_TASK`, the `Pool` and parker words.** -/
theorem RunW.walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) {σ : RtState}
    (hr : RunW rt σs T pool wp cell sc m0 σ st.data) (hm : Match (A.envAt k g st.data) S' st1.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S' lim = true)
    (hW : ∀ q, InLim (A.envAt k g st.data) lim q →
      Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ PoolW pool wp T m0.dmem q) :
    RunW rt σs T pool wp cell sc m0 σ st1.data := by
  have hF := h.frame
  have hs := hm.sameOutside_within hA.wf hw
  have hIt : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨-, hno, hga, -⟩ := h.read hIt
  have hpp := h.2.2.2.2.1.2.1
  refine ⟨hr.1.frame (hm.kept_ro hA.wf) hs fun p hp => ?_, hr.2.1, fun q hq hnp hsm => ?_⟩
  · rcases hW p hp with hf | hi | hpl
    · exact ⟨hF.not_own h.rtPre.1 hS (X := fun _ => False) (fun _ h => h.elim)
        (fun p h => (hr.1.2.2.2.1 p h).elim .inl fun u => .inr (.inl u)) hf,
        fun l hl i hi he => hF.gotApart l hl i hi (he ▸ hf)⟩
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hi
      refine ⟨fun ho => (hr.1.2.2.2.1 _ ho).elim (hno j hj) fun hu => ?_,
        fun l hl i hi' he => hga l hl i hi' (he ▸ hi)⟩
      have := h.read_mapped hIt j hj
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · have hpm := hpl.mem
      refine ⟨fun ho => (hr.1.2.2.2.1 _ ho).elim (hpp.own p hpm) fun hu => ?_,
        fun l hl i hi he => hpp.got l hl i hi (he ▸ hpm)⟩
      have := hpp.pool.2.2.2.2.2.2.2.2.2.2.2.1 p hpm
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
  · refine (hs q fun hw => ?_).trans (hr.2.2 q hq hnp hsm)
    obtain ⟨-, -, hfr, hit⟩ := ready_off h hS hq
    rcases hW q hw with hf | hi | hpl
    · exact hfr hf
    · exact hit hi
    · exact hnp hpl

/-- **D1's writes** (`dirtyD`) at a cut with the dispatch's regions: frame bytes, `IN_TASK` or the `Pool`. -/
theorem dirtyD_in (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hA : At2 k m0 8 Out H A P g st) {rest : List (Nat × Nat)} (hrs : A.rs = rsD ++ rest)
    (h56 : g 56 = tb + addrOf inTaskDtpoffLabel) (h83 : g 83 = pool) {q : BitVec 64} (hq : InLim (A.envAt k g st.data) dirtyD q) :
    Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ PoolW pool wp T m0.dmem q := by
  rcases inLim_append.mp hq with hq | hq
  · exact .inl (Fragment.inFrag_of_inLim (Fragment.region0 hA (by rw [hrs]; rfl) _) h.frame.noWrap (by decide) hq)
  · obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := hq
    have hnw := hA.wf.noWrap _ b sz hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · rw [show (A.envAt k g st.data).regions[4]? = some (g 56, 1) by
        show (A.regions g)[4]? = _; rw [Cut.regions_get, hrs]; rfl, h56] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inr (.inl ((inRange_iff hnw).mpr ⟨by simpa using h1, by simpa using h2⟩))
    · rw [show (A.envAt k g st.data).regions[rPool]? = some (g 83, 640) by
        show (A.regions g)[rPool]? = _; rw [Cut.regions_get, hrs]; rfl, h83] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inr (.inr (.inl ((inRange_iff hnw).mpr ⟨by simpa using h1, h2⟩)))

omit [Host] in
/-- A cut's regions have bytes when its `rs` do. -/
theorem pos_of_rs {c : Cut} (hpos : ∀ p ∈ c.rs, 0 < p.2) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (c.regions g)[r]? = some (b, n)) : 0 < n := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp (List.mem_of_getElem? h)
  rw [← (Prod.mk.inj he).2]
  exact hpos p hp

omit [Host] in
/-- The dispatch's 21 regions at a cut that has them first: as a source's whose ghosts below `88` it keeps. -/
theorem regions_low {A B : Cut} {rest rest' : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest)
    (hBr : B.rs = rsD ++ rest') {g g' : Nat → BitVec 64} (he : ∀ j < 88, g' j = g j) {r : Nat} (hr : r < 21) :
    (B.regions g')[r]? = (A.regions g)[r]? := by
  have hl : r < rsD.length := by simp [rsD, rs1, labR]; omega
  rw [Cut.regions_get, Cut.regions_get, hBr, hAr, List.getElem?_append_left hl, List.getElem?_append_left hl]
  cases hq : rsD[r]? with
  | none => rfl
  | some p =>
    simp only [Option.map_some]
    rw [he p.1 ((by decide : ∀ p ∈ rsD, p.1 < 88) p (List.mem_of_getElem? hq))]

omit [Host] in
/-- The dispatch's 21 regions have bytes. -/
theorem rsD_pos {A : Cut} {rest : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest) {g : Nat → BitVec 64} {r : Nat}
    (hr : r < 21) {b : BitVec 64} {n : Nat} (h : (A.regions g)[r]? = some (b, n)) : 0 < n := by
  rw [Cut.regions_get, hAr, List.getElem?_append_left (by simp [rsD, rs1, labR]; omega)] at h
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
  rw [← (Prod.mk.inj he).2]
  exact (by decide : ∀ p ∈ rsD, 0 < p.2) p (List.mem_of_getElem? hp)

/-- **Worker `j`'s 24 bytes, new at a cut** past the dispatch's regions (region `rD`, born), `0 < j < T`: data memory,
apart from the others (the workers' array is apart from the `Pool`, `PoolPre.workers`), the pool's memory. -/
theorem fresh_worker (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) {rest : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧ g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") {B : Cut2} (hBr : B.rs = rsD ++ [(88, 24)])
    (hBb : rD ∈ B.born) {g' : Nat → BitVec 64} (he : ∀ j < 88, g' j = g j) {j : Nat} (hj : j < T)
    (h88 : g' 88 = wp + BitVec.ofNat 64 (24 * j)) {d : MachineData} (hk : Kept m0.dmem d.dmem) :
    Fresh2 m0 d (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) B g' rD := by
  obtain ⟨-, hpp, -, -⟩ := h.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, hmw, hnww, -, -⟩ := hpp.pool
  have hpw := hpp.workers
  have hnw' : wp.toNat + 24 * T ≤ 2 ^ 64 := hnww
  have hjT : 24 * j + 24 ≤ 24 * T := by omega
  have hwj : (wp + BitVec.ofNat 64 (24 * j)).toNat = wp.toNat + 24 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have inW : ∀ {p : BitVec 64}, InRange (wp + BitVec.ofNat 64 (24 * j)) 24 p → InRange wp (workerBytes * T) p :=
    fun h1 => by
      obtain ⟨i, hi, rfl⟩ := inRange_eq h1
      rw [add_ofNat_add]
      exact inR wp (by unfold workerBytes; omega)
  have hnwW : NoWrap (wp + BitVec.ofNat 64 (24 * j)) 24 := by unfold NoWrap; omega
  have h20 : (B.regions g')[21]? = some (wp + BitVec.ofNat 64 (24 * j), 24) := by
    rw [Cut.regions_get, hBr, ← h88]; rfl
  have h21 : ∀ r b n, 22 ≤ r → (B.regions g')[r]? ≠ some (b, n) := fun r b n hr hb => by
    rw [Cut.regions_get, hBr, List.getElem?_eq_none (by simp [rsD, rs1, labR]; omega)] at hb
    cases hb
  intro r hr b n hb
  rcases (show r = 21 ∨ 22 ≤ r by have : rD = 21 := rfl; omega) with rfl | hr2
  · rw [h20] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    refine ⟨fun i hi => hk _ (by rw [add_ofNat_add]; exact hmw _ (by unfold workerBytes; omega)), hnwW,
      fun r2 b2 n2 hne hb2 _ => ?_, fun hn => absurd hBb hn,
      fun _ i hi => .inl ⟨.inr (.inr (.inr (.inl (.inr (.inl (inW (inR _ hi))))))),
        pool_off h (.inr (.inl (inW (inR _ hi))))⟩⟩
    rcases (show r2 < 19 ∨ r2 = 19 ∨ r2 = 20 ∨ r2 = 21 ∨ 22 ≤ r2 by omega) with hr2 | rfl | rfl | rfl | hr2
    · have hb2' : (A.regions g)[r2]? = some (b2, n2) := by rw [← regions_low hAr hBr he (by omega)]; exact hb2
      exact Fragment.apart_of_disjoint (by decide) (rsD_pos hAr (by omega) hb2') hnwW
        (hA.wf.noWrap r2 b2 n2 hb2') fun p h1 h2 => by
          obtain ⟨i, hi, rfl⟩ := inRange_eq h2
          exact pool_off h (.inr (.inl (inW h1))) (s1_regionOf hA hAr hAl hg hr2 hb2' hi)
    · have hb2' : (A.regions g)[19]? = some (b2, n2) := by rw [← regions_low hAr hBr he (by omega)]; exact hb2
      rw [Cut.regions_get, hAr] at hb2'
      have hb2'' : some (g 83, 640) = some (b2, n2) := hb2'
      rw [h83] at hb2''
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2'')
      unfold Apart at hpw ⊢
      unfold poolBytes workerBytes at hpw
      omega
    · have hb2' : (A.regions g)[20]? = some (b2, n2) := by rw [← regions_low hAr hBr he (by omega)]; exact hb2
      rw [Cut.regions_get, hAr] at hb2'
      have hb2'' : some (g 87, 16) = some (b2, n2) := hb2'
      rw [h87] at hb2''
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2'')
      exact Fragment.apart_of_disjoint (by decide) (by decide) hnwW (lcpi0_ok (σ := σs) h hS8).1
        fun p h1 h2 => by
          obtain ⟨i, hi, rfl⟩ := inRange_eq h2
          exact lcpi_notPool h hi (.inr (.inl (inW h1)))
    · exact absurd rfl hne
    · exact absurd hb2 (h21 r2 b2 n2 hr2)
  · exact absurd hb (h21 r b n hr2)

omit [Host] in
/-- The wake loop's limit, `24 (T - 1)`, `T` the threads. -/
theorem limS_eval [Kraken.Labels] {env : Env} {T : Nat} (hT : (nThreads.eval env).toNat = T) (h2 : 2 ≤ T)
    (h24 : 24 * T ≤ 2 ^ 64) : limS.eval env = BitVec.ofNat 64 (24 * (T - 1)) := by
  generalize hn : nThreads.eval env = n at hT
  have e : limS.eval env = BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592)
      (BinOp.apply .add .W64 (BinOp.apply .shl .W64 n (BitVec.ofNat 64 3))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 n (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))) := by
    rw [← hn]; rfl
  rw [e]
  have hs : (BitVec.toNat (low Width.W8 3#64) &&& shiftMask Width.W64) = 3 := by decide
  apply BitVec.eq_of_toNat_eq
  simp [hs, BinOp.apply, low_W64, ext_W64, shiftCount, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul,
    Nat.shiftLeft_eq]
  omega

/-- **The publication**: `wD` runs `g_powers` inline (to `c377`, `PD`), stops (`slice_index_fail`, 1347), or
publishes the job and reaches the wake loop's head (`cWH`, worker `1` new, apart from the `Pool` by
`PoolPre.workers`) or `drain`'s call (`cS`), `PW`. -/
theorem cD_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cD
      (PD rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c377
        (PD rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cWH
        (fun g d => ∃ t, PWt rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 t g d) g st2) ∨
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cS
        (PW rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ AtStop st2) st := by
  have hrs : cD.rs[0]? = some (17, 2888 + 8) := rfl
  have hP := hA.p
  obtain ⟨⟨⟨hB, -, -, -⟩, -⟩, h83, h86, hT, h87⟩ := hP
  have hit : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hRunW : ∀ {S' : SState} {st1 : MachineState}, Match (cD.envAt k g st.data) S' st1.data →
      writesWithin S' dirtyD = true → ∀ σ, RunB rt σs T pool wp cell sc m0 σ st.data →
      RunW rt σs T pool wp cell sc m0 σ st1.data := fun hm hw σ hr =>
    RunW.walk h hS8 hA hr.toW hm hw fun q hq => dirtyD_in h hA (rest := []) rfl hit h83 hq
  have wr : ∀ {σ : List (Nat × Sym)} {B : Cut2} {S' : SState} {lim : List (Nat × Nat × Nat)},
      edgeOk2 σ cD B rD S' lim = true → writesWithin S' lim = true := fun hok => by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  -- the inline path, to `c377`
  have inl : ∀ st1 : MachineState, Match (cD.envAt k g st.data) wD.S0 st1.data →
      st1.pc = Host.addrOf (k + c377.i) →
      ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c377
        (PD rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st1 := fun st1 hm hpc => by
    obtain ⟨hok, hcov⟩ := wD_i_ok
    have hg : ∀ j < 88, gOf σDI (cD.envAt k g st.data) j = g j := fun j hj =>
      gOf_low (n := 93) (by decide) _ (by omega)
    have h87' := (hg 87 (by decide)).trans h87
    exact ⟨_, At2.next (B := c377) (σ := σDI) (p := rD) (lim := dirtyB) (H' := fun _ _ => False)
      (P' := PD rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) hA hm hpc hok (fresh2_none (by decide))
      (fun q hq => aliasD_at hA (rest := []) rfl rfl (B := c377) (rest' := []) rfl hg h87' _ q hq)
      (boundsD_at h hA (B := c377) rfl rfl rfl (hg 17 (by decide)) h87' _)
      (fun a ha => .inl (ha.elim (fun ha => covered_all (fun _ _ => rfl) hcov ha) False.elim))
      (PR.step hA.p hg hm.df (hm.kept_ro hA.wf) fun σ hr => RunB.walk h hS8 hA hrs hr hm (by decide) (wr hok))⟩
  -- `drain`'s call, to `cS`
  have drn : ∀ st1 : MachineState, Match (cD.envAt k g st.data) wD.S3 st1.data →
      st1.pc = Host.addrOf (k + cS.i) →
      ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cS
        (PW rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st1 := fun st1 hm hpc => by
    obtain ⟨hok, hcov⟩ := wD_s_ok
    have hg : ∀ j < 88, gOf [] (cD.envAt k g st.data) j = g j := fun _ _ => rfl
    exact ⟨_, At2.next (B := cS) (σ := []) (p := rD) (lim := dirtyD) (H' := fun _ _ => False)
      (P' := PW rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) hA hm hpc hok (fresh2_none (by decide))
      (fun q hq => aliasD_at hA (rest := []) rfl rfl (B := cS) (rest' := []) rfl hg h87 _ q hq)
      (boundsD_at h hA (B := cS) rfl rfl rfl rfl h87 _)
      (fun a ha => .inl (ha.elim (fun ha => covered_all (fun _ _ => rfl) hcov ha) False.elim))
      (PR.step hA.p hg hm.df (hm.kept_ro hA.wf) (hRunW hm (wr hok)))⟩
  -- the wake loop's head, to `cWH`: worker `1` new
  have wake : ∀ st1 : MachineState, Match (cD.envAt k g st.data) wD.S2 st1.data → 2 ≤ T →
      st1.pc = Host.addrOf (k + cWH.i) →
      ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cWH
        (fun g d => ∃ t, PWt rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 t g d) g st1 :=
      fun st1 hm hT2 hpc => by
    obtain ⟨hok, hcov⟩ := wD_w_ok
    have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    set g' := gOf σDW (cD.envAt k g st.data) with hg'
    have hg : ∀ j < 88, g' j = g j := fun j hj => gOf_low (by decide) _ hj
    have h88 : g' 88 = wp + BitVec.ofNat 64 24 := by
      show BinOp.apply .add .W64 (g 86) (BitVec.ofNat 64 24) = _
      rw [h86]
      simp only [BinOp.apply, low_W64, ext_W64]
    have h89 : g' 89 = BitVec.ofNat 64 (24 * 0) := rfl
    have hfresh : Fresh2 m0 st1.data (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) cWH g' rD :=
      fresh_worker h hS8 hA (rest := []) rfl rfl ⟨hB.2.1, hB.2.2.1, hit⟩ h83 h87 rfl (by decide) hg
        (j := 1) (by omega) h88 hk1
    have hal : ∀ q ∈ cWH.aliases, q.1.eval (cWH.envAt k g' st1.data) =
        (cWH.envAt k g' st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact aliasD_at hA (rest := []) rfl rfl (B := cWH) (rest' := [(88, 24)]) rfl hg
          ((hg 87 (by decide)).trans h87) _ q hq
      · rw [List.mem_singleton.mp hq]
        show BinOp.apply .add .W64 (g' 86) (g' 89) = g' 88 + BitVec.ofInt 64 (-24)
        rw [h88, h89, show BitVec.ofNat 64 (24 * 0) = 0#64 from rfl, hg 86 (by decide), h86, BitVec.add_assoc,
          show BitVec.ofNat 64 24 + BitVec.ofInt 64 (-24) = 0#64 by decide]
        simp only [BinOp.apply, low_W64, ext_W64]
    refine ⟨_, At2.next (B := cWH) (σ := σDW) (p := rD) (lim := dirtyD) (H' := fun _ _ => False)
      (P' := fun g d => ∃ t, PWt rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 t g d) hA hm hpc hok
      hfresh hal (boundsD_at h hA (B := cWH) rfl rfl rfl (hg 17 (by decide)) ((hg 87 (by decide)).trans h87) _)
      (fun a ha => .inl (ha.elim (fun ha => covered_all (fun _ _ => rfl) hcov ha) False.elim))
      ⟨0, PR.step hA.p hg hm.df (hm.kept_ro hA.wf) (hRunW hm (wr hok)), by omega, h89, ?_⟩⟩
    -- the limit `24 (T - 1)`
    obtain ⟨-, hpool, -, -⟩ := h.2.2.2.2.1
    have hTl : T < 2 ^ 64 := hpool.pool.2.2.2.2.2.2.2.2.1.2 ▸ wordOf_lt _ _ 8
    have h24 : 24 * T ≤ 2 ^ 64 := by
      have := hpool.pool.2.2.2.2.2.2.2.2.2.2.1
      unfold NoWrap workerBytes at this
      omega
    refine limS_eval ?_ hT2 h24
    show (BinOp.apply .add .W64 (g 84) (g 85)).toNat = T
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hT
  refine At2.walk (cuts := cutsD) (jt := jt) hp hA wD
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl => .done _ (.inl (inl st1 hl.1 hl.2.2)), fun st1 hl => .done _ (.inl (inl st1 hl.1 hl.2.2)),
      fun s hl => (stop_leaf hp hA hrs hl.1 stopsD_rsp.2 (by decide) hl.2.2).mono fun _ h => .inr (.inr (.inr h)),
      fun st1 hl => ?_, fun st1 hl => .done _ (.inr (.inr (.inl (drn st1 hl.1 hl.2.2)))), trivial⟩
  obtain ⟨hm, ⟨-, -, hc, -, -⟩, hpc⟩ := hl
  refine .done _ (.inr (.inl (wake st1 hm ?_ hpc)))
  have hTl : T < 2 ^ 64 := by
    obtain ⟨-, hpool, -, -⟩ := h.2.2.2.2.1
    exact hpool.pool.2.2.2.2.2.2.2.2.1.2 ▸ wordOf_lt _ _ 8
  revert hc
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  intro hc
  have h2 : ¬ (g 85 + g 84).toNat < 2 := by simpa [BitVec.ult] using hc
  rw [BitVec.toNat_add, Nat.add_comm, Nat.mod_eq_of_lt (by omega)] at h2
  omega

end

end

end ProverAsm.Layout.X64.Build
