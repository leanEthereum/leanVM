module

public import ProverAsm.Layout.FillJob.Keccak.Rt
public import ProverAsm.Layout.FillJob.Keccak.Walks
public import ProverAsm.Witness.X64.Tramp.Run.Kit

/-!
# `KECCAK`'s fill's trampoline: the cuts' regions

The cuts' ghosts (`BaseG`, `TaskG`) and what every region of a cut is: the pushes and the frame on
the claim's stack, the environment's words, the height's and the rows' count's words and the
windows' array's entry among the job's bytes, `memcpy`'s GOT slot, `clmul`'s mask among the
read-only data. None is outer memory (`Ctx.Out`), each was data memory at the entry.

`Done x t d`: the claim's rows of tasks `[start, t)` of every window of the height hold the
effect's bytes (`wordsByte` of `fillVal`). `ColDone x t c d`: task `t`'s rows of the windows
`c' < c` of the height hold them.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne inRange_one byteOf_eq)

@[expose] public section

/-- No heap part: every byte the trampoline writes outside its frame is outer memory. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- The entry's label regions. -/
def entryLabs : List (Label × Nat) := [(gotLabel "memcpy", 8), (cpiL, 8)]

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (x : Ctx) : Nat → BitVec 64 := entryG x.m0 48 entryLabs

/-- The frame's ghost. -/
def FrameG (x : Ctx) (g : Nat → BitVec 64) : Prop := g 20 = x.fr - 8#64

/-- The ghosts from the head on: the frame, the environment's five words. -/
def BaseG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  FrameG x g ∧ g 21 = x.y.hp ∧ g 22 = x.y.pad ∧ g 23 = x.y.np ∧ g 24 = x.y.clo ∧ g 25 = x.y.wo

/-- The task (`26`) and its frame words (`27` to `31`). -/
def TaskG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  x.cl.start ≤ (g 26).toNat ∧ (g 26).toNat < x.cl.stop ∧
    g 27 = BitVec.ofNat 64 (32 * (g 26).toNat) ∧ g 28 = 0#64 - BitVec.ofNat 64 (32 * (g 26).toNat) ∧
    g 29 = BitVec.ofNat 64 (256 * (g 26).toNat) ∧ g 30 = BitVec.ofNat 64 (256 * (g 26).toNat + 63) ∧
    g 31 = 0#64 - BitVec.ofNat 64 (256 * (g 26).toNat)

/-- The window `c`'s address and length. -/
def win (x : Ctx) (c : Nat) : BitVec 64 × Nat := x.a.windows.getD c (0, 0)

/-- The task's rows: `min 32 (height - 32 t)`. -/
def rowsOf (x : Ctx) (t : Nat) : Nat := min runRows (x.a.height - runRows * t)

section
variable [Kraken.Labels]

/-- **The claim's rows of tasks `[start, t)` hold the effect's bytes.** -/
def Done (x : Ctx) (t : Nat) (d : DataMem) : Prop :=
  ∀ k p, InWordsOf (fillAddrs .keccak x.a) (x.cl.start * runRows) (min (t * runRows) x.a.height) k p →
    d.get? p = some (wordsByte (fillAddrs .keccak x.a) (fillVal .keccak x.a) k p)

/-- **Task `t`'s rows of the windows of the height before `c` hold the effect's bytes.** -/
def ColDone (x : Ctx) (t c : Nat) (d : DataMem) : Prop :=
  ∀ c' < c, ∀ hc : c' < x.a.windows.length, x.a.windows[c'].2 ≠ 0 → ∀ p,
    InWordsOf (fillAddrs .keccak x.a) (t * runRows) (min ((t + 1) * runRows) x.a.height)
      (colIdx .keccak x.a c') p →
    d.get? p = some (wordsByte (fillAddrs .keccak x.a) (fillVal .keccak x.a) (colIdx .keccak x.a c') p)

end

/-! ## The regions -/

theorem regions_rsC {c : Cut2} (hc : c.rs = rsC) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64}
    {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 56) ∨ (r = 1 ∧ b = g 5 ∧ n = 40) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 8) ∨ (r = 4 ∧ b = g 20 ∧ n = 51496) ∨ (r = 5 ∧ b = g 21 ∧ n = 8) ∨
      (r = 6 ∧ b = g 23 ∧ n = 8) ∨ (r = 7 ∧ b = g 44 ∧ n = 16) := by
  rw [Cut.regions_get, hc] at h
  match r, h with
  | 0, h => simp [rsC, rsH, rs10] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, h => simp [rsC, rsH, rs10] at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
  | 2, h => simp [rsC, rsH, rs10] at h; exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
  | 3, h => simp [rsC, rsH, rs10] at h; exact .inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))
  | 4, h => simp [rsC, rsH, rs10] at h
            exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))))
  | 5, h => simp [rsC, rsH, rs10] at h
            exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))))
  | 6, h => simp [rsC, rsH, rs10] at h
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))))))
  | 7, h => simp [rsC, rsH, rs10] at h
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, h.1.symm, h.2.symm⟩))))))
  | r + 8, h => simp [rsC, rsH, rs10] at h

theorem regions_rsH {c : Cut2} (hc : c.rs = rsH) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64}
    {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 56) ∨ (r = 1 ∧ b = g 5 ∧ n = 40) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 8) ∨ (r = 4 ∧ b = g 20 ∧ n = 51496) ∨ (r = 5 ∧ b = g 21 ∧ n = 8) ∨
      (r = 6 ∧ b = g 23 ∧ n = 8) := by
  rw [Cut.regions_get, hc] at h
  match r, h with
  | 0, h => simp [rsH, rs10] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, h => simp [rsH, rs10] at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
  | 2, h => simp [rsH, rs10] at h; exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
  | 3, h => simp [rsH, rs10] at h; exact .inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))
  | 4, h => simp [rsH, rs10] at h
            exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))))
  | 5, h => simp [rsH, rs10] at h
            exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))))
  | 6, h => simp [rsH, rs10] at h
            exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, h.1.symm, h.2.symm⟩)))))
  | r + 7, h => simp [rsH, rs10] at h

theorem regions_rs10 {c : Cut2} (hc : c.rs = rs10) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64}
    {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 56) ∨ (r = 1 ∧ b = g 5 ∧ n = 40) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 8) ∨ (r = 4 ∧ b = g 20 ∧ n = 51496) := by
  rw [Cut.regions_get, hc] at h
  match r, h with
  | 0, h => simp [rs10] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, h => simp [rs10] at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
  | 2, h => simp [rs10] at h; exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
  | 3, h => simp [rs10] at h; exact .inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))
  | 4, h => simp [rs10] at h; exact .inr (.inr (.inr (.inr ⟨rfl, h.1.symm, h.2.symm⟩)))
  | r + 5, h => simp [rs10] at h

/-! ## The job's bytes the regions hold -/

section
variable [Kraken.Labels] {x : Ctx}

/-- `clmul`'s mask's table. -/
def maskTable : Label × List UInt8 := (cpiL, List.replicate 8 0x88)

omit [Kraken.Labels] in
theorem maskTable_mem : maskTable ∈ tableFillTables ++ unwrittenCellTables ++
    ProverAsm.Statement.Keccak.keccakFTables :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (by decide))))))

/-- The mask's 8 bytes are among what the claims read. -/
theorem mask_reads {i : Nat} (hi : i < 8) :
    FillReads .keccak x.y x.a ((Kraken.label! cpiL).toBitVec + BitVec.ofNat 64 i) :=
  .inl ⟨((Kraken.label! cpiL).toBitVec, 8), List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨maskTable, maskTable_mem, rfl⟩)), inRange_off _ hi⟩

/-- A region of the environment's among what the claims read. -/
theorem env_reads {r : BitVec 64 × Nat} (hr : r ∈ fillEnvRegions .keccak x.y) {i : Nat} (hi : i < r.2) :
    FillReads .keccak x.y x.a (r.1 + BitVec.ofNat 64 i) :=
  .inl ⟨r, List.mem_append_left _ hr, inRange_off _ hi⟩

omit [Kraken.Labels] in
theorem data_mem : (x.y.data, 40) ∈ fillEnvRegions .keccak x.y := by simp [fillEnvRegions]
omit [Kraken.Labels] in
theorem hp_mem : (x.y.hp, 8) ∈ fillEnvRegions .keccak x.y := by simp [fillEnvRegions]
omit [Kraken.Labels] in
theorem np_mem : (x.y.np, 8) ∈ fillEnvRegions .keccak x.y := by simp [fillEnvRegions]
omit [Kraken.Labels] in
theorem pad_mem : (x.y.pad, 8 * runRows * TableKind.keccak.nCommittedColumns) ∈ fillEnvRegions .keccak x.y := by
  simp [fillEnvRegions]
omit [Kraken.Labels] in
theorem wo_mem : (x.y.wo, 16 * TableKind.keccak.nCommittedColumns) ∈ fillEnvRegions .keccak x.y := by
  simp [fillEnvRegions]

/-- **A byte of the environment's regions or the read-only data**: off the outer memory and the
claim's stack, data memory at the entry, off the runtime. -/
theorem Ok.envByte (hx : Ok x) {p : BitVec 64} (hp : InRegions (fillEnvRegions .keccak x.y ++ fillRodata) p) :
    ¬ x.Out p ∧ ¬ scratchRet x.m0 x.S p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ0 x.T x.tbs x.off x.lines p :=
  ⟨(hx.readsOut (.inl hp) (hx.inv.2.2.2.2.2.2.2.2.2.2.2.1 p (.inl hp))).1,
    (hx.readsOut (.inl hp) (hx.inv.2.2.2.2.2.2.2.2.2.2.2.1 p (.inl hp))).2.1,
    (hx.readsOut (.inl hp) (hx.inv.2.2.2.2.2.2.2.2.2.2.2.1 p (.inl hp))).2.2,
    hx.offRt p (.inl (.inr (.inl hp)))⟩

theorem envRegions_of {r : BitVec 64 × Nat} (hr : r ∈ fillEnvRegions .keccak x.y) {i : Nat} (hi : i < r.2) :
    InRegions (fillEnvRegions .keccak x.y ++ fillRodata) (r.1 + BitVec.ofNat 64 i) :=
  ⟨r, List.mem_append_left _ hr, inRange_off _ hi⟩

theorem mask_of {i : Nat} (hi : i < 8) :
    InRegions (fillEnvRegions .keccak x.y ++ fillRodata) ((Kraken.label! cpiL).toBitVec + BitVec.ofNat 64 i) :=
  ⟨((Kraken.label! cpiL).toBitVec, 8), List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨maskTable, maskTable_mem, rfl⟩)), inRange_off _ hi⟩

/-- **`memcpy`'s GOT slot** is off the outer memory and the claim's stack, and data memory at the
entry. -/
theorem Ok.gotByte (hx : Ok x) {i : Nat} (hi : i < 8) :
    ¬ x.Out (gotAddr "memcpy" + BitVec.ofNat 64 i) ∧ ¬ scratchRet x.m0 x.S (gotAddr "memcpy" + BitVec.ofNat 64 i) ∧
      (x.m0.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i)).isSome := by
  have hl : "memcpy" ∈ runtimeSyms := by decide
  have hgot := hx.rtAt.2.2
  have hin1 : ∀ q : BitVec 64, InRange q 1 q := fun q ↦ by simp [InRange]
  have notJ : ∀ q, x.J q ∨ scratchRet x.m0 x.S q → q ≠ gotAddr "memcpy" + BitVec.ofNat 64 i :=
    fun q hq e ↦ (hx.offRt q hq).2.1 "memcpy" hl i hi (e ▸ hin1 _)
  refine ⟨fun ho ↦ ?_, fun hs ↦ notJ _ (.inr hs) rfl, (hgot.1 _ hl).1.1 i hi⟩
  rcases ho with ho | ho | ⟨j, hj, ho⟩ | ho | ho
  · exact notJ _ (.inr (hx.outLow ho)) rfl
  · exact (hgot.1 _ hl).2.2 i hi ho
  · have hpos : 0 < (x.lines j).2 := by
      by_contra h0
      simp only [Nat.not_lt, Nat.le_zero] at h0
      simp [InRange, lineBlock, h0] at ho
    exact hgot.2.1 _ ((hx.tls j hj).2.1 hpos) _ hl i hi ho
  · exact notJ _ (.inl (.inr (.inr (.inr ho)))) rfl
  · exact notJ _ (.inl (hx.col_J (fillW_windows ho))) rfl

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
