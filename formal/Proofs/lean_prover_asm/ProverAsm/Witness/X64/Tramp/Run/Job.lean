module

public import ProverAsm.Runtime.DrainAt
public import ProverAsm.Runtime.BlocksSite
public import ProverAsm.Witness.X64.Tramp.Run.Claim
public import ProverAsm.Witness.X64.Lanes.Spec
public import ProverAsm.Witness.X64.Linear.Spec

/-!
# `run`'s trampoline meets the pool's contract

`run_jobSpec`: `witness::run`'s trampoline meets `JobSpec` for the effect `blocksEff` of the
column's blocks with the model's values (`runVal`), under the callees' contracts. `run_site_ok`:
`drain` on `run`'s job then leaves every byte of the column the model's (`BufsPost`); `run_site_placed` takes `LanesSpec` from the `lanes` closure's
placement (`lanes_spec`) and `LinearSpec` from `positions::linear`'s (`linear_spec`).

The job (`RunEnv`): the environment's words (`RunEnv.ws`, no extent), the column, the padding
lanes, the inputs and the model's shape. Its invariant (`RunEnv.Inv`) is `SiteInv` of the words,
the regions the trampoline reads (`RunEnv.rs`: the inputs, the padding lanes, the constants) and
the column, with the padding lanes holding the model's padding block and the constants at their
labels. `RunEnv.Ok` is what does not depend on memory: the regions do not wrap and are apart, the
model's shape, the stacks.

A claim (`RunEnv.ctx`) is a `Ctx`; `Ok` follows from the claim's precondition (`RunEnv.ok`). The
claim's run (`run_claim`) returns with `RunPost`: the claim's blocks of the column the model's,
memory changed only on the scratch stack, in the claim's blocks, in the runtime's memory and where
there was no data memory, and the runtime as at the entry, its live blocks the entry's. That is
`ClaimPost` with `d := blocksEff … m` and `RtStep` with the scratches' lines unchanged.

Only the job without an extent (`runWords … none`, the capacity word `-1`) is proved. The prover
calls `run` through `Witness::write_committed` alone (`lean_vm_core`'s `keccak.rs`), which passes
`None`. `Witness::generate`, which passes an extent, is called only from tests and benches. The
trampoline's extent path (directives `514` to `549` and `594` to `638`, the rounds' stores into the
slots) is therefore never reached from the prover.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (LanesSpec Table tableAddr TablesIn InTables)
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

@[expose] public section

/-- **`run`'s job**: the environment's words, the inputs, the column, the padding lanes, the
model's shape. -/
structure RunEnv where
  data : BitVec 64
  c : BitVec 64
  w : BitVec 64
  dp : BitVec 64
  sl : BitVec 64
  cp : BitVec 64
  pd : BitVec 64
  inp : BitVec 64
  col : BitVec 64
  pad : BitVec 64
  written : Nat
  depth : Nat
  nInputs : Nat
  n : Nat
  slots : Nat
  padLen : Nat
  nBlocks : Nat
  shape : ProverAsm.Model.KeccakGkr.Witness.Shape

namespace RunEnv

variable (e : RunEnv)

/-- The environment's words (no extent). -/
def ws : List (BitVec 64 × Nat) :=
  runWords e.data e.c e.w e.dp e.sl e.cp e.pd e.written e.depth e.nInputs e.n e.slots e.inp e.col
    e.pad e.padLen none

section
variable [Kraken.Labels]

/-- The regions the trampoline reads: the inputs, the padding lanes, the constants. -/
def rs : List (BitVec 64 × Nat) :=
  [(e.inp, 200 * e.nInputs), (e.pad, 8 * e.padLen)] ++
    rdTables.map fun t ↦ (tableAddr t, t.2.1.length)

end

/-- The buffer it writes: the column. -/
def bufs : List Buf := [colBuf e.col e.slots e.nBlocks]

/-- The column's bytes. -/
def colBytes : Nat := 8 * (e.slots * e.n)

/-- The padding lanes hold the model's padding block. -/
def PadIn (d : DataMem) : Prop :=
  ∀ s < e.slots, ∀ i < 512,
    WordAt d (e.pad + BitVec.ofNat 64 (8 * (512 * s + i))) 8
      ((ProverAsm.Model.KeccakGkr.Witness.blockLanesInto e.shape.depth #[] none
        ⟨fun _ ↦ 0, fun _ ↦ 0⟩).col (s * 512 + i)).toNat

section
variable [Kraken.Labels]

/-- **The job's invariant**: `SiteInv`, the padding lanes, the constants. -/
def Inv (d : DataMem) : Prop :=
  SiteInv e.ws e.rs e.bufs d ∧ e.PadIn d ∧ TablesIn d rdTables

/-- The job's bytes. -/
def J : BitVec 64 → Prop := SiteJ e.ws e.rs e.bufs

end

/-- The claims' effect: the column's blocks, the model's values of the inputs. -/
def eff : Claim → DataMem → DataMem :=
  blocksEff (bufsRanges e.bufs) (decodeInputs e.inp e.nInputs) (runVal e.shape e.col)

section
variable [Kraken.Labels]

/-- **What does not depend on memory**: the stacks, the regions not wrapping and apart, the model's
shape. -/
structure Ok (S S' : Nat) : Prop where
  big : S' + 1400 ≤ S
  linStack : ProverAsm.Statement.Keccak.linearStack ≤ S'
  noWrap : ∀ q ∈ e.ws, NoWrap q.1 8
  closure : NoWrap e.c 56
  pdNoWrap : NoWrap e.pd 16
  cpNoWrap : NoWrap e.cp 24
  hn : e.n = 512 * e.nBlocks
  colNoWrap : NoWrap e.col (8 * (e.slots * e.n))
  padLen_eq : e.padLen = 512 * e.slots
  slotsPos : 0 < e.slots
  padNoWrap : NoWrap e.pad (8 * e.padLen)
  colPad : Apart e.col (8 * (e.slots * e.n)) e.pad (8 * e.padLen)
  inpNoWrap : NoWrap e.inp (200 * e.nInputs)
  inpCol : ∀ p, InRange e.inp (200 * e.nInputs) p → ¬ InRange e.col (8 * (e.slots * e.n)) p
  tabCol : ∀ p, InTables rdTables p → ¬ InRange e.col (8 * (e.slots * e.n)) p
  valid : e.shape.Valid
  slots_eq : e.slots = e.shape.slots
  depth_eq : e.depth = e.shape.depth
  n_eq : e.n = e.shape.n
  nBlocks_eq : e.nBlocks = e.shape.nBlocks
  written_eq : e.written = (e.nInputs + 511) / 512

end

/-- **A claim of the job**, as the cut proof's `Ctx`. -/
def ctx (m : MachineData) (rt : Runtime) (S S' T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (cl : Claim) : Ctx where
  m0 := m
  rt := rt
  S := S
  S' := S'
  T := T
  tbs := tbs
  off := off
  σ0 := σ
  lines := lines
  start := cl.start
  stop := cl.stop
  data := e.data
  c := e.c
  w := e.w
  dp := e.dp
  sl := e.sl
  cp := e.cp
  pd := e.pd
  inp := e.inp
  col := e.col
  pad := e.pad
  written := e.written
  depth := e.depth
  nInputs := e.nInputs
  n := e.n
  slots := e.slots
  padLen := e.padLen
  nBlocks := e.nBlocks
  shape := e.shape

end RunEnv

section
variable [Host] {k : Nat} {e : RunEnv} {S S' : Nat}

omit [Host] in
theorem colBuf_size (hn : e.n = 512 * e.nBlocks) :
    (colBuf e.col e.slots e.nBlocks).size = 8 * (e.slots * e.n) := by
  simp only [Buf.size, colBuf, hn]

/-- **A claim's `Ok`**, from the job's facts and the claim's precondition. -/
theorem RunEnv.ok (he : e.Ok S S') {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {vt cell : BitVec 64} {cl : Claim} (hcl : ClaimOf T e.nBlocks cl) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {m : MachineData}
    (hpre : ClaimPre S (forEachJob runTrampoline e.data vt e.nBlocks) cell e.Inv e.J
      (fun _ _ ↦ True) cl m)
    (hrt : RtAt rt σ m.dmem) (hts : TlsScratch σ T tbs off lines m.dmem)
    (hoff : ∀ p, e.J p ∨ scratchRet m S p → OffRt σ T tbs off lines p) :
    _root_.ProverAsm.Witness.X64.Tramp.Run.Ok (e.ctx m rt S S' T tbs off σ lines cl) := by
  obtain ⟨hrdi, hrsi, hrdx, hst, hal, hJ, -, ⟨hsi, hpadIn, htab⟩, -, hdf⟩ := hpre
  have hsize := colBuf_size he.hn
  have hcolJ : ∀ p, InRange e.col (8 * (e.slots * e.n)) p → e.J p := fun p h ↦
    .inl ⟨_, List.mem_singleton_self _, by rw [hsize]; exact h⟩
  have hwJ : ∀ q ∈ e.ws, ∀ i < 8, e.J (q.1 + BitVec.ofNat 64 i) := fun q hq i hi ↦
    .inr (.inl ⟨q, hq, inRange_add hi⟩)
  have hrJ : ∀ r ∈ e.rs, ∀ p, InRange r.1 r.2 p → e.J p := fun r hr p h ↦ .inr (.inr ⟨r, hr, h⟩)
  have hinp : (e.inp, 200 * e.nInputs) ∈ e.rs := by simp [RunEnv.rs]
  have hpad : (e.pad, 8 * e.padLen) ∈ e.rs := by simp [RunEnv.rs]
  have htabR : ∀ t ∈ rdTables, (tableAddr t, t.2.1.length) ∈ e.rs := fun t ht ↦
    List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  refine
    { rdi := hrdi, rsi := hrsi, rdx := hrdx, claim := hcl.1, stack := hst, align := hal,
      big := he.big, words := hsi.words, noWrap := he.noWrap,
      wordsOff := fun q hq i hi h ↦ hJ _ h (hwJ q hq i hi), closure := he.closure, rtAt := hrt,
      tls := hts, offWords := fun q hq i hi ↦ hoff _ (.inl (hwJ q hq i hi)),
      offStack := fun p h ↦ hoff p (.inr h), df := hdf, hn := he.hn, stopLe := hcl.2.1,
      colNoWrap := he.colNoWrap,
      wordsCol := fun q hq i hi h ↦ hsi.apart q hq _ (List.mem_singleton_self _) i hi
        (by rw [hsize]; exact h),
      colOff := fun p h ↦ ⟨fun hs ↦ hJ p hs (hcolJ p h), hoff p (.inl (hcolJ p h))⟩,
      colMapped := by
        have := hsi.bufs _ (List.mem_singleton_self _); rw [hsize] at this; exact this,
      padLen_eq := he.padLen_eq, slotsPos := he.slotsPos, padNoWrap := he.padNoWrap,
      padMapped := hsi.reads _ hpad, colPad := he.colPad,
      padOff := fun p h ↦ ⟨fun hs ↦ hJ p hs (hrJ _ hpad p h), hoff p (.inl (hrJ _ hpad p h))⟩,
      padVal := hpadIn, inpNoWrap := he.inpNoWrap, inpMapped := hsi.reads _ hinp,
      inpOff := fun p h ↦ ⟨fun hs ↦ hJ p hs (hrJ _ hinp p h), hoff p (.inl (hrJ _ hinp p h)),
        he.inpCol p h⟩,
      tables := htab,
      tabOff := fun p ⟨t, ht, h⟩ ↦ ⟨fun hs ↦ hJ p hs (hrJ _ (htabR t ht) p h),
        hoff p (.inl (hrJ _ (htabR t ht) p h)), he.tabCol p ⟨t, ht, h⟩⟩,
      linStack := he.linStack, pdNoWrap := he.pdNoWrap, cpNoWrap := he.cpNoWrap,
      valid := he.valid, slots_eq := he.slots_eq, depth_eq := he.depth_eq, n_eq := he.n_eq,
      nBlocks_eq := he.nBlocks_eq, written_eq := he.written_eq }

omit [Host] in
/-- A byte of block `t`'s words of the column is in block `t`'s ranges of the job's buffer. -/
theorem colBlock_ranges (hn : e.n = 512 * e.nBlocks) {t : Nat} (ht : t < e.nBlocks) {p : BitVec 64}
    (h : ColBlock e.col e.n e.slots t p) : InRanges (bufsRanges e.bufs t) p := by
  obtain ⟨s, hs, hp⟩ := h
  refine inRanges_bufs.mpr ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [Buf.ranges, colBuf, ht, ↓reduceIte, strideRanges]
  exact ⟨_, List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩, by rw [← hn]; exact hp⟩

/-- **`run`'s trampoline meets the pool's contract.** -/
theorem run_jobSpec (hp : Placed code k) (he : e.Ok S S') {rt : Runtime} (hcs : CallocSpec rt S')
    (hfs : FreeSpec rt S') (hmc : MemcpySpec S') (hls : LanesSpec S')
    (hlin : ProverAsm.Statement.Keccak.LinearSpec) {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {vt cell : BitVec 64} {H : BitVec 64 → Prop} :
    JobSpec rt S T tbs off (forEachJob runTrampoline e.data vt e.nBlocks) cell e.Inv e.J
      (fun _ _ ↦ True) e.eff (sameOff H) (fun _ ↦ []) := by
  rintro - cl hcl σ lines m ⟨hpre, -, hrt, hts, hoff⟩
  let x := e.ctx m rt S S' T tbs off σ lines cl
  have hx : Ok x := RunEnv.ok he hcl hpre hrt hts hoff
  have hentry : (forEachJob runTrampoline e.data vt e.nBlocks).entry = Host.addrOf (k + 0) :=
    hp.label (j := 0) rfl
  rw [hentry]
  refine (run_claim (x := x) hp hx hcs hfs hmc hls hlin).mono fun st' h ↦ h.imp (fun h ↦ ?_) id
  obtain ⟨hpc, hsp, hsv, hdf, ⟨σ', hrtσ, htls, hlive, hown, -, hhole, hthr⟩, hcol, hso⟩ := h
  have hsize := colBuf_size he.hn
  have hok : RangesOk (bufsRanges e.bufs) := fun g r hr ↦ by
    obtain ⟨b, hb, hr⟩ := List.mem_flatMap.1 hr
    simp only [RunEnv.bufs, List.mem_singleton] at hb
    subst hb
    unfold Buf.ranges at hr
    split at hr
    · exact strideRanges_ok _ _ _ _ _ (by decide : 8 * 512 ≤ 2 ^ 64) r hr
    · simp at hr
  have hnoNew : ∀ p, ¬ NewLive σ σ' T lines lines p := fun p ⟨b, hb, hnew, hnl, _⟩ ↦ by
    rw [hlive] at hb
    rcases hnew with h | ⟨i, hi, he'⟩
    · exact h hb
    · exact hnl i hi he'
  refine ⟨hpc, hsp, σ', lines, ⟨⟨e.eff cl m.dmem, fun _ _ ↦ rfl, fun p hp ↦ ?_⟩, ⟨hsv.1, fun p hn ↦ hsv.2 p fun h ↦ hn (.inl h)⟩, hdf, hhole⟩,
    ⟨hrtσ, htls, fun i hi p hp ↦ .inr (.inr ⟨i, hi, hp⟩), fun b hb _ ↦ by rw [hlive]; exact hb,
      fun p hp ↦ (hown p hp).elim .inl fun h ↦ .inr (.inl h),
      fun b hb hn ↦ absurd (by rw [hlive] at hb; exact hb) hn, hthr⟩, fun _ h ↦ by cases h⟩
  rw [RunEnv.eff, get?_blocksEff hok]
  split
  · -- a byte of the claim's blocks: the model's
    rename_i hw
    obtain ⟨t, htm, hin⟩ := hw
    rw [List.mem_range'_1] at htm
    obtain ⟨b, hb, hin⟩ := inRanges_bufs.mp hin
    simp only [RunEnv.bufs, List.mem_singleton] at hb
    subst hb
    have hst : cl.stop ≤ e.nBlocks := hcl.2.1
    have ht : t < e.nBlocks := by have := hcl.1; omega
    have hcw : e.col.toNat + 8 * (e.slots * (512 * e.nBlocks)) ≤ 2 ^ 64 := by
      have := he.colNoWrap; unfold NoWrap at this; rw [← he.hn]; exact this
    have hts' : t < cl.stop := by have := hcl.1; omega
    rw [colBlock_bytes (f := colVal x) hcw ht (fun s hs i hi ↦ by
        have := hcol t htm.1 hts' s hs i hi
        rwa [show x.n = 512 * e.nBlocks from he.hn] at this) hin]
    rfl
  · -- elsewhere: as at the claim's start, outside the scratch stack and the runtime's memory
    rename_i hw
    refine hso p fun h ↦ ?_
    rcases h with h | ⟨t, h1, h2, h3⟩ | h | h
    · exact hp (.inl h)
    · have h2' : t < cl.stop := h2
      have h1' : cl.start ≤ t := h1
      have hst : cl.stop ≤ e.nBlocks := hcl.2.1
      exact hw ⟨t, List.mem_range'_1.mpr ⟨h1, by omega⟩, colBlock_ranges he.hn (by omega) h3⟩
    · exact hp (.inr ⟨.inl h, hnoNew p⟩)
    · exact hp (.inr ⟨.inr (.inl h), hnoNew p⟩)

/-- A byte of the padding lanes is not the column's. -/
theorem RunEnv.Ok.padByte (he : e.Ok S S') {j : Nat} (hj : j < 8 * e.padLen) :
    ¬ InRange e.col (8 * (e.slots * e.n)) (e.pad + BitVec.ofNat 64 j) :=
  Round.not_inRange_apart he.colPad he.colNoWrap he.padNoWrap hj

omit [Host] in
/-- A byte of the padding lanes' word `512·s + i`. -/
theorem padWord_lt (hpl : e.padLen = 512 * e.slots) {s i j : Nat} (hs : s < e.slots) (hi : i < 512)
    (hj : j < 8) : 8 * (512 * s + i) + j < 8 * e.padLen := by
  rw [hpl]; omega

/-- **`run`'s dispatch on the machine**: `drain` on `run`'s job leaves every byte of the column the
model's, outside the scratch stack, the counter and the heap's scratch `H`. -/
theorem run_site_ok (hp : Placed code k) (he : e.Ok S S') {rt : Runtime} {off : Nat}
    {cell : BitVec 64} (hcs : CallocSpec rt S')
    (hfs : FreeSpec rt S') (hmc : MemcpySpec S') (hls : LanesSpec S')
    (hlin : ProverAsm.Statement.Keccak.LinearSpec) {σ : RtState} {T : Nat}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {vt : BitVec 64} {w0 : Nat}
    (hcell : ∀ i < 8, ¬ InRange e.col (8 * (e.slots * e.n)) (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ inputsBytes e.inp e.nInputs (cell + BitVec.ofNat 64 i))
    {H : BitVec 64 → Prop} (hH : ∀ p, inputsBytes e.inp e.nInputs p → ¬ H p)
    (hHw : ∀ w ∈ e.ws, ∀ i < 8, ¬ H (w.1 + BitVec.ofNat 64 i))
    (hHr : ∀ r ∈ e.rs, ∀ i < r.2, ¬ H (r.1 + BitVec.ofNat 64 i))
    (hHb : ∀ i < 8 * (e.slots * e.n), ¬ H (e.col + BitVec.ofNat 64 i))
    (hcg : CellsGot T tbs off)
    (hd : DrainReturnAt rt S cell off T (forEachJob runTrampoline e.data vt e.nBlocks) 0 w0 σ tbs lines) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (forEachJob runTrampoline e.data vt e.nBlocks) cell 0 w0 m ∧
        e.Inv m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, e.J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ e.J p)
      (BufsPost e.bufs (decodeInputs e.inp e.nInputs) (runVal e.shape e.col) S H σ T lines) := by
  have hsize := colBuf_size he.hn
  have hb : BufsOk e.bufs :=
    ⟨fun b hb ↦ by
        simp only [RunEnv.bufs, List.mem_singleton] at hb; subst hb; rw [hsize]
        exact he.colNoWrap,
      fun b hb ↦ by
        simp only [RunEnv.bufs, List.mem_singleton] at hb; subst hb
        exact (by decide : 0 < 512),
      fun b hb ↦ by
        simp only [RunEnv.bufs, List.mem_singleton] at hb; subst hb
        exact (by decide : 8 * 512 ≤ 2 ^ 64),
      fun b hb b' hb' hne ↦ by
        simp only [RunEnv.bufs, List.mem_singleton] at hb hb'; subst hb hb'; exact absurd rfl hne⟩
  have hcolIn : ∀ c' p, blocksW (bufsRanges e.bufs) c' p → InRange e.col (8 * (e.slots * e.n)) p :=
    fun c' p ⟨g, _, hg⟩ ↦ by
      obtain ⟨b, hb', h⟩ := inRanges_bufs.mp hg
      have := b.inRange_of (hb.noWrap b hb') h
      simp only [RunEnv.bufs, List.mem_singleton] at hb'
      subst hb'
      rwa [hsize] at this
  refine bufs_site (hd := hd) hb (fun b hb' p h hin ↦ ?_) (decodeInputs_congr e.inp (by
      have := he.inpNoWrap; unfold NoWrap at this; omega))
    (fun b hb' i hi h ↦ ?_) hcellR hH
    (fun b hb' ↦ by simp only [RunEnv.bufs, List.mem_singleton] at hb'; subst hb'; exact le_rfl)
    (fun d d' ⟨hsi, hpad, htab⟩ hk hs ↦ ⟨siteInv_frame hb d d' hsi hk hs, fun s hs' i hi ↦
      (hpad s hs' i hi).of_sameOutside hs fun j hj _ ⟨c', hc'⟩ ↦ he.padByte
        (padWord_lt he.padLen_eq hs' hi hj) (by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hc'
          exact hcolIn c' _ hc'),
      fun t ht ↦ ⟨fun i hi ↦ by
        rw [hs _ fun ⟨c', hc'⟩ ↦ he.tabCol _ ⟨t, ht, inRange_add hi⟩ (hcolIn c' _ hc')]
        exact (htab t ht).1 i hi, (htab t ht).2⟩⟩)
    (fun d d' hsame ⟨hsi, hpad, htab⟩ ↦ ⟨siteInv_sameOff hHw hHr (fun b hb' i hi ↦ by
        simp only [RunEnv.bufs, List.mem_singleton] at hb'; subst hb'; rw [hsize] at hi
        exact hHb i hi) d d' hsame hsi,
      fun s hs' i hi ↦ (hpad s hs' i hi).of_agree fun j hj ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (hsame _ (hHr (e.pad, 8 * e.padLen) (by simp [RunEnv.rs]) _
          (padWord_lt he.padLen_eq hs' hi hj))).symm,
      fun t ht ↦ ⟨fun i hi ↦ by
        rw [← hsame _ (hHr _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) i
          (by simpa using hi))]
        exact (htab t ht).1 i hi, (htab t ht).2⟩⟩)
    (run_jobSpec hp he hcs hfs hmc hls hlin) hcg
  · simp only [RunEnv.bufs, List.mem_singleton] at hb'
    subst hb'
    rw [hsize] at h
    exact he.inpCol p hin h
  · simp only [RunEnv.bufs, List.mem_singleton] at hb'
    subst hb'
    rw [hsize] at h
    exact hcell i hi h

/-- **`run`'s dispatch, the `lanes` closure and `positions::linear` placed**: `run_site_ok` with
`LanesSpec` from the closure's placement at `kL` and `memcpy`'s contract with `S''` bytes,
`S' = S'' + 1328` (`lanes_spec`), and `LinearSpec` from `linear`'s placement at `kLin`
(`linear_spec`). -/
theorem run_site_placed (hp : Placed code k) {kL kLin S'' : Nat}
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (he : e.Ok S (S'' + 1328))
    {rt : Runtime} {off : Nat} {cell : BitVec 64}
    (hcs : CallocSpec rt (S'' + 1328)) (hfs : FreeSpec rt (S'' + 1328))
    (hmc : MemcpySpec (S'' + 1328)) (hmcL : MemcpySpec S'') {σ : RtState} {T : Nat}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {vt : BitVec 64} {w0 : Nat}
    (hcell : ∀ i < 8, ¬ InRange e.col (8 * (e.slots * e.n)) (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ inputsBytes e.inp e.nInputs (cell + BitVec.ofNat 64 i))
    {H : BitVec 64 → Prop} (hH : ∀ p, inputsBytes e.inp e.nInputs p → ¬ H p)
    (hHw : ∀ w ∈ e.ws, ∀ i < 8, ¬ H (w.1 + BitVec.ofNat 64 i))
    (hHr : ∀ r ∈ e.rs, ∀ i < r.2, ¬ H (r.1 + BitVec.ofNat 64 i))
    (hHb : ∀ i < 8 * (e.slots * e.n), ¬ H (e.col + BitVec.ofNat 64 i))
    (hcg : CellsGot T tbs off)
    (hd : DrainReturnAt rt S cell off T (forEachJob runTrampoline e.data vt e.nBlocks) 0 w0 σ tbs lines) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (forEachJob runTrampoline e.data vt e.nBlocks) cell 0 w0 m ∧
        e.Inv m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, e.J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ e.J p)
      (BufsPost e.bufs (decodeInputs e.inp e.nInputs) (runVal e.shape e.col) S H σ T lines) :=
  run_site_ok (vt := vt) (w0 := w0) (hd := hd) hp he hcs hfs hmc
    (ProverAsm.Witness.X64.Lanes.lanes_spec hpL hmcL) (ProverAsm.Witness.X64.Linear.linear_spec hpLin)
    hcell hcellR hH hHw hHr hHb hcg

end

end

end ProverAsm.Witness.X64.Tramp.Run
