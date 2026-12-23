module

public import ProverAsm.Layout.FillJob.Block.Ends
public import ProverAsm.Layout.FillJob.Block.InitCall
public import ProverAsm.Layout.FillJob.Lookups
public import ProverAsm.Commit.X64.LeafHash.Basic

/-!
# The fills' block closures: `TABLES`' buffers

- `Built`: `TABLES` built, its `Once` word `0`;
- `frame_byte`: a frame byte (from the callees' return slot) is off the runtime, data memory at the start, none of
  `TABLES`' 56 and in none of its buffers at the start; `stack_byte` likewise a byte of the stack below the frame;
- `tables_buf`: once `TABLES` is built, at a point of the block (`BlockRtAt`), its table `k`'s `2^16` words: their
  buffer in `TABLES`' word `24 k + 8`, mapped, not wrapping, apart from the frame region and from `TABLES`' 56 bytes,
  each byte outer memory (`OutB`; a cut's born region) and off the stack below the frame.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (TableKind)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S frameSize bufOff : Nat} {kind : TableKind}
  {FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop} {T : Nat} {tbs : Nat → BitVec 64} {ofs : Nat}
  {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 : DataMem} {σ0 : RtState} {lines0 : Nat → BitVec 64 × Nat} {t : Nat}
  {m0 : MachineData}

/-- `TABLES` built: its `Once` word `0`. -/
def Built (d : DataMem) : Prop := WordAt d (addrOf gPowTablesLabel + 48#64) 4 0

/-- **A frame byte** (from the callees' return slot) is off the runtime, data memory at the start, none of `TABLES`'
56 and in none of its buffers at the start. -/
theorem frame_byte (hpre : FillBlockPre rt S frameSize bufOff kind FrameAt T tbs ofs y a Fresh d0 σ0 lines0 t m0)
    (hS8 : 8 ≤ S) {p : BitVec 64} (hp : InFrameB m0 frameSize p) :
    OffRt σ0 T tbs ofs lines0 p ∧ (m0.dmem.get? p).isSome ∧ ¬ T56 p ∧ ¬ InRegions (gPowBlocks m0.dmem) p := by
  obtain ⟨-, -, hfr⟩ := offs_of_pre hpre hS8
  obtain ⟨hoff, hsome⟩ := hfr p hp
  refine ⟨hoff, hsome, fun hT => not_fillJ_of_frame hpre hS8 hp (fillJ_of_reads (.inr (.inr hT))), ?_⟩
  rintro ⟨b, hb, hin⟩
  obtain ⟨-, -, -, -, hstk, -, -, -, ⟨-, hheap⟩, -, -, -, hnw, -, hblk⟩ := hpre
  rcases inFrameB_cases hS8 hstk hnw hp with h | h
  · exact hheap b hb p hin (scratchRet_of_scratch h)
  · exact hblk b hb p hin h

/-- **A byte of `TABLES`' buffers now is none of its 56 bytes.** -/
theorem not_t56_blocks (hpre : FillBlockPre rt S frameSize bufOff kind FrameAt T tbs ofs y a Fresh d0 σ0 lines0 t m0)
    (hS8 : 8 ≤ S) {σ : RtState} {d : DataMem} (hrt : BlockRtAt rt T tbs ofs σ0 lines0 m0.dmem σ d) {p : BitVec 64}
    (hT : T56 p) : ¬ InRegions (gPowBlocks d) p := by
  rintro ⟨b, hb, hin⟩
  rcases hrt.blocks b hb with hb0 | hnew
  · exact (FillRel.not_blocks hpre.2.1.2.2.2.2.2.2.2.2.1 ⟨b, hb0, hin⟩).1 (fillJ_of_reads (fillReads_of_T56 hT))
  · exact not_rtMem ((offs_of_pre hpre hS8).2.1 p hT) (FillInv.isSome hpre.2.1 (fillReads_of_T56 hT)) (hnew p hin)

/-- **A byte of the stack below the frame** (`S` bytes below RSP at the start): off the runtime, data memory, not
`TABLES`' 56 bytes, in no block of `TABLES`' buffers. -/
theorem stack_byte (hpre : FillBlockPre rt S frameSize bufOff kind FrameAt T tbs ofs y a Fresh d0 σ0 lines0 t m0)
    (hS8 : 8 ≤ S) {p : BitVec 64} (hp : scratch m0 S p) :
    OffRt σ0 T tbs ofs lines0 p ∧ (m0.dmem.get? p).isSome ∧ ¬ T56 p ∧ ¬ InRegions (gPowBlocks m0.dmem) p := by
  have hr := scratchRet_of_scratch hp
  obtain ⟨hstkOff, -, -⟩ := offs_of_pre hpre hS8
  obtain ⟨-, -, -, -, ⟨hS0, -, hmapS⟩, -, -, -, ⟨-, hheap⟩, -, hnf, -⟩ := hpre
  refine ⟨hstkOff p hr, ?_, fun hT => hnf p (.inl hr) (fillJ_of_reads (.inr (.inr hT))),
    fun ⟨b, hb, hin⟩ => hheap b hb p hin hr⟩
  have hsub := Fragment.sub_toNat (x := rspOf m0) hS0
  obtain ⟨j, hj, rfl⟩ := Fragment.off_of_inRange (by unfold NoWrap; rw [hsub]; have := (rspOf m0).isLt; omega) hp
  exact hmapS j (by omega)

/-- **`TABLES`' table `k`, once built**: its buffer, `2^16` words, mapped, not wrapping, apart from the frame region
and from `TABLES`' 56 bytes, its bytes outer memory. -/
theorem tables_buf (hpre : FillBlockPre rt S frameSize bufOff kind FrameAt T tbs ofs y a Fresh d0 σ0 lines0 t m0)
    (hS8 : 8 ≤ S) {σ : RtState} {d : DataMem} (hrt : BlockRtAt rt T tbs ofs σ0 lines0 m0.dmem σ d) (h0 : Built d)
    {k : Nat} (hk : k < 2) :
    ∃ buf : BitVec 64, UsizeAt d (off (addrOf gPowTablesLabel) (24 * k + 8)) buf.toNat ∧
      Mapped d buf (8 * 2 ^ 16) ∧ NoWrap buf (8 * 2 ^ 16) ∧
      (∀ i < 2 ^ 16, BytesAt d (off buf (8 * i)) (wordBytes (LeanVM.Parameters.g ^ (2 ^ (16 * k) * i)).lane)) ∧
      Apart buf (8 * 2 ^ 16) (Fragment.fragBase m0) (frameSize + 8) ∧
      Apart buf (8 * 2 ^ 16) (addrOf gPowTablesLabel) 56 ∧
      (∀ i < 8 * 2 ^ 16, OutB S frameSize σ0 T lines0 m0 (buf + BitVec.ofNat 64 i)) ∧
      ∀ i < 8 * 2 ^ 16, ¬ scratch m0 S (buf + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, h3 | ⟨-, hb⟩⟩ := hrt.tables.2
  · exact absurd (h3.2.symm.trans h0.2) (by decide)
  obtain ⟨buf, cap, hc, hp, -, hcap, -, hks⟩ := hb k hk
  have hlen : ((List.range (2 ^ 16)).map fun i ↦ LeanVM.Parameters.g ^ (2 ^ (16 * k) * i)).length = 2 ^ 16 := by
    simp
  have hnw : NoWrap buf (8 * 2 ^ 16) := by have := hks.1; rwa [hlen] at this
  have hbytes := hks.2
  have hmem := vec_mem_gPowBlocks h0 hk hc hp
  have hin : ∀ q, InRange buf (8 * 2 ^ 16) q → InRegions (gPowBlocks d) q := fun q hq =>
    ⟨_, hmem, Nat.lt_of_lt_of_le hq (by omega)⟩
  have hfr : ∀ q, InFrameB m0 frameSize q → ¬ InRegions (gPowBlocks d) q := fun q hq => by
    obtain ⟨hoff, hsome, -, h0'⟩ := frame_byte hpre hS8 hq
    exact hrt.not_blocks hoff hsome h0'
  have hfnw : NoWrap (Fragment.fragBase m0) (frameSize + 8) :=
    frame_noWrap hpre.2.2.2.2.1 hS8 hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨buf, hp, fun i hi => ?_, hnw, fun i hi => ?_,
    Fragment.apart_of_disjoint (by decide) (by omega) hnw hfnw fun q h1 h2 => hfr q h2 (hin q h1),
    Fragment.apart_of_disjoint (by decide) (by decide) hnw hpre.2.1.2.2.2.2.2.2.2.2.1.1.2.1 fun q h1 h2 =>
      not_t56_blocks hpre hS8 hrt h2 (hin q h1), fun i hi => ?_, fun i hi hs => ?_⟩
  · have := hbytes i (by rw [length_ksBytes, hlen]; omega)
    rw [this]; rfl
  · have := bytesAt_ks_word (i := i) hbytes (by rw [hlen]; exact hi)
    simpa using this
  · have hq : InRange buf (8 * 2 ^ 16) (buf + BitVec.ofNat 64 i) := inRange_off _ hi
    refine ⟨?_, fun hf => hfr _ hf (hin _ hq)⟩
    obtain ⟨b, hb', hin'⟩ := hin _ hq
    rcases hrt.blocks b hb' with hb0 | hnew
    · exact .inr (.inr ⟨b, hb0, hin'⟩)
    · exact .inr (.inl (hnew _ hin'))
  · obtain ⟨hoff, hsome, -, hbl⟩ := stack_byte hpre hS8 hs
    exact hrt.not_blocks hoff hsome hbl (hin _ (inRange_off _ hi))


/-- **`Built` reads `TABLES`' 56 bytes.** -/
theorem built_agree {d d' : DataMem} (h : Built d) (hag : ∀ p, T56 p → d'.get? p = d.get? p) : Built d' :=
  wordAt_agree h fun i hi => by
    rw [show addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i = addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i)
      by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact hag _ (inRange_off _ (by omega))

/-- **A `usize` of `TABLES`' 56 bytes** reads them. -/
theorem t56_usize_agree {d d' : DataMem} {o v : Nat} (ho : o + 8 ≤ 56)
    (h : UsizeAt d (off (addrOf gPowTablesLabel) o) v) (hag : ∀ p, T56 p → d'.get? p = d.get? p) :
    UsizeAt d' (off (addrOf gPowTablesLabel) o) v :=
  usizeAt_agree h fun i hi => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hag _ (inRange_off _ (by omega))

/-- **`TABLES`' `Once` word** at a point of the block: `0` (built) or `3`. -/
theorem once_word {σ : RtState} {d : DataMem} (hrt : BlockRtAt rt T tbs ofs σ0 lines0 m0.dmem σ d) :
    ∃ v, WordAt d (addrOf gPowTablesLabel + 48#64) 4 v ∧ (v = 0 ∨ v = 3) :=
  hrt.tables.2.2.2.2.elim (fun h ↦ ⟨3, h, .inr rfl⟩) fun h ↦ ⟨0, h.1, .inl rfl⟩

end

/-- **The `Once` word's test** (`testl`, `je`): whether it is `0`. -/
theorem once_eval [Kraken.Labels] {env : Env} {r o v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 4 v) (hv : v = 0 ∨ v = 3) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.load r o 4) (.load r o 4)) (.lit 0)).eval env =
      decide (v = 0) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply,
    ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) h]
  rcases hv with rfl | rfl <;> decide

end

end ProverAsm.Layout.FillJob.Block
