module

public import ProverAsm.Layout.FillJob.Jump.Cuts
public import ProverAsm.Layout.FillJob.Block.Ends
public import ProverAsm.Layout.FillJob.Block.Words

/-!
# `JUMP`'s block closure: its start

From `FillBlockPre` (with `JUMP`'s frame, `FillJobJump.FrameAt`) the piece's start (69) is at the cut `c0`
(`Jump.Cuts`), as a fragment entered with `fsz = 8` (`Block.Ends.start_of_pre`). The ghosts (`startG`): below 18
the fixed ones; the regions' bases: the closure, the `JUMP` rows' `Rows` (`ta + 128`), the closure's copies of the
program's `Vec` (`cs`) and of the memory's handle (`ms`), `TABLES`, the `Memory` (the word at `ms`), `ctx`, the zero
cell, the spill table; RCX, RBX, R14 (ghosts 101, 103, 114); the frame word at `o(%rsp)` ghost `200 + o / 8`.

The `Rows`' 24 bytes (its chunks' `Vec`) and the `Memory`'s (its pages' `Vec`) are among the bytes `reads` (the
context holds of memory restricted to them, `Block.Reads`).
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel unwrittenCellLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobJump (FrameAt frameSize bufOff)

@[expose] public section

section
variable [Kraken.Labels]

/-- The ghosts at the start `m0`. -/
def startG (y : FillEnv) (m0 : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m0 8 j else
  if 200 ≤ j then BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 (8 * (j - 200))) 8) else
  match j with
  | 18 => y.clo
  | 19 => off y.ta 128
  | 20 => y.cs
  | 21 => y.ms
  | 22 => addrOf gPowTablesLabel
  | 23 => BitVec.ofNat 64 (wordOf m0.dmem y.ms 8)
  | 24 => y.ctx
  | 25 => addrOf unwrittenCellLabel
  | 26 => addrOf ".LCPI426_0"
  | 101 => reg m0 .rcx
  | 103 => reg m0 .rbx
  | 114 => reg m0 .r14
  | _ => 0

end

/-! ## The `Rows`' and the `Memory`'s bytes -/

section
variable [Kraken.Labels] {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 d : DataMem}

omit [Kraken.Labels] in
/-- A `Vec`'s 24 bytes, in memory restricted to `R`, are bytes `R`. -/
theorem vec_mem {R : BitVec 64 → Prop} {b p : BitVec 64} {n : Nat} (h : VecAt (restrictTo d R) b p n) {i : Nat}
    (hi : i < 24) : R (b + BitVec.ofNat 64 i) := by
  obtain ⟨cap, hc, hp, hl, -⟩ := h
  have hR : ∀ o, ∀ {n}, UsizeAt (restrictTo d R) (off b o) n → ∀ j < 8, R (b + BitVec.ofNat 64 (o + j)) :=
    fun o _ hu j hj => by
      have := (UsizeAt.of_restrictTo hu).2 j hj
      rwa [off_off] at this
  have hz : off b 0 = b := by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  rw [← hz] at hc
  rcases (by omega : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i) with h0 | ⟨h0, h1⟩ | h0
  · have := hR 0 hc i h0
    rwa [Nat.zero_add] at this
  · have := hR 8 hp (i - 8) (by omega)
    rwa [show 8 + (i - 8) = i by omega] at this
  · have := hR 16 hl (i - 16) (by omega)
    rwa [show 16 + (i - 16) = i by omega] at this

/-- **The `JUMP` rows' `Rows`** at `ta + 128`, in memory restricted to the bytes `reads`. -/
theorem rowsAt_reads (h : FillInv .jump y a Fresh d0 d) :
    RowsAt 24 JrowAt (restrictTo d a.reads) (off y.ta 128) a.trace.jump := by
  obtain ⟨-, ⟨ta, hta, htr⟩, -⟩ := FillInv.ctxAt_reads h
  obtain ⟨hta', -⟩ := UsizeAt.of_restrictTo hta
  have heq : ta = y.ta := BitVec.eq_of_toNat_eq
    ((wordOf_usizeAt hta').symm.trans (wordOf_usizeAt h.1.2.2.2.2.2.2.2.1))
  subst heq
  exact htr.2.2.2.2.1

/-- The `Rows`' chunks' `Vec`, 24 bytes at `ta + 128`, are bytes `reads`. -/
theorem rows_reads (h : FillInv .jump y a Fresh d0 d) {i : Nat} (hi : i < 24) :
    a.reads (off y.ta 128 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, cp, nc, hv, -⟩ := rowsAt_reads h
  exact vec_mem hv hi

/-- **The `Memory`**: its address is the word at `ms`, which copies `ctx`'s at `32`; its pages' `Vec`, 24 bytes,
are bytes `reads`, not wrapping; its pages, in memory restricted to the bytes `reads`. -/
theorem mem_reads (h : FillInv .jump y a Fresh d0 d) :
    ∃ ma : BitVec 64, wordOf d y.ms 8 = ma.toNat ∧ NoWrap ma 24 ∧ (∀ i < 24, a.reads (ma + BitVec.ofNat 64 i)) ∧
      CellsAt (restrictTo d a.reads) ma a.mem a.pages a.pagesBuf := by
  obtain ⟨-, -, ⟨ma, hma, hc⟩, -⟩ := FillInv.ctxAt_reads h
  obtain ⟨hma', -⟩ := UsizeAt.of_restrictTo hma
  have hcp : ∀ i < 8, d.get? (off y.ms i) = d.get? (off y.ctx (32 + i)) := h.1.2.2.2.2.2.2.2.2.1.2.2.2.2.2
  have hw : wordOf d y.ms 8 = wordOf d (off y.ctx 32) 8 := by
    unfold wordOf
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi8 : i < 8 := List.mem_range.mp hi
    rw [off_off]
    exact congrArg (fun o => (o.getD 0).toNat * 256 ^ i) (hcp i hi8)
  refine ⟨ma, hw.trans (wordOf_usizeAt hma'), ?_, fun i hi => vec_mem hc.2.2.1 hi, hc⟩
  have := hc.1
  unfold NoWrap at this ⊢
  omega

end

/-! ## The start -/

section
variable [Host] {rt : Runtime} {S : Nat} {T : Nat} {tbs : Nat → BitVec 64} {off' : Nat} {y : FillEnv}
  {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 : DataMem} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {t : Nat} {m0 : MachineData}

/-- **The piece's start is at `c0`**, ghosts `startG y m0`, for any heap part and facts that hold at the start. -/
theorem c0_at (h : FillBlockPre rt S frameSize bufOff .jump FrameAt T tbs off' y a Fresh d0 σ lines t m0)
    (hS8 : 8 ≤ S) {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (startG y m0) m0) :
    At2 k m0 8 (OutB S frameSize σ T lines m0) H c0 P (startG y m0) ⟨m0, Host.addrOf (k + c0.i)⟩ := by
  have hinv : FillInv .jump y a Fresh d0 m0.dmem := h.2.1
  have hmap : Mapped m0.dmem (rspOf m0) frameSize := h.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hrdx, -, -, -, -, -, -, -, h152, h240, h248⟩ := h.1
  obtain ⟨hc0, hc8, hc16, hc24, -⟩ := hinv.1.2.2.2.2.2.2.2.2.1
  obtain ⟨ma, hma, hmanw, hmar, -⟩ := mem_reads hinv
  have hnwE : ∀ r ∈ fillEnvRegions .jump y ++ fillRodata, NoWrap r.1 r.2 := hinv.2.2.2.2.2.2.2.2.2.1
  have mE : ∀ r ∈ fillEnvRegions .jump y, r ∈ fillEnvRegions .jump y ++ fillRodata :=
    fun r hr => List.mem_append_left _ hr
  have mclo : (y.clo, 32) ∈ fillEnvRegions .jump y := by simp [fillEnvRegions, fillClosureRegions]
  have mcs : (y.cs, 16) ∈ fillEnvRegions .jump y := by simp [fillEnvRegions, fillClosureRegions]
  have mms : (y.ms, 8) ∈ fillEnvRegions .jump y := by simp [fillEnvRegions, fillClosureRegions]
  have mctx : (y.ctx, 96) ∈ fillEnvRegions .jump y := by simp [fillEnvRegions]
  have mz : (addrOf unwrittenCellLabel, 32) ∈ fillEnvRegions .jump y ++ fillRodata :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩))
  have ml : (addrOf ".LCPI426_0", 16) ∈ fillEnvRegions .jump y ++ fillRodata :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨(".LCPI426_0", ProverAsm.Statement.Commit.X64.nibbleReduceBytes),
        List.mem_append_left _ (List.mem_append_left _ (by simp [ProverAsm.Statement.Build.X64.tableFillTables])),
        rfl⟩))
  -- the closure's regions: nonempty, not wrapping, bytes the claims read
  have hE : ∀ q ∈ fillEnvRegions .jump y ++ fillRodata, ∀ n ≤ q.2, 0 < n →
      0 < n ∧ NoWrap q.1 n ∧ ∀ i < n, FillReads .jump y a (q.1 + BitVec.ofNat 64 i) := fun q hq n hn h0 =>
    ⟨h0, by have := hnwE q hq; unfold NoWrap at this ⊢; omega,
      fun i hi => .inl ⟨q, hq, inRange_off _ (by omega)⟩⟩
  have hR : ∀ {b : BitVec 64}, NoWrap b 24 → (∀ i < 24, a.reads (b + BitVec.ofNat 64 i)) →
      0 < 24 ∧ NoWrap b 24 ∧ ∀ i < 24, FillReads .jump y a (b + BitVec.ofNat 64 i) :=
    fun hnw hr => ⟨by decide, hnw, fun i hi => fillReads_of_reads (hr i hi)⟩
  have hma' : BitVec.ofNat 64 (wordOf m0.dmem y.ms 8) = ma := by
    rw [hma, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrows := rowsAt_reads hinv
  have h23 : startG y m0 23 = ma := hma'
  have h19 : startG y m0 19 = off y.ta 128 := rfl
  have hb0 : (c0.envAt k (startG y m0) m0).base 0 = Fragment.fragBase m0 := rfl
  -- a frame word `o(%rsp)`, ghost `200 + o / 8`
  have hfw : ∀ o, o + 8 ≤ frameSize → ∀ i < 8,
      m0.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 (o + 8 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 o) 8)) i) :=
    fun o ho i hi => slot_byte_w (slotAt_self hmap ho) hi
  refine start_of_pre h hS8 (fun j hj => by simp [startG, hj]) rfl
    (fun r r' b b' n n' h0 h0' hro hne hrb hrb' => ?_) (fun r b n h0 hrb => ?_)
    (fun p hp => ?_) (fun w hw i hi => ?_) (fun p hp => ?_) (fun p hp => by simp [c0] at hp)
    (fun p hp => by simp [c0] at hp) (fun p hp => by simp [c0] at hp) rfl hP
  · -- `TABLES`, the one region past the frame that is not read-only, apart from the others
    have h5 : r = 5 := by
      have hlt : r < 10 := by
        have := (List.getElem?_eq_some_iff.mp hrb).1
        simpa [Cut.regions, c0] using this
      simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hro
      omega
    subst h5
    cases hrb
    have hT : ∀ q ∈ fillEnvRegions .jump y ++ fillRodata, ∀ n ≤ q.2, 0 < n →
        Apart (addrOf gPowTablesLabel) 56 q.1 n := fun q hq n hn h0 =>
      t56_apart hinv h0 (hE q hq n hn h0).2.1 fun i hi => .inl ⟨q, hq, inRange_off _ (by omega)⟩
    match r', hrb', hne with
    | 1, hrb', _ => cases hrb'; exact hT _ (mE _ mclo) 32 le_rfl (by decide)
    | 2, hrb', _ =>
      cases hrb'
      dsimp only
      rw [h19]
      exact t56_apart hinv (by decide) (by have := hrows.1; unfold NoWrap at this ⊢; omega) fun i hi => .inr (rows_reads hinv hi)
    | 3, hrb', _ => cases hrb'; exact hT _ (mE _ mcs) 16 le_rfl (by decide)
    | 4, hrb', _ => cases hrb'; exact hT _ (mE _ mms) 8 le_rfl (by decide)
    | 5, _, hne => exact absurd rfl hne
    | 6, hrb', _ =>
      cases hrb'
      dsimp only
      rw [h23]
      exact t56_apart hinv (by decide) hmanw fun i hi => .inr (hmar i hi)
    | 7, hrb', _ => cases hrb'; exact hT _ (mE _ mctx) 56 (show 56 ≤ 96 by decide) (by decide)
    | 8, hrb', _ => cases hrb'; exact hT _ mz 32 le_rfl (by decide)
    | 9, hrb', _ => cases hrb'; exact hT _ ml 16 le_rfl (by decide)
    | _ + 10, hrb', _ => cases hrb'
  · -- the regions but the frame
    match r, hrb with
    | 1, hrb => cases hrb; exact hE _ (mE _ mclo) 32 le_rfl (by decide)
    | 2, hrb =>
      cases hrb
      dsimp only
      rw [h19]
      exact hR (by have := hrows.1; unfold NoWrap at this ⊢; omega) fun i hi => rows_reads hinv hi
    | 3, hrb => cases hrb; exact hE _ (mE _ mcs) 16 le_rfl (by decide)
    | 4, hrb => cases hrb; exact hE _ (mE _ mms) 8 le_rfl (by decide)
    | 5, hrb =>
      cases hrb
      exact ⟨by decide, hinv.2.2.2.2.2.2.2.2.1.1.2.1, fun i hi => fillReads_of_T56 (inRange_off _ hi)⟩
    | 6, hrb =>
      cases hrb
      dsimp only
      rw [h23]
      exact hR hmanw hmar
    | 7, hrb => cases hrb; exact hE _ (mE _ mctx) 56 (show 56 ≤ 96 by decide) (by decide)
    | 8, hrb => cases hrb; exact hE _ mz 32 le_rfl (by decide)
    | 9, hrb => cases hrb; exact hE _ ml 16 le_rfl (by decide)
    | _ + 10, hrb => cases hrb
  · -- the registers
    simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show rspOf m0 = (c0.envAt k (startG y m0) m0).base 0 + BitVec.ofInt 64 8
      rw [hb0]
      exact (BitVec.sub_add_cancel _ _).symm
    · rfl
    · rfl
    · rfl
    · exact hrdx
  · -- the words
    simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact hfw 16 (by decide) i hi
    · exact hfw 24 (by decide) i hi
    · exact hfw 32 (by decide) i hi
    · exact hfw 80 (by decide) i hi
    · exact hfw 104 (by decide) i hi
    · exact hfw 112 (by decide) i hi
    · exact hfw 120 (by decide) i hi
    · exact hfw 128 (by decide) i hi
    · exact hfw 136 (by decide) i hi
    · show m0.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 (152 + 8 + i)) =
        some (Sym.byteOf (y.clo + BitVec.ofInt 64 0) i)
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      have := slot_byte h152 hi
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · exact hfw 168 (by decide) i hi
    · exact hfw 176 (by decide) i hi
    · exact hfw 184 (by decide) i hi
    · exact hfw 192 (by decide) i hi
    · exact hfw 208 (by decide) i hi
    · exact slot_byte h240 hi
    · exact slot_byte h248 hi
    · show m0.dmem.get? (y.clo + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf (off y.ta 128 + BitVec.ofInt 64 0) i)
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.zero_add]
      exact word_byte hc0 hi
    · show m0.dmem.get? (y.clo + BitVec.ofNat 64 (8 + i)) = some (Sym.byteOf (y.cs + BitVec.ofInt 64 0) i)
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ← off_off]
      exact word_byte hc8 hi
    · show m0.dmem.get? (y.clo + BitVec.ofNat 64 (16 + i)) = some (Sym.byteOf (y.ms + BitVec.ofInt 64 0) i)
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ← off_off]
      exact word_byte hc16 hi
    · show m0.dmem.get? (y.clo + BitVec.ofNat 64 (24 + i)) = some (Sym.byteOf (y.ctx + BitVec.ofInt 64 0) i)
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ← off_off]
      exact word_byte hc24 hi
    · show m0.dmem.get? (y.ms + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 (wordOf m0.dmem y.ms 8) + BitVec.ofInt 64 0) i)
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.zero_add, hma']
      refine word_byte ⟨fun j hj => FillInv.isSome hinv (fillReads_of_env mms (inRange_off _ hj)), ?_⟩ hi
      exact hma
  · -- the labels
    simp only [c0, labs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl

end

end

end ProverAsm.Layout.FillJob.Jump
