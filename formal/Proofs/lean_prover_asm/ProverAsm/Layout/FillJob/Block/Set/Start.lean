module

public import ProverAsm.Layout.FillJob.Block.Set.Cuts
public import ProverAsm.Layout.FillJob.Block.Ends
public import ProverAsm.Layout.FillJob.Set
public import ProverAsm.Commit.X64.Keep.Start
public import ProverAsm.Runtime.LibcWitness.Bcmp

/-!
# `SET`'s block closure: its start

From `FillBlockPre` (with `SET`'s frame, `FillJobSet.FrameAt`) the piece's start (65) is at the cut `hd`
(`Block.Set.Cuts`), as a fragment entered with `fsz = 8` (`Block.Ends.start_of_pre`). The ghosts (`startG`): below 18
the fixed ones; the closure, the word holding `ctx`, `ctx`, the `SET` rows' `Rows` (`ta + 64`), `TABLES`; RBX (`32 t`)
and RAX (the trace rows' count); the frame's words: the height, `-32 t`, the block's row count.

The `Rows`' 32 bytes are among the bytes `reads` and do not wrap (`Block.Reads`: the context holds of memory
restricted to them).
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Layout.FillJobSet (FrameAt)

@[expose] public section

section
variable [Kraken.Labels]

/-- The ghosts at the start `m0`. -/
def startG (y : FillEnv) (m0 : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m0 8 j else
  match j with
  | 18 => y.clo
  | 19 => y.cs
  | 20 => y.ctx
  | 21 => off y.ta 64
  | 22 => addrOf gPowTablesLabel
  | 27 => reg m0 .rbx
  | 46 => BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 8) 8)
  | 47 => BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 16) 8)
  | 48 => BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 24) 8)
  | 49 => reg m0 .rax
  | _ => 0

omit [Kraken.Labels] in
/-- A frame word at `o` holding `v`, as region 0's bytes from `o + 8` (the frame region from RSP − 8). -/
theorem slot_byte {m0 : MachineData} {o v : Nat} (h : slotAt m0 o v) {i : Nat}
    (hi : i < 8) :
    m0.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf (BitVec.ofNat 64 v) i) := by
  have hv : v < 2 ^ 64 := h.2 ▸ ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
  rw [Fragment.fragBase_add m0 (by omega), show o + 8 + i - 8 = o + i by omega, BitVec.ofNat_add,
    ← BitVec.add_assoc, ProverAsm.Commit.X64.Keep.byteOf_digit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  exact h.byte hi

omit [Kraken.Labels] in
/-- A word `WordAt d a 8 x.toNat`, as `Sym.byteOf`s. -/
theorem word_byte {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := by
  rw [ProverAsm.Commit.X64.Keep.byteOf_digit]
  exact h.byte hi

omit [Kraken.Labels] in
/-- A frame word at `o`, as region 0's bytes from `o + 8`, its value the word read. -/
theorem slot_byte_w {m0 : MachineData} {o v : Nat} (h : slotAt m0 o v) {i : Nat}
    (hi : i < 8) :
    m0.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 (o + 8 + i)) =
      some (Sym.byteOf (BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 o) 8)) i) := by
  have h2 : wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 o) 8 = v := h.2
  rw [h2]
  exact slot_byte h hi

end

/-! ## The `Rows`' bytes -/

section
variable [Kraken.Labels] {y : FillEnv} {a : FillArgs} {d0 d : DataMem}

omit [Kraken.Labels] in
theorem off_off (b : BitVec 64) (o i : Nat) : off b o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) := by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The `SET` rows' `Rows`** at `ta + 64`, in memory restricted to the bytes `reads`. -/
theorem rowsAt_reads (h : FillInv .set y a d0 d) :
    RowsAt 16 SrowAt (restrictTo d a.reads) (off y.ta 64) a.trace.set := by
  obtain ⟨-, ⟨ta, hta, htr⟩, -⟩ := FillInv.ctxAt_reads h
  obtain ⟨hta', -⟩ := UsizeAt.of_restrictTo hta
  have heq : ta = y.ta := by
    have h1 := ProverAsm.Contract.Layout.wordOf_usizeAt hta'
    have h2 := ProverAsm.Contract.Layout.wordOf_usizeAt h.1.2.2.2.2.2.2.2.1
    exact BitVec.eq_of_toNat_eq (h1.symm.trans h2)
  subst heq
  exact htr.2.2.1

/-- The `SET` rows' `Rows` do not wrap. -/
theorem rows_noWrap (h : FillInv .set y a d0 d) : NoWrap (off y.ta 64) 32 := (rowsAt_reads h).1

/-- **The `SET` rows' `Rows` are bytes `reads`**: its 32 bytes, at `ta + 64`. -/
theorem rows_reads (h : FillInv .set y a d0 d) {i : Nat} (hi : i < 32) :
    a.reads (off y.ta 64 + BitVec.ofNat 64 i) := by
  obtain ⟨-, hlen, cp, nc, ⟨cap, hc, hp, hl, -⟩, -⟩ := rowsAt_reads h
  have hR : ∀ o, o + 8 ≤ 32 → ∀ {n}, UsizeAt (restrictTo d a.reads) (off (off y.ta 64) o) n →
      ∀ j < 8, a.reads (off y.ta 64 + BitVec.ofNat 64 (o + j)) := fun o _ _ hu j hj => by
    have := (UsizeAt.of_restrictTo hu).2 j hj
    rwa [off_off] at this
  have hz : off (off y.ta 64) 0 = off y.ta 64 := by
    rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  rw [← hz] at hc
  rcases (by omega : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i ∧ i < 24 ∨ 24 ≤ i) with h0 | ⟨h0, h1⟩ | ⟨h0, h1⟩ | h0
  · have := hR 0 (by omega) hc i h0
    rwa [Nat.zero_add] at this
  · have := hR 8 (by omega) hp (i - 8) (by omega)
    rwa [show 8 + (i - 8) = i by omega] at this
  · have := hR 16 (by omega) hl (i - 16) (by omega)
    rwa [show 16 + (i - 16) = i by omega] at this
  · have := hR 24 (by omega) hlen (i - 24) (by omega)
    rwa [show 24 + (i - 24) = i by omega] at this

end

/-! ## The start -/

section
variable [Host] {rt : Runtime} {S : Nat} {T : Nat} {tbs : Nat → BitVec 64} {off' : Nat} {y : FillEnv}
  {a : FillArgs} {d0 : DataMem} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {t : Nat} {m0 : MachineData}

/-- **The piece's start is at `hd`**, ghosts `startG y m0`, for any heap part and facts that hold at the start. -/
theorem hd_at (h : FillBlockPre rt S FillJobSet.frameSize FillJobSet.bufOff .set FrameAt T tbs off' y a d0 σ lines t
      m0)
    (hS8 : 8 ≤ S) {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (startG y m0) m0) :
    At2 k m0 8 (OutB S FillJobSet.frameSize σ T lines m0) H hd P (startG y m0) ⟨m0, Host.addrOf (k + hd.i)⟩ := by
  have hinv : FillInv .set y a d0 m0.dmem := h.2.1
  have hstk : StackOk m0 S := h.2.2.2.2.1
  obtain ⟨hrbx, hrdx, -, h8, h16, h24, h64, h168, h104⟩ := h.1
  obtain ⟨hc1, hc2, hc3⟩ := hinv.1.2.2.2.2.2.2.2.2.1
  have hmemE : ∀ r ∈ fillEnvRegions .set y, ∀ i < r.2, FillReads .set y a (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi => fillReads_of_env hr (inRange_off _ hi)
  have hnwE' : ∀ r ∈ fillEnvRegions .set y, NoWrap r.1 r.2 := fun r hr =>
    hinv.2.2.2.2.2.2.2.2.2.1 r (List.mem_append_left _ hr)
  have mclo : (y.clo, 16) ∈ fillEnvRegions .set y := by simp [fillEnvRegions, fillClosureRegions]
  have mcs : (y.cs, 8) ∈ fillEnvRegions .set y := by simp [fillEnvRegions, fillClosureRegions]
  have mctx : (y.ctx, 96) ∈ fillEnvRegions .set y := by simp [fillEnvRegions]
  have hT : NoWrap (addrOf gPowTablesLabel) 56 := hinv.2.2.2.2.2.2.2.2.1.1.2.1
  have hb0 : (hd.envAt k (startG y m0) m0).base 0 = Fragment.fragBase m0 := rfl
  rw [← hrbx] at h168
  refine start_of_pre h hS8 (fun j hj => by simp [startG, hj]) rfl
    (fun r r' b b' n n' h0 h0' hro hne hrb hrb' => ?_) (fun r b n h0 hrb => ?_)
    (fun p hp => ?_) (fun w hw i hi => ?_) (fun p hp => ?_) (fun p hp => by simp [hd] at hp)
    (fun p hp => by simp [hd] at hp) (fun p hp => by simp [hd] at hp) rfl hP
  · -- `TABLES`, the one region past the frame that is not read-only, apart from the others
    have h5 : r = 5 := by
      have hlt : r < 6 := by
        have := (List.getElem?_eq_some_iff.mp hrb).1
        simpa [Cut.regions, hd, baseRs] using this
      simp only [hd, List.mem_cons, List.not_mem_nil, or_false] at hro
      omega
    subst h5
    cases hrb
    have hE : ∀ q ∈ fillEnvRegions .set y, ∀ i < q.2, InRegions (fillEnvRegions .set y ++ fillRodata)
        (q.1 + BitVec.ofNat 64 i) ∨ a.reads (q.1 + BitVec.ofNat 64 i) :=
      fun q hq i hi => .inl ⟨q, List.mem_append_left _ hq, inRange_off _ hi⟩
    match r', hrb', hne with
    | 1, hrb', _ => cases hrb'; exact t56_apart hinv (by decide) (hnwE' _ mclo) (hE _ mclo)
    | 2, hrb', _ => cases hrb'; exact t56_apart hinv (by decide) (hnwE' _ mcs) (hE _ mcs)
    | 3, hrb', _ => cases hrb'; exact t56_apart hinv (by decide) (hnwE' _ mctx) (hE _ mctx)
    | 4, hrb', _ =>
      cases hrb'
      exact t56_apart hinv (by decide) (rows_noWrap hinv) fun i hi => .inr (rows_reads hinv hi)
    | 5, _, hne => exact absurd rfl hne
    | _ + 6, hrb', _ => cases hrb'
  · -- the regions but the frame
    match r, hrb with
    | 1, hrb =>
      cases hrb
      exact ⟨by decide, hnwE' _ mclo, hmemE _ mclo⟩
    | 2, hrb =>
      cases hrb
      exact ⟨by decide, hnwE' _ mcs, hmemE _ mcs⟩
    | 3, hrb =>
      cases hrb
      exact ⟨by decide, hnwE' _ mctx, hmemE _ mctx⟩
    | 4, hrb =>
      cases hrb
      exact ⟨by decide, rows_noWrap hinv, fun i hi => fillReads_of_reads (rows_reads hinv hi)⟩
    | 5, hrb =>
      cases hrb
      exact ⟨by decide, hT, fun i hi => fillReads_of_T56 (inRange_off _ hi)⟩
    | _ + 6, hrb => cases hrb
  · -- the registers
    simp only [hd, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf m0 = (hd.envAt k (startG y m0) m0).base 0 + BitVec.ofInt 64 8
      rw [hb0]
      exact (BitVec.sub_add_cancel _ _).symm
    · rfl
    · exact hrdx
    · rfl
  · -- the words
    simp only [hd, baseW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show m0.dmem.get? ((hd.envAt k (startG y m0) m0).base 0 + BitVec.ofNat 64 (112 + i)) =
        some (Sym.byteOf ((hd.envAt k (startG y m0) m0).base 1 + BitVec.ofInt 64 0) i)
      rw [hb0, show (hd.envAt k (startG y m0) m0).base 1 = y.clo from rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      have := slot_byte (o := 104) h104 hi
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · show m0.dmem.get? ((hd.envAt k (startG y m0) m0).base 1 + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf ((hd.envAt k (startG y m0) m0).base 2 + BitVec.ofInt 64 0) i)
      rw [show (hd.envAt k (startG y m0) m0).base 1 = y.clo from rfl,
        show (hd.envAt k (startG y m0) m0).base 2 = y.cs from rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.zero_add]
      exact word_byte hc1 hi
    · show m0.dmem.get? ((hd.envAt k (startG y m0) m0).base 1 + BitVec.ofNat 64 (8 + i)) =
        some (Sym.byteOf ((hd.envAt k (startG y m0) m0).base 4 + BitVec.ofInt 64 0) i)
      rw [show (hd.envAt k (startG y m0) m0).base 1 = y.clo from rfl,
        show (hd.envAt k (startG y m0) m0).base 4 = off y.ta 64 from rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ← off_off]
      exact word_byte hc3 hi
    · show m0.dmem.get? ((hd.envAt k (startG y m0) m0).base 2 + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf ((hd.envAt k (startG y m0) m0).base 3 + BitVec.ofInt 64 0) i)
      rw [show (hd.envAt k (startG y m0) m0).base 2 = y.cs from rfl,
        show (hd.envAt k (startG y m0) m0).base 3 = y.ctx from rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.zero_add]
      exact word_byte hc2 hi
    · show m0.dmem.get? ((hd.envAt k (startG y m0) m0).base 0 + BitVec.ofNat 64 (176 + i)) =
        some (Sym.byteOf (reg m0 .rbx) i)
      rw [hb0]
      have := slot_byte (o := 168) h168 hi
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · show m0.dmem.get? ((hd.envAt k (startG y m0) m0).base 0 + BitVec.ofNat 64 (72 + i)) =
        some (Sym.byteOf (reg m0 .rbx) i)
      rw [hb0]
      rw [← hrbx] at h64
      have := slot_byte (o := 64) h64 hi
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · exact slot_byte_w h8 hi
    · exact slot_byte_w h16 hi
    · exact slot_byte_w h24 hi
  · -- the label
    simp only [hd, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    rfl

end

end

end ProverAsm.Layout.FillJob.Block.Set
