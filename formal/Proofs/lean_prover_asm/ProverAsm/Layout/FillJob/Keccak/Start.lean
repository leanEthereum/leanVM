module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import ProverAsm.Layout.FillJob.Block.Ends
public import ProverAsm.Layout.FillJob.Block.Words

/-!
# `KECCAK`'s block closure: its start

From `FillBlockPre` (with `KECCAK`'s frame, `FillJobKeccak.FrameAt`) the piece's start (82) is at the cut `c0`
(`Keccak.BlockCuts`), as a fragment entered with `fsz = 8` (`Block.Ends.start_of_preG`: past the frame, regions of
bytes the claims read and the GOT slots of `memset` and `memcpy`). The ghosts (`startG`): below 18 the fixed ones; the
regions' bases: the closure, `ctx`, the height's word (the closure's second), `TABLES`, the two GOT slots, the
windows and the product's constants; `ctx`'s words at `72`, `80`, `24`, `40`, `48`, `56`, `64` (ghosts 40 to 46) and
the height (47); RCX, RBX, RBP, R12 to R15 (ghosts `100 + r.idx`); the frame word at `o(%rsp)` ghost `1000 + o / 8`.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel inputWindowsLabel outputWindowsLabel keccakRunsTables
  keccakWindowsTables tableFillTables)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (FrameAt frameSize bufOff)

@[expose] public section

section
variable [Kraken.Labels]

/-- `ctx`'s words the piece reads: the lanes' buffer and length, the trace, `gpow`'s buffer and length, the
instructions' buffer and length (ghosts 40 to 46). -/
def ctxOffs : List Nat := [72, 80, 24, 40, 48, 56, 64]

/-- The ghosts at the start `m0`. -/
def startG (y : FillEnv) (m0 : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m0 8 j else
  if 1000 ≤ j then BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 (8 * (j - 1000))) 8) else
  if 40 ≤ j ∧ j < 47 then BitVec.ofNat 64 (wordOf m0.dmem (off y.ctx (ctxOffs.getD (j - 40) 0)) 8) else
  if 200 ≤ j ∧ j < 212 then addrOf ((keccakRunsTables.getD (if j = 211 then 14 else j - 198) default).1) else
  match j with
  | 18 => y.clo
  | 19 => y.ctx
  | 20 => y.cs
  | 21 => addrOf gPowTablesLabel
  | 22 => gotAddr "memset"
  | 23 => gotAddr "memcpy"
  | 30 => addrOf inputWindowsLabel
  | 31 => addrOf outputWindowsLabel
  | 47 => BitVec.ofNat 64 (wordOf m0.dmem y.cs 8)
  | 101 => reg m0 .rcx
  | 103 => reg m0 .rbx
  | 105 => reg m0 .rbp
  | 112 => reg m0 .r12
  | 113 => reg m0 .r13
  | 114 => reg m0 .r14
  | 115 => reg m0 .r15
  | _ => 0

end

/-- A frame word `o(%rsp)` holding its start ghost `1000 + o / 8`, as region 0's word at `o + 8`. -/
def fwv (x : Nat) : Write := ⟨0, 8 * (x - 1000) + 8, 8, .var x⟩

/-- The frame words `c0` holds at their start ghosts. -/
def startXs : List Nat :=
  [1003, 1039, 1041, 1080, 1081, 1082, 1083, 1119, 1120, 1121, 1122, 1141, 1142, 1143, 1145, 1146, 1147, 1149, 1150,
    1151, 1153, 1154, 1155]

/-- `c0`'s words: frame words at their start ghosts, the closure's address, `clmul`'s mask, `ctx`'s. -/
theorem c0_words : ∀ w ∈ c0.words, w ∈ startXs.map fwv ∨ w = ⟨0, 952, 8, .ptr 1 0⟩ ∨
    (∃ j < 4, w = ⟨0, 2920 + 8 * j, 8, .lit 0x8888888888888888⟩) ∨ w ∈ ctxWs := by
  decide +kernel

/-- The product's constants' tables (`keccakRunsTables`' `2` to `12` and `14`) and the windows': each region's label
and size is a table's of `tableFillTables`. -/
theorem c0_tables : ∀ r, 7 ≤ r → r < 21 → ∃ t ∈ tableFillTables, ∃ v n, c0.rs[r]? = some (v, n) ∧ 0 < n ∧ n ≤ t.2.length ∧
    (v = 30 ∧ t.1 = inputWindowsLabel ∨ v = 31 ∧ t.1 = outputWindowsLabel ∨
      200 ≤ v ∧ v < 212 ∧ t = keccakRunsTables.getD (if v = 211 then 14 else v - 198) default) := by
  intro r h7 h21
  have hw : keccakWindowsTables ⊆ tableFillTables := fun t ht => List.mem_append_right _ ht
  have hk : keccakRunsTables ⊆ tableFillTables := fun t ht =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht)))
  match r, h7, h21 with
  | 7, _, _ => exact ⟨_, hw (List.mem_cons_of_mem _ (List.mem_singleton_self _)), 30, 1944, rfl,
      by decide, by decide +kernel, .inl ⟨rfl, rfl⟩⟩
  | 8, _, _ => exact ⟨_, hw (List.mem_cons_self ..), 31, 2592, rfl, by decide, by decide +kernel, .inr (.inl ⟨rfl, rfl⟩)⟩
  | 9, _, _ => exact ⟨_, hk (List.getElem_mem (n := 2) (by decide)), 200, 16, rfl, by decide, by decide +kernel,
      .inr (.inr ⟨by decide, by decide, rfl⟩)⟩
  | 10, _, _ => exact ⟨_, hk (List.getElem_mem (n := 3) (by decide)), 201, 16, rfl, by decide, by decide +kernel,
      .inr (.inr ⟨by decide, by decide, rfl⟩)⟩
  | 11, _, _ => exact ⟨_, hk (List.getElem_mem (n := 4) (by decide)), 202, 16, rfl, by decide, by decide +kernel,
      .inr (.inr ⟨by decide, by decide, rfl⟩)⟩
  | 12, _, _ => exact ⟨_, hk (List.getElem_mem (n := 5) (by decide)), 203, 16, rfl, by decide, by decide +kernel,
      .inr (.inr ⟨by decide, by decide, rfl⟩)⟩
  | 13, _, _ => exact ⟨_, hk (List.getElem_mem (n := 6) (by decide)), 204, 32, rfl, by decide, by decide +kernel,
      .inr (.inr ⟨by decide, by decide, rfl⟩)⟩
  | 14, _, _ => exact ⟨_, hk (List.getElem_mem (n := 7) (by decide)), 205, 32, rfl, by decide, by decide +kernel,
      .inr (.inr ⟨by decide, by decide, rfl⟩)⟩
  | 15, _, _ => exact ⟨_, hk (List.getElem_mem (n := 8) (by decide)), 206, 32, rfl, by decide, by decide +kernel,
      .inr (.inr ⟨by decide, by decide, rfl⟩)⟩
  | 16, _, _ => exact ⟨_, hk (List.getElem_mem (n := 9) (by decide)), 207, 32, rfl, by decide, by decide +kernel,
      .inr (.inr ⟨by decide, by decide, rfl⟩)⟩
  | 17, _, _ => exact ⟨_, hk (List.getElem_mem (n := 10) (by decide)), 208, 32, rfl, by decide, by decide +kernel,
      .inr (.inr ⟨by decide, by decide, rfl⟩)⟩
  | 18, _, _ => exact ⟨_, hk (List.getElem_mem (n := 11) (by decide)), 209, 32, rfl, by decide, by decide +kernel,
      .inr (.inr ⟨by decide, by decide, rfl⟩)⟩
  | 19, _, _ => exact ⟨_, hk (List.getElem_mem (n := 12) (by decide)), 210, 32, rfl, by decide, by decide +kernel,
      .inr (.inr ⟨by decide, by decide, rfl⟩)⟩
  | 20, _, _ => exact ⟨_, hk (List.getElem_mem (n := 14) (by decide)), 211, 32, rfl, by decide, by decide +kernel,
      .inr (.inr ⟨by decide, by decide, rfl⟩)⟩
  | _ + 21, _, h21 => exact absurd h21 (by omega)

/-! ## The start -/

section
variable [Host] {rt : Runtime} {S : Nat} {T : Nat} {tbs : Nat → BitVec 64} {off' : Nat} {y : FillEnv}
  {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 : DataMem} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {t : Nat} {m0 : MachineData}

/-- **The frame's aligned offsets** (`alignAll`): `ptr 0 o` is RSP plus `o − 8`, a multiple of `n`, RSP `0` modulo
`32`. -/
theorem align_ok (h32 : (rspOf m0).toNat % 32 = 0) (h8 : 8 ≤ (rspOf m0).toNat)
    (hnw : NoWrap (rspOf m0) frameSize) {env : Env} (hb : env.base 0 = Fragment.fragBase m0) :
    ∀ p ∈ alignAll, (p.1.eval env).toNat < p.2 := by
  have hfb := Fragment.fragBase_toNat h8
  unfold NoWrap at hnw
  have key : ∀ o n, n = 16 ∨ n = 32 → 8 ≤ o → o ≤ frameSize → (o - 8) % n = 0 →
      ((alignFactAt 0 o n).1.eval env).toNat < (alignFactAt 0 o n).2 := fun o n hn h8o hoF hon => by
    show (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 o) (BitVec.ofNat 64 (n - 1))).toNat < 1
    rw [BitVec.ofInt_natCast, hb]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
    rcases hn with rfl | rfl
    · rw [show (16 - 1 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Sym.toNat_add_ofNat _ _ (by simp only [frameSize] at hnw hoF; omega), hfb]
      omega
    · rw [show (32 - 1 : Nat) % 2 ^ 64 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Sym.toNat_add_ofNat _ _ (by simp only [frameSize] at hnw hoF; omega), hfb]
      omega
  intro p hp
  simp only [alignAll, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact key _ 32 (.inr rfl) (by omega) (by simp only [frameSize]; omega) (by omega)
  · exact key _ 16 (.inl rfl) (by omega) (by simp only [frameSize]; omega) (by omega)

/-- **The piece's start is at `c0`**, ghosts `startG y m0`, for any heap part and facts that hold at the start. -/
theorem c0_at (h : FillBlockPre rt S frameSize bufOff .keccak FrameAt T tbs off' y a Fresh d0 σ lines t m0)
    (hS8 : 8 ≤ S) {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (startG y m0) m0) :
    At2 k m0 8 (OutB S frameSize σ T lines m0) H c0 P (startG y m0) ⟨m0, Host.addrOf (k + c0.i)⟩ := by
  have hinv : FillInv .keccak y a Fresh d0 m0.dmem := h.2.1
  have hmap : Mapped m0.dmem (rspOf m0) frameSize := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hnw : NoWrap (rspOf m0) frameSize := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8 : 8 ≤ (rspOf m0).toNat := by have := h.2.2.2.2.1.1; omega
  obtain ⟨h32, -, -, -, -, -, hrdx, -, -, -, -, -, h944, hmask⟩ := h.1
  obtain ⟨hc0, hc8, -⟩ := hinv.1.2.2.2.2.2.2.2.2.1
  have hnwE : ∀ r ∈ fillEnvRegions .keccak y ++ fillRodata, NoWrap r.1 r.2 := hinv.2.2.2.2.2.2.2.2.2.1
  have mE : ∀ r ∈ fillEnvRegions .keccak y, r ∈ fillEnvRegions .keccak y ++ fillRodata :=
    fun r hr => List.mem_append_left _ hr
  have mclo : (y.clo, 16) ∈ fillEnvRegions .keccak y := by simp [fillEnvRegions, fillClosureRegions]
  have mcs : (y.cs, 8) ∈ fillEnvRegions .keccak y := by simp [fillEnvRegions, fillClosureRegions]
  have mctx : (y.ctx, 96) ∈ fillEnvRegions .keccak y := by simp [fillEnvRegions]
  have mT : ∀ t ∈ tableFillTables, (addrOf t.1, t.2.length) ∈ fillEnvRegions .keccak y ++ fillRodata :=
    fun t ht => List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨t, List.mem_append_left _ (List.mem_append_left _ ht), rfl⟩))
  -- a region of the environment or the read-only data: nonempty, not wrapping, bytes the claims read
  have hE : ∀ q ∈ fillEnvRegions .keccak y ++ fillRodata, ∀ n ≤ q.2, 0 < n →
      0 < n ∧ NoWrap q.1 n ∧ ∀ i < n, FillReads .keccak y a (q.1 + BitVec.ofNat 64 i) := fun q hq n hn h0 =>
    ⟨h0, by have := hnwE q hq; unfold NoWrap at this ⊢; omega,
      fun i hi => .inl ⟨q, hq, inRange_off _ (by omega)⟩⟩
  have hb0 : (c0.envAt k (startG y m0) m0).base 0 = Fragment.fragBase m0 := rfl
  -- a frame word `o(%rsp)`, ghost `1000 + o / 8`
  have hfw : ∀ x, 1000 ≤ x → 8 * (x - 1000) + 8 ≤ frameSize → ∀ i < 8,
      m0.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 (8 * (x - 1000) + 8 + i)) =
        some (Sym.byteOf (startG y m0 x) i) := fun x hx ho i hi => by
    have := slot_byte_w (slotAt_self hmap ho) hi
    rwa [show startG y m0 x = BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 (8 * (x - 1000))) 8) by
      simp only [startG, show ¬ x < 18 by omega, hx, ↓reduceIte]]
  -- a word of a region of bytes the claims read, its ghost the word there
  have hwr : ∀ {b : BitVec 64} {n : Nat}, (b, n) ∈ fillEnvRegions .keccak y → ∀ o, o + 8 ≤ n → ∀ i < 8,
      m0.dmem.get? (b + BitVec.ofNat 64 (o + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 (wordOf m0.dmem (off b o) 8)) i) := fun hm o ho i hi => by
    rw [← off_off]
    refine word_byte ⟨fun j hj => FillInv.isSome hinv (fillReads_of_env hm ?_), ?_⟩ hi
    · rw [off_off]
      exact inRange_off _ (by omega)
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverAsm.Runtime.LibcWitness.wordOf_lt _ _)]
  refine start_of_preG h hS8 (fun j hj => by simp [startG, hj]) rfl
    (fun r r' b b' n n' h0 _ hro _ hrb _ => ?_) (fun r b n h0 hrb => ?_) (fun p hp => ?_) (fun w hw i hi => ?_)
    (fun p hp => ?_) (fun p hp => by simp [c0, frameCut] at hp) (fun p hp => by simp [c0, frameCut] at hp)
    (align_ok h32 h8 hnw hb0) rfl hP
  · -- every region past the frame is read-only
    have hlt : r < 21 := by
      have := (List.getElem?_eq_some_iff.mp hrb).1
      simpa [Cut.regions, c0, frameCut, baseRs] using this
    exact absurd (by simp only [c0, frameCut, roBase, List.mem_map, List.mem_range]; exact ⟨r - 1, by omega, by omega⟩)
      hro
  · -- the regions but the frame
    have hrb' := hrb
    rw [Cut.regions_get] at hrb'
    rcases (show r < 7 ∨ 7 ≤ r ∧ r < 21 ∨ 21 ≤ r by omega) with hr | ⟨h7, h21⟩ | hr
    · match r, hr, hrb' with
      | 1, _, hrb' => cases hrb'; exact .inl (hE _ (mE _ mclo) 16 le_rfl (by decide))
      | 2, _, hrb' => cases hrb'; exact .inl (hE _ (mE _ mctx) 96 le_rfl (by decide))
      | 3, _, hrb' => cases hrb'; exact .inl (hE _ (mE _ mcs) 8 le_rfl (by decide))
      | 4, _, hrb' =>
        cases hrb'
        exact .inl ⟨by decide, hinv.2.2.2.2.2.2.2.2.1.1.2.1, fun i hi => fillReads_of_T56 (inRange_off _ hi)⟩
      | 5, _, hrb' => cases hrb'; exact .inr ⟨"memset", by decide, rfl, rfl⟩
      | 6, _, hrb' => cases hrb'; exact .inr ⟨"memcpy", by decide, rfl, rfl⟩
    · obtain ⟨t, ht, v, n', hr, hn0, hn, hv⟩ := c0_tables r h7 h21
      rw [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      obtain ⟨rfl, rfl⟩ := hrb'
      have hbase : startG y m0 v = addrOf t.1 := by
        rcases hv with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨h1, h2, rfl⟩
        · rw [hl]; rfl
        · rw [hl]; rfl
        · simp only [startG, show ¬ v < 18 by omega, show ¬ 1000 ≤ v by omega, show ¬ (40 ≤ v ∧ v < 47) by omega,
            h1, h2, and_self, ↓reduceIte]
      rw [hbase]
      exact .inl (hE _ (mT t ht) n' hn hn0)
    · have := (List.getElem?_eq_some_iff.mp hrb).1
      simp [Cut.regions, c0, frameCut, baseRs] at this
      omega
  · -- the registers
    simp only [c0, frameCut, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf m0 = (c0.envAt k (startG y m0) m0).base 0 + BitVec.ofInt 64 8
      rw [hb0]
      exact (BitVec.sub_add_cancel _ _).symm
    all_goals first | rfl | exact hrdx
  · -- the words
    rcases c0_words w hw with hw' | rfl | ⟨j, hj, rfl⟩ | hw'
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw'
      have hx' : 1000 ≤ x ∧ 8 * (x - 1000) + 8 ≤ frameSize := by
        simp only [startXs, List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [frameSize]
        omega
      exact hfw x hx'.1 hx'.2 i hi
    · show m0.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 (944 + 8 + i)) =
        some (Sym.byteOf (y.clo + BitVec.ofInt 64 0) i)
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      have := slot_byte h944 hi
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · show m0.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 (2920 + 8 * j + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 0x8888888888888888) i)
      rw [show 2920 + 8 * j + i = 2912 + 8 * j + 8 + i by omega, slot_byte (hmask j hj) hi]
      rfl
    · simp only [ctxWs, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show m0.dmem.get? (y.clo + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf (y.ctx + BitVec.ofInt 64 0) i)
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.zero_add]
        exact word_byte hc0 hi
      · show m0.dmem.get? (y.clo + BitVec.ofNat 64 (8 + i)) = some (Sym.byteOf (y.cs + BitVec.ofInt 64 0) i)
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ← off_off]
        exact word_byte hc8 hi
      · exact hwr mctx 72 (by decide) i hi
      · exact hwr mctx 80 (by decide) i hi
      · exact hwr mctx 24 (by decide) i hi
      · exact hwr mctx 40 (by decide) i hi
      · exact hwr mctx 48 (by decide) i hi
      · exact hwr mctx 56 (by decide) i hi
      · exact hwr mctx 64 (by decide) i hi
      · show m0.dmem.get? (y.cs + BitVec.ofNat 64 (0 + i)) =
          some (Sym.byteOf (BitVec.ofNat 64 (wordOf m0.dmem y.cs 8)) i)
        have := hwr mcs 0 (by decide) i hi
        rwa [show off y.cs 0 = y.cs by simp [off]] at this
  · -- the labels
    simp only [c0, frameCut, labs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> rfl

end

end

end ProverAsm.Layout.FillJob.Keccak
