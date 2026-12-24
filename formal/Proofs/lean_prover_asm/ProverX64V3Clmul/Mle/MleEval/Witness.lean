module

public import ProverAsm.Witness.Commit
public import ProverX64V3Clmul.Mle.MleEval.Spec
import ProverAsm.Heavy
import ProverAsm.Runtime.LibcWitness.Bcmp

/-!
# `mle_eval`'s hypotheses hold together

On the commitment's witness memory (`ProverAsm.Witness.Commit.dm`, its runtime `rt` and state `σ`,
the pool of one thread `0x4000`, `scr`):

- `mleEval_pre3`: `MleEvalPre` of a table of `8 = 2^3` words (`tbl`, the first words of
  `standard(1)`'s tables at `0x12000`) at the point of three zero scalars (`0x53000`), with
  `6136` bytes of stack (`FROBENIUS`'s region, from `0x81000`), so `mle_eval`'s path through
  `packed_eq` (`pathC`) and `mleEval_spec`'s stack (`evalStack 160 ≤ 6136`); `livePos_σ`;
- `dispParts3`: the dispatch's parts (`DispParts`) of that state, through `MleEvalPre.parts`;
- `packedEqPre3`: `packed_eq`'s precondition at its call from that state (`PackedEq.pre_of_call`),
  the frame `160` bytes below the entry's RSP, the `Vec` at its offset `72`;
- `foldPre1`: `fold_ladder`'s precondition on a buffer of one element (`0x12000`, live in
  `σF`) with the header `(1, 0x12000, 1)` at `0x10018`, no coordinate.
-/

namespace ProverX64V3Clmul.Mle.MleEval.Witness

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Witness.Commit
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalPre mleRegions)
open ProverAsm.Contract.Commit (length_flatMap_toBytes length_nttTables)
open XmssAsm.Witness (HoldsAt)
open ProverX64V3Clmul.Mle.FillTab (DispParts mleDisp)

@[expose] public section

/-- The stack's top: the end of `FROBENIUS`'s region, less the return address. -/
abbrev rspW : BitVec 64 := 0x827F8

/-- The stack's bytes below RSP. -/
abbrev SW : Nat := 6136

/-- The table: the first eight words of `standard(1)`'s tables. -/
def tbl : List K := (nttTables 1).take 8

/-- `packed_eq`'s call from `sW`: RSP the frame's base, `160` below, the `Vec` at its offset `72`, the
point's three scalars at `0x53000`. -/
def sP : MachineData :=
  { regs := { rsp := 0x82758, rdi := 0x827A0, rsi := 0x53000, rdx := 3 }, dmem := dm }

/-- The runtime's state with `fold_ladder`'s buffer of one element, `24` bytes at `0x12000`, live. -/
def σF : RtState := ⟨fun _ ↦ False, [(0x12000, 24)]⟩

/-- `fold_ladder`'s entry on that buffer: the result at `0x64000`, the header at `0x10018`, no coordinate. -/
def sF : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspW, rdi := 0x64000, rsi := 0x10018, rdx := 0x53000, rcx := 0 }, dmem := dm }

/-- The buffer's element: its three words. -/
def cF : ProverAsm.Mle.Buf E := fun _ ↦
  (⟨ProverAsm.Runtime.word64 dm 0x12000, ProverAsm.Runtime.word64 dm 0x12008,
    ProverAsm.Runtime.word64 dm 0x12010⟩ : ProverAsm.FieldE.F192).toE

/-- `mle_eval`'s entry: the result at `0x64000`, the table at `0x12000`, the point at `0x53000`. -/
def sW : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspW, rdi := 0x64000, rsi := 0x12000, rdx := 8, rcx := 0x53000, r8 := 3 },
    dmem := dm }

end

public section

theorem tbl_length : tbl.length = 8 := by simp [tbl, length_nttTables]

theorem flatMap_take_K : ∀ (xs : List K) (n : Nat),
    (xs.take n).flatMap K.toBytes = (xs.flatMap K.toBytes).take (8 * n)
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | x :: xs, n + 1 => by
    have hl : (K.toBytes x).length = 8 := by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, flatMap_take_K xs n, List.take_append,
      List.take_of_length_le (l := x.toBytes) (by rw [hl]; omega), hl, show 8 * (n + 1) - 8 = 8 * n by omega]

theorem livePos_σ : LivePos σ := fun b hb ↦ by
  simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> decide +kernel

theorem mleRegions_w : mleRegions sW tbl.length [(0 : E), 0, 0].length =
    [(0x64000, 24), (0x12000, 64), (0x53000, 72)] := by
  rw [tbl_length]; rfl

theorem stackOk_w : StackOk sW SW := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [show rspOf sW - BitVec.ofNat 64 SW = (0x81000 : BitVec 64) by decide +kernel]
  have h : HoldsAt dm 0x81000 frobW := hold 100 (by decide +kernel)
  exact mapped_of h (SW + 8) (by rw [length_frobW])

theorem rtPre_w : RtPre rt SW σ sW :=
  ⟨stackOk_w, trivial,
    ⟨fun _ _ _ _ h ↦ h, by unfold LiveDisjoint Apart; decide +kernel, fun b hb ↦ by
      simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨mapped_of (hold 99 (by decide +kernel)) 8 (by decide +kernel), noWrap_of (by decide +kernel), by decide +kernel⟩
      · exact ⟨mapped_of (hold 5 (by decide +kernel)) 640 (by decide +kernel), noWrap_of (by decide +kernel),
          by decide +kernel⟩
      · exact ⟨mapped_of (hold 6 (by decide +kernel)) 24 (by decide +kernel), noWrap_of (by decide +kernel),
          by decide +kernel⟩⟩,
    fun _ _ h ↦ h, gotSlots_dm, by unfold GotOffStack scratchRet InRange; decide +kernel⟩

theorem ksAt_w : KsAt dm 0x12000 tbl := by
  refine ⟨noWrap_of (by rw [tbl_length]; decide +kernel), ?_⟩
  have h0 : HoldsAt dm 0x12000 ((nttTables 1).flatMap K.toBytes) := hold 15 (by decide +kernel)
  have h := hold_sub h0 0 64 (by
    show 64 ≤ ((nttTables 1).flatMap K.toBytes).length
    rw [length_flatMap_toBytes, length_nttTables]; decide +kernel)
  have e : ((nttTables 1).flatMap K.toBytes).take 64 = tbl.flatMap K.toBytes := by
    rw [tbl, flatMap_take_K]
  rw [← e]
  exact h

/-- **`mle_eval`'s precondition on three coordinates**, with `6136` bytes of stack. -/
theorem mleEval_pre3 : MleEvalPre rt SW σ 1 0x4000 0x5000 0x6000 scr tbl [0, 0, 0] sW := by
  refine ⟨rfl, by decide +kernel, rtPre_w, poolReady, ksAt_w, by rw [tbl_length]; rfl, ?_, by decide +kernel, by decide +kernel,
    mapped_of (hold 103 (by decide +kernel)) 24 (by decide +kernel), tablesAt_of sW rfl _ _ (by decide +kernel),
    fun v h ↦ vtablesAt_ood v (List.mem_append_right _ h),
    rodataSafe _ (by decide +kernel) (mapped_regions_append (mapped_regions_append (mapped_regions_append
      (mapped_tables (tablesAt_of sW rfl 0 _ (by decide +kernel))) mapped_vt_fillEq) mapped_tls) mapped_panic),
    ?_, ?_, ?_, ?_,
    ProverAsm.Runtime.Fragment.not_scratchRet_of_offStacks stackOk_w
      (by unfold OffStack NoWrap Apart; decide +kernel), tlsIndex_m.1, tlsIndex_m.2, inTask_m⟩
  · have h : HoldsAt dm 0x53000 (z 72) := hold 53 (by decide +kernel)
    rwa [show z 72 = [(0 : E), 0, 0].flatMap E.toBytes by decide +kernel] at h
  · rw [mleRegions_w]; exact regions_of _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [mleRegions_w]; exact scratchPre _ (by decide +kernel)
  · rw [mleRegions_w]
    exact panicFree _ _ _ (by unfold OffStack NoWrap Apart; decide +kernel) (regionsApart_of _ _ (by decide +kernel))
  · rw [mleRegions_w]
    exact sharedApart_of _ _ _ rfl (regionsApart_of _ _ (by decide +kernel)) (regionsApart_of _ _ (by decide +kernel))

/-- **The dispatch's parts** of that state. -/
theorem dispParts3 : ∃ rs ro, DispParts rt SW σ 1 0x4000 0x5000 0x6000 scr rs ro sW :=
  ⟨_, _, mleEval_pre3.parts⟩

/-- **`mle_eval`'s contract applies**: the state takes the path through `packed_eq` with the stack
`mleEval_spec` asks for `Sc = 160`, from a state whose live blocks have a byte. -/
theorem spec_applies : evalStack 160 ≤ SW ∧ 3 ≤ (reg sW .r8).toNat ∧ LivePos σ ∧
    MleEvalPre rt SW σ 1 0x4000 0x5000 0x6000 scr tbl [0, 0, 0] sW :=
  ⟨by decide +kernel, by decide +kernel, livePos_σ, mleEval_pre3⟩

/-! ## `packed_eq`'s call -/

/-- **`packed_eq`'s precondition** at its call from `sW`, for the dispatcher's worker. -/
theorem packedEqPre3 : ∃ w0, PackedEq.PackedEqPre rt (SW - 160) 160 σ (mleDisp 1 0x4000 0x5000 0x6000 w0 scr)
    scr.lines ((mleDisp 1 0x4000 0x5000 0x6000 w0 scr).W scr.lines dm) [0, 0, 0] sP := by
  have hP := mleEval_pre3.parts
  obtain ⟨w0, hw0, hlt⟩ := hP.worker
  have hc : PackedEq.CallAt sW sP SW (SW - 160) 160 :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun _ h ↦ h, fun _ _ ↦ rfl⟩
  have hpt : HoldsAt dm 0x53000 (z 72) := hold 53 (by decide +kernel)
  obtain ⟨hone, honeA, hs32, hs32Al, hs32A, hs16, hs16Al, hs16A⟩ :=
    PackedEq.consts_of_parts (w0 := w0) hP mleEval_pre3.2.2.2.2.2.2.2.2.2.2.1 (by simp)
      (by simp [tlsIndexRegions])
  refine ⟨w0, PackedEq.pre_of_call (r := [0, 0, 0]) (o := 72) (Sc := 160) hc rtPre_w (hP.dispAt hw0 hlt)
    (fun q hq ↦ hP.stack q hq) rfl (by decide +kernel) (by decide +kernel) le_rfl (by decide +kernel) rfl
    (esAt_of_flatMap (noWrap_of (by decide +kernel))
      (by rwa [show z 72 = [(0 : E), 0, 0].flatMap E.toBytes by decide +kernel] at hpt))
    ?_ rfl (by decide +kernel) (by decide +kernel) hone honeA hs32 hs32Al hs32A hs16 hs16Al hs16A⟩
  exact PackedEq.area_of_arg hP (by simp [tlsIndexRegions])
    (by simp only [List.mem_append]; exact .inr FillTab.vtMem_fillEq)
    (by simp only [List.mem_append]; exact .inl FillTab.constMem_tables)
    (r := (0x53000, 24 * [(0 : E), 0, 0].length)) (by rw [mleRegions_w]; simp) (by decide +kernel) le_rfl
    (mapped_of hpt 72 (by decide +kernel))

/-! ## `fold_ladder` -/

theorem gotSlots_F : GotSlots σF dm :=
  gotSlots_at (g := 0) (v := 0x401000) gotAddr_dm (by decide +kernel)
    (gotWords_of (hold 64 (by decide +kernel) :
      HoldsAt dm (BitVec.ofNat 64 0) (List.replicate 13 (w 0x401000)).flatten) (by decide +kernel)
      (by decide +kernel))
    (by decide +kernel) (fun _ h ↦ h) (by decide +kernel)

theorem rtPre_F : RtPre rt SW σF sF :=
  ⟨stackOk_w, trivial,
    ⟨fun _ _ _ _ h ↦ h, List.pairwise_singleton _ _, fun b hb ↦ by
      obtain rfl : b = (0x12000, 24) := by simpa [σF] using hb
      have h0 : HoldsAt dm 0x12000 ((nttTables 1).flatMap K.toBytes) := hold 15 (by decide +kernel)
      exact ⟨mapped_of h0 24 (by rw [length_flatMap_toBytes, length_nttTables]; decide +kernel),
        noWrap_of (by decide +kernel), by decide +kernel⟩⟩,
    fun _ _ h ↦ h, gotSlots_F, by unfold GotOffStack scratchRet InRange; decide +kernel⟩

/-- An area of `sF`: mapped, off its stack, above the GOT slots. -/
theorem area_F {a : BitVec 64} {n : Nat} (hm : Mapped dm a n) (hoff : OffStackD sF SW a n)
    (h104 : 104 ≤ a.toNat) : FoldLadder.Area SW σF sF a n :=
  ⟨hm, hoff.1, by unfold Apart; omega, gotApart_at gotAddr_dm hoff.1 (by decide +kernel) (.inl h104),
    fun _ _ h ↦ h⟩

theorem word_ent (i : Nat) (hi : i < ents.length) (v : Nat)
    (hv : ((List.range 8).map fun k ↦ (ents[i].2.2.getD k 0).toNat * 256 ^ k).sum = v)
    (hn : 8 ≤ ents[i].2.2.length) : WordAt dm ents[i].1 8 v :=
  ⟨mapped_of (hold i hi) 8 hn, (word0 i hi 8 hn).trans hv⟩

theorem wordF (j : Nat) (hj : j < 3) :
    WordAt dm (0x12000 + BitVec.ofNat 64 (8 * j)) 8 (ProverAsm.Runtime.word64 dm (0x12000 + BitVec.ofNat 64 (8 * j))).toNat := by
  have h0 : HoldsAt dm 0x12000 ((nttTables 1).flatMap K.toBytes) := hold 15 (by decide +kernel)
  refine ⟨mapped_at h0 (8 * j) 8 (by rw [length_flatMap_toBytes, length_nttTables]; omega), ?_⟩
  rw [ProverAsm.Runtime.word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverAsm.Runtime.LibcWitness.wordOf_lt _ _)]

/-- **`fold_ladder`'s precondition**: the buffer of one element live, no coordinate. -/
theorem foldPre1 : FoldLadder.FoldPre rt SW 160 σF cF [] 0x12000 1 1 sF := by
  have htabs : TablesAt sF SW oodTables := tablesAt_of sF rfl _ _ (by decide +kernel)
  have hfT := tableWord htabs (l := ".LCPI761_0") (bs := reduceShuffleBytes) (by simp [oodTables])
  rw [bytesVal_reduceShuffle] at hfT
  have hfL : reduceShuffleBytes.length = 16 := by decide +kernel
  rw [hfL] at hfT
  have h0 : HoldsAt dm 0x12000 ((nttTables 1).flatMap K.toBytes) := hold 15 (by decide +kernel)
  have hbufM : Mapped dm 0x12000 24 :=
    mapped_of h0 24 (by rw [length_flatMap_toBytes, length_nttTables]; decide +kernel)
  have hout : Mapped dm 0x64000 24 := mapped_of (hold 103 (by decide +kernel)) 24 (by decide +kernel)
  have hhdr : Mapped dm 0x10018 24 := fun i hi ↦ by
    rcases (by omega : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i) with h | h | h
    · exact mapped_of (hold 11 (by decide +kernel) : HoldsAt dm 0x10018 (w 1)) 8 (by decide +kernel) i h
    · have hh : HoldsAt dm 0x10020 (w nttTb.toNat) := hold 12 (by decide +kernel)
      have := mapped_of hh 8 (by decide +kernel)
        (i - 8) (by omega)
      rwa [show (0x10020 : BitVec 64) + BitVec.ofNat 64 (i - 8) = 0x10018 + BitVec.ofNat 64 i by
        rw [show (0x10020 : BitVec 64) = 0x10018 + BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]] at this
    · have hh : HoldsAt dm 0x10028 (w 1) := hold 13 (by decide +kernel)
      have := mapped_of hh 8 (by decide +kernel)
        (i - 16) (by omega)
      rwa [show (0x10028 : BitVec 64) + BitVec.ofNat 64 (i - 16) = 0x10018 + BitVec.ofNat 64 i by
        rw [show (0x10028 : BitVec 64) = 0x10018 + BitVec.ofNat 64 16 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega]] at this
  exact {
    rt := rtPre_F
    df := rfl
    hS := by decide +kernel
    hSc := by decide +kernel
    capW := (word_ent 11 (by decide +kernel) 1 (by decide +kernel) (by decide +kernel) : WordAt dm 0x10018 8 1)
    bufW := (word_ent 12 (by decide +kernel) _ (by decide +kernel) (by decide +kernel) :
      WordAt dm 0x10020 8 (0x12000 : BitVec 64).toNat)
    lenW := (word_ent 13 (by decide +kernel) 1 (by decide +kernel) (by decide +kernel) : WordAt dm 0x10028 8 1)
    capPos := by decide +kernel
    lenCap := le_rfl
    live := by simp [σF]
    cur := fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact ⟨wordF 0 (by decide +kernel), wordF 1 (by decide +kernel), wordF 2 (by decide +kernel)⟩
    rcx := rfl
    pointAt := fun i hi ↦ absurd hi (by simp)
    const := hfT.1
    constAl := by have := hfT.2.1; rwa [show tableAlign ".LCPI761_0" = 16 by decide +kernel] at this
    outA := area_F hout (by decide +kernel) (by decide +kernel)
    hdrA := area_F hhdr (by decide +kernel) (by decide +kernel)
    pointA := area_F (fun _ h ↦ absurd h (by simp)) (by decide +kernel) (by decide +kernel)
    constA := area_F hfT.1.1 (by decide +kernel) (by decide +kernel)
    outBuf := by unfold Apart; decide +kernel
    hdrBuf := by unfold Apart; decide +kernel
    pointBuf := by unfold Apart; decide +kernel
    constBuf := by unfold Apart; decide +kernel
    bufStk := by unfold Apart; decide +kernel
    outHdr := by unfold Apart; decide +kernel }

end

#guard_axioms ProverX64V3Clmul.Mle.MleEval.Witness.packedEqPre3
#guard_axioms ProverX64V3Clmul.Mle.MleEval.Witness.foldPre1
#guard_axioms ProverX64V3Clmul.Mle.MleEval.Witness.dispParts3
#guard_axioms ProverX64V3Clmul.Mle.MleEval.Witness.spec_applies

end ProverX64V3Clmul.Mle.MleEval.Witness
