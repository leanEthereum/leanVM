module

public import ProverX64V3Clmul.KeccakGkr.Prove.Clone
public import ProverX64V3Clmul.KeccakGkr.Prove.WalksClaim
public import ProverX64V3Clmul.Mle.FillDbl.Contract

/-!
# `Witness::prove`'s first claim: the `mu` table (x86-64)

From the `mu` table's `malloc` (`c199`) to `fill_eq_doubling`'s return (`c207`): a null table
stops; otherwise `fill_eq_doubling(instance[..4], mu)` writes `eq` of the instance's first four
variables (`muM`) into it.

- `muM`: the table's model, `eqTable instance[..4]`;
- `P207`: the facts at `c207`, the table a block of the run with its values;
- `apart_blk_rd`, `apart_stk_rd`, `apart_blk_stk`: the ranges a callee reads and writes apart;
- `fillDblPre_of`: `fill_eq_doubling`'s precondition at the call;
- `c199_step`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (ElemsAt SliceAt F192At NatAt)
open ProverX64V3Clmul.Mle.FillDbl (FillDblPre FillDblPost oneConst spill32 spill16 spill32Word)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)

@[expose] public section

variable [Kraken.Labels]

/-- The `mu` table's model: `eq` of the instance's first four variables. -/
def muM (c : Call) : List LeanVM.Parameters.E := (LeanVM.Prover.eqTable (c.output.instance.take 4)).toList

/-- `fill_eq_doubling`'s symbol. -/
def fillDblSym : Label :=
  "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear16fill_eq_doubling"

/-- **After `fill_eq_doubling`** (`c207`): `1600` weights; the `mu` table (ghost `47`) a block of
the run holding `muM`. -/
structure P207 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pg : PG c g
  w1600 : c.output.weights.length = 1600
  ne : g 47 ≠ 0
  pv : PV c ((g 47, 384) :: clBl c g) (vs170 c g ++ [((g 47).toNat, muM c)]) g d

end

/-! ## Ranges -/

public section

variable [Kraken.Labels] {c : Call}

theorem muM_length (he : Entry c) : (muM c).length = 16 := by
  have h9 := he.shape.nLog_ge
  rw [muM, Array.length_toList, ProverAsm.Mle.eqTable_size, List.length_take, inst_len he]
  rw [show min 4 c.w.shape.nLog = 4 by omega]; rfl

/-- `fill_eq_doubling`'s stack (its `152` bytes and the return address) from the frame: on the
call's stack. -/
theorem stk152 (he : Entry c) {d : MachineData}
    (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {i : Nat} (hi : i < 160) :
    scratchRet c.m0 c.n (rspOf d - BitVec.ofNat 64 152 + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have h152 : 152 ≤ c.S := by
    have := he.eqStack; have := he.hSc
    unfold Mle.FillTab.stackFor at *; unfold SlotWeights.frameBytes at *; omega
  have hd : (rspOf d).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  have hs : (rspOf d - BitVec.ofNat 64 152).toNat = (rspOf d).toNat - 152 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  rw [he.stack_iff, toNat_add_ofNat _ _ (by omega), hs]
  omega

/-- **A block of the run and read bytes** are apart. -/
theorem apart_blk_rd (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : Sponge} {σc : RtState} {d : MachineData} (h : RunAt c lines bl sp σc d) {b : Region}
    (hb : b ∈ bl) (hpos : 0 < b.2) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hrd : ∀ i < n, c.Rd (a + BitVec.ofNat 64 i) ∧ (c.m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome) :
    Apart b.1 b.2 a n :=
  apart_of_bytes hpos hn fun i hi hin ↦ (h.rdByte he (hrd i hi).1 (hrd i hi).2).2 b hb hin

/-- **`fill_eq_doubling`'s stack and read bytes** are apart. -/
theorem apart_stk_rd (he : Entry c) {d : MachineData}
    (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hrd : ∀ i < n, c.Rd (a + BitVec.ofNat 64 i)) :
    Apart (rspOf d - BitVec.ofNat 64 152) 160 a n :=
  apart_of_bytes (by decide) hn fun i hi hin ↦ by
    obtain ⟨j, hj, he'⟩ := eq_add_of_inRange hin
    exact (he.rd _ (hrd i hi)).2.1 (he' ▸ stk152 he hr1 hj)

/-- **A block of the run and `fill_eq_doubling`'s stack** are apart. -/
theorem apart_blk_stk (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : Sponge} {σc : RtState} {d : MachineData} (h : RunAt c lines bl sp σc d) {b : Region}
    (hb : b ∈ bl) (hpos : 0 < b.2) (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) :
    Apart b.1 b.2 (rspOf d - BitVec.ofNat 64 152) 160 :=
  apart_of_bytes hpos (by decide) fun i hi hin ↦ h.stackByte he (stk152 he hr1 hi) b hb hin

/-- A constant's bytes: read bytes, data memory at the entry. -/
theorem constAt_rd {d : DataMem} {l : Label} {n v : Nat} (h : ConstAt c.Rd d l n v) (i : Nat)
    (hi : i < n) : c.Rd (addrOf l + BitVec.ofNat 64 i) ∧
      (d.get? (addrOf l + BitVec.ofNat 64 i)).isSome :=
  ⟨h.2.2 i hi, h.1.1 i hi⟩

/-- A constant along the run. -/
theorem constAt_run (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : Sponge} {σc : RtState} {d : MachineData} (h : RunAt c lines bl sp σc d) {l : Label}
    {n v : Nat} (hc : ConstAt c.Rd c.m0.dmem l n v) : WordAt d.dmem (addrOf l) n v :=
  hc.1.of_agree fun i hi ↦ h.rd_get he (hc.2.2 i hi) (hc.1.1 i hi)

/-- The values from the point on lie in the point's block or the clone's. -/
theorem vs170_bytes (he : Entry c) {g : Nat → BitVec 64} {p : BitVec 64} (hp : ValByte (vs170 c g) p) :
    InRange (g 38) (24 * ptLen c) p ∨ InRange (g 43) (24 * c.output.weights.length) p := by
  obtain ⟨v, hv, i, hi, rfl⟩ := hp
  simp only [vs170, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · rw [pointM_length he] at hi
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact .inl (inRange_of_lt _ hi)
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact .inr (inRange_of_lt _ hi)

omit [Kraken.Labels] in
theorem valByte_append {vs ws : List (Nat × List LeanVM.Parameters.E)} {p : BitVec 64}
    (h : ValByte (vs ++ ws) p) : ValByte vs p ∨ ValByte ws p := by
  obtain ⟨v, hv, i, hi, rfl⟩ := h
  rcases List.mem_append.mp hv with hv | hv
  · exact .inl ⟨v, hv, i, hi, rfl⟩
  · exact .inr ⟨v, hv, i, hi, rfl⟩

omit [Kraken.Labels] in
theorem rs0_pos : ∀ q ∈ rs0, 0 < q.2 := by decide

end

/-! ## `fill_eq_doubling` -/

public section

variable [Host] {k : Nat} {c : Call}

omit [Host] in
theorem c207_regions (g : Nat → BitVec 64) : c207.regions g = c199.regions g ++ [(g 47, 384)] := by
  simp [Cut.regions, c207, c199, muCut, base, List.map_append]

/-- **The `mu` table, a new region of `c207`**, from a block of the run. -/
theorem fresh_mu {g : Nat → BitVec 64} {d2 : MachineData}
    {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {σc : RtState}
    (h : RunAt c lines bl sp σc d2) (hb : (g 47, 384) ∈ bl)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c199.regions g)[r]? = some (b, n) → ∀ i < n,
      ¬Out c (b + BitVec.ofNat 64 i) ∧ (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome) :
    Fresh2 c.m0 d2 (Out c) c207 g 8 := by
  have hlen : (c199.regions g).length = 8 := by simp [Cut.regions, c199, base, rs0_eq]
  have hborn : ∀ i < 384, Out c (g 47 + BitVec.ofNat 64 i) ∨ Unm c.m0 (g 47 + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      rcases (h.blocks _ hb).2 _ (inRange_of_lt _ hi) with h' | h' | h'
      · exact .inl (.inl h')
      · exact .inr h'
      · exact .inl (.inr (.inr (.inr (.inr h'))))
  intro r hr b n hbn
  rw [c207_regions, List.getElem?_append_right (by omega), hlen] at hbn
  have hr8 : r - 8 = 0 := by
    by_contra hne
    rw [List.getElem?_eq_none (by simp; omega)] at hbn
    cases hbn
  rw [hr8] at hbn
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbn
  obtain ⟨rfl, rfl⟩ := hbn
  refine ⟨fun i hi ↦ (h.block_off hb (inRange_of_lt _ hi)).2, h.blockNw hb,
    fun r2 b2 n2 hr2 hb2 _ ↦ ?_, fun hn ↦ absurd (by simp [c207, muCut]; omega) hn,
    fun _ i hi ↦ (hborn i hi).imp id fun h ↦ Option.isNone_iff_eq_none.mp h⟩
  rw [c207_regions] at hb2
  have hr2' : r2 < 8 := by
    by_contra hge
    rw [List.getElem?_append_right (by omega), hlen] at hb2
    have : r2 - 8 ≠ 0 := by omega
    rw [List.getElem?_eq_none (by simp; omega)] at hb2
    cases hb2
  rw [List.getElem?_append_left (by omega)] at hb2
  have hpos : 0 < n2 := by
    have hmem := List.mem_of_getElem? hb2
    simp only [Cut.regions, c199, base, List.mem_map] at hmem
    obtain ⟨q, hq, hqe⟩ := hmem
    rw [← (Prod.mk.inj hqe).2]
    exact rs0_pos q hq
  refine apart_of_bytes (by decide) hpos fun i hi hin ↦ ?_
  obtain ⟨j, hj, hje⟩ := eq_add_of_inRange hin
  obtain ⟨hno, hmap⟩ := hreg r2 b2 n2 hb2 i hi
  rcases hborn j hj with h' | h'
  · exact hno (hje ▸ h')
  · exact not_unm_of_isSome hmap (hje ▸ h')

end

end ProverX64V3Clmul.KeccakGkr.Prove
