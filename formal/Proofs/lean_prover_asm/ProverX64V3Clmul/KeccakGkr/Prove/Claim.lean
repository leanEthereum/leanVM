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
  al43 : g 43 ≠ 0 ∧ (g 43).toNat % 8 = 0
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

/-- **From `c199`**: a null table stops; otherwise `fill_eq_doubling` fills it, at `c207`. -/
theorem c199_step (hp : Placed WitnessProve.code k) (he : Entry c)
    (hfd : ∀ r, Spec (Kraken.label! fillDblSym) (FillDblPre r) (FillDblPost r)) (hdk : DfKept)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c199 (P199 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c207 (P207 c) g' st') st := by
  have hP := hA.p
  obtain ⟨r0, r1, c2, c3, c4, c5, cW⟩ := w199_ok
  refine At2.walk hp hA w199 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  let env := c199.envAt k g st.data
  have hne : g 47 ≠ 0 := by
    have h0 := hc.1
    simp only at h0
    rw [zero_cond (x := .var 47) (a := (g 47).toNat)
      (by show g 47 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (g 47).isLt] at h0
    simp only [decide_eq_false_iff_not] at h0
    exact fun h ↦ h0 (by rw [h]; rfl)
  obtain ⟨-, -, hV⟩ : g 47 ≠ 0 ∧ (g 47).toNat % 8 = 0 ∧
      PV c ((g 47, 384) :: clBl c g) (vs170 c g) g st.data := by
    rcases hP.res with ⟨h0, -⟩ | h
    · exact absurd h0 hne
    · exact h
  have hG := hP.pg
  have h9 := he.shape.nLog_ge
  have hil := inst_len he
  set bl := (g 47, 384) :: clBl c g with hbl
  have hsg : ∀ b ∈ segBl c g, b ∈ bl := fun b hb ↦
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
  have hb0 := region0 hA (A := c199) rfl
  have hk01 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r1]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hV1 := hV.write he hsg (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf cW)
    (fun p hp ↦ lim0_stack he hb0 hp) hm.df
  obtain ⟨lines, σc, hrun1⟩ := hV1.pk.run
  have hmb : (g 47, 384) ∈ bl := List.mem_cons_self
  have hnwM := hrun1.blockNw hmb
  -- the instance at the call: read bytes kept
  have hinst : SliceAt 24 8 (F192At c.Rd) st1.data.dmem (g 41).toNat c.output.instance :=
    sliceE_agree hG.inst fun i hi ↦ by
      have hb := sliceE_byte hG.inst hi
      exact hrun1.rd_get he hb.2 hb.1
  have hirb : ∀ i < 96, c.Rd (g 41 + BitVec.ofNat 64 i) ∧
      (c.m0.dmem.get? (g 41 + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by
    have hb := sliceE_byte hG.inst (i := i) (by rw [hil]; omega)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb
    exact ⟨hb.2, hb.1⟩
  set r := c.output.instance.take 4 with hr
  have hrl : r.length = 4 := by rw [hr, List.length_take, hil]; omega
  have hrdi : reg st1.data .rdi = g 41 := hm.regs .rdi _ c2
  have hrdx : reg st1.data .rdx = g 47 := hm.regs .rdx _ c4
  have hpre : FillDblPre r st1.data := by
    have hnwI := hinst.2.2.1
    rw [hil] at hnwI
    have h96 : 24 * r.length = 96 := by rw [hrl]
    have h384 : 24 * 2 ^ r.length = 384 := by rw [hrl]; rfl
    have hst := (hrun1.rtPre he hr1).1
    refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_, ?_, ?_, constAt_run he hrun1 he.one, he.one.2.1,
      constAt_run he hrun1 he.s32.1, he.s32.2, he.s32.1.2.1, constAt_run he hrun1 he.s16.1,
      he.s16.2, he.s16.1.2.1, ProverX64V3Clmul.Runtime.StackOk.mono hst (by
        have := he.eqStack; have := he.hSc
        unfold Mle.FillTab.stackFor SlotWeights.frameBytes at *; omega), ?_, fun _ ↦ ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrdi]
      have := hinst.2.2.2 i (by rw [hil]; rw [hrl] at hi; omega)
      have hri : r[i] = c.output.instance[i]'(by rw [hil]; rw [hrl] at hi; omega) := by
        simp only [hr, List.getElem_take]
      rw [hri]
      have h' := eAt_of_f192At this
      rwa [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h'
    · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ c3, hrl]; rfl
    · rw [hrdi, h96]; unfold NoWrap; omega
    · rw [show reg st1.data .rcx = _ from hm.regs .rcx _ c5, hrl]; rfl
    · rw [hrdx, h384]; exact fun i hi ↦ (hrun1.block_off hmb (inRange_of_lt _ hi)).2
    · rw [hrdx, h384]; exact hnwM
    · rw [hrdx, h384]
      exact apart_blk_stk he hrun1 hmb (show 0 < 384 by decide) hr1
    · rw [hrdx, hrdi, h384, h96]
      exact apart_blk_rd he hrun1 hmb (show 0 < 384 by decide) (by decide) hirb
    · rw [hrdi, h96]
      exact fun _ ↦ apart_stk_rd he hr1 (by decide) fun i hi ↦ (hirb i hi).1
    · rw [hrdx, h384]
      exact apart_blk_rd he hrun1 hmb (show 0 < 384 by decide) (by decide) (constAt_rd he.one)
    · rw [hrdx, h384]
      exact apart_blk_rd he hrun1 hmb (show 0 < 384 by decide) (by decide) (constAt_rd he.s32.1)
    · rw [hrdx, h384]
      exact apart_blk_rd he hrun1 hmb (show 0 < 384 by decide) (by decide) (constAt_rd he.s16.1)
    · exact apart_stk_rd he hr1 (by decide) fun i hi ↦ (constAt_rd he.one i hi).1
    · exact apart_stk_rd he hr1 (by decide) fun i hi ↦ (constAt_rd he.s32.1 i hi).1
    · exact apart_stk_rd he hr1 (by decide) fun i hi ↦ (constAt_rd he.s16.1 i hi).1
  have hg : ∀ d2, gC [] [] [] env d2 = g := fun _ ↦ funext fun _ ↦ rfl
  have hfd' : Spec (Kraken.label! fillDblSym) (FillDblPre r)
      (fun m m' ↦ FillDblPost r m m' ∧ m'.df = m.df) := fun m hm ↦
    ((hfd r m hm).dfKept hdk).mono fun _ h ↦ ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  refine (At2.call hA hm hpc hfd' hpre rfl (σ := []) (res := []) (resM := []) (p := 8)
    (lim := lim0) (clim := [cstk]) (cp := []) (Rc := RcOf c env) e207 fun st2 hq ↦ ?_).mono
    fun st2 h ↦ .inr ⟨_, h⟩
  obtain ⟨⟨hvals, hsame, hsv⟩, hdf2⟩ := hq
  rw [hrdx, hrl] at hvals hsame
  -- what changed: the table and the callee's stack
  have hW : ∀ p, (InRange (g 47) (24 * 2 ^ 4) p ∨ InRange (rspOf st1.data - BitVec.ofNat 64 152) 152 p) →
      scratchRet c.m0 c.n p ∨ ∃ b ∈ bl, InRange b.1 b.2 p := fun p hp ↦ by
    rcases hp with hp | hp
    · exact .inr ⟨_, hmb, hp⟩
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      exact .inl (stk152 he hr1 (by omega))
  have hk12 : Kept st1.data.dmem st2.data.dmem := hsv.2
  have hstk : ∀ p, InRange (rspOf st1.data - BitVec.ofNat 64 152) 152 p → scratch st1.data c.S p :=
    fun p hp ↦ by
      obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
      have h152 : 152 ≤ c.S := by
        have := he.eqStack; have := he.hSc
        unfold Mle.FillTab.stackFor SlotWeights.frameBytes at *; omega
      have hd : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 2000 := by
        rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
          BitVec.toNat_ofNat]
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega),
        toNat_add_ofNat _ _ (by rw [NativeRustcX64.Sym.toNat_sub_of_le _ _
          (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega),
        NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
        BitVec.toNat_ofNat]
      omega
  -- the run's blocks but the table, the values: apart from the table and off the stack
  have hoff : ∀ p, (InRange (g 47) (24 * 2 ^ 4) p ∨
      InRange (rspOf st1.data - BitVec.ofNat 64 152) 152 p) →
      (∀ b ∈ segBl c g, ¬InRange b.1 b.2 p) ∧ ¬ValByte (vs170 c g) p := fun p hp ↦ by
    rcases hp with hp | hp
    · refine ⟨fun b hb hin ↦ hrun1.headApart hV1.pk.disj (List.mem_append_right _
        (List.mem_cons_of_mem _ hb)) hp hin, fun hv ↦ ?_⟩
      rcases vs170_bytes he hv with h' | h'
      · exact hrun1.headApart hV1.pk.disj (List.mem_append_right _ List.mem_cons_self) hp h'
      · have hw0 : c.output.weights.length ≠ 0 := by rw [hP.w1600]; decide
        have : (g 43, 24 * c.output.weights.length) ∈ clBl c g := by
          unfold clBl wBl; simp [hw0]
        exact hrun1.headApart hV1.pk.disj this hp h'
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      have hs := stk152 he hr1 (i := j) (by omega)
      refine ⟨fun b hb hin ↦ hrun1.stackByte he hs b (hsg b hb) hin, fun hv ↦ ?_⟩
      obtain ⟨b, hb, hin⟩ := hV1.inBl _ hv
      exact hrun1.stackByte he hs b hb hin
  have hV2 := hV1.writeB he hk12 hsame hW hoff hdf2
  obtain ⟨lines2, σ2, hrun2⟩ := hV2.pk.run
  refine ⟨callEff_rt he hA rfl hk01 hrun1 hr1
      (List.mem_singleton_self _) (Wx := InRange (g 47) (24 * 2 ^ 4))
      (fun p hp ↦ .inr (.inl ⟨_, hmb, hp⟩)) (fun p hp ↦ .inl (regByte he hA ⟨rfl, rfl⟩ hp)) hk12
      (hsame.mono fun p hp ↦ hp.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl (hstk p h)))
      hsv.1 _ _,
    fun q hq ↦ (by cases hq), ?_, fun q hq ↦ (by cases hq),
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) e207_cov
      (H' := NoH (gC [] [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h),
    ?_⟩
  · rw [hg]
    exact fresh_mu hrun2 hmb fun r b n hr i hi ↦ regByte he hA ⟨rfl, rfl⟩ ⟨r, b, n, hr,
      inRange_of_lt _ hi⟩
  · simp only [c207, muCut, base, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c207.regions (gC [] [] [] env st2.data))[0]? = _
    rw [hg, Cut.regions_get]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  · rw [hg]
    have hmuL := muM_length he
    refine ⟨hG, hP.w1600, hP.al43, hne, hV2.pk, hV2.pos, fun v hv ↦ ?_, fun q hq ↦ ?_⟩
    · rcases List.mem_append.mp hv with hv | hv
      · exact hV2.vals v hv
      · rw [List.mem_singleton] at hv
        subst hv
        refine ⟨by have := hnwM; unfold NoWrap at this; simp only at this; rw [hmuL]; omega,
          fun i hi ↦ ?_⟩
        rw [hmuL] at hi
        have h1 := hvals i (by omega)
        have hx : (muM c)[i]'(by rw [hmuL]; exact hi) = ProverAsm.Mle.eqWeight r i := by
          have := ProverAsm.Mle.eqTable_getD r (i := i) (by rw [hrl]; omega)
          rw [← this]
          show (LeanVM.Prover.eqTable r).toList[i] = _
          have hsz : i < (LeanVM.Prover.eqTable r).size := by
            rw [ProverAsm.Mle.eqTable_size, hrl]; omega
          simp [Array.getD, hsz]
          exact Array.getElem_toList hsz
        simp only
        rw [hx, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact f192At_of_eAt h1
    · rcases valByte_append hq with hq | hq
      · exact hV2.inBl q hq
      · obtain ⟨v, hv, i, hi, rfl⟩ := hq
        rw [List.mem_singleton] at hv
        subst hv
        rw [hmuL] at hi
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact ⟨_, hmb, inRange_of_lt _ (by omega)⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
