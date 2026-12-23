module

public import ProverAsm.Bus.X64.Balance.Forms.StepM
public import ProverAsm.Bus.X64.Balance.Forms.StepS
public import ProverAsm.Bus.X64.Balance.Forms.Walk0
public import ProverAsm.Bus.X64.Balance.Forms.Walk1
public import ProverAsm.Bus.X64.Balance.Forms.Walk2
public import ProverAsm.Bus.X64.Balance.Stops
public import ProverAsm.Witness.X64.Tramp.Run.Kit

/-!
# `prove_balance`'s forms: from a side's `malloc` to its forms' block

The walk from `cM s` (`wM0` to `wM2`) tests `malloc`'s result: null, a panic block (`stop_leaf`); else the block's
cut. For side 0 the spans are new there too: the edge reaches `cB0n` (the block and the spans new, `fresh_cB0n`), then
the spans' widths, which `BalancePre` gives in every memory that keeps the inputs (`spans_pairs`), make it `cB 0`
(`At2.reshape`). For sides 1 and 2 only the block is new (`fresh_blk`). `step_cM` puts them together.
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Model.Bus.Balance (tableSpans)
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Commit.X64.Absorb (and_self_apply eq_apply)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **The spans in a memory that keeps the inputs**: `BalancePre`'s pairs. -/
theorem spans_pairs (h : BalancePre rt S σ0 T pool wp cell sc a m0) {d : DataMem} (hk : InputsKept a m0 d) :
    PairsAt d (spansAt m0) tableSpans := by
  obtain ⟨-, -, -, -, -, -, -, -, hcl, -⟩ := h
  exact (hcl d hk).2.2.2.2.2.2.2.2.2.2.2

/-- **A frame byte is no input**: below the return address it is the entry's stack, above it the arguments'. -/
theorem input_not_frame (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {i : Nat}
    (hi : i < fsz + 72) : ¬a.inputs (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) := fun hin => by
  obtain ⟨hreg, -, -, -, hsc, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hin
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hp : (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - fsz + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  by_cases hlo : i < fsz + 8
  · refine hsc ?_
    unfold scratchRet
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0, hp]
    omega
  · refine hreg ⟨(off (rspOf m0) 8, 64), List.mem_append_left _ List.mem_cons_self, ?_⟩
    have ho : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
    show InRange (off (rspOf m0) 8) 64 _
    rw [inRange_iff (by rw [ho]; omega), ho, hp]
    omega

/-- **A byte of the result is no input.** -/
theorem input_not_res (h : BalancePre rt S σ0 T pool wp cell sc a m0) {i : Nat} (hi : i < 120) :
    ¬a.inputs (reg m0 .rdi + BitVec.ofNat 64 i) := fun hin => by
  obtain ⟨hreg, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hin
  refine hreg ⟨(reg m0 .rdi, 120), List.mem_append_right _ List.mem_cons_self, ?_⟩
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **A new block apart from an inherited region** (one of the frame's or the entry's). -/
theorem new_apart_old (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A B : Cut2}
    {g g' : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64} {σv : List (Nat × Sym)}
    (hv : GOk σv [] (A.env g d ret) g') {p : Nat} (hinh : inherits σv [] A.toCut B.toCut p = true)
    {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A entryRs g L) (hAlen : A.rs.length ≤ 8) {b : BitVec 64}
    {n : Nat} (hn : 0 < n) (hnew : ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i))
    {r2 : Nat} (hr2 : r2 < p) {b2 : BitVec 64} {n2 : Nat} (hn2 : 0 < n2) (hb2 : (B.regions g')[r2]? = some (b2, n2)) :
    Apart b n b2 n2 := by
  obtain ⟨r', nA, -, hA, hle⟩ := inherited hv hinh hr2 hb2
  have hr' : r' < 8 := by have := regions_lt hA; omega
  exact LayoutTables.apart_of_new hn hnew hn2 fun i hi => reg_entry h hS hreg hr' hA i (by omega)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {X : XFacts}

omit [Host] in
/-- `cB0n`'s regions: `c0`'s, the spans (ghost 29), the block (ghost 78). -/
theorem cB0n_regions (g : Nat → BitVec 64) : cB0n.regions g =
    [(g 17, fsz + 72), (g 5, 120), (g 18, 8), (g 19, 8), (g 20, 8), (g 21, 8), (g 22, 8), (g 29, 96),
      (g 78, 432)] := rfl

/-- **Side 0's block and the spans, new at `cB0n`.** -/
theorem fresh_cB0n (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cM 0) (PM rt S σ0 m0 a X 0) g st)
    (hreg : RegOk σ0 S m0 (cM 0) entryRs g []) {d' : MachineData} {σv : List (Nat × Sym)} {g' : Nat → BitVec 64}
    (hv : GOk σv [] ((cM 0).envAt k g st.data) g') (hinh : inherits σv [] (cM 0).toCut cB0n.toCut 7 = true)
    (h17 : g' 17 = g 17) (h5 : g' 5 = g 5) (h29 : g' 29 = spansAt m0) (hin : InputsKept a m0 d'.dmem)
    {σ : RtState} (hnb : NewBlk σ0 m0 σ d' (g' 78) 432) :
    Fresh2 m0 d' (Out σ0 S pool wp T sc a m0) cB0n g' 7 := by
  have hnew : ∀ i < 432, σ0.own (g' 78 + BitVec.ofNat 64 i) ∨ Unm m0 (g' 78 + BitVec.ofNat 64 i) :=
    fun i hi => (hnb.2.2 i hi).1
  have hsp : ∀ i < 96, a.inputs (spansAt m0 + BitVec.ofNat 64 i) := fun i hi => spans_inputs h hi
  have hspE : ∀ i < 96, (m0.dmem.get? (spansAt m0 + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (spansAt m0 + BitVec.ofNat 64 i) := fun i hi =>
    ⟨(input_facts h (hsp i hi)).2.2, (input_facts h (hsp i hi)).1⟩
  have hbl : Apart (g' 78) 432 (spansAt m0) 96 := LayoutTables.apart_of_new (by decide) hnew (by decide) hspE
  have h17' : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := base17 hA
  have h5' : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  intro r hr b n hb
  rw [cB0n_regions] at hb
  have hr9 : r < 9 := Classical.byContradiction fun hc => by
    rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
  obtain rfl | rfl : r = 7 ∨ r = 8 := by omega
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h29]
    refine ⟨fun i hi => by rw [hin _ (hsp i hi)]; exact (hspE i hi).1, spans_nowrap h,
      fun r2 b2 n2 hne hb2 hro => ?_, fun _ i hi => input_not_out h (hsp i hi), fun hb => absurd hb (by decide)⟩
    rw [cB0n_regions] at hb2
    have hr9 : r2 < 9 := Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by simp; omega)] at hb2; cases hb2
    interval_cases r2 <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2
    · rw [h17, h17']
      exact LayoutTables.apart_of_sep (Q := a.inputs) (by decide) (by decide) hsp
        fun i hi => input_not_frame h hS hi
    · rw [h5, h5']
      exact LayoutTables.apart_of_sep (Q := a.inputs) (by decide) (by decide) hsp fun i hi => input_not_res h hi
    all_goals first
      | exact absurd hro (by decide)
      | exact (Or.comm.mp hbl)
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨hnb.1, hnb.2.1, fun r2 b2 n2 hne hb2 _ => ?_, fun hb => absurd (by decide) hb,
      fun _ i hi => (hnew i hi).imp .inl Option.isNone_iff_eq_none.mp⟩
    have hb2' := hb2
    rw [cB0n_regions] at hb2'
    have hr9 : r2 < 9 := Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by simp; omega)] at hb2'; cases hb2'
    by_cases h7 : r2 = 7
    · subst h7
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2'
      obtain ⟨rfl, rfl⟩ := hb2'
      rw [h29]
      exact hbl
    · have hn2 : 0 < n2 := by
        interval_cases r2 <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb2' <;> omega
      exact new_apart_old h hS hv hinh hreg (by decide) (by decide) hnew (by omega) hn2 hb2

omit [Host] in
/-- An edge's check gives the leaf's writes and the inherited regions. -/
theorem edgeChk_parts {σv : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeChk σv A B p S lim = true) : writesWithin S lim = true ∧ inherits σv [] A.toCut B.toCut p = true := by
  simp only [edgeChk, edgeOk2, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.1.1.1.2⟩

omit [Host] in
/-- Side 0's block's words: the spans' widths, then `cB0n`'s. -/
theorem blkW00 : blkW 0 0 = spansW ++ (fBaseW ++ claimsW) := by
  simp [blkW, spW, doneW, blockW]

/-- **The spans' widths at a cut with the spans as region 7** (ghost 29 their address), the inputs kept. -/
theorem spans_words (h : BalancePre rt S σ0 T pool wp cell sc a m0) {A : Cut2} (h7 : A.rs[7]? = some (29, 96))
    {g : Nat → BitVec 64} (h29 : g 29 = spansAt m0) {d : MachineData} (hk : InputsKept a m0 d.dmem) {ret : BitVec 64} :
    ∀ w ∈ spansW, ∀ i < w.n, d.dmem.get? ((A.env g d ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (A.env g d ret)) i) := by
  intro w hw i hi
  simp only [spansW, List.mem_map, List.mem_range] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  have hb : (A.env g d ret).regions[7]? = some (g 29, 96) := by
    show (A.regions g)[7]? = _
    rw [Cut.regions_get, h7, Option.map_some]
  have hlen : tableSpans.length = 6 := by decide
  have hw2 : (tableSpans[t]'(by omega)).2 = wd t := by interval_cases t <;> rfl
  have hu := ((spans_pairs h hk).2 t (by omega)).2
  rw [hw2] at hu
  show d.dmem.get? ((A.env g d ret).base 7 + BitVec.ofNat 64 (16 * t + 8 + i)) = some (byteOf (BitVec.ofNat 64 (wd t)) i)
  rw [Env.base_eq hb, h29, show 16 * t + 8 + i = (16 * t + 8) + i from rfl, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact bytes_of_usizeAt hu i hi

/-- `malloc`'s result nonzero on the null test's fall-through. -/
theorem nz201 {env : Env} {c : SBool} {b : Bool} (hc : CondsOk env [(c, b)])
    (hcb : c.eval env = b → env.vars 201 ≠ 0) : env.vars 201 ≠ 0 := hcb hc.1

/-- **Side 0's block**: the null test's fall-through from `cM 0` (RAX nonzero) is at `cB 0` with `PB 0`. -/
theorem null_cB0 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cM 0) (PM rt S σ0 m0 a X 0) g st)
    (hm : Match ((cM 0).envAt k g st.data) wM0.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + 3474))
    (hnz : g 201 ≠ 0) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cB 0) (PB rt S σ0 m0 a X 0)
      (gOf [(78, .var 201)] ((cM 0).envAt k g st.data)) st' := by
  have hreg : ∀ L, RegOk σ0 S m0 (cM 0) entryRs g L := fun _ =>
    regOk_of h hA (ext := []) rfl rfl (fun _ hx => by cases hx) (no_blk (by decide))
  obtain ⟨hw, hinh⟩ := edgeChk_parts wM0_ok.2
  have hne : ∀ j, j ≠ 78 → gOf [(78, .var 201)] ((cM 0).envAt k g st.data) j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by rw [List.mem_singleton.mp hq] at he; exact hj he.symm) _
  have h29 : g 29 = spansAt m0 := args_ofNat h hA.p.2.1 (k := 6) (by decide)
  have hB := null_step (s := 0) (B := cB0n) h hS hA hreg hm hpc hnz wM0_ok.2
    (fun σ hnb hin => fresh_cB0n h hS hA (hreg []) (fun _ _ => rfl) hinh (hne 17 (by decide)) (hne 5 (by decide))
      ((hne 29 (by decide)).trans h29) hin hnb)
    (spA_ok rfl) rfl
  obtain ⟨_, _, _, _, _, hs, _⟩ := hB.p
  refine hB.reshape (ws := (cB 0).words) (al := spA) (fun w hw i hi => ?_) (spA_ok rfl) hB.p
  rw [show (cB 0).words = blkW 0 0 from rfl, blkW00, List.mem_append] at hw
  rcases hw with hw | hw
  · exact spans_words h rfl ((hne 29 (by decide)).trans h29) hs.2.2.2.2 w hw i hi
  · exact hB.m.known w hw i hi

/-- **Side 0's null test**: from `cM 0`, a panic's stop or `cB 0` with `PB 0`. -/
theorem step_cM0 (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cM 0) (PM rt S σ0 m0 a X 0) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cB 0) (PB rt S σ0 m0 a X 0) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wM0 ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wM0_ok.1) (by decide) hpc).mono
      fun _ h => .inl h,
     fun _ ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨_, null_cB0 h hS hA hm hpc (nz201 hc fun h1 h0 => by
      simp [SBool.eval, Sym.eval, and_self_apply, eq_apply, Cut.envAt, Cut.env, Env.ofMachine] at h1
      exact h1 (by rw [show g 201 = 0 from h0]; rfl))⟩), trivial⟩

/-- **Side `s`'s block** (`s` 1 or 2): the null test's fall-through from `cM s` (RAX nonzero, the leaf `Sy` checked
by `hok`) is at `cB s` with `PB s`. -/
theorem null_cBs (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} (hs1 : s = 1 ∨ s = 2)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cM s) (PM rt S σ0 m0 a X s) g st) {Sy : SState}
    (hm : Match ((cM s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cB s).i))
    (hnz : g 201 ≠ 0) (hok : edgeChk [(78 + s, .var 201)] (cM s) (cB s) 8 Sy [] = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cB s) (PB rt S σ0 m0 a X s)
      (gOf [(78 + s, .var 201)] ((cM s).envAt k g st.data)) st' := by
  have hrs : (cM s).rs = c0.rs ++ [(29, 96)] := by rcases hs1 with rfl | rfl <;> rfl
  have h29 : g 29 = spansAt m0 := args_ofNat h hA.p.2.1 (k := 6) (by decide)
  have hreg : ∀ L, RegOk σ0 S m0 (cM s) entryRs g L := fun _ =>
    regOk_of h hA hrs rfl (fun x hx => ⟨by simpa using hx.symm, h29⟩)
      (no_blk (by rw [hrs]; decide))
  obtain ⟨-, hinh⟩ := edgeChk_parts hok
  have hg : gOf [(78 + s, .var 201)] ((cM s).envAt k g st.data) (78 + s) = g 201 := by
    simp only [gOf, sv, List.lookup, beq_self_eq_true, Option.getD_some]
    rfl
  have h7 : (cB s).rs[7]? = some (29, 96) := by rcases hs1 with rfl | rfl <;> rfl
  have hb : ((cB s).regions (gOf [(78 + s, .var 201)] ((cM s).envAt k g st.data)))[8]? =
      some (gOf [(78 + s, .var 201)] ((cM s).envAt k g st.data) (78 + s), 432) := by
    rcases hs1 with rfl | rfl <;> rfl
  rw [hg] at hb
  exact null_step h hS hA hreg hm hpc hnz hok
    (fun _ hnb _ => fresh_blk h hS (fun _ _ => rfl) hinh (hreg []) (by rw [hrs]; decide)
      (by rcases hs1 with rfl | rfl <;> rfl) (by rcases hs1 with rfl | rfl <;> decide)
      (by rcases hs1 with rfl | rfl <;> decide) (by decide) hb hnb.1 hnb.2.1 fun i hi => (hnb.2.2 i hi).1)
    (spA_ok h7) rfl

/-- The null test's fall-through: RAX (ghost 201) nonzero. -/
theorem nz_test {env : Env}
    (hc : CondsOk env [(SBool.cmp .eq .W64 (.bin .and .W64 (.var 201) (.var 201)) (.lit 0), false)]) :
    env.vars 201 ≠ 0 := fun h0 => by
  have h1 := hc.1
  simp only [SBool.eval, Sym.eval, and_self_apply, eq_apply, h0] at h1
  exact absurd h1 (by decide)

/-- **Side 1's null test**: from `cM 1`, a panic's stop or `cB 1` with `PB 1`. -/
theorem step_cM1 (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cM 1) (PM rt S σ0 m0 a X 1) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cB 1) (PB rt S σ0 m0 a X 1) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wM1 ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wM1_ok.1) (by decide) hpc).mono
      fun _ h => .inl h,
     fun _ ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨_, null_cBs h hS (.inl rfl) hA hm hpc (nz_test hc) wM1_ok.2⟩), trivial⟩

/-- **Side 2's null test**: from `cM 2`, a panic's stop or `cB 2` with `PB 2`. -/
theorem step_cM2 (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cM 2) (PM rt S σ0 m0 a X 2) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cB 2) (PB rt S σ0 m0 a X 2) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wM2 ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wM2_ok.1) (by decide) hpc).mono
      fun _ h => .inl h,
     fun _ ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨_, null_cBs h hS (.inr rfl) hA hm hpc (nz_test hc) wM2_ok.2⟩), trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Forms
