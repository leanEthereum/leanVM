module

public import ProverAsm.Layout.X64.Build.S4Keep

/-!
# The tables' loop (S4): the frees before it

From `c4` S4 clears `IN_TASK` and frees the padding block (to `cF1`), then the `Blocks`' buffer (to `cF2`), then
lays out the tables' pairs (to the loop's head at table `0`, `cH 0`).

- `leafS4_cases`: what a leaf `leafS4Ok` accepts;
- `taken_off3`, `fresh_off3`: a byte of S3's regions is none of a block the fragment frees, of the
  start's (`a.taken`) or handed out along it;
- `c4_step`: the padding block freed (`RunOk.free`) or none, at `cF1` with `P3`;
- `cF1_step`: the `Blocks`' buffer freed (`FreesTo` from `R` to `R₂`) or none, at `cF2` with `P3` over `R₂`, the
  buffer outer memory from there on (`OutF`);
- `cF2_step`: at the loop's head.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (RtK FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## The leaves -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- **A leaf `leafS4Ok` accepts**: a stop call, an edge to a cut of S4, `c5`, or a call that returns to its cut's
`ret`: a `free` (the padding block's from `c4`, the `Blocks`' buffer's from `cF1`, its conditions) or one of a
table's. -/
theorem leafS4_cases {k : Nat} {A : Cut2} {lf : Leaf} (h : leafS4Ok k A lf = true) :
    (∃ j, lf.stop = .at j ∧ j ∈ stopSites ∧ lf.S.reg .rsp = some (.ptr 0 8)) ∨
    (lf.stop = .at 2022 ∧ A.i = 2009 ∧ edgeS4 [] A cF1 lf.S = true) ∨
    (lf.stop = .at 2027 ∧ A.i = 2022 ∧ edgeS4 [] A cF2 lf.S = true) ∨
    (lf.stop = .at 2060 ∧ A.i = 2027 ∧ edgeS4 [(221, wordOf8 lf.S 0 296)] A (cH 0) lf.S = true ∧
      wordOf8 lf.S 0 296 = .load 18 8 8) ∨
    (lf.stop = .at 2060 ∧ k < 5 ∧ (A.i = 2113 ∨ A.i = 2125) ∧ edgeS4 [] A (cH (k + 1)) lf.S = true) ∨
    (lf.stop = .at 2158 ∧ k = 5 ∧ (A.i = 2113 ∨ A.i = 2125) ∧ edgeS4 (σ5 lf.S) A c5 lf.S = true) ∨
    ∃ l r, lf.stop = .call l r ∧ r = A.ret ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧
      ((l = "free" ∧ r = 2022 ∧ lf.S.reg .rdi = some (.var 211) ∧ (padCond, false) ∈ lf.conds ∧
          callS4 [] [] A cF1 lf.S [] = true) ∨
        (l = "free" ∧ r = 2027 ∧ lf.S.reg .rdi = some (.var 28) ∧ (blocksCond, false) ∈ lf.conds ∧
          callS4 [] [] A cF2 lf.S [] = true) ∨
        r = 2125 ∨ r = 2068 ∨ r = 2076 ∨ r = 2113) := by
  rcases lf with ⟨cs, S', stop⟩
  unfold leafS4Ok at h
  cases stop with
  | «at» j =>
    dsimp only at h ⊢
    split at h
    next h1 => exact .inl ⟨j, rfl, by simpa using h1, by simpa using h⟩
    split at h
    next h2 =>
      obtain rfl : j = 2022 := by simpa using h2
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .inr (.inl ⟨rfl, h.1, h.2⟩)
    split at h
    next h3 =>
      obtain rfl : j = 2027 := by simpa using h3
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .inr (.inr (.inl ⟨rfl, h.1, h.2⟩))
    split at h
    next h4 =>
      obtain rfl : j = 2060 := by simpa using h4
      split at h
      next h5 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact .inr (.inr (.inr (.inl ⟨rfl, by simpa using h5, h.1, h.2⟩)))
      next h5 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.1, h.1.2, h.2⟩))))
    split at h
    next h6 =>
      obtain rfl : j = 2158 := by simpa using h6
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.1.1, h.1.1.2, h.1.2⟩)))))
    cases h
  | call l r =>
    dsimp only at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hrsp, hr⟩, h⟩ := h
    refine .inr (.inr (.inr (.inr (.inr (.inr ⟨l, r, rfl, hr, hrsp, ?_⟩)))))
    split at h
    next h1 =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h1 h
      exact .inl ⟨h1.1, h1.2, h.1.1, h.1.2, h.2⟩
    split at h
    next h1 =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h1 h
      exact .inr (.inl ⟨h1.1, h1.2, h.1.1, h.1.2, h.2⟩)
    split at h
    next h1 =>
      exact .inr (.inr (.inl h1.2))
    split at h
    next h1 =>
      exact .inr (.inr (.inr (.inl h1.2)))
    split at h
    next h1 =>
      exact .inr (.inr (.inr (.inr (.inl h1.2))))
    split at h
    next h1 =>
      exact .inr (.inr (.inr (.inr (.inr h1.2))))
    cases h
  | _ => cases h

omit [Kraken.Labels] in
/-- **An edge to `c5`** `leafS4Ok` accepts holds the first four windows (`win5Ok`). -/
theorem leafS4_win5 {k : Nat} {A : Cut2} {lf : Leaf} (h : leafS4Ok k A lf = true) (hs : lf.stop = .at 2158) :
    win5Ok lf = true := by
  rcases lf with ⟨cs, S', stop⟩
  dsimp only at hs
  subst hs
  unfold leafS4Ok at h
  simp only [show stopSites.contains 2158 = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    show (2158 == 2022) = false from rfl, show (2158 == 2027) = false from rfl,
    show (2158 == 2060) = false from rfl, Bool.and_eq_true] at h
  exact h.2

omit [Kraken.Labels] in
/-- A call leaf `leafS4Ok` accepts returns to its cut's `ret`. -/
theorem leafS4_ret [Host] {k k' : Nat} {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {lf : Leaf}
    (h : leafS4Ok k' A lf = true) : lf.stop.RetOk (A.envAt k g d) k := by
  rcases leafS4_cases h with ⟨j, hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ |
    ⟨l, r, hs, hr, -⟩ <;> rw [hs]
  all_goals try trivial
  show (Host.addrOf (k + A.ret)).toBitVec = _
  rw [hr]


omit [Kraken.Labels] in
/-- **A walk of S4** from a cut of table `k'`. -/
theorem walkS4 [Host] {k k' : Nat} (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 8 Out H A P g st)
    (hwk : leavesOk (run code jt cuts4 A.i A.S) (leafS4Ok k' A) = true) {Q : MachineState → Prop}
    (cont : ∀ lf, leafS4Ok k' A lf = true → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st :=
  At2.walkOk hp hA hwk (fun _ hl => leafS4_ret hl) cont
end

/-! ## A block the fragment frees, apart from S3's regions -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- The facts `rsD_start` and `rs3_start` give of a byte: none of the start's runtime's, data memory at the start,
in no block of `a.taken` and no scratch's line. -/
abbrev StartByte (σs : RtState) (T : Nat) (sc : Scratches) (a : BuildArgs) (m0 : MachineData) (q : BitVec 64) : Prop :=
  ¬ σs.own q ∧ (m0.dmem.get? q).isSome ∧ (∀ x ∈ a.taken, ¬ InRange x.1 x.2 q) ∧ ∀ x ∈ sc.blocks T, ¬ InRange x.1 x.2 q

/-- A byte of a table of `buildRod` is a `StartByte`. -/
theorem rod_start (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {t : BitVec 64 × Nat} (ht : t ∈ buildRod) (hmap : Mapped m0.dmem t.1 t.2) {i : Nat} (hi : i < t.2) :
    StartByte σs T sc a m0 (t.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, hby⟩ := lab_rod h hS8 (List.mem_append_right _ ht) hmap
  exact ⟨(hby i hi).1, hmap i hi, fun x hx hxq =>
    taken_rod h hx (List.mem_append_right _ ht) hxq (inR _ hi), fun x hx hxq =>
    h.scratchPre _ ⟨x, line_reg hx, hxq⟩ ⟨_, List.mem_append_right _ (List.mem_append_right _ ht), inR _ hi⟩⟩

/-- **A byte of the dispatch's regions** (`rsD`, below `rD`): one of S1's, the pool's or `.LCPI325_0`'s, a
`StartByte`. -/
theorem rsD_start (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) {rest : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") {r : Nat} (hr : r < rD) {b : BitVec 64} {n : Nat}
    (hrb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    StartByte σs T sc a m0 (b + BitVec.ofNat 64 i) := by
  have hrb' := hrb
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
  rcases (show r < 19 ∨ r = 19 ∨ r = 20 by have : rs1.length = 19 := rfl; unfold rD rLcpi0 rPool at hr; omega) with
    hr19 | rfl | rfl
  · have hreg := s1_regionOf hA (rest := [(83, 640), (87, 16)] ++ rest)
      (by rw [hAr, rsD, List.append_assoc]) hAl hg hr19 hrb hi
    obtain ⟨ho, hsome, -⟩ := b_off h hS8 hreg
    exact ⟨ho, hsome, fun x hx hxq => taken_s1 h hS8 hx hreg hxq, fun x hx hxq => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact line_notB h (List.mem_range.mp hj) hxq hreg⟩
  · rw [show (rsD ++ rest)[19]? = some (83, 640) from rfl, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    rw [h83]
    have hp : PoolMem pool wp T m0.dmem (pool + BitVec.ofNat 64 i) := .inl (inR _ hi)
    obtain ⟨-, hown, -, hsc⟩ := h.frame.sharedApart.2.2.2 _ (.inl hp)
    obtain ⟨-, hpool, -, -⟩ := h.2.2.2.2.1
    exact ⟨hown, hpool.pool.2.2.1 i hi, fun x hx hxq => taken_shared h hx (.inl hp) hxq,
      fun x hx hxq => hsc ⟨x, List.mem_append_left _ (line_reg hx), hxq⟩⟩
  · rw [show (rsD ++ rest)[20]? = some (87, 16) from rfl, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    rw [h87]
    exact rod_start h hS8 lcpi0_rod (lcpi0_ok (σ := σs) h hS8).2.1 hi

/-- **A byte of S3's regions but S2's blocks** (21, 22, 24): one of S1's, the pool's or a table's, a
`StartByte`. -/
theorem rs3_start (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") (h165 : g 165 = addrOf ".LCPI325_1")
    {r : Nat} (hr : r ≠ 21 ∧ r ≠ 22 ∧ r ≠ 24) {b : BitVec 64} {n : Nat}
    (hrb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    StartByte σs T sc a m0 (b + BitVec.ofNat 64 i) := by
  have hrb' := hrb
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
  rcases (show r < rD ∨ r = 23 ∨ 25 ≤ r by unfold rD rLcpi0 rPool; have : rs1.length = 19 := rfl; omega) with
    hrD | rfl | hr25
  · exact rsD_start h hS8 hA (rest := [(98, 864), (99, 648), (165, 16), (173, 16 * nCols)]) (by rw [hAr]; rfl) hAl hg
      h83 h87 hrD hrb hi
  · rw [rs3_23, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    rw [h165]
    exact rod_start h hS8 lcpi1_rod (lcpi1_ok h hS8).2.1 hi
  · rw [List.getElem?_eq_none (by rw [rs3_len]; omega)] at hrb'
    cases hrb'

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A block handed out along the fragment** holds no byte of S3's regions, when its size is none of S2's
blocks'. -/
theorem fresh_off3 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") (h165 : g 165 = addrOf ".LCPI325_1")
    {σ : RtState} {d : MachineData} (hla : LiveApart σ d.dmem) (hb3 : Blocks3 σs T sc m0 g σ d)
    {tk : List (BitVec 64 × Nat)} (htk : ∀ x ∈ tk, x ∈ a.taken)
    {b : BitVec 64 × Nat} (hf : FreshB σs T sc tk σ m0 b d) (hn : b.2 ≠ 864 ∧ b.2 ≠ 648 ∧ b.2 ≠ 16 * nCols)
    {r : Nat} {bb : BitVec 64} {n : Nat} (hrb : (A.envAt k g st.data).regions[r]? = some (bb, n)) {i : Nat}
    (hi : i < n) : ¬ InRange b.1 b.2 (bb + BitVec.ofNat 64 i) := by
  intro hq
  by_cases hr : r ≠ 21 ∧ r ≠ 22 ∧ r ≠ 24
  · obtain ⟨ho, hs, htak, hl⟩ := rs3_start h hS8 hA hAr hAl hg h83 h87 h165 hr hrb hi
    obtain ⟨j, hj, he⟩ := inRange_eq hq
    rw [he] at ho hs hl htak
    rcases hf.1.2.2.2.2 j hj with hown | hu | ⟨x, hx, hin⟩
    · exact ho hown
    · unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hs
      cases hs
    · rcases List.mem_append.mp hx with hx | hx
      · exact hl x hx hin
      · exact htak x (htk x hx) hin
  · have hrb' := hrb
    rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
    rcases (show r = 21 ∨ r = 22 ∨ r = 24 by omega) with rfl | rfl | rfl
    · rw [rs3_21, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      obtain ⟨rfl, rfl⟩ := hrb'
      exact live_apart hla hf.1.1 hb3.1.1.1 (fun he => hn.1 (congrArg Prod.snd he)) hq (inR _ hi)
    · rw [rs3_22, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      obtain ⟨rfl, rfl⟩ := hrb'
      exact live_apart hla hf.1.1 hb3.2.1.1.1 (fun he => hn.2.1 (congrArg Prod.snd he)) hq (inR _ hi)
    · rw [rs3_24, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      obtain ⟨rfl, rfl⟩ := hrb'
      exact live_apart hla hf.1.1 hb3.2.2.1.1.1 (fun he => hn.2.2 (congrArg Prod.snd he)) hq (inR _ hi)

/-- **A block of `a.taken`** holds no byte of S3's regions: S2's blocks were the start runtime's or unmapped. -/
theorem taken_off3 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") (h165 : g 165 = addrOf ".LCPI325_1")
    {σ : RtState} {d : MachineData} (hb3 : Blocks3 σs T sc m0 g σ d) {b : BitVec 64 × Nat} (hb : b ∈ a.taken)
    {r : Nat} {bb : BitVec 64} {n : Nat} (hrb : (A.envAt k g st.data).regions[r]? = some (bb, n)) {i : Nat}
    (hi : i < n) : ¬ InRange b.1 b.2 (bb + BitVec.ofNat 64 i) := by
  intro hq
  by_cases hr : r ≠ 21 ∧ r ≠ 22 ∧ r ≠ 24
  · exact (rs3_start h hS8 hA hAr hAl hg h83 h87 h165 hr hrb hi).2.2.1 b hb hq
  · have hs : b ∈ σs.live := h.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_left _ hb)
    have hla0 : LiveApart σs m0.dmem := h.rtPre.2.2.1
    have fresh : ∀ {y : BitVec 64 × Nat}, FreshB σs T sc [] σ m0 y d → bb = y.1 → n = y.2 → False := by
      rintro y hy rfl rfl
      obtain ⟨j, hj, he⟩ := inRange_eq hq
      rcases hy.1.2.2.2.2 i hi with ho | hu | ⟨x, hx, hin⟩
      · rw [he] at ho
        exact hla0.1 b hs j hj ho
      · rw [he] at hu
        unfold Unm at hu
        have := (hla0.2.2 b hs).1 j hj
        rw [Option.isNone_iff_eq_none.mp hu] at this
        cases this
      · rw [List.append_nil] at hx
        exact h.scratchPre _ ⟨x, line_reg hx, hin⟩
          ⟨b, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)), hq⟩
    have hrb' := hrb
    rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
    rcases (show r = 21 ∨ r = 22 ∨ r = 24 by omega) with rfl | rfl | rfl
    · rw [rs3_21, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      exact fresh hb3.1 hrb'.1.symm hrb'.2.symm
    · rw [rs3_22, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      exact fresh hb3.2.1 hrb'.1.symm hrb'.2.symm
    · rw [rs3_24, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      exact fresh hb3.2.2.1 hrb'.1.symm hrb'.2.symm

end

/-! ## The padding block's `free` -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop} {M : Model4}

/-- **The facts at S4's start** (`c4`): D3's (`PD3`), S4's buffers before the tables' fills (`B4`), and the padding
block, if any, none of the buffers. -/
abbrev PD4 (R : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64) (k : Nat)
    (tb : BitVec 64) (m0 : MachineData) (M : Model4) : (Nat → BitVec 64) → MachineData → Prop :=
  P4X R (fun g σ d => PadD3 σs T sc m0 g σ d ∧
    (g 206 = BitVec.allOnes 64 ∨ (g 207, 8 * (g 206).toNat) ∉ M.ba.blocks M.b)) σs T sc pool wp k tb m0 M 0

/-- The facts at `cF1`, after the padding block's `free`: S3's, S4's buffers before the tables' fills. -/
abbrev PF1 (R : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64) (k : Nat)
    (tb : BitVec 64) (m0 : MachineData) (M : Model4) : (Nat → BitVec 64) → MachineData → Prop :=
  P4X R (fun _ _ _ => True) σs T sc pool wp k tb m0 M 0

/-- **The padding block's `free`** (`free(R13)` at 2016, back at 2022): its capacity neither `0` nor `-1`
(`padCond`), the block the padding's (`PadD3`); the runtime takes it back (`RunOk.free`), the other blocks stay
live. -/
theorem free4 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (hSf : Sf + 8 ≤ S)
    (hfree : FreeSpec rt Sf) (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c4
      (PD4 R σs T sc pool wp k tb m0 M) g st)
    {lf : Leaf} (hm : Match (c4.envAt k g st.data) lf.S st1.data) (hc : CondsOk (c4.envAt k g st.data) lf.conds)
    (hpc : Stop.Ok (c4.envAt k g st.data) k st1 (.call "free" 2022)) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    (hrdi : lf.S.reg .rdi = some (.var 211)) (hcond : (padCond, false) ∈ lf.conds)
    (hok4 : callS4 [] [] c4 cF1 lf.S [] = true) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
      (fun _ _ => False) cF1 (PF1 R σs T sc pool wp k tb m0 M) g' st2 ∧ Keep4 g st.data g' st2.data) ∨ AtStop st2)
      st1 := by
  have hok := callS4_lim3 hok4
  obtain ⟨hPR, h165⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, ⟨hr, hb3, ⟨hpad, hpo⟩, hB4⟩, hbuf⟩, h23⟩, h83, h86, hT, h87⟩ := id hPR
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel :=
    ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have hstk := h.rtPre.1
  have hrs0 : c4.rs[0]? = some (17, 2888 + 8) := rfl
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  obtain ⟨hr1, hb31, hkb1, -, hgp1⟩ := run3_walk h hS8 hRO hA rfl hg.2.2 hr hb3 hm (writes_of_callOk2 hok)
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs0 hm hrsp
  have hpre := hRO.pre hr1 hk0 hrsp1 hSf
  have hla : LiveApart σ st1.data.dmem := hpre.2.2.1
  -- the padding block: `padCond` false rules out none
  have hcnd : padCond.eval (c4.envAt k g st.data) = false := mem_of_allOf hc hcond
  rcases hpad with h206 | ⟨⟨⟨hf, hlt, hlen, hle, -, hpng⟩, hne⟩, h211⟩
  · have hv : (Sym.var 206).eval (c4.envAt k g st.data) = BitVec.allOnes 64 := h206
    simp only [padCond, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply] at hcnd
    rw [show (c4.envAt k g st.data).vars 206 = BitVec.allOnes 64 from hv] at hcnd
    exact absurd hcnd (by decide)
  have hpo' : (g 207, 8 * (g 206).toNat) ∉ M.ba.blocks M.b := hpo.resolve_left fun e => by
    rw [e, BitVec.toNat_allOnes] at hlt
    exact absurd hlt (by decide)
  set n := 8 * (g 206).toNat with hn
  have hf1 : FreshB σs T sc [] σ m0 (g 207, n) st1.data := hkb1 _ _ hf hf.1.1
  have hrdi1 : reg st1.data .rdi = g 207 := (hm.regs _ _ hrdi).trans h211
  have hcap : 25600 ≤ (g 206).toNat := by
    rw [← (show blockLanesWords 12 = 25600 from rfl), ← hlen]
    exact hle
  have hsz : n ≠ 864 ∧ n ≠ 648 ∧ n ≠ 16 * nCols := by
    have : 16 * nCols = 3360 := rfl
    omega
  have hPc : FreePre rt Sf σ n st1.data ∧ st1.data.df = false :=
    ⟨⟨hpre, .inr (hrdi1 ▸ ⟨hf1.1.1, hf1.1.2.2.1, hf1.1.2.2.2.1⟩)⟩, hm.df.trans hB.1⟩
  refine (At2.callS (Stp := AtStop) (B := cF1) (σ := []) (res := []) (resM := []) (p := rs3.length)
    (lim := lim3) (clim := []) (cp := [])
    (Rc := fun q => σ.own q ∨ scratch st1.data Sf q ∨ InRange (g 207) n q ∨ (st1.data.dmem.get? q).isNone)
    (H' := fun _ _ => False) (P' := fun g' d => PF1 R σs T sc pool wp k tb m0 M g' d ∧ Keep4 g st.data g' d) hA hm hpc
    (Qc := fun m m' => FreePost rt Sf σ n m m' ∧ m'.df = false)
    (fun m hm => (hfree σ n m hm).mono fun _ h => .inl h) hPc rfl hok fun st2 hq => ?_).mono
    fun _ h => h.imp (fun h => ⟨_, { h with p := h.p.1 }, h.p.2⟩) id
  obtain ⟨⟨σ', hpost⟩, hdf2⟩ := hq
  rcases hpost with ⟨h0, -⟩ | ⟨-, hpost, hlive⟩
  · exact absurd (hrdi1 ▸ h0) (hla.2.2 _ hf1.1.1).2.2.1
  rw [hrdi1] at hpost hlive
  set g'' := gC [] [] [] (c4.envAt k g st.data) st2.data with hg''
  have he : ∀ j < 200, g'' j = g j := fun j hj =>
    (gC_gok _ _ _ _ st2.data j (by simp [exOf])).trans (gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj)
  have h87'' : g'' 87 = addrOf ".LCPI325_0" := (he 87 (by omega)).trans h87
  have h165'' : g'' 165 = addrOf ".LCPI325_1" := (he 165 (by omega)).trans h165
  have hk12 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  have hkeep : ∀ x ∈ σ.live, x ≠ (g 207, n) → x ∈ σ'.live := fun x hx hne' => by
    rw [hlive]
    exact (List.mem_erase_of_ne hne').mpr hx
  refine ⟨CallEff.of_rtpost hpost hk0
      (fun _ ha => (hRO.own hr1 ha).imp_right fun h => h.resolve_right fun ⟨_, hm, _⟩ => List.not_mem_nil hm)
      (fun _ ha => .inl (outB_below h hS8 (Fragment.callee_scratch hstk hSf hrsp1 ha).1))
      (fun q hq => by
        obtain ⟨j, hj, rfl⟩ := inRange_eq hq
        rcases hf.1.2.2.2.2 j hj with ho | hu | hl
        · exact .inl (outB_own h hS8 ho)
        · exact .inr hu
        · exact .inl (line_outB h hl))
      (fun r b n hr i hi => hk _ (hA.wf.mapped r b n hr i hi)) (fun r b n hrb i hi hh => ?_),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl _),
    alias3 hA rfl rfl (B := cF1) rfl he h87'' h165'' st2.data,
    bounds3 h hA (B := cF1) rfl (he 17 (by omega)) h87'' st2.data, fun q hq => ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨ho, hbel⟩ := rs3_off h hS8 hRO hA rfl rfl hg h83 h87 h165 hr1 hla hb31 hrb hi
    rcases hh with hh | hh | hh
    · exact ho hh
    · exact hbel (Fragment.callee_scratch hstk hSf hrsp1 hh).1
    · exact fresh_off3 h hS8 hA rfl rfl hg h83 h87 h165 hla hb31 (fun _ h => absurd h List.not_mem_nil) hf1 hsz hrb hi
        hh
  · rcases hq with hq | hq
    · refine .inl (inLim_sub (regions3 rfl rfl he) (fun q hq => lim3_sub q ?_) hq)
      rw [List.append_nil] at hq
      exact List.mem_append_left _ hq
    · exact hq.elim
  · -- the facts after the call
    obtain ⟨hR', hkb⟩ := hRO.free hSf hr1 hk0 hrsp1 hf1 (by rw [hgp1]; exact hpng) hpost hlive
    have hk2 : Kept st.data.dmem st2.data.dmem := hk.trans hk12
    obtain ⟨hO, hI, hW, hng3⟩ := hb31
    have szne : ∀ {x : BitVec 64 × Nat}, x.2 ≠ n → x ≠ (g 207, n) := fun h e => h (congrArg Prod.snd e)
    have hB41 := Bufs4.walk h hS8 hA rfl hg.2.2 (fun _ h => absurd h List.not_mem_nil) (fun _ _ => rfl) hm (writes_callS4 hok4)
      hkb1 hB4 hb3.2.2.1
    have hB42 := hB41.free h hS8 hSf hrsp1 hW hla hf1.1.1 (fun x hx e => by
      subst e
      rcases hx with e | ⟨hx, -⟩
      · exact hsz.2.2 (congrArg Prod.snd e)
      · rw [(blocks_fillsTo _ _ _ _ 0).1] at hx
        exact hpo' hx) (fun _ => Ne.symm hne) hpost hlive hkb
      (gPow_call h hS8 hRO (fun _ h => absurd h List.not_mem_nil) hSf hr1 hrsp1 hpost
        fun q hq => .inr (.inl ⟨_, hf1, hq⟩))
    refine ⟨PR.move hPR (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm)
      ⟨hR', ?_, trivial, Bufs4.congr (fun j hj => he j (by omega)) hB42⟩
      (hbuf.imp id fun hb => hb.keep (hkeep _ hb.1 (Ne.symm hne)) hk2), h165''⟩
    · unfold Blocks3
      rw [he 98 (by omega), he 99 (by omega), he 173 (by omega)]
      rw [gPow_call h hS8 hRO (fun _ h => absurd h List.not_mem_nil) hSf hr1 hrsp1 hpost
        fun q hq => .inr (.inl ⟨_, hf1, hq⟩)]
      exact ⟨hkb _ _ hO (hkeep _ hO.1.1 (szne hsz.1.symm)), hkb _ _ hI (hkeep _ hI.1.1 (szne hsz.2.1.symm)),
        hkb _ _ hW (hkeep _ hW.1.1 (szne hsz.2.2.symm)), hng3⟩
  · -- what `X4` reads: the walk writes the frame and `IN_TASK`, the call's gift is the padding block
    refine (keep4_walk h hS8 hA hA.p rfl hm (writes_callS4 hok4) fun _ _ => rfl).trans
      ⟨fun j hj => (gC_gok _ _ _ _ st2.data j (by simp [exOf])).trans
        (gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj),
        z4_call h hSf (fun _ h => absurd h List.not_mem_nil) hrsp1 hla hb31.1 hb31.2.1
          (hbuf.imp id fun hb => hb.keep hb.1 hk) hpost.2.2.2.1
          (z4_apart hla (y := (g 207, n)) hf1.1.1 (fun _ e => hne e.symm)
            (fun e => hsz.1 (congrArg Prod.snd e).symm) (fun e => hsz.2.1 (congrArg Prod.snd e).symm))⟩

/-- **From S4's start** (`c4`): `IN_TASK` cleared, the padding block freed or none, to `cF1`. -/
theorem c4_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c4
      (PD4 R σs T sc pool wp k tb m0 M) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
      (fun _ _ => False) cF1 (PF1 R σs T sc pool wp k tb m0 M) g' st2 ∧ Keep4 g st.data g' st2.data) ∨ AtStop st2)
      st := by
  have h87 : g 87 = addrOf ".LCPI325_0" := hA.p.1.2.2.2.2
  have h165 : g 165 = addrOf ".LCPI325_1" := hA.p.2
  have hrs : c4.rs[0]? = some (17, 2896) := rfl
  refine walkS4 (A := c4) hp hA wk4_ok fun lf hl st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases leafS4_cases hl with ⟨j, hs, hj, hrsp⟩ | ⟨hs, -, hok⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ | ⟨-, -, hi, -⟩ |
    ⟨-, hk5, -⟩ | ⟨l, r, hs, hr, hrsp, hcall⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hA hrs hm hrsp hj hpc).mono fun _ h => .inr h
  · -- no padding block
    rw [hs] at hpc
    have he : ∀ j < 200, gOf [] (c4.envAt k g st.data) j = g j :=
      fun j hj => gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj
    exact .done _ (.inl ⟨_, edge3 hA rfl rfl rfl (B := cF1) rfl rfl rfl (fun _ h => absurd h List.not_mem_nil) hm hpc
      (edgeS4_lim3 hok) h87 h165 (bounds3 h hA (B := cF1) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _)
      (p4_walk h hS8 hRO hA rfl hm (writes_of_edgeOk2' hok) he fun _ _ => trivial),
      keep4_walk h hS8 hA hA.p rfl hm (writes_of_edgeOk2' hok) fun j hj =>
        gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj⟩)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hk5 (by decide)
  · have hr' : r = 2022 := hr
    rcases hcall with ⟨rfl, rfl, hrdi, hcond, hok⟩ | ⟨-, h2, -⟩ | h2 | h2 | h2 | h2
    · rw [hs] at hpc
      exact free4 h hS8 hSf hfree hRO hA hm hc hpc hrsp hrdi hcond hok
    all_goals omega

end

/-! ## The `Blocks`' buffer's `free` -/

section
variable [Kraken.Labels]

/-- The fragment's outer memory from the `Blocks`' `free` on: `OutB`'s, the buffer and `TABLES`, which the tables'
fills may build. -/
def OutF (S : Nat) (σs : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (it : BitVec 64)
    (m0 : MachineData) (a : BuildArgs) (q : BitVec 64) : Prop :=
  OutB S σs pool wp T sc it m0 q ∨ InRegions (tkB a) q ∨ InRange (addrOf gPowTablesLabel) 56 q

end

/-- **More outer memory**, none of the cut's regions. -/
theorem widen2 [Host] {k fsz : Nat} {m0 : MachineData} {Out Out' : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz Out H A P g st) (hO : ∀ q, Out q → Out' q)
    (hout : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∉ A.born → ∀ i < n, ¬ Out' (b + BitVec.ofNat 64 i)) :
    At2 k m0 fsz Out' H A P g st where
  pc := hA.pc
  fixed := hA.fixed
  wf := hA.wf
  m := hA.m
  kept := hA.kept
  frame := hA.frame.mono fun _ h => h.imp_right fun h => h.imp_right fun h => h.imp_left (hO _)
  outer := hout
  born r hr b n hb i hi := (hA.born r hr b n hb i hi).imp_left (hO _)
  p := hA.p

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R R₂ : RtState → MachineData → Prop}

/-- **The `Blocks`' capacity and buffer** (ghosts 27, 28), the start's words. -/
theorem start_blocks (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) :
    g 27 = BitVec.ofNat 64 a.blocksCap ∧ g 28 = a.blocksBuf := by
  obtain ⟨-, -, -, -, hσ, -⟩ := hB
  have hb : (c0.envAt k (startG it m0) m0).base 2 = proveBuildLoc.blocks m0 := by
    show ((c0.regions (startG it m0))[2]?.map (·.1)).getD 0 = _
    rw [c0_regions]
    rfl
  obtain ⟨-, -, ⟨⟨cap, -, hp, -⟩, -⟩, hcap, -⟩ := h.args
  refine ⟨?_, ?_⟩
  · rw [hσ 27 (by omega) (by omega), show sv σ0 27 = .load 2 0 8 from rfl]
    refine (NativeRustcProverX64.Transcript.load_word (w := a.blocksCap.toUInt64) ?_).trans rfl
    rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hcap.2
  · rw [hσ 28 (by omega) (by omega), show sv σ0 28 = .load 2 8 8 from rfl]
    refine (NativeRustcProverX64.Transcript.load_word (w := a.blocksBuf.toNat.toUInt64) ?_).trans ?_
    · rw [hb]
      exact hp.2
    · exact BitVec.eq_of_toNat_eq (by simp)

/-- **A block of `a.taken` is no scratch line's.** -/
theorem taken_noLine (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {b : BitVec 64 × Nat}
    (hb : b ∈ a.taken) (hpos : 0 < b.2) : b ∉ sc.blocks T := fun hl => by
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hl
  have h1 : InRegions (sc.regions T) (b.1 + BitVec.ofNat 64 0) :=
    ⟨lineBlock (sc.lines i), List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩,
      by rw [he]; exact inR _ hpos⟩
  exact h.scratchPre _ h1
    ⟨b, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)), inR _ hpos⟩

/-- The facts at `cF2`, after the `Blocks`' `free`, and at the tables' loop's cuts between two tables (`t` of them
filled): S3's, S4's buffers after the fills of tables `0` to `t - 1`. -/
abbrev PF2 (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64) (k : Nat)
    (tb : BitVec 64) (m0 : MachineData) (M : Model4) (t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  P4X R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M t

/-- **The outer memory widened by the `Blocks`' buffer** at a cut of S3's regions. -/
theorem widenF (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {A : Cut2}
    (hAr : A.rs = rs3) (hAl : A.labels = labs1) {X : (Nat → BitVec 64) → RtState → MachineData → Prop}
    {M : Model4} {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) A
      (P4X R X σs T sc pool wp k tb m0 M t) g st) :
    At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) A
      (P4X R X σs T sc pool wp k tb m0 M t) g st := by
  obtain ⟨⟨⟨hB, σ, ⟨-, hb3, -⟩, -⟩, -⟩, h83, -, -, h87⟩ := (show P4X R X σs T sc pool wp k tb m0 M t g st.data from hA.p).1
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel :=
    ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  refine widen2 hA (fun _ h => .inl h) fun r b n hrb hnb i hi ho => ?_
  rcases ho with ho | ⟨x, hx, hin⟩ | ho
  · exact hA.outer r b n hrb hnb i hi ho
  · exact taken_off3 h hS8 hA hAr hAl hg h83 h87 hA.p.2 hb3 (tkB_sub hx) hrb hi hin
  · exact tables_rs3 h hS8 hA hAr hAl hg h83 h87 hA.p.2 hb3 hrb hi ho

end

/-! ## The `Blocks`' buffer's `free` -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R R₂ : RtState → MachineData → Prop}

/-- **The `Blocks`' buffer's `free`** (`free(blocks.ptr)` at 2025, back at 2027): its capacity not `0`
(`blocksCond`); the runtime takes it back (`FreesTo`, from `R` to `R₂`). -/
theorem freeF1 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (hSf : Sf + 8 ≤ S)
    (hfree : FreeSpec rt Sf) (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    (hFT : FreesTo rt S σs T sc m0 (a.blocksBuf, 200 * a.blocksCap) R R₂) {M : Model4} {g : Nat → BitVec 64}
    {st st1 : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) cF1
      (PF1 R σs T sc pool wp k tb m0 M) g st)
    {lf : Leaf} (hm : Match (cF1.envAt k g st.data) lf.S st1.data) (hc : CondsOk (cF1.envAt k g st.data) lf.conds)
    (hpc : Stop.Ok (cF1.envAt k g st.data) k st1 (.call "free" 2027)) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    (hrdi : lf.S.reg .rdi = some (.var 28)) (hcond : (blocksCond, false) ∈ lf.conds)
    (hok4 : callS4 [] [] cF1 cF2 lf.S [] = true) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g',
      At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) cF2 (PF2 R₂ σs T sc pool wp k tb m0 M 0) g' st2 ∧ Keep4 g st.data g' st2.data) ∨
      AtStop st2) st1 := by
  have hok := callS4_lim3 hok4
  obtain ⟨hPR, h165⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, ⟨hr, hb3, -, hB4⟩, hbuf⟩, h23⟩, h83, h86, hT, h87⟩ := id hPR
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel :=
    ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have hstk := h.rtPre.1
  have hrs0 : cF1.rs[0]? = some (17, 2888 + 8) := rfl
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  obtain ⟨hr1, hb31, hkb1, -⟩ := run3_walk h hS8 hRO hA rfl hg.2.2 hr hb3 hm (writes_of_callOk2 hok)
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs0 hm hrsp
  have hpre := hRO.pre hr1 hk0 hrsp1 hSf
  have hla : LiveApart σ st1.data.dmem := hpre.2.2.1
  obtain ⟨h27, h28⟩ := start_blocks h hB
  -- the buffer: `blocksCond` false, a capacity not `0`
  have hcnd : blocksCond.eval (cF1.envAt k g st.data) = false := mem_of_allOf hc hcond
  have hcap : a.blocksCap ≠ 0 := fun h0 => by
    simp only [blocksCond, SBool.eval, Sym.eval, CmpOp.apply] at hcnd
    rw [show (cF1.envAt k g st.data).vars 27 = g 27 from rfl, h27, h0] at hcnd
    exact absurd hcnd (by decide)
  set b : BitVec 64 × Nat := (a.blocksBuf, 200 * a.blocksCap) with hbdef
  have hbt : b ∈ tkB a := by
    unfold tkB
    simp [hcap, hbdef]
  have hpos : 0 < b.2 := by
    show 0 < 200 * a.blocksCap
    omega
  have hbs : b ∈ σs.live := h.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_left _ (tkB_sub hbt))
  have hbl : b ∈ σ.live := hRO.live hr1 hbs (taken_noLine h (tkB_sub hbt) hpos) List.not_mem_nil
  have hrdi1 : reg st1.data .rdi = a.blocksBuf := (hm.regs _ _ hrdi).trans h28
  have hPc : FreePre rt Sf σ b.2 st1.data ∧ st1.data.df = false :=
    ⟨⟨hpre, .inr (hrdi1 ▸ ⟨hbl, (hla.2.2 _ hbl).1, (hla.2.2 _ hbl).2.1⟩)⟩, hm.df.trans hB.1⟩
  refine (At2.callS (Stp := AtStop) (B := cF2) (σ := []) (res := []) (resM := []) (p := rs3.length)
    (lim := lim3) (clim := []) (cp := [])
    (Rc := fun q => σ.own q ∨ scratch st1.data Sf q ∨ InRange b.1 b.2 q ∨ (st1.data.dmem.get? q).isNone)
    (H' := fun _ _ => False) (P' := fun g' d => PF2 R₂ σs T sc pool wp k tb m0 M 0 g' d ∧ Keep4 g st.data g' d) hA hm
    hpc (Qc := fun m m' => FreePost rt Sf σ b.2 m m' ∧ m'.df = false)
    (fun m hm => (hfree σ b.2 m hm).mono fun _ h => .inl h) hPc rfl hok fun st2 hq => ?_).mono
    fun _ h => h.imp (fun h => ⟨_, { h with p := h.p.1 }, h.p.2⟩) id
  obtain ⟨⟨σ', hpost⟩, hdf2⟩ := hq
  rcases hpost with ⟨h0, -⟩ | ⟨-, hpost, hlive⟩
  · exact absurd (hrdi1.symm.trans h0) (hla.2.2 _ hbl).2.2.1
  rw [hrdi1] at hpost hlive
  set g'' := gC [] [] [] (cF1.envAt k g st.data) st2.data with hg''
  have he : ∀ j < 200, g'' j = g j := fun j hj =>
    (gC_gok _ _ _ _ st2.data j (by simp [exOf])).trans (gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj)
  have h87'' : g'' 87 = addrOf ".LCPI325_0" := (he 87 (by omega)).trans h87
  have h165'' : g'' 165 = addrOf ".LCPI325_1" := (he 165 (by omega)).trans h165
  have hk12 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  have hkeep : ∀ x ∈ σ.live, x ≠ b → x ∈ σ'.live := fun x hx hne' => by
    rw [hlive]
    exact (List.mem_erase_of_ne hne').mpr hx
  have fne : ∀ {x : BitVec 64 × Nat}, (x ∈ σs.live → x ∈ sc.blocks T ++ []) → x ≠ b := by
    rintro x hx rfl
    exact taken_noLine h (tkB_sub hbt) hpos (List.append_nil (sc.blocks T) ▸ hx hbs)
  refine ⟨CallEff.of_rtpost hpost hk0
      (fun _ ha => (hRO.own hr1 ha).imp (fun h => .inl h) fun h => h.resolve_right fun ⟨_, hm, _⟩ =>
        List.not_mem_nil hm)
      (fun _ ha => .inl (.inl (outB_below h hS8 (Fragment.callee_scratch hstk hSf hrsp1 ha).1)))
      (fun _ hq => .inl (.inr (.inl ⟨b, hbt, hq⟩)))
      (fun r b n hr i hi => hk _ (hA.wf.mapped r b n hr i hi)) (fun r b' n hrb i hi hh => ?_),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl _),
    alias3 hA rfl rfl (B := cF2) rfl he h87'' h165'' st2.data,
    bounds3 h hA (B := cF2) rfl (he 17 (by omega)) h87'' st2.data, fun q hq => ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨ho, hbel⟩ := rs3_off h hS8 hRO hA rfl rfl hg h83 h87 h165 hr1 hla hb31 hrb hi
    rcases hh with hh | hh | hh
    · exact ho hh
    · exact hbel (Fragment.callee_scratch hstk hSf hrsp1 hh).1
    · exact taken_off3 h hS8 hA rfl rfl hg h83 h87 h165 hb31 (tkB_sub hbt) hrb hi hh
  · rcases hq with hq | hq
    · refine .inl (inLim_sub (regions3 rfl rfl he) (fun q hq => lim3_sub q ?_) hq)
      rw [List.append_nil] at hq
      exact List.mem_append_left _ hq
    · exact hq.elim
  · obtain ⟨hR', hkb⟩ := hFT hSf hr1 hk0 hrsp1 hbl hpost hlive
    have hk2 : Kept st.data.dmem st2.data.dmem := hk.trans hk12
    obtain ⟨hO, hI, hW, hng3⟩ := hb31
    have hB41 := Bufs4.walk h hS8 hA rfl hg.2.2 (fun _ h => absurd h List.not_mem_nil) (fun _ _ => rfl) hm (writes_callS4 hok4)
      hkb1 hB4 hb3.2.2.1
    have hB42 := hB41.free h hS8 hSf hrsp1 hW hla hbl (fun x hx => fne (hB41.fresh hW hx).1.2.1)
      (fun h0 => fne (Or.resolve_left hB41.2.2.2.2.2.2 h0).1.1.2.1) hpost hlive hkb
      (gPow_call h hS8 hRO (fun _ h => absurd h List.not_mem_nil) hSf hr1 hrsp1 hpost
        fun q hq => .inr (.inr ⟨_, tkB_sub hbt, hq⟩))
    refine ⟨PR.move hPR (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm)
      ⟨hR', ?_, trivial, Bufs4.congr (fun j hj => he j (by omega)) hB42⟩
      (hbuf.imp id fun hb => hb.keep (hkeep _ hb.1 fun e => hb.2.1 (e ▸ hbs)) hk2), h165''⟩
    unfold Blocks3
    rw [he 98 (by omega), he 99 (by omega), he 173 (by omega)]
    rw [gPow_call h hS8 hRO (fun _ h => absurd h List.not_mem_nil) hSf hr1 hrsp1 hpost
      fun q hq => .inr (.inr ⟨_, tkB_sub hbt, hq⟩)]
    exact ⟨hkb _ _ hO (hkeep _ hO.1.1 (fne hO.1.2.1)), hkb _ _ hI (hkeep _ hI.1.1 (fne hI.1.2.1)),
      hkb _ _ hW (hkeep _ hW.1.1 (fne hW.1.2.1)), hng3⟩
  · -- what `X4` reads: the walk writes the frame and `IN_TASK`, the call's gift is the `Blocks`' buffer, one of the
    -- start's blocks, which `g_powers`' buffer is not
    refine (keep4_walk h hS8 hA hA.p rfl hm (writes_callS4 hok4) fun _ _ => rfl).trans
      ⟨fun j hj => (gC_gok _ _ _ _ st2.data j (by simp [exOf])).trans
        (gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj),
        z4_call h hSf (fun _ h => absurd h List.not_mem_nil) hrsp1 hla hb31.1 hb31.2.1
          (hbuf.imp id fun hb => hb.keep hb.1 hk) hpost.2.2.2.1
          (z4_apart hla (y := b) hbl (fun h0 e => ((hbuf.resolve_left h0).2.1 (e ▸ hbs)))
            (fne hb31.1.1.2.1) (fne hb31.2.1.1.2.1))⟩

/-- **From the padding block's `free`** (`cF1`): the `Blocks`' buffer freed or none, to `cF2`; the outer memory
widened by the buffer, the runtime along the fragment `R₂` from there. -/
theorem cF1_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    (hFT : FreesTo rt S σs T sc m0 (a.blocksBuf, 200 * a.blocksCap) R R₂) (hRR : ∀ σ d, R σ d → R₂ σ d)
    {M : Model4} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cF1
      (PF1 R σs T sc pool wp k tb m0 M) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g',
      At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) cF2 (PF2 R₂ σs T sc pool wp k tb m0 M 0) g' st2 ∧ Keep4 g st.data g' st2.data) ∨
      AtStop st2) st := by
  have hAF := widenF (a := a) h hS8 (A := cF1) rfl rfl hA
  have h87 : g 87 = addrOf ".LCPI325_0" := hA.p.1.2.2.2.2
  have h165 : g 165 = addrOf ".LCPI325_1" := hA.p.2
  have hrs : cF1.rs[0]? = some (17, 2896) := rfl
  refine walkS4 (A := cF1) hp hAF wkF1_ok fun lf hl st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases leafS4_cases hl with ⟨j, hs, hj, hrsp⟩ | ⟨-, hi, -⟩ | ⟨hs, -, hok⟩ | ⟨-, hi, -⟩ | ⟨-, -, hi, -⟩ |
    ⟨-, hk5, -⟩ | ⟨l, r, hs, hr, hrsp, hcall⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hAF hrs hm hrsp hj hpc).mono fun _ h => .inr h
  · exact absurd hi (by decide)
  · -- no buffer
    rw [hs] at hpc
    have he : ∀ j < 200, gOf [] (cF1.envAt k g st.data) j = g j :=
      fun j hj => gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj
    have hP := p4_walk h hS8 hRO hAF rfl hm (writes_of_edgeOk2' hok) he (X' := fun _ _ _ => True) fun _ _ => trivial
    exact .done _ (.inl ⟨_, edge3 hAF rfl rfl rfl (B := cF2) rfl rfl rfl (fun _ h => absurd h List.not_mem_nil) hm
      hpc (edgeS4_lim3 hok) h87 h165 (bounds3 h hAF (B := cF2) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _)
      ⟨PR.step hP.1 (fun _ _ => rfl) rfl (fun _ h => h) fun σ hr => ⟨hRR σ _ hr.1, hr.2⟩, hP.2⟩,
      keep4_walk h hS8 hAF hAF.p rfl hm (writes_of_edgeOk2' hok) fun j hj =>
        gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj⟩)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hk5 (by decide)
  · have hr' : r = 2027 := hr
    rcases hcall with ⟨-, h2, -⟩ | ⟨rfl, rfl, hrdi, hcond, hok⟩ | h2 | h2 | h2 | h2
    · omega
    · rw [hs] at hpc
      exact freeF1 h hS8 hSf hfree hRO hFT hAF hm hc hpc hrsp hrdi hcond hok
    all_goals omega

/-- **From the `Blocks`' `free`** (`cF2`): the tables' pairs laid out, to the loop's head at table `0`, ghost 221 the
program's word `8` (`8(%r14)`, region 18's). -/
theorem cF2_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂)
    {M : Model4} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) cF2
      (PF2 R₂ σs T sc pool wp k tb m0 M 0) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g',
      At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) (cH 0) (PF2 R₂ σs T sc pool wp k tb m0 M 0) g' st2 ∧ Keep4 g st.data g' st2.data ∧
      g' 221 = (cF2.envAt k g st.data).load 18 8 8) ∨
      AtStop st2) st := by
  have h87 : g 87 = addrOf ".LCPI325_0" := hA.p.1.2.2.2.2
  have h165 : g 165 = addrOf ".LCPI325_1" := hA.p.2
  have hrs : cF2.rs[0]? = some (17, 2896) := rfl
  refine walkS4 (A := cF2) hp hA wkF2_ok fun lf hl st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases leafS4_cases hl with ⟨j, hs, hj, hrsp⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ | ⟨hs, -, hok, h296⟩ | ⟨-, -, hi, -⟩ |
    ⟨-, hk5, -⟩ | ⟨l, r, hs, hr, hrsp, hcall⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hA hrs hm hrsp hj hpc).mono fun _ h => .inr h
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · rw [hs] at hpc
    have hσ : ∀ q ∈ [(221, wordOf8 lf.S 0 296)], 200 ≤ q.1 := by simp
    have he : ∀ j < 200, gOf [(221, wordOf8 lf.S 0 296)] (cF2.envAt k g st.data) j = g j :=
      fun j hj => gOf_low hσ _ hj
    exact .done _ (.inl ⟨_, edge3 hA rfl rfl rfl (B := cH 0) rfl rfl rfl hσ hm hpc (edgeS4_lim3 hok) h87 h165
      (bounds3 h hA (B := cH 0) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _)
      (p4_walk h hS8 hRO₂ hA rfl hm (writes_of_edgeOk2' hok) he fun _ _ => trivial),
      keep4_walk h hS8 hA hA.p rfl hm (writes_of_edgeOk2' hok) fun j hj => gOf_low (n := 215) (by simp) _ hj,
      show (wordOf8 lf.S 0 296).eval _ = _ by rw [h296]; rfl⟩)
  · rcases hi with hi | hi <;> exact absurd hi (by decide)
  · exact absurd hk5 (by decide)
  · have hr' : r = 0 := hr
    exfalso
    rcases hcall with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | h2 | h2 | h2 | h2 <;> omega

end

end

end ProverAsm.Layout.X64.Build
