module

public import ProverAsm.Layout.X64.Build.S3Step
public import ProverAsm.Layout.X64.Build.S4Walks
public import NativeRustcProverX64.Transcript.Proof.Common

/-!
# The tables' loop (S4): the frees before it

From `c4` S4 clears `IN_TASK` and frees the padding block (to `cF1`), then the `Blocks`' buffer (to `cF2`), then
lays out the tables' pairs (to the loop's head at table `0`, `cH 0`).

- `leafS4_cases`: what a leaf `leafS4Ok` accepts;
- `taken_s1`, `taken_off3`, `fresh_off3`: a byte of S3's regions is none of a block the fragment frees, of the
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
    (lf.stop = .at 2060 ∧ A.i = 2027 ∧ edgeS4 [(221, wordOf8 lf.S 0 296)] A (cH 0) lf.S = true) ∨
    (lf.stop = .at 2060 ∧ (A.i = 2113 ∨ A.i = 2125) ∧ edgeS4 [] A (cH (k + 1)) lf.S = true) ∨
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
      next h5 => exact .inr (.inr (.inr (.inl ⟨rfl, by simpa using h5, h⟩)))
      next h5 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h.1, h.2⟩))))
    split at h
    next h6 =>
      obtain rfl : j = 2158 := by simpa using h6
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.1, h.1.2, h.2⟩)))))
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

/-- Two members of a pairwise list, distinct, are related one way or the other. -/
theorem pairwise_ne {α : Type} {R : α → α → Prop} {l : List α} (hl : l.Pairwise R) {x y : α} (hx : x ∈ l)
    (hy : y ∈ l) (hne : x ≠ y) : R x y ∨ R y x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp hx with h1 | h1
    · rcases List.mem_cons.mp hy with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · subst h1
        exact .inl (hl.1 _ h2)
    · rcases List.mem_cons.mp hy with h2 | h2
      · subst h2
        exact .inr (hl.1 _ h1)
      · exact ih hl.2 h1 h2

/-- **Two distinct live blocks share no byte.** -/
theorem live_apart {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {x y : BitVec 64 × Nat} (hx : x ∈ σ.live)
    (hy : y ∈ σ.live) (hne : x ≠ y) {q : BitVec 64} (h1 : InRange x.1 x.2 q) (h2 : InRange y.1 y.2 q) : False := by
  have hnx := (hla.2.2 _ hx).2.1
  have hny := (hla.2.2 _ hy).2.1
  rcases pairwise_ne hla.2.1 hx hy hne with hap | hap
  · exact Fragment.not_apart hnx hny h1 h2 hap
  · exact Fragment.not_apart hny hnx h2 h1 hap

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- The regions of `BuildPre.regions`. -/
abbrev readsB (tb : BitVec 64) (a : BuildArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
    traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
    (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)

/-- A block of `a.taken` and a region of the start's reads or `IN_TASK`'s byte are apart. -/
theorem taken_read (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {x r : BitVec 64 × Nat}
    (hx : x ∈ a.taken) (hr : r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)]) {q : BitVec 64}
    (h1 : InRange x.1 x.2 q) (h2 : InRange r.1 r.2 q) : False := by
  have hL := h.regions
  have hp := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp hL.2).1).1).2.2 r hr x hx
  have hxL : x ∈ readsB tb a m0 :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
  have hrL : r ∈ readsB tb a m0 :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))
  exact Fragment.not_apart (hL.1 r hrL).1.1 (hL.1 x hxL).1.1 h2 h1 hp

/-- A block of `a.taken` and a read-only region of `BuildPre`'s are apart. -/
theorem taken_rod (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {x r : BitVec 64 × Nat}
    (hx : x ∈ a.taken)
    (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) {q : BitVec 64}
    (h1 : InRange x.1 x.2 q) (h2 : InRange r.1 r.2 q) : False := by
  have hL := h.regions
  have hxA : x ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) :=
    List.mem_append_left _ (List.mem_append_right _ hx)
  have hp := (List.pairwise_append.mp hL.2).2.2 x hxA r hr
  exact Fragment.not_apart (hL.1 x (List.mem_append_left _ hxA)).1.1 (hL.1 r (List.mem_append_right _ hr)).1.1 h1 h2
    hp

/-- A block of `a.taken` holds none of the statics a dispatch reads (`SharedApart`). -/
theorem taken_shared (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {x : BitVec 64 × Nat}
    (hx : x ∈ a.taken) {q : BitVec 64} (hd : DispatchReads pool wp T cell m0.dmem q) (h1 : InRange x.1 x.2 q) :
    False := by
  obtain ⟨-, -, -, hreg⟩ := h.frame.sharedApart.2.2.2 q hd
  exact hreg ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ hx))))), h1⟩

/-- **A block of `a.taken` holds no byte of S1's regions.** -/
theorem taken_s1 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {x : BitVec 64 × Nat} (hx : x ∈ a.taken) {p : BitVec 64}
    (hp : InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) p) (hxp : InRange x.1 x.2 p) : False := by
  have hF := h.frame
  have hstk := h.rtPre.1
  have hS0 := hstk.1
  have h8 := hF.1
  have hsub := Fragment.sub_toNat hS0
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hxL : x ∈ readsB tb a m0 :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
  obtain ⟨⟨hnw, hap⟩, -, hgot⟩ := h.regions.1 x hxL
  have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by unfold NoWrap; rw [hsub]; omega
  obtain ⟨r, hr, hin⟩ := hp
  simp only [buildRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  have rd : ∀ {r : BitVec 64 × Nat}, r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] →
      InRange r.1 r.2 p → False := fun hr hin => taken_read h hx hr hxp hin
  have got : ∀ l ∈ runtimeSyms, InRange (gotAddr l) 8 p → False := fun l hl hin => by
    obtain ⟨-, hgnw, -⟩ := h.rtPre.2.2.2.2.1.1 _ hl
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hgnw hin
    exact hgot l hl i hi hxp
  rcases hr with (((((rfl | rfl | rfl) | (rfl | rfl)) | ⟨l, hl, rfl⟩) | ⟨q, hq, rfl⟩) | rfl)
  · have hnwf : NoWrap (rspOf m0 - BitVec.ofNat 64 8) 2896 := hF.noWrap
    have hfb := Fragment.fragBase_toNat (m := m0) hF.1
    rw [inRange_iff hnwf] at hin
    rw [show (rspOf m0 - BitVec.ofNat 64 8).toNat = (rspOf m0).toNat - 8 from hfb] at hin
    by_cases hlt : (rspOf m0).toNat ≤ p.toNat
    · exact h.apartFrame _ ⟨_, List.mem_singleton_self _, (inRange_iff hnwF).mpr ⟨hlt, by omega⟩⟩
        ⟨x, hxL, hxp⟩
    · refine Fragment.not_apart hnw hnwS hxp ?_ hap
      rw [inRange_iff hnwS, hsub]
      omega
  · exact rd (by simp [buildReads]) hin
  · exact rd (by simp [buildReads]) hin
  · exact got "malloc" (by simp [runtimeSyms]) hin
  · exact rd (List.mem_append_right _ List.mem_cons_self) hin
  · exact got l ((by decide : ∀ l ∈ gotS1, l ∈ runtimeSyms) l hl) hin
  · simp only [labR, List.mem_cons, List.not_mem_nil, or_false] at hq
    have vt : ∀ l, l ∈ [arithVtableLabel, setVtableLabel, derefVtableLabel, jumpVtableLabel, keccakVtableLabel] →
        InRange (addrOf l) 56 p → False := fun l hl hin => by
      have hv : (addrOf l, 56) ∈ vtableRegions buildVtables :=
        List.mem_map_of_mem (f := fun v : Label × Nat => (addrOf v.1, v.2))
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun l => (l, 56)) hl)))
      exact taken_rod h hx (List.mem_append_left _ (List.mem_append_left _ hv)) hxp hin
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact taken_shared h hx (.inr (.inl hin)) hxp
    · exact taken_shared h hx (.inr (.inr (.inl hin))) hxp
    · exact taken_shared h hx (.inr (.inr (.inr (.inr hin)))) hxp
    · have ht : (globalColumnBasesLabel, [6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes) ∈
          buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++
            tableFillTables ++ keccakPaddingTables :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self)))))))
      have hlen : ([6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes).length = 48 := by decide
      have hrod : (addrOf globalColumnBasesLabel, 48) ∈ buildRod := by
        rw [← hlen]
        exact List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 =>
          ((Kraken.label! t.1).toBitVec, t.2.length)) ht)
      exact taken_rod h hx (List.mem_append_right _ hrod) hxp hin
    all_goals exact vt _ (by simp) hin
  · exact rd (by simp [buildReads]) hin

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A byte of S3's regions but S2's blocks** (21, 22, 24): one of S1's, the pool's or a table's, none of the
start's runtime's, data memory at the start, in no block of `a.taken`. -/
theorem rs3_start (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") (h165 : g 165 = addrOf ".LCPI325_1")
    {r : Nat} (hr : r ≠ 21 ∧ r ≠ 22 ∧ r ≠ 24) {b : BitVec 64} {n : Nat}
    (hrb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬ σs.own (b + BitVec.ofNat 64 i) ∧ (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
      ∀ x ∈ a.taken, ¬ InRange x.1 x.2 (b + BitVec.ofNat 64 i) := by
  have hrb' := hrb
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
  have rod : ∀ {t : BitVec 64 × Nat}, t ∈ buildRod → Mapped m0.dmem t.1 t.2 → b = t.1 → n = t.2 →
      ¬ σs.own (b + BitVec.ofNat 64 i) ∧ (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
        ∀ x ∈ a.taken, ¬ InRange x.1 x.2 (b + BitVec.ofNat 64 i) := by
    rintro t ht hmap rfl rfl
    obtain ⟨-, -, -, hby⟩ := lab_rod h hS8 (List.mem_append_right _ ht) hmap
    exact ⟨(hby i hi).1, hmap i hi, fun x hx hxq =>
      taken_rod h hx (List.mem_append_right _ ht) hxq (inR _ hi)⟩
  rcases (show r < 19 ∨ r = 19 ∨ r = 20 ∨ r = 23 ∨ 25 ≤ r by omega) with hr19 | rfl | rfl | rfl | hr25
  · have hreg := s1_regionOf hA (rest := [(83, 640), (87, 16), (98, 864), (99, 648), (165, 16), (173, 16 * nCols)])
      (by rw [hAr]; exact rs3_eq) hAl hg hr19 hrb hi
    obtain ⟨ho, hsome, -⟩ := b_off h hS8 hreg
    exact ⟨ho, hsome, fun x hx hxq => taken_s1 h hS8 hx hreg hxq⟩
  · rw [rs3_19, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    rw [h83]
    have hp : PoolMem pool wp T m0.dmem (pool + BitVec.ofNat 64 i) := .inl (inR _ hi)
    obtain ⟨-, hown, -, -⟩ := h.frame.sharedApart.2.2.2 _ (.inl hp)
    obtain ⟨-, hpool, -, -⟩ := h.2.2.2.2.1
    exact ⟨hown, hpool.pool.2.2.1 i hi, fun x hx hxq => taken_shared h hx (.inl hp) hxq⟩
  · rw [rs3_20, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    have hts : (".LCPI325_0", nibbleReduceBytes) ∈ buildTables ++ blockLanesTables ++ runRodata ++
        ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))))
    have ht : (addrOf ".LCPI325_0", nibbleReduceBytes.length) ∈ buildRod :=
      List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 =>
        ((Kraken.label! t.1).toBitVec, t.2.length)) hts)
    exact rod ht (lcpi0_ok (σ := σs) h hS8).2.1 h87 rfl
  · rw [rs3_23, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    exact rod lcpi1_rod (lcpi1_ok h hS8).2.1 h165 rfl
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
    {b : BitVec 64 × Nat} (hf : FreshK σs σ m0 b d) (hn : b.2 ≠ 864 ∧ b.2 ≠ 648 ∧ b.2 ≠ 16 * nCols)
    {r : Nat} {bb : BitVec 64} {n : Nat} (hrb : (A.envAt k g st.data).regions[r]? = some (bb, n)) {i : Nat}
    (hi : i < n) : ¬ InRange b.1 b.2 (bb + BitVec.ofNat 64 i) := by
  intro hq
  by_cases hr : r ≠ 21 ∧ r ≠ 22 ∧ r ≠ 24
  · obtain ⟨ho, hs, -⟩ := rs3_start h hS8 hA hAr hAl hg h83 h87 h165 hr hrb hi
    obtain ⟨j, hj, he⟩ := inRange_eq hq
    rw [he] at ho hs
    rcases hf.2.2.2.2 j hj with hown | hu
    · exact ho hown
    · unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hs
      cases hs
  · have hrb' := hrb
    rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
    rcases (show r = 21 ∨ r = 22 ∨ r = 24 by omega) with rfl | rfl | rfl
    · rw [rs3_21, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      obtain ⟨rfl, rfl⟩ := hrb'
      exact live_apart hla hf.1 hb3.1.1.1 (fun he => hn.1 (congrArg Prod.snd he)) hq (inR _ hi)
    · rw [rs3_22, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      obtain ⟨rfl, rfl⟩ := hrb'
      exact live_apart hla hf.1 hb3.2.1.1.1 (fun he => hn.2.1 (congrArg Prod.snd he)) hq (inR _ hi)
    · rw [rs3_24, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      obtain ⟨rfl, rfl⟩ := hrb'
      exact live_apart hla hf.1 hb3.2.2.1.1 (fun he => hn.2.2 (congrArg Prod.snd he)) hq (inR _ hi)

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
  · exact (rs3_start h hS8 hA hAr hAl hg h83 h87 h165 hr hrb hi).2.2 b hb hq
  · have hs : b ∈ σs.live := h.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_left _ hb)
    have hla0 : LiveApart σs m0.dmem := h.rtPre.2.2.1
    have fresh : ∀ {y : BitVec 64 × Nat}, FreshK σs σ m0 y d → bb = y.1 → n = y.2 → False := by
      rintro y hy rfl rfl
      obtain ⟨j, hj, he⟩ := inRange_eq hq
      rcases hy.2.2.2.2 i hi with ho | hu
      · rw [he] at ho
        exact hla0.1 b hs j hj ho
      · rw [he] at hu
        unfold Unm at hu
        have := (hla0.2.2 b hs).1 j hj
        rw [Option.isNone_iff_eq_none.mp hu] at this
        cases this
    have hrb' := hrb
    rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
    rcases (show r = 21 ∨ r = 22 ∨ r = 24 by omega) with rfl | rfl | rfl
    · rw [rs3_21, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      exact fresh hb3.1.1 hrb'.1.symm hrb'.2.symm
    · rw [rs3_22, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      exact fresh hb3.2.1.1 hrb'.1.symm hrb'.2.symm
    · rw [rs3_24, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
      exact fresh hb3.2.2.1 hrb'.1.symm hrb'.2.symm

end

/-! ## The padding block's `free` -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- The facts at `cF1`, after the padding block's `free`. -/
abbrev PF1 (R : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64) (k : Nat)
    (tb : BitVec 64) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  P3 R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0

/-- **The padding block's `free`** (`free(R13)` at 2016, back at 2022): its capacity neither `0` nor `-1`
(`padCond`), the block the padding's (`PadD3`); the runtime takes it back (`RunOk.free`), the other blocks stay
live. -/
theorem free4 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (hSf : Sf + 8 ≤ S)
    (hfree : FreeSpec rt Sf) (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c4
      (PD3 R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st)
    {lf : Leaf} (hm : Match (c4.envAt k g st.data) lf.S st1.data) (hc : CondsOk (c4.envAt k g st.data) lf.conds)
    (hpc : Stop.Ok (c4.envAt k g st.data) k st1 (.call "free" 2022)) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    (hrdi : lf.S.reg .rdi = some (.var 211)) (hcond : (padCond, false) ∈ lf.conds)
    (hok : callOk2 [] [] [] c4 cF1 rs3.length lf.S lim3 [] [] = true) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
      (fun _ _ => False) cF1 (PF1 R σs T sc pool wp k tb m0) g st2) ∨ AtStop st2) st1 := by
  obtain ⟨hPR, h165⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, ⟨hr, hb3, hpad⟩, hbuf⟩, h23⟩, h83, h86, hT, h87⟩ := id hPR
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel :=
    ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have hstk := h.rtPre.1
  have hrs0 : c4.rs[0]? = some (17, 2888 + 8) := rfl
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  obtain ⟨hr1, hb31, hkb1, -⟩ := run3_walk h hRO hA rfl hg.2.2 hr hb3 hm (writes_of_callOk2 hok)
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs0 hm hrsp
  have hpre := hRO.pre hr1 hk0 hrsp1 hSf
  have hla : LiveApart σ st1.data.dmem := hpre.2.2.1
  -- the padding block: `padCond` false rules out none
  have hcnd : padCond.eval (c4.envAt k g st.data) = false := mem_of_allOf hc hcond
  rcases hpad with h206 | ⟨⟨⟨hf, hlt, hlen, hle, -⟩, hne⟩, h211⟩
  · have hv : (Sym.var 206).eval (c4.envAt k g st.data) = BitVec.allOnes 64 := h206
    simp only [padCond, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply] at hcnd
    rw [show (c4.envAt k g st.data).vars 206 = BitVec.allOnes 64 from hv] at hcnd
    exact absurd hcnd (by decide)
  set n := 8 * (g 206).toNat with hn
  have hf1 : FreshB σs T sc σ m0 (g 207, n) st1.data := hkb1 _ hf hf.1.1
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
    (H' := fun _ _ => False) (P' := PF1 R σs T sc pool wp k tb m0) hA hm hpc
    (Qc := fun m m' => FreePost rt Sf σ n m m' ∧ m'.df = false)
    (fun m hm => (hfree σ n m hm).mono fun _ h => .inl h) hPc rfl hok fun st2 hq => ?_).mono
    fun _ h => h.imp (fun h => ⟨_, h⟩) id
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
        exact (hf.1.2.2.2.2 j hj).imp_left (outB_own h hS8))
      (fun r b n hr i hi => hk _ (hA.wf.mapped r b n hr i hi)) (fun r b n hrb i hi hh => ?_),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl _),
    alias3 hA rfl rfl (B := cF1) rfl he h87'' h165'' st2.data,
    bounds3 h hA (B := cF1) rfl (he 17 (by omega)) h87'' st2.data, fun q hq => ?_, ?_⟩
  · obtain ⟨ho, hbel⟩ := rs3_off h hS8 hRO hA rfl rfl hg h83 h87 h165 hr1 hla hb31 hrb hi
    rcases hh with hh | hh | hh
    · exact ho hh
    · exact hbel (Fragment.callee_scratch hstk hSf hrsp1 hh).1
    · exact fresh_off3 h hS8 hA rfl rfl hg h83 h87 h165 hla hb31 hf1.1 hsz hrb hi hh
  · rcases hq with hq | hq
    · refine .inl (inLim_sub (regions3 rfl rfl he) (fun q hq => lim3_sub q ?_) hq)
      rw [List.append_nil] at hq
      exact List.mem_append_left _ hq
    · exact hq.elim
  · -- the facts after the call
    obtain ⟨hR', hkb⟩ := hRO.free hSf hr1 hk0 hrsp1 hf1 hpost hlive
    have hk2 : Kept st.data.dmem st2.data.dmem := hk.trans hk12
    obtain ⟨hO, hI, hW⟩ := hb31
    have szne : ∀ {x : BitVec 64 × Nat}, x.2 ≠ n → x ≠ (g 207, n) := fun h e => h (congrArg Prod.snd e)
    refine ⟨PR.move hPR (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm) ⟨hR', ?_, trivial⟩
      (hbuf.imp id fun hb => hb.keep (hkeep _ hb.1 (Ne.symm hne)) hk2), h165''⟩
    · unfold Blocks3
      rw [he 98 (by omega), he 99 (by omega), he 173 (by omega)]
      exact ⟨hkb _ hO (hkeep _ hO.1.1 (szne hsz.1.symm)), hkb _ hI (hkeep _ hI.1.1 (szne hsz.2.1.symm)),
        hkb _ hW (hkeep _ hW.1.1 (szne hsz.2.2.symm))⟩

/-- **From S4's start** (`c4`): `IN_TASK` cleared, the padding block freed or none, to `cF1`. -/
theorem c4_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c4
      (PD3 R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
      (fun _ _ => False) cF1 (PF1 R σs T sc pool wp k tb m0) g st2) ∨ AtStop st2) st := by
  have h87 : g 87 = addrOf ".LCPI325_0" := hA.p.1.2.2.2.2
  have h165 : g 165 = addrOf ".LCPI325_1" := hA.p.2
  have hrs : c4.rs[0]? = some (17, 2896) := rfl
  have hA3 : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c4
      (P3X R (PadD3 σs T sc m0 g) σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st := { hA with p := hA.p }
  refine walkS4 (A := c4) hp hA wk4_ok fun lf hl st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases leafS4_cases hl with ⟨j, hs, hj, hrsp⟩ | ⟨hs, -, hok⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ |
    ⟨-, hk5, -⟩ | ⟨l, r, hs, hr, hrsp, hcall⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hA hrs hm hrsp hj hpc).mono fun _ h => .inr h
  · -- no padding block
    rw [hs] at hpc
    have he : ∀ j < 200, gOf [] (c4.envAt k g st.data) j = g j :=
      fun j hj => gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj
    exact .done _ (.inl ⟨_, edge3 hA rfl rfl rfl (B := cF1) rfl rfl rfl (fun _ h => absurd h List.not_mem_nil) hm hpc
      hok h87 h165 (bounds3 h hA (B := cF1) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _)
      (p3_walk h hRO hA3 rfl hm (writes_of_edgeOk2' hok) he fun _ _ => trivial)⟩)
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

/-- The `Blocks`' buffer, if any: the block of `a.taken` S4 frees. -/
def tkB (a : BuildArgs) : List (BitVec 64 × Nat) :=
  if a.blocksCap = 0 then [] else [(a.blocksBuf, 200 * a.blocksCap)]

omit [Kraken.Labels] in
theorem tkB_sub {a : BuildArgs} {x : BitVec 64 × Nat} (hx : x ∈ tkB a) : x ∈ a.taken :=
  List.mem_append_right _ hx

/-- The fragment's outer memory from the `Blocks`' `free` on: `OutB`'s and the buffer. -/
def OutF (S : Nat) (σs : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (it : BitVec 64)
    (m0 : MachineData) (a : BuildArgs) (q : BitVec 64) : Prop :=
  OutB S σs pool wp T sc it m0 q ∨ InRegions (tkB a) q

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
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ h1
    ⟨b, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)), inR _ hpos⟩

/-- The facts at `cF2`, after the `Blocks`' `free`. -/
abbrev PF2 (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64) (k : Nat)
    (tb : BitVec 64) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  P3 R₂ σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0

/-- **The outer memory widened by the `Blocks`' buffer** at a cut of S3's regions. -/
theorem widenF (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {A : Cut2}
    (hAr : A.rs = rs3) (hAl : A.labels = labs1) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) A
      (P3 R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) A
      (P3 R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st := by
  obtain ⟨⟨⟨hB, σ, ⟨-, hb3, -⟩, -⟩, -⟩, h83, -, -, h87⟩ := hA.p.1
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel :=
    ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  refine widen2 hA (fun _ h => .inl h) fun r b n hrb hnb i hi ho => ?_
  rcases ho with ho | ⟨x, hx, hin⟩
  · exact hA.outer r b n hrb hnb i hi ho
  · exact taken_off3 h hS8 hA hAr hAl hg h83 h87 hA.p.2 hb3 (tkB_sub hx) hrb hi hin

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
    (hFT : FreesTo rt S σs T sc m0 (a.blocksBuf, 200 * a.blocksCap) R R₂) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) cF1
      (PF1 R σs T sc pool wp k tb m0) g st)
    {lf : Leaf} (hm : Match (cF1.envAt k g st.data) lf.S st1.data) (hc : CondsOk (cF1.envAt k g st.data) lf.conds)
    (hpc : Stop.Ok (cF1.envAt k g st.data) k st1 (.call "free" 2027)) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    (hrdi : lf.S.reg .rdi = some (.var 28)) (hcond : (blocksCond, false) ∈ lf.conds)
    (hok : callOk2 [] [] [] cF1 cF2 rs3.length lf.S lim3 [] [] = true) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g,
      At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) cF2 (PF2 R₂ σs T sc pool wp k tb m0) g st2) ∨ AtStop st2) st1 := by
  obtain ⟨hPR, h165⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, ⟨hr, hb3, -⟩, hbuf⟩, h23⟩, h83, h86, hT, h87⟩ := id hPR
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel :=
    ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have hstk := h.rtPre.1
  have hrs0 : cF1.rs[0]? = some (17, 2888 + 8) := rfl
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  obtain ⟨hr1, hb31, -⟩ := run3_walk h hRO hA rfl hg.2.2 hr hb3 hm (writes_of_callOk2 hok)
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
    (H' := fun _ _ => False) (P' := PF2 R₂ σs T sc pool wp k tb m0) hA hm hpc
    (Qc := fun m m' => FreePost rt Sf σ b.2 m m' ∧ m'.df = false)
    (fun m hm => (hfree σ b.2 m hm).mono fun _ h => .inl h) hPc rfl hok fun st2 hq => ?_).mono
    fun _ h => h.imp (fun h => ⟨_, h⟩) id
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
  have fne : ∀ {x : BitVec 64 × Nat}, FreshK σs σ m0 x st1.data → x ≠ b := fun hx e => hx.2.1 (e ▸ hbs)
  refine ⟨CallEff.of_rtpost hpost hk0
      (fun _ ha => (hRO.own hr1 ha).imp (fun h => .inl h) fun h => h.resolve_right fun ⟨_, hm, _⟩ =>
        List.not_mem_nil hm)
      (fun _ ha => .inl (.inl (outB_below h hS8 (Fragment.callee_scratch hstk hSf hrsp1 ha).1)))
      (fun _ hq => .inl (.inr ⟨b, hbt, hq⟩))
      (fun r b n hr i hi => hk _ (hA.wf.mapped r b n hr i hi)) (fun r b' n hrb i hi hh => ?_),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl _),
    alias3 hA rfl rfl (B := cF2) rfl he h87'' h165'' st2.data,
    bounds3 h hA (B := cF2) rfl (he 17 (by omega)) h87'' st2.data, fun q hq => ?_, ?_⟩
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
    obtain ⟨hO, hI, hW⟩ := hb31
    refine ⟨PR.move hPR (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm) ⟨hR', ?_, trivial⟩
      (hbuf.imp id fun hb => hb.keep (hkeep _ hb.1 (fne (hb.keep hb.1 hk))) hk2), h165''⟩
    unfold Blocks3
    rw [he 98 (by omega), he 99 (by omega), he 173 (by omega)]
    exact ⟨hkb _ hO (hkeep _ hO.1.1 (fne hO.1)), hkb _ hI (hkeep _ hI.1.1 (fne hI.1)),
      hkb _ hW (hkeep _ hW.1.1 (fne hW.1))⟩

/-- **From the padding block's `free`** (`cF1`): the `Blocks`' buffer freed or none, to `cF2`; the outer memory
widened by the buffer, the runtime along the fragment `R₂` from there. -/
theorem cF1_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    (hFT : FreesTo rt S σs T sc m0 (a.blocksBuf, 200 * a.blocksCap) R R₂) (hRR : ∀ σ d, R σ d → R₂ σ d)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cF1
      (PF1 R σs T sc pool wp k tb m0) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g,
      At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) cF2 (PF2 R₂ σs T sc pool wp k tb m0) g st2) ∨ AtStop st2) st := by
  have hAF := widenF (a := a) h hS8 (A := cF1) rfl rfl hA
  have h87 : g 87 = addrOf ".LCPI325_0" := hA.p.1.2.2.2.2
  have h165 : g 165 = addrOf ".LCPI325_1" := hA.p.2
  have hrs : cF1.rs[0]? = some (17, 2896) := rfl
  refine walkS4 (A := cF1) hp hAF wkF1_ok fun lf hl st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases leafS4_cases hl with ⟨j, hs, hj, hrsp⟩ | ⟨-, hi, -⟩ | ⟨hs, -, hok⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ |
    ⟨-, hk5, -⟩ | ⟨l, r, hs, hr, hrsp, hcall⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hAF hrs hm hrsp hj hpc).mono fun _ h => .inr h
  · exact absurd hi (by decide)
  · -- no buffer
    rw [hs] at hpc
    have he : ∀ j < 200, gOf [] (cF1.envAt k g st.data) j = g j :=
      fun j hj => gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj
    have hP := p3_walk h hRO hAF rfl hm (writes_of_edgeOk2' hok) he (X' := fun _ _ => True) fun _ _ => trivial
    exact .done _ (.inl ⟨_, edge3 hAF rfl rfl rfl (B := cF2) rfl rfl rfl (fun _ h => absurd h List.not_mem_nil) hm
      hpc hok h87 h165 (bounds3 h hAF (B := cF2) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _)
      ⟨PR.step hP.1 (fun _ _ => rfl) rfl (fun _ h => h) fun σ hr => ⟨hRR σ _ hr.1, hr.2⟩, hP.2⟩⟩)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hk5 (by decide)
  · have hr' : r = 2027 := hr
    rcases hcall with ⟨-, h2, -⟩ | ⟨rfl, rfl, hrdi, hcond, hok⟩ | h2 | h2 | h2 | h2
    · omega
    · rw [hs] at hpc
      exact freeF1 h hS8 hSf hfree hRO hFT hAF hm hc hpc hrsp hrdi hcond hok
    all_goals omega

/-- **From the `Blocks`' `free`** (`cF2`): the tables' pairs laid out, to the loop's head at table `0`. -/
theorem cF2_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) cF2
      (PF2 R₂ σs T sc pool wp k tb m0) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g,
      At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) (cH 0) (PF2 R₂ σs T sc pool wp k tb m0) g st2) ∨ AtStop st2) st := by
  have h87 : g 87 = addrOf ".LCPI325_0" := hA.p.1.2.2.2.2
  have h165 : g 165 = addrOf ".LCPI325_1" := hA.p.2
  have hrs : cF2.rs[0]? = some (17, 2896) := rfl
  refine walkS4 (A := cF2) hp hA wkF2_ok fun lf hl st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases leafS4_cases hl with ⟨j, hs, hj, hrsp⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ | ⟨hs, -, hok⟩ | ⟨-, hi, -⟩ |
    ⟨-, hk5, -⟩ | ⟨l, r, hs, hr, hrsp, hcall⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hA hrs hm hrsp hj hpc).mono fun _ h => .inr h
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · rw [hs] at hpc
    have hσ : ∀ q ∈ [(221, wordOf8 lf.S 0 296)], 200 ≤ q.1 := by simp
    have he : ∀ j < 200, gOf [(221, wordOf8 lf.S 0 296)] (cF2.envAt k g st.data) j = g j :=
      fun j hj => gOf_low hσ _ hj
    exact .done _ (.inl ⟨_, edge3 hA rfl rfl rfl (B := cH 0) rfl rfl rfl hσ hm hpc hok h87 h165
      (bounds3 h hA (B := cH 0) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _)
      (p3_walk h hRO₂ hA rfl hm (writes_of_edgeOk2' hok) he fun _ _ => trivial)⟩)
  · rcases hi with hi | hi <;> exact absurd hi (by decide)
  · exact absurd hk5 (by decide)
  · have hr' : r = 0 := hr
    exfalso
    rcases hcall with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | h2 | h2 | h2 | h2 <;> omega

end

end

end ProverAsm.Layout.X64.Build
