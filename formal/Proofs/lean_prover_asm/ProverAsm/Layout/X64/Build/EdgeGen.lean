module

public import ProverAsm.Layout.X64.Build.WalkGen
public import ProverAsm.Layout.X64.Build.S4Free
public import ProverAsm.Layout.X64.Build.Link4

/-!
# D4 to S6's leaves: what `leafGen` gives

The walks from D4 on are checked by `leafGen` (`WalkGen`). Their cuts have S3's regions followed by their own
(`rs3 ++ ex`), S3's dirty ranges, `c3`'s aliases followed by their own and D2's bounds. Here:

- `leafGen_cases`: a leaf `leafGen` accepts is a stop, an edge to a cut (`edgeGen`), a call returning to the cut's
  `ret` or a `div`;
- `walkGen`: a walk from a cut reduces to its leaves;
- `edgeGen_at`: **an edge `edgeGen` accepts** reaches its target `B` (ghosts `σE`), given `B`'s new regions
  (`Fresh2` from `pGen B`), `B`'s own aliases and its facts: the target's regions below `rN` are the source's, its
  writes to the frame, `IN_TASK` and the `Pool` lie in S3's dirty ranges and those to the source's own born regions in
  outer memory or memory unmapped at the start;
- `writes_lim4`: an edge from a cut that writes no `Pool` (`poolCuts`) and has no born region of its own
  (`limNew`) writes only `lim4`, the frame and `IN_TASK`;
- `p4b_walk`: **S3's facts and S4's buffers (`P4B`) across a walk** that writes only `lim4`, from a cut with S3's
  regions and more, through `RunOk.walk`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Model.Witness.Columns (Bufs)

set_option Elab.async false

@[expose] public section

/-! ## The leaves -/

section
variable {cutOf : Nat → Option Cut2} {callOf : Cut2 → Label → Nat → SState → Bool} {divs : List Nat}

/-- **A leaf `leafGen` accepts**: a stop call, an edge to the cut at its directive, a call back at the cut's `ret`,
or a `div`. -/
theorem leafGen_cases {A : Cut2} {lf : Leaf} (h : leafGen cutOf callOf divs A lf = true) :
    (∃ j, lf.stop = .at j ∧ j ∈ stopSites ∧ lf.S.reg .rsp = some (.ptr 0 8)) ∨
    (∃ j B, lf.stop = .at j ∧ cutOf j = some B ∧ edgeGen A B lf.S = true) ∨
    (∃ l r, lf.stop = .call l r ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧ r = A.ret ∧ callOf A l r lf.S = true) ∨
    (∃ j, lf.stop = .stuck j ∧ j ∈ divs) := by
  rcases lf with ⟨cs, S', stop⟩
  unfold leafGen at h
  cases stop with
  | «at» j =>
    dsimp only at h ⊢
    split at h
    next h1 => exact .inl ⟨j, rfl, by simpa using h1, by simpa using h⟩
    split at h
    next B hB => exact .inr (.inl ⟨j, B, rfl, hB, h⟩)
    next => cases h
  | call l r =>
    dsimp only at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact .inr (.inr (.inl ⟨l, r, rfl, h.1.1, h.1.2, h.2⟩))
  | stuck j =>
    dsimp only at h ⊢
    exact .inr (.inr (.inr ⟨j, rfl, by simpa using h⟩))
  | _ => cases h

/-- A leaf `leafGen` accepts returns, if it calls, to its cut's `ret`. -/
theorem leafGen_ret [Host] {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {lf : Leaf}
    (h : leafGen cutOf callOf divs A lf = true) : lf.stop.RetOk (A.envAt k g d) k := by
  rcases leafGen_cases h with ⟨j, hs, -⟩ | ⟨j, B, hs, -⟩ | ⟨l, r, hs, -, hr, -⟩ | ⟨j, hs, -⟩ <;> rw [hs]
  all_goals try trivial
  show (Host.addrOf (k + A.ret)).toBitVec = _
  rw [hr]

/-- **A walk checked by `leafGen`** reduces to its leaves. -/
theorem walkGen [Host] {k : Nat} {cuts : List Nat} (hp : Placed code k) {m0 : MachineData}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st) (hwk : leavesOk (run code jt cuts A.i A.S) (leafGen cutOf callOf divs A) = true)
    {Q : MachineState → Prop}
    (cont : ∀ lf, leafGen cutOf callOf divs A lf = true → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st :=
  At2.walkOk hp hA hwk (fun _ hl => leafGen_ret hl) cont

end

/-! ## Cuts with S3's regions and more -/

/-- **Two cuts with S3's regions first**, ghosts agreeing below `200`, have the same regions below `rN`. -/
theorem regionsX {A B : Cut2} {exA exB : List (Nat × Nat)} (hA : A.rs = rs3 ++ exA) (hB : B.rs = rs3 ++ exB)
    {g g' : Nat → BitVec 64} (he : ∀ j < 200, g' j = g j) {r : Nat} (hr : r < rN) :
    (B.regions g')[r]? = (A.regions g)[r]? := by
  rw [Cut.regions_get, Cut.regions_get, hA, hB, List.getElem?_append_left hr, List.getElem?_append_left hr]
  cases h : rs3[r]? with
  | none => rfl
  | some p => simp only [Option.map_some, he p.1 (rs3_lt p (List.mem_of_getElem? h))]

/-- A range below `rN` of one cut with S3's regions first is one of another, ghosts agreeing below `200`. -/
theorem inLimX [Host] {k : Nat} {A B : Cut2} {exA exB : List (Nat × Nat)} (hA : A.rs = rs3 ++ exA)
    (hB : B.rs = rs3 ++ exB) {g g' : Nat → BitVec 64} (he : ∀ j < 200, g' j = g j) {d d' : MachineData}
    {l l' : List (Nat × Nat × Nat)} (hl : ∀ q ∈ l, q.1 < rN)
    (hs : ∀ q ∈ l, ∃ q' ∈ l', q'.1 = q.1 ∧ q'.2.1 ≤ q.2.1 ∧ q.2.2 ≤ q'.2.2) {a : BitVec 64}
    (h : InLim (A.envAt k g d) l a) : InLim (B.envAt k g' d') l' a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨q', hq', e, l1, l2⟩ := hs q hq
  refine ⟨q', hq', b, sz, ?_, by omega, by omega⟩
  show (B.regions g')[q'.1]? = _
  rw [e, regionsX hA hB he (hl q hq)]
  exact hb

/-- A base of a cut with S3's regions first. -/
theorem base3X [Host] {k : Nat} {B : Cut2} {ex : List (Nat × Nat)} (hB : B.rs = rs3 ++ ex) {g' : Nat → BitVec 64}
    (d : MachineData) {r j n : Nat} (hr : rs3[r]? = some (j, n)) : (B.envAt k g' d).base r = g' j := by
  unfold Env.base
  show (((B.regions g')[r]?).map (·.1)).getD 0 = _
  rw [Cut.regions_get, hB, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1, hr]
  rfl

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **`c3`'s aliases** at a cut with S3's regions first, from a source with them. -/
theorem alias3X (hA : At2 k m0 8 Out H A P g st) {exA : List (Nat × Nat)} (hAr : A.rs = rs3 ++ exA)
    {alA : List (Sym × Nat × Int)} (hAa : A.aliases = c3.aliases ++ alA) {B : Cut2} {exB : List (Nat × Nat)}
    (hBr : B.rs = rs3 ++ exB) {g' : Nat → BitVec 64} (he : ∀ j < 200, g' j = g j)
    (h87 : g' 87 = addrOf ".LCPI325_0") (h165 : g' 165 = addrOf ".LCPI325_1") (d : MachineData) :
    ∀ q ∈ c3.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have h0 : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact aliasD_at hA (rest := [(98, 864), (99, 648), (165, 16), (173, 16 * nCols)] ++ exA)
      (by rw [hAr, rs3, List.append_assoc]) (by rw [hAa]; rfl) (B := B)
      (rest' := [(98, 864), (99, 648), (165, 16), (173, 16 * nCols)] ++ exB) (by rw [hBr, rs3, List.append_assoc])
      (fun j hj => he j (by omega)) h87 d q hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [base3X hBr d (r := rD + 2) (j := 165) (n := 16) rfl, h0, BitVec.add_zero, h165]
      rfl
    · rw [base3X hBr d (r := rs1.length - 1) (j := Reg64.r12.idx) (n := 24) rfl, h0, BitVec.add_zero]
      rfl

end

/-! ## The edge -/

/-- The wake loop's ghosts are from `200`. -/
theorem σWake_ge (A B : Cut2) : ∀ q ∈ σWake A B, 200 ≤ q.1 := by
  intro q hq
  unfold σWake at hq
  split at hq
  · split at hq <;> simp only [σWW3, σDW3, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
      rcases hq with rfl | rfl | rfl <;> decide
  · split at hq
    · simp only [σWP3, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> decide
    · cases hq

/-- The first new region of an edge is past S3's. -/
theorem rN_le_pGen (B : Cut2) : rN ≤ pGen B := by
  unfold pGen
  split <;> omega

/-- **`σGen`'s ghosts are from `200`** into a cut with S3's regions first and its own ghosts from `200`. -/
theorem σGen_ge {B : Cut2} {exB : List (Nat × Nat)} (hBr : B.rs = rs3 ++ exB) (hBx : ∀ q ∈ exB, 200 ≤ q.1)
    {p : Nat} (hp : rN ≤ p) (S : SState) : ∀ q ∈ σGen B p S, 200 ≤ q.1 := by
  intro q hq
  unfold σGen at hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp hq
    split at hx
    · split at hx
      · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp hx
        dsimp only
        omega
      · cases hx
    · rename_i r _
      split at hx
      · rename_i hpr
        split at hx
        · rename_i j n hj
          obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp hx
          rw [hBr, List.getElem?_append_right (Nat.le_trans hp hpr)] at hj
          exact hBx _ (List.mem_of_getElem? hj)
        · cases hx
      · cases hx
    · cases hx
  · obtain ⟨w, -, hw⟩ := List.mem_filterMap.mp hq
    split at hw
    · split at hw
      · rename_i hj
        cases hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        dsimp only
        omega
      · cases hw
    · cases hw

/-- **`σAl`'s ghosts are from `200`** into a cut with S3's regions first and its own ghosts from `200`. -/
theorem σAl_ge {B : Cut2} {exB : List (Nat × Nat)} (hBr : B.rs = rs3 ++ exB) (hBx : ∀ q ∈ exB, 200 ≤ q.1)
    {p : Nat} (hp : rN ≤ p) (σ : List (Nat × Sym)) (A : Cut2) : ∀ q ∈ σAl σ A B p, 200 ≤ q.1 := by
  intro q hq
  obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp hq
  split at hx
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hj : B.rs[x.2.1]? with _ | ⟨j, n⟩ <;> rw [hj] at hx
    · cases hx
    · dsimp only at hx
      split at hx
      · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp hx
        rw [hBr, List.getElem?_append_right (Nat.le_trans hp hc.1)] at hj
        exact hBx _ (List.mem_of_getElem? hj)
      · cases hx
  · cases hx

/-- **An edge's ghosts are from `200`** into a cut with S3's regions first and its own ghosts from `200`. -/
theorem σE_ge {A B : Cut2} {exB : List (Nat × Nat)} (hBr : B.rs = rs3 ++ exB) (hBx : ∀ q ∈ exB, 200 ≤ q.1)
    (S : SState) : ∀ q ∈ σE A B S, 200 ≤ q.1 := by
  intro q hq
  unfold σE at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · exact σWake_ge A B q hq
    · exact σGen_ge hBr hBx (rN_le_pGen B) S q hq
  · exact σAl_ge hBr hBx (rN_le_pGen B) _ A q hq

/-- **`B`'s aliases at offset `0` into its regions from `pGen B` hold** at the edge's ghosts, given `alOk`. -/
theorem alias_of_alOk [Host] {k : Nat} {A B : Cut2} {S : SState} (h : alOk A B S = true) {g : Nat → BitVec 64}
    {d d' : MachineData} {q : Sym × Nat × Int} (hq : q ∈ B.aliases) (hp : pGen B ≤ q.2.1) (h0 : q.2.2 = 0) :
    q.1.eval (B.envAt k (gOf (σE A B S) (A.envAt k g d)) d') =
      (B.envAt k (gOf (σE A B S) (A.envAt k g d)) d').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hq' := List.all_eq_true.mp h q hq
  have hc : (decide (pGen B ≤ q.2.1) && q.2.2 == 0) = true := by simp [hp, h0]
  rw [hc, Bool.not_true, Bool.false_or] at hq'
  rcases hj : B.rs[q.2.1]? with _ | ⟨j, n⟩ <;>
    rcases he : tsub (σE A B S) [] A.toCut B.toCut q.1 with _ | e <;> rw [hj, he] at hq'
  · cases hq'
  · cases hq'
  · cases hq'
  have hv : GOk (σE A B S) [] (A.envAt k g d) (gOf (σE A B S) (A.envAt k g d)) := fun _ _ => rfl
  refine (tsub_eval (B := B.toCut) (d' := d') (ret' := (Host.addrOf (k + B.ret)).toBitVec) hv he).trans ?_
  rw [h0, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  show _ = (((B.regions _)[q.2.1]?).map (·.1)).getD 0
  rw [Cut.regions_get, hj]
  show _ = (sv (σE A B S) j).eval _
  unfold sv
  rw [of_decide_eq_true hq']
  rfl

/-- The frame's and `IN_TASK`'s ranges are of S3's regions. -/
theorem lim4_lt : ∀ q ∈ lim4, q.1 < rN := by decide

/-- The frame's, `IN_TASK`'s and the `Pool`'s ranges lie in S3's dirty ranges. -/
theorem limP_sub : ∀ q ∈ lim4 ++ [(rPool, 0, 640)], ∃ q' ∈ dirty3,
    q'.1 = q.1 ∧ q'.2.1 ≤ q.2.1 ∧ q.2.2 ≤ q'.2.2 := by
  decide

/-- A range of `limNew A` is a born region of `A`, whole. -/
theorem limNew_mem {A : Cut2} {q : Nat × Nat × Nat} (hq : q ∈ limNew A) :
    q.1 ∈ A.born ∧ q.2.1 = 0 ∧ q.2.2 = sizeAt A.toCut q.1 := by
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp hq
  split at hi
  · rename_i hc
    cases hi
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
    exact ⟨hc.2, rfl, rfl⟩
  · cases hi

/-- A byte of a range of `A`'s that `limNew A` lists is outer memory or unmapped at the start. -/
theorem limNew_out [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 8 Out H A P g st) {a : BitVec 64}
    (h : InLim (A.envAt k g st.data) (limNew A) a) : Out a ∨ Unm m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hborn, hlo, hhi⟩ := limNew_mem hq
  have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
  have hsz : sizeAt A.toCut q.1 = sz := sizeAt_of hb'
  rw [hlo] at h1
  rw [hhi, hsz] at h2
  have ha : a = b + BitVec.ofNat 64 (a.toNat - b.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by have := a.isLt; omega),
      Nat.mod_eq_of_lt (by have := a.isLt; omega)]
    omega
  rcases hA.born q.1 hborn b sz hb' (a.toNat - b.toNat) (by omega) with ho | hu
  · exact .inl (ha ▸ ho)
  · refine .inr ?_
    unfold Unm
    rw [ha, hu]
    rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st1 : MachineState} {S' : SState}

/-- **An edge `edgeGen` accepts** from a cut with S3's regions and aliases first to `B` with them and D2's bounds,
`B`'s own ghosts from `200`: `B` with its facts, given its new regions (`Fresh2` from `pGen B`) and its own aliases.
The source's dirty ranges and the frame's, `IN_TASK`'s and the `Pool`'s writes are covered at `B` (`edgeGen`'s
`covered` check of `A.dirty ++ c3.dirty`); its writes to its own born regions are outer memory or unmapped. -/
theorem edgeGen_at (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hA : At2 k m0 8 Out (fun _ _ => False) A P g st) {exA : List (Nat × Nat)} (hAr : A.rs = rs3 ++ exA)
    {alA : List (Sym × Nat × Int)} (hAa : A.aliases = c3.aliases ++ alA)
    {B : Cut2} {exB : List (Nat × Nat)} (hBr : B.rs = rs3 ++ exB)
    {alB : List (Sym × Nat × Int)} (hBa : B.aliases = c3.aliases ++ alB) (hBb : B.bounds = boundsD)
    (hBx : ∀ q ∈ exB, 200 ≤ q.1)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hok : edgeGen A B S' = true) (h87 : g 87 = addrOf ".LCPI325_0") (h165 : g 165 = addrOf ".LCPI325_1")
    (hfr : Fresh2 m0 st1.data Out B (gOf (σE A B S') (A.envAt k g st.data)) (pGen B))
    (halB : ∀ q ∈ alB, q.1.eval (B.envAt k (gOf (σE A B S') (A.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf (σE A B S') (A.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP' : P' (gOf (σE A B S') (A.envAt k g st.data)) st1.data) :
    At2 k m0 8 Out (fun _ _ => False) B P' (gOf (σE A B S') (A.envAt k g st.data)) st1 := by
  have hσ : ∀ q ∈ σE A B S', 200 ≤ q.1 := σE_ge hBr hBx S'
  have he : ∀ j < 200, gOf (σE A B S') (A.envAt k g st.data) j = g j := fun j hj => gOf_low hσ _ hj
  have h87' := (he 87 (by omega)).trans h87
  simp only [edgeGen, Bool.and_eq_true] at hok
  obtain ⟨hok, hcv⟩ := hok
  have hv : GOk (σE A B S') [] (A.envAt k g st.data) (gOf (σE A B S') (A.envAt k g st.data)) := fun _ _ => rfl
  refine At2.nextFO (H' := fun _ _ => False) hA hm hpc hok hfr ?_ ?_ ?_ hP'
  · intro q hq
    rw [hBa] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact alias3X hA hAr hAa hBr he h87' ((he 165 (by omega)).trans h165) _ q hq
    · exact halB q hq
  · exact boundsD_at h hA (by rw [hBr]; rfl) (by rw [hBr]; rfl) hBb (he 17 (by omega)) h87' _
  · intro x hx
    have hx : InLim (A.envAt k g st.data) (A.dirty ++ limGen A) x := hx.elim id False.elim
    have cov : InLim (A.envAt k g st.data) (A.dirty ++ c3.dirty) x →
        InLim (B.envAt k (gOf (σE A B S') (A.envAt k g st.data)) st1.data) B.dirty x :=
      fun hl => covered_all hv hcv hl
    rcases inLim_append.mp hx with hx | hx
    · exact .inl (cov (inLim_append.mpr (.inl hx)))
    · unfold limGen at hx
      rcases inLim_append.mp hx with hx | hx
      · refine .inl (cov (inLim_append.mpr (.inr ?_)))
        refine inLimX (B := A) hAr hAr (fun _ _ => rfl) (fun q hq => ?_) (fun q hq => limP_sub q ?_) hx
        · rcases List.mem_append.mp hq with hq | hq
          · exact lim4_lt q hq
          · split at hq
            · rw [List.mem_singleton.mp hq]; decide
            · cases hq
        · rcases List.mem_append.mp hq with hq | hq
          · exact List.mem_append_left _ hq
          · split at hq
            · exact List.mem_append_right _ hq
            · cases hq
      · exact .inr (.inr (limNew_out hA hx))

omit [Host] in
/-- **An edge from a cut whose walks write no `Pool` and that has no born region of its own** writes only the frame
and `IN_TASK`. -/
theorem writes_lim4 {A B : Cut2} {S : SState} (hok : edgeGen A B S = true) (hp : poolCuts.contains A.i = false)
    (hn : limNew A = []) : writesWithin S lim4 = true := by
  simp only [edgeGen, Bool.and_eq_true] at hok
  have hw := writes_of_edgeOk2' (edgeOk2_of_edgeOkF hok.1)
  simpa only [limGen, hp, hn, Bool.false_eq_true, ↓reduceIte, List.append_nil] using hw

omit [Host] in
/-- **A call `callGen` accepts from a cut whose walks write no `Pool` and that has no born region of its own**
writes, before the call, only the frame and `IN_TASK`. -/
theorem writes_call_lim4 {resM clim : List (Nat × Nat × Nat)} {A B : Cut2} {S : SState}
    (hok : callGen resM clim A B S = true) (hp : poolCuts.contains A.i = false) (hn : limNew A = []) :
    writesWithin S lim4 = true := by
  simp only [callGen, Bool.and_eq_true] at hok
  have hw := writes_of_callOk2 hok.1
  simpa only [limGen, hp, hn, Bool.false_eq_true, ↓reduceIte, List.append_nil] using hw

/-! ## The facts across a walk -/

/-- **S3's facts and S4's buffers holding `b` across a walk** from a cut with S3's regions first that writes only
the frame and `IN_TASK` (`lim4`), to ghosts `g'` that keep those below `200`, `X` to `X'`: `RunOk.walk` keeps the
runtime and the blocks handed out, and no block handed out holds a written byte. -/
theorem p4b_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {tk : List (BitVec 64 × Nat)} {R : RtState → MachineData → Prop}
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R)
    {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop} {M : Model4} {b : Bufs}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 8 Out H A (P4B R X σs T sc pool wp k tb m0 M b) g st) {ex : List (Nat × Nat)}
    (hAr : A.rs = rs3 ++ ex) (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' lim4 = true)
    {g' : Nat → BitVec 64} (he : ∀ j < 200, g' j = g j) (hX : ∀ σ, X g σ st.data → X' g' σ st1.data) :
    P4B R X' σs T sc pool wp k tb m0 M b g' st1.data := by
  obtain ⟨hPR, h165⟩ := hA.p
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := hPR.1.1.1.2.2.2.1
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hw
  have hWq : ∀ q, InLim (A.envAt k g st.data) lim4 q → Fragment.InFrag m0 2888 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q := by
    intro q hq
    have hq' : InLim (A.envAt k g st.data) (dirtyB ++ [(4, 0, 1)]) q := hq
    rcases inLim_append.mp hq' with hq | hq
    · exact .inl (Fragment.inFrag_of_inLim (Fragment.region0 hA (by rw [hAr]; rfl) _) h.frame.noWrap
        (by decide) hq)
    · have hb4 : (A.envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
        show (A.regions g)[4]? = _
        rw [Cut.regions_get, hAr, List.getElem?_append_left (by decide),
          show rs3[4]? = some (56, 1) from rfl, Option.map_some, h56]
      exact .inr (inRange_of_inLim hb4 (hA.wf.noWrap 4 _ _ hb4) (Nat.le_refl _) hq)
  refine ⟨PR.step hPR (fun j hj => he j (by omega)) hm.df hk fun σ hr => ?_, (he 165 (by omega)).trans h165⟩
  obtain ⟨hr, hb, hx, hB⟩ := hr
  obtain ⟨hr', hkb⟩ := hRO.walk hr hk hs fun q hq => (hWq q hq).imp_right .inl
  have hgp := gPow_walk h hS8 (tk := []) (σ := σ) (fun _ h => absurd h List.not_mem_nil) hs fun q hq =>
    (hWq q hq).imp_right .inl
  have notFresh : ∀ {y : BitVec 64 × Nat}, FreshB σs T sc [] σ m0 y st.data → ∀ q,
      InLim (A.envAt k g st.data) lim4 q → ¬ InRange y.1 y.2 q := fun hf q hq hy => by
    have hsrc := src_fresh hf hy
    rcases hWq q hq with hq | hq
    · exact (fixed_frag h hS8 hq).not_src (fun _ h => absurd h List.not_mem_nil) hsrc
    · exact (fixed_it h hS8 hq).not_src (fun _ h => absurd h List.not_mem_nil) hsrc
  obtain ⟨hO, hI, hW, hng⟩ := hb
  refine ⟨hr', ?_, hX σ hx, ?_⟩
  · unfold Blocks3
    rw [he 98 (by omega), he 99 (by omega), he 173 (by omega), hgp]
    exact ⟨hkb _ _ hO hO.1.1, hkb _ _ hI hI.1.1, hkb _ _ hW hW.1.1, hng⟩
  · refine Bufs4.congr he (hB.keep hW (fun x _ hx => hkb [] x hx hx.1.1) (fun hx => hkb [] _ hx hx.1.1)
    (fun x _ hx i hi =>
      hs _ fun hq => notFresh hx _ hq (inR _ hi)) hgp)

end

/-! ## `X4` and `TabKeep` across a step -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- Bytes `o` on from `b` kept where memory agrees on the `n` bytes from `b`. -/
private theorem bytesAt_keepIn {d d' : DataMem} {b : BitVec 64} {n o : Nat} {bs : List UInt8}
    (h : BytesAt d (b + BitVec.ofNat 64 o) bs) (hn : o + bs.length ≤ n)
    (hs : ∀ q, InRange b n q → d'.get? q = d.get? q) : BytesAt d' (b + BitVec.ofNat 64 o) bs := fun i hi => by
  rw [hs _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inR _ (by omega))]
  exact h i hi

omit [Kraken.Labels] in
/-- A `usize` `o` bytes from `b` kept where memory agrees on the `n` bytes from `b`. -/
private theorem usizeAt_keepIn {d d' : DataMem} {b : BitVec 64} {n o v : Nat} (h : UsizeAt d (b + BitVec.ofNat 64 o) v)
    (hn : o + 8 ≤ n) (hs : ∀ q, InRange b n q → d'.get? q = d.get? q) : UsizeAt d' (b + BitVec.ofNat 64 o) v :=
  ⟨h.1, bytesAt_keepIn h.2 (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hn) hs⟩

omit [Kraken.Labels] in
/-- A `Vec` header `o` bytes from `b` kept where memory agrees on the `n` bytes from `b`. -/
private theorem vecAt_keepIn {d d' : DataMem} {b p : BitVec 64} {n o len : Nat} (h : VecAt d (off b o) p len)
    (hn : o + 24 ≤ n) (hs : ∀ q, InRange b n q → d'.get? q = d.get? q) : VecAt d' (off b o) p len := by
  obtain ⟨cap, h0, h8, h16, hrest⟩ := h
  have e : ∀ j, off (off b o) j = b + BitVec.ofNat 64 (o + j) := fun j => by
    simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨cap, usizeAt_keepIn h0 (by omega) hs, ?_, ?_, hrest⟩
  · rw [e] at h8 ⊢
    exact usizeAt_keepIn h8 (by omega) hs
  · rw [e] at h16 ⊢
    exact usizeAt_keepIn h16 (by omega) hs

omit [Kraken.Labels] in
/-- **`X4` kept**: ghosts agreeing below `200` and at `214`, memory agreeing on `g_powers`' buffer (ghost 22, `8 n`
bytes, `n` ghost 26) and the output and input words' `Vec`s (ghosts 98 and 99). -/
theorem X4.keep {a : BuildArgs} {M : Model4} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : X4 a M g d)
    (he : ∀ j < 200, g' j = g j) (h214 : g' 214 = g 214)
    (hs : ∀ q, InRange (g 22) (8 * (g 26).toNat) q ∨ InRange (g 98) 864 q ∨ InRange (g 99) 648 q →
      d'.dmem.get? q = d.dmem.get? q) : X4 a M g' d' := by
  obtain ⟨⟨h26, hnw, hks⟩, ⟨hq, h68, hw, hv⟩, h69, h214'⟩ := h
  have hlen : ((ProverAsm.Model.Witness.Columns.gPowers a.run.span).toList.flatMap
      LeanVM.Parameters.K.toBytes).length =
      8 * (g 26).toNat := by
    rw [ProverAsm.Layout.FillJob.Block.length_flatMap_toBytes, h26]
    simp [ProverAsm.Model.Witness.Columns.gPowers]
  refine ⟨⟨by rw [he 26 (by omega)]; exact h26, by rw [he 22 (by omega)]; exact hnw, ?_⟩,
    ⟨by rw [he 67 (by omega)]; exact hq, by rw [he 68 (by omega)]; exact h68, fun w hw' => ?_, fun v hv' => ?_⟩,
    by rw [he 69 (by omega)]; exact h69, by rw [h214]; exact h214'⟩
  · rw [he 22 (by omega)]
    exact fun i hi => by
      rw [hs _ (.inl (inR _ (by omega)))]
      exact hks i hi
  · have h36 : LeanVM.Protocol.Verifier.keccakOutputWords = 36 := by decide
    rw [he 98 (by omega)]
    exact vecAt_keepIn (hw w hw') (by omega) fun q hq => hs q (.inr (.inl hq))
  · have h27 : LeanVM.Protocol.Verifier.keccakInputWords = 27 := by decide
    rw [he 99 (by omega)]
    exact vecAt_keepIn (hv v hv') (by omega) fun q hq => hs q (.inr (.inr hq))

/-- **`TabKeep` kept** where memory agrees on `TABLES`' 56 bytes. -/
theorem TabKeep.keep {m0 d d' : MachineData} (h : TabKeep m0 d)
    (hs : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → d'.dmem.get? q = d.dmem.get? q) : TabKeep m0 d' :=
  fun hT i hi => (hs _ (inR _ hi)).trans (h hT i hi)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- **`X4` across a walk** that writes only `lim4` (the frame, `IN_TASK`), from a cut with S3's regions whose
facts give S3's runtime (`P4B`): `g_powers`' buffer and the words' `Vec`s are handed out along the fragment, so no
written byte is theirs. -/
theorem X4.walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {R : RtState → MachineData → Prop} {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {M : Model4}
    {b : Bufs} (hA : At2 k m0 8 Out H A (P4B R X σs T sc pool wp k tb m0 M b) g st) (hAr : A.rs = rs3)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' lim4 = true)
    {g' : Nat → BitVec 64} (he : ∀ j < 200, g' j = g j) (h214 : g' 214 = g 214) (hX : X4 a M g st.data) :
    X4 a M g' st1.data := by
  obtain ⟨hPR, -⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, ⟨-, hb3, -⟩, hbuf⟩, -⟩, -⟩ := hPR
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hs := hm.sameOutside_within hA.wf hw
  have noTk : ∀ x ∈ ([] : List (BitVec 64 × Nat)), x ∈ a.taken := fun _ h => absurd h List.not_mem_nil
  refine X4.keep hX he h214 fun q hq => hs q fun hl => ?_
  rcases hq with hq | hq | hq
  · rcases hbuf with h0 | hf
    · rw [h0] at hq
      exact absurd hq (by simp [InRange])
    rcases lim4_byte h hA hAr hg56 hl with hl | hl
    · exact FreshK_byte hf hq (fixed_frag h hS8 hl).1 (fixed_frag h hS8 hl).2.1
    · exact FreshK_byte hf hq (fixed_it h hS8 hl).1 (fixed_it h hS8 hl).2.1
  · exact fresh_lim4 h hS8 hA hAr hg56 noTk hb3.1 hl hq
  · exact fresh_lim4 h hS8 hA hAr hg56 noTk hb3.2.1 hl hq

/-- **`TabKeep` across a walk** that writes only `lim4` (the frame, `IN_TASK`): `TABLES` is neither. -/
theorem TabKeep.walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' lim4 = true) (hT : TabKeep m0 st.data) :
    TabKeep m0 st1.data :=
  TabKeep.keep hT fun q hq => hm.sameOutside_within hA.wf hw q fun hl =>
    (lim4_byte h hA hAr hg56 hl).elim (tables_off h hS8 (.inl hq)).2.2.1 (tables_off h hS8 (.inl hq)).2.2.2

end

end

end ProverAsm.Layout.X64.Build
