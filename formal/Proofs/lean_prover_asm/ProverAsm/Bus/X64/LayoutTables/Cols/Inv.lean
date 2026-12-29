module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Step

/-!
# `cols`: the invariants across the edges

Each edge's ghosts (`σOI`, `σII`, `σLoop`, `σFound j`, `σDone j`) give the next cut's invariant from the cut's and
what the leaf's tests say: into the inner loop (`pi_OI`), round it (`pi_II`), on to column `i + 1` after a miss
(`po_loop`), on to the next name after a match (`po_found`), to the stores after the last name (`pd_done`). The
compare's result (`Res`) after no byte (`res_O`), a byte that differs (`res_k`) or the shorter length matched
(`res_m`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier ProverAsm.Runtime
open ProverAsm.Bus.X64.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## Ghosts an edge keeps -/

theorem sv_none {σ : List (Nat × Sym)} {x : Nat} (h : ∀ q ∈ σ, q.1 ≠ x) : sv σ x = .var x := by
  unfold sv
  cases hl : σ.lookup x with
  | none => rfl
  | some v => exact absurd rfl (h _ (mem_of_lookup hl))

theorem sv_cons (a : Nat) (v : Sym) (σ : List (Nat × Sym)) (x : Nat) :
    sv ((a, v) :: σ) x = if x = a then v else sv σ x := by
  unfold sv
  simp only [List.lookup_cons]
  by_cases h : x = a
  · subst h; simp
  · rw [show (x == a) = false from beq_false_of_ne h]; simp [h]

theorem sv_nil (x : Nat) : sv [] x = .var x := rfl

theorem gOf_none [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {x : Nat} (h : ∀ q ∈ σ, q.1 ≠ x) :
    gOf σ env x = env.vars x := by
  unfold gOf
  rw [sv_none h]
  rfl

/-- An edge whose ghosts are all below 28 keeps the names', the current name's and the indices' ghosts. -/
theorem keep_hi [Kraken.Labels] {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, q.1 < 28) {env : Env}
    {cs ns : List String} {pn : List (BitVec 64)} {j : Nat} (hN : Names ns pn env.vars) (hC : Cur ns pn j env.vars)
    (hF : Found cs ns j env.vars) :
    Names ns pn (gOf σ env) ∧ Cur ns pn j (gOf σ env) ∧ Found cs ns j (gOf σ env) := by
  have e : ∀ x, 28 ≤ x → gOf σ env x = env.vars x := fun x hx =>
    gOf_none fun q hq he => by have := hσ q hq; omega
  refine ⟨fun j' hj' => ?_, ?_, fun j' hj' => ?_⟩
  · rw [e _ (by omega), e _ (by omega)]
    exact hN j' hj'
  · rw [Cur, e _ (by omega), e _ (by omega)]
    exact hC
  · rw [e _ (by omega)]
    exact hF j' hj'

/-! ## The compare's result -/

/-- No byte compared, the shorter length `0`. -/
theorem res_O {a b : List UInt8} (h : min a.length b.length = 0) : Res a b 0 := res_zero h

/-- Bytes below `k` equal, byte `k` differs. -/
theorem res_k {a b : List UInt8} {k : Nat} (hk : k < min a.length b.length) (heq : ∀ t < k, a[t]? = b[t]?)
    (hne : a[k]? ≠ b[k]?) : Res a b k :=
  ⟨by omega, heq, fun _ => hne⟩

/-- Bytes below `k + 1`, the shorter length, equal. -/
theorem res_m {a b : List UInt8} {k : Nat} (hk : k + 1 = min a.length b.length) (heq : ∀ t < k, a[t]? = b[t]?)
    (hk' : a[k]? = b[k]?) : Res a b (k + 1) :=
  ⟨by omega, fun t ht => by
    rcases Nat.lt_or_ge t k with h | h
    · exact heq t h
    · rw [show t = k by omega]; exact hk', fun h => by omega⟩

/-- **The strings from the test after the compare.** -/
theorem str_iff {s t : String} {r : Nat} (hres : Res (bytes s) (bytes t) r) :
    (r = s.utf8ByteSize ∧ r = t.utf8ByteSize) ↔ s = t := by
  rw [← bytes_length, ← bytes_length, res_iff hres]
  exact ⟨bytes_inj, fun h => h ▸ rfl⟩

/-! ## The invariants -/

section
variable [Host] {k S : Nat} {m0 : MachineData} {cs ns : List String} {pc pn : List (BitVec 64)} {A : Cut2}
  {g : Nat → BitVec 64} {d d' : MachineData} {j i : Nat}

omit [Host] in
/-- The lengths are `usize`s. -/
theorem lens_lt (hpre : ColsPre S cs ns pc pn m0) (hi : i < cs.length) (hj : j < ns.length) :
    (colAt cs i).utf8ByteSize < 2 ^ 64 ∧ (nameAt ns j).utf8ByteSize < 2 ^ 64 ∧ cs.length < 2 ^ 64 :=
  ⟨(strs_at hpre.2.2.1 hi).2.1.1, (strs_at hpre.2.1 hj).2.1.1, by rw [← hpre.2.2.2.1]; exact (reg m0 .rcx).isLt⟩

/-- **Into the inner loop** at byte `0`, the shorter length not `0`. -/
theorem pi_OI (hpre : ColsPre S cs ns pc pn m0) (hP : PO S cs ns pn m0 j i g d) (hdf : d'.df = d.df)
    (hS' : SameOutside m0.dmem d'.dmem (scratch m0 S))
    (hl0 : (A.envAt k g d).load 2 0 8 = pc.getD i 0)
    (hl8 : (A.envAt k g d).load 2 8 8 = BitVec.ofNat 64 (colAt cs i).utf8ByteSize)
    (hmin : min (colAt cs i).utf8ByteSize (nameAt ns j).utf8ByteSize ≠ 0) :
    PI S cs ns pc pn m0 j i 0 (gOf σOI (A.envAt k g d)) d' := by
  obtain ⟨hdf0, hj, hi, h20, h25, hmiss, hN, hC, hF, -⟩ := hP
  obtain ⟨hlc, hln, -⟩ := lens_lt hpre hi hj
  obtain ⟨hN', hC', hF'⟩ := keep_hi (σ := σOI) (env := A.envAt k g d) (by decide) hN hC hF
  have e : ∀ x, x ∉ [21, 22, 23, 24, 26, 27] → gOf σOI (A.envAt k g d) x = g x := fun x hx =>
    gOf_none fun q hq he => hx (by simp only [σOI, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [← he])
  refine ⟨⟨hdf.trans hdf0, hj, hi, by rw [e 20 (by decide)]; exact h20, by rw [e 25 (by decide)]; exact h25, hmiss,
    hN', hC', hF', hS'⟩, hl8, hl0, rfl, minO_eval hl8 hC.2 hlc hln, ?_, ?_, by omega,
    fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  · show (A.envAt k g d).load 2 0 8 = (A.envAt k g d).load 2 0 8 + BitVec.ofNat 64 0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show g 28 = gOf σOI (A.envAt k g d) 28 + BitVec.ofNat 64 0
    rw [e 28 (by decide), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **Round the inner loop**: byte `k` equal, `k + 1` not the shorter length. -/
theorem pi_II {kk : Nat} (hP : PI S cs ns pc pn m0 j i kk g d)
    (hdf : d'.df = d.df) (hS' : SameOutside m0.dmem d'.dmem (scratch m0 S))
    (heq : (bytes (colAt cs i))[kk]? = (bytes (nameAt ns j))[kk]?)
    (hc : min (colAt cs i).utf8ByteSize (nameAt ns j).utf8ByteSize ≠ kk + 1) :
    PI S cs ns pc pn m0 j i (kk + 1) (gOf σII (A.envAt k g d)) d' := by
  obtain ⟨⟨hdf0, hj, hi, h20, h25, hmiss, hN, hC, hF, -⟩, h21, h22, h23, h24, h26, h27, hk, hb⟩ := hP
  obtain ⟨hN', hC', hF'⟩ := keep_hi (σ := σII) (env := A.envAt k g d) (by decide) hN hC hF
  have e : ∀ x, x ∉ [23, 26, 27] → gOf σII (A.envAt k g d) x = g x := fun x hx =>
    gOf_none fun q hq he => hx (by simp only [σII, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with
      rfl | rfl | rfl <;> simp [← he])
  have e23 : gOf σII (A.envAt k g d) 23 = BitVec.ofNat 64 (kk + 1) := by
    show BinOp.apply .add .W64 (g 23) (BitVec.ofNat 64 1) = _
    rw [addW, h23, add_one]
  refine ⟨⟨hdf.trans hdf0, hj, hi, by rw [e 20 (by decide)]; exact h20, by rw [e 25 (by decide)]; exact h25, hmiss,
    hN', hC', hF', hS'⟩, by rw [e 21 (by decide)]; exact h21, by rw [e 22 (by decide)]; exact h22, e23,
    by rw [e 24 (by decide)]; exact h24, ?_, ?_, by omega, fun t ht => ?_⟩
  · show BinOp.apply .add .W64 (g 22) (BinOp.apply .add .W64 (g 23) (BitVec.ofNat 64 1)) = _
    rw [addW, e 22 (by decide)]
    rfl
  · show BinOp.apply .add .W64 (g 28) (BinOp.apply .add .W64 (g 23) (BitVec.ofNat 64 1)) = _
    rw [addW, e 28 (by decide)]
    rfl
  · rcases Nat.lt_or_ge t kk with h | h
    · exact hb t h
    · rw [show t = kk by omega]; exact heq

/-- **On to column `i + 1`** after a miss. -/
theorem po_loop (hP : PO S cs ns pn m0 j i g d) (hdf : d'.df = d.df)
    (hS' : SameOutside m0.dmem d'.dmem (scratch m0 S)) (hne : colAt cs i ≠ nameAt ns j)
    (hlt : i + 1 < cs.length) (h3 : g 3 = reg m0 .rdx) :
    PO S cs ns pn m0 j (i + 1) (gOf σLoop (A.envAt k g d)) d' := by
  obtain ⟨hdf0, hj, -, h20, -, hmiss, hN, hC, hF, -⟩ := hP
  obtain ⟨hN', hC', hF'⟩ := keep_hi (σ := σLoop) (env := A.envAt k g d) (by decide) hN hC hF
  refine ⟨hdf.trans hdf0, hj, hlt, ?_, ?_, fun i' hi' => ?_, hN', hC', hF', hS'⟩
  · show BinOp.apply .add .W64 (g 20) (BitVec.ofNat 64 1) = _
    rw [addW, h20, add_one]
  · show BinOp.apply .add .W64 (g 3) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 20) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 4)) = _
    rw [addW, addW, h20, add_one, shl4, h3]
  · rcases Nat.lt_or_ge i' i with h | h
    · exact hmiss i' h
    · rw [show i' = i by omega]; exact hne

/-- **On to name `j + 1`** after column `i` matched name `j`. -/
theorem po_found (hP : PO S cs ns pn m0 j i g d) (hdf : d'.df = d.df)
    (hS' : SameOutside m0.dmem d'.dmem (scratch m0 S)) (heq : colAt cs i = nameAt ns j)
    (hj1 : j + 1 < ns.length) (hn : ns.length ≤ 10) (h3 : g 3 = reg m0 .rdx) :
    PO S cs ns pn m0 (j + 1) 0 (gOf (σFound j) (A.envAt k g d)) d' := by
  obtain ⟨hdf0, -, hi, h20, -, hmiss, hN, -, hF, -⟩ := hP
  have e : ∀ x, x ≠ 20 → x ≠ 25 → x ≠ 30 + j → x ≠ 28 → x ≠ 29 → gOf (σFound j) (A.envAt k g d) x = g x :=
    fun x h1 h2 h3 h4 h5 => by
      unfold gOf
      simp only [σFound, sv_cons, sv_nil, h1, h2, h3, h4, h5, ite_false]
      rfl
  have hidx : colIndex cs (nameAt ns j) = i := colIndex_eq hi heq hmiss
  refine ⟨hdf.trans hdf0, hj1, by omega, rfl, ?_, fun i' h => absurd h (Nat.not_lt_zero _), fun j' hj' => ?_, ?_,
    fun j' hj' => ?_, hS'⟩
  · show g 3 = _
    rw [h3, Nat.mul_zero, off, BitVec.add_zero]
  · rw [e _ (by omega) (by omega) (by omega) (by omega) (by omega), e _ (by omega) (by omega) (by omega) (by omega)
      (by omega)]
    exact hN j' hj'
  · have e28 : sv (σFound j) 28 = .var (42 + 2 * j) := by simp [σFound, sv_cons]; omega
    have e29 : sv (σFound j) 29 = .var (43 + 2 * j) := by simp [σFound, sv_cons]; omega
    show (sv (σFound j) 28).eval (A.envAt k g d) = _ ∧ (sv (σFound j) 29).eval (A.envAt k g d) = _
    rw [e28, e29]
    show g (42 + 2 * j) = _ ∧ g (43 + 2 * j) = _
    obtain ⟨a, b⟩ := hN (j + 1) hj1
    rw [show 42 + 2 * j = 40 + 2 * (j + 1) by omega, show 43 + 2 * j = 41 + 2 * (j + 1) by omega]
    exact ⟨a, b⟩
  · rcases Nat.lt_or_ge j' j with h | h
    · rw [e _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hF j' h
    · obtain rfl : j' = j := by omega
      have : gOf (σFound j') (A.envAt k g d) (30 + j') = g 20 := by
        unfold gOf
        rw [show sv (σFound j') (30 + j') = .var 20 by
          simp [σFound, sv_cons, show 30 + j' ≠ 20 by omega, show 30 + j' ≠ 25 by omega]]
        rfl
      rw [this, h20, hidx]

/-- **To the stores** after the last name, `j`, matched column `i`. -/
theorem pd_done (hP : PO S cs ns pn m0 j i g d) (hdf : d'.df = d.df)
    (hS' : SameOutside m0.dmem d'.dmem (scratch m0 S)) (heq : colAt cs i = nameAt ns j)
    (hj1 : j + 1 = ns.length) : PD S cs ns m0 (gOf (σDone j) (A.envAt k g d)) d' := by
  obtain ⟨hdf0, -, hi, h20, -, hmiss, -, -, hF, -⟩ := hP
  have hidx : colIndex cs (nameAt ns j) = i := colIndex_eq hi heq hmiss
  refine ⟨hdf.trans hdf0, fun j' hj' => ?_, hS'⟩
  rcases Nat.lt_or_ge j' j with h | h
  · rw [gOf_none fun q hq he => by
      simp only [σDone, List.mem_singleton] at hq
      subst hq
      simp only at he
      omega]
    exact hF j' h
  · obtain rfl : j' = j := by omega
    show (sv (σDone j') (30 + j')).eval (A.envAt k g d) = _
    rw [show sv (σDone j') (30 + j') = .var 20 by simp [σDone, sv_cons]]
    show g 20 = _
    rw [h20, hidx]

end

end

end ProverAsm.Bus.X64.LayoutTables.Cols
