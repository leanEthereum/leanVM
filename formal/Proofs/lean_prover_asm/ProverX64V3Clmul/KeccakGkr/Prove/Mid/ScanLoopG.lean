module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanPushG

/-!
# `Witness::prove`'s groups: from a push on (x86-64)

From a group's push (`c605`, `c673`, `PGp`) the walk stores the entry and the groups' length, then
goes to the next group (`c616`, `c684`), to table `1`'s groups (`c684`) or to the groups built
(`c702`, `P702`). The target cut drops the entry's region (`8`), a byte of the groups' buffer, so
the step is `At2.nextFO` (`edge_stepO`).

- `edge_stepO`: a leaf from a push's cut to a cut over the entry's regions;
- `scan_congr`: the scans' facts with the groups' length and start changed;
- `push_next`, `push_switch`, `push_done`: the three kinds of leaf.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.KeccakGkr (grpSize grpSize_le grpSize_pos)

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d : MachineData}

/-- **The scans' facts with other ghosts**, the same below `64`, for the tables and the groups'
`Vec`. -/
theorem scan_congr (e1 : ∀ i < 64, g' i = g i)
    (e2 : ∀ i ∈ [67, 70, 100, 101, 103, 104, 105, 106], g' i = g i)
    (hk : ScanK c (grpsBl g) g d) (hp : Prior c 2 g d) :
    ScanK c (grpsBl g') g' d ∧ Prior c 2 g' d := by
  have hb : grpsBl g' = grpsBl g := by
    simp only [grpsBl, grpBl, tblBl_congr (fun i hi ↦ e2 i (by simp at hi ⊢; omega)),
      e2 100 (by simp), e2 101 (by simp)]
  exact ⟨by rw [hb]; exact hk.congr e1, hp.congr fun i hi ↦ e2 i (by simp at hi ⊢; omega)⟩

/-- `102 + 1`, the groups' length one more. -/
theorem inc102 {env : Env} {n : Nat} (h : env.vars 102 = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 (.var 102) (.lit 1)).eval env = BitVec.ofNat 64 (n + 1) := by
  show BinOp.apply .add .W64 (env.vars 102) (BitVec.ofNat 64 1) = _
  simp only [BinOp.apply, low_W64, ext_W64, h, ← BitVec.ofNat_add]

/-- `72 + 8 · 73`, the slots left after the group. -/
theorem next72 {env : Env} {b : BitVec 64} {j s : Nat}
    (h72 : env.vars 72 = b + BitVec.ofNat 64 (8 * j)) (h73 : (env.vars 73).toNat = s) :
    (Sym.bin .add .W64 (.var 72) (.bin .mul .W64 (.var 73) (.lit 8))).eval env =
      b + BitVec.ofNat 64 (8 * (j + s)) := by
  show BinOp.apply .add .W64 (env.vars 72)
    (BinOp.apply .mul .W64 (env.vars 73) (BitVec.ofNat 64 8)) = _
  have e73 : env.vars 73 = BitVec.ofNat 64 s := by rw [← h73, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [BinOp.apply, low_W64, ext_W64, h72, e73, ← BitVec.ofNat_mul, BitVec.add_assoc,
    ← BitVec.ofNat_add]
  congr 2
  ring

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **A leaf from a push's cut** (regions `rs0`, the entry `8`) to a cut over the entry's regions:
`At2.nextFO`, the entry's bytes (a block of the run) outer memory or unmapped at the entry. -/
theorem edge_stepO (he : Entry c) {A B : Cut2} {PA PB : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st) (hArs : A.rs = rs0 ++ [(74, 24)])
    (hAd : A.dirty = [(0, 0, 2008), (3, 0, 288), (8, 0, 24)])
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOkF 18 σ A B 8 S (lim0 ++ [(8, 0, 24)]) = true)
    (hcv : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered σ [] A B) = true)
    (h17 : ∀ q ∈ σ, q.1 ≠ 17) (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ 8)
    (hBal : B.aliases = []) (hBbd : B.bounds = [alignFact 0 16])
    (h8 : ∀ i < 24, Out c (g 74 + BitVec.ofNat 64 i) ∨ Unm c.m0 (g 74 + BitVec.ofNat 64 i))
    (hP : PB (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 2008 (Out c) NoH B PB (gOf σ (A.envAt k g st.data)) st' := by
  let env := A.envAt k g st.data
  have hb8 : env.regions[8]? = some (g 74, 24) := by
    show (A.regions g)[8]? = _
    rw [Cut.regions_get, hArs]
    simp [rs0_eq]
  refine At2.nextFO (H' := NoH) hA hm hpc hok (fresh2_none hBlen)
    (fun q hq ↦ by rw [hBal] at hq; cases hq) (fun q hq ↦ ?_) (fun a ha ↦ ?_) hP
  · rw [hBbd, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (B.regions (gOf σ env))[0]? = _
    rw [Cut.regions_get, hB0]
    show some (gOf σ env 17, 2016) = _
    rw [gOf_keep h17]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  · rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | ha
    · by_cases hq8 : q = (8, 0, 24)
      · subst hq8
        rw [hb8] at hb
        cases hb
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange (n := 24) (by
          rw [ProverX64V3Clmul.Runtime.inRange_iff (hA.wf.noWrap 8 _ _ hb8)]
          exact ⟨by simpa using h1, h2⟩)
        exact .inr (.inr (h8 i hi))
      · have hq' : q ∈ [(0, 0, 2008), (3, 0, 288)] ++ lim0 := by
          rw [hAd] at hq
          simp only [lim0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
          tauto
        exact ((covered_cov (fun _ _ ↦ rfl) hcv (H := fun _ ↦ False) (H' := fun _ ↦ False)
          (fun _ h ↦ h) a (.inl ⟨q, hq', b, sz, hb, h1, h2⟩)).elim .inl False.elim)
    · exact ha.elim

end

end ProverX64V3Clmul.KeccakGkr.Prove
