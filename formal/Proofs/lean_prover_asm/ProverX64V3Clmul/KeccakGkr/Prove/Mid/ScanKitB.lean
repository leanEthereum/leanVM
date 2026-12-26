module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanKit
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Away
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanWitness

/-!
# `Witness::prove`'s slot scans: the kit of phase `b` and of the tables' ends (x86-64)

What the steps of both tables share past phase `a`'s inner loop:

- `ultLast_eval`: the code's `s + 1 < len >> 6`;
- `edge_stepD`: a leaf from a cut with a written region `9` (a block of the run) to a cut over the
  entry's regions, which drops it.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d : MachineData} {ex : List Region}

/-- **The test of a slot before the table's last** (`64 + 1 < len >> 6`). -/
theorem ultLast_eval (hsk : ScanK c ex g d) {t : Nat} (ht : t < 2) (hs : sOf g < nSlots c t)
    {env : Env} (hv : env.vars = g) :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var (lenV t)) (.lit 6))).eval env = decide (sOf g + 1 < nSlots c t) := by
  obtain ⟨hlen, hlt63⟩ := hsk.len ht
  have hv64 : env.vars 64 = BitVec.ofNat 64 (sOf g) := by rw [hv]; exact (toNat_ofNat_eq (g 64)).symm
  have hn64 : nSlots c t < 2 ^ 64 := by unfold nSlots; omega
  rw [ult_cond (succ_eval hv64) (shr6_eval (show (Sym.var (lenV t)).eval env = _ by
    show env.vars _ = _; rw [hv]; exact hlen) (by omega)) (by omega) (by omega)]

/-- **The slot after `s` is the table's last**, the test `s + 1 < len >> 6` failing. -/
theorem last_of_ult (hsk : ScanK c ex g d) {t : Nat} (ht : t < 2) (hs : sOf g < nSlots c t)
    {env : Env} (hv : env.vars = g)
    (h : (SBool.cmp .ult .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var (lenV t)) (.lit 6))).eval env = false) : sOf g + 1 = nSlots c t := by
  rw [ultLast_eval hsk ht hs hv, decide_eq_false_iff_not] at h
  omega

theorem lt_of_ult (hsk : ScanK c ex g d) {t : Nat} (ht : t < 2) (hs : sOf g < nSlots c t)
    {env : Env} (hv : env.vars = g)
    (h : (SBool.cmp .ult .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var (lenV t)) (.lit 6))).eval env = true) : sOf g + 1 < nSlots c t := by
  rwa [ultLast_eval hsk ht hs hv, decide_eq_true_eq] at h

/-- **Phase `b`'s pointer into the next slot after a push**: `(w + 40) + 1536 (s + 1)`, less
`40`. -/
theorem slotRcxB_eval {env : Env} {ws j : Nat} {s : Nat} (hs : env.vars j = BitVec.ofNat 64 s) :
    (slotSub (slotRcxB ws j)).eval env = env.vars ws + BitVec.ofNat 64 (1536 * (s + 1)) := by
  simp only [slotSub, slotRcxB, Sym.eval, BinOp.apply, low_W64, ext_W64, hs]
  have h9 : shiftCount .W64 (BitVec.ofNat 64 9) = 9 := by decide
  rw [h9, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 9 = BitVec.ofNat 64 512 from rfl,
    BitVec.ofNat_mul, BitVec.ofNat_add]
  rw [show (2#64 : BitVec 64) = 2 from rfl, show (512#64 : BitVec 64) = 512 from rfl,
    show (1#64 : BitVec 64) = 1 from rfl, show (1536#64 : BitVec 64) = 1536 from rfl]
  ring

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **A leaf from a cut with a written region `r`** (a block of the run) to a cut that drops it,
its new regions from `p` on fresh: `At2.nextFO`, the region's bytes outer memory or unmapped at the
entry. -/
theorem edge_stepD (he : Entry c) {A B : Cut2} {PA PB : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : (A.envAt k g st.data).regions[r]? = some (b, n))
    (hAd : A.dirty = [(0, 0, 2008), (3, 0, 288), (r, 0, n)])
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat}
    (hok : edgeOkF 18 σ A B p S (lim0 ++ [(r, 0, n)]) = true)
    (hcv : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered σ [] A B) = true)
    (h17 : ∀ q ∈ σ, q.1 ≠ 17) (hB0 : B.rs[0]? = some (17, 2016))
    (hfr : Fresh2 c.m0 st'.data (Out c) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {bnds : List (Sym × Nat)} (hBbd : B.bounds = alignFact 0 16 :: bnds)
    (hbd : ∀ q ∈ bnds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hout : ∀ i < n, Out c (b + BitVec.ofNat 64 i) ∨ Unm c.m0 (b + BitVec.ofNat 64 i))
    (hP : PB (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 2008 (Out c) NoH B PB (gOf σ (A.envAt k g st.data)) st' (rtRel (RelC c)) := by
  let env := A.envAt k g st.data
  refine At2.nextFO (H' := NoH) hA hm hpc hok hfr hal (fun q hq ↦ ?_) (fun a ha ↦ ?_) hP
  · rw [hBbd] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    swap
    · exact hbd q hq
    refine align0 he ?_
    show (B.regions (gOf σ env))[0]? = _
    rw [Cut.regions_get, hB0]
    show some (gOf σ env 17, 2016) = _
    rw [gOf_keep h17]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  · rcases ha with ⟨q, hq, b', sz, hb', h1, h2⟩ | ha
    · by_cases hqr : q = (r, 0, n)
      · subst hqr
        rw [hb] at hb'
        cases hb'
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange (n := n) (by
          rw [ProverX64V3Clmul.Runtime.inRange_iff (hA.wf.noWrap r _ _ hb)]
          exact ⟨by simpa using h1, h2⟩)
        exact .inr (.inr (hout i hi))
      · have hq' : q ∈ [(0, 0, 2008), (3, 0, 288)] ++ lim0 := by
          rw [hAd] at hq
          simp only [lim0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
          tauto
        exact ((covered_cov (fun _ _ ↦ rfl) hcv (H := fun _ ↦ False) (H' := fun _ ↦ False)
          (fun _ h ↦ h) a (.inl ⟨q, hq', b', sz, hb', h1, h2⟩)).elim .inl False.elim)
    · exact ha.elim

end

end ProverX64V3Clmul.KeccakGkr.Prove
