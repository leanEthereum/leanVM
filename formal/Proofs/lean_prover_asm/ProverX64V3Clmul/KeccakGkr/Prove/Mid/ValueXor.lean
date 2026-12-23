module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueXorWalks
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueZero
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueSlots
import ProverX64V3Clmul.Pool.FillEq.Rows

/-!
# `AtInstance::value`'s dispatch: the accumulators XORed (x86-64)

From the dispatch's end (`c1529`, `P1529`: the buffer a block of the run, its accumulators'
values combining to `accM c`) to the seam `c1590` (`P1590`): the loop `1547`–`1557` XORs the
accumulators of tag `1` in worker order, `combine uxor uzero T` of their values (`decT`).

- `P1551`: at worker `w`'s accumulator, the XOR of the first `w`;
- `c1529_step`, `c1551_step`; `xor_steps`: `c1529` to `c1590`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.FieldE (F192Unreduced pair)

/-! ## The states -/

@[expose] public section

variable [Kraken.Labels]

/-- **The dispatch's end** (`c1529`): the seam's facts, `T` (`127`) and its two counts (`128`,
`129`), the buffer (`131`) a block of the run, its accumulators' values combining to `accM c`. -/
structure P1529 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  k : MidK c g d
  ai : AtI c g d
  T : g 127 = BitVec.ofNat 64 c.X.T
  T57 : c.X.T < 2 ^ 57
  T1 : 1 ≤ c.X.T
  cnt : g 128 + g 129 = BitVec.ofNat 64 c.X.T
  run : MidRun c ((g 131, 128 * c.X.T) :: blk1239 c g) d
  acc : combine uxor uzero c.X.T (decT (g 131) c.X.T d.dmem) = accM c

/-- **Worker `w`'s accumulator** (`c1551`): RAX `128 w` (`141`), RDX `128 T` (`142`), the slot
(`149`), the XOR of the first `w` accumulators' values in RBX, R15, YMM4 (`143`–`148`). -/
def P1551 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P1529 c g d ∧ ∃ w, w < c.X.T ∧ g 141 = BitVec.ofNat 64 (128 * w) ∧
    g 142 = BitVec.ofNat 64 (128 * c.X.T) ∧ g 149 = g 131 + BitVec.ofNat 64 (128 * w) ∧
    ofQ (fun j ↦ g (143 + j)) =
      fold uxor uzero ((List.range w).map (decT (g 131) c.X.T d.dmem))

end

/-! ## The facts across ghosts and memory -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData}

omit [Kraken.Labels] in
theorem MidK.congr' (h : MidK c g d) (e : ∀ i < 114, g' i = g i) : MidK c g' d := by
  have e30 := e 30 (by decide); have e31 := e 31 (by decide); have e56 := e 56 (by decide)
  have e35 := e 35 (by decide); have e36 := e 36 (by decide); have e37 := e 37 (by decide)
  have e38 := e 38 (by decide); have e39 := e 39 (by decide); have e43 := e 43 (by decide)
  have e51 := e 51 (by decide); have e52 := e 52 (by decide); have e53 := e 53 (by decide)
  exact ⟨h.df, e30.trans h.g30, e31.trans h.g31, e56.trans h.g56, by rw [e36]; exact h.seg,
    e37.trans h.segLen, by rw [e35]; exact h.segCap, fun h0 ↦ e35.trans (h.segCap0 h0),
    by rw [e38]; exact h.point, by rw [e39]; exact h.pointLen, by rw [e43]; exact h.clone,
    h.weightsLen, h.mu, by rw [e52]; exact h.eq, by rw [e53, e51]; exact h.eqLen, h.value⟩

omit [Kraken.Labels] in
theorem AtI.congr' (h : AtI c g d) (e : ∀ i < 114, g' i = g i) : AtI c g' d := by
  have e81 := e 81 (by decide); have e82 := e 82 (by decide); have e83 := e 83 (by decide)
  have e84 := e 84 (by decide); have e85 := e 85 (by decide); have e86 := e 86 (by decide)
  have e87 := e 87 (by decide); have e88 := e 88 (by decide); have e89 := e 89 (by decide)
  exact ⟨by rw [e82]; exact h.sums, by rw [e83, e81]; exact h.sumsLen, by rw [e85]; exact h.cw,
    by rw [e86, e84]; exact h.cwLen, by rw [e88]; exact h.bw, by rw [e89, e87]; exact h.bwLen⟩

omit [Kraken.Labels] in
theorem blk1239_congr' (e : ∀ i < 114, g' i = g i) : blk1239 c g' = blk1239 c g := by
  simp only [blk1239, keptBl, segBl, e 35 (by decide), e 36 (by decide), e 38 (by decide),
    e 43 (by decide), e 51 (by decide), e 52 (by decide), e 81 (by decide), e 82 (by decide),
    e 84 (by decide), e 85 (by decide), e 87 (by decide), e 88 (by decide)]

theorem P1529.congr (h : P1529 c g d) (e : ∀ i < 141, g' i = g i) : P1529 c g' d where
  k := h.k.congr' fun i hi ↦ e i (by omega)
  ai := h.ai.congr' fun i hi ↦ e i (by omega)
  T := (e 127 (by decide)).trans h.T
  T57 := h.T57
  T1 := h.T1
  cnt := by rw [e 128 (by decide), e 129 (by decide)]; exact h.cnt
  run := by rw [blk1239_congr' fun i hi ↦ e i (by omega), e 131 (by decide)]; exact h.run
  acc := by rw [e 131 (by decide)]; exact h.acc

omit [Kraken.Labels] in
theorem decT_same {buf : BitVec 64} {T : Nat} {dd dd' : DataMem}
    (hs : ∀ p, dd'.get? p = dd.get? p) : decT buf T dd' = decT buf T dd := by
  funext w
  unfold decT
  split
  · exact slotDec_congr fun i _ ↦ hs _
  · rfl

/-- **`P1529` across a change of the machine that keeps memory.** -/
theorem P1529.same (he : Entry c) (h : P1529 c g d) (hs : ∀ p, d'.dmem.get? p = d.dmem.get? p)
    (hdf : d'.df = false) : P1529 c g d' := by
  have hk : Kept d.dmem d'.dmem := fun p hp ↦ by rw [hs p]; exact hp
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := h.run
  have hag : AgreeBl ((g 131, 128 * c.X.T) :: blk1239 c g) d.dmem d'.dmem :=
    hr.agree_stack he (W := fun _ ↦ False) (fun p _ ↦ hs p) fun _ h ↦ h.elim
  have hag' : AgreeBl (blk1239 c g) d.dmem d'.dmem := hag.of_sub fun b hb ↦ .tail _ hb
  have hmuL : 24 * (firstM c).mu.length = 384 := by
    rw [show (firstM c).mu = muM c from rfl, muM_length he]
  exact { h with
    k := h.k.keep (hag'.of_sub fun b hb ↦ by simp [blk1239, hb]) (fun _ _ ↦ hs _) hdf
    ai := h.ai.keep hag'
    run := h.run.keep he hk (W := fun _ ↦ False) (fun p _ ↦ hs p) fun _ h ↦ h.elim
    acc := by rw [decT_same hs]; exact h.acc }

end

/-! ## Values -/

public section

theorem pair_xor (a b c d : BitVec 64) : pair a b ^^^ pair c d = pair (a ^^^ c) (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pair, BitVec.getLsbD_xor, BitVec.getLsbD_append]
  split <;> rfl

theorem uxor_ofQ (q r : Nat → BitVec 64) : uxor (ofQ q) (ofQ r) = ofQ fun j ↦ q j ^^^ r j := by
  simp only [uxor_def, ofQ, pair_xor]

theorem fold_range_succ (f : Nat → F192Unreduced) (w : Nat) :
    fold uxor uzero ((List.range (w + 1)).map f) = uxor (fold uxor uzero ((List.range w).map f)) (f w) := by
  rw [List.range_succ, List.map_append, fold_append]
  rfl

theorem shl7_add {a b : BitVec 64} {T : Nat} (hT : T < 2 ^ 57) (h : a + b = BitVec.ofNat 64 T) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 a (BitVec.ofNat 64 7))
      (BinOp.apply .shl .W64 b (BitVec.ofNat 64 7)) = BitVec.ofNat 64 (128 * T) := by
  have h7 : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := by decide
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, toNat_ofNat_lt (by omega)] at hn
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, h7, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  rw [toNat_ofNat_lt (by omega)]
  omega

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Call}

/-- The slot's region at `c1551`. -/
theorem slot_base {g : Nat → BitVec 64} {d : MachineData} :
    (c1551.envAt k g d).regions[10]? = some (g 149, 56) := by
  show (c1551.regions g)[10]? = _
  rw [Cut.regions_get]
  rfl

/-- A walk's leaf that writes nothing keeps memory. -/
theorem leaf_same {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hS : S.mem = []) :
    ∀ p, st1.data.dmem.get? p = st.data.dmem.get? p := by
  have hw : writesWithin S [] = true := by
    unfold writesWithin; rw [hS]; rfl
  intro p
  exact hm.sameOutside_within hA.wf hw p fun ⟨q, hq, _⟩ ↦ by cases hq

/-- **From the dispatch's end** (`c1529`): to the first accumulator (`c1551`). -/
theorem c1529_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1529 (P1529 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1551 (P1551 c) g' st') st := by
  obtain ⟨m1, m0, rdx⟩ := w1529_ok
  have hP := hA.p
  have hT64 : c.X.T < 2 ^ 64 := by have := hP.T57; omega
  refine At2.walk hp hA w1529 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exfalso
    have h0 : g 127 = 0 := by
      have h := hc.1
      simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, beq_iff_eq] at h
      exact h
    rw [hP.T] at h0
    have h1 := congrArg BitVec.toNat h0
    rw [toNat_ofNat_lt hT64] at h1
    have := hP.T1
    simp at h1
    omega
  · have hsame := leaf_same hA hm m1
    have hP1 := hP.same he hsame (hm.df.trans hP.k.df)
    set g' := gOf σ1551a (c1529.envAt k g st.data) with hg'
    have hlow : ∀ i < 141, g' i = g i := fun i hi ↦ gOf_keep fun q hq ↦ by
      simp only [σ1551a, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    have e142 : g' 142 = BitVec.ofNat 64 (128 * c.X.T) := by
      show (regOf w1529.S1 .rdx).eval _ = _
      rw [rdx]
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 128) (BitVec.ofNat 64 7))
        (BinOp.apply .shl .W64 (g 129) (BitVec.ofNat 64 7)) = _
      exact shl7_add hP.T57 hP.cnt
    have e149 : g' 149 = g 131 := rfl
    have hnw : (g 131).toNat + 128 * c.X.T ≤ 2 ^ 64 := by
      obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hP1.run
      exact (hr.frame.2.2.1.2.2 _ (hr.blocks _ List.mem_cons_self).1).2.1
    obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hP1.run
    have hreg := zero_regions (B := c1551) (gb := 149) (n := 56) hA (ex := []) (by simp; rfl) rfl
      rfl fun i hi ↦ hlow i (by omega)
    have hfr : Fresh2 c.m0 st1.data (Out c) c1551 g' 10 := by
      rw [e149] at hreg
      refine fresh_slots he hreg rfl hr List.mem_cons_self (by decide) ?_ fun i hi ↦ ?_
      · unfold NoWrap; have := hP.T1; omega
      · exact inRange_of_lt _ (by have := hP.T1; omega)
    have hal : ∀ q ∈ c1551.aliases, q.1.eval (c1551.envAt k g' st1.data) =
        (c1551.envAt k g' st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
      intro q hq
      rw [show c1551.aliases = [(xorAddr, 10, 0)] from rfl, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (g' 131) (g' 141) =
        (c1551.envAt k g' st1.data).base 10 + BitVec.ofInt 64 0
      rw [Env.base_eq slot_base, e149, hlow 131 (by decide)]
      have e141 : g' 141 = 0#64 := rfl
      rw [e141]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_zero]
      exact (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm
    have hbd := bound_frame (B := c1551) (d := st1.data) he hA rfl rfl (hlow 17 (by decide))
    have hcov : ∀ a, InLim (c1529.envAt k g st.data) (c1529.dirty ++ lim0) a ∨ NoH g a →
        InLim (c1551.envAt k g' st1.data) c1551.dirty a ∨ NoH g' a :=
      covered_cov (fun _ _ ↦ rfl) e1551a_cov fun a h ↦ h
    have hP' : P1551 c g' st1.data := by
      refine ⟨hP1.congr hlow, 0, by have := hP.T1; omega, rfl, e142, ?_, ?_⟩
      · rw [e149, hlow 131 (by decide), Nat.mul_zero, ProverX64V3Clmul.Trace.add_ofNat_zero]
      · show ofQ (fun j ↦ g' (143 + j)) = uzero
        have : ∀ j < 6, g' (143 + j) = 0 := fun j hj ↦ by
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [ofQ_congr (q' := fun _ ↦ 0) this]
        rfl
    exact .done _ ⟨g', At2.nextF (S := w1529.S1) (k0 := 18) (σ := σ1551a) (p := 10) (lim := lim0)
      (B := c1551) hA hm hpc e1551a hfr hal hbd hcov hP'⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
