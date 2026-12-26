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
    by rw [e86, e84]; exact h.cwLen, by rw [e88]; exact h.bw, by rw [e89, e87]; exact h.bwLen,
    by rw [e82]; exact h.sumsAl⟩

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

theorem uxor_uzero (a : F192Unreduced) : uxor a uzero = a :=
  (commOp_uxor.comm _ _).trans (commOp_uxor.e_op _)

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
    {st st1 : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A P g st (rtRel (RelC c))) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hS : S.mem = []) :
    ∀ p, st1.data.dmem.get? p = st.data.dmem.get? p := by
  have hw : writesWithin S [] = true := by
    unfold writesWithin; rw [hS]; rfl
  intro p
  exact hm.sameOutside_within hA.wf hw p fun ⟨q, hq, _⟩ ↦ by cases hq

/-- **From the dispatch's end** (`c1529`): to the first accumulator (`c1551`). -/
theorem c1529_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1529 (P1529 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1551 (P1551 c) g' st' (rtRel (RelC c))) st := by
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

/-! ## The loop -/

public section

variable [Host] {k : Nat} {c : Call}

/-- A load of the slot's `8` bytes at `o`. -/
theorem slot_load {g : Nat → BitVec 64} {d : MachineData} (o : Nat) :
    (c1551.envAt k g d).load 10 o 8 = BitVec.ofNat 64 (wordOf d.dmem (g 149 + BitVec.ofNat 64 o) 8) := by
  rw [ProverX64V3Clmul.Trace.load_eq_wordOf', Env.base_eq slot_base]
  rfl

/-- **Worker `w`'s accumulator** (`c1551`): to the next (`c1551`, `w + 1`) or the end (`c1590`). -/
theorem c1551_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1551 (P1551 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k c.m0 2008 (Out c) NoH c1551 (P1551 c) g' st' (rtRel (RelC c)) ∧
        (g' 141).toNat = (g 141).toNat + 128) ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1590 (P1590 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨m0, m1, ax0, ax1, b0, r0, l00, l01, l02, l03, b1, r1, l10, l11, l12, l13⟩ := w1551_ok
  obtain ⟨hP, w, hw, h141, h142, h149, hacc⟩ := hA.p
  have hT57 := hP.T57
  have hT64 : c.X.T < 2 ^ 64 := by omega
  set env := c1551.envAt k g st.data with henv
  set buf := g 131
  set dec := decT buf c.X.T st.data.dmem
  -- The accumulator's value.
  have hdw : dec w = slotDec st.data.dmem (g 149) := by
    show (if w < c.X.T then slotDec st.data.dmem (slotA buf w) else uzero) = _
    rw [ite_eq_left_of_eq_true _ _ (eq_true hw), h149]
    rfl
  have htag : env.load 10 0 8 = BitVec.ofNat 64 (slotTag st.data.dmem (g 149)) := by
    rw [slot_load 0, ProverX64V3Clmul.Trace.add_ofNat_zero]
    rfl
  have hq : ∀ j < 6, env.load 10 (8 + 8 * j) 8 = slotQ st.data.dmem (g 149) j := fun j _ ↦ by
    rw [slot_load]
    rfl
  -- RAX advanced and the exit's test.
  have e141 : (Sym.bin .sub .W64 (.var 141) (.lit 18446744073709551488)).eval env =
      BitVec.ofNat 64 (128 * (w + 1)) := by
    show g 141 - BitVec.ofNat 64 18446744073709551488 = _
    rw [h141]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hexit : (SBool.cmp .eq .W64 (.var 142) (.bin .sub .W64 (.var 141)
      (.lit 18446744073709551488))).eval env = decide (c.X.T = w + 1) := by
    simp only [SBool.eval, CmpOp.apply, low_W64]
    rw [e141]
    show (g 142 == _) = _
    rw [h142, ofNat_beq (by omega) (by omega)]
    simp
  have hnw : (g 131).toNat + 128 * c.X.T ≤ 2 ^ 64 := by
    obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hP.run
    exact (hr.frame.2.2.1.2.2 _ (hr.blocks _ List.mem_cons_self).1).2.1
  have hsz : ∀ b sz, (c1551.regions g)[10]? = some (b, sz) → sz = 56 := fun b sz h ↦ by
    rw [Cut.regions_get] at h
    cases h
    rfl
  -- The next accumulator's facts, the new XOR `x`.
  have hnext : ∀ {S : SState} {st1 : MachineState}, Match env S st1.data → S.mem = [] →
      st1.pc = Host.addrOf (k + c1551.i) →
      edgeOkF 18 (σNext S) c1551 c1551 10 S lim1551 = true →
      (c1309.dirty ++ lim0).all (covered (σNext S) [] c1551 c1551) = true →
      w + 1 < c.X.T → regOf S .rax = .bin .sub .W64 (.var 141) (.lit 18446744073709551488) →
      ofQ (fun j ↦ (gOf (σNext S) env) (143 + j)) =
        fold uxor uzero ((List.range (w + 1)).map dec) →
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1551 (P1551 c) g' st1 (rtRel (RelC c)) ∧
        (g' 141).toNat = (g 141).toNat + 128 := fun {S} {st1} hm hS hpc hok hcv hw1 hax hx ↦ by
    have hsame := leaf_same hA hm hS
    have hP1 := hP.same he hsame (hm.df.trans hP.k.df)
    set g' := gOf (σNext S) env with hg'
    have hlow : ∀ i, i ≠ 141 → i ≠ 143 → i ≠ 144 → i ≠ 145 → i ≠ 146 → i ≠ 147 → i ≠ 148 →
        i ≠ 149 → g' i = g i := fun i h1 h2 h3 h4 h5 h6 h7 h8 ↦ gOf_keep fun q hq ↦ by
      simp only [σNext, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    have e141' : g' 141 = BitVec.ofNat 64 (128 * (w + 1)) := by
      show (regOf S .rax).eval env = _
      rw [hax, e141]
    have e149 : g' 149 = g 131 + BitVec.ofNat 64 (128 * (w + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 128) (g 149) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h149, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hP1.run
    have hreg := zero_regions (B := c1551) (gb := 149) (n := 56) hA (ex := [(149, 56)]) rfl rfl
      rfl fun i hi ↦ hlow i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    have hfr : Fresh2 c.m0 st1.data (Out c) c1551 g' 10 := by
      rw [e149] at hreg
      refine fresh_slots he hreg rfl hr List.mem_cons_self (by decide) ?_ fun i hi ↦ ?_
      · unfold NoWrap
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      · rw [add_add_ofNat]
        exact inRange_of_lt _ (by omega)
    have hal : ∀ q ∈ c1551.aliases, q.1.eval (c1551.envAt k g' st1.data) =
        (c1551.envAt k g' st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
      intro q hq
      rw [show c1551.aliases = [(xorAddr, 10, 0)] from rfl, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (g' 131) (g' 141) =
        (c1551.envAt k g' st1.data).base 10 + BitVec.ofInt 64 0
      rw [Env.base_eq slot_base, e149, e141', hlow 131 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm
    have hbd := bound_frame (B := c1551) (d := st1.data) he hA rfl rfl
      (hlow 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide))
    have hcov := cov_drop (B := c1551) (st' := st1) hA rfl (by decide) hsz hcv
    have hP' : P1551 c g' st1.data := by
      refine ⟨hP1.congr fun i hi ↦ hlow i (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), w + 1, hw1, e141', ?_, ?_, ?_⟩
      · rw [hlow 142 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        exact h142
      · rw [e149, hlow 131 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]
      · rw [hlow 131 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), decT_same (dd := st.data.dmem) hsame]
        exact hx
    refine ⟨g', At2.nextFO (S := S) (k0 := 18) (σ := σNext S) (p := 10) (lim := lim1551)
      (B := c1551) hA hm hpc hok hfr hal hbd hcov hP', ?_⟩
    rw [e141', h141, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  -- The end's facts.
  have hend : ∀ {S : SState} {st1 : MachineState}, Match env S st1.data → S.mem = [] →
      st1.pc = Host.addrOf (k + c1590.i) →
      edgeOkF 18 (σEnd S) c1551 c1590 8 S lim1551 = true →
      (c1309.dirty ++ lim0).all (covered (σEnd S) [] c1551 c1590) = true →
      w + 1 = c.X.T →
      ofQ (fun j ↦ (gOf (σEnd S) env) (116 + j)) =
        fold uxor uzero ((List.range (w + 1)).map dec) →
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1590 (P1590 c) g' st1 (rtRel (RelC c)) :=
    fun {S} {st1} hm hS hpc hok hcv hw1 hx ↦ by
    have hsame := leaf_same hA hm hS
    have hP1 := hP.same he hsame (hm.df.trans hP.k.df)
    set g' := gOf (σEnd S) env with hg'
    have hlow : ∀ i < 114, g' i = g i := fun i hi ↦ gOf_keep fun q hq ↦ by
      simp only [σEnd, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    have e114 : g' 114 = g 131 := rfl
    have e115 : g' 115 = BitVec.ofNat 64 c.X.T := hP.T
    have hbd := bound_frame (B := c1590) (d := st1.data) he hA rfl rfl (hlow 17 (by decide))
    have hcov := cov_drop (B := c1590) (st' := st1) hA rfl (by decide) hsz hcv
    have hT0 : BitVec.ofNat 64 c.X.T ≠ 0 := fun h0 ↦ by
      have h := congrArg BitVec.toNat h0
      rw [toNat_ofNat_lt hT64] at h
      have := hP.T1
      exact absurd h (show c.X.T ≠ 0 by omega)
    have hP' : P1590 c g' st1.data := by
      refine ⟨hP1.k.congr' hlow, hP1.ai.congr' hlow, ?_, ?_⟩
      · rw [accOf_eq, hx, ← hP1.acc, hw1, decT_same (dd := st.data.dmem) hsame]
        rfl
      · rw [blk1239_congr' hlow, e114, e115, capBl,
          ite_eq_right_of_eq_false _ _ (eq_false hT0), toNat_ofNat_lt hT64]
        exact MidRun.perm1 hP1.run (List.perm_append_singleton _ _).symm
    exact ⟨g', At2.nextFO (S := S) (k0 := 18) (σ := σEnd S) (p := 8) (lim := lim1551)
      (B := c1590) hA hm hpc hok (fresh2_none (by decide))
      (fun q hq ↦ by rw [show c1590.aliases = [] from rfl] at hq; cases hq) hbd hcov hP'⟩
  -- The XOR with the accumulator: its value when the tag is `1`, nothing else.
  have hxor : ofQ (fun j ↦ (if j = 0 then (Sym.bin .xor .W64 (.var 143) (.load 10 8 8)).eval env
      else if j = 1 then (Sym.bin .xor .W64 (.var 144) (.load 10 16 8)).eval env
      else (Sym.bin .xor .W64 (.var (143 + j)) (.load 10 (8 + 8 * j) 8)).eval env)) =
      uxor (fold uxor uzero ((List.range w).map dec)) (ofQ (slotQ st.data.dmem (g 149))) := by
    rw [← hacc, uxor_ofQ]
    refine ofQ_congr fun j hj ↦ ?_
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ite_true, ite_false,
        show ((1 : Nat) = 0) = False by decide]
      first
      | rw [hq 0 (by decide)]; rfl
      | rw [hq 1 (by decide)]; rfl
      | rw [hq 2 (by decide)]; rfl
      | rw [hq 3 (by decide)]; rfl
      | rw [hq 4 (by decide)]; rfl
      | rw [hq 5 (by decide)]; rfl
  refine At2.walk hp hA w1551 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  all_goals
    have hc1 := hc.1
    have hc2 := hc.2.1
    beta_reduce at hc1 hc2
    rw [← henv, hexit] at hc1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hc2
    rw [← henv, htag] at hc2
  · -- the tag not `1`, the end
    have hne : slotTag st.data.dmem (g 149) ≠ 1 := fun h ↦ by rw [h] at hc2; simp at hc2
    have hd : dec w = uzero := by rw [hdw, slotDec, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    exact .done _ (.inr (hend hm m0 hpc e1590b e1590b_cov (by simp at hc1; omega) (by
      rw [fold_range_succ, hd, ← hacc]
      refine (ofQ_congr fun j hj ↦ ?_).trans (uxor_uzero _).symm
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · show (regOf w1551.S0 .rbx).eval env = _; rw [b0]; rfl
      · show (regOf w1551.S0 .r15).eval env = _; rw [r0]; rfl
      · show (vlaneOf w1551.S0 .mm4 0).eval env = _; rw [l00]; rfl
      · show (vlaneOf w1551.S0 .mm4 1).eval env = _; rw [l01]; rfl
      · show (vlaneOf w1551.S0 .mm4 2).eval env = _; rw [l02]; rfl
      · show (vlaneOf w1551.S0 .mm4 3).eval env = _; rw [l03]; rfl)))
  · -- the tag not `1`, the next
    have hne : slotTag st.data.dmem (g 149) ≠ 1 := fun h ↦ by rw [h] at hc2; simp at hc2
    have hd : dec w = uzero := by rw [hdw, slotDec, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    have hw1 : w + 1 < c.X.T := by simp at hc1; omega
    exact .done _ (.inl (hnext hm m0 hpc e1551b e1551b_cov hw1 ax0 (by
      rw [fold_range_succ, hd, ← hacc]
      refine (ofQ_congr fun j hj ↦ ?_).trans (uxor_uzero _).symm
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · show (regOf w1551.S0 .rbx).eval env = _; rw [b0]; rfl
      · show (regOf w1551.S0 .r15).eval env = _; rw [r0]; rfl
      · show (vlaneOf w1551.S0 .mm4 0).eval env = _; rw [l00]; rfl
      · show (vlaneOf w1551.S0 .mm4 1).eval env = _; rw [l01]; rfl
      · show (vlaneOf w1551.S0 .mm4 2).eval env = _; rw [l02]; rfl
      · show (vlaneOf w1551.S0 .mm4 3).eval env = _; rw [l03]; rfl)))
  · -- the tag `1`, the end
    have h1 : slotTag st.data.dmem (g 149) = 1 := by
      have := ProverX64V3Clmul.Pool.FillEq.wordOf_lt st.data.dmem (g 149) 8
      simp only [Bool.not_eq_false', beq_iff_eq] at hc2
      have h2 := congrArg BitVec.toNat hc2
      rw [toNat_ofNat_lt (by simpa [slotTag] using this)] at h2
      simpa using h2
    have hd : dec w = ofQ (slotQ st.data.dmem (g 149)) := by rw [hdw, slotDec, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    exact .done _ (.inr (hend hm m1 hpc e1590c e1590c_cov (by simp at hc1; omega) (by
      rw [fold_range_succ, hd, ← hxor]
      refine ofQ_congr fun j hj ↦ ?_
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · show (regOf w1551.S1 .rbx).eval env = _; rw [b1]; rfl
      · show (regOf w1551.S1 .r15).eval env = _; rw [r1]; rfl
      · show (vlaneOf w1551.S1 .mm4 0).eval env = _; rw [l10]; rfl
      · show (vlaneOf w1551.S1 .mm4 1).eval env = _; rw [l11]; rfl
      · show (vlaneOf w1551.S1 .mm4 2).eval env = _; rw [l12]; rfl
      · show (vlaneOf w1551.S1 .mm4 3).eval env = _; rw [l13]; rfl)))
  · -- the tag `1`, the next
    have h1 : slotTag st.data.dmem (g 149) = 1 := by
      have := ProverX64V3Clmul.Pool.FillEq.wordOf_lt st.data.dmem (g 149) 8
      simp only [Bool.not_eq_false', beq_iff_eq] at hc2
      have h2 := congrArg BitVec.toNat hc2
      rw [toNat_ofNat_lt (by simpa [slotTag] using this)] at h2
      simpa using h2
    have hd : dec w = ofQ (slotQ st.data.dmem (g 149)) := by rw [hdw, slotDec, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    have hw1 : w + 1 < c.X.T := by simp at hc1; omega
    exact .done _ (.inl (hnext hm m1 hpc e1551c e1551c_cov hw1 ax1 (by
      rw [fold_range_succ, hd, ← hxor]
      refine ofQ_congr fun j hj ↦ ?_
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · show (regOf w1551.S1 .rbx).eval env = _; rw [b1]; rfl
      · show (regOf w1551.S1 .r15).eval env = _; rw [r1]; rfl
      · show (vlaneOf w1551.S1 .mm4 0).eval env = _; rw [l10]; rfl
      · show (vlaneOf w1551.S1 .mm4 1).eval env = _; rw [l11]; rfl
      · show (vlaneOf w1551.S1 .mm4 2).eval env = _; rw [l12]; rfl
      · show (vlaneOf w1551.S1 .mm4 3).eval env = _; rw [l13]; rfl)))

/-- **The accumulators XORed**: from the dispatch's end (`c1529`) to the seam `c1590`. -/
theorem xor_steps (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1529 (P1529 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1590 (P1590 c) g' st' (rtRel (RelC c))) st := by
  have loop : ∀ (n : Nat) {g : Nat → BitVec 64} {st : MachineState},
      At2 k c.m0 2008 (Out c) NoH c1551 (P1551 c) g st (rtRel (RelC c)) → 2 ^ 64 - (g 141).toNat ≤ n →
      Eventually (step1 Host.exe) (fun st' ↦
        ∃ g', At2 k c.m0 2008 (Out c) NoH c1590 (P1590 c) g' st' (rtRel (RelC c))) st := by
    intro n
    induction n with
    | zero =>
      intro g st h hn
      have := (g 141).isLt
      omega
    | succ n ih =>
      intro g st h hn
      refine (c1551_step hp he h).bind fun st' h' ↦ ?_
      rcases h' with ⟨g', h', e⟩ | h'
      · exact ih h' (by have := (g' 141).isLt; omega)
      · exact .done _ h'
  exact (c1529_step hp he hA).bind fun st' ⟨g', h⟩ ↦ loop (2 ^ 64) h (by omega)

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.xor_steps

end ProverX64V3Clmul.KeccakGkr.Prove
