module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampCall

/-!
# `AtInstance::value`'s trampoline: the loops (x86-64)

The claim's tasks `i` from `start` to `stop`, each its `chunk` steps `t` from `i · chunk`. The
accumulator after the steps below `t` is `Cx.accAt t`, its tag word `Cx.tag`.

- `L60`, `L76`, `L82`, `L125`: the ghosts at a task's start, a step's start, a step past its bound
  checks, the epilogue;
- `edge14`: from `__tls_get_addr`'s return to the first task (the accumulator full or cleared);
- `edge60`, `edge76`, `edge82`: a task's start, a step's bound checks, a step.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.VTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced)
open ProverX64V3Clmul.KeccakGkr.OpenAtInstanceClosure1 (code)

@[expose] public section

/-- At task `i`'s start (R14), R11 `24 · chunk · i`, the accumulator after the steps below
`i · chunk`. -/
def L60 (x : Cx) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  x.c.start ≤ i ∧ i < x.c.stop ∧ g 40 = BitVec.ofNat 64 i ∧
    g 41 = BitVec.ofNat 64 (24 * x.M.chunk * i) ∧ g 42 = BitVec.ofNat 64 x.tag ∧
    accOf g = x.accAt (i * x.M.chunk)

/-- At task `i`'s step `t` (RDI): R14 the next task, R9 the steps left, R15 `24 · t`. -/
def L76 (x : Cx) (i t : Nat) (g : Nat → BitVec 64) : Prop :=
  x.c.start ≤ i ∧ i < x.c.stop ∧ i * x.M.chunk ≤ t ∧ t < (i + 1) * x.M.chunk ∧
    g 40 = BitVec.ofNat 64 (i + 1) ∧ g 41 = BitVec.ofNat 64 (24 * x.M.chunk * i) ∧
    g 43 = BitVec.ofNat 64 t ∧ g 44 = BitVec.ofNat 64 ((i + 1) * x.M.chunk - t) ∧
    g 45 = BitVec.ofNat 64 (24 * t) ∧ g 42 = BitVec.ofNat 64 x.tag ∧ accOf g = x.accAt t

/-- Past step `t`'s bound checks: as `L76`, `t` below both lengths, regions `10` and `11`
`eq[t]` and `sums[t]`. -/
def L82 (x : Cx) (i t : Nat) (g : Nat → BitVec 64) : Prop :=
  L76 x i t g ∧ t < x.M.eqLen ∧ t < x.M.sumsLen ∧ g 47 = x.E.eq + BitVec.ofNat 64 (24 * t) ∧
    g 48 = x.E.sums + BitVec.ofNat 64 (48 * t)

/-- At the epilogue: the accumulator after all the claim's steps. -/
def L125 (x : Cx) (g : Nat → BitVec 64) : Prop :=
  g 42 = BitVec.ofNat 64 x.tag ∧ accOf g = x.accAt (x.c.stop * x.M.chunk)

/-- The loops' facts: `PR` and the cut's `L`. -/
def PL [Host] (x : Cx) (L : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  PR x g d ∧ L g

end

/-! ## Values -/

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [Kraken.Labels] in
theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  rw [← toNat_ofNat_lt ha, ← toNat_ofNat_lt hb, h]

theorem eval_mul (env : Env) (a b : Sym) :
    (Sym.bin .mul .W64 a b).eval env = a.eval env * b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem eval_add (env : Env) (a b : Sym) :
    (Sym.bin .add .W64 a b).eval env = a.eval env + b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem eval_sub (env : Env) (a b : Sym) :
    (Sym.bin .sub .W64 a b).eval env = a.eval env - b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem eval_var (env : Env) (j : Nat) : (Sym.var j).eval env = env.vars j := rfl

theorem eval_lit (env : Env) (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl

/-- `24 · chunk`, as the code computes it. -/
theorem eval_chunk24 (env : Env) {ch : Nat} (h : env.vars 32 = BitVec.ofNat 64 ch) :
    chunk24.eval env = BitVec.ofNat 64 (24 * ch) := by
  simp only [chunk24, eval_add, eval_mul, eval_var, eval_lit, h]
  rw [show 24 * ch = ch * 8 + ch * 8 * 2 by ring, BitVec.ofNat_add, BitVec.ofNat_mul,
    BitVec.ofNat_mul, BitVec.ofNat_mul]

theorem cond_ult (env : Env) (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval env = decide ((a.eval env).toNat < (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]

theorem cond_eq (env : Env) (a b : Sym) :
    (SBool.cmp .eq .W64 a b).eval env = (a.eval env == b.eval env) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]

theorem cond_not (env : Env) (b : SBool) : (SBool.not b).eval env = !b.eval env := rfl

omit [Kraken.Labels] in
/-- A tag word's low four bytes. -/
theorem wordOf_mod (d : DataMem) (a : BitVec 64) : wordOf d a 8 % 2 ^ 32 = wordOf d a 4 := by
  have hb : ∀ i, ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat < 256 := fun i ↦ UInt8.toNat_lt _
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  simp only [wordOf, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-- **The tag test** (`cmpl $1`): its low four bytes are `1`. -/
theorem cond_tag (env : Env) {d : DataMem} {s : BitVec 64}
    (h : env.vars 42 = BitVec.ofNat 64 (slotTag d s)) :
    (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 42)) (.lit 1)).eval env =
      decide (wordOf d s 4 = 1) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, UnOp.apply, Sym.bytesOf, h, slotTag]
  have h8 : wordOf d s 8 < 2 ^ 64 := wordOf_lt_pow d s 8
  have h4 : wordOf d s 4 < 2 ^ 32 := wordOf_lt_pow d s 4
  rw [toNat_ofNat_lt h8, show 2 ^ (8 * 0) = 1 from rfl, Nat.div_one,
    show 2 ^ (8 * 4) = 2 ^ 32 from rfl, wordOf_mod]
  by_cases h1 : wordOf d s 4 = 1
  · rw [h1]; rfl
  · rw [decide_eq_false h1]
    simp only [low, Width.bits, beq_eq_false_iff_ne, ne_eq]
    intro he
    apply h1
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

end

/-! ## The claim's numbers -/

public section

variable [Host]

omit [Host] in
/-- A fold over no steps. (Stated over a generic `s`: the kernel's check of `s - s` on the claim's
product `start · chunk` recurses too deep.) -/
theorem fold_range'_self {β : Type} (op : β → β → β) (f : Nat → β) (a : β) (s : Nat) :
    fold op a ((List.range' s (s - s)).map f) = a := by
  rw [Nat.sub_self]
  rfl

omit [Host] in
theorem accOf_congr {g : Nat → BitVec 64} {q : Nat → BitVec 64} (h : ∀ j < 6, g (accIdx j) = q j) :
    accOf g = ofQ q := ofQ_congr h

omit [Host] in
theorem ofQ_zero : ofQ (fun _ ↦ 0) = uzero := rfl

namespace Cx

variable {x : Cx} (hx : x.Ok)
include hx

theorem g_start {g : Nat → BitVec 64} (hf : Fixed x.m0 80 g) : g 4 = BitVec.ofNat 64 x.c.start := by
  rw [show g 4 = reg x.m0 .rsi from hf.regs .rsi, ← hx.rsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem g_stop {g : Nat → BitVec 64} (hf : Fixed x.m0 80 g) : g 3 = BitVec.ofNat 64 x.c.stop := by
  rw [show g 3 = reg x.m0 .rdx from hf.regs .rdx, ← hx.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem stop_lt : x.c.stop < 2 ^ 64 := hx.rdx ▸ (reg x.m0 .rdx).isLt

theorem mul_lt {i : Nat} (hi : i ≤ x.c.stop) : i * x.M.chunk < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (hi.trans hx.claim.2.1)) hx.inv.steps

omit [Host] hx in
theorem accAt_start : x.accAt (x.c.start * x.M.chunk) = x.init :=
  fold_range'_self uxor x.stepV x.init _

end Cx

end

/-! ## From `__tls_get_addr`'s return to the first task -/

public section

variable [Host]

namespace Cx

variable {x : Cx} (hx : x.Ok) {k : Nat}
include hx

/-- The loops' cuts over `rs10`: their regions from the kept ghosts. -/
theorem regs_loop {c : Cut2} (hrs : c.rs = rs10) {g : Nat → BitVec 64} (hf : Fixed x.m0 80 g)
    (hv : VG x g) {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (x.fb, 88) ∧ (c.envAt k g d).regions[9]? = some (x.slot, 56) ∧
      (c.envAt k g d).regions[8]? = some (x.cell, 8) := by
  have h : (c.envAt k g d).regions = x.regs10 := regions_rs10 hx hrs hf hv
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

/-- **A leaf at a loop cut** (`c60`, `c76`, `c125`): the edge's ghosts from `35` on, its writes in
the frame and the accumulator. -/
theorem next {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {LB : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    {σ : List (Nat × Sym)} (hA : At2 k x.m0 80 x.Out NoH A P g st) (hPR : PR x g st.data)
    (h0 : (A.envAt k g st.data).regions[0]? = some (x.fb, 88))
    (h9 : (A.envAt k g st.data).regions[9]? = some (x.slot, 56))
    (hBrs : B.rs = rs10) (hBal : B.aliases = loopAl) (hBbd : B.bounds = [])
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOkF 18 σ A B 10 S limFS = true)
    (hcov : (A.dirty ++ limFS).all (covered σ [] A B) = true)
    (hσ : σ.all (fun q ↦ decide (35 ≤ q.1)) = true) (hL : LB (gOf σ (A.envAt k g st.data))) :
    At2 k x.m0 80 x.Out NoH B (PL x LB) (gOf σ (A.envAt k g st.data)) st' := by
  have hσ' : ∀ j, j < 35 → gOf σ (A.envAt k g st.data) j = g j := fun j hj ↦
    gOf_keep' fun q hq h ↦ by
      have := List.all_eq_true.mp hσ q hq
      simp only [decide_eq_true_eq] at this
      omega
  have hv' := vG_gOf hσ (env := A.envAt k g st.data) hPR.1
  have h26' : gOf σ (A.envAt k g st.data) 26 = x.tb + BitVec.ofNat 64 x.dtp :=
    (hσ' 26 (by decide)).trans hPR.2.1
  have hfix' := hA.fixed.of_low fun j hj ↦ hσ' j (by omega)
  obtain ⟨h0', h9', h8'⟩ := regs_loop hx (k := k) hBrs hfix' hv' (d := st'.data)
  refine hA.nextF (H' := NoH) (P' := PL x LB) (B := B) hm hpc hok
    (fresh2_none (by rw [hBrs]; decide)) (fun q hq ↦ ?_)
    (fun q hq ↦ by rw [hBbd] at hq; cases hq)
    (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcov (h.elim id False.elim)))
    ⟨PR.step hx rfl hPR h0 h9 (hm.kept_ro hA.wf) (fun q hq ↦ by
      simp only [limFS, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨rfl, by decide⟩
      · exact .inr ⟨rfl, le_refl _⟩) (hm.sameOutside_within hA.wf (writes_of_edgeOkF hok))
      hm.df hσ, hL⟩
  rw [hBal] at hq
  simp only [loopAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact cellA_eval hx h26' h8'
  · exact slotA_eval hv' h9'

/-- **From `__tls_get_addr`'s return to the first task**: the worker's accumulator full (its tag's
low four bytes `1`) or cleared (tag `1`, value zero), or a panic. -/
theorem edge14 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 80 x.Out NoH c14 (fun g d ↦ PR x g d ∧ VA x g) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtStop st' ∨ ∃ g', At2 k x.m0 80 x.Out NoH c60 (PL x (L60 x x.c.start)) g' st') st := by
  obtain ⟨hPR, hva⟩ := hA.p
  have hv := hPR.1
  have h26 := hPR.2.1
  obtain ⟨h0, h9, -⟩ := regs_loop hx (k := k) (c := c14) rfl hA.fixed hv (d := st.data)
  have hs := g_start hx hA.fixed
  have ht := g_stop hx hA.fixed
  have hlt := hx.claim.1
  have hsl : x.c.start < 2 ^ 64 := by have := stop_lt hx; omega
  have hult : (SBool.cmp .ult .W64 (.var 4) (.var 3)).eval (c14.envAt k g st.data) = true := by
    rw [cond_ult, eval_var, eval_var]
    show decide ((g 4).toNat < (g 3).toNat) = true
    rw [hs, ht, toNat_ofNat_lt hsl, toNat_ofNat_lt (stop_lt hx)]
    exact decide_eq_true hlt
  have htag := cond_tag (c14.envAt k g st.data) (d := x.m0.dmem) (s := x.slot) (hva 42 (by simp))
  have hg4 : g 4 = BitVec.ofNat 64 x.c.start := hs
  have h41 : r11S.eval (c14.envAt k g st.data) = BitVec.ofNat 64 (24 * x.M.chunk * x.c.start) := by
    simp only [r11S, eval_mul, eval_chunk24 (c14.envAt k g st.data) (hv 32 (by decide) (by decide) (by decide)),
      eval_var]
    show _ * g 4 = _
    rw [hs, ← BitVec.ofNat_mul]
  refine At2.walk hp hA w14 ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ ↦ .done _ (.inl ⟨_, by simp [stopEntries], hpc.1⟩),
      fun st' ⟨_, hc, _⟩ ↦ absurd hc.1 (by simp only [cond_not, hult]; decide),
      fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_),
      fun st' ⟨_, hc, _⟩ ↦ absurd hc.1 (by simp only [hult]; decide), trivial⟩
  · -- The accumulator cleared: tag `1`, value zero.
    have hnf : ¬ wordOf x.m0.dmem x.slot 4 = 1 := by simpa only [cond_not, htag, Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq] using hc.2.1
    refine ⟨_, next hx hA hPR h0 h9 rfl rfl rfl hm hpc ok_w14_clear.1 ok_w14_clear.2 (by decide)
      ⟨le_refl _, hlt, ?_, ?_, ?_, ?_⟩⟩
    · rw [gOf_given' (rfl : σClear.lookup 40 = _), eval_var]; exact hg4
    · rw [gOf_given' (rfl : σClear.lookup 41 = _)]; exact h41
    · rw [gOf_given' (rfl : σClear.lookup 42 = _), eval_lit, Cx.tag, ite_eq_right hnf]
    · rw [accAt_start, Cx.init, ite_eq_right hnf, ← ofQ_zero]
      refine accOf_congr fun j hj ↦ ?_
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (gOf_given' rfl).trans (eval_lit _ 0)
  · -- The accumulator full: tag and value as they were.
    have hf : wordOf x.m0.dmem x.slot 4 = 1 := by simpa only [cond_not, htag, Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq] using hc.2.1
    refine ⟨_, next hx hA hPR h0 h9 rfl rfl rfl hm hpc ok_w14_full.1 ok_w14_full.2 (by decide)
      ⟨le_refl _, hlt, ?_, ?_, ?_, ?_⟩⟩
    · rw [gOf_given' (rfl : σFull.lookup 40 = _), eval_var]; exact hg4
    · rw [gOf_given' (rfl : σFull.lookup 41 = _)]; exact h41
    · rw [gOf_keep' (by decide)]
      show g 42 = _
      rw [hva 42 (by simp), Cx.tag, ite_eq_left hf]
      rfl
    · rw [accAt_start, Cx.init, ite_eq_left hf]
      refine accOf_congr fun j hj ↦ ?_
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [gOf_keep' (by decide)]
        exact hva _ (by simp [accIdx, accIx])

end Cx

end

/-! ## A task's start -/

public section

variable [Host]

/-- An edge that gives no accumulator ghost keeps the accumulator. -/
theorem accOf_keep {σ : List (Nat × Sym)} {env : Env}
    (hσ : ∀ q ∈ σ, q.1 ≠ 46 ∧ q.1 ≠ 35 ∧ q.1 ≠ 36 ∧ q.1 ≠ 37 ∧ q.1 ≠ 38 ∧ q.1 ≠ 39) :
    accOf (gOf σ env) = accOf env.vars := by
  refine accOf_congr fun j hj ↦ gOf_keep' fun q hq h ↦ ?_
  have := hσ q hq
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [accIdx, accIx, List.getD_cons_zero, List.getD_cons_succ] at h <;> omega

namespace Cx

variable {x : Cx} (hx : x.Ok) {k : Nat}
include hx

omit [Host] hx in
theorem g_chunk {g : Nat → BitVec 64} (hv : VG x g) : g 32 = BitVec.ofNat 64 x.M.chunk :=
  hv 32 (by decide) (by decide) (by decide)

/-- **A task's start** (`.LBB270_6`): with no step (`chunk = 0`) to the next task or the
epilogue, else to its first step. -/
theorem edge60 (hp : Placed code k) {i : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 80 x.Out NoH c60 (PL x (L60 x i)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 80 x.Out NoH c60 (PL x (L60 x (i + 1))) g' st' ∨
      At2 k x.m0 80 x.Out NoH c76 (PL x (L76 x i (i * x.M.chunk))) g' st' ∨
      At2 k x.m0 80 x.Out NoH c125 (PL x (L125 x)) g' st') st := by
  obtain ⟨hPR, hsi, hil, h40, h41, h42, hacc⟩ := hA.p
  obtain ⟨h0, h9, -⟩ := regs_loop hx (k := k) (c := c60) rfl hA.fixed hPR.1 (d := st.data)
  have hch := g_chunk hPR.1
  have h3 := g_stop hx hA.fixed
  have hsl := stop_lt hx
  have hi0 : i * x.M.chunk < 2 ^ 64 := mul_lt hx (by omega)
  have hi1 : (i + 1) * x.M.chunk < 2 ^ 64 := mul_lt hx (by omega)
  have hsucc : (i + 1) * x.M.chunk = i * x.M.chunk + x.M.chunk := Nat.succ_mul _ _
  have e40 : (Sym.var 40).eval (c60.envAt k g st.data) = BitVec.ofNat 64 i := h40
  have e1 : i1S.eval (c60.envAt k g st.data) = BitVec.ofNat 64 (i + 1) := by
    rw [i1S, eval_add, e40, eval_lit, ← BitVec.ofNat_add]
  have hskip : (SBool.cmp .ult .W64 (.bin .mul .W64 (.var 40) (.var 32))
      (.bin .mul .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.var 32))).eval (c60.envAt k g st.data) =
      decide (0 < x.M.chunk) := by
    rw [cond_ult, eval_mul, eval_mul, show Sym.bin .add .W64 (.var 40) (.lit 1) = i1S from rfl, e1,
      e40, eval_var, show (c60.envAt k g st.data).vars 32 = g 32 from rfl, hch, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul,
      toNat_ofNat_lt hi0, toNat_ofNat_lt hi1, hsucc]
    exact decide_eq_decide.mpr (by omega)
  have hlast : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.var 3)).eval (c60.envAt k g st.data) =
      decide (i + 1 = x.c.stop) := by
    rw [cond_eq, show Sym.bin .add .W64 (.var 40) (.lit 1) = i1S from rfl, e1, eval_var,
      show (c60.envAt k g st.data).vars 3 = g 3 from rfl, h3]
    by_cases h : i + 1 = x.c.stop
    · rw [h]; simp
    · rw [decide_eq_false h]
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun he ↦ h (ofNat_inj (by omega) hsl he)
  have h41' : r11N.eval (c60.envAt k g st.data) = BitVec.ofNat 64 (24 * x.M.chunk * (i + 1)) := by
    rw [r11N, eval_add, eval_chunk24 (c60.envAt k g st.data) hch, eval_var, show (c60.envAt k g st.data).vars 41 = g 41 from rfl, h41,
      ← BitVec.ofNat_add]
    congr 1
    ring
  refine At2.walk hp hA w60 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- No step, the last task: the epilogue.
    have hl : i + 1 = x.c.stop := by simpa only [hlast, decide_eq_true_eq, decide_eq_false_iff_not] using hc.1
    have h0c : x.M.chunk = 0 := by simpa only [cond_not, hskip, Bool.not_eq_false', decide_eq_true_eq, Nat.pos_iff_ne_zero, ne_eq, Decidable.not_not, Bool.not_eq_true', decide_eq_false_iff_not] using hc.2.1
    refine .done _ ⟨_, .inr (.inr (next hx hA hPR h0 h9 rfl rfl rfl hm hpc ok_w60_end.1
      ok_w60_end.2 (by decide) ⟨h42, ?_⟩))⟩
    show accOf g = _
    rw [hacc, h0c, Nat.mul_zero, Nat.mul_zero]
  · -- No step: the next task.
    have hl : ¬ i + 1 = x.c.stop := by simpa only [hlast, decide_eq_true_eq, decide_eq_false_iff_not] using hc.1
    have h0c : x.M.chunk = 0 := by simpa only [cond_not, hskip, Bool.not_eq_false', decide_eq_true_eq, Nat.pos_iff_ne_zero, ne_eq, Decidable.not_not, Bool.not_eq_true', decide_eq_false_iff_not] using hc.2.1
    refine .done _ ⟨_, .inl (next hx hA hPR h0 h9 rfl rfl rfl hm hpc ok_w60_skip.1
      ok_w60_skip.2 (by decide) ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩)⟩
    · rw [gOf_given' (rfl : σSkip.lookup 40 = _)]; exact e1
    · rw [gOf_given' (rfl : σSkip.lookup 41 = _)]; exact h41'
    · rw [gOf_keep' (by decide)]; exact h42
    · rw [accOf_keep (by decide)]
      show accOf g = _
      rw [hacc, h0c, Nat.mul_zero, Nat.mul_zero]
  · -- The task's first step.
    have hpos : 0 < x.M.chunk := by simpa only [cond_not, hskip, Bool.not_eq_false', decide_eq_true_eq] using hc.1
    refine .done _ ⟨_, .inr (.inl (next hx hA hPR h0 h9 rfl rfl rfl hm hpc ok_w60_inner.1
      ok_w60_inner.2 (by decide) ⟨hsi, hil, le_refl _, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))⟩
    · rw [gOf_given' (rfl : σInner.lookup 40 = _)]; exact e1
    · rw [gOf_keep' (by decide)]; exact h41
    · rw [gOf_given' (rfl : σInner.lookup 43 = _), eval_mul, e40, eval_var,
        show (c60.envAt k g st.data).vars 32 = g 32 from rfl, hch, ← BitVec.ofNat_mul]
    · rw [gOf_given' (rfl : σInner.lookup 44 = _), eval_var, show (c60.envAt k g st.data).vars 32 = g 32 from rfl, hch,
        hsucc, Nat.add_sub_cancel_left]
    · rw [gOf_given' (rfl : σInner.lookup 45 = _), eval_var, show (c60.envAt k g st.data).vars 41 = g 41 from rfl, h41]
      congr 1
      ring
    · rw [gOf_keep' (by decide)]; exact h42
    · rw [accOf_keep (by decide)]; exact hacc

end Cx

end

/-! ## A step -/

public section

variable [Host]

omit [Host] in
/-- A byte `o + j` of `N` bytes from `a`. -/
theorem inRange_sub {a p : BitVec 64} {o n N : Nat} (ho : o + n ≤ N)
    (h : InRange (a + BitVec.ofNat 64 o) n p) : InRange a N p := by
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange h
  rw [add_add]
  exact inRange_of_lt _ (by omega)

namespace Cx

variable {x : Cx} (hx : x.Ok) {k : Nat}
include hx

/-- The regions of `c82`. -/
theorem regions_rs12 {c : Cut2} (hrs : c.rs = rs12) {g : Nat → BitVec 64} (hf : Fixed x.m0 80 g)
    (hv : VG x g) : c.regions g = x.regs10 ++ [(g 47, 24), (g 48, 24)] := by
  have h := regions_rs10 hx (c := { c with rs := rs10 }) rfl hf hv
  unfold Cut.regions at h ⊢
  rw [hrs, rs12, List.map_append]
  exact congrArg (· ++ _) h

omit [Host] hx in
theorem accAt_succ {t : Nat} (h : x.c.start * x.M.chunk ≤ t) :
    x.accAt (t + 1) = uxor (x.accAt t) (x.stepV t) := by
  unfold Cx.accAt
  rw [show t + 1 - x.c.start * x.M.chunk = (t - x.c.start * x.M.chunk) + 1 by omega,
    List.range'_concat, List.map_append, fold_append]
  simp only [List.map_cons, List.map_nil, fold, List.foldl_cons, List.foldl_nil]
  congr 2
  omega

/-- A job's 24 bytes from `a`, each the job reads: apart from the frame and the accumulator, no
outer memory, data memory at the entry. -/
theorem elem_ok {a : BitVec 64} (hR : ∀ i < 24, VRd x.E x.M (a + BitVec.ofNat 64 i)) :
    Apart a 24 x.fb 88 ∧ Apart a 24 x.slot 56 ∧ ∀ i < 24, ¬ x.Out (a + BitVec.ofNat 64 i) :=
  ⟨apart_of_bytes (by decide) (by decide) fun i hi hin ↦
      hx.J _ (frame_scratch hx hi) (.inl (.inl (by
        obtain ⟨j, hj, he⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hin
        rw [he]; exact hR j hj))),
    apart_of_bytes (by decide) (by decide) fun i hi hin ↦ by
      obtain ⟨j, hj, he⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hin
      exact hx.inv.slotsApart _ (slot_buf hx (inRange_of_lt _ hi)) (he ▸ hR j hj),
    fun i hi ↦ job_notOut hx (.inl (.inl (hR i hi)))⟩

omit hx in
theorem eq_vrd {t : Nat} (ht : t < x.M.eqLen) :
    ∀ i < 24, VRd x.E x.M (x.E.eq + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 i) := fun i hi ↦
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    (inRange_sub (o := 24 * t) (n := 24) (by omega) (inRange_of_lt _ hi))))))))))

omit hx in
theorem sums_vrd {t : Nat} (ht : t < x.M.sumsLen) :
    ∀ i < 24, VRd x.E x.M (x.E.sums + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 i) := fun i hi ↦
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (inRange_sub (o := 48 * t) (n := 24) (by omega) (inRange_of_lt _ hi))))))))))

theorem eq_noWrap {t : Nat} (ht : t < x.M.eqLen) : NoWrap (x.E.eq + BitVec.ofNat 64 (24 * t)) 24 := by
  have h := hx.inv.noWrap.2.2.2.2.2.2.2.2.1
  unfold NoWrap at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem sums_noWrap {t : Nat} (ht : t < x.M.sumsLen) :
    NoWrap (x.E.sums + BitVec.ofNat 64 (48 * t)) 24 := by
  have h := hx.inv.noWrap.2.2.2.2.2.2.2.2.2.1
  unfold NoWrap at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **`eq[t]` and `sums[t]`, the regions `c82` adds** (`10`, `11`, read-only). -/
theorem fresh_elem {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed x.m0 80 g) (hv : VG x g)
    (hk : Kept x.m0.dmem d.dmem) {t : Nat} (hte : t < x.M.eqLen) (hts : t < x.M.sumsLen)
    (h47 : g 47 = x.E.eq + BitVec.ofNat 64 (24 * t))
    (h48 : g 48 = x.E.sums + BitVec.ofNat 64 (48 * t)) : Fresh2 x.m0 d x.Out c82 g 10 := by
  have hreg := regions_rs12 hx (c := c82) rfl hf hv
  intro r hr b n hb
  rw [hreg] at hb
  have hr' : r = 10 ∨ r = 11 := by
    have := (List.getElem?_eq_some_iff.mp hb).1
    simp [regs10] at this
    omega
  -- The two regions: the bytes the job reads, data memory, not wrapping.
  have key : ∀ {a : BitVec 64}, (∀ i < 24, VRd x.E x.M (a + BitVec.ofNat 64 i)) →
      Mapped x.m0.dmem a 24 → NoWrap a 24 → b = a → n = 24 →
      Mapped d.dmem b n ∧ NoWrap b n ∧
      (∀ r2 b2 n2, r2 ≠ r → (c82.regions g)[r2]? = some (b2, n2) → (r ∉ c82.ro ∨ r2 ∉ c82.ro) →
        Apart b n b2 n2) ∧
      (r ∉ c82.born → ∀ i < n, ¬x.Out (b + BitVec.ofNat 64 i)) ∧
      (r ∈ c82.born → ∀ i < n, x.Out (b + BitVec.ofNat 64 i) ∨
        x.m0.dmem.get? (b + BitVec.ofNat 64 i) = none) := fun {a} hR hm hnw hba hn ↦ by
    subst hba hn
    obtain ⟨hfr, hsl, hout⟩ := elem_ok hx hR
    refine ⟨fun i hi ↦ hk _ (hm i hi), hnw, fun r2 b2 n2 hne h2 hro ↦ ?_, fun _ ↦ hout,
      fun h ↦ by cases h⟩
    rw [hreg] at h2
    have hro' : r2 ∉ c82.ro := by
      rcases hro with h | h
      · exact absurd (by rcases hr' with rfl | rfl <;> decide) h
      · exact h
    have hr2 : r2 = 0 ∨ r2 = 9 := by
      have := (List.getElem?_eq_some_iff.mp h2).1
      simp only [regs10, List.length_append, List.length_cons, List.length_nil] at this
      have hro'' : r2 ∉ ro12 := hro'
      simp only [ro12, ro9, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hro''
      omega
    rcases hr2 with rfl | rfl
    · cases h2; exact hfr
    · cases h2; exact hsl
  rcases hr' with rfl | rfl
  · refine key (eq_vrd hte) ?_ (eq_noWrap hx hte) (by cases hb; exact h47) (by cases hb; rfl)
    exact mapped_of_words (hx.inv.eq t hte)
  · refine key (sums_vrd hts) ?_ (sums_noWrap hx hts) (by cases hb; exact h48) (by cases hb; rfl)
    exact mapped_of_words (hx.inv.sums t hts)

/-- **A step's bound checks** (`.LBB270_8`): a panic, or past them to `c82`. -/
theorem edge76 (hp : Placed code k) {i t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 80 x.Out NoH c76 (PL x (L76 x i t)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k x.m0 80 x.Out NoH c82 (PL x (L82 x i t)) g' st') st := by
  obtain ⟨hPR, hL⟩ := hA.p
  obtain ⟨hsi, hil, hti, hti1, h40, h41, h43, h44, h45, h42, hacc⟩ := hL
  obtain ⟨h0, h9, -⟩ := regs_loop hx (k := k) (c := c76) rfl hA.fixed hPR.1 (d := st.data)
  have hv := hPR.1
  have htl : t < 2 ^ 64 := Nat.lt_trans hti1 (mul_lt hx (by omega))
  have hel : x.M.eqLen < 2 ^ 64 := by
    have := hx.inv.noWrap.2.2.2.2.2.2.2.2.1; unfold NoWrap at this; omega
  have hsl : x.M.sumsLen < 2 ^ 64 := by
    have := hx.inv.noWrap.2.2.2.2.2.2.2.2.2.1; unfold NoWrap at this; omega
  have h31 : g 31 = BitVec.ofNat 64 x.M.eqLen := hv 31 (by decide) (by decide) (by decide)
  have h34 : g 34 = BitVec.ofNat 64 x.M.sumsLen := hv 34 (by decide) (by decide) (by decide)
  have hk : Kept x.m0.dmem st.data.dmem := hA.kept
  refine At2.walk hp hA w76 ⟨rfl, trivial, trivial, trivial⟩ ⟨fun st' ⟨_, _, hpc⟩ ↦
      .done _ (.inl ⟨_, by simp [stopEntries], hpc.1⟩), fun st' ⟨hm, _, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `sums`' bound's panic, through `c143`.
    have hB := hA.nextF (H' := NoH) (P' := fun _ _ ↦ True) (B := c143) hm hpc ok_w76_143.1
      (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_w76_143.2 (h.elim id False.elim)))
      trivial
    exact (At2.walk hp hB w143 ⟨rfl, trivial⟩
      ⟨fun st'' ⟨_, _, hpc⟩ ↦ .done _ (.inl ⟨_, by simp [stopEntries], hpc.1⟩), trivial⟩)
  · -- Past the checks: `t` below both lengths.
    have hts : t < x.M.sumsLen := by
      have := hc.1
      simp only [cond_not, cond_ult, eval_var, Bool.not_eq_false'] at this
      have h' := of_decide_eq_true this
      change (g 43).toNat < (g 34).toNat at h'
      rwa [h43, h34, toNat_ofNat_lt htl, toNat_ofNat_lt hsl] at h'
    have hte : t < x.M.eqLen := by
      have := hc.2.1
      simp only [cond_not, cond_ult, eval_var, Bool.not_eq_false'] at this
      have h' := of_decide_eq_true this
      change (g 43).toNat < (g 31).toNat at h'
      rwa [h43, h31, toNat_ofNat_lt htl, toNat_ofNat_lt hel] at h'
    have hσ' : ∀ j, j < 47 → gOf σElem (c76.envAt k g st.data) j = g j := fun j hj ↦ gOf_keep' fun q hq h ↦ by
      simp only [σElem, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp at h <;> omega
    have h30 : g 30 = x.E.eq := hv 30 (by decide) (by decide) (by decide)
    have h33 : g 33 = x.E.sums := hv 33 (by decide) (by decide) (by decide)
    have h47 : gOf σElem (c76.envAt k g st.data) 47 = x.E.eq + BitVec.ofNat 64 (24 * t) := by
      rw [gOf_given' (rfl : σElem.lookup 47 = _), eqA, eval_add, eval_var, eval_var]
      change g 30 + g 45 = _
      rw [h30, h45]
    have h48 : gOf σElem (c76.envAt k g st.data) 48 = x.E.sums + BitVec.ofNat 64 (48 * t) := by
      rw [gOf_given' (rfl : σElem.lookup 48 = _), sumsA, eval_add, eval_mul, eval_var, eval_var,
        eval_lit]
      change g 33 + g 45 * _ = _
      rw [h33, h45, ← BitVec.ofNat_mul]
      congr 2
      ring
    have hv' : VG x (gOf σElem (c76.envAt k g st.data)) := vG_gOf (by decide) hv
    have hfix' := hA.fixed.of_low fun j hj ↦ hσ' j (by omega)
    have hreg' := regions_rs12 hx (c := c82) rfl hfix' hv'
    refine .done _ (.inr ⟨_, hA.nextF (H' := NoH) (P' := PL x (L82 x i t)) (B := c82) hm hpc
      ok_w76.1 (fresh_elem hx hfix' hv' (hk.trans (hm.kept_ro hA.wf)) hte hts h47 h48)
      (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
      (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_w76.2 (h.elim id False.elim)))
      ⟨PR.step hx rfl hPR h0 h9 (hm.kept_ro hA.wf) (fun q hq ↦ by
          simp only [limFS, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact .inl ⟨rfl, by decide⟩
          · exact .inr ⟨rfl, le_refl _⟩) (hm.sameOutside_within hA.wf (writes_of_edgeOkF ok_w76.1))
          hm.df (by decide),
        ⟨⟨hsi, hil, hti, hti1, (hσ' 40 (by decide)).trans h40, (hσ' 41 (by decide)).trans h41,
          (hσ' 43 (by decide)).trans h43, (hσ' 44 (by decide)).trans h44,
          (hσ' 45 (by decide)).trans h45, (hσ' 42 (by decide)).trans h42,
          (accOf_keep (by decide)).trans hacc⟩, hte, hts, h47, h48⟩⟩⟩)
    have hb : ∀ r, (c82.envAt k (gOf σElem (c76.envAt k g st.data)) st'.data).base r =
        (((x.regs10 ++ [(gOf σElem (c76.envAt k g st.data) 47, 24), (gOf σElem (c76.envAt k g st.data) 48, 24)])[r]?).map (·.1)).getD 0 :=
      fun r ↦ by
        show (((c82.regions (gOf σElem (c76.envAt k g st.data)))[r]?).map (·.1)).getD 0 = _
        rw [hreg']
    simp only [c82, c76, c60, loopAl, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact cellA_eval hx ((hσ' 26 (by decide)).trans hPR.2.1)
        (by rw [show (c82.envAt k (gOf σElem (c76.envAt k g st.data)) st'.data).regions = _ from hreg']; rfl)
    · exact slotA_eval hv' (by rw [show (c82.envAt k (gOf σElem (c76.envAt k g st.data)) st'.data).regions = _ from hreg']; rfl)
    · show eqA.eval _ = _
      rw [hb, eqA, eval_add, eval_var, eval_var, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
      change gOf σElem (c76.envAt k g st.data) 30 + gOf σElem (c76.envAt k g st.data) 45 = _
      rw [hσ' 30 (by decide), hσ' 45 (by decide), h30, h45, ← h47]
      rfl
    · show sumsA.eval _ = _
      rw [hb, sumsA, eval_add, eval_mul, eval_var, eval_var, eval_lit,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      change gOf σElem (c76.envAt k g st.data) 33 + gOf σElem (c76.envAt k g st.data) 45 * _ = _
      rw [hσ' 33 (by decide), hσ' 45 (by decide), h33, h45, ← BitVec.ofNat_mul,
        show 24 * t * 2 = 48 * t by ring, ← h48]
      rfl

end Cx

end

end ProverX64V3Clmul.KeccakGkr.Prove.VTramp
