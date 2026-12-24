module

public import ProverAsm.Commit.X64.Keep.PlanArith
public import ProverAsm.Model.Ntt.Drivers.Plan

/-!
# `transform`'s plan: the values its walks leave, and their arithmetic

From `c66` to `c430` `transform` computes `Plan::new(log_d, num_ntts, start)` (`ProverAsm.Model.Ntt.Plan.new`)
into the ghosts of `Ntt.Transform.Cuts`; at `c842` it computes the defer flag. The symbolic values the walks leave
are named here (the walks' modules check them against their leaves: a walk's states are not exposed), and
each is evaluated to its number, as `Keep.PlanArith` does for `commit_keeping`'s copy of the plan:

| ghost | value | leaves | evaluation |
| --- | --- | --- | --- |
| `22` | the deep pass's layers (`deepFit`) | `σ106` of `w66`, `w83`, `w98a`, `w98b` | `fit_eval`, `fit_of_lt`, `deepFit_*` |
| `23` | `par_log` | `σ140` of `w106` | `par_eval` |
| `24` | `L2_WORDS / num_ntts` | `σ157` of `w140` | (the division's quotient) |
| `25`, `26` | `max(par_log, log_d ∸ deep)`, `deep_start` | `σ157` of `w140` | `g25_eval`, `g26_eval` |
| `27` | `max_g` | `σ180` of `w157` | `g27_eval` |
| `40` | the defer flag, RBP's low byte | `σ926` of `w842`, `w1010a`, `w975a`, `w1010b`, `w975b` | `rbp_low` |

`TOPOLOGY` is region `5` here, `log_d` ghost `21`: `par_eval` takes `Keep.par_eval` across the environment that
reads them as `commit_keeping`'s region `1` and ghost `37` (`envK`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Commit.X64.Keep (ult_nat eq_nat sub_nat bsr_nat lt64)
open ProverAsm.Model.Ntt (fit l2Words l3Words parLog Plan)

set_option Elab.async false

@[expose] public section

/-! ## The symbolic values -/

/-- `max(a, b)` (`cmp; cmova`). -/
def maxS (a b : Sym) : Sym := .ite (.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))) a b

/-- `log_d ∸ deep` (ghosts `21`, `22`). -/
def subDS : Sym := .ite (.cmp .ult .W64 (.var 21) (.var 22)) (.lit 0) (.bin .sub .W64 (.var 21) (.var 22))

/-- `max(par_log, log_d ∸ deep)`, ghost `25`. -/
def g25S : Sym := maxS (.var 23) subDS

/-- `deep_start`, `max(start, g25)`, ghost `26`. -/
def g26S : Sym := maxS (.var 2) g25S

/-- `max(q, 2)` (`cmp $3; cmovae`). -/
def max2S (q : Sym) : Sym := .ite (.not (.cmp .ult .W64 q (.lit 3))) q (.lit 2)

/-- `fit`: `bsr max(q, 2)`, `fb` kept on a zero source. -/
def fitS (q fb : Sym) : Sym := .ite (.cmp .eq .W64 (max2S q) (.lit 0)) fb (.un .bsr .W64 (max2S q))

/-- `TOPOLOGY`'s thread count (region `5`), both orders the code adds them in. -/
def topoS : Sym := .bin .add .W64 (.load 5 0 8) (.load 5 8 8)
def topoS' : Sym := .bin .add .W64 (.load 5 8 8) (.load 5 0 8)

/-- `num_threads().next_power_of_two()`. -/
def npoS : Sym :=
  .ite (.not (.cmp .ult .W64 topoS (.lit 2)))
    (.bin .add .W64 (.bin .shr .W64 (.lit 18446744073709551615) (.un .clz .W64 (.bin .sub .W64 topoS' (.lit 1))))
      (.lit 1))
    (.lit 1)

/-- `log_d - 8`. -/
def n8S : Sym := .bin .add .W64 (.var 21) (.lit 18446744073709551608)

/-- `par_log` from `2^12` rows on: `min(tzcnt npo, log_d - 8)`, ghost `23`. -/
def parS : Sym := .ite (.cmp .ult .W64 n8S (.un .ctz .W64 npoS)) n8S (.un .ctz .W64 npoS)

/-- A flag byte: `1` if `b`, else `0`. -/
def flagS (b : SBool) : Sym := .ite b (.lit 1) (.lit 0)

/-- `x` with its low byte the flag `b` (`setcc`). -/
def setS (x : Sym) (b : SBool) : Sym := .bin .merge .W8 x (flagS b)

/-- `x`'s low byte anded with `y`'s (`andb`). -/
def andbS (x y : Sym) : Sym := .bin .merge .W8 x (.bin .and .W8 x y)

/-- The source's tag `Replicas` (ghost `34`, `0`). -/
def tag0B : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 34) (.var 34)) (.lit 0)

/-- `deep_start ≠ 0`. -/
def nz26B : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (.var 26) (.var 26)) (.lit 0))

/-- `deep_start < log_d`. -/
def lt26B : SBool := .and (.not (.cmp .ult .W64 (.var 21) (.var 26))) (.not (.cmp .eq .W64 (.var 21) (.var 26)))

/-- **The defer flag**, RBP at `c926` and `c1022`: `Replicas ∧ 0 < deep_start ∧ deep_start < log_d`. -/
def rbpS : Sym :=
  andbS (setS (.var 21) tag0B) (andbS (setS (.reg .rcx) nz26B) (setS (.reg .rax) lt26B))

/-! ## The plan's numbers -/

/-- The deep pass's layers, `deep_start`'s `deep`: one L3 sub-block if every layer fits one, else one L2
sub-block. -/
def deepFit (logD numNtts start : Nat) : Nat :=
  if logD - start ≤ fit l3Words numNtts then fit l3Words numNtts else fit l2Words numNtts

/-- `Plan::new`'s `deep_start` from its parts. -/
theorem deepStart_eq (threads logD numNtts start : Nat) :
    (Plan.new threads logD numNtts start).deepStart =
      max (max (logD - deepFit logD numNtts start) (parLog threads logD)) start := rfl

/-- `fit` of a budget below a row: `1`. -/
theorem fit_of_lt {w n : Nat} (h : w < n) : fit w n = 1 := by
  simp [fit, Nat.div_eq_of_lt h]

/-- `fit` is at most `18` on a budget of at most `2^18` words. -/
theorem fit_lt {w n : Nat} (hw : w ≤ 2 ^ 18) : fit w n < 19 := by
  unfold fit
  have : max (w / n) 2 < 2 ^ 19 :=
    Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega), by decide⟩
  exact (Nat.log2_lt (by omega)).mpr this

theorem deepFit_of_le {logD numNtts start : Nat} (h : logD - start ≤ fit l3Words numNtts) :
    deepFit logD numNtts start = fit l3Words numNtts := ite_eq_left_iff.mpr fun h' ↦ absurd h h'

theorem deepFit_of_gt {logD numNtts start : Nat} (h : fit l3Words numNtts < logD - start) :
    deepFit logD numNtts start = fit l2Words numNtts := ite_eq_right_iff.mpr fun h' ↦ absurd h' (by omega)

theorem deepFit_lt (logD numNtts start : Nat) : deepFit logD numNtts start < 19 := by
  unfold deepFit
  split
  · exact fit_lt (by decide)
  · exact fit_lt (by decide)

/-- The quotient `L2_WORDS / num_ntts` is `0` past `L2_WORDS` rows: ghost `24` where the code does not divide. -/
theorem l2_div_of_lt {n : Nat} (h : l2Words < n) : l2Words / n = 0 := Nat.div_eq_of_lt h

/-- `par_log` below `2^12` rows: `0`. -/
theorem parLog_of_lt {T N : Nat} (h : N < 12) : parLog T N = 0 := by
  simp [parLog, show ¬ 12 ≤ N by omega]

section
variable [Kraken.Labels] {env : Env}

/-- **`fit`**, from the quotient `x` (`budget / num_ntts`). -/
theorem fit_eval {q fb : Sym} {x : Nat} (hq : q.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    (fitS q fb).eval env = BitVec.ofNat 64 (Nat.log2 (max x 2)) := by
  have hm : (max2S q).eval env = BitVec.ofNat 64 (max x 2) := by
    simp only [max2S, Sym.eval, SBool.eval, hq, ult_nat hx (show 3 < 2 ^ 64 by decide)]
    by_cases h : x < 3
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      congr 1
      omega
    · simp only [h, decide_false, Bool.not_false, ite_true]
      congr 1
      omega
  have hlt : max x 2 < 2 ^ 64 := Nat.max_lt.mpr ⟨hx, by decide⟩
  simp only [fitS, Sym.eval, SBool.eval, hm, eq_nat hlt (show 0 < 2 ^ 64 by decide),
    show ¬ max x 2 = 0 by omega, decide_false, Bool.false_eq_true, ite_false]
  exact bsr_nat (by omega) hlt

/-- **`fit budget num_ntts`** from its quotient ghost. -/
theorem fit_eval' {q fb : Sym} {w n : Nat} (hq : q.eval env = BitVec.ofNat 64 (w / n)) (hw : w < 2 ^ 64) :
    (fitS q fb).eval env = BitVec.ofNat 64 (fit w n) :=
  fit_eval hq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hw)

/-- `max(a, b)`. -/
theorem max_eval {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (maxS a b).eval env = BitVec.ofNat 64 (max x y) := by
  simp only [maxS, Sym.eval, SBool.eval, ha, hb, ult_nat hx hy, eq_nat hx hy]
  by_cases h : y < x
  · simp [show ¬ x < y by omega, show ¬ x = y by omega, Nat.max_eq_left (Nat.le_of_lt h)]
  · by_cases h' : x = y
    · simp [h']
    · simp [show x < y by omega, h', Nat.max_eq_right (by omega : x ≤ y)]

section
variable {N deep par start : Nat}

/-- `log_d ∸ deep`. -/
theorem subD_eval (h21 : env.vars 21 = BitVec.ofNat 64 N) (h22 : env.vars 22 = BitVec.ofNat 64 deep)
    (hN : N < 2 ^ 64) (hd : deep < 2 ^ 64) : subDS.eval env = BitVec.ofNat 64 (N - deep) := by
  simp only [subDS, Sym.eval, SBool.eval, h21, h22, ult_nat hN hd]
  by_cases h : N < deep
  · simp only [h, decide_true, ite_true]
    rw [show N - deep = 0 by omega]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    exact sub_nat (by omega) hN

/-- **Ghost `25`**: `max(par_log, log_d ∸ deep)`. -/
theorem g25_eval (h21 : env.vars 21 = BitVec.ofNat 64 N) (h22 : env.vars 22 = BitVec.ofNat 64 deep)
    (h23 : env.vars 23 = BitVec.ofNat 64 par) (hN : N < 2 ^ 64) (hd : deep < 2 ^ 64) (hp : par < 2 ^ 64) :
    g25S.eval env = BitVec.ofNat 64 (max par (N - deep)) :=
  max_eval h23 (subD_eval h21 h22 hN hd) hp (by omega)

/-- **Ghost `26`, `deep_start`**: `max(start, par_log, log_d ∸ deep)`. -/
theorem g26_eval (h2 : env.vars 2 = BitVec.ofNat 64 start) (h21 : env.vars 21 = BitVec.ofNat 64 N)
    (h22 : env.vars 22 = BitVec.ofNat 64 deep) (h23 : env.vars 23 = BitVec.ofNat 64 par) (hs : start < 2 ^ 64)
    (hN : N < 2 ^ 64) (hd : deep < 2 ^ 64) (hp : par < 2 ^ 64) :
    g26S.eval env = BitVec.ofNat 64 (max (max (N - deep) par) start) := by
  rw [g26S, max_eval (a := .var 2) (b := g25S) h2 (g25_eval h21 h22 h23 hN hd hp) hs (Nat.max_lt.mpr ⟨hp, by omega⟩)]
  congr 1
  omega

end

/-- **Ghost `26` is `Plan::new`'s `deep_start`**, for ghosts `22`, `23` the plan's `deep` and `par_log`. -/
theorem g26_plan {T N numNtts start : Nat} (h2 : env.vars 2 = BitVec.ofNat 64 start)
    (h21 : env.vars 21 = BitVec.ofNat 64 N) (h22 : env.vars 22 = BitVec.ofNat 64 (deepFit N numNtts start))
    (h23 : env.vars 23 = BitVec.ofNat 64 (parLog T N)) (hs : start < 2 ^ 64) (hN : N ≤ 63) :
    g26S.eval env = BitVec.ofNat 64 (Plan.new T N numNtts start).deepStart := by
  have hp : parLog T N < 2 ^ 64 := by
    unfold parLog
    split <;> omega
  rw [g26_eval h2 h21 h22 h23 hs (lt64 (by omega)) (lt64 (by have := deepFit_lt N numNtts start; omega)) hp,
    deepStart_eq]

/-- **Ghost `27`, `max_g`**: `fit L2_WORDS num_ntts`, from ghost `24`, `L2_WORDS / num_ntts` (`0` when the code
does not divide: `num_ntts > L2_WORDS`). -/
theorem g27_eval {T N numNtts start : Nat} (h24 : env.vars 24 = BitVec.ofNat 64 (l2Words / numNtts)) :
    (fitS (.var 24) (.var 24)).eval env = BitVec.ofNat 64 (Plan.new T N numNtts start).maxG :=
  fit_eval' (q := .var 24) h24 (by decide)

/-! ### `par_log` -/

/-- The environment that reads region `5` and ghost `21` as `commit_keeping`'s plan reads region `1` and ghost
`37`. -/
def envK (env : Env) : Env := { env with regions := [(0, 0), (env.base 5, 0)], vars := fun _ => env.vars 21 }

theorem npo_envK : npoS.eval env = ProverAsm.Commit.X64.Keep.npoS.eval (envK env) := rfl

theorem par_envK : parS.eval env = ProverAsm.Commit.X64.Keep.parS.eval (envK env) := rfl

/-- **Ghost `23`, `par_log`**, from `2^12` rows on, for a thread count `perf + eff` whose power of two is below
`2^64` (else the code panics, `w106`'s stop at 1538). -/
theorem par_eval {perf eff N : Nat} (h0 : env.load 5 0 8 = BitVec.ofNat 64 perf)
    (h8 : env.load 5 8 8 = BitVec.ofNat 64 eff) (h1 : 1 ≤ perf + eff) (hT : perf + eff < 2 ^ 64)
    (h21 : env.vars 21 = BitVec.ofNat 64 N) (h12 : 12 ≤ N) (hN : N < 64) (hnz : npoS.eval env ≠ 0#64) :
    parS.eval env = BitVec.ofNat 64 (parLog (perf + eff) N) := by
  rw [par_envK]
  exact ProverAsm.Commit.X64.Keep.par_eval h0 h8 h1 hT h21 h12 hN (by rwa [← npo_envK])

/-! ### The defer flag -/

theorem flag_low {b : SBool} : low .W8 ((flagS b).eval env) = if b.eval env then 1#8 else 0#8 := by
  simp only [flagS, Sym.eval]
  split <;> rfl

theorem set_low {x : Sym} {b : SBool} : low .W8 ((setS x b).eval env) = if b.eval env then 1#8 else 0#8 := by
  simp only [setS, Sym.eval]
  rw [show ∀ a b : BitVec 64, low .W8 (BinOp.apply .merge .W8 a b) = low .W8 b from
    ProverAsm.Commit.X64.Keep.low8_merge, flag_low]

theorem andb_low {x y : Sym} : low .W8 ((andbS x y).eval env) = low .W8 (x.eval env) &&& low .W8 (y.eval env) := by
  simp only [andbS, Sym.eval]
  rw [show ∀ a b : BitVec 64, low .W8 (BinOp.apply .merge .W8 a b) = low .W8 b from
    ProverAsm.Commit.X64.Keep.low8_merge]
  show BitVec.setWidth 8 (BitVec.setWidth 64 (low .W8 (x.eval env) &&& low .W8 (y.eval env))) = _
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

/-- `deep_start ≠ 0` (`nz26B`) for `deep_start` below `2^64`. -/
theorem nz26_eval {ds : Nat} (h26 : env.vars 26 = BitVec.ofNat 64 ds) (hd : ds < 2 ^ 64) :
    nz26B.eval env = decide (0 < ds) := by
  simp only [nz26B, SBool.eval, Sym.eval, h26]
  rw [show BinOp.apply .and .W64 (BitVec.ofNat 64 ds) (BitVec.ofNat 64 ds) = BitVec.ofNat 64 ds by
    simp [BinOp.apply, low, ext], eq_nat hd (show 0 < 2 ^ 64 by decide)]
  by_cases h : ds = 0
  · simp [h]
  · simp [h]
    omega

/-- `deep_start < log_d` (`lt26B`) for both below `2^64`. -/
theorem lt26_eval {N ds : Nat} (h21 : env.vars 21 = BitVec.ofNat 64 N) (h26 : env.vars 26 = BitVec.ofNat 64 ds)
    (hN : N < 2 ^ 64) (hd : ds < 2 ^ 64) : lt26B.eval env = decide (ds < N) := by
  simp only [lt26B, SBool.eval, Sym.eval, h21, h26, ult_nat hN hd, eq_nat hN hd]
  by_cases h : ds < N
  · simp [h, show ¬ N < ds by omega, show ¬ N = ds by omega]
  · by_cases h' : N = ds
    · simp [h']
    · simp [h, h']
      omega

/-- **The defer flag's byte**: `1` exactly when the source's tag (ghost `34`) is `0`, `Replicas`, and
`0 < deep_start < log_d` (`Plan::fuses_rows`). -/
theorem rbp_low {N ds : Nat} (h21 : env.vars 21 = BitVec.ofNat 64 N) (h26 : env.vars 26 = BitVec.ofNat 64 ds)
    (hN : N < 2 ^ 64) (hd : ds < 2 ^ 64) :
    (rbpS.eval env).toNat % 256 = if env.vars 34 = 0#64 ∧ 0 < ds ∧ ds < N then 1 else 0 := by
  have hl : ∀ x : BitVec 64, x.toNat % 256 = (low .W8 x).toNat := fun x ↦ by
    simp [low, BitVec.toNat_setWidth]
  have ht : tag0B.eval env = decide (env.vars 34 = 0#64) := by
    simp only [tag0B, SBool.eval, Sym.eval]
    rw [show BinOp.apply .and .W64 (env.vars 34) (env.vars 34) = env.vars 34 by
      simp [BinOp.apply, low, ext], show BitVec.ofNat 64 0 = 0#64 from rfl]
    simp only [CmpOp.apply, low, BitVec.setWidth_eq]
    by_cases h : env.vars 34 = 0#64 <;> simp [h]
  have hz := nz26_eval h26 hd
  have hlt := lt26_eval h21 h26 hN hd
  rw [hl, rbpS, andb_low, andb_low, set_low, set_low, set_low, ht, hz, hlt]
  by_cases ht0 : env.vars 34 = 0#64 <;> by_cases h0 : 0 < ds <;> by_cases h1 : ds < N <;> simp [ht0, h0, h1]

end

end

end ProverX64V3Clmul.Ntt.Transform
