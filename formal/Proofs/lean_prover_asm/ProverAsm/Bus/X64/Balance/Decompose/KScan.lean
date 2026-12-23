module

public import ProverAsm.Bus.X64.Balance.Decompose.KLoop
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.Bytes
import ProverAsm.Bus.X64.Balance.Start
import ProverAsm.Commit.X64.Absorb.Div
import ProverAsm.Bus.X64.LayoutTables.Kit
import Elf.X64.Sym.LinSound

/-!
# `prove_balance`'s coordinates loop: a `Col` or `Scaled` coordinate's scans

At `cKv s` (a `Col` or `Scaled` coordinate `i`, `PKv s b i`) the coordinate's column (ghost 96, `kCol`) is looked up
among the claims at the point `ζ[..κ]` (`kPt`), then among the jobs (`coordJob`). The scans' facts:

- `PQ0 s b i q`, `PQ s b i q` (`cQ0 s`, `cQ s`): claim `q`, region 8, at `κ = 0` or `κ > 0`, none of the first `q` a
  match (`NoClaim`);
- `PJh s b i j` (`cJh s`): no claim a match, job `j` next, none of the first `j` the coordinate's.

A region on a block the code allocated (a claim, a job, `ζ`'s point) is born (`heap_region`).

`cKv_walk`: from `cKv s` to the jobs' scan (no claims), or to the claims' first at `κ > 0` or `κ = 0`.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverAsm.Bus.X64.LayoutTables (load_of_bytes)
open ProverAsm.Commit.X64.Absorb (eq_apply)
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

/-- The column coordinate `i` of side `s`'s block `b` names. -/
def kCol (a : BalanceArgs) (s b i : Nat) : Nat := (colOf ((blkOf a s b).coords.getD i .index)).getD 0

/-- The point block `b`'s jobs are at: `ζ[..κ]`. -/
def kPt (a : BalanceArgs) (r : List E × E × List E) (s b : Nat) : List E := r.2.2.take (blkOf a s b).kappa

/-- None of the first `q` claims is at column `v` and point `pt`. -/
def NoClaim (cs : List ColumnClaim) (v : Nat) (pt : List E) (q : Nat) : Prop :=
  ∀ c ∈ cs.take q, ¬(c.column = v ∧ c.point = pt)

theorem off_zero (x : BitVec 64) : off x 0 = x := by simp [off]

/-- `y << 4`, `y` holding `n`: `16 n`. -/
theorem shl4 {y : BitVec 64} {n : Nat} (hy : y.toNat = n) :
    BinOp.apply .shl .W64 y (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  obtain rfl : y = BitVec.ofNat 64 n := by rw [← hy, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [NativeRustcX64.Sym.Lin.shl_apply _ (by decide), BitVec.shiftLeft_eq_mul_twoPow,
    show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- A `cmp x, 0` on a word: whether it is zero. -/
theorem cmp0_eval [Kraken.Labels] {env : Env} {x : Nat} :
    (SBool.cmp .eq .W64 (.var x) (.lit 0)).eval env = decide ((env.vars x).toNat = 0) := by
  simp only [SBool.eval, Sym.eval, eq_apply]
  rfl

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **At a `Col` or `Scaled` coordinate `i`**, ghost 96 its column. -/
def CFacts (s b i : Nat) (r : List E × E × List E) (cs : List ColumnClaim) (L : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  KFacts m0 a s b i i r cs L g d ∧ (colOf ((blkOf a s b).coords.getD i .index)).isSome ∧
    (g 96).toNat = kCol a s b i

/-- **At claim `q` of the claims' scan at `κ = 0`** (`cQ0 s`): its offset ghost 124, its address 125. -/
def PQ0 (s b i q : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a s fun r cs L g d =>
    CFacts m0 a s b i r cs L g d ∧ (blkOf a s b).kappa = 0 ∧ q < cs.length ∧ g 124 = BitVec.ofNat 64 (56 * q) ∧
      g 125 = off (g 35) (56 * q) ∧ NoClaim cs (kCol a s b i) (kPt a r s b) q

/-- **At claim `q` of the claims' scan at `κ > 0`** (`cQ s`): its address ghost 125. -/
def PQ (s b i q : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a s fun r cs L g d =>
    CFacts m0 a s b i r cs L g d ∧ 0 < (blkOf a s b).kappa ∧ q < cs.length ∧ g 125 = off (g 35) (56 * q) ∧
      NoClaim cs (kCol a s b i) (kPt a r s b) q

/-- **At job `j` of the jobs' scan** (`cJh s`): no claim a match; the bytes left ghost 122, the job's address 123. -/
def PJh (s b i j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a s fun r cs L g d =>
    CFacts m0 a s b i r cs L g d ∧ NoClaim cs (kCol a s b i) (kPt a r s b) cs.length ∧
      j ≤ (kJobs a r s cs b i).length ∧ g 122 = BitVec.ofNat 64 (16 * ((kJobs a r s cs b i).length - j)) ∧
      g 123 = off (g 82) (16 * j) ∧ (kCol a s b i, (blkOf a s b).kappa) ∉ (kJobs a r s cs b i).take j

end

/-- `KFacts` on ghosts that agree below 96. -/
theorem KFacts.ghosts [Kraken.Labels] {m0 : MachineData} {a : BalanceArgs} {s b i j : Nat} (hs : s < 3)
    {r : List E × E × List E} {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64}
    {d : MachineData} (hnw : ∀ x ∈ L, NoWrap x.1 x.2) (hg : ∀ j < 96, g' j = g j)
    (h : KFacts m0 a s b i j r cs L g d) : KFacts m0 a s b i j r cs L g' d := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := h
  refine ⟨blkFacts_keep hs (fun j hj => hg j (by omega)) hnw (fun _ _ => rfl) q1, q2, q3, q4, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [hg 92 (by decide)]; exact q5
  · rw [hg 93 (by decide)]; exact q6
  · rw [hg 91 (by decide)]; exact q7
  · rw [hg 91 (by decide)]; exact q8
  · rw [hg 91 (by decide)]; exact q9
  · rw [hg 94 (by decide), hg 91 (by decide)]; exact q10
  · rw [hg 95 (by decide), hg 91 (by decide), hg 92 (by decide)]; exact q11

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A region on a block the runtime handed out**, born. -/
theorem newBlk_region (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {σ : RtState}
    {d : MachineData} {x : BitVec 64} {m : Nat} (hnb : NewBlk σ0 m0 σ d x m) (hm : 0 < m) :
    RgOk σ0 S pool wp T sc a m0 d.dmem x m true :=
  ⟨hnb.1, hnb.2.1, new_apart h hS hnb hm (r := 0) rfl, new_apart h hS hnb hm (r := 1) rfl,
    ⟨fun hf => absurd hf (by decide), fun _ i hi => (hnb.2.2 i hi).1.imp Or.inl Option.isNone_iff_eq_none.mp⟩⟩

/-- **A region on a block the code allocated**: `m` bytes `o` into a range within the blocks `L`, born. -/
theorem heap_region (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {σ : RtState} {d : MachineData}
    {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d L) {p : BitVec 64} {n o m : Nat} (hp : InBlks L p n)
    (hom : o + m ≤ n) (hm : 0 < m) : RgOk σ0 S pool wp T sc a m0 d.dmem (off p o) m true := by
  have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
  have hlt := inBlks_lt hnw hp (by omega)
  rcases hp with h0 | ⟨x, hx, h1, h2⟩
  · omega
  have hpo : (off p o).toNat = p.toNat + o := toNat_off (by omega)
  have hin : ∀ i < m, InBlk L (off p o + BitVec.ofNat 64 i) := fun i hi =>
    ⟨x, hx, by rw [toNat_add_ofNat _ _ (by omega), hpo]; omega, by rw [toNat_add_ofNat _ _ (by omega), hpo]; omega⟩
  exact newBlk_region h hS ⟨fun i hi => (blk_byte hB (hin i hi)).2.2, by unfold NoWrap; omega,
    fun i hi => ⟨(blk_byte hB (hin i hi)).1, (blk_byte hB (hin i hi)).2.1⟩⟩ hm

/-- **The coordinate's column** at `cKv s`: `load 8 8 8`, region 8 the coordinate. -/
theorem kv_col {s b i : Nat} {g : Nat → BitVec 64} {st : MachineState} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {d : MachineData}
    (hq : KFacts m0 a s b i i r cs L g d ∧ ∃ c, colOf ((blkOf a s b).coords.getD i .index) = some c)
    (hin : InputsKept a m0 st.data.dmem) :
    (((cKv s).envAt k g st.data).load 8 8 8).toNat = kCol a s b i := by
  obtain ⟨hi, hc⟩ := k_coord hq.1 hin
  obtain ⟨v, hv⟩ := hq.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hv
  have hu := hc.col hv
  have e : ((cKv s).envAt k g st.data).load 8 8 8 = BitVec.ofNat 64 v :=
    load_of_bytes fun t ht => by
      rw [cut_base (n := 16) rfl]
      exact bytes_of_usizeAt hu t ht
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1, kCol, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, hv, Option.getD_some]

/-- The facts at `cKv s` carried to a scan's cut: ghosts below 96 kept, 96 the coordinate's column. -/
theorem kv_cfacts {s b i : Nat} (hs : s < 3) {g g' : Nat → BitVec 64} {st : MachineState}
    {r : List E × E × List E} {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {d : MachineData}
    (hnw : ∀ x ∈ L, NoWrap x.1 x.2) (hg : ∀ j < 96, g' j = g j)
    (h96 : g' 96 = ((cKv s).envAt k g st.data).load 8 8 8) (hin : InputsKept a m0 st.data.dmem)
    (hq : KFacts m0 a s b i i r cs L g d ∧ ∃ c, colOf ((blkOf a s b).coords.getD i .index) = some c) :
    CFacts m0 a s b i r cs L g' d :=
  ⟨hq.1.ghosts hs hnw hg, by obtain ⟨c, hc⟩ := hq.2; rw [hc]; rfl, by rw [h96]; exact kv_col hq hin⟩

/-- The ghosts under a scan's map from `cKv s` (ghost 94 region 8's base, the others it names from 96): those below
96 kept. -/
theorem gOf_kv {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, q.1 = 94 ∧ q.2 = .ptr 8 0 ∨ 96 ≤ q.1)
    (hl : σ.lookup 94 = some (.ptr 8 0)) {s : Nat} {g : Nat → BitVec 64} {d : MachineData} {j : Nat} (hj : j < 96) :
    gOf σ ((cKv s).envAt k g d) j = g j := by
  by_cases h : j = 94
  · subst h
    show (NativeRustcX64.Sym.Cfg.sv σ 94).eval _ = _
    rw [NativeRustcX64.Sym.Cfg.sv, hl]
    show ((cKv s).envAt k g d).base 8 + BitVec.ofInt 64 0 = g 94
    rw [cut_base (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
  · exact sv_eval_of (fun q hq he => by rcases hσ q hq with ⟨h1, -⟩ | h1 <;> omega) _

/-- **No claims**: from `cKv s` to the jobs' scan under `σKJ`, `PKv s b i` to `PJh s b i 0`. -/
theorem cJh_first (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKv s) (PKv rt S σ0 m0 a s b i) g st) {Sy : SState}
    (hm : Match ((cKv s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cJh s).i))
    (hok : quietChk σKJ (cKv s) (cJh s) 8 Sy = true)
    (h36 : (SBool.cmp .eq .W64 (.var 36) (.lit 0)).eval ((cKv s).envAt k g st.data) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i 0)
      (gOf σKJ ((cKv s).envAt k g st.data)) st' := by
  have hσ : ∀ q ∈ σKJ, q.1 = 94 ∧ q.2 = .ptr 8 0 ∨ 96 ≤ q.1 := by decide
  have hin := (PSide.parts hA.p).1
  rw [cmp0_eval, decide_eq_true_iff] at h36
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by simp at h2; omega) (gOf_kv hσ rfl (by decide))
    (gOf_kv hσ rfl (by decide)) ((sv_eval_of (by decide) _).trans (bCut_nib hA)) (fun _ hq => by cases hq)
    (fun j hj => absurd hj (by simp)) fun hdm => ?_
  exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨KFacts.dmem hd hq.1, hq.2⟩) hA.p hdm hm.df
    (fun j hj => gOf_kv hσ rfl (by omega)) fun _ r cs L _ hB hC hq => by
      have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
      have hcs : cs = [] := List.eq_nil_of_length_eq_zero (by rw [← hC.1]; exact h36)
      have h83 := hq.1.1.2.2.2.2.2.2.2.2.1.1
      refine ⟨kv_cfacts hs hnw (fun j hj => gOf_kv hσ rfl hj) rfl hin hq, by rw [hcs]; intro c hc; simp at hc,
        Nat.zero_le _, ?_, ?_, by simp⟩
      · show BinOp.apply .shl .W64 (g 83) (BitVec.ofNat 64 4) = _
        rw [shl4 (n := (kJobs a r s cs b i).length) h83, Nat.sub_zero]
      · show g 82 = off (g 82) (16 * 0)
        rw [Nat.mul_zero, off_zero]

/-- **The claims' first at `κ = 0`**: from `cKv s` to `cQ0 s` under `σKQ0`, `PKv s b i` to `PQ0 s b i 0`. Region 8,
the first claim, is born. -/
theorem cQ0_first (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKv s) (PKv rt S σ0 m0 a s b i) g st) {Sy : SState}
    (hm : Match ((cKv s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cQ0 s).i))
    (hok : quietChk σKQ0 (cKv s) (cQ0 s) 8 Sy = true)
    (h36 : (SBool.cmp .eq .W64 (.var 36) (.lit 0)).eval ((cKv s).envAt k g st.data) = false)
    (h93 : (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.var 93) (.var 93)) (.lit 0))).eval
      ((cKv s).envAt k g st.data) = false) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0 s) (PQ0 rt S σ0 m0 a s b i 0)
      (gOf σKQ0 ((cKv s).envAt k g st.data)) st' := by
  have hσ : ∀ q ∈ σKQ0, q.1 = 94 ∧ q.2 = .ptr 8 0 ∨ 96 ≤ q.1 := by decide
  obtain ⟨hin, σ, r, cs, L, hB, hC, -, -⟩ := PSide.parts hA.p
  rw [cmp0_eval, decide_eq_false_iff_not] at h36
  change ¬(g 36).toNat = 0 at h36
  have h93' : g 93 = 0 := cond_zero (by simpa [SBool.eval] using h93)
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by
      have : r = 8 := by simp at h2; omega
      subst this; simp) (gOf_kv hσ rfl (by decide)) (gOf_kv hσ rfl (by decide))
    ((sv_eval_of (by decide) _).trans (bCut_nib hA)) (fun q hq => ?_) (fun j hj => ?_) fun hdm => ?_
  · simp only [List.mem_singleton] at hq
    subst hq
    rw [cut_base (n := 56) rfl]
    show BinOp.apply .add .W64 (g 35) (BitVec.ofInt 64 0) = g 35 + BitVec.ofInt 64 0
    simp only [BinOp.apply, low_W64, ext_W64]
  · obtain rfl : j = 0 := by simpa using hj
    have := heap_region (pool := pool) (wp := wp) (T := T) (sc := sc) h hS hB hC.2.2.1 (o := 0) (m := 56)
      (by have := hC.1; omega) (by decide)
    rwa [off_zero] at this
  · exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨KFacts.dmem hd hq.1, hq.2⟩) hA.p hdm hm.df
      (fun j hj => gOf_kv hσ rfl (by omega)) fun _ r cs L _ hB hC hq => by
        have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
        refine ⟨kv_cfacts hs hnw (fun j hj => gOf_kv hσ rfl hj) rfl hin hq, ?_, ?_, rfl, ?_, by simp [NoClaim]⟩
        · rw [← hq.1.2.2.2.2.2.1, h93']; rfl
        · rw [← hC.1]; omega
        · show g 35 = off (g 35) (56 * 0)
          rw [Nat.mul_zero, off_zero]

/-- **The claims' first at `κ > 0`**: from `cKv s` to `cQ s` under `σKQ`, `PKv s b i` to `PQ s b i 0`. Region 8, the
first claim, is born. -/
theorem cQ_first (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKv s) (PKv rt S σ0 m0 a s b i) g st) {Sy : SState}
    (hm : Match ((cKv s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cQ s).i))
    (hok : quietChk σKQ (cKv s) (cQ s) 8 Sy = true)
    (h36 : (SBool.cmp .eq .W64 (.var 36) (.lit 0)).eval ((cKv s).envAt k g st.data) = false)
    (h93 : (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.var 93) (.var 93)) (.lit 0))).eval
      ((cKv s).envAt k g st.data) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ s) (PQ rt S σ0 m0 a s b i 0)
      (gOf σKQ ((cKv s).envAt k g st.data)) st' := by
  have hσ : ∀ q ∈ σKQ, q.1 = 94 ∧ q.2 = .ptr 8 0 ∨ 96 ≤ q.1 := by decide
  obtain ⟨hin, σ, r, cs, L, hB, hC, -, -⟩ := PSide.parts hA.p
  rw [cmp0_eval, decide_eq_false_iff_not] at h36
  change ¬(g 36).toNat = 0 at h36
  have h93' : g 93 ≠ 0 := cond_nz (by simpa [SBool.eval] using h93)
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by
      have : r = 8 := by simp at h2; omega
      subst this; simp) (gOf_kv hσ rfl (by decide)) (gOf_kv hσ rfl (by decide))
    ((sv_eval_of (by decide) _).trans (bCut_nib hA)) (fun _ hq => by cases hq) (fun j hj => ?_) fun hdm => ?_
  · obtain rfl : j = 0 := by simpa using hj
    have := heap_region (pool := pool) (wp := wp) (T := T) (sc := sc) h hS hB hC.2.2.1 (o := 0) (m := 56)
      (by have := hC.1; omega) (by decide)
    rwa [off_zero] at this
  · exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨KFacts.dmem hd hq.1, hq.2⟩) hA.p hdm hm.df
      (fun j hj => gOf_kv hσ rfl (by omega)) fun _ r cs L _ hB hC hq => by
        have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
        refine ⟨kv_cfacts hs hnw (fun j hj => gOf_kv hσ rfl hj) rfl hin hq, ?_, ?_, ?_, by simp [NoClaim]⟩
        · rw [← hq.1.2.2.2.2.2.1]
          exact Nat.pos_of_ne_zero fun h0 => h93' (BitVec.eq_of_toNat_eq h0)
        · rw [← hC.1]; omega
        · show g 35 = off (g 35) (56 * 0)
          rw [Nat.mul_zero, off_zero]

/-- **`cKv s`'s walk**: the jobs' scan (`PJh s b i 0`, no claims), the claims' first at `κ > 0` (`PQ s b i 0`) or at
`κ = 0` (`PQ0 s b i 0`). -/
theorem cKv_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKv s) (PKv rt S σ0 m0 a s b i) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i 0) g st) ∨
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ s) (PQ rt S σ0 m0 a s b i 0) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0 s) (PQ0 rt S σ0 m0 a s b i 0) g st) st := by
  have go : ∀ {S0 S1 S2 : SState}, run code jumpTargets cutsB (cKv s).i (cKv s).S = some
      [⟨[(.cmp .eq .W64 (.var 36) (.lit 0), true)], S0, .at 5003⟩,
       ⟨[((SBool.cmp .eq .W64 (.bin .and .W64 (.var 93) (.var 93)) (.lit 0)).not, true),
          (.cmp .eq .W64 (.var 36) (.lit 0), false)], S1, .at 4977⟩,
       ⟨[((SBool.cmp .eq .W64 (.bin .and .W64 (.var 93) (.var 93)) (.lit 0)).not, false),
          (.cmp .eq .W64 (.var 36) (.lit 0), false)], S2, .at 4967⟩] → cKvChk s S0 S1 S2 = true →
      Eventually (step1 Host.exe) (fun st =>
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i 0) g st) ∨
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ s) (PQ rt S σ0 m0 a s b i 0) g st) ∨
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0 s) (PQ0 rt S σ0 m0 a s b i 0) g st) st :=
    fun hw hc => by
      simp only [cKvChk, Bool.and_eq_true] at hc
      exact At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial⟩
        ⟨fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cJh_first h hS hs hA hm hpc hc.1.1 hc'.1⟩),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inr (.inl ⟨_, cQ_first h hS hs hA hm hpc hc.1.2 hc'.2.1 hc'.1⟩)),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inr (.inr ⟨_, cQ0_first h hS hs hA hm hpc hc.2 hc'.2.1 hc'.1⟩)),
         trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cKv0 w_cKv0_ok
  · exact go w_cKv1 w_cKv1_ok
  · exact go w_cKv2 w_cKv2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
