module

public import ProverAsm.Bus.X64.Balance.Decompose.KScan
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.Bytes
import ProverAsm.Commit.X64.Absorb.Div
import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `prove_balance`'s coordinates loop: the claims' scan at `κ = 0` and the jobs' scan

The scans look for the coordinate's column (ghost 96) among the claims (at `κ = 0` the point is empty, so a claim
matches when its column is the coordinate's and its point is empty) and among the jobs (a job matches when it is
the column at `κ`). A match ends the coordinate: its jobs are the first `i`'s (`kJobs_same`), `PKs s b i`.

- `cQ0_walk`: claim `q` (`PQ0`) to the scan's head (`PQ0h`, not a match) or the loop's step (a match);
- `cQ0h_walk`: the scan's head to the next claim (`PQ0 (q + 1)`) or the jobs' scan (`PJh 0`, the claims' end);
- `cJ_edge`: the jobs' scan's head with bytes left to job `j` (`PJ`);
- `cJ_walk`: job `j` to the scan's head (`PJh (j + 1)`, not a match) or the loop's step (a match).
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

/-! ## The model -/

/-- A coordinate whose column is known or already a job adds no job. -/
theorem coordJob_same {cs : List ColumnClaim} {pt : List E} {κ : Nat} {js : List (Nat × Nat)} {c : Coord} {v : Nat}
    (hv : colOf c = some v) (h : knownClaim cs v pt = true ∨ (v, κ) ∈ js) : coordJob cs pt κ js c = js := by
  cases c <;> simp only [colOf, Option.some.injEq, reduceCtorEq] at hv <;> subst hv <;>
    rcases h with h | h <;> simp [coordJob, h]

/-- **A coordinate that adds no job**: its column known at the point or already a job. -/
theorem kJobs_same {a : BalanceArgs} {r : List E × E × List E} {s : Nat} {cs : List ColumnClaim} {b i : Nat}
    (hi : i < (blkOf a s b).coords.length) (hsome : (colOf ((blkOf a s b).coords.getD i .index)).isSome)
    (h : knownClaim cs (kCol a s b i) (kPt a r s b) = true ∨
      (kCol a s b i, (blkOf a s b).kappa) ∈ kJobs a r s cs b i) :
    kJobs a r s cs b (i + 1) = kJobs a r s cs b i := by
  rw [kJobs_succ hi]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hv
  have hk : kCol a s b i = v := by
    rw [kCol, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hv]
    rfl
  rw [hk] at h
  exact coordJob_same hv h

/-- Claim `q` a match: the column known at the point. -/
theorem known_of {cs : List ColumnClaim} {v : Nat} {pt : List E} {q : Nat} (hq : q < cs.length)
    (h : cs[q].column = v ∧ cs[q].point = pt) : knownClaim cs v pt = true :=
  List.any_eq_true.mpr ⟨_, List.getElem_mem hq, by simp [h.1, h.2]⟩

/-- Claim `q` not a match: none of the first `q + 1` is. -/
theorem NoClaim.succ {cs : List ColumnClaim} {v : Nat} {pt : List E} {q : Nat} (hq : q < cs.length)
    (h : NoClaim cs v pt q) (hne : ¬(cs[q].column = v ∧ cs[q].point = pt)) : NoClaim cs v pt (q + 1) := by
  intro c hc
  rw [List.take_add_one, List.getElem?_eq_getElem hq, Option.toList_some, List.mem_append,
    List.mem_singleton] at hc
  rcases hc with hc | rfl
  · exact h c hc
  · exact hne

/-- Job `j` not the pair: none of the first `j + 1` is. -/
theorem notMem_take_succ {js : List (Nat × Nat)} {x : Nat × Nat} {j : Nat} (hj : j < js.length)
    (h : x ∉ js.take j) (hne : js[j] ≠ x) : x ∉ js.take (j + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.mem_append, List.mem_singleton]
  rintro (hx | rfl)
  · exact h hx
  · exact hne rfl

/-- `KFacts` with jobs equal. -/
theorem KFacts.jobs [Kraken.Labels] {m0 : MachineData} {a : BalanceArgs} {s b i j j' : Nat}
    {r : List E × E × List E} {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d : MachineData} (he : kJobs a r s cs b j' = kJobs a r s cs b j) (h : KFacts m0 a s b i j r cs L g d) :
    KFacts m0 a s b i j' r cs L g d := by
  unfold KFacts BlkFacts at h ⊢
  beta_reduce at h ⊢
  rw [he]
  exact h

/-! ## Words and tests -/

/-- A `usize` at offset `o` of region `r`. -/
theorem load8 [Kraken.Labels] {env : Env} {x : BitVec 64} {r o v : Nat} (hb : env.base r = x)
    (hu : UsizeAt env.mem0 (off x o) v) : env.load r o 8 = BitVec.ofNat 64 v :=
  load_of_bytes fun t ht => by rw [hb]; exact bytes_of_usizeAt hu t ht

theorem ne_of_cond [Kraken.Labels] {env : Env} {x y : Sym} (h : (SBool.cmp .eq .W64 x y).not.eval env = true) :
    (x.eval env).toNat ≠ (y.eval env).toNat := by
  simpa [SBool.eval, eq_apply] using h

theorem eq_of_cond [Kraken.Labels] {env : Env} {x y : Sym} (h : (SBool.cmp .eq .W64 x y).not.eval env = false) :
    (x.eval env).toNat = (y.eval env).toNat := by
  simpa [SBool.eval, eq_apply] using h

theorem toNat_ofNat_lt {v : Nat} (h : v < 2 ^ 64) : (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `2⁶⁴` bytes are no multiple of 56. -/
theorem lt_of_le56 {n : Nat} (h : 56 * n ≤ 2 ^ 64) : 56 * n < 2 ^ 64 := by omega

/-- The claims' end test at `κ = 0`: `56 · len = 56 + 56 q` is `q + 1 = len`. -/
theorem q0h_end [Kraken.Labels] {env : Env} {len q : Nat} (h36 : (env.vars 36).toNat = len)
    (h124 : env.vars 124 = BitVec.ofNat 64 (56 * q)) (hq : q < len) (hlen : 56 * len ≤ 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .mul .W64 (.var 36) (.lit 56)) (.bin .add .W64 (.lit 56) (.var 124))).eval env =
      decide (q + 1 = len) := by
  have hl := lt_of_le56 hlen
  obtain e36 : env.vars 36 = BitVec.ofNat 64 len := by rw [← h36, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e1 : BinOp.apply .mul .W64 (env.vars 36) (BitVec.ofNat 64 56) = BitVec.ofNat 64 (56 * len) := by
    simp only [BinOp.apply, low_W64, ext_W64, e36, ← BitVec.ofNat_mul, Nat.mul_comm]
  have e2 : BinOp.apply .add .W64 (BitVec.ofNat 64 56) (env.vars 124) = BitVec.ofNat 64 (56 * (q + 1)) := by
    simp only [BinOp.apply, low_W64, ext_W64, h124, ← BitVec.ofNat_add]
    congr 1
    omega
  simp only [SBool.eval, Sym.eval, e1, e2, eq_apply]
  rw [toNat_ofNat_lt hl, toNat_ofNat_lt (by omega)]
  exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

/-- `2⁶⁴ − 16 + 16 n` is `16 (n − 1)`, `n` positive. -/
theorem sub16 {n : Nat} (hn : 0 < n) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (BitVec.ofNat 64 (16 * n)) =
      BitVec.ofNat 64 (16 * (n - 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  rw [show 18446744073709551600 + 16 * n = 2 ^ 64 + 16 * (n - 1) by omega]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.add_mod_left]

/-! ## The facts -/

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **At the claims' scan's head at `κ = 0`** (`cQ0h s`), after claim `q`. -/
def PQ0h (s b i q : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a s fun r cs L g d =>
    CFacts m0 a s b i r cs L g d ∧ (blkOf a s b).kappa = 0 ∧ q < cs.length ∧ g 124 = BitVec.ofNat 64 (56 * q) ∧
      NoClaim cs (kCol a s b i) (kPt a r s b) (q + 1)

/-- **At job `j`** (`cJ s`), region 8. -/
def PJ (s b i j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a s fun r cs L g d =>
    CFacts m0 a s b i r cs L g d ∧ NoClaim cs (kCol a s b i) (kPt a r s b) cs.length ∧
      j < (kJobs a r s cs b i).length ∧ g 122 = BitVec.ofNat 64 (16 * ((kJobs a r s cs b i).length - j)) ∧
      g 123 = off (g 82) (16 * j) ∧ (kCol a s b i, (blkOf a s b).kappa) ∉ (kJobs a r s cs b i).take j

end

/-- **The coordinate ends with no new job**: `CFacts` and its jobs unchanged give `PKs`'s facts. -/
theorem kq_done [Kraken.Labels] {m0 : MachineData} {a : BalanceArgs} {s b i : Nat} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    (hq : CFacts m0 a s b i r cs L g d)
    (h : knownClaim cs (kCol a s b i) (kPt a r s b) = true ∨
      (kCol a s b i, (blkOf a s b).kappa) ∈ kJobs a r s cs b i) :
    KFacts m0 a s b i (i + 1) r cs L g d :=
  hq.1.jobs (kJobs_same hq.1.2.2.1 hq.2.1 h)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

omit [Host] in
/-- Claim `q`'s column and point's length, region 8 at its address. -/
theorem claim_loads [Kraken.Labels] {env : Env} {d : DataMem} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {cs : List ColumnClaim} {q : Nat} (hC : ClaimsIn d L g cs) (hq : q < cs.length)
    (hb : env.base 8 = off (g 35) (56 * q)) (hd : env.mem0 = d) :
    (env.load 8 24 8).toNat = cs[q].column ∧ (env.load 8 16 8).toNat = cs[q].point.length := by
  obtain ⟨⟨p, ⟨⟨cap, -, -, h16, -⟩, -⟩, -⟩, h24, -⟩ := hC.2.2.2 q hq
  rw [← hd] at h16 h24
  exact ⟨by rw [load8 hb h24, toNat_ofNat_lt h24.1], by rw [load8 hb h16, toNat_ofNat_lt h16.1]⟩

omit [Host] in
/-- Job `j`'s column and `κ`, region 8 at its address. -/
theorem job_loads [Kraken.Labels] {env : Env} {d : DataMem} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {js : List (Nat × Nat)} {j : Nat} (hJ : JobsAt d L g js) (hj : j < js.length)
    (hb : env.base 8 = off (g 82) (16 * j)) (hd : env.mem0 = d) :
    (env.load 8 0 8).toNat = js[j].1 ∧ (env.load 8 8 8).toNat = js[j].2 := by
  obtain ⟨h0, h8⟩ := hJ.2.2.1.2 j hj
  rw [← hd] at h0 h8
  have h0' : UsizeAt env.mem0 (off (off (g 82) (16 * j)) 0) js[j].1 := by rwa [off_zero]
  have h8' : UsizeAt env.mem0 (off (off (g 82) (16 * j)) 8) js[j].2 := by rwa [off, off, off_off]
  exact ⟨by rw [load8 hb h0', toNat_ofNat_lt h0.1], by rw [load8 hb h8', toNat_ofNat_lt h8.1]⟩

/-- **Claim `q` at `κ = 0` not a match**: from `cQ0 s` to the scan's head, writing nothing. -/
theorem cQ0h_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i q : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0 s) (PQ0 rt S σ0 m0 a s b i q) g st)
    {Sy : SState} (hm : Match ((cQ0 s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cQ0h s).i))
    (hok : quietChk [] (cQ0 s) (cQ0h s) 8 Sy = true)
    (hne : (((cQ0 s).envAt k g st.data).load 8 24 8).toNat ≠ (g 96).toNat ∨
      (((cQ0 s).envAt k g st.data).load 8 16 8).toNat ≠ (0#64).toNat) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0h s) (PQ0h rt S σ0 m0 a s b i q) g st' := by
  have hg : gOf [] ((cQ0 s).envAt k g st.data) = g := gOf_nil
  rw [← hg]
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by simp at h2; omega) (by rw [hg]) (by rw [hg])
    (by rw [hg]; exact bCut_nib hA) (fun _ hq => by cases hq) (fun j hj => absurd hj (by simp)) fun hdm => ?_
  rw [hg]
  exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, hq.2⟩) hA.p hdm hm.df
    (fun _ _ => rfl) fun _ r cs L _ _ hC hq => by
      obtain ⟨hc, hk0, hq, h124, h125, hn⟩ := hq
      refine ⟨hc, hk0, hq, h124, hn.succ hq fun ⟨e1, e2⟩ => ?_⟩
      obtain ⟨l24, l16⟩ := claim_loads (env := (cQ0 s).envAt k g st.data) (d := st'.data.dmem) hC hq
        (cut_base (n := 56) rfl |>.trans h125) hdm.symm
      rcases hne with hne | hne
      · exact hne (by rw [l24, e1, hc.2.2])
      · exact hne (by simp [l16, e2, kPt, hk0])

/-- **Claim `q` at `κ = 0` a match**: from `cQ0 s` to the loop's step, writing nothing; `PKs s b i`. -/
theorem cQ0_match (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i q : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0 s) (PQ0 rt S σ0 m0 a s b i q) g st)
    {Sy : SState} (hm : Match ((cQ0 s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cKs s).i))
    (hok : quietChk [] (cQ0 s) (cKs s) 8 Sy = true)
    (h24 : (((cQ0 s).envAt k g st.data).load 8 24 8).toNat = (g 96).toNat)
    (h16 : (((cQ0 s).envAt k g st.data).load 8 16 8).toNat = (0#64).toNat) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st' := by
  have hg : gOf [] ((cQ0 s).envAt k g st.data) = g := gOf_nil
  rw [← hg]
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by simp at h2; omega) (by rw [hg]) (by rw [hg])
    (by rw [hg]; exact bCut_nib hA) (fun _ hq => by cases hq) (fun j hj => absurd hj (by simp)) fun hdm => ?_
  rw [hg]
  exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, hq.2⟩) hA.p hdm hm.df
    (fun _ _ => rfl) fun _ r cs L _ _ hC hq => by
      obtain ⟨hc, hk0, hq, -, h125, -⟩ := hq
      obtain ⟨l24, l16⟩ := claim_loads (env := (cQ0 s).envAt k g st.data) (d := st'.data.dmem) hC hq
        (cut_base (n := 56) rfl |>.trans h125) hdm.symm
      refine kq_done hc (.inl (known_of hq ⟨by rw [← l24, h24, hc.2.2], ?_⟩))
      rw [kPt, hk0, List.take_zero]
      exact List.eq_nil_of_length_eq_zero (by rw [← l16, h16]; rfl)

/-- **`cQ0 s`'s walk**: the scan's head (`PQ0h s b i q`) or the loop's step (`PKs s b i`, a match). -/
theorem cQ0_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i q : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0 s) (PQ0 rt S σ0 m0 a s b i q) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0h s) (PQ0h rt S σ0 m0 a s b i q) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st) st := by
  have go : ∀ {S0 S1 : SState}, run code jumpTargets cutsB (cQ0 s).i (cQ0 s).S = some
      [⟨[((SBool.cmp .eq .W64 (.load 8 24 8) (.var 96)).not, true)], S0, .at 4963⟩,
       ⟨[((SBool.cmp .eq .W64 (.load 8 16 8) (.lit 0)).not, true),
          ((SBool.cmp .eq .W64 (.load 8 24 8) (.var 96)).not, false)], S1, .at 4963⟩,
       ⟨[((SBool.cmp .eq .W64 (.load 8 16 8) (.lit 0)).not, false),
          ((SBool.cmp .eq .W64 (.load 8 24 8) (.var 96)).not, false)], S1, .at 4946⟩] → cQ0Chk s S0 S1 = true →
      Eventually (step1 Host.exe) (fun st =>
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0h s) (PQ0h rt S σ0 m0 a s b i q) g st) ∨
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st) st :=
    fun hw hc => by
      simp only [cQ0Chk, Bool.and_eq_true] at hc
      exact At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial⟩
        ⟨fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cQ0h_edge h hS hs hA hm hpc hc.1.1
          (.inl (ne_of_cond hc'.1))⟩),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cQ0h_edge h hS hs hA hm hpc hc.1.2
          (.inr (ne_of_cond hc'.1))⟩),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inr ⟨_, cQ0_match h hS hs hA hm hpc hc.2 (eq_of_cond hc'.2.1)
          (eq_of_cond hc'.1)⟩), trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cQ00 w_cQ00_ok
  · exact go w_cQ01 w_cQ01_ok
  · exact go w_cQ02 w_cQ02_ok

omit [Host] in
/-- The claims' bytes do not wrap past the top. -/
theorem claims_le {d : DataMem} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {cs : List ColumnClaim}
    (hnw : ∀ x ∈ L, NoWrap x.1 x.2) (hC : ClaimsIn d L g cs) : 56 * cs.length ≤ 2 ^ 64 := by
  rcases Nat.eq_zero_or_pos cs.length with h0 | hp
  · omega
  · have := inBlks_lt hnw hC.2.2.1 (by omega)
    omega

/-- **The claims' end at `κ = 0`**: from `cQ0h s` to the jobs' scan under `σJh`; `PQ0h s b i q` at the last claim to
`PJh s b i 0`. -/
theorem cQ0h_end (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i q : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0h s) (PQ0h rt S σ0 m0 a s b i q) g st)
    {Sy : SState} (hm : Match ((cQ0h s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cJh s).i))
    (hok : quietChk σJh (cQ0h s) (cJh s) 8 Sy = true)
    (hend : (SBool.cmp .eq .W64 (.bin .mul .W64 (.var 36) (.lit 56)) (.bin .add .W64 (.lit 56) (.var 124))).eval
      ((cQ0h s).envAt k g st.data) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i 0)
      (gOf σJh ((cQ0h s).envAt k g st.data)) st' := by
  have gne : ∀ j, j < 122 → gOf σJh ((cQ0h s).envAt k g st.data) j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by simp only [σJh, List.mem_cons, List.not_mem_nil, or_false] at hq
                                  rcases hq with rfl | rfl <;> simp at he <;> omega) _
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by simp at h2; omega) (gne 17 (by decide))
    (gne 5 (by decide)) ((sv_eval_of (by decide) _).trans (bCut_nib hA)) (fun _ hq => by cases hq)
    (fun j hj => absurd hj (by simp)) fun hdm => ?_
  exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, hq.2⟩) hA.p hdm hm.df
    (fun j hj => gne j (by omega)) fun _ r cs L _ hB hC hq => by
      have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
      obtain ⟨hc, -, hq, h124, hn⟩ := hq
      have hlen : q + 1 = cs.length := by
        rw [q0h_end hC.1 h124 hq (claims_le hnw hC)] at hend
        exact of_decide_eq_true hend
      have h83 := hc.1.1.2.2.2.2.2.2.2.2.1.1
      refine ⟨⟨hc.1.ghosts hs hnw (fun j hj => gne j (by omega)), hc.2.1, 
          (congrArg BitVec.toNat (gne 96 (by decide))).trans hc.2.2⟩, by rw [← hlen]; exact hn, Nat.zero_le _, ?_, ?_, by simp⟩
      · show BinOp.apply .shl .W64 (g 83) (BitVec.ofNat 64 4) = _
        rw [shl4 (n := (kJobs a r s cs b i).length) h83, Nat.sub_zero]
      · show g 82 = off (g 82) (16 * 0)
        rw [Nat.mul_zero, off_zero]

/-- **The next claim at `κ = 0`**: from `cQ0h s` to `cQ0 s` under `σQ0n`; `PQ0h s b i q` to `PQ0 s b i (q + 1)`.
Region 8, the claim, is born. -/
theorem cQ0_next (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i q : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0h s) (PQ0h rt S σ0 m0 a s b i q) g st)
    {Sy : SState} (hm : Match ((cQ0h s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cQ0 s).i))
    (hok : quietChk σQ0n (cQ0h s) (cQ0 s) 8 Sy = true)
    (hend : (SBool.cmp .eq .W64 (.bin .mul .W64 (.var 36) (.lit 56)) (.bin .add .W64 (.lit 56) (.var 124))).eval
      ((cQ0h s).envAt k g st.data) = false) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0 s) (PQ0 rt S σ0 m0 a s b i (q + 1))
      (gOf σQ0n ((cQ0h s).envAt k g st.data)) st' := by
  set g' := gOf σQ0n ((cQ0h s).envAt k g st.data) with hg'
  have gne : ∀ j, j < 124 → g' j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by simp only [σQ0n, List.mem_cons, List.not_mem_nil, or_false] at hq
                                  rcases hq with rfl | rfl <;> simp at he <;> omega) _
  obtain ⟨-, σ, r0, cs0, L0, hB0, hC0, -, hq0⟩ := PSide.parts hA.p
  have hnw0 : ∀ x ∈ L0, NoWrap x.1 x.2 := fun x hx => (hB0.2 x hx).2.1.2.1
  have hlt : ∀ {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {d : DataMem}, (∀ x ∈ L, NoWrap x.1 x.2) →
      ClaimsIn d L g cs → q < cs.length → g 124 = BitVec.ofNat 64 (56 * q) → q + 1 < cs.length := fun hnw hC hq h124 => by
    rw [q0h_end hC.1 h124 hq (claims_le hnw hC)] at hend
    exact Nat.lt_of_le_of_ne hq (of_decide_eq_false hend)
  have g124 : g' 124 = BitVec.ofNat 64 (56 * (q + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 56) (g 124) = _
    simp only [BinOp.apply, low_W64, ext_W64, hq0.2.2.2.1, ← BitVec.ofNat_add]
    congr 1
    omega
  have g125 : g' 125 = off (g 35) (56 * (q + 1)) := by
    show BinOp.apply .add .W64 (g 35) (g' 124) = _
    rw [g124]
    rfl
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by
      have : r = 8 := by simp at h2; omega
      subst this; simp) (gne 17 (by decide)) (gne 5 (by decide))
    ((sv_eval_of (by decide) _).trans (bCut_nib hA)) (fun x hx => ?_) (fun j hj => ?_) fun hdm => ?_
  · simp only [List.mem_singleton] at hx
    subst hx
    rw [cut_base (n := 56) rfl, ← hg']
    show BinOp.apply .add .W64 (g' 35) (g' 124) = g' 125 + BitVec.ofInt 64 0
    rw [g125, gne 35 (by decide), g124, BitVec.ofInt_ofNat, BitVec.add_zero]
    rfl
  · obtain rfl : j = 0 := by simpa using hj
    have hq1 := hlt hnw0 hC0 hq0.2.2.1 hq0.2.2.2.1
    have := heap_region (pool := pool) (wp := wp) (T := T) (sc := sc) h hS hB0 hC0.2.2.1 (o := 56 * (q + 1))
      (m := 56) (by have := hC0.1; omega) (by decide)
    refine (congrArg (fun x => RgOk σ0 S pool wp T sc a m0 st.data.dmem x 56 _) g125).mpr ?_
    simpa using this
  · exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, hq.2⟩) hA.p hdm hm.df
      (fun j hj => gne j (by omega)) fun _ r cs L _ hB hC hq => by
        have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
        obtain ⟨hc, hk0, hq, h124, hn⟩ := hq
        refine ⟨⟨hc.1.ghosts hs hnw (fun j hj => gne j (by omega)), hc.2.1, 
            (congrArg BitVec.toNat (gne 96 (by decide))).trans hc.2.2⟩, hk0, hlt hnw hC hq h124, ?_, ?_, hn⟩
        · show BinOp.apply .add .W64 (BitVec.ofNat 64 56) (g 124) = _
          simp only [BinOp.apply, low_W64, ext_W64, h124, ← BitVec.ofNat_add]
          congr 1
          omega
        · show g' 125 = off (g' 35) _
          rw [gne 35 (by decide)]
          exact g125

/-- **`cQ0h s`'s walk**: the jobs' scan (`PJh s b i 0`, the claims' end) or the next claim (`PQ0 s b i (q + 1)`). -/
theorem cQ0h_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    {s b i q : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0h s) (PQ0h rt S σ0 m0 a s b i q) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i 0) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0 s) (PQ0 rt S σ0 m0 a s b i (q + 1)) g st) st := by
  have go : ∀ {S0 S1 : SState}, run code jumpTargets cutsB (cQ0h s).i (cQ0h s).S = some
      [⟨[(.cmp .eq .W64 (.bin .mul .W64 (.var 36) (.lit 56)) (.bin .add .W64 (.lit 56) (.var 124)), true)], S0,
          .at 5003⟩,
       ⟨[(.cmp .eq .W64 (.bin .mul .W64 (.var 36) (.lit 56)) (.bin .add .W64 (.lit 56) (.var 124)), false)], S1,
          .at 4967⟩] → cQ0hChk s S0 S1 = true →
      Eventually (step1 Host.exe) (fun st =>
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i 0) g st) ∨
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ0 s) (PQ0 rt S σ0 m0 a s b i (q + 1)) g st)
        st :=
    fun hw hc => by
      simp only [cQ0hChk, Bool.and_eq_true] at hc
      exact At2.walk hp hA hw ⟨trivial, trivial, trivial⟩
        ⟨fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cQ0h_end h hS hs hA hm hpc hc.1 hc'.1⟩),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inr ⟨_, cQ0_next h hS hs hA hm hpc hc.2 hc'.1⟩), trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cQ0h0 w_cQ0h0_ok
  · exact go w_cQ0h1 w_cQ0h1_ok
  · exact go w_cQ0h2 w_cQ0h2_ok

omit [Host] in
/-- The jobs' buffer, with a job, a block of `L`. -/
theorem jobs_blk {d : DataMem} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {js : List (Nat × Nat)}
    (hJ : JobsAt d L g js) (hp : 0 < js.length) : InBlks L (g 82) (16 * (g 84).toNat) := by
  rcases hJ.2.2.2 with ⟨h0, -⟩ | hx
  · have := hJ.2.1
    rw [h0] at this
    have : js.length ≤ 0 := this
    omega
  · exact .inr ⟨_, hx, le_rfl, le_rfl⟩

/-- **Job `j`**: from the jobs' scan's head, bytes left (ghost 122 nonzero), to `cJ s`; `PJh s b i j` to
`PJ s b i j`. Region 8, the job, is born. -/
theorem cJ_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i j : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i j) g st)
    {Sy : SState} (hm : Match ((cJh s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cJ s).i))
    (hok : quietChk [] (cJh s) (cJ s) 8 Sy = true) (h122 : g 122 ≠ 0) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJ s) (PJ rt S σ0 m0 a s b i j) g st' := by
  have hg : gOf [] ((cJh s).envAt k g st.data) = g := gOf_nil
  have hlt : ∀ {n : Nat}, j ≤ n → g 122 = BitVec.ofNat 64 (16 * (n - j)) → j < n := fun hj e => by
    refine Nat.lt_of_le_of_ne hj fun he => h122 ?_
    rw [e, he, Nat.sub_self]
    rfl
  obtain ⟨-, σ, r0, cs0, L0, hB0, -, -, hq0⟩ := PSide.parts hA.p
  rw [← hg]
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by
      have : r = 8 := by simp at h2; omega
      subst this; simp) (by rw [hg]) (by rw [hg]) (by rw [hg]; exact bCut_nib hA) (fun _ hq => by cases hq)
    (fun j' hj => ?_) fun hdm => ?_
  · obtain rfl : j' = 0 := by simpa using hj
    rw [hg]
    obtain ⟨hc, -, hj, h122', h123, -⟩ := hq0
    have hJ : JobsAt _ L0 g (kJobs a r0 s cs0 b i) := hc.1.1.2.2.2.2.2.2.2.2.1
    have hj' := hlt hj h122'
    have := heap_region (pool := pool) (wp := wp) (T := T) (sc := sc) h hS hB0 (jobs_blk hJ (by omega))
      (o := 16 * j) (m := 16) (by have := hJ.2.1; omega) (by decide)
    simpa [h123] using this
  · rw [hg]
    exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, hq.2⟩) hA.p hdm hm.df
      (fun _ _ => rfl) fun _ r cs L _ _ _ hq => by
        obtain ⟨hc, hn, hj, h122', h123, hnot⟩ := hq
        exact ⟨hc, hn, hlt hj h122', h122', h123, hnot⟩

/-- **Job `j` not a match**: from `cJ s` to the scan's head under `σJn`; `PJ s b i j` to `PJh s b i (j + 1)`. -/
theorem cJh_next (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i j : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJ s) (PJ rt S σ0 m0 a s b i j) g st)
    {Sy : SState} (hm : Match ((cJ s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cJh s).i))
    (hok : quietChk σJn (cJ s) (cJh s) 8 Sy = true)
    (hne : (((cJ s).envAt k g st.data).load 8 0 8).toNat ≠ (g 96).toNat ∨
      (((cJ s).envAt k g st.data).load 8 8 8).toNat ≠ (g 93).toNat) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i (j + 1))
      (gOf σJn ((cJ s).envAt k g st.data)) st' := by
  set g' := gOf σJn ((cJ s).envAt k g st.data) with hg'
  have gne : ∀ j, j < 122 → g' j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by simp only [σJn, List.mem_cons, List.not_mem_nil, or_false] at hq
                                  rcases hq with rfl | rfl <;> simp at he <;> omega) _
  have g123 : g' 123 = g 123 + BitVec.ofNat 64 16 := by
    show ((cJ s).envAt k g st.data).base 8 + BitVec.ofInt 64 16 = _
    rw [cut_base (n := 16) rfl]
    rfl
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by simp at h2; omega) (gne 17 (by decide))
    (gne 5 (by decide)) ((sv_eval_of (by decide) _).trans (bCut_nib hA)) (fun _ hq => by cases hq)
    (fun j hj => absurd hj (by simp)) fun hdm => ?_
  exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, hq.2⟩) hA.p hdm hm.df
    (fun j hj => gne j (by omega)) fun _ r cs L _ hB _ hq => by
      have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
      obtain ⟨hc, hn, hj, h122, h123, hnot⟩ := hq
      have hJ : JobsAt _ L g (kJobs a r s cs b i) := hc.1.1.2.2.2.2.2.2.2.2.1
      obtain ⟨l0, l8⟩ := job_loads (env := (cJ s).envAt k g st.data) (d := st'.data.dmem) hJ hj
        (cut_base (n := 16) rfl |>.trans h123) hdm.symm
      refine ⟨⟨hc.1.ghosts hs hnw (fun j hj => gne j (by omega)), hc.2.1, 
          (congrArg BitVec.toNat (gne 96 (by decide))).trans hc.2.2⟩, hn, hj, ?_, ?_, notMem_take_succ hj hnot fun he => ?_⟩
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (g 122) = _
        rw [h122, sub16 (by omega), Nat.sub_sub]
      · show g' 123 = off (g' 82) _
        rw [g123, gne 82 (by decide), h123, off, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add,
          Nat.mul_one]
      · rcases hne with hne | hne
        · exact hne (by rw [l0, he, hc.2.2])
        · exact hne (by rw [l8, he, hc.1.2.2.2.2.2.1])

/-- **Job `j` a match**: from `cJ s` to the loop's step, writing nothing; `PKs s b i`. -/
theorem cJ_match (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i j : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJ s) (PJ rt S σ0 m0 a s b i j) g st)
    {Sy : SState} (hm : Match ((cJ s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cKs s).i))
    (hok : quietChk [] (cJ s) (cKs s) 8 Sy = true)
    (h0 : (((cJ s).envAt k g st.data).load 8 0 8).toNat = (g 96).toNat)
    (h8 : (((cJ s).envAt k g st.data).load 8 8 8).toNat = (g 93).toNat) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st' := by
  have hg : gOf [] ((cJ s).envAt k g st.data) = g := gOf_nil
  rw [← hg]
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by simp at h2; omega) (by rw [hg]) (by rw [hg])
    (by rw [hg]; exact bCut_nib hA) (fun _ hq => by cases hq) (fun j hj => absurd hj (by simp)) fun hdm => ?_
  rw [hg]
  exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, hq.2⟩) hA.p hdm hm.df
    (fun _ _ => rfl) fun _ r cs L _ _ _ hq => by
      obtain ⟨hc, -, hj, -, h123, -⟩ := hq
      have hJ : JobsAt _ L g (kJobs a r s cs b i) := hc.1.1.2.2.2.2.2.2.2.2.1
      obtain ⟨l0, l8⟩ := job_loads (env := (cJ s).envAt k g st.data) (d := st'.data.dmem) hJ hj
        (cut_base (n := 16) rfl |>.trans h123) hdm.symm
      refine kq_done hc (.inr ?_)
      have e : (kJobs a r s cs b i)[j] = (kCol a s b i, (blkOf a s b).kappa) := by
        rw [Prod.ext_iff]
        exact ⟨by rw [← l0, h0, hc.2.2], by rw [← l8, h8, hc.1.2.2.2.2.2.1]⟩
      rw [← e]
      exact List.getElem_mem hj

/-- **`cJ s`'s walk**: the scan's head (`PJh s b i (j + 1)`, not a match) or the loop's step (`PKs s b i`). -/
theorem cJ_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i j : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJ s) (PJ rt S σ0 m0 a s b i j) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i (j + 1)) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st) st := by
  have go : ∀ {S0 S1 : SState}, run code jumpTargets cutsB (cJ s).i (cJ s).S = some
      [⟨[((SBool.cmp .eq .W64 (.load 8 0 8) (.var 96)).not, true)], S0, .at 5003⟩,
       ⟨[((SBool.cmp .eq .W64 (.load 8 8 8) (.var 93)).not, true),
          ((SBool.cmp .eq .W64 (.load 8 0 8) (.var 96)).not, false)], S1, .at 5003⟩,
       ⟨[((SBool.cmp .eq .W64 (.load 8 8 8) (.var 93)).not, false),
          ((SBool.cmp .eq .W64 (.load 8 0 8) (.var 96)).not, false)], S1, .at 4946⟩] → cJChk s S0 S1 = true →
      Eventually (step1 Host.exe) (fun st =>
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i (j + 1)) g st) ∨
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st) st :=
    fun hw hc => by
      simp only [cJChk, Bool.and_eq_true] at hc
      exact At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial⟩
        ⟨fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cJh_next h hS hs hA hm hpc hc.1.1 (.inl (ne_of_cond hc'.1))⟩),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cJh_next h hS hs hA hm hpc hc.1.2 (.inr (ne_of_cond hc'.1))⟩),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inr ⟨_, cJ_match h hS hs hA hm hpc hc.2 (eq_of_cond hc'.2.1)
          (eq_of_cond hc'.1)⟩), trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cJ0 w_cJ0_ok
  · exact go w_cJ1 w_cJ1_ok
  · exact go w_cJ2 w_cJ2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
