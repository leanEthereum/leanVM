module

public import ProverAsm.Bus.X64.Balance.Decompose.KJobs
public import ProverAsm.Bus.X64.Balance.Decompose.WalkJobs
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Stops

/-!
# `prove_balance`'s jobs loop: a job's column and `mle_eval_par`

At job `j` (`cJb s`) the code reads its column and `κ` (region 7) and reaches the column's slice (`cJc s`, region 8,
16 bytes of the inputs: `cols[col]`'s buffer and length), `cJc_edge`. Its panics, `κ` past `μ` or the column past
`cols`' length, are never reached (`cJb_job`): a job comes from a block with no owner, a framework block
(`owner_none_fw`), whose columns are the framework's five (`fw_cols`) and whose `κ` is within `μ` (`kappa_le_mu`), so
every job is (`sideJobs_ok`). `cJb_walk` bundles the leaves.

`cJc s`'s walk is one call, `mle_eval_par` of the column at `ζ`'s first `κ` scalars, its value at `1248`
(`cJm s`). `cJc_walk` takes that call as the hypothesis `hmle`, stated on the call's leaf: from it the code returns
at `cJm s` with the value written, or stops. `hmle` is discharged by `MleEvalParSpec` (lane B's
`Contract/Commit/MleEvalPar.lean`) after union 8 (`b-mleeval`): the call's `MleEvalParPre` needs `PoolReady`,
`RodataSafe`, `SharedApart`, `PanicFree`, `TablesAt oodTables`, `VtablesAt (mleEvalVtables ++ fillEqVtables)`, the
`tls_index` words and `IN_TASK` clear, facts `PSideG` does not carry yet; and `mleValue` of the column is the
model's `mleK` of it at the point.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

/-- Job `j` of side `s` on the claims `cs0`: its column and `κ`. -/
def jobOf (a : BalanceArgs) (r : List E × E × List E) (s : Nat) (cs0 : List ColumnClaim) (j : Nat) : Nat × Nat :=
  (sideJobs a r s cs0).getD j (0, 0)

/-- **A block with no owner is a framework block**: on the push or the pull side, one of the first three. -/
theorem owner_none_fw {a : BalanceArgs} {s b : Nat} (hs : s < 3) (hb : b < (sideBlks a s).length)
    (hn : (sideOwners a s).getD b none = none) : s < 2 ∧ b < 3 := by
  have hbo : b < (sideOwners a s).length := (sideOwners_len a hs).symm ▸ hb
  rcases Nat.lt_or_ge s 2 with h2 | h2
  · refine ⟨h2, Nat.lt_of_not_le fun h3 => ?_⟩
    obtain ⟨bbs, e⟩ : ∃ bbs, sideOwners a s = ownersOf 3 bbs := by
      obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
    rw [e] at hn hbo
    simp only [ownersOf, List.length_append, List.length_replicate, List.length_map] at hbo
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 3 := ⟨b - 3, by omega⟩
    have hc : c < bbs.length := by omega
    simp [ownersOf, List.getD_eq_getElem?_getD, hc] at hn
  · obtain rfl : s = 2 := by omega
    exact absurd hn (count_owned hbo)

/-- **A framework block's columns** are the framework's five (`memory0` to `bytecodeFinalCounters`). -/
theorem fw_cols {a : BalanceArgs} {s b : Nat} (hs : s < 2) (hb3 : b < 3) (hb : b < (sideBlks a s).length) :
    ∀ c ∈ ((sideBlks a s)[b]'hb).coords, ∀ i, (c = .col i ∨ ∃ k, c = .scaled i k) → i < 5 := by
  intro c hc i hi
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  all_goals
    interval_cases b <;>
    rcases hi with rfl | ⟨k, rfl⟩ <;>
    simp [sideBlks, push, pull, sidesOf, frameworkPush, frameworkPull, bytecodeBlock, Block.full, memory0, memory1,
      memory2, memoryFinalCounters, bytecodeFinalCounters] at hc <;>
    omega

/-- **The jobs a block's coordinates add** satisfy `P` when each `Col` or `Scaled` coordinate's column at the block's
`κ` does. -/
theorem foldl_coordJob {P : Nat × Nat → Prop} {cl : List ColumnClaim} {pt : List E} {κ : Nat} :
    ∀ (cs : List Coord) (js : List (Nat × Nat)), (∀ x ∈ js, P x) →
      (∀ c ∈ cs, ∀ i, (c = .col i ∨ ∃ k, c = .scaled i k) → P (i, κ)) →
      ∀ x ∈ cs.foldl (coordJob cl pt κ) js, P x
  | [], _, hj, _ => hj
  | c :: cs, js, hj, hc => by
    refine foldl_coordJob cs _ ?_ fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')
    have hadd : ∀ i, (c = .col i ∨ ∃ k, c = .scaled i k) →
        ∀ x ∈ (if !knownClaim cl i pt && !js.contains (i, κ) then js ++ [(i, κ)] else js), P x := by
      intro i hi x hx
      split at hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact hj x hx
        · rw [List.mem_singleton] at hx
          subst hx
          exact hc c List.mem_cons_self i hi
      · exact hj x hx
    cases c with
    | col i => exact hadd i (.inl rfl)
    | scaled i k => exact hadd i (.inr ⟨k, rfl⟩)
    | const _ => exact hj
    | prod _ _ _ => exact hj
    | index => exact hj
    | publicCol _ => exact hj
    | sum _ => exact hj

/-- **The first `b` blocks' jobs**: each a framework column, at a `κ` within the side's `μ`. -/
theorem blocksRun_jobs {a : BalanceArgs} {r : List E × E × List E} {s : Nat} {cs0 : List ColumnClaim} (hs : s < 3) :
    ∀ b ≤ (sideBlks a s).length, ∀ x ∈ (blocksRun a r s cs0 b).2, x.1 < 5 ∧ x.2 ≤ (sideLay a s).mu
  | 0, _ => by simp [blocksRun]
  | b + 1, hb => by
    rw [blocksRun_succ (by omega)]
    unfold decomposeStep
    split
    · exact blocksRun_jobs hs b (by omega)
    · rename_i hn
      obtain ⟨hs2, hb3⟩ := owner_none_fw hs (by omega) hn
      exact foldl_coordJob _ _ (blocksRun_jobs hs b (by omega))
        fun c hc i hi => ⟨fw_cols hs2 hb3 (by omega) c hc i hi, kappa_le_mu hs2 (by omega)⟩

/-- **Side `s`'s jobs**: each a framework column, at a `κ` within the side's `μ`. -/
theorem sideJobs_ok {a : BalanceArgs} {r : List E × E × List E} {s : Nat} {cs0 : List ColumnClaim} (hs : s < 3)
    {x : Nat × Nat} (hx : x ∈ sideJobs a r s cs0) : x.1 < 5 ∧ x.2 ≤ (sideLay a s).mu :=
  blocksRun_jobs hs _ (Nat.le_refl _) x hx

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **At job `j`'s column**: `JbF`, the column (ghost 142) within `cols`, `κ` (141) within `μ`, the column's slice's
address (148). -/
def JcF (s j : Nat) (cs0 : List ColumnClaim) (r : List E × E × List E) (cs : List ColumnClaim)
    (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  JbF a s j cs0 r cs L g d ∧ (g 142).toNat = (jobOf a r s cs0 j).1 ∧ (g 141).toNat = (jobOf a r s cs0 j).2 ∧
    (jobOf a r s cs0 j).1 < a.cols.length ∧ (jobOf a r s cs0 j).2 ≤ r.2.2.length ∧
    g 148 = off (BitVec.ofNat 64 (stackArg m0 2)) (16 * (jobOf a r s cs0 j).1)

/-- **At job `j`'s column** (`cJc s`). -/
def PJc (s j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSideG rt S σ0 m0 a s (fun r => jobsRun a r s j) claimsW jobsW noObs fun r cs L g d =>
    ∃ cs0, JcF m0 a s j cs0 r cs L g d

/-- **Job `j`'s value computed**: `JcF`, at ghosts 144 to 146 the column's multilinear at `ζ`'s first `κ`. -/
def JmF (s j : Nat) (r : List E × E × List E) (cs : List ColumnClaim) (L : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cs0, JcF m0 a s j cs0 r cs L g d ∧ wordsBytes [g 144, g 145, g 146] =
    (mleK (a.colsA.getD (jobOf a r s cs0 j).1 #[]) (r.2.2.take (jobOf a r s cs0 j).2)).toBytes

/-- **After `mle_eval_par`** (`cJm s`): job `j`'s value at `1248` (`JmF`). -/
def PJm (s j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSideG rt S σ0 m0 a s (fun r => jobsRun a r s j) claimsW jobsW noObs (JmF m0 a s j)

end

/-- A `cmp x, y; ja` not taken: `x ≤ y`. -/
theorem cond_le [Kraken.Labels] {env : Env} {x y : Sym}
    (h : ((SBool.cmp .ult .W64 x y).not.and (SBool.cmp .eq .W64 x y).not).eval env = false) :
    (x.eval env).toNat ≤ (y.eval env).toNat := by
  change (!((low .W64 (x.eval env)).ult (low .W64 (y.eval env))) &&
    !(decide (low .W64 (x.eval env) = low .W64 (y.eval env)))) = false at h
  rw [low_W64, low_W64, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.not_eq_false', decide_eq_true_iff] at h
  rcases h with h | h
  · exact Nat.le_of_lt (BitVec.lt_def.mp (BitVec.ult_iff_lt.mp h))
  · rw [h]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **Column `col`'s slice**: 16 bytes of the inputs at `cols + 16 col`, `col` within `cols`. -/
theorem col_region (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {col : Nat}
    (hcol : col < a.cols.length) {d : DataMem} (hin : InputsKept a m0 d) :
    RgOk σ0 S pool wp T sc a m0 d (off (BitVec.ofNat 64 (stackArg m0 2)) (16 * col)) 16 false := by
  obtain ⟨-, -, -, -, -, -, -, -, hcl, -⟩ := id h
  have hC := fun (d' : DataMem) (hd : InputsKept a m0 d') => (hcl d' hd).2.2.2.2.2.2.1
  refine .of_input <| input_region h hS (by decide) (nowrap_sub (hC _ hin).1 (by omega))
    (fun t ht => inputs_words (m0 := m0) (n := 2) (fun u hu d' hd => ?_) (show t < 8 * 2 by omega)) hin
  obtain ⟨h0, h8, -⟩ := (hC d' hd).2.2 col hcol
  obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
  · exact ⟨_, by simpa using h0⟩
  · refine ⟨a.cols[col].length, ?_⟩
    show UsizeAt d' (BitVec.ofNat 64 (stackArg m0 2) + BitVec.ofNat 64 (16 * col) + BitVec.ofNat 64 (8 * 1)) _
    rw [off_off]
    exact h8

/-- A new region's facts (`RgOk`) as `fresh_ro` takes them, for a region `r` born or not as `B` says. -/
theorem RgOk.fresh {B : Cut2} {r : Nat} {d : DataMem} {x : BitVec 64} {n : Nat}
    (h : RgOk σ0 S pool wp T sc a m0 d x n (decide (r ∈ B.born))) :
    Mapped d x n ∧ NoWrap x n ∧ Apart x n (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) ∧
      Apart x n (reg m0 .rdi) 120 ∧ (r ∉ B.born → ∀ i < n, ¬Out σ0 S pool wp T sc a m0 (x + BitVec.ofNat 64 i)) ∧
      (r ∈ B.born → ∀ i < n, Out σ0 S pool wp T sc a m0 (x + BitVec.ofNat 64 i) ∨
        m0.dmem.get? (x + BitVec.ofNat 64 i) = none) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hb => h.2.2.2.2.1 (by simpa using hb),
    fun hb => h.2.2.2.2.2 (by simpa using hb)⟩

/-- **`cols`' length** is the third stack argument's (ghost 25). -/
theorem cols_len (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} (hag : ArgsG g m0) :
    (g 25).toNat = a.cols.length := by
  obtain ⟨-, -, -, -, -, -, -, hia, -⟩ := id h
  have hlt : a.cols.length < 2 ^ 64 := by
    have := hia.2.2.2.2.2.2.1.1
    unfold NoWrap at this
    omega
  rw [args_ofNat h hag (k := 2) (by decide), ← hia.2.2.2.2.2.2.2.1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (hia.2.2.2.2.2.2.2.1 ▸ hlt)]

/-- **Job `j` at `cJb s`**: its column (region 7's word at `0`) within `cols`, its `κ` (at `8`) within `μ` (ghost 56):
`sideJobs_ok`, and `cols` holds at least the framework's five columns. -/
theorem cJb_job (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s j : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJb s) (PJb rt S σ0 m0 a s j) g st) :
    (((cJb s).envAt k g st.data).load 7 0 8).toNat < (g 25).toNat ∧
      (((cJb s).envAt k g st.data).load 7 8 8).toNat ≤ (g 56).toNat := by
  obtain ⟨-, -, hag, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -, fs, cs, -, -, L, -, -, -, -, -, -, -, cs0, hq⟩ :=
    hA.p
  obtain ⟨-, hj, -, hJ, h143, hmu, -⟩ := hq
  obtain ⟨-, -, h56, -⟩ := hDS
  have hb7 : ((cJb s).envAt k g st.data).base 7 = off (g 82) (16 * j) :=
    (cut_base (c := cJb s) (j := 143) (n := 16) rfl).trans h143
  obtain ⟨l0, l8⟩ := job_loads hJ hj hb7 rfl
  have hx := sideJobs_ok hs (List.getElem_mem hj)
  have h5 : 5 ≤ a.cols.length := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h5, -⟩ := h
    exact h5
  have hz : zeta.length = (sideLay a s).mu := hmu
  rw [l0, l8, cols_len h hag, h56, hz]
  exact ⟨by omega, hx.2⟩

/-- **Job `j`'s column**: from `cJb s`, `κ` within `μ` and the column within `cols`, to `cJc s` under `σJc`, region 8
the column's slice; `PJb s j` to `PJc s j`. -/
theorem cJc_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s j : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJb s) (PJb rt S σ0 m0 a s j) g st) {Sy : SState}
    (hm : Match ((cJb s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cJc s).i))
    (hok : quietChk σJc (cJb s) (cJc s) 8 Sy = true)
    (hcol : (SBool.not (SBool.cmp .ult .W64 (.load 7 0 8) (.var 25))).eval ((cJb s).envAt k g st.data) = false)
    (hκ : ((SBool.cmp .ult .W64 (.load 7 8 8) (.var 56)).not.and (SBool.cmp .eq .W64 (.load 7 8 8) (.var 56)).not).eval
      ((cJb s).envAt k g st.data) = false) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJc s) (PJc rt S σ0 m0 a s j)
      (gOf σJc ((cJb s).envAt k g st.data)) st' := by
  simp only [quietChk, Bool.and_eq_true, List.isEmpty_iff] at hok
  obtain ⟨⟨he, hcv⟩, hmem⟩ := hok
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  set env := (cJb s).envAt k g st.data with henv
  set g' := gOf σJc env with hg'
  have glt : ∀ i < 141, g' i = g i := fun i hi =>
    sv_eval_of (fun q hq he => by
      simp only [σJc, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp at he <;> omega) _
  have g143 : g' 143 = g 143 := sv_eval_of (by decide) _
  have g142 : g' 142 = env.load 7 0 8 := rfl
  have g141 : g' 141 = env.load 7 8 8 := rfl
  have g148 : g' 148 = g 24 + BinOp.apply .shl .W64 (env.load 7 0 8) (BitVec.ofNat 64 4) := rfl
  have hag : ArgsG g m0 := hA.p.2.2.1
  have hin : InputsKept a m0 st.data.dmem := hA.p.2.1
  have hin' : InputsKept a m0 st'.data.dmem := by rw [hdm]; exact hin
  -- the column within `cols`: `cols`' length the third stack argument's
  have h25 : (g 25).toNat = a.cols.length := cols_len h hag
  have hc : (env.load 7 0 8).toNat < a.cols.length := h25 ▸ cond_lt hcol
  have e148 : g' 148 = off (BitVec.ofNat 64 (stackArg m0 2)) (16 * (env.load 7 0 8).toNat) := by
    rw [g148, args_ofNat h hag (k := 1) (by decide), shl4 rfl]
  -- region 7, job `j`, and region 8, the column's slice
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, L0, _, _, _, hB0, _, _, _, cs00, hq0⟩ := hA.p
  obtain ⟨-, hj0, -, hJ0, h1430, -, -⟩ := hq0
  have hR7 := heap_region (pool := pool) (wp := wp) (T := T) (sc := sc) h hS hB0
    ((jobs_blk hJ0 (by omega)).mono fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
      · exact List.mem_append_right _ hx)
    (o := 16 * j) (m := 16) (by have := hJ0.2.1; omega) (by decide)
  have hF : Fresh2 m0 st'.data (Out σ0 S pool wp T sc a m0) (cJc s) g' 7 :=
    fresh_ro (B := cJc s) (n := 9) rfl
      (fun r h2 hr => by
        show r ∈ c0.ro ++ [7, 8]
        rcases Nat.lt_or_ge r 7 with h7 | h7
        · exact List.mem_append_left _ (c0_ro_got r h7 h2)
        · rcases Nat.lt_or_ge r 8 with h8 | h8
          · obtain rfl : r = 7 := by omega
            simp
          · obtain rfl : r = 8 := by omega
            simp)
      (by rw [Cut.regions_get]; rfl) (by rw [Cut.regions_get]; rfl)
      ((glt 17 (by decide)).trans (base17 hA)) ((glt 5 (by decide)).trans (hA.fixed.regs .rdi))
      fun r hr b n hb => by
        have hr9 : r < 9 := Classical.byContradiction fun hc => by
          rw [Cut.regions_get, List.getElem?_eq_none (by show (c0.rs ++ _).length ≤ r; rw [c0_rs]; simp; omega)]
            at hb
          cases hb
        rw [Cut.regions_get, show (cJc s).rs = c0.rs ++ [(143, 16), (148, 16)] from rfl, c0_rs] at hb
        obtain rfl | rfl : r = 7 ∨ r = 8 := by omega
        · simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          rw [g143, h1430]
          rw [← hdm] at hR7
          exact RgOk.fresh (B := cJc s) hR7
        · simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          rw [e148]
          exact RgOk.fresh (B := cJc s) (col_region h hS hc hin')
  refine hA.next (σ := σJc) (p := 8) (lim := []) hm hpc he (fun r hr => hF r (by omega)) (fun q hq => ?_)
    (fun q hq => ?_) (fun x hx => hx.imp_left fun hx => covered_all (ex := []) (fun _ _ => rfl) hcv hx) ?_
  · simp only [show (cJc s).aliases = [(addS (.var 24) (.bin .shl .W64 (.var 142) (.lit 4)), 8, 0)] from rfl,
      List.mem_singleton] at hq
    subst hq
    show g' 24 + BinOp.apply .shl .W64 (g' 142) (BitVec.ofNat 64 4) = _
    rw [cut_base (c := cJc s) (j := 148) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero, ← henv, ← hg', g148,
      glt 24 (by decide), g142]
  · exact alignD_ok h hS (region0 (c := cJc s) rfl ((glt 17 (by decide)).trans (base17 hA))) q hq
  -- the side's facts: memory as it was, job `j`'s column and `κ`
  refine PSideG.keep h (by omega) (PSideG.same (fun _ _ _ _ _ _ hd hq => hq.imp fun _ hq => JbF.keep
    (fun _ _ => rfl) hd hq) hA.p hdm hm.df) (hm.df.trans hA.p.1) hin' (fun _ h => h) (fun _ h => h)
    (fun _ hne => absurd rfl hne) (fun i hi => glt i (by omega))
    (jobsW_ghosts (glt 82 (by decide)) (glt 84 (by decide))) (claimsW_ghosts (glt 34 (by decide)) (glt 35 (by decide)))
    fun σ r cs L hDS _ _ hq => ?_
  obtain ⟨cs0, hq⟩ := hq
  have hb := JbF.keep (g' := g') (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact glt 82 (by decide)
    · exact glt 83 (by decide)
    · exact glt 84 (by decide)
    · exact g143
    · exact glt _ (by omega)) rfl hq
  obtain ⟨-, hj, -, hJ, h143, hmu, -⟩ := hq
  have hb7 : env.base 7 = off (g 82) (16 * j) := (cut_base (c := cJb s) (j := 143) (n := 16) rfl).trans h143
  obtain ⟨l0, l8⟩ := job_loads hJ hj hb7 hdm.symm
  have hjob : jobOf a r s cs0 j = (sideJobs a r s cs0)[j] := by
    rw [jobOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hk : (env.load 7 8 8).toNat ≤ (g 56).toNat := cond_le hκ
  refine ⟨cs0, hb, by rw [← henv, ← hg', g142, hjob, l0], by rw [← henv, ← hg', g141, hjob, l8],
    by rw [hjob, ← l0]; exact hc, ?_, by rw [← henv, ← hg', e148, hjob, l0]⟩
  rw [hjob, ← l8, ← hDS.2.2.1]
  exact hk

/-- **`cJb s`'s walk**: the column's slice (`cJc s`, `PJc s j`). Its panics (`κ` past `μ`, the column past `cols`)
are never reached (`cJb_job`). -/
theorem cJb_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s j : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJb s) (PJb rt S σ0 m0 a s j) g st) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJc s) (PJc rt S σ0 m0 a s j) g st) st := by
  have go : ∀ {S0 S1 : SState}, run code jumpTargets cutsB (cJb s).i (cJb s).S = some
      [⟨[((SBool.cmp .ult .W64 (.load 7 8 8) (.var 56)).not.and (SBool.cmp .eq .W64 (.load 7 8 8) (.var 56)).not,
          true)], S0, .at 5415⟩,
       ⟨[((SBool.cmp .ult .W64 (.load 7 0 8) (.var 25)).not, true),
          ((SBool.cmp .ult .W64 (.load 7 8 8) (.var 56)).not.and (SBool.cmp .eq .W64 (.load 7 8 8) (.var 56)).not,
            false)], S1, .at 5423⟩,
       ⟨[((SBool.cmp .ult .W64 (.load 7 0 8) (.var 25)).not, false),
          ((SBool.cmp .ult .W64 (.load 7 8 8) (.var 56)).not.and (SBool.cmp .eq .W64 (.load 7 8 8) (.var 56)).not,
            false)], S1, .at 5264⟩] →
      cJbChk s S1 = true → Eventually (step1 Host.exe) (fun st =>
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJc s) (PJc rt S σ0 m0 a s j) g st) st :=
    fun hw cE => At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun _ ⟨_, hc, _⟩ => absurd (cond_gt hc.1) (Nat.not_lt.mpr (cJb_job h hs hA).2),
       fun _ ⟨_, hc, _⟩ => absurd (cond_ge hc.1) (Nat.not_le.mpr (cJb_job h hs hA).1),
       fun _ ⟨hm, hc, hpc⟩ => .done _ ⟨_, cJc_edge h hS hs hA hm hpc cE hc.1 hc.2.1⟩, trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cJb0 w_cJb0_ok
  · exact go w_cJb1 w_cJb1_ok
  · exact go w_cJb2 w_cJb2_ok

/-- **`cJc s`'s walk**: the call of `mle_eval_par` (`cbM s`), taken as `hmle` on the call's leaf: from it the code
returns at `cJm s` with the column's multilinear at `ζ`'s first `κ` at `1248` (`PJm s j`), or stops. `hmle` is
`MleEvalParSpec`'s, discharged after union 8 (`b-mleeval`). -/
theorem cJc_walk (hp : Placed code k) {s j : Nat} (hs : s < 3)
    (hmle : ∀ {g : Nat → BitVec 64} {st : MachineState} {lf : Leaf} {st1 : MachineState},
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJc s) (PJc rt S σ0 m0 a s j) g st →
      leafOk (cJc s) (.callTo (cbM s)) lf = true → lf.Holds ((cJc s).envAt k g st.data) k st1 →
      lf.stop = .call mleEvalParSym 5274 → Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨
        ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJm s) (PJm rt S σ0 m0 a s j) g' st2) st1)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJc s) (PJc rt S σ0 m0 a s j) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJm s) (PJm rt S σ0 m0 a s j) g st) st := by
  have go : ∀ {S0 : SState}, run code jumpTargets cutsB (cJc s).i (cJc s).S = some
      [⟨[], S0, .call mleEvalParSym 5274⟩] → cJcChk s S0 = true → Eventually (step1 Host.exe) (fun st => AtStop st ∨
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJm s) (PJm rt S σ0 m0 a s j) g st) st :=
    fun hw hc => At2.walk hp hA hw ⟨rfl, trivial⟩ ⟨fun _ hl => hmle hA hc hl rfl, trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cJc0 w_cJc0_ok
  · exact go w_cJc1 w_cJc1_ok
  · exact go w_cJc2 w_cJc2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
