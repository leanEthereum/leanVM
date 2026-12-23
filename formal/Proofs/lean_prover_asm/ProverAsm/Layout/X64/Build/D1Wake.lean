module

public import ProverAsm.Layout.X64.Build.D1

/-!
# `g_powers`' dispatch (D1): the wake loop

At worker `t + 1`'s head (`cWH`, `PWt`: the counter `24 t`, the limit `24 (T - 1)`) the loop reads the worker
(region `rD`, `fresh_worker`): not parked or not started, to the next worker's head (`toWH`) or, past the last,
to `drain`'s call (`toS`); parked and started, to its thread's parker word (`cWP`, region `rD + 1`, `PWP`: the
worker's `Once` word `0` at the start and the parker word `parkerOf`, `fresh_parker`). The workers' array is
kept since the start (`array_kept`): the dispatch writes only the `Pool` and the parker words (`PoolW`).

- `cWH_step`: worker `t + 1`'s head.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- The facts at a parked started worker `t + 1`: `PWt`'s; its `Once` word `0` at the start, ghost 91 its thread's
parker word. -/
def PWP (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (k : Nat) (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t, PWt rt σs T pool wp cell sc k tb it m0 t g d ∧ WordAt m0.dmem (onceAddr wp (t + 1)) 4 0 ∧
    g 91 = parkerOf m0.dmem wp (t + 1)

end

/-- The wake loop's end test, false: another worker. -/
theorem end_false [Kraken.Labels] {env : Env} {T t : Nat}
    (h : (SBool.cmp .eq .W64 (.var 90) (.bin .add .W64 (.lit 24) (.var 89))).eval env = false)
    (h89 : env.vars 89 = BitVec.ofNat 64 (24 * t)) (h90 : env.vars 90 = BitVec.ofNat 64 (24 * (T - 1)))
    (ht : t + 1 < T) : t + 2 < T := by
  by_contra hc
  have e : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * t)) =
      BitVec.ofNat 64 (24 * (T - 1)) := by
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    congr 1
    omega
  revert h
  simp only [SBool.eval, Sym.eval, h89, h90, e, CmpOp.apply, low_W64]
  simp

/-- A walk's edge check bounds its writes. -/
theorem writes_of_edgeOk2 {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S' : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p S' lim = true) : writesWithin S' lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S' : SState}

/-- **The workers' array is kept since the start** along the dispatch: the dispatch writes only the `Pool` and
the parker words, apart from it (`PoolPre`). -/
theorem array_kept (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState}
    {d : MachineData} (hr : RunW rt σs T pool wp cell sc m0 σ d) {q : BitVec 64}
    (hq : InRange wp (workerBytes * T) q) : d.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨-, hpp, -, -⟩ := h.2.2.2.2.1
  have hnwp : NoWrap pool poolBytes := hpp.pool.2.2.2.1
  have hnww : NoWrap wp (workerBytes * T) := hpp.pool.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  refine hr.2.2 _ (.inl (.inl (.inl (.inr (.inl hq))))) (fun hw => ?_) (hpp.pool.2.2.2.2.2.2.2.2.2.1 j hj)
  rcases hw with hp | ⟨i, hi, ho, hk⟩
  · exact Fragment.not_apart hnwp hnww hp hq hpp.workers
  · obtain ⟨l, hl, he⟩ := inRange_eq hk
    exact ((hpp.parker i hi ho).2 l hl).2 (he ▸ hq)

/-- **To `drain`'s call** (`cS`) from a cut with the dispatch's regions first: the dispatch's facts, the regions
past them dropped (outer memory). -/
theorem toS (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) A P g st)
    {rest : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest) (hAa : A.aliases.lookup inTaskS = some (4, 0))
    (hP : PW rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 g st.data)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hpc : st1.pc = Host.addrOf (k + cS.i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A cS rD S' lim = true)
    (hcov : ∀ q, InLim (A.envAt k g st.data) (A.dirty ++ lim) q →
      InLim (cS.envAt k g st1.data) cS.dirty q ∨ OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q)
    (hrun : ∀ σ, RunW rt σs T pool wp cell sc m0 σ st.data →
      RunW rt σs T pool wp cell sc m0 σ st1.data) :
    ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cS
      (PW rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st1 := by
  have h87 : g 87 = addrOf ".LCPI325_0" := hP.2.2.2.2
  have hg : ∀ j < 88, gOf [] (A.envAt k g st.data) j = g j := fun _ _ => rfl
  exact ⟨_, At2.next_out (B := cS) (σ := []) (p := rD) (lim := lim) (H' := fun _ _ => False)
    (P' := PW rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) hA hm hpc hok (fresh2_none (by decide))
    (fun q hq => aliasD_at hA hAr hAa (B := cS) (rest' := []) rfl hg h87 _ q hq)
    (boundsD_at h hA (B := cS) rfl rfl rfl rfl h87 _)
    (fun q hq => hq.elim (fun hq => (hcov q hq).imp_right .inr) False.elim)
    (PR.step hP hg hm.df (hm.kept_ro hA.wf) hrun)⟩

/-- **To the next worker's head** (`cWH`, `σWW`) from worker `t + 1`, `t + 2 < T`: worker `t + 2` new. -/
theorem toWH (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) A P g st)
    {rest : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest) (hAl : A.labels = labs1)
    (hAa : A.aliases.lookup inTaskS = some (4, 0)) {t : Nat}
    (hP : PWt rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 t g st.data) (ht : t + 2 < T)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hpc : st1.pc = Host.addrOf (k + cWH.i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σWW A cWH rD S' lim = true)
    (hcov : ∀ q, InLim (A.envAt k g st.data) (A.dirty ++ lim) q →
      InLim (cWH.envAt k (gOf σWW (A.envAt k g st.data)) st1.data) cWH.dirty q ∨
        OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q)
    (hrun : ∀ σ, RunW rt σs T pool wp cell sc m0 σ st.data →
      RunW rt σs T pool wp cell sc m0 σ st1.data) :
    ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cWH
      (fun g d => ∃ t, PWt rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 t g d) g st1 := by
  obtain ⟨hPW, -, h89, h90⟩ := hP
  obtain ⟨⟨⟨hB, -⟩, -⟩, h83, h86, -, h87⟩ := id hPW
  set g' := gOf σWW (A.envAt k g st.data) with hg'
  have hg : ∀ j < 88, g' j = g j := fun j hj => gOf_low (by decide) _ hj
  have h88 : g' 88 = wp + BitVec.ofNat 64 (24 * (t + 2)) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 86) (g 89)) (BitVec.ofNat 64 48) = _
    rw [h86, h89]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have h89' : g' 89 = BitVec.ofNat 64 (24 * (t + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 89) = _
    rw [h89]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    congr 1
    omega
  have h90' : g' 90 = g 90 := rfl
  have h87' : g' 87 = addrOf ".LCPI325_0" := (hg 87 (by decide)).trans h87
  refine ⟨_, At2.next_out (B := cWH) (σ := σWW) (p := rD) (lim := lim) (H' := fun _ _ => False)
    (P' := fun g d => ∃ t, PWt rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 t g d) hA hm hpc hok
    (fresh_worker h hS8 hA hAr hAl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ h83 h87 rfl (by decide) hg (j := t + 2) ht h88
      (hA.kept.trans (hm.kept_ro hA.wf))) ?_
    (boundsD_at h hA (B := cWH) rfl rfl rfl (hg 17 (by decide)) h87' _)
    (fun q hq => hq.elim (fun hq => (hcov q hq).imp_right .inr) False.elim)
    ⟨t + 1, PR.step hPW hg hm.df (hm.kept_ro hA.wf) hrun, by omega, h89', h90'.trans h90⟩⟩
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact aliasD_at hA hAr hAa (B := cWH) (rest' := [(88, 24)]) rfl hg h87' _ q hq
  · rw [List.mem_singleton.mp hq]
    show BinOp.apply .add .W64 (g' 86) (g' 89) = g' 88 + BitVec.ofInt 64 (-24)
    rw [h88, h89', hg 86 (by decide), h86]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show 24 * (t + 2) = 24 * (t + 1) + 24 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      show BitVec.ofNat 64 24 + BitVec.ofInt 64 (-24) = 0#64 by decide, BitVec.add_zero]

end

end

/-- The `Once` test false: the worker is started, its `Once` word (region `rD`, `8`) `0`. -/
theorem once_zero [Kraken.Labels] {env : Env}
    (h : (SBool.cmp .eq .W32 (.bin .and .W32 (.load rD 8 4) (.load rD 8 4)) (.lit 0)).not.eval env = false) :
    wordOf env.mem0 (env.base rD + BitVec.ofNat 64 8) 4 = 0 := by
  have hw := ProverX64V3Clmul.Trace.wordOf_lt' env.mem0 (env.base rD + BitVec.ofNat 64 8) 4
  have hL := ProverX64V3Clmul.Trace.load_eq_wordOf' env rD 8 4
  simp only [SBool.eval, Sym.eval, Bool.not_eq_false'] at h
  rw [show (256 : Nat) ^ 4 = 2 ^ 32 from rfl] at hw
  rw [hL, ProverX64V3Clmul.Runtime.and32_self_apply hw] at h
  simp only [CmpOp.apply, NativeRustcX64.Sym.low, Width.bits, beq_iff_eq] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A started worker's parker word, new at `cWP`** (region `rD + 1`, born): data memory, not wrapping, apart
from the others (`PoolPre.parker`), the pool's memory. -/
theorem fresh_parker (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 8 Out H cWH P g st)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧ g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") {t : Nat} (ht : t + 1 < T)
    (h88 : g 88 = wp + BitVec.ofNat 64 (workerBytes * (t + 1))) {g' : Nat → BitVec 64}
    (he : ∀ j < 91, g' j = g j) (ho : WordAt m0.dmem (onceAddr wp (t + 1)) 4 0)
    (h91 : g' 91 = parkerOf m0.dmem wp (t + 1)) {d : MachineData} (hk : Kept m0.dmem d.dmem) :
    Fresh2 m0 d (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) cWP g' (rD + 1) := by
  obtain ⟨-, hpp, -, -⟩ := h.2.2.2.2.1
  obtain ⟨hpkNw, hpkA⟩ := hpp.parker (t + 1) ht ho
  set pk := parkerOf m0.dmem wp (t + 1) with hpk
  have hpm : ∀ j < 4, PoolMem pool wp T m0.dmem (pk + BitVec.ofNat 64 j) := fun j hj =>
    .inr (.inr ⟨t + 1, ht, ho, inR _ hj⟩)
  have hpm' : ∀ {q}, InRange pk 4 q → PoolMem pool wp T m0.dmem q := fun hq => by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact hpm j hj
  have he88 : ∀ j < 88, g' j = g j := fun j hj => he j (by omega)
  have h21 : (cWP.regions g')[22]? = some (pk, 4) := by
    rw [Cut.regions_get, show cWP.rs[22]? = some (91, 4) from rfl, Option.map_some, h91]
  have h22 : ∀ r b n, 23 ≤ r → (cWP.regions g')[r]? ≠ some (b, n) := fun r b n hr hb => by
    rw [Cut.regions_get, List.getElem?_eq_none (by simp [cWP, rsD, rs1, labR]; omega)] at hb
    cases hb
  intro r hr b n hb
  rcases (show r = 22 ∨ 23 ≤ r by have : rD = 21 := rfl; omega) with rfl | hr2
  · rw [h21] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    refine ⟨fun j hj => hk _ (hpp.pool.2.2.2.2.2.2.2.2.2.2.2.1 _ (hpm j hj)), hpkNw,
      fun r2 b2 n2 hne hb2 _ => ?_, fun hn => absurd (by decide) hn,
      fun _ j hj => .inl ⟨.inr (.inr (.inr (.inl (hpm j hj)))), pool_off h (hpm j hj)⟩⟩
    have dis : ∀ {b2 : BitVec 64} {n2 : Nat}, 0 < n2 → NoWrap b2 n2 → (∀ p, InRange pk 4 p → ¬ InRange b2 n2 p) →
        Apart pk 4 b2 n2 := fun hn hnw hd => Fragment.apart_of_disjoint (by decide) hn hpkNw hnw hd
    rcases (show r2 < 19 ∨ r2 = 19 ∨ r2 = 20 ∨ r2 = 21 ∨ r2 = 22 ∨ 23 ≤ r2 by omega)
      with hr2 | rfl | rfl | rfl | rfl | hr2
    · have hb2' : (cWH.regions g)[r2]? = some (b2, n2) := by
        rw [← regions_low (A := cWH.toCut) (B := cWP.toCut) (rest := [(88, 24)]) (rest' := [(88, 24), (91, 4)]) rfl
          rfl he88 (by omega)]
        exact hb2
      exact dis (rsD_pos (A := cWH.toCut) (rest := [(88, 24)]) rfl (by omega) hb2') (hA.wf.noWrap r2 b2 n2 hb2')
        fun p h1 h2 => by
          obtain ⟨i, hi, rfl⟩ := inRange_eq h2
          exact pool_off h (hpm' h1) (s1_regionOf hA (rest := [(83, 640), (87, 16), (88, 24)]) rfl rfl hg hr2 hb2' hi)
    · have e : (cWP.regions g')[19]? = some (g' 83, 640) := rfl
      rw [e, he 83 (by decide), h83] at hb2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
      exact dis (by decide) hpp.pool.2.2.2.1 fun p h1 h2 => by
        obtain ⟨j, hj, rfl⟩ := inRange_eq h1
        exact (hpkA j hj).1 h2
    · have e : (cWP.regions g')[20]? = some (g' 87, 16) := rfl
      rw [e, he 87 (by decide), h87] at hb2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
      exact dis (by decide) (lcpi0_ok (σ := σs) h hS8).1 fun p h1 h2 => by
        obtain ⟨i, hi, rfl⟩ := inRange_eq h2
        exact lcpi_notPool h hi (hpm' h1)
    · have e : (cWP.regions g')[21]? = some (g' 88, 24) := rfl
      rw [e, he 88 (by decide), h88] at hb2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
      have hnww : NoWrap wp (workerBytes * T) := hpp.pool.2.2.2.2.2.2.2.2.2.2.1
      refine dis (by decide) (ProverX64V3Clmul.Runtime.wAddr_noWrap ht hnww) fun p h1 h2 => ?_
      obtain ⟨j, hj, rfl⟩ := inRange_eq h1
      obtain ⟨i, hi, he2⟩ := inRange_eq h2
      exact (hpkA j hj).2 (he2 ▸ ProverX64V3Clmul.Runtime.wAddr_inRange ht hi)
    · exact absurd rfl hne
    · exact absurd hb2 (h22 r2 b2 n2 hr2)
  · exact absurd hb (h22 r b n hr2)

/-- **Worker `t + 1`'s head**: not parked or not started, to the next worker's head or, past the last, to `drain`'s
call; parked and started, to its thread's parker word (`cWP`). -/
theorem cWH_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cWH
      (fun g d => ∃ t, PWt rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 t g d) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cWH
        (fun g d => ∃ t, PWt rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 t g d) g st2) ∨
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cWP
        (PWP rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cS
        (PW rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2)) st := by
  obtain ⟨t, hP⟩ := hA.p
  have ht : t + 1 < T := hP.2.1
  have hPW := hP.1
  obtain ⟨⟨⟨hB, σ, hrw, -⟩, -⟩, h83, h86, -, h87⟩ := id hPW
  have hit : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hrun : ∀ {S' : SState} {st1 : MachineState}, Match (cWH.envAt k g st.data) S' st1.data →
      writesWithin S' dirtyD = true → ∀ σ, RunW rt σs T pool wp cell sc m0 σ st.data →
      RunW rt σs T pool wp cell sc m0 σ st1.data := fun hm hw σ hr =>
    RunW.walk h hS8 hA hr hm hw fun q hq => dirtyD_in h hA (rest := [(88, 24)]) rfl hit h83 hq
  have hAa : cWH.aliases.lookup inTaskS = some (4, 0) := rfl
  have toS' : ∀ {S' : SState} (st1 : MachineState), Match (cWH.envAt k g st.data) S' st1.data →
      st1.pc = Host.addrOf (k + cS.i) → edgeOk2 [] cWH cS rD S' dirtyD = true →
      ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cS
        (PW rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st1 := fun st1 hm hpc hok =>
    toS h hA (rest := [(88, 24)]) rfl hAa hPW hm hpc hok
      (fun q hq => .inl (covered_all (fun _ _ => rfl) wWH_ok.2.2.2.2.1 hq)) (hrun hm (writes_of_edgeOk2 hok))
  have toH' : ∀ {S' : SState} (st1 : MachineState), Match (cWH.envAt k g st.data) S' st1.data →
      (SBool.cmp .eq .W64 (.var 90) (.bin .add .W64 (.lit 24) (.var 89))).eval (cWH.envAt k g st.data) = false →
      st1.pc = Host.addrOf (k + cWH.i) → edgeOk2 σWW cWH cWH rD S' dirtyD = true →
      ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cWH
        (fun g d => ∃ t, PWt rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 t g d) g st1 :=
    fun st1 hm hc hpc hok => toWH h hS8 hA (rest := [(88, 24)]) rfl rfl hAa hP
      (end_false hc hP.2.2.1 hP.2.2.2 hP.2.1) hm hpc hok
      (fun q hq => .inl (covered_all (fun _ _ => rfl) wWH_ok.2.2.2.2.2 hq)) (hrun hm (writes_of_edgeOk2 hok))
  refine At2.walk (cuts := cutsD) (jt := jt) hp hA wWH ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl => .done _ (.inr (.inr (toS' st1 hl.1 hl.2.2 wWH_ok.1))),
      fun st1 hl => .done _ (.inl (toH' st1 hl.1 hl.2.1.1 hl.2.2 wWH_ok.2.2.1)),
      fun st1 hl => .done _ (.inr (.inr (toS' st1 hl.1 hl.2.2 wWH_ok.2.1))),
      fun st1 hl => .done _ (.inl (toH' st1 hl.1 hl.2.1.1 hl.2.2 wWH_ok.2.2.2.1)), fun st1 hl => ?_, trivial⟩
  -- a parked started worker, to its parker word
  obtain ⟨hm, ⟨hc1, -⟩, hpc⟩ := hl
  obtain ⟨hok, hcov⟩ := wWH_p_ok
  have hal20 : BinOp.apply .add .W64 (g 86) (g 89) = g 88 + BitVec.ofInt 64 (-24) :=
    hA.m.aliases (.bin .add .W64 (.var 86) (.var 89)) rD (-24) rfl
  have h88 : g 88 = wp + BitVec.ofNat 64 (workerBytes * (t + 1)) := by
    rw [h86, hP.2.2.1] at hal20
    simp only [BinOp.apply, low_W64, ext_W64] at hal20
    have := congrArg (· + BitVec.ofNat 64 24) hal20
    simp only [BitVec.add_assoc, show BitVec.ofInt 64 (-24) + BitVec.ofNat 64 24 = 0#64 by decide,
      BitVec.add_zero, ← BitVec.ofNat_add] at this
    rw [← this, show workerBytes * (t + 1) = 24 * t + 24 by unfold workerBytes; omega]
  have hkA : ∀ {q}, InRange wp (workerBytes * T) q → st.data.dmem.get? q = m0.dmem.get? q :=
    fun hq => array_kept h hrw hq
  obtain ⟨-, hpp, -, -⟩ := h.2.2.2.2.1
  have hmw : Mapped m0.dmem wp (workerBytes * T) := hpp.pool.2.2.2.2.2.2.2.2.2.1
  have hw0 : wordOf st.data.dmem (g 88 + BitVec.ofNat 64 8) 4 = 0 := once_zero hc1
  have ho : WordAt m0.dmem (onceAddr wp (t + 1)) 4 0 := by
    have e : ∀ i, onceAddr wp (t + 1) + BitVec.ofNat 64 i =
        wp + BitVec.ofNat 64 (workerBytes * (t + 1) + workerOnce) + BitVec.ofNat 64 i := fun _ => rfl
    have hin : ∀ i < 4, InRange wp (workerBytes * T) (onceAddr wp (t + 1) + BitVec.ofNat 64 i) := fun i hi => by
      rw [e]
      exact ProverX64V3Clmul.Runtime.worker_inRange (by omega) (by unfold workerOnce workerBytes; omega)
    refine ⟨fun i hi => by
      obtain ⟨j, hj, he⟩ := inRange_eq (hin i hi)
      rw [he]
      exact hmw j hj, ?_⟩
    rw [wordOf_congr (d' := st.data.dmem) fun i hi => (hkA (hin i hi)).symm, ← hw0, h88, add_ofNat_add]
    rfl
  set g' := gOf σWP (cWH.envAt k g st.data) with hg'
  have he : ∀ j < 91, g' j = g j := fun j hj => gOf_low (by decide) _ hj
  have h87' : g' 87 = addrOf ".LCPI325_0" := (he 87 (by decide)).trans h87
  have h91 : g' 91 = parkerOf m0.dmem wp (t + 1) := by
    show BinOp.apply .add .W64 ((cWH.envAt k g st.data).load rD 0 8) (BitVec.ofNat 64 40) = _
    rw [ProverX64V3Clmul.Trace.load_eq_wordOf']
    simp only [BinOp.apply, low_W64, ext_W64, parkerOf, threadParker]
    congr 2
    show wordOf st.data.dmem (g 88 + BitVec.ofNat 64 0) 8 = _
    rw [h88, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact wordOf_congr fun i hi => by
      have := ProverX64V3Clmul.Runtime.worker_inRange (wp := wp) (T := T) (j := t + 1) (o := 0) (i := i) ht
        (by unfold workerBytes; omega)
      rw [Nat.add_zero] at this
      exact hkA this
  refine .done _ (.inr (.inl ⟨_, At2.next (B := cWP) (σ := σWP) (p := rD + 1) (lim := dirtyD)
    (H' := fun _ _ => False) (P' := PWP rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) hA hm hpc hok
    (fresh_parker h hS8 hA ⟨hB.2.1, hB.2.2.1, hit⟩ h83 h87 hP.2.1 h88 he ho h91
      (hA.kept.trans (hm.kept_ro hA.wf))) ?_
    (boundsD_at h hA (B := cWP) rfl rfl rfl (he 17 (by decide)) h87' _)
    (fun q hq => .inl (hq.elim (fun hq => covered_all (fun _ _ => rfl) hcov hq) False.elim))
    ⟨t, ⟨PR.step hPW (fun j hj => he j (by omega)) hm.df (hm.kept_ro hA.wf) (hrun hm (writes_of_edgeOk2 hok)),
      hP.2.1, (he 89 (by decide)).trans hP.2.2.1, (he 90 (by decide)).trans hP.2.2.2⟩, ho, h91⟩⟩))
  intro q hq
  simp only [cWP, aliasW, List.append_assoc, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl | rfl
  · exact aliasD_at hA (rest := [(88, 24)]) rfl hAa (B := cWP) (rest' := [(88, 24), (91, 4)]) rfl
      (fun j hj => he j (by omega)) h87' _ q hq
  · show BinOp.apply .add .W64 (g' 86) (g' 89) = g' 88 + BitVec.ofInt 64 (-24)
    rw [he 86 (by decide), he 89 (by decide), he 88 (by decide)]
    exact hal20
  · show g' 92 = g' 91 + BitVec.ofInt 64 (-40)
    show _ = BinOp.apply .add .W64 ((cWH.envAt k g st.data).load rD 0 8) (BitVec.ofNat 64 40) + _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 40 + BitVec.ofInt 64 (-40) = 0#64 by decide, BitVec.add_zero]
    rfl

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sw : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **`RunW` across a futex wake** from the frame's base (`Sw + 8 ≤ S` bytes): it writes only its scratch stack,
none of the runtime's or the GOT's, none of what the fragment keeps. -/
theorem RunW.futex (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSw : Sw + 8 ≤ S) {σ : RtState} {d1 d2 : MachineData}
    (hr : RunW rt σs T pool wp cell sc m0 σ d1) (hk : Kept m0.dmem d1.dmem)
    (hrsp : rspOf d1 = Fragment.fragBase m0) (hso : SameOutside d1.dmem d2.dmem (scratch d1 Sw))
    (hkept : Kept d1.dmem d2.dmem) : RunW rt σs T pool wp cell sc m0 σ d2 := by
  have hpre := Fragment.callee_rtPre h.rtPre hSw hrsp hk hr.1.1 hr.1.2.1 hr.1.2.2.1 hr.1.2.2.2.1
  refine ⟨hr.1.frame hkept hso fun q hq => ⟨hpre.2.2.2.1 q (scratchRet_of_scratch hq),
      fun l hl i hi he => hpre.2.2.2.2.2 l hl i hi (he ▸ scratchRet_of_scratch hq)⟩, hr.2.1,
    fun q hq hnp hs => (hso q fun hsc => (ready_off h hS8 hq).2.1
      (Fragment.callee_scratchRet h.rtPre.1 hSw hrsp (scratchRet_of_scratch hsc))).trans (hr.2.2 q hq hnp hs)⟩

/-- A parker word's bytes written (region `rD + 1` at `cWP`) are the pool's memory. -/
theorem parker_in {t : Nat} (ht : t + 1 < T) (ho : WordAt m0.dmem (onceAddr wp (t + 1)) 4 0)
    (h91 : g 91 = parkerOf m0.dmem wp (t + 1)) {d : MachineData} {q : BitVec 64}
    (hq : InLim (cWP.envAt k g d) [(rD + 1, 0, 4)] q) : PoolW pool wp T m0.dmem q := by
  obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := hq
  rw [List.mem_singleton.mp hq'] at hb h1 h2
  have e : (cWP.envAt k g d).regions[rD + 1]? = some (g 91, 4) := rfl
  rw [e, h91] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  refine .inr ⟨t + 1, ht, ho, ?_⟩
  simp only [InRange]
  rw [BitVec.toNat_sub]
  simp at h1 h2
  omega

/-- **A byte of `cWP`'s regions** is none of a futex wake's scratch stack below the frame. -/
theorem cWP_notScratch (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSw : Sw + 8 ≤ S) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 8 Out H cWP P g st)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧ g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") {t : Nat} (ht : t + 1 < T)
    (h88 : g 88 = wp + BitVec.ofNat 64 (workerBytes * (t + 1))) (ho : WordAt m0.dmem (onceAddr wp (t + 1)) 4 0)
    (h91 : g 91 = parkerOf m0.dmem wp (t + 1)) {d : MachineData} (hd : rspOf d = Fragment.fragBase m0)
    {r : Nat} {b : BitVec 64} {n : Nat} (hb : (cWP.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat}
    (hi : i < n) : ¬ scratch d Sw (b + BitVec.ofNat 64 i) := by
  have pm : ∀ {q}, PoolMem pool wp T m0.dmem q → ¬ scratch d Sw q := fun hq hs =>
    (h.frame.sharedApart.2.2.2 _ (.inl hq)).1
      (Fragment.callee_scratchRet h.rtPre.1 hSw hd (scratchRet_of_scratch hs))
  have hb' : (cWP.regions g)[r]? = some (b, n) := hb
  rcases (show r < 19 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ 23 ≤ r by omega) with hr | rfl | rfl | rfl | rfl | hr
  · exact (b_callee h hSw (σ := σs) (fun _ h => .inl h) hd
      (s1_regionOf hA (rest := [(83, 640), (87, 16), (88, 24), (91, 4)]) rfl rfl hg hr hb hi)).2
  · rw [show (cWP.regions g)[19]? = some (g 83, 640) from rfl, h83] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact pm (.inl (inR _ hi))
  · rw [show (cWP.regions g)[20]? = some (g 87, 16) from rfl, h87] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact fun hs => ((lcpi0_ok (σ := σs) h hS8).2.2.2 i hi).2
      (Fragment.callee_scratchRet h.rtPre.1 hSw hd (scratchRet_of_scratch hs))
  · rw [show (cWP.regions g)[21]? = some (g 88, 24) from rfl, h88] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact pm (.inr (.inl (ProverX64V3Clmul.Runtime.wAddr_inRange ht hi)))
  · rw [show (cWP.regions g)[22]? = some (g 91, 4) from rfl, h91] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact pm (.inr (.inr ⟨t + 1, ht, ho, inR _ hi⟩))
  · rw [Cut.regions_get, List.getElem?_eq_none (by simp [cWP, rsD, rs1, labR]; omega)] at hb'
    cases hb'

omit [Host] in
/-- `cWP`'s walk's writes: D1's and the parker word, the source's dirty ranges first. -/
theorem limP_split {env : Env} {q : BitVec 64} (hq : InLim env (dirtyD ++ limP) q) :
    InLim env (dirtyD ++ dirtyD) q ∨ InLim env [(rD + 1, 0, 4)] q := by
  rw [limP, ← List.append_assoc] at hq
  exact inLim_append.mp hq

/-- **A parked started worker's wake**: its parker word exchanged; where it was not `-1`, to the next worker's
head or, past the last, to `drain`'s call; else a futex wake (`FutexWakeSpec` with `Sw + 8 ≤ S` bytes of stack),
to `cWF`. -/
theorem cWP_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSw : Sw + 8 ≤ S) (hwake : FutexWakeSpec Sw) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cWP
      (PWP rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cWH
        (fun g d => ∃ t, PWt rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 t g d) g st2) ∨
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cWF
        (fun g d => ∃ t, PWt rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 t g d) g st2) ∨
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cS
        (PW rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2)) st := by
  obtain ⟨t, hP, ho, h91⟩ := hA.p
  have ht : t + 1 < T := hP.2.1
  have hPW := hP.1
  obtain ⟨⟨⟨hB, σ, hrw, -⟩, -⟩, h83, h86, -, h87⟩ := id hPW
  have hit : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hrs : cWP.rs[0]? = some (17, 2888 + 8) := rfl
  have out : ∀ {d : MachineData} {q}, InLim (cWP.envAt k g d) [(rD + 1, 0, 4)] q →
      OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q := fun hq => by
    have hpm := (parker_in (pool := pool) ht ho h91 hq).mem
    exact ⟨.inr (.inr (.inr (.inl hpm))), pool_off h hpm⟩
  have hrun : ∀ {S' : SState} {st1 : MachineState}, Match (cWP.envAt k g st.data) S' st1.data →
      writesWithin S' limP = true → ∀ σ, RunW rt σs T pool wp cell sc m0 σ st.data →
      RunW rt σs T pool wp cell sc m0 σ st1.data := fun hm hw σ hr =>
    RunW.walk h hS8 hA hr hm hw fun q hq => by
      rcases inLim_append.mp hq with hq | hq
      · exact dirtyD_in h hA (rest := [(88, 24), (91, 4)]) rfl hit h83 hq
      · exact .inr (.inr (parker_in ht ho h91 hq))
  have hAa : cWP.aliases.lookup inTaskS = some (4, 0) := rfl
  have cov : ∀ {σ' : List (Nat × Sym)} {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData},
      (dirtyD ++ dirtyD).all (covered σ' [] cWP B) = true → GOk σ' [] (cWP.envAt k g st.data) g' →
      ∀ q, InLim (cWP.envAt k g st.data) (cWP.dirty ++ limP) q →
        InLim (B.envAt k g' d) B.dirty q ∨ OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q := fun hc hv q hq =>
    (limP_split hq).imp (covered_all hv hc) out
  obtain ⟨hok0, hok1, hc0, hc1⟩ := wWP_ok
  refine At2.walk (cuts := cutsD) (jt := jt) hp hA wWP ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st1 hl => .done _ (.inr (.inr (toS h hA (rest := [(88, 24), (91, 4)]) rfl hAa hPW hl.1 hl.2.2 hok0
        (cov hc0 fun _ _ => rfl) (hrun hl.1 (writes_of_edgeOk2 hok0))))),
      fun st1 hl => .done _ (.inl (toWH h hS8 hA (rest := [(88, 24), (91, 4)]) rfl rfl hAa hP
        (end_false hl.2.1.1 hP.2.2.1 hP.2.2.2 ht) hl.1 hl.2.2 hok1 (cov hc1 fun _ _ => rfl)
        (hrun hl.1 (writes_of_edgeOk2 hok1)))),
      fun st1 hl => ?_, trivial⟩
  -- the futex wake
  obtain ⟨hm, -, hpc, hret⟩ := hl
  obtain ⟨rdi, rdx, rsp⟩ := wWP_futex_regs
  obtain ⟨hok, hcov⟩ := wWP_futex_ok
  have hw := writes_of_callOk2 hok
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs hm rsp
  have hrw1 := hrun hm hw σ hrw
  have hpre := Fragment.callee_rtPre h.rtPre hSw hrsp hk1 hrw1.1.1 hrw1.1.2.1 hrw1.1.2.2.1 hrw1.1.2.2.2.1
  have hal20 : BinOp.apply .add .W64 (g 86) (g 89) = g 88 + BitVec.ofInt 64 (-24) :=
    hA.m.aliases (.bin .add .W64 (.var 86) (.var 89)) rD (-24) rfl
  have h88 : g 88 = wp + BitVec.ofNat 64 (workerBytes * (t + 1)) := by
    rw [h86, hP.2.2.1] at hal20
    simp only [BinOp.apply, low_W64, ext_W64] at hal20
    have := congrArg (· + BitVec.ofNat 64 24) hal20
    simp only [BitVec.add_assoc, show BitVec.ofInt 64 (-24) + BitVec.ofNat 64 24 = 0#64 by decide,
      BitVec.add_zero, ← BitVec.ofNat_add] at this
    rw [← this, show workerBytes * (t + 1) = 24 * t + 24 by unfold workerBytes; omega]
  refine (At2.call (B := cWF) (σ := []) (res := []) (resM := []) (p := rD) (lim := limP) (clim := []) (cp := [])
    (Rc := scratch st1.data Sw) (H' := fun _ _ => False)
    (P' := fun g d => ∃ t, PWt rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 t g d)
    hA hm ⟨hpc, hret⟩ hwake ⟨⟨hpre.1, by rw [show reg st1.data .rdi = _ from hm.regs _ _ rdi]; rfl,
      .inr (by rw [show reg st1.data .rdx = _ from hm.regs _ _ rdx]; rfl)⟩, hm.df.trans hB.1⟩ rfl hok
    fun st2 hq => ?_).mono fun _ h => .inr (.inl ⟨_, h⟩)
  obtain ⟨⟨hso, hsv⟩, hdf2⟩ := hq
  have hgc : ∀ j, gC [] [] [] (cWP.envAt k g st.data) st2.data j = g j := fun j =>
    gC_gok [] [] [] _ st2.data j (by simp [exOf])
  have h87' := (hgc 87).trans h87
  refine ⟨{ frame := hso.mono fun q hq => .inr (.inl hq)
            rc := fun q hq => .inl (outB_below h hS8 (Fragment.callee_scratch h.rtPre.1 hSw hrsp hq).1)
            apart := fun r b n hr i hi => cWP_notScratch h hS8 hSw hA ⟨hB.2.1, hB.2.2.1, hit⟩ h83 h87 ht h88 ho h91
              hrsp hr hi
            kept := hsv.2
            saved := hsv.1 },
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide),
    fun q hq => aliasD_at hA (rest := [(88, 24), (91, 4)]) rfl hAa (B := cWF) (rest' := []) rfl
      (fun j _ => hgc j) h87' _ q hq,
    boundsD_at h hA (B := cWF) rfl rfl rfl (hgc 17) h87' _, fun q hq => ?_,
    ⟨t, PR.step hPW (fun j _ => hgc j) (hdf2.trans hB.1.symm) ((hm.kept_ro hA.wf).trans hsv.2)
      (fun σ' hr => RunW.futex h hS8 hSw (hrun hm hw σ' hr) hk1 hrsp hso hsv.2),
      ht, (hgc 89).trans hP.2.2.1, (hgc 90).trans hP.2.2.2⟩⟩
  rcases hq with hq | hq
  · rw [List.append_nil] at hq
    rcases limP_split hq with hq | hq
    · exact .inl (covered_all (gC_gok [] [] [] _ st2.data) hcov hq)
    · exact .inr (.inr (.inl (out hq)))
  · exact hq.elim

/-- **After the futex wake**: to the next worker's head or, past the last, to `drain`'s call. -/
theorem cWF_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cWF
      (fun g d => ∃ t, PWt rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 t g d) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cWH
        (fun g d => ∃ t, PWt rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 t g d) g st2) ∨
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cS
        (PW rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2)) st := by
  obtain ⟨t, hP⟩ := hA.p
  have hPW := hP.1
  obtain ⟨⟨⟨hB, -⟩, -⟩, h83, -, -, -⟩ := id hPW
  have hrun : ∀ {S' : SState} {st1 : MachineState}, Match (cWF.envAt k g st.data) S' st1.data →
      writesWithin S' dirtyD = true → ∀ σ, RunW rt σs T pool wp cell sc m0 σ st.data →
      RunW rt σs T pool wp cell sc m0 σ st1.data := fun hm hw σ hr =>
    RunW.walk h hS8 hA hr hm hw fun q hq => dirtyD_in h hA (rest := []) rfl hB.2.2.2.1 h83 hq
  have hAa : cWF.aliases.lookup inTaskS = some (4, 0) := rfl
  obtain ⟨hok0, hok1, hc0, hc1⟩ := wWF_ok
  refine At2.walk (cuts := cutsD) (jt := jt) hp hA wWF ⟨trivial, trivial, trivial⟩
    ⟨fun st1 hl => .done _ (.inr (toS h hA (rest := []) rfl hAa hPW hl.1 hl.2.2 hok0
        (fun q hq => .inl (covered_all (fun _ _ => rfl) hc0 hq)) (hrun hl.1 (writes_of_edgeOk2 hok0)))),
      fun st1 hl => .done _ (.inl (toWH h hS8 hA (rest := []) rfl rfl hAa hP
        (end_false hl.2.1.1 hP.2.2.1 hP.2.2.2 hP.2.1) hl.1 hl.2.2 hok1
        (fun q hq => .inl (covered_all (fun _ _ => rfl) hc1 hq)) (hrun hl.1 (writes_of_edgeOk2 hok1)))), trivial⟩

end

end ProverAsm.Layout.X64.Build
