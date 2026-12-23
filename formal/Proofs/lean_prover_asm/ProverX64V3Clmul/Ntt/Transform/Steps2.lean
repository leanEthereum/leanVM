module

public import ProverX64V3Clmul.Ntt.Transform.Steps1
public import ProverAsm.Commit.X64.LeafHash.Basic

/-!
# `transform`'s plan: from `c106` to `c157`

`Call.s106` (`c106` to `c140`, `par_log`, ghost `23`) and `Call.s140` (`c140` to `c157`: `L2 / num_ntts`, the
division at 156, and `deep_start`, ghosts `24` to `26`), on `Steps1`'s pattern. `TOPOLOGY`'s words at a cut are the
entry's (`Call.topo_load`): no walk writes them, and they are none of the frame's, the source's or the outer memory.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat inRange_add)
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform
open ProverAsm.Model.Ntt (fit l2Words l3Words parLog Plan)

set_option Elab.async false

@[expose] public section

/-- A word whose number is `n` is `n`. -/
theorem ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h ▸ x.isLt), h])

section
variable [Host] {k : Nat} {c : Call} {PM : PMem}

/-- **`TOPOLOGY`'s words at a cut** of the walks (region `5`, a label region): as at the entry. -/
theorem Call.topo_load (hp : Pre c) {A : Cut2} {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st) (hAp : Plain A)
    (hl : A.labels.lookup topologyLabel = some 5) {o v : Nat} (ho : o + 8 ≤ 20)
    (hw : WordAt c.m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8 v) :
    (A.envAt k g st.data).load 5 o 8 = BitVec.ofNat 64 v := by
  have hb5 : (A.envAt k g st.data).base 5 = addrOf topologyLabel := hA.m.labels topologyLabel 5 hl
  obtain ⟨hall, hpw⟩ := hp.entry_facts
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hpw hall
  obtain ⟨⟨-, -, -, -, aFT⟩, ⟨-, -, -, -⟩, ⟨-, -, -⟩, ⟨-, aST⟩, -⟩ := hpw
  obtain ⟨-, -, -, ⟨hnS, -⟩, -, ⟨hnT, hmT⟩⟩ := hall
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hsame : ∀ j < 8, st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      c.m0.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
    intro j hj
    have e : addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 j =
        addrOf topologyLabel + BitVec.ofNat 64 (o + j) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    have hq : (addrOf topologyLabel + BitVec.ofNat 64 (o + j)).toNat = (addrOf topologyLabel).toNat + (o + j) :=
      toNat_add_ofNat _ _ (by unfold NoWrap at hnT; omega)
    refine hA.frame _ fun hx => ?_
    rcases hx with ⟨q, hq', b, sz, hb, h1, h2⟩ | hx | hx | hx
    · obtain rfl := hAp.dirty q hq'
      rw [regions_at hAp.r0, h17] at hb
      cases hb
      unfold Apart at aFT
      simp only at h1 h2
      rw [hq] at h1 h2
      simp only [fsz] at aFT h1 h2
      omega
    · unfold Call.heap at hx
      rw [inRange_iff hnS] at hx
      unfold Apart at aST
      omega
    · refine hx ⟨(addrOf topologyLabel, 20), ?_, inRange_add _ (show o + j < 20 by omega)⟩
      unfold Call.regs
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))
    · unfold Unm at hx
      have := hmT (o + j) (by omega)
      rw [Option.isNone_iff_eq_none.mp hx] at this
      cases this
  have hagree : wordOf st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8 =
      wordOf c.m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8 := by
    unfold wordOf
    congr 1
    exact List.map_congr_left fun j hj => by rw [hsame j (List.mem_range.mp hj)]
  refine ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) ?_
  show WordAt st.data.dmem _ _ _
  rw [hb5]
  exact ⟨fun j hj => by rw [hsame j hj]; exact hw.1 j hj, hagree.trans hw.2⟩

/-- The thread count is below `2^60`: the pool's workers' array, `24` bytes a worker, does not wrap around. -/
theorem Pre.T_lt (hp : Pre c) : c.T < 2 ^ 60 := by
  have hnw := hp.pre.2.2.2.1.2.1.pool.2.2.2.2.2.2.2.2.2.2.1
  unfold NoWrap workerBytes at hnw
  omega

omit [Host] in
/-- A thread count below `2^60` rounds up to a power of two in `[1, 2^60]`. -/
theorem npo_lt {T : Nat} (h1 : 1 ≤ T) (hT : T < 2 ^ 60) : 0 < T.nextPowerOfTwo ∧ T.nextPowerOfTwo < 2 ^ 64 := by
  rcases Nat.lt_or_ge T 2 with h | h
  · rw [show T = 1 by omega, Nat.nextPowerOfTwo_eq_self Nat.isPowerOfTwo_one]
    decide
  · rw [ProverAsm.Commit.X64.Keep.npo_log h]
    have hl : Nat.log2 (T - 1) < 60 := (Nat.log2_lt (by omega)).mpr (by omega)
    refine ⟨Nat.two_pow_pos _, Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show _ ≤ 60 by omega)) (by decide)⟩

/-- The base part at `c140`: `c106`'s and `par_log` (ghost `23`). -/
theorem baseF_140 {g : Nat → BitVec 64} {d : MachineData} (h : B0 c g d)
    (h22 : (g 22).toNat = deepFit c.a.N c.a.numNtts c.a.start) (h23 : (g 23).toNat = parLog c.T c.a.N) :
    baseF c 140 g d :=
  ⟨by decide, h, fun _ => h22, fun _ => h23, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩

/-! ## `c106` to `c140` -/

/-- **From `c106`**: to `c140` or a stop, with `par_log` (ghost `23`) the plan's. -/
theorem Call.s106 (hk : Placed code k) (hp : Pre c) (hPM : PMOk c PM) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap 106) c106 (fact c PM 106) g st) :
    Eventually (step1 Host.exe)
      (fun s => AtStop s ∨ ∃ g', At2 k c.m0 fsz c.Out (c.heap 140) c140 (fact c PM 140) g' s) st := by
  have hB0 := fact_b0 hA.p
  have h22 := hA.p.1.2.g22 (by decide)
  obtain ⟨_, _, -, -, -, -, -, -, hN63, -⟩ := hp.args
  let E := c106.envAt k g st.data
  have h21 : ((c106.envAt k g st.data).vars 21).toNat = c.a.N := hB0.logd
  obtain ⟨-, -, -, -, -, σ0, σ2, -⟩ := σ_plan
  have go : ∀ {S : SState} {s : MachineState} {v : Sym}, Match E S s.data → s.pc = Host.addrOf (k + c140.i) →
      edgeOk2 (σ140 S) c106 c140 7 S limF = true → σ140 S = [(23, v)] →
      (v.eval E).toNat = parLog c.T c.a.N →
      Eventually (step1 Host.exe)
        (fun s => AtStop s ∨ ∃ g', At2 k c.m0 fsz c.Out (c.heap 140) c140 (fact c PM 140) g' s) s :=
    fun hm hpc hok hσ hv => .done _ (.inr ⟨_, Call.step hPM hA hm hpc hok
      (fun q hq => .inl (List.mem_singleton.mp hq)) (by rw [hσ]; rfl) (by decide) (by simp [Call.EdgeOk])
      (baseF_140 (B0.next hB0 hm (by rw [hσ]; rfl) (by rw [hσ]; rfl))
        (by rw [gOf_none (by rw [hσ]; rfl)]; exact h22)
        (by simp only [gOf, sv, hσ, List.lookup]; exact hv))⟩)
  -- `TOPOLOGY`'s thread count, rounded up to a power of two: nonzero (the panic at 1538 does not run)
  obtain ⟨perf, eff, hw0, hw8, -, hTpe, hT1⟩ := hp.topo
  have hl : c106.labels.lookup topologyLabel = some 5 := rfl
  have t0 := Call.topo_load hp hA ⟨rfl, rfl, fun q hq => List.mem_singleton.mp hq⟩ hl (o := 0) (by decide)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw0)
  have t8 := Call.topo_load hp hA ⟨rfl, rfl, fun q hq => List.mem_singleton.mp hq⟩ hl (o := 8) (by decide) hw8
  have hT := hp.T_lt
  have hnz : npoS.eval E ≠ 0#64 := by
    obtain ⟨hp0, hp64⟩ := npo_lt (T := perf + eff) (by omega) (by omega)
    rw [npo_envK, ProverAsm.Commit.X64.Keep.npo_eval (env := envK E) t0 t8 (by omega) (by omega)]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64] at this
    simp at this
    omega
  refine At2.walk (cuts := cuts) (jt := jt) hk hA w106 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `log_d < 12`: `par_log = 0`
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h0
    exact go hm hpc w106_0 σ0 (by rw [parLog_of_lt (by omega)]; rfl)
  · -- the panic at 1538: `next_power_of_two` overflowed, which it does not
    exfalso
    obtain ⟨h0, -⟩ := hc
    have : SBool.eval E (.cmp .eq .W64 (.bin .and .W64 npoS npoS) (.lit 0)) = true := h0
    simp only [SBool.eval, Sym.eval, BinOp.apply, cmp_eq, decide_eq_true_eq] at this
    exact hnz (by simpa using this)
  · -- from `2^12` rows: `TOPOLOGY`'s thread count
    obtain ⟨-, h1, -⟩ := hc
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h1
    exact go hm hpc w106_2 σ2 (by
      rw [par_eval t0 t8 (by omega) (by omega) (ofNat_of_toNat h21) (by omega) (by omega) hnz, ← hTpe,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold parLog; split <;> omega)])

/-! ## `c140` to `c157` -/

/-- The base part at `c157`: `c140`'s, `L2 / num_ntts` (ghost `24`), `max(par_log, log_d ∸ deep)` (`25`) and
`deep_start` (`26`). -/
theorem baseF_157 {g : Nat → BitVec 64} {d : MachineData} (h : B0 c g d)
    (h22 : (g 22).toNat = deepFit c.a.N c.a.numNtts c.a.start) (h23 : (g 23).toNat = parLog c.T c.a.N)
    (h24 : g 24 = BitVec.ofNat 64 (l2Words / c.a.numNtts))
    (h25 : (g 25).toNat = max (parLog c.T c.a.N) (c.a.N - deepFit c.a.N c.a.numNtts c.a.start))
    (h26 : (g 26).toNat = c.plan.deepStart) : baseF c 157 g d :=
  ⟨by decide, h, fun _ => h22, fun _ => h23, fun _ => h24, fun _ => h25, fun _ => h26, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega⟩

/-- **From `c140`**: to `c157` or a stop, with `L2 / num_ntts` (ghost `24`, the division at 156 up to
`2^17` rows, else `0`) and `deep_start` (ghost `26`) the plan's. -/
theorem Call.s140 (hk : Placed code k) (hp : Pre c) (hPM : PMOk c PM) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap 140) c140 (fact c PM 140) g st) :
    Eventually (step1 Host.exe)
      (fun s => AtStop s ∨ ∃ g', At2 k c.m0 fsz c.Out (c.heap 157) c157 (fact c PM 157) g' s) st := by
  obtain ⟨_, _, -, -, -, -, hs1, hsN, hN63, -⟩ := hp.args
  have hn0 := hp.num_pos
  have hB := fact_b0 hA.p
  have h22 := hA.p.1.2.g22 (by decide)
  have h23 := hA.p.1.2.g23 (by decide)
  obtain ⟨-, -, -, -, -, -, f50, f51, -⟩ := plan_free
  have hr : ∀ j, 41 ≤ j → ∀ p ∈ c140.rs, p.1 ≠ j := fun j hj p hp => by
    have : ∀ p ∈ c140.rs, p.1 < 20 := by decide
    have := this p hp
    omega
  have hA1 := Call.upd (x := BitVec.ofNat 64 (131072 % c.a.numNtts)) hPM
    (Call.upd (x := BitVec.ofNat 64 (131072 / c.a.numNtts)) hPM hA (by decide) (hr 50 (by decide)) f50)
    (by decide) (hr 51 (by decide)) f51
  generalize hg1 : setG (setG g 50 (BitVec.ofNat 64 (131072 / c.a.numNtts))) 51
    (BitVec.ofNat 64 (131072 % c.a.numNtts)) = g1 at hA1
  have elow : ∀ j, j < 50 → g1 j = g j := fun j hj => by rw [← hg1, setG_ne (by omega), setG_ne (by omega)]
  have e50 : g1 50 = BitVec.ofNat 64 (131072 / c.a.numNtts) := by rw [← hg1, setG_ne (by decide), setG_eq]
  have e51 : g1 51 = BitVec.ofNat 64 (131072 % c.a.numNtts) := by rw [← hg1, setG_eq]
  have hB1 := fact_b0 hA1.p
  let E := c140.envAt k g1 st.data
  have v2 : E.vars 2 = BitVec.ofNat 64 c.a.start := ofNat_of_toNat (g_start hp hA1)
  have v21 : E.vars 21 = BitVec.ofNat 64 c.a.N := ofNat_of_toNat hB1.logd
  have v22 : E.vars 22 = BitVec.ofNat 64 (deepFit c.a.N c.a.numNtts c.a.start) := by
    show g1 22 = _
    rw [elow 22 (by decide)]
    exact ofNat_of_toNat h22
  have v23 : E.vars 23 = BitVec.ofNat 64 (parLog c.T c.a.N) := by
    show g1 23 = _
    rw [elow 23 (by decide)]
    exact ofNat_of_toNat h23
  have v29 : E.vars 29 = BitVec.ofNat 64 c.a.numNtts := ofNat_of_toNat hB1.num
  have h26 : (g26S.eval E).toNat = c.plan.deepStart := by
    have := ProverAsm.Model.Ntt.Plan.deepStart_le c.T c.a.N c.a.numNtts c.a.start hsN
    rw [g26_plan v2 v21 v22 v23 (by omega) hN63, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpar : parLog c.T c.a.N < 64 := by
    unfold parLog
    split
    · exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
    · decide
  have hdf := deepFit_lt c.a.N c.a.numNtts c.a.start
  have h25 : (g25S.eval E).toNat = max (parLog c.T c.a.N) (c.a.N - deepFit c.a.N c.a.numNtts c.a.start) := by
    rw [g25_eval v21 v22 v23 (by omega) (by omega) (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have go : ∀ {S : SState} {s : MachineState} {a : Sym}, Match E S s.data → s.pc = Host.addrOf (k + c157.i) →
      edgeOk2 (σ157 S) c140 c157 7 S limF = true → σ157 S = [(24, a), (25, g25S), (26, g26S)] →
      a.eval E = BitVec.ofNat 64 (l2Words / c.a.numNtts) →
      Eventually (step1 Host.exe)
        (fun s => AtStop s ∨ ∃ g', At2 k c.m0 fsz c.Out (c.heap 157) c157 (fact c PM 157) g' s) s :=
    fun hm hpc hok hσ hv => .done _ (.inr ⟨_, Call.step hPM hA1 hm hpc hok
      (fun q hq => .inl (List.mem_singleton.mp hq)) (by rw [hσ]; rfl) (by decide) (by simp [Call.EdgeOk])
      (baseF_157 (B0.next hB1 hm (by rw [hσ]; rfl) (by rw [hσ]; rfl))
        (by rw [gOf_none (by rw [hσ]; rfl)]; show (g1 22).toNat = _; rw [elow 22 (by decide)]; exact h22)
        (by rw [gOf_none (by rw [hσ]; rfl)]; show (g1 23).toNat = _; rw [elow 23 (by decide)]; exact h23)
        (by simp only [gOf, sv, hσ]; exact hv) (by simp only [gOf, sv, hσ]; exact h25)
        (by simp only [gOf, sv, hσ]; exact h26))⟩)
  obtain ⟨-, -, -, -, -, -, -, σ0, σ1, -⟩ := σ_plan
  refine At2.walk (cuts := cuts) (jt := jt) hk hA1 w140 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- past `2^17` rows: no division, ghost `24` is `0`
    obtain ⟨h0, -⟩ := hc
    dsimp only at h0
    rw [gt_eval, decide_eq_true_eq] at h0
    simp only [Sym.eval, BitVec.toNat_ofNat] at h0
    rw [show ((c140.envAt k g1 st.data).vars 29).toNat = c.a.numNtts from hB1.num] at h0
    refine go hm hpc w140_0 σ0 ?_
    rw [l2_div_of_lt (show l2Words < c.a.numNtts by unfold l2Words; omega)]
    rfl
  · -- up to `2^17` rows: `2^17 / num_ntts` at 156, then `c157`
    obtain ⟨h0, -⟩ := hc
    dsimp only at h0
    rw [gt_eval, decide_eq_false_iff_not] at h0
    simp only [Sym.eval, BitVec.toNat_ofNat] at h0
    rw [show ((c140.envAt k g1 st.data).vars 29).toNat = c.a.numNtts from hB1.num] at h0
    obtain ⟨-, -, rax1, rdx1, -⟩ := w106_regs
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 156) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = BitVec.ofNat 64 131072 := hm.regs .rax _ rax1
    have hrdx : d.regs.get64 .rdx = BitVec.ofNat 64 0 := hm.regs .rdx _ rdx1
    have hdv : (Sym.un (.bytes 0 4) .W64 (.var 29)).eval E = BitVec.ofNat 64 c.a.numNtts := by
      show bytesOf (g1 29) 0 4 = _
      rw [show g1 29 = _ from v29]
      exact bytesOf_eq_of_lt (by rw [BitVec.toNat_ofNat]; omega)
    obtain ⟨hq2, hr2⟩ := ProverAsm.Commit.X64.Keep.udiv32_nat (n := 131072) (w := c.a.numNtts) (by decide)
      (by omega)
    refine Eventually.bind (step_divRM (Or.inl rfl) (o := div156) (i := 50) (j := 51)
      (placed_infix hk code_divP.2.2.1) hm hA1.wf w140_rm (by rw [hrdx]; rfl)
      (by rw [hdv]; exact ProverAsm.Commit.X64.Absorb.low32_ne (by omega) (by omega))
      (by rw [hrax, hdv, hq2]; exact e50) (by rw [hrax, hdv, hr2]; exact e51)) fun s' ⟨hps, hms⟩ => ?_
    exact go hms (by rw [hps]; rfl) w140_1 σ1 (by show g1 50 = _; rw [e50]; rfl)

/-! ## `c157` to `c180` or `c430` -/

/-- The first gathered pass's layers, `min(deep_start - start, max_g)`. -/
def gS : Sym :=
  .ite (.cmp .ult .W64 (fitS (.var 24) (.var 24)) (.bin .sub .W64 (.var 26) (.var 2)))
    (fitS (.var 24) (.var 24)) (.bin .sub .W64 (.var 26) (.var 2))

/-- The layers past the first gathered pass, `log_d - (start + min(deep_start - start, max_g))`. -/
def restS : Sym := .bin .sub .W64 (.var 21) (.bin .add .W64 (.var 2) gS)

/-- `num_ntts`'s low byte, a multiple of `8`. -/
def m8B : SBool := .cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var 29)) (.lit 7)) (.lit 0)

omit [Host] in
theorem m8_table : ∀ m < 256, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 m) (BitVec.ofNat 64 7))
    (BitVec.ofNat 64 0) = decide (m % 8 = 0) := by
  decide +kernel

section
variable [Kraken.Labels] {env : Env}

omit [Host] in
theorem m8_eval {n : Nat} (h29 : env.vars 29 = BitVec.ofNat 64 n) :
    m8B.eval env = decide (n % 8 = 0) := by
  simp only [m8B, SBool.eval, Sym.eval, UnOp.apply, h29]
  rw [show Sym.bytesOf (BitVec.ofNat 64 n) 0 1 = BitVec.ofNat 64 (n % 256) by
      simp [Sym.bytesOf],
    m8_table _ (Nat.mod_lt _ (by decide)), Nat.mod_mod_of_dvd n (show 8 ∣ 256 by decide)]

omit [Host] in
theorem rest_eval {N s ds mg : Nat} (h21 : env.vars 21 = BitVec.ofNat 64 N) (h2 : env.vars 2 = BitVec.ofNat 64 s)
    (h26 : env.vars 26 = BitVec.ofNat 64 ds) (hF : (fitS (.var 24) (.var 24)).eval env = BitVec.ofNat 64 mg)
    (hmg : mg < 2 ^ 64) (hs : s ≤ ds) (hd : ds ≤ N) (hN : N < 2 ^ 64) :
    restS.eval env = BitVec.ofNat 64 (N - (s + min (ds - s) mg)) := by
  have hD : BinOp.apply .sub .W64 (env.vars 26) (env.vars 2) = BitVec.ofNat 64 (ds - s) := by
    rw [h26, h2, ProverAsm.Commit.X64.Keep.sub_nat hs (by omega)]
  have hG : gS.eval env = BitVec.ofNat 64 (min (ds - s) mg) := by
    simp only [gS, Sym.eval, SBool.eval, hF, hD, ProverAsm.Commit.X64.Keep.ult_nat hmg (show ds - s < 2 ^ 64 by omega)]
    by_cases h : mg < ds - s
    · simp only [h, decide_true, ite_true]
      congr 1
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      congr 1
      omega
  simp only [restS, Sym.eval, hG, h2, h21, ProverAsm.Commit.X64.Keep.add_nat]
  exact ProverAsm.Commit.X64.Keep.sub_nat (by omega) hN

end

/-- The base part at `c180` and `c430`: `c157`'s but `L2 / num_ntts`, `max_g` (ghost `27`), and at `c430` the
source's tag `3` (`Lanes`) with a gathered pass to run. -/
theorem baseF_mid {j : Nat} (hj : j = 180 ∨ j = 430) {g : Nat → BitVec 64} {d : MachineData} (h : B0 c g d)
    (h22 : (g 22).toNat = deepFit c.a.N c.a.numNtts c.a.start) (h23 : (g 23).toNat = parLog c.T c.a.N)
    (h25 : (g 25).toNat = max (parLog c.T c.a.N) (c.a.N - deepFit c.a.N c.a.numNtts c.a.start))
    (h26 : (g 26).toNat = c.plan.deepStart) (h27 : (g 27).toNat = c.plan.maxG)
    (h32 : j = 430 → g 32 = 3#64) (h32s : j = 430 → (g 2).toNat < (g 25).toNat) : baseF c j g d :=
  ⟨by omega, h, fun _ => h22, fun _ => h23, fun h => by omega, fun _ => h25, fun _ => h26, fun _ => h27,
    fun h => .inl (h32 (by omega)), fun h _ => h32s (by omega), fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega⟩

/-- **From `c157`**: to `c180`, or to `c430` when the first gathered pass reads the lanes (`Plan::reads_lanes`),
with `max_g` (ghost `27`) the plan's. -/
theorem Call.s157 (hk : Placed code k) (hp : Pre c) (hPM : PMOk c PM) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap 157) c157 (fact c PM 157) g st) :
    Eventually (step1 Host.exe)
      (fun s => AtStop s ∨ (∃ g', At2 k c.m0 fsz c.Out (c.heap 180) c180 (fact c PM 180) g' s) ∨
        ∃ g', At2 k c.m0 fsz c.Out (c.heap 430) c430 (fact c PM 430) g' s) st := by
  obtain ⟨_, _, -, -, -, -, hs1, hsN, hN63, -⟩ := hp.args
  have hB := fact_b0 hA.p
  have hb := hA.p.1.2
  have h22 := hb.g22 (by decide)
  have h23 := hb.g23 (by decide)
  have h24 := hb.g24 rfl
  have h25 := hb.g25 (by decide)
  have h26 := hb.g26 (by decide)
  have hds : c.plan.deepStart ≤ c.a.N := ProverAsm.Model.Ntt.Plan.deepStart_le c.T c.a.N c.a.numNtts c.a.start hsN
  have hds' : c.plan.deepStart =
      max (max (c.a.N - deepFit c.a.N c.a.numNtts c.a.start) (parLog c.T c.a.N)) c.a.start :=
    deepStart_eq c.T c.a.N c.a.numNtts c.a.start
  have hmg : c.plan.maxG < 19 := fit_lt (by decide)
  let E := c157.envAt k g st.data
  have v2 : E.vars 2 = BitVec.ofNat 64 c.a.start := ofNat_of_toNat (g_start hp hA)
  have v21 : E.vars 21 = BitVec.ofNat 64 c.a.N := ofNat_of_toNat hB.logd
  have v26 : E.vars 26 = BitVec.ofNat 64 c.plan.deepStart := ofNat_of_toNat h26
  have v29 : E.vars 29 = BitVec.ofNat 64 c.a.numNtts := ofNat_of_toNat hB.num
  have hF : (fitS (.var 24) (.var 24)).eval E = BitVec.ofNat 64 c.plan.maxG :=
    g27_eval (T := c.T) (N := c.a.N) (start := c.a.start) h24
  have h27 : ((fitS (.var 24) (.var 24)).eval E).toNat = c.plan.maxG := by
    rw [hF, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hσ27 : ∀ {σ : List (Nat × Sym)}, σ.lookup 27 = some (fitS (.var 24) (.var 24)) →
      (gOf σ E 27).toNat = c.plan.maxG := fun h => by simp only [gOf, sv, h]; exact h27
  obtain ⟨-, -, -, -, -, -, -, -, -, σa, σb, σc⟩ := σ_plan
  have g180 : ∀ {S : SState} {s : MachineState}, Match E S s.data → s.pc = Host.addrOf (k + c180.i) →
      edgeOk2 (σ180 S) c157 c180 7 S limF = true → σ180 S = [(27, fitS (.var 24) (.var 24))] →
      Eventually (step1 Host.exe)
        (fun s => AtStop s ∨ (∃ g', At2 k c.m0 fsz c.Out (c.heap 180) c180 (fact c PM 180) g' s) ∨
          ∃ g', At2 k c.m0 fsz c.Out (c.heap 430) c430 (fact c PM 430) g' s) s :=
    fun hm hpc hok hσ => .done _ (.inr (.inl ⟨_, Call.step hPM hA hm hpc hok
      (fun q hq => .inl (List.mem_singleton.mp hq)) (by rw [hσ]; rfl) (by decide)
      (by show c.EdgeOk 157 180; simp [Call.EdgeOk])
      (baseF_mid (.inl rfl) (B0.next hB hm (by rw [hσ]; rfl) (by rw [hσ]; rfl))
        (by rw [gOf_none (by rw [hσ]; rfl)]; exact h22) (by rw [gOf_none (by rw [hσ]; rfl)]; exact h23)
        (by rw [gOf_none (by rw [hσ]; rfl)]; exact h25) (by rw [gOf_none (by rw [hσ]; rfl)]; exact h26)
        (hσ27 (by rw [hσ]; rfl)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))⟩))
  refine At2.walk (cuts := cuts) (jt := jt) hk hA w157 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => g180 hm hpc w157_0 σa, fun s ⟨hm, _, hpc⟩ => g180 hm hpc w157_1 σb,
      fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, _, hpc⟩ => g180 hm hpc w157_3 σc, trivial⟩
  -- three or more layers past the first gathered pass, which has one to run, `num_ntts` a multiple of `8`
  obtain ⟨h0, h1, h2, -⟩ := hc
  change SBool.eval E (.and (.not (.cmp .ult .W64 restS (.lit 2))) (.not (.cmp .eq .W64 restS (.lit 2)))) = true
    at h0
  have hr := rest_eval v21 v2 v26 hF (by omega) (ProverAsm.Model.Ntt.Plan.start_le_deepStart _ _ _ _) hds
    (by omega)
  have hX : c.a.N - (c.a.start + min (c.plan.deepStart - c.a.start) c.plan.maxG) < 2 ^ 64 := by omega
  simp only [SBool.eval, hr, Sym.eval, ProverAsm.Commit.X64.Keep.ult_nat hX (show 2 < 2 ^ 64 by decide),
    ProverAsm.Commit.X64.Keep.eq_nat hX (show 2 < 2 ^ 64 by decide), Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h0
  dsimp only at h1 h2
  rw [le_eval, decide_eq_false_iff_not] at h1
  change (!m8B.eval E) = false at h2
  rw [m8_eval v29, Bool.not_eq_false', decide_eq_true_eq] at h2
  simp only [Sym.eval] at h1
  have e25 : (E.vars 25).toNat = max (parLog c.T c.a.N) (c.a.N - deepFit c.a.N c.a.numNtts c.a.start) := h25
  have e2 : (E.vars 2).toNat = c.a.start := g_start hp hA
  rw [e25, e2] at h1
  have hσ : σ180 w157.S2 ++ [(32, .lit 3)] = [(27, fitS (.var 24) (.var 24)), (32, .lit 3)] := by rw [σc]; rfl
  have hEk : c.EdgeOk 157 430 := by
    show c.EdgeOk 157 430
    have hlt : c.a.start < c.plan.deepStart := by omega
    have h3 : 3 ≤ c.a.N - c.a.start - min (c.plan.deepStart - c.a.start) c.plan.maxG := by omega
    simp only [Call.EdgeOk, ProverAsm.Model.Ntt.Plan.readsLanes]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨hlt, h2⟩, h3⟩
  have g32 : gOf (σ180 w157.S2 ++ [(32, .lit 3)]) E 32 = 3#64 := by
    simp only [gOf, sv, hσ, List.lookup]
    rfl
  refine .done _ (.inr (.inr ⟨_, Call.stepG (A := c157) (B := c430) hPM ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hA hm hpc w157_2
    (fun q hq => .inl (List.mem_singleton.mp hq)) (by rw [hσ]; rfl) (by decide) hEk
    (baseF_mid (.inr rfl) (B0.next hB hm (by rw [hσ]; rfl) (by rw [hσ]; rfl))
      (by rw [gOf_none (by rw [hσ]; rfl)]; exact h22) (by rw [gOf_none (by rw [hσ]; rfl)]; exact h23)
      (by rw [gOf_none (by rw [hσ]; rfl)]; exact h25) (by rw [gOf_none (by rw [hσ]; rfl)]; exact h26)
      (hσ27 (by rw [hσ]; rfl)) (fun _ => g32)
      (fun _ => by rw [gOf_none (by rw [hσ]; rfl), gOf_none (by rw [hσ]; rfl)]; rw [e25, e2]; omega))⟩))

end

end

end ProverX64V3Clmul.Ntt.Transform
