module

public import ProverX64V3Clmul.Ntt.Transform.Steps1
public import ProverAsm.Commit.X64.LeafHash.Basic

/-!
# `transform`'s plan: from `c106` to `c157`

`Call.s106` (`c106` to `c140`, `par_log`, ghost `23`), on `Steps1`'s pattern. `TOPOLOGY`'s words at a cut are the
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

/-- The thread count is below `2^64`: the pool's workers' array does not wrap around. -/
theorem Pre.T_lt (hp : Pre c) : c.T < 2 ^ 64 := by
  have hnw := hp.pre.2.2.2.1.2.1.pool.2.2.2.2.2.2.2.2.2.2.1
  unfold NoWrap workerBytes at hnw
  omega

/-- The base part at `c140`: `c106`'s and `par_log` (ghost `23`). -/
theorem baseF_140 {g : Nat → BitVec 64} {d : MachineData} (h : B0 c g d)
    (h22 : (g 22).toNat = deepFit c.a.N c.a.numNtts c.a.start) (h23 : (g 23).toNat = parLog c.T c.a.N) :
    baseF c 140 g d :=
  ⟨by decide, h, fun _ => h22, fun _ => h23, fun h => by omega, fun h => by omega, fun h => by omega,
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
  obtain ⟨r1, -⟩ := w106_regs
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
  refine At2.walk (cuts := cuts) (jt := jt) hk hA w106 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, _, hpc⟩ => (stop_leaf hk hA rfl hm r1 (by decide) hpc).mono
      fun _ h => .inl h, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `log_d < 12`: `par_log = 0`
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h0
    exact go hm hpc w106_0 σ0 (by rw [parLog_of_lt (by omega)]; rfl)
  · -- from `2^12` rows: `TOPOLOGY`'s thread count
    obtain ⟨h0, h1, -⟩ := hc
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h1
    obtain ⟨perf, eff, hw0, hw8, -, hTpe, hT1⟩ := hp.topo
    have hl : c106.labels.lookup topologyLabel = some 5 := rfl
    have t0 := Call.topo_load hp hA ⟨rfl, rfl, fun q hq => List.mem_singleton.mp hq⟩ hl (o := 0) (by decide)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw0)
    have t8 := Call.topo_load hp hA ⟨rfl, rfl, fun q hq => List.mem_singleton.mp hq⟩ hl (o := 8) (by decide) hw8
    have hnz : npoS.eval E ≠ 0#64 := fun h => by
      have : SBool.eval E (.cmp .eq .W64 (.bin .and .W64 npoS npoS) (.lit 0)) = false := h0
      simp only [SBool.eval, Sym.eval, h] at this
      exact absurd this (by decide)
    have hT := hp.T_lt
    exact go hm hpc w106_2 σ2 (by
      rw [par_eval t0 t8 (by omega) (by omega) (ofNat_of_toNat h21) (by omega) (by omega) hnz, ← hTpe,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold parLog; split <;> omega)])

end

end

end ProverX64V3Clmul.Ntt.Transform
