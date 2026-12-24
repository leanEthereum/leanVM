module

public import ProverX64V3Clmul.Ntt.Deep.Exit
public meta import ProverX64V3Clmul.Ntt.Deep.Walks

/-!
# `DeepPass::in_place`'s closure: a deferred task's dispatch

- `PD`: a deferred task's ghosts: the task's (`35`, `37`, `38`, `39`), `a7` (`62`), the task's words' count
  (`47`), the captures the frame keeps (`63` to `68`: `a9`, `a4`, the table, `a6`, `a5`, `a8`).
- `c69_def`: the task's view with `defer = true`, to `register` (`c223`, the scratch's first use) or the borrow
  (`c99`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverX64V3Clmul.Ntt.HandOver (load_usize load_byte add_ofNat_zero ofNat_toNat' add_ofNat)

set_option Elab.async false

@[expose] public section

namespace DCtx

variable (x : DCtx)

/-- **A deferred task's ghosts**, task `t`. -/
def PD [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) : Prop :=
  x.Gh g ∧ g 35 = BitVec.ofNat 64 t ∧ x.c.start ≤ t ∧ t < x.c.stop ∧ g 37 = x.taddr t ∧
    g 38 = BitVec.ofNat 64 x.chunk ∧ g 39 = BitVec.ofNat 64 (x.k0 + t) ∧ g 47 = BitVec.ofNat 64 x.chunk ∧
    g 62 = x.a7 ∧ g 63 = x.a9 ∧ g 64 = x.a4 ∧ g 65 = x.ntt ∧ g 66 = x.a6 ∧ g 67 = x.a5 ∧ g 68 = x.a8

/-- **The scratch's first use** (`c223`): the state byte (ghost `54`) `1`, not alive. -/
def P223 [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.PD t g ∧ g 54 = BitVec.ofNat 64 1 ∧ x.Run t d

/-- **After `register`** (`c229`). -/
def P229 [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.PD t g ∧ x.Run t d

/-- **The borrow** (`c99`). -/
def P99 [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.PD t g ∧ x.Run t d

end DCtx

end

public section

namespace DCtx

variable {x : DCtx} [Host] {k : Nat}

omit [Host] in
/-- A ghost a cons does not set. -/
theorem gOf_cons_ne [Kraken.Labels] {σ : List (Nat × Sym)} {a : Nat × Sym} {env : Env} {j : Nat} (h : j ≠ a.1) :
    gOf (a :: σ) env j = gOf σ env j := by
  obtain ⟨a1, a2⟩ := a
  have hb : (j == a1) = false := beq_false_of_ne h
  simp only [gOf, sv, List.lookup, hb]

omit [Host] in
/-- `PD` reads no ghost but its own. -/
theorem PD.congr [Kraken.Labels] {t : Nat} {g g' : Nat → BitVec 64} (h : x.PD t g) {j : Nat}
    (hj : j ∉ ghKeys ∧ j ∉ [35, 37, 38, 39, 47, 62, 63, 64, 65, 66, 67, 68]) (he : ∀ i, i ≠ j → g' i = g i) :
    x.PD t g' := by
  obtain ⟨hgh, h35, hlo, hhi, h37, h38, h39, h47, h62, h63, h64, h65, h66, h67, h68⟩ := h
  have e : ∀ i ∈ [35, 37, 38, 39, 47, 62, 63, 64, 65, 66, 67, 68], g' i = g i := fun i hi ↦
    he i fun hij ↦ hj.2 (hij ▸ hi)
  refine ⟨hgh.congr fun i hi ↦ he i fun hij ↦ hj.1 (hij ▸ hi), (e 35 (by simp)).trans h35, hlo, hhi,
    (e 37 (by simp)).trans h37, (e 38 (by simp)).trans h38, (e 39 (by simp)).trans h39, (e 47 (by simp)).trans h47,
    (e 62 (by simp)).trans h62, (e 63 (by simp)).trans h63, (e 64 (by simp)).trans h64, (e 65 (by simp)).trans h65,
    (e 66 (by simp)).trans h66, (e 67 (by simp)).trans h67, (e 68 (by simp)).trans h68⟩

omit [Host] in
/-- A key not in the list: no value. -/
theorem lookup_none' {σ : List (Nat × Sym)} {i : Nat} (h : i ∉ σ.map (·.1)) : σ.lookup i = none := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup, show (i == a) = false from beq_false_of_ne h.1, ih h.2]

omit [Host] in
/-- `PD` across an edge whose ghosts are none of `PD`'s. -/
theorem PD.congrσ [Kraken.Labels] {t : Nat} {g g' : Nat → BitVec 64} (h : x.PD t g) {σ' : List (Nat × Sym)}
    (hσ : ∀ j ∈ σ'.map (·.1), j ∉ ghKeys ∧ j ∉ [35, 37, 38, 39, 47, 62, 63, 64, 65, 66, 67, 68])
    (he : ∀ i, i ∉ σ'.map (·.1) → g' i = g i) : x.PD t g' := by
  obtain ⟨hgh, h35, hlo, hhi, h37, h38, h39, h47, h62, h63, h64, h65, h66, h67, h68⟩ := h
  have e : ∀ i ∈ [35, 37, 38, 39, 47, 62, 63, 64, 65, 66, 67, 68], g' i = g i := fun i hi ↦
    he i fun hm ↦ (hσ i hm).2 hi
  refine ⟨hgh.congr fun i hi ↦ he i fun hm ↦ (hσ i hm).1 hi, (e 35 (by simp)).trans h35, hlo, hhi,
    (e 37 (by simp)).trans h37, (e 38 (by simp)).trans h38, (e 39 (by simp)).trans h39, (e 47 (by simp)).trans h47,
    (e 62 (by simp)).trans h62, (e 63 (by simp)).trans h63, (e 64 (by simp)).trans h64, (e 65 (by simp)).trans h65,
    (e 66 (by simp)).trans h66, (e 67 (by simp)).trans h67, (e 68 (by simp)).trans h68⟩

/-- **Worker `0`'s cell at a cut from the head on**: the borrow flag `0`, the state byte `0` or `1`. -/
theorem cell_vals [Kraken.Labels] {c : Cut2} (hc : c.rs.take 17 = rsH) {g : Nat → BitVec 64} (hg : x.Gh g)
    {d : MachineData} {l : BitVec 64 × Nat} (hsc : ScratchAt d.dmem x.cell0 l) :
    (Sym.load 7 0 8).eval (c.envAt k g d) = 0#64 ∧
      ∃ s, (Sym.un (.zext .W8) .W32 (.load 7 32 1)).eval (c.envAt k g d) = BitVec.ofNat 64 s ∧
        (s = 0 ∨ s = 1) := by
  have hb7 : (c.envAt k g d).regions[7]? = some (x.cell0, 40) := by
    rw [show (c.envAt k g d).regions[7]? = _ from regions_rsH hc hg (r := 7) (by decide)]; rfl
  obtain ⟨s, hs1, hs01⟩ := hsc.2.2.2.2.1
  refine ⟨?_, s, ProverX64V3Clmul.Ntt.HandOver.eval_zext8' ?_ (by omega), hs01⟩
  · show (c.envAt k g d).load 7 0 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb7, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    show BitVec.ofNat 64 (wordOf d.dmem x.cell0 8) = _
    rw [show wordOf d.dmem x.cell0 8 = 0 from hsc.1.2]
  · rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb7]
    show BitVec.ofNat 64 (wordOf d.dmem (x.cell0 + 32#64) 1) = _
    rw [show wordOf d.dmem (x.cell0 + 32#64) 1 = s from hs1.2]

/-- **An alias of `aliasesD`** (the frame's captures, `PD`'s) at a cut from the head on. -/
theorem aliasD_ok {c : Cut2} (hc : c.rs.take 17 = rsH) {t : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hpd : x.PD t g) {q : Sym × Nat × Int} (hq : q ∈ aliasesD) :
    q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hb' : ∀ r (hr : r < 17), (c.envAt k g d).base r = (x.rsJ[r]'(by simp [rsJ]; omega)).1 :=
    fun r hr ↦ base_rsJ hc hpd.1 hr
  obtain ⟨-, -, -, -, -, -, -, -, h62, h63, h64, -, h66, h67, h68⟩ := hpd
  simp only [aliasesD, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · show g 62 = _; rw [h62, hb' 14 (by decide)]; exact (BitVec.add_zero _).symm
  · show g 63 = _; rw [h63, hb' 16 (by decide)]; exact (BitVec.add_zero _).symm
  · show g 64 = _; rw [h64, hb' 11 (by decide)]; exact (BitVec.add_zero _).symm
  · show g 66 = _; rw [h66, hb' 13 (by decide)]; exact (BitVec.add_zero _).symm
  · show g 67 = _; rw [h67, hb' 12 (by decide)]; exact (BitVec.add_zero _).symm
  · show g 68 = _; rw [h68, hb' 15 (by decide)]; exact (BitVec.add_zero _).symm

/-- **The aliases of a deferred task's cut**: `aliasesD`'s (the frame's captures, `PD`'s) and the head's. -/
theorem aliasesD_ok {c : Cut2} (hc : c.rs.take 17 = rsH) (hca : c.aliases = aliasesD ++ aliasesH) {t : Nat}
    {g : Nat → BitVec 64} {d : MachineData} (hpd : x.PD t g) (hE : x.toDArgs.E d.dmem) :
    ∀ q ∈ c.aliases, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hca] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact aliasD_ok hc hpd hq
  · exact aliasesH_ok hc hpd.1 hE q hq

/-- **The task's view to a deferred task** (`defer = true`): the scratch's first use (state byte `1`) or the borrow
(state byte `0`, the flag `0`). -/
theorem c69_def (hp : Placed code k) (hx : x.Ok) (hdef : x.defer = true) {t : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 208 x.Out NoH c69 (x.P69 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c223 (x.P223 t) g' st') ∨
      ∃ g', At2 k x.m0 208 x.Out NoH c99 (x.P99 t) g' st') st := by
  obtain ⟨hgh, g35, hlo, hhi, -, g37, g38, G, σ, l, hrun⟩ := hA.p
  have hE := hx.run_E hrun
  let env := c69.envAt k g st.data
  have hb : ∀ r (hr : r < 17), env.base r = (x.rsJ[r]'(by simp [rsJ]; omega)).1 := fun r hr ↦
    Env.base_eq (n := (x.rsJ[r]'(by simp [rsJ]; omega)).2)
      (by rw [show env.regions[r]? = _ from regions_rsH (c := c69) (by decide) hgh hr, List.getElem?_eq_getElem])
  have hal0 := aliasesH_ok (k := k) (c := c69) (by decide) hgh hE
  obtain ⟨-, ⟨hcl, ha0, ha1, ha2, -, -, -, -, -, -, -⟩, -⟩ := hE
  obtain ⟨hf0, s, hs, hs01⟩ := cell_vals (k := k) (c := c69) (by decide) hgh hrun.scr
  -- the defer byte: `1`
  have ld9 : env.load 9 0 1 = BitVec.ofNat 64 1 := load_byte (by
    rw [hb 9 (by decide)]
    have h1 := ha1
    rw [hdef] at h1
    exact h1) (by decide)
  have hdb : (SBool.cmp .eq .W8 (.load 9 0 1) (.lit 0)).eval env = false := by
    show CmpOp.apply .eq .W8 (env.load 9 0 1) (BitVec.ofNat 64 0) = false
    rw [ld9]; decide
  have hfl : ((SBool.cmp .eq .W64 (.load 7 0 8) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W64 ((Sym.load 7 0 8).eval env) (BitVec.ofNat 64 0)) = false
    rw [hf0]; decide
  have hsC : ((SBool.cmp .eq .W32 (.bin .and .W32 (.un (.zext .W8) .W32 (.load 7 32 1))
      (.un (.zext .W8) .W32 (.load 7 32 1))) (.lit 0)).not).eval env = decide (s = 1) := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((Sym.un (.zext .W8) .W32 (.load 7 32 1)).eval env)
      ((Sym.un (.zext .W8) .W32 (.load 7 32 1)).eval env)) (BitVec.ofNat 64 0)) = _
    rw [hs]
    rcases hs01 with rfl | rfl <;> decide
  -- the deferred task's ghosts, from the captures
  have ld8 : env.load 8 0 8 = BitVec.ofNat 64 x.k0 :=
    load_usize (by rw [hb 8 (by decide), add_ofNat_zero]; exact ha0)
  have al : ∀ (o r : Nat) (hr : r < 17), (Sym.load 6 o 8, r, (0 : Int)) ∈ aliasesH →
      (Sym.load 6 o 8).eval env = (x.rsJ[r]'(by simp [rsJ]; omega)).1 := fun o r hr hm ↦ by
    rw [hal0 _ hm, hb r hr]
    exact BitVec.add_zero _
  have pd : ∀ (S : SState) (st' : MachineState), x.PD t (gOf σD env) := fun _ _ ↦
    ⟨hgh.gOf (by decide) rfl, (gOf_none (σ := σD) (j := 35) rfl).trans g35, hlo, hhi,
      (gOf_none (σ := σD) (j := 37) rfl).trans g37, (gOf_none (σ := σD) (j := 38) rfl).trans g38,
      show BinOp.apply .add .W64 (g 35) (env.load 8 0 8) = _ by rw [g35, ld8, add_ofNat, Nat.add_comm],
      show env.load 10 0 8 = _ from load_usize (by rw [hb 10 (by decide), add_ofNat_zero]; exact ha2),
      al 56 14 (by decide) (by simp [aliasesH]), al 72 16 (by decide) (by simp [aliasesH]),
      al 32 11 (by decide) (by simp [aliasesH]),
      show env.load 6 24 8 = _ by
        rw [load_usize (env := env) (by rw [hb 6 (by decide)]; exact hcl (24, x.ntt.toNat) (by simp)), ofNat_toNat'],
      al 48 13 (by decide) (by simp [aliasesH]), al 40 12 (by decide) (by simp [aliasesH]),
      al 64 15 (by decide) (by simp [aliasesH])⟩
  -- the aliases of a deferred task's cut
  have alD : ∀ {B : Cut2} {σ' : List (Nat × Sym)} {d : MachineData}, B.rs.take 17 = rsH → B.aliases = aliasesD ++ aliasesH →
      x.PD t (gOf σ' env) → x.toDArgs.E d.dmem →
      ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' env) d) =
        (B.envAt k (gOf σ' env) d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro B σ' d hB hBa hpd hE' q hq
    have hb' : ∀ r (hr : r < 17), (B.envAt k (gOf σ' env) d).base r = (x.rsJ[r]'(by simp [rsJ]; omega)).1 :=
      fun r hr ↦ base_rsJ hB hpd.1 hr
    rw [hBa] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨-, -, -, -, -, -, -, -, h62, h63, h64, -, h66, h67, h68⟩ := hpd
      simp only [aliasesD, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · show gOf σ' env 62 = _; rw [h62, hb' 14 (by decide)]; exact (BitVec.add_zero _).symm
      · show gOf σ' env 63 = _; rw [h63, hb' 16 (by decide)]; exact (BitVec.add_zero _).symm
      · show gOf σ' env 64 = _; rw [h64, hb' 11 (by decide)]; exact (BitVec.add_zero _).symm
      · show gOf σ' env 66 = _; rw [h66, hb' 13 (by decide)]; exact (BitVec.add_zero _).symm
      · show gOf σ' env 67 = _; rw [h67, hb' 12 (by decide)]; exact (BitVec.add_zero _).symm
      · show gOf σ' env 68 = _; rw [h68, hb' 15 (by decide)]; exact (BitVec.add_zero _).symm
    · exact aliasesH_ok hB hpd.1 hE' q hq
  refine At2.walk hp hA w69 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ absurd (hdb.symm.trans hc.1) (by decide), fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun _ ⟨_, hc, _⟩ ↦ absurd (hfl.symm.trans hc.1) (by decide), fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the state byte `1`: the scratch's first use
    have hs1 : s = 1 := of_decide_eq_true (hsC.symm.trans hc.1)
    have hk := hm.kept_ro hA.wf
    have hrun' := hx.run_stack hrun (fun a h ↦ hx.lim_scratch (c := c69) rfl hgh.1 (by decide) h)
      (hm.sameOutside_within hA.wf (wi_edge w69_1)) hk (hm.df.trans hrun.df)
    have hpd : x.PD t (gOf σ223 env) := (pd w69.S1 st').congr (j := 54) (by decide) fun i hi ↦ gOf_cons_ne hi
    have e54 : gOf σ223 env 54 = BitVec.ofNat 64 1 := by
      show (Sym.un (.zext .W8) .W32 (.load 7 32 1)).eval env = _
      rw [hs, hs1]
    exact .done _ (.inl ⟨gOf σ223 env, hA.next (S := w69.S1) (B := c223) (σ := σ223) (p := 17)
      (lim := [(0, 72, 144)]) hm hpc w69_1 (fresh2_none (by decide))
      (alD (by decide) rfl hpd (hx.run_E hrun')) (fun q hq ↦ by simp [c223, base] at hq)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) w69_1_cov (fun _ h ↦ h)) ⟨hpd, e54, _, _, _, hrun'⟩⟩)
  · -- the state byte `0`, the flag `0`: the borrow
    have hk := hm.kept_ro hA.wf
    have hrun' := hx.run_stack hrun (fun a h ↦ hx.lim_scratch (c := c69) rfl hgh.1 (by decide) h)
      (hm.sameOutside_within hA.wf (wi_edge w69_3)) hk (hm.df.trans hrun.df)
    have hpd := pd w69.S2 st'
    exact .done _ (.inr ⟨gOf σD env, hA.next (S := w69.S2) (B := c99) (σ := σD) (p := 17)
      (lim := [(0, 72, 144)]) hm hpc w69_3 (fresh2_none (by decide))
      (alD (by decide) rfl hpd (hx.run_E hrun')) (fun q hq ↦ by simp [c99, base] at hq)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) w69_3_cov (fun _ h ↦ h)) ⟨hpd, _, _, _, hrun'⟩⟩)

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
