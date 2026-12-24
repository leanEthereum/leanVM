module

public import ProverX64V3Clmul.Ntt.Deep.Task
public meta import ProverX64V3Clmul.Ntt.Deep.Walks

/-!
# `DeepPass::in_place`'s closure: the non-deferred task after its `run_layers`, to the sink's call

- `c210_next`: the sink test (`sinkC`). With no sink, the task is done (`c25`): the effects' next state is the
  window's write alone (`noJob`). With a sink (its environment not null, `hdata`) the closure loads `a8`
  (ghost `69`), its second word becomes region `17` (`fresh_rs`) and RDI the sink's environment (ghost `44`).
- `c215_c216`: the sink's vtable (ghost `45`) and its `call` slot, region `18` (`vtable + 40`).
- `c222_c25`: after the sink's call, the task is done.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverX64V3Clmul.Ntt.HandOver (load_usize add_ofNat_zero ofNat_toNat' inRange_add' inRange_base)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open ProverAsm.Commit.X64.RunLayers (add64)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

namespace DCtx

variable (x : DCtx)

/-- **The non-deferred sink** (`c215`), task `t`, the sink `s`: its environment (ghost `44`), `a8` (`69`), its second
word's address (`70`). -/
def P215 [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ s, x.sink = some s ∧ x.Gh g ∧ g 35 = BitVec.ofNat 64 t ∧ x.c.start ≤ t ∧ t < x.c.stop ∧ g 37 = x.taddr t ∧
    g 38 = BitVec.ofNat 64 x.chunk ∧ g 39 = BitVec.ofNat 64 (x.k0 + t) ∧ g 61 = x.cl ∧ g 62 = x.a7 ∧
    g 44 = s.1.data ∧ g 69 = x.a8 ∧ g 70 = x.a8 + 8#64 ∧ ∃ G σ l, x.RunE (x.W t (x.E t)) G σ l d

/-- **The non-deferred sink's call** (`c216`): and the vtable (ghost `45`), its `call` slot (`46`). -/
def P216 [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ s, x.sink = some s ∧ x.Gh g ∧ g 35 = BitVec.ofNat 64 t ∧ x.c.start ≤ t ∧ t < x.c.stop ∧ g 37 = x.taddr t ∧
    g 38 = BitVec.ofNat 64 x.chunk ∧ g 39 = BitVec.ofNat 64 (x.k0 + t) ∧ g 61 = x.cl ∧ g 62 = x.a7 ∧
    g 44 = s.1.data ∧ g 69 = x.a8 ∧ g 70 = x.a8 + 8#64 ∧ g 45 = s.1.vtable ∧
    g 46 = s.1.vtable + BitVec.ofNat 64 vtableCall ∧ ∃ G σ l, x.RunE (x.W t (x.E t)) G σ l d

/-- **After the non-deferred sink's call** (`c222`): task `t` done. -/
def P222 [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.Gh g ∧ g 35 = BitVec.ofNat 64 t ∧ x.c.start ≤ t ∧ t < x.c.stop ∧ g 61 = x.cl ∧ g 62 = x.a7 ∧ x.Run (t + 1) d

/-- **The loop's step** (`c25`): task `t` done. -/
def P25 [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.Gh g ∧ g 35 = BitVec.ofNat 64 t ∧ x.c.start ≤ t ∧ t < x.c.stop ∧ x.Run (t + 1) d

end DCtx

end

public section

namespace DCtx

variable {x : DCtx}

/-- With no sink, a task's effect is the window's write. -/
theorem E_succ_none {t : Nat} (ht : x.c.start ≤ t) (hs : x.sink = none) : x.E (t + 1) = x.W t (x.E t) := by
  rw [E_succ ht, body_W, j_none hs]
  rfl

section
variable [Host] {k : Nat}

/-- **A cut's last region, one of the job's regions, is fresh**: written by no one but the claim, apart from the
frame and the cell (the only regions not read-only). -/
theorem Ok.fresh_rs (hx : x.Ok) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {p : Nat}
    (hk : Kept x.m0.dmem d.dmem) (hlen : B.rs.length = p + 1) {b : BitVec 64} {n : Nat}
    (hb : (B.regions g')[p]? = some (b, n)) (hmem : (b, n) ∈ x.rs) (hn : 0 < n) (hro : p ∈ B.ro)
    (hborn : B.born = [])
    (h07 : ∀ r2 b2 n2, r2 ≠ p → (B.regions g')[r2]? = some (b2, n2) → r2 ∉ B.ro →
      x.rsJ[r2]? = some (b2, n2) ∧ (r2 = 0 ∨ r2 = 7)) : Fresh2 x.m0 d x.Out B g' p := by
  intro r hr b' n' hb'
  have hlt := lt_of_regions hb'
  obtain rfl : r = p := by omega
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  have hin : ∀ i < n, InRegions x.rs (b + BitVec.ofNat 64 i) := fun i hi ↦ ⟨_, hmem, inRange_add' hi⟩
  refine ⟨fun i hi ↦ hk _ (hx.jb_safe (let ⟨r, hr, h⟩ := hin i hi; ⟨r, List.mem_append_left _ hr, h⟩)).2.2.1,
    hx.nw _ (List.mem_append_left _ hmem), fun r2 b2 n2 hne hb2 hro' ↦ ?_,
    fun _ i hi ho ↦ ho (.inr (.inr (.inr (hin i hi)))), fun h ↦ by rw [hborn] at h; cases h⟩
  have hro2 : r2 ∉ B.ro := hro'.resolve_left (not_not.mpr hro)
  obtain ⟨hj, h07'⟩ := h07 r2 b2 n2 hne hb2 hro2
  obtain ⟨hn2, -, hc2⟩ := hx.rsJ_cls hj
  refine apart_of_ne hn hn2 fun i hi j hj' e ↦ ?_
  have hc := hc2 j hj'
  rw [← e] at hc
  rcases hc with ⟨-, hc⟩ | ⟨h2, -⟩ | ⟨-, hc⟩ | ⟨h0, -, h7, -⟩
  · exact hx.frs hc (hin i hi)
  · omega
  · exact hx.cr hc (hin i hi)
  · omega

/-- The base of a region below `17` of a cut whose first regions are `rsH`'s: the job's. -/
theorem base_rsJ [Kraken.Labels] {c : Cut2} (hc : c.rs.take 17 = rsH) {g : Nat → BitVec 64} (hg : x.Gh g)
    {d : MachineData} {r : Nat} (hr : r < 17) :
    (c.envAt k g d).base r = (x.rsJ[r]'(by simp [rsJ]; omega)).1 :=
  Env.base_eq (n := (x.rsJ[r]'(by simp [rsJ]; omega)).2)
    (by rw [show (c.envAt k g d).regions[r]? = _ from regions_rsH hc hg hr, List.getElem?_eq_getElem])

/-- **After the non-deferred `run_layers`** (`c210`): with no sink the task is done (`c25`), with one the sink
(`c215`). -/
theorem c210_next (hp : Placed code k) (hx : x.Ok) (hdata : ∀ s ∈ x.sink, s.1.data ≠ 0) {t : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 208 x.Out NoH c210 (x.P210 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c25 (x.P25 t) g' st') ∨
      ∃ g', At2 k x.m0 208 x.Out NoH c215 (x.P215 t) g' st') st := by
  obtain ⟨hgh, g35, hlo, hhi, g37, g38, g39, g61, g62, G, σ, l, hrun⟩ := hA.p
  have hE := hx.run_E hrun
  let env := c210.envAt k g st.data
  have hb15 : env.base 15 = x.a8 := base_rsJ (c := c210) (by decide) hgh (by decide)
  have hal0 := aliasesH_ok (k := k) (c := c210) (by decide) hgh hE
  refine At2.walk hp hA w210 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no sink: the task is done
    have hsC : sinkC.eval env = true := hc.1
    have hs : x.sink = none := by
      cases hss : x.sink with
      | none => rfl
      | some s => exact absurd (hsC.symm.trans (sinkC_some hb15 hE hss (hdata s (by rw [hss]; rfl)))) (by decide)
    have hk := hm.kept_ro hA.wf
    have hrun' := hx.run_stack hrun (fun a h ↦ by obtain ⟨q, hq, -⟩ := h; cases hq)
      (hm.sameOutside_within hA.wf (wi_edge w210_0)) hk (hm.df.trans hrun.df)
    have hrun'' : x.RunAt (t + 1) (fun p ↦ G p ∨ x.Stk p) σ l st'.data := by
      show x.RunE (x.E (t + 1)) _ σ l st'.data
      rw [E_succ_none hlo hs]
      exact hrun'
    have hgh' : x.Gh (gOf [] env) := hgh.gOf (by decide) rfl
    exact .done _ (.inl ⟨gOf [] env, hA.next (S := w210.S0) (B := c25) (σ := []) (p := 17) (lim := []) hm hpc w210_0
      (fresh2_none (by decide)) (fun q hq ↦ aliasesH_ok (by decide) hgh' (hx.run_E hrun') q hq)
      (fun q hq ↦ by simp [c25, base] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w210_0_cov (fun _ h ↦ h))
      ⟨hgh', (gOf_none (σ := []) (j := 35) rfl).trans g35, hlo, hhi, _, _, _, hrun''⟩⟩)
  · -- a sink: its environment and `a8`'s second word
    have hsC : sinkC.eval env = false := hc.1
    obtain ⟨s, hs⟩ : ∃ s, x.sink = some s := by
      cases hss : x.sink with
      | none => exact absurd (hsC.symm.trans (sinkC_none hb15 hE hss)) (by decide)
      | some s => exact ⟨s, rfl⟩
    obtain ⟨-, ⟨-, -, -, -, -, -, -, -, ha8, -, -⟩, -⟩ := hE
    have hk := hm.kept_ro hA.wf
    have hrun' := hx.run_stack hrun (fun a h ↦ by obtain ⟨q, hq, -⟩ := h; cases hq)
      (hm.sameOutside_within hA.wf (wi_edge w210_1)) hk (hm.df.trans hrun.df)
    have e69 : gOf σ215 env 69 = x.a8 := by
      show (Sym.load 6 64 8).eval env = _
      rw [hal0 (.load 6 64 8, 15, 0) (by simp [aliasesH]), hb15]
      exact BitVec.add_zero _
    have e70 : gOf σ215 env 70 = x.a8 + 8#64 := by
      show BinOp.apply .add .W64 ((Sym.load 6 64 8).eval env) (BitVec.ofNat 64 8) = _
      rw [hal0 (.load 6 64 8, 15, 0) (by simp [aliasesH]), hb15, add64]
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have e44 : gOf σ215 env 44 = s.1.data := by
      show env.load 15 0 8 = _
      rw [hs] at ha8
      rw [load_usize (env := env) (by rw [hb15, add_ofNat_zero]; exact ha8)]
      exact ofNat_toNat' _
    have hgh' : x.Gh (gOf σ215 env) := hgh.gOf (by decide) rfl
    have hr17 : (c215.regions (gOf σ215 env))[17]? = some (x.a8 + 8#64, 8) := by
      rw [Cut.regions_get, show c215.rs[17]? = some (70, 8) from rfl, Option.map_some]
      rw [e70]
    have hmem := (DArgs.mem_rs_sink (x := x.toDArgs) (s := s) (by rw [hs]; rfl)).2
    refine .done _ (.inr ⟨gOf σ215 env, hA.next (S := w210.S0) (B := c215) (σ := σ215) (p := 17) (lim := []) hm hpc
      w210_1 (hx.fresh_rs (hA.kept.trans hk) (by decide) hr17 hmem (by decide) (by decide) rfl
        fun r2 b2 n2 hne hb2 hro2 ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ by simp [c215, base] at hq)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) w210_1_cov (fun _ h ↦ h))
      ⟨s, hs, hgh', (gOf_none (σ := σ215) (j := 35) rfl).trans g35, hlo, hhi,
        (gOf_none (σ := σ215) (j := 37) rfl).trans g37, (gOf_none (σ := σ215) (j := 38) rfl).trans g38,
        (gOf_none (σ := σ215) (j := 39) rfl).trans g39, (gOf_none (σ := σ215) (j := 61) rfl).trans g61,
        (gOf_none (σ := σ215) (j := 62) rfl).trans g62, e44, e69, e70, _, _, _, hrun'⟩⟩)
    · have hlt := lt_of_regions hb2
      have h17 : r2 < 17 := by
        have : c215.rs.length = 18 := by decide
        omega
      refine ⟨(regions_rsH (c := c215) (by decide) hgh' h17).symm.trans hb2, ?_⟩
      revert hro2
      interval_cases r2 <;> decide
    · have hb' : ∀ r (hr : r < 17), (c215.envAt k (gOf σ215 env) st'.data).base r =
          (x.rsJ[r]'(by simp [rsJ]; omega)).1 := fun r hr ↦ base_rsJ (c := c215) (by decide) hgh' hr
      rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · simp only [aliasesA, List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          show gOf σ215 env 69 = (c215.envAt k (gOf σ215 env) st'.data).base 17 + BitVec.ofInt 64 (-8)
          rw [e69, Env.base_eq (n := 8) hr17, BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 from rfl,
            BitVec.add_zero]
        · simp only [aliasesT, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · show gOf σ215 env 61 = _
            rw [(gOf_none (σ := σ215) (j := 61) rfl).trans g61, hb' 6 (by decide)]
            exact (BitVec.add_zero _).symm
          · show gOf σ215 env 62 = _
            rw [(gOf_none (σ := σ215) (j := 62) rfl).trans g62, hb' 14 (by decide)]
            exact (BitVec.add_zero _).symm
      · exact aliasesH_ok (by decide) hgh' (hx.run_E hrun') q hq

/-- **The non-deferred sink's vtable** (`c215` to `c216`): ghost `45`, its `call` slot region `18`. -/
theorem c215_c216 (hp : Placed code k) (hx : x.Ok) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c215 (x.P215 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c216 (x.P216 t) g' st') st := by
  obtain ⟨s, hs, hgh, g35, hlo, hhi, g37, g38, g39, g61, g62, g44, g69, g70, G, σ, l, hrun⟩ := hA.p
  have hE := hx.run_E hrun
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, -, -, hsv⟩, -⟩ := hE
  let env := c215.envAt k g st.data
  have hb17 : env.base 17 = x.a8 + 8#64 := by
    rw [Env.base_eq (env := env) (n := 8) (by
      show (c215.regions g)[17]? = _
      rw [Cut.regions_get, show c215.rs[17]? = some (70, 8) from rfl, Option.map_some]), g70]
  have e45 : gOf σ216 env 45 = s.1.vtable := by
    show env.load 17 0 8 = _
    rw [load_usize (env := env) (by rw [hb17, add_ofNat_zero]; exact hsv s.1 (by rw [hs]; rfl))]
    exact ofNat_toNat' _
  have e46 : gOf σ216 env 46 = s.1.vtable + BitVec.ofNat 64 vtableCall := by
    show BinOp.apply .add .W64 (env.load 17 0 8) (BitVec.ofNat 64 40) = _
    rw [show env.load 17 0 8 = s.1.vtable from e45, add64]
    rfl
  refine At2.walk hp hA w215 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hrun' := hx.run_stack hrun (fun a h ↦ by obtain ⟨q, hq, -⟩ := h; cases hq)
    (hm.sameOutside_within hA.wf (wi_edge w215_0)) hk (hm.df.trans hrun.df)
  have hgh' : x.Gh (gOf σ216 env) := hgh.gOf (by decide) rfl
  have g70' : gOf σ216 env 70 = x.a8 + 8#64 := (gOf_none (σ := σ216) (j := 70) rfl).trans g70
  have g69' : gOf σ216 env 69 = x.a8 := (gOf_none (σ := σ216) (j := 69) rfl).trans g69
  have hr18 : (c216.regions (gOf σ216 env))[18]? = some (s.1.vtable + BitVec.ofNat 64 vtableCall, 8) := by
    rw [Cut.regions_get, show c216.rs[18]? = some (46, 8) from rfl, Option.map_some, e46]
  have hr17 : (c216.regions (gOf σ216 env))[17]? = some (x.a8 + 8#64, 8) := by
    rw [Cut.regions_get, show c216.rs[17]? = some (70, 8) from rfl, Option.map_some, g70']
  have hmem := (DArgs.mem_rs_sink (x := x.toDArgs) (s := s) (by rw [hs]; rfl)).1
  refine .done _ ⟨gOf σ216 env, hA.next (S := w215.S0) (B := c216) (σ := σ216) (p := 18) (lim := []) hm hpc w215_0
    (hx.fresh_rs (hA.kept.trans hk) (by decide) hr18 hmem (by decide) (by decide) rfl
      fun r2 b2 n2 hne hb2 hro2 ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ by simp [c216, base] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w215_0_cov (fun _ h ↦ h))
    ⟨s, hs, hgh', (gOf_none (σ := σ216) (j := 35) rfl).trans g35, hlo, hhi,
      (gOf_none (σ := σ216) (j := 37) rfl).trans g37, (gOf_none (σ := σ216) (j := 38) rfl).trans g38,
      (gOf_none (σ := σ216) (j := 39) rfl).trans g39, (gOf_none (σ := σ216) (j := 61) rfl).trans g61,
      (gOf_none (σ := σ216) (j := 62) rfl).trans g62, (gOf_none (σ := σ216) (j := 44) rfl).trans g44, g69', g70',
      e45, e46, _, _, _, hrun'⟩⟩
  · have hlt := lt_of_regions hb2
    have h17 : r2 < 17 := by
      have : c216.rs.length = 19 := by decide
      rcases Nat.lt_or_ge r2 17 with h | h
      · exact h
      · exfalso
        obtain rfl : r2 = 17 := by omega
        exact hro2 (by decide)
    refine ⟨(regions_rsH (c := c216) (by decide) hgh' h17).symm.trans hb2, ?_⟩
    revert hro2
    interval_cases r2 <;> decide
  · have hb' : ∀ r (hr : r < 17), (c216.envAt k (gOf σ216 env) st'.data).base r =
        (x.rsJ[r]'(by simp [rsJ]; omega)).1 := fun r hr ↦ base_rsJ (c := c216) (by decide) hgh' hr
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · simp only [aliasesS, aliasesA, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl
        · show gOf σ216 env 69 = (c216.envAt k (gOf σ216 env) st'.data).base 17 + BitVec.ofInt 64 (-8)
          rw [g69', Env.base_eq (n := 8) hr17, BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 from rfl,
            BitVec.add_zero]
        · show gOf σ216 env 45 = (c216.envAt k (gOf σ216 env) st'.data).base 18 + BitVec.ofInt 64 (-40)
          rw [e45, Env.base_eq (n := 8) hr18, BitVec.add_assoc,
            show BitVec.ofNat 64 vtableCall + BitVec.ofInt 64 (-40) = 0#64 from rfl, BitVec.add_zero]
      · simp only [aliasesT, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · show gOf σ216 env 61 = _
          rw [(gOf_none (σ := σ216) (j := 61) rfl).trans g61, hb' 6 (by decide)]
          exact (BitVec.add_zero _).symm
        · show gOf σ216 env 62 = _
          rw [(gOf_none (σ := σ216) (j := 62) rfl).trans g62, hb' 14 (by decide)]
          exact (BitVec.add_zero _).symm
    · exact aliasesH_ok (by decide) hgh' (hx.run_E hrun') q hq

/-- **After the non-deferred sink's call** (`c222` to `c25`): the task is done. -/
theorem c222_c25 (hp : Placed code k) (hx : x.Ok) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c222 (x.P222 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c25 (x.P25 t) g' st') st := by
  obtain ⟨hgh, g35, hlo, hhi, -, -, G, σ, l, hrun⟩ := hA.p
  let env := c222.envAt k g st.data
  refine At2.walk hp hA w222 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hrun' := hx.run_stack hrun (fun a h ↦ by obtain ⟨q, hq, -⟩ := h; cases hq)
    (hm.sameOutside_within hA.wf (wi_edge w222_0)) hk (hm.df.trans hrun.df)
  have hgh' : x.Gh (gOf [] env) := hgh.gOf (by decide) rfl
  exact .done _ ⟨gOf [] env, hA.next (S := w222.S0) (B := c25) (σ := []) (p := 17) (lim := []) hm hpc w222_0
    (fresh2_none (by decide)) (fun q hq ↦ aliasesH_ok (by decide) hgh' (hx.run_E hrun') q hq)
    (fun q hq ↦ by simp [c25, base] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w222_0_cov (fun _ h ↦ h))
    ⟨hgh', (gOf_none (σ := []) (j := 35) rfl).trans g35, hlo, hhi, _, _, _, hrun'⟩⟩

end

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
