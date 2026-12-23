module

public import ProverAsm.Layout.X64.Build.S4Free

/-!
# The tables' loop (S4): a table's steps

For table `t < 6` (`tables()`' `t`th, `kindOf t`), from the loop's head `cH t`:

- `leafS4_nc`: what a leaf `leafS4Ok` accepts at `n_committed_columns`' call;
- `cH_step`: `n_committed_columns` (`NCommittedSpec`, a leaf of no scratch stack), to `cN t` with the column count
  at ghost 222.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Tables (TableKind)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## The tables -/

/-- Table `t`'s kind, `tables()`' `t`th. -/
def kindOf (t : Nat) : TableKind := ProverAsm.Model.Witness.Tables.tables.getD t .set

/-- **Table `t < 6`'s vtable and kind** are a pair of `tableKinds`, its methods the vtable's. -/
theorem tableKinds_at {t : Nat} (ht : t < 6) :
    ∃ v, (v, kindOf t) ∈ tableKinds ∧ ∀ f : TableVtable → Label, methodOf t f = f v := by
  unfold methodOf kindOf
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, by simp [tableKinds, tableVtables, ProverAsm.Model.Witness.Tables.tables], fun _ => rfl⟩

/-! ## The leaves at a table's calls -/

/-- **A leaf at `n_committed_columns`' call** (back at 2068): the table's method, RDI its data, the count in RAX
(ghost 222). -/
theorem leafS4_nc {t : Nat} {A : Cut2} {lf : Leaf} {l : Label} (h : leafS4Ok t A lf = true)
    (hs : lf.stop = .call l 2068) :
    l = methodOf t (·.nCommitted) ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .rdi = some (tableData.getD t (.lit 0)) ∧
      callS4 [(.rax, 222)] [] A (cN t) lf.S [] = true := by
  rcases lf with ⟨cs, S', stop⟩
  dsimp only at hs ⊢
  subst hs
  unfold leafS4Ok at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hrsp, -⟩, h⟩ := h
  split at h
  next h1 => exact absurd h1.2 (by decide)
  split at h
  next h1 => exact absurd h1.2 (by decide)
  split at h
  next h1 => exact absurd h1.2 (by decide)
  split at h
  next h1 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h
    exact ⟨h1.1, hrsp, h.1, h.2⟩
  split at h
  next h1 => exact absurd h1.2 (by decide)
  split at h
  next h1 => exact absurd h1.2 (by decide)
  cases h

/-! ## `n_committed_columns` -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R₂ : RtState → MachineData → Prop}

/-- The facts at `cN t`: `PF2`'s, the column count (ghost 222) table `t`'s. -/
def PN (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PF2 R₂ σs T sc pool wp k tb m0 g d ∧ (g 222).toNat = (kindOf t).nCommittedColumns

/-- **`n_committed_columns`' call** (back at 2068): a leaf that writes no memory; the count to ghost 222. -/
theorem nc4 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (hnc : NCommittedSpec)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂) {t : Nat} (ht : t < 6)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cH t)
      (PF2 R₂ σs T sc pool wp k tb m0) g st)
    {lf : Leaf} (hm : Match ((cH t).envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok ((cH t).envAt k g st.data) k st1 (.call (methodOf t (·.nCommitted)) 2068))
    (hrsp : lf.S.reg .rsp = some (.ptr 0 0)) (hok : callS4 [(.rax, 222)] [] (cH t) (cN t) lf.S [] = true) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) (cN t) (PN R₂ σs T sc pool wp k tb m0 t) g st2) st1 := by
  obtain ⟨v, hv, hmeth⟩ := tableKinds_at ht
  obtain ⟨hPR, h165⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, ⟨hr, hb3, -⟩, -⟩, -⟩, -, -, -, h87⟩ := id hPR
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hrs0 : (cH t).rs[0]? = some (17, 2888 + 8) := rfl
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  obtain ⟨hr1, -, -, -⟩ := run3_walk h hRO₂ hA rfl hg56 hr hb3 hm (writes_of_callOk2 hok)
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs0 hm hrsp
  have hstk : StackOk st1.data 0 := (hRO₂.pre hr1 hk0 hrsp1 (Sr := 0) (by omega)).1
  have hP1 := p3_walk h hRO₂ hA rfl hm (writes_of_callOk2 hok) (g' := g) (fun _ _ => rfl) (X' := fun _ _ => True)
    fun _ _ => trivial
  rw [hmeth] at hpc
  refine (At2.call (B := cN t) (σ := []) (res := [(.rax, 222)]) (resM := []) (p := rs3.length) (lim := lim3)
    (clim := []) (cp := []) (Rc := fun _ => False) (H' := fun _ _ => False)
    (P' := PN R₂ σs T sc pool wp k tb m0 t) hA hm hpc (hnc v (kindOf t) hv 0) hstk rfl hok fun st2 hq => ?_).mono
    fun _ h => ⟨_, h⟩
  obtain ⟨hsv, hrax, hso, hdf2⟩ := hq
  have hsame : SameOutside st1.data.dmem st2.data.dmem (fun _ => False) := fun q _ =>
    hso q fun hq => by unfold scratch InRange at hq; omega
  set g'' := gC [] [(.rax, 222)] [] ((cH t).envAt k g st.data) st2.data with hg''
  have he : ∀ j < 200, g'' j = g j := fun j hj =>
    (gC_gok _ _ _ _ st2.data j (by simp [exOf]; omega)).trans (gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj)
  have h87'' : g'' 87 = addrOf ".LCPI325_0" := (he 87 (by omega)).trans h87
  have h165'' : g'' 165 = addrOf ".LCPI325_1" := (he 165 (by omega)).trans h165
  have hk12 : Kept st1.data.dmem st2.data.dmem := hsv.2
  refine ⟨⟨hsame.mono fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ _ _ _ h => h, hk12, hsv.1⟩,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl _),
    alias3 hA rfl rfl (B := cN t) rfl he h87'' h165'' st2.data,
    bounds3 h hA (B := cN t) rfl (he 17 (by omega)) h87'' st2.data, fun q hq => ?_, ⟨⟨?_, h165''⟩, ?_⟩⟩
  · rcases hq with hq | hq
    · refine .inl (inLim_sub (regions3 rfl rfl he) (fun q hq => lim3_sub q ?_) hq)
      rw [List.append_nil] at hq
      exact List.mem_append_left _ hq
    · exact hq.elim
  · exact PR.step hP1.1 (fun j hj => he j (by omega)) hdf2 hk12 fun σ hr =>
      ⟨(hRO₂.walk hr.1 hk12 hsame fun _ h => h.elim).1, by
        have hK := (hRO₂.walk hr.1 hk12 hsame fun _ h => h.elim).2
        obtain ⟨hO, hI, hW⟩ := hr.2.1
        unfold Blocks3
        rw [he 98 (by omega), he 99 (by omega), he 173 (by omega)]
        exact ⟨hK _ _ hO hO.1.1, hK _ _ hI hI.1.1, hK _ _ hW hW.1.1⟩, trivial⟩
  · show (g'' 222).toNat = _
    rw [show g'' 222 = reg st2.data .rax from rfl, hrax]

/-- **From the loop's head** (`cH t`): `n_committed_columns`, to `cN t`. -/
theorem cH_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hnc : NCommittedSpec)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂) {t : Nat} (ht : t < 6)
    (hwk : leavesOk (run code jt cuts4 (cH t).i (cH t).S) (leafS4Ok t (cH t)) = true)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cH t)
      (PF2 R₂ σs T sc pool wp k tb m0) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g,
      At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) (cN t) (PN R₂ σs T sc pool wp k tb m0 t) g st2) ∨ AtStop st2) st := by
  have hrs : (cH t).rs[0]? = some (17, 2896) := rfl
  refine walkS4 (A := cH t) hp hA hwk fun lf hl st1 hh => ?_
  obtain ⟨hm, -, hpc⟩ := hh
  rcases leafS4_cases hl with ⟨j, hs, hj, hrsp⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ |
    ⟨-, -, hi, -⟩ | ⟨l, r, hs, hr, -⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hA hrs hm hrsp hj hpc).mono fun _ h => .inr h
  all_goals try (rcases hi with hi | hi <;> exact absurd hi (by rw [show (cH t).i = 2060 from rfl]; decide))
  · have hr' : r = 2068 := hr
    subst hr'
    obtain ⟨rfl, hrsp, -, hok⟩ := leafS4_nc hl hs
    rw [hs] at hpc
    exact (nc4 h hS8 hnc hRO₂ ht hA hm hpc hrsp hok).mono fun _ h => .inl h

end

end

end ProverAsm.Layout.X64.Build
