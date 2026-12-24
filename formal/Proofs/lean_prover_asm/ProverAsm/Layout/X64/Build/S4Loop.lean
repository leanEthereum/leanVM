module

public import ProverAsm.Layout.X64.Build.S4Free
public import ProverAsm.Layout.X64.Build.Win5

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

/-- Table `t < 6`'s padding row is nonempty. -/
theorem padding_pos {t : Nat} (ht : t < 6) : 0 < (kindOf t).padding.size := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kindOf, ProverAsm.Model.Witness.Tables.tables, ProverAsm.Model.Witness.Tables.TableKind.padding,
      ProverAsm.Model.Witness.Tables.TableKind.nCommittedColumns, ProverAsm.Model.Witness.Tables.keccakN]

/-- Table `t < 6`'s padding row's bytes are none of S2's blocks' sizes. -/
theorem padding_sz {t : Nat} (ht : t < 6) :
    8 * (kindOf t).padding.size ≠ 864 ∧ 8 * (kindOf t).padding.size ≠ 648 ∧
      8 * (kindOf t).padding.size ≠ 16 * nCols := by
  have : 16 * nCols = 3360 := rfl
  rw [this]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kindOf, ProverAsm.Model.Witness.Tables.tables, ProverAsm.Model.Witness.Tables.TableKind.padding,
      ProverAsm.Model.Witness.Tables.TableKind.nCommittedColumns, ProverAsm.Model.Witness.Tables.keccakN]
  decide

/-- `padding`'s result's 24 bytes at `320(%rsp)` lie in S3's dirty ranges. -/
theorem lim4_sub : ∀ q ∈ dirty3 ++ lim3 ++ [(0, 328, 352)], ∃ q' ∈ dirty3,
    q'.1 = q.1 ∧ q'.2.1 ≤ q.2.1 ∧ q.2.2 ≤ q'.2.2 := by
  decide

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

/-- **A leaf at `padding`'s call** (back at 2076): the table's method, RDI `328(%rsp)` (the frame's `320`), RSI its
data, the row's `Vec` to ghosts 223 to 225. -/
theorem leafS4_pad {t : Nat} {A : Cut2} {lf : Leaf} {l : Label} (h : leafS4Ok t A lf = true)
    (hs : lf.stop = .call l 2076) :
    l = methodOf t (·.padding) ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .rdi = some (.ptr 0 328) ∧
      callS4 [] [(0, 328, 223), (0, 336, 224), (0, 344, 225)] A (cPd t) lf.S [(0, 328, 352)] = true := by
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
  next h1 => exact absurd h1.2 (by decide)
  split at h
  next h1 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h
    exact ⟨h1.1, hrsp, h.1.1, h.2⟩
  split at h
  next h1 => exact absurd h1.2 (by decide)
  cases h

/-- **A leaf at the padding row's `free`** (back at 2125): RDI the row's buffer (ghost 224). -/
theorem leafS4_free {t : Nat} {A : Cut2} {lf : Leaf} {l : Label} (h : leafS4Ok t A lf = true)
    (hs : lf.stop = .call l 2125) :
    l = "free" ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .rdi = some (.var 224) ∧
      callS4 [] [] A (cRf t) lf.S [] = true := by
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
  next h1 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h
    exact ⟨h1.1, hrsp, h.1, h.2⟩
  split at h
  next h1 => exact absurd h1.2 (by decide)
  split at h
  next h1 => exact absurd h1.2 (by decide)
  split at h
  next h1 => exact absurd h1.2 (by decide)
  cases h

/-- **A leaf at `fill`'s call** (back at 2113): the table's method, RDI its data, RSI the `FillCtx` (`1344(%rsp)`),
RDX its windows (`16 · GLOBAL_COLUMN_BASES[t]` into the windows), RCX the column count (ghost 222); the `FillCtx`'s
words (`ctxWords`); `IN_TASK` clear; `filled` to ghost 226. -/
theorem leafS4_fill {t : Nat} {A : Cut2} {lf : Leaf} {l : Label} (h : leafS4Ok t A lf = true)
    (hs : lf.stop = .call l 2113) :
    l = methodOf t (·.fill) ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .rdi = some (tableData.getD t (.lit 0)) ∧
      lf.S.reg .rsi = some (.ptr 0 1352) ∧ lf.S.reg .rcx = some (.var 222) ∧
      lf.S.reg .rdx = some (.ptr rWin (16 * columnBases.getD t 0)) ∧ ctx4 t lf.S = true ∧ inTask0 lf.S = true ∧
      callS4 [] [(0, 1448, 226)] A (cFlP t) lf.S climF = true := by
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
  next h1 => exact absurd h1.2 (by decide)
  split at h
  next h1 => exact absurd h1.2 (by decide)
  split at h
  next h1 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h
    exact ⟨h1.1, hrsp, h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  cases h

/-! ## `n_committed_columns` -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R₂ : RtState → MachineData → Prop} {M : Model4}

/-- The facts at `cN t`: `PF2`'s, the column count (ghost 222) table `t`'s. -/
def PN (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (M : Model4) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  PF2 R₂ σs T sc pool wp k tb m0 M t g d ∧ (g 222).toNat = (kindOf t).nCommittedColumns

/-- **`n_committed_columns`' call** (back at 2068): a leaf that writes no memory; the count to ghost 222. -/
theorem nc4 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (hnc : NCommittedSpec)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂) {t : Nat} (ht : t < 6)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cH t)
      (PF2 R₂ σs T sc pool wp k tb m0 M t) g st)
    {lf : Leaf} (hm : Match ((cH t).envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok ((cH t).envAt k g st.data) k st1 (.call (methodOf t (·.nCommitted)) 2068))
    (hrsp : lf.S.reg .rsp = some (.ptr 0 0)) (hok : callS4 [(.rax, 222)] [] (cH t) (cN t) lf.S [] = true) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) (cN t) (PN R₂ σs T sc pool wp k tb m0 M t) g' st2 ∧ Keep4L g st.data g' st2.data) st1 := by
  obtain ⟨v, hv, hmeth⟩ := tableKinds_at ht
  obtain ⟨hPR, h165⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, ⟨hr, hb3, -⟩, -⟩, -⟩, -, -, -, h87⟩ := id hPR
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hrs0 : (cH t).rs[0]? = some (17, 2888 + 8) := rfl
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  obtain ⟨hr1, -, -, -⟩ := run3_walk h hS8 hRO₂ hA rfl hg56 hr hb3 hm (writes_of_callOk2 (callS4_lim3 hok))
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs0 hm hrsp
  have hstk : StackOk st1.data 0 := (hRO₂.pre hr1 hk0 hrsp1 (Sr := 0) (by omega)).1
  have hP1 := p4_walk h hS8 hRO₂ hA rfl hm (writes_callS4 hok) (g' := g) (fun _ _ => rfl) (X' := fun _ _ _ => True)
    fun _ _ => trivial
  rw [hmeth] at hpc
  refine (At2.call (B := cN t) (σ := []) (res := [(.rax, 222)]) (resM := []) (p := rs3.length) (lim := lim3)
    (clim := []) (cp := []) (Rc := fun _ => False) (H' := fun _ _ => False)
    (P' := fun g' d => PN R₂ σs T sc pool wp k tb m0 M t g' d ∧ Keep4L g st.data g' d) hA hm hpc (hnc v (kindOf t) hv 0)
    hstk rfl (callS4_lim3 hok) fun st2 hq => ?_).mono
    fun _ h => ⟨_, { h with p := h.p.1 }, h.p.2⟩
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
    bounds3 h hA (B := cN t) rfl (he 17 (by omega)) h87'' st2.data, fun q hq => ?_, ⟨⟨⟨?_, h165''⟩, ?_⟩, ?_⟩⟩
  · rcases hq with hq | hq
    · refine .inl (inLim_sub (regions3 rfl rfl he) (fun q hq => lim3_sub q ?_) hq)
      rw [List.append_nil] at hq
      exact List.mem_append_left _ hq
    · exact hq.elim
  · refine PR.step hP1.1 (fun j hj => he j (by omega)) hdf2 hk12 fun σ hr => ?_
    have hK := (hRO₂.walk hr.1 hk12 hsame fun _ h => h.elim).2
    refine ⟨(hRO₂.walk hr.1 hk12 hsame fun _ h => h.elim).1, ?_, trivial,
      Bufs4.congr (fun j hj => he j (by omega)) (hr.2.2.2.keep hr.2.1.2.2.1 (fun x _ hf => hK [] x hf hf.1.1)
        (fun hf => hK [] _ hf hf.1.1)
        (fun x _ _ i _ => hsame _ id) (gPowBlocks_agree fun p _ => hsame p id))⟩
    obtain ⟨hO, hI, hW, hng3⟩ := hr.2.1
    unfold Blocks3
    rw [he 98 (by omega), he 99 (by omega), he 173 (by omega)]
    rw [gPowBlocks_agree fun p _ => hsame p id]
    exact ⟨hK _ _ hO hO.1.1, hK _ _ hI hI.1.1, hK _ _ hW hW.1.1, hng3⟩
  · show (g'' 222).toNat = _
    rw [show g'' 222 = reg st2.data .rax from rfl, hrax]
  · -- what `X4` reads: the walk writes the frame and `IN_TASK`, the call no memory
    have hg : ∀ j < 222, g'' j = g j := fun j hj => (gC_gok _ _ _ _ st2.data j (by simp [exOf]; omega)).trans
      (gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj)
    exact (keep4L_walk h hS8 hA hA.p rfl hm (writes_callS4 hok) fun _ _ => rfl).trans
      ⟨⟨fun j hj => hg j (by omega), fun q _ => hsame q id⟩, hg⟩

/-- **From the loop's head** (`cH t`): `n_committed_columns`, to `cN t`. -/
theorem cH_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hnc : NCommittedSpec)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂) {t : Nat} (ht : t < 6)
    (hwk : leavesOk (run code jt cuts4 (cH t).i (cH t).S) (leafS4Ok t (cH t)) = true)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cH t)
      (PF2 R₂ σs T sc pool wp k tb m0 M t) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g',
      At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) (cN t) (PN R₂ σs T sc pool wp k tb m0 M t) g' st2 ∧ Keep4L g st.data g' st2.data) ∨
      AtStop st2) st := by
  have hrs : (cH t).rs[0]? = some (17, 2896) := rfl
  refine walkS4 (A := cH t) hp hA hwk fun lf hl st1 hh => ?_
  obtain ⟨hm, -, hpc⟩ := hh
  rcases leafS4_cases hl with ⟨j, hs, hj, hrsp⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ | ⟨-, -, hi, -⟩ |
    ⟨-, -, hi, -⟩ | ⟨l, r, hs, hr, -⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hA hrs hm hrsp hj hpc).mono fun _ h => .inr h
  all_goals try (rcases hi with hi | hi <;> exact absurd hi (by rw [show (cH t).i = 2060 from rfl]; decide))
  · have hr' : r = 2068 := hr
    subst hr'
    obtain ⟨rfl, hrsp, -, hok⟩ := leafS4_nc hl hs
    rw [hs] at hpc
    exact (nc4 h hS8 hnc hRO₂ ht hA hm hpc hrsp hok).mono fun _ h => .inl h


/-- **Tables of `BuildPre`'s** at a call from the fragment's base, `R` at the call: at their labels, off the callee's
stack, none of the runtime's. -/
theorem tablesOf (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂) {Sc : Nat}
    (hSc : Sc + 8 ≤ S) {σ : RtState} {d : MachineData} (hr : R₂ σ d) (hk0 : Kept m0.dmem d.dmem)
    (hrsp : rspOf d = Fragment.fragBase m0) {L : List (Label × List UInt8)}
    (hL : ∀ t ∈ L, t ∈ buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++
      tableFillTables ++ keccakPaddingTables ++ ProverAsm.Statement.Keccak.keccakFTables) :
    ProverAsm.Statement.TablesAt d Sc L ∧
      ∀ r ∈ ProverAsm.Statement.tableRegions L, ∀ i < r.2, ¬ σ.own (off r.1 i) := by
  refine ⟨fun t ht => ?_, fun r hr' i hi => ?_⟩
  · obtain ⟨⟨hby, hal⟩, hmap, hnw, hap⟩ := h.tables t (hL t ht)
    obtain ⟨hrod, -⟩ := rodT h (hL t ht)
    refine ⟨⟨fun i hi => ?_, hal⟩, fun i hi => hk0 _ (hmap i hi), hnw, ?_⟩
    · rw [hRO₂.rod hr ⟨_, hrod, inR _ hi⟩ (hmap i hi)]
      exact hby i hi
    · exact (OffStack.callee h.rtPre.1 hSc hrsp ⟨hnw, hap⟩).2
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨hrod, hmap⟩ := rodT h (hL t ht)
    exact hRO₂.notOwn hr (.inr (.inr ⟨_, hrod, inR _ hi⟩)) (hmap i hi)

/-- Table `t`'s padding row's block at ghost 224, at `σ` in `d`: handed out along the fragment (`FreshB`), none of
`TABLES`' buffers, not S2's blocks, `g_powers`' buffer nor S4's buffers. -/
def PadLive (σs : RtState) (T : Nat) (sc : Scratches) (tk : List (BitVec 64 × Nat)) (m0 : MachineData) (M : Model4)
    (t : Nat) (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  FreshB σs T sc tk σ m0 (g 224, 8 * (kindOf t).padding.size) d ∧
    (g 224, 8 * (kindOf t).padding.size) ∉ gPowBlocks d.dmem ∧
    (g 224, 8 * (kindOf t).padding.size) ∉
      [(g 98, 864), (g 99, 648), (g 173, 16 * nCols), (g 22, 8 * (g 26).toNat)] ∧
    (g 224, 8 * (kindOf t).padding.size) ∉ M.ba.blocks M.b

/-- The padding row of table `t` at ghosts 223 (capacity), 224 (buffer, nonzero and 8-aligned, as `VecAt` states a
`Vec`'s) and 225 (length), at `σ` in `d`: its block (`PadLive`) holding the row. -/
def PadRow (σs : RtState) (T : Nat) (sc : Scratches) (tk : List (BitVec 64 × Nat)) (m0 : MachineData) (M : Model4)
    (t : Nat) (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  PadLive σs T sc tk m0 M t g σ d ∧ g 223 = BitVec.ofNat 64 (kindOf t).padding.size ∧
    g 225 = BitVec.ofNat 64 (kindOf t).padding.size ∧ KsAt d.dmem (g 224) (kindOf t).padding.toList ∧
    g 224 ≠ 0 ∧ (g 224).toNat % 8 = 0

/-- The facts at `cPd t`: `PN`'s, with the padding row (`PadRow`). -/
def PPd (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (tk : List (BitVec 64 × Nat)) (M : Model4) (t : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P4X R₂ (PadRow σs T sc tk m0 M t) σs T sc pool wp k tb m0 M t g d ∧
    (g 222).toNat = (kindOf t).nCommittedColumns

/-- **`padding`'s call** (back at 2076): the row's `Vec` at `320(%rsp)`, its block handed out. -/
theorem pad4 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {Sp : Nat}
    (hSp : Sp + 8 ≤ S) (hpad : PaddingSpec rt Sp)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂) {t : Nat} (ht : t < 6)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cN t)
      (PN R₂ σs T sc pool wp k tb m0 M t) g st)
    {lf : Leaf} (hm : Match ((cN t).envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok ((cN t).envAt k g st.data) k st1 (.call (methodOf t (·.padding)) 2076))
    (hrsp : lf.S.reg .rsp = some (.ptr 0 0)) (hrdi : lf.S.reg .rdi = some (.ptr 0 328))
    (hok : callS4 [] [(0, 328, 223), (0, 336, 224), (0, 344, 225)] (cN t) (cPd t) lf.S [(0, 328, 352)] = true) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 8
      (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cPd t)
      (PPd R₂ σs T sc pool wp k tb m0 (tkB a) M t) g' st2 ∧ Keep4L g st.data g' st2.data) ∨ AtStop st2) st1 := by
  obtain ⟨v, hv, hmeth⟩ := tableKinds_at ht
  obtain ⟨⟨hPR, h165⟩, h222⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, ⟨hr, hb3, -, hB4⟩, hbuf⟩, -⟩, h83, -, -, h87⟩ := id hPR
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hF := h.frame
  have hstk := h.rtPre.1
  have hrs0 : (cN t).rs[0]? = some (17, 2888 + 8) := rfl
  have hreg0 := Fragment.region0 hA hrs0 st.data
  have hb0 : ((cN t).envAt k g st.data).base 0 = Fragment.fragBase m0 :=
    ProverAsm.Commit.X64.Keep.base0 hA hrs0 _
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  obtain ⟨hr1, hb31, hkb1, -⟩ := run3_walk h hS8 hRO₂ hA rfl hg56 hr hb3 hm (writes_of_callOk2 (callS4_lim3 hok))
  have hB41 := Bufs4.walk h hS8 hA rfl hg56 (fun _ h => absurd h List.not_mem_nil) (fun _ _ => rfl) hm (writes_callS4 hok) hkb1
    hB4 hb3.2.2.1
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs0 hm hrsp
  have hpre := hRO₂.pre hr1 hk0 hrsp1 hSp
  have hla : LiveApart σ st1.data.dmem := hpre.2.2.1
  have hfb := Fragment.fragBase_toNat (m := m0) hF.1
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hrdi' : reg st1.data .rdi = Fragment.fragBase m0 + BitVec.ofNat 64 328 := by
    rw [show reg st1.data .rdi = _ from hm.regs _ _ hrdi]
    show ((cN t).envAt k g st.data).base 0 + BitVec.ofInt 64 328 = _
    rw [hb0]
    rfl
  have e328 : Fragment.fragBase m0 + BitVec.ofNat 64 328 = off (rspOf m0) 320 :=
    Fragment.fragBase_add m0 (j := 328) (by omega)
  have slot : ∀ {o : Nat}, o + 24 ≤ 2888 → ∀ x, InRange (off (rspOf m0) o) 24 x → Fragment.InFrag m0 2888 x :=
    fun ho x hx => hF.inFrag_slot ho hx
  have fmap : ∀ j < 2896, (st1.data.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 j)).isSome :=
    fun j hj => hk _ (hA.wf.mapped 0 _ _ hreg0 j hj)
  have hpreP : PaddingPre rt Sp σ (kindOf t) st1.data := by
    refine ⟨hpre, ?_, hm.df.trans hB.1, fun i hi => ?_, ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩, fun _ => ?_⟩
    · rw [hrsp1, hfb]
      have h16 := h.2.1
      have h8 := hF.1
      omega
    · rw [hrdi', ProverAsm.Runtime.add_ofNat_add]
      exact fmap _ (by omega)
    · rw [List.mem_singleton] at hr
      subst hr
      rw [hrdi', e328]
      exact ⟨hF.offStack hstk hSp hrsp1 (by simp) (by simp), fun i hi => hRO₂.notOwn hr1
        (.inl (frag_mem (slot (by decide) _ (inR _ hi)))) (hF.isSome hstk hS8 (slot (by decide) _ (inR _ hi))),
        ProverAsm.Commit.X64.Keep.GotApart.sub hF.gotApart (slot (by decide))⟩
    · exact tablesOf h hRO₂ hSp hr1 hk0 hrsp1 fun t ht => by
        simp only [tableFillTables, List.mem_append] at ht ⊢
        tauto
  rw [hmeth] at hpc
  refine (At2.callS (Stp := AtStop) (B := cPd t) (σ := []) (res := [])
    (resM := [(0, 328, 223), (0, 336, 224), (0, 344, 225)]) (p := rs3.length) (lim := lim3)
    (clim := [(0, 328, 352)]) (cp := [])
    (Rc := fun q => σ.own q ∨ scratch st1.data Sp q ∨ (st1.data.dmem.get? q).isNone) (H' := fun _ _ => False)
    (P' := fun g' d => PPd R₂ σs T sc pool wp k tb m0 (tkB a) M t g' d ∧ Keep4L g st.data g' d) hA hm hpc
    (hpad v (kindOf t) hv σ) hpreP rfl (callS4_lim3 hok) fun st2 hq => ?_).mono
    fun _ h => h.imp (fun h => ⟨_, { h with p := h.p.1 }, h.p.2⟩) id
  obtain ⟨σ', ptr, hpost, hng, hlive, hdf2, hvec, hcap, hfresh, hks⟩ := hq
  have hkl : KeepsLive σ σ' := fun b hb => by rw [hlive]; exact List.mem_cons_of_mem _ hb
  set n := (kindOf t).padding.size with hn
  set g'' := gC [] [] [(0, 328, 223), (0, 336, 224), (0, 344, 225)] ((cN t).envAt k g st.data) st2.data with hg''
  have he : ∀ j < 223, g'' j = g j := fun j hj =>
    (gC_gok _ _ _ _ st2.data j (by simp [exOf]; omega)).trans (gOf_low (fun _ h => absurd h List.not_mem_nil) _
      (by omega))
  have h87'' : g'' 87 = addrOf ".LCPI325_0" := (he 87 (by omega)).trans h87
  have h165'' : g'' 165 = addrOf ".LCPI325_1" := (he 165 (by omega)).trans h165
  have hk12 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  obtain ⟨cap', hc', hp', hl', -, -, hp0, hp8⟩ := hvec
  have hw223 : g'' 223 = BitVec.ofNat 64 n := by
    show word st2.data.dmem (((cN t).envAt k g st.data).base 0 + BitVec.ofNat 64 328) = _
    rw [hb0, ← hrdi']
    exact ProverAsm.Bus.X64.word_of_usizeAt hcap
  have hw224 : g'' 224 = ptr := by
    show word st2.data.dmem (((cN t).envAt k g st.data).base 0 + BitVec.ofNat 64 336) = _
    rw [hb0, show Fragment.fragBase m0 + BitVec.ofNat 64 336 = off (reg st1.data .rdi) 8 by
      rw [hrdi']; show _ = _ + _ + _; rw [BitVec.add_assoc]; rfl, ProverAsm.Bus.X64.word_of_usizeAt hp']
    exact BitVec.eq_of_toNat_eq (by simp)
  have hw225 : g'' 225 = BitVec.ofNat 64 n := by
    show word st2.data.dmem (((cN t).envAt k g st.data).base 0 + BitVec.ofNat 64 344) = _
    rw [hb0, show Fragment.fragBase m0 + BitVec.ofNat 64 344 = off (reg st1.data .rdi) 16 by
      rw [hrdi']; show _ = _ + _ + _; rw [BitVec.add_assoc]; rfl]
    exact ProverAsm.Bus.X64.word_of_usizeAt hl'
  have hpos : 0 < 8 * n := by
    have := padding_pos ht
    omega
  refine ⟨CallEff.of_rtpost_in hpost hk0
      (fun _ ha => (hRO₂.own hr1 ha).elim (fun h => .inl (.inl h)) fun h => h.elim (fun h => .inr h)
        fun h => .inl (.inr (.inl h)))
      (fun _ ha => .inl (.inl (outB_below h hS8 (Fragment.callee_scratch hstk hSp hrsp1 ha).1))) (fun q hq => ?_)
      (fun r b n hr i hi => hk _ (hA.wf.mapped r b n hr i hi)) (fun r b n hrb i hi hh => ?_),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl _),
    alias3 hA rfl rfl (B := cPd t) rfl (fun j hj => he j (by omega)) h87'' h165'' st2.data,
    bounds3 h hA (B := cPd t) rfl (he 17 (by omega)) h87'' st2.data, fun q hq => ?_, ⟨⟨⟨?_, h165''⟩, ?_⟩, ?_⟩⟩
  · -- the result's 24 bytes, frame range `(0, 328, 352)`
    rw [hrdi'] at hq
    have hnw : NoWrap (Fragment.fragBase m0 + BitVec.ofNat 64 328) 24 := by
      unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)] at hq
    exact ⟨_, List.mem_singleton_self _, _, _, hreg0, by simp only; omega, by simp only; omega⟩
  · obtain ⟨ho, hbel⟩ := rs3_off h hS8 hRO₂ hA rfl rfl ⟨hB.2.1, hB.2.2.1, hg56⟩ h83 h87 h165 hr1 hla hb31 hrb hi
    exact hh.elim ho fun hs => hbel (Fragment.callee_scratch hstk hSp hrsp1 hs).1
  · rcases hq with hq | hq
    · exact .inl (inLim_sub (regions3 rfl rfl fun j hj => he j (by omega)) (fun q hq => lim4_sub q hq) hq)
    · exact hq.elim
  · -- the facts after the call
    obtain ⟨hR', hKB⟩ := hRO₂.call hSp hr1 hk0 hrsp1 hpost hng hkl (fun b hb hnb => by
      rw [hlive] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hfresh.1
      · exact absurd hb hnb) fun q hq => by
      rw [hrdi', e328] at hq
      exact slot (by decide) _ hq
    have hG : ∀ q, InRange (reg st1.data .rdi) 24 q → Fragment.InFrag m0 2888 q := fun q hq => by
      rw [hrdi', e328] at hq
      exact slot (by decide) _ hq
    have hrow : FreshB σs T sc (tkB a) σ' m0 (ptr, 8 * n) st2.data :=
      hRO₂.handed hSp hr1 hk0 hrsp1 hpost hfresh.1 hfresh.2.1 hpos hG
    have hgp2 := gPow_call h hS8 hRO₂ (fun _ => tkB_sub) hSp hr1 hrsp1 hpost fun q hq => .inl (hG q hq)
    have hnot : ∀ x : BitVec 64 × Nat, x ∈ σ.live → x ≠ (ptr, 8 * n) := fun x hx he => hfresh.2.2 (he ▸ hx)
    obtain ⟨hO, hI, hW, hng3⟩ := hb31
    have hB42 := hB41.callRt h hS8 hSp (fun _ h => absurd h List.not_mem_nil) hrsp1 hW hla hpost.2.2.2.1
      (fun x hx q hq hxq => (fresh_off h hS8 (fun _ h => absurd h List.not_mem_nil) (hB41.fresh hW hx) hxq).2
        (by rw [hrdi', e328] at hq; exact slot (by decide) _ hq))
      (fun x _ hf => hKB [] x hf (hkl _ hf.1.1)) (fun hf => hKB [] _ hf (hkl _ hf.1.1)) hgp2
    refine PR.move hPR (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm)
      ⟨hR', ?_, ?_, Bufs4.congr (fun j hj => he j (by omega)) hB42⟩
      (hbuf.imp id fun hf => hf.keep (hkl _ hf.1) ((hm.kept_ro hA.wf).trans hk12))
    · unfold Blocks3
      rw [he 98 (by omega), he 99 (by omega), he 173 (by omega)]
      rw [hgp2]
      exact ⟨hKB _ _ hO (hkl _ hO.1.1), hKB _ _ hI (hkl _ hI.1.1), hKB _ _ hW (hkl _ hW.1.1), hng3⟩
    · refine ⟨⟨by rw [hw224]; exact hrow, by
        rw [hw224]
        exact handed_notGPow h hS8 hRO₂ (fun _ => tkB_sub) hSp hr1 hk0 hrsp1 hpost (fun q hq => .inl (hG q hq))
          hfresh.1 hpos, ?_, ?_⟩, hw223, hw225, by rw [hw224]; exact hks, by rw [hw224]; exact hp0,
          by rw [hw224]; exact hp8⟩
      rw [hw224, he 98 (by omega), he 99 (by omega), he 173 (by omega), he 22 (by omega), he 26 (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (e | e | e | e)
      · exact hnot _ hO.1.1 e.symm
      · exact hnot _ hI.1.1 e.symm
      · exact hnot _ hW.1.1 e.symm
      · rcases hbuf with h26 | hfb
        · have : (g 26).toNat = 0 := by rw [h26]; rfl
          have := congrArg Prod.snd e
          simp only at this
          omega
        · exact hnot _ hfb.1 e.symm
      · rw [hw224]
        intro hmem
        refine hfresh.2.2 (hB41.1 _ ?_ hpos).1.1
        rw [(blocks_fillsTo _ _ _ _ t).1]
        exact hmem
  · rw [he 222 (by omega)]
    exact h222
  · -- what `X4` reads: the walk writes the frame and `IN_TASK`, the call the row's `Vec` in the frame
    refine (keep4L_walk h hS8 hA hA.p.1 rfl hm (writes_callS4 hok) fun _ _ => rfl).trans
      ⟨⟨fun j hj => he j (by omega), z4_call h hSp (fun _ h => absurd h List.not_mem_nil) hrsp1 hla hb31.1 hb31.2.1
        (hbuf.imp id fun hf => hf.keep hf.1 hk) hpost.2.2.2.1 fun _ _ _ q _ hs hq => ?_⟩, fun j hj => he j (by omega)⟩
    rw [hrdi', e328] at hq
    exact (fixed_frag h hS8 (slot (by decide) _ hq)).not_src (fun _ h => absurd h List.not_mem_nil) hs

/-- **From after `n_committed_columns`** (`cN t`): `padding`, to `cPd t`. -/
theorem cN_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Sp : Nat} (hSp : Sp + 8 ≤ S) (hpad : PaddingSpec rt Sp)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂) {t : Nat} (ht : t < 6)
    (hwk : leavesOk (run code jt cuts4 (cN t).i (cN t).S) (leafS4Ok t (cN t)) = true)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cN t)
      (PN R₂ σs T sc pool wp k tb m0 M t) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g',
      At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) (cPd t) (PPd R₂ σs T sc pool wp k tb m0 (tkB a) M t) g' st2 ∧ Keep4L g st.data g' st2.data) ∨
      AtStop st2) st := by
  have hrs : (cN t).rs[0]? = some (17, 2896) := rfl
  have hi : (cN t).i = 2068 := rfl
  refine walkS4 (A := cN t) hp hA hwk fun lf hl st1 hh => ?_
  obtain ⟨hm, -, hpc⟩ := hh
  rcases leafS4_cases hl with ⟨j, hs, hj, hrsp⟩ | ⟨-, hi', -⟩ | ⟨-, hi', -⟩ | ⟨-, hi', -⟩ | ⟨-, -, hi', -⟩ |
    ⟨-, -, hi', -⟩ | ⟨l, r, hs, hr, -, hc⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hA hrs hm hrsp hj hpc).mono fun _ h => .inr h
  all_goals try (rcases hi' with hi' | hi' <;> exact absurd hi' (by rw [hi]; decide))
  have hr' : r = 2076 := hr
  subst hr'
  obtain ⟨rfl, hrsp, hrdi, hok⟩ := leafS4_pad hl hs
  rw [hs] at hpc
  exact pad4 h hS8 hSp hpad hRO₂ ht hA hm hpc hrsp hrdi hok

/-- The facts at `cFl t`, after `fill`: `P3`'s, with the padding row's block (`PadLive`), S4's buffers after table
`t`'s fill. -/
abbrev PFl (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (tk : List (BitVec 64 × Nat)) (M : Model4) (t : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  P4X R₂ (PadLive σs T sc tk m0 M t) σs T sc pool wp k tb m0 M (t + 1)

/-- **The padding row's `free`** (`free(row.ptr)` at 2124, back at 2125): the runtime takes it back
(`RunOk.free`), the other blocks stay live. -/
theorem freeRow (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {Sf : Nat}
    (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂) {t : Nat} (ht : t < 6)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cFl t)
      (PFl R₂ σs T sc pool wp k tb m0 (tkB a) M t) g st)
    {lf : Leaf} (hm : Match ((cFl t).envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok ((cFl t).envAt k g st.data) k st1 (.call "free" 2125)) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    (hrdi : lf.S.reg .rdi = some (.var 224)) (hok : callS4 [] [] (cFl t) (cRf t) lf.S [] = true) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 8
      (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cRf t)
      (PF2 R₂ σs T sc pool wp k tb m0 M (t + 1)) g' st2 ∧ Keep4L g st.data g' st2.data) ∨ AtStop st2) st1 := by
  obtain ⟨hPR, h165⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, ⟨hr, hb3, ⟨hf, hfng, hne, hpm⟩, hB4⟩, hbuf⟩, -⟩, h83, -, -, h87⟩ := id hPR
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel :=
    ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have hstk := h.rtPre.1
  have hrs0 : (cFl t).rs[0]? = some (17, 2888 + 8) := rfl
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  obtain ⟨hr1, hb31, hkb1, -, hgp1⟩ := run3_walk h hS8 hRO₂ hA rfl hg.2.2 hr hb3 hm (writes_of_callOk2 (callS4_lim3 hok))
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs0 hm hrsp
  have hpre := hRO₂.pre hr1 hk0 hrsp1 hSf
  have hla : LiveApart σ st1.data.dmem := hpre.2.2.1
  set n := 8 * (kindOf t).padding.size with hn
  have hf1 : FreshB σs T sc (tkB a) σ m0 (g 224, n) st1.data := hkb1 _ _ hf hf.1.1
  have hrdi1 : reg st1.data .rdi = g 224 := hm.regs _ _ hrdi
  have hsz : n ≠ 864 ∧ n ≠ 648 ∧ n ≠ 16 * nCols := padding_sz ht
  have hPc : FreePre rt Sf σ n st1.data ∧ st1.data.df = false :=
    ⟨⟨hpre, .inr (hrdi1 ▸ ⟨hf1.1.1, hf1.1.2.2.1, hf1.1.2.2.2.1⟩)⟩, hm.df.trans hB.1⟩
  refine (At2.callS (Stp := AtStop) (B := cRf t) (σ := []) (res := []) (resM := []) (p := rs3.length)
    (lim := lim3) (clim := []) (cp := [])
    (Rc := fun q => σ.own q ∨ scratch st1.data Sf q ∨ InRange (g 224) n q ∨ (st1.data.dmem.get? q).isNone)
    (H' := fun _ _ => False) (P' := fun g' d => PF2 R₂ σs T sc pool wp k tb m0 M (t + 1) g' d ∧ Keep4L g st.data g' d)
    hA hm hpc (Qc := fun m m' => FreePost rt Sf σ n m m' ∧ m'.df = false)
    (fun m hm => (hfree σ n m hm).mono fun _ h => .inl h) hPc rfl (callS4_lim3 hok) fun st2 hq => ?_).mono
    fun _ h => h.imp (fun h => ⟨_, { h with p := h.p.1 }, h.p.2⟩) id
  obtain ⟨⟨σ', hpost⟩, hdf2⟩ := hq
  rcases hpost with ⟨h0, -⟩ | ⟨-, hpost, hlive⟩
  · exact absurd (hrdi1 ▸ h0) (hla.2.2 _ hf1.1.1).2.2.1
  rw [hrdi1] at hpost hlive
  set g'' := gC [] [] [] ((cFl t).envAt k g st.data) st2.data with hg''
  have he : ∀ j < 200, g'' j = g j := fun j hj =>
    (gC_gok _ _ _ _ st2.data j (by simp [exOf])).trans (gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj)
  have h87'' : g'' 87 = addrOf ".LCPI325_0" := (he 87 (by omega)).trans h87
  have h165'' : g'' 165 = addrOf ".LCPI325_1" := (he 165 (by omega)).trans h165
  have hk12 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  have hkeep : ∀ x ∈ σ.live, x ≠ (g 224, n) → x ∈ σ'.live := fun x hx hne' => by
    rw [hlive]
    exact (List.mem_erase_of_ne hne').mpr hx
  refine ⟨CallEff.of_rtpost hpost hk0
      (fun _ ha => (hRO₂.own hr1 ha).elim (fun h => .inl (.inl h)) fun h => h.elim (fun h => .inr h)
        fun h => .inl (.inr (.inl h)))
      (fun _ ha => .inl (.inl (outB_below h hS8 (Fragment.callee_scratch hstk hSf hrsp1 ha).1)))
      (fun q hq => by
        obtain ⟨j, hj, rfl⟩ := inRange_eq hq
        rcases hf1.1.2.2.2.2 j hj with ho | hu | ⟨x, hx, hin⟩
        · exact .inl (.inl (outB_own h hS8 ho))
        · exact .inr hu
        · rcases List.mem_append.mp hx with hx | hx
          · exact .inl (.inl (line_outB h ⟨x, List.mem_append_left _ hx, hin⟩))
          · exact .inl (.inr (.inl ⟨x, hx, hin⟩)))
      (fun r b n hr i hi => hk _ (hA.wf.mapped r b n hr i hi)) (fun r b n hrb i hi hh => ?_),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl _),
    alias3 hA rfl rfl (B := cRf t) rfl he h87'' h165'' st2.data,
    bounds3 h hA (B := cRf t) rfl (he 17 (by omega)) h87'' st2.data, fun q hq => ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨ho, hbel⟩ := rs3_off h hS8 hRO₂ hA rfl rfl hg h83 h87 h165 hr1 hla hb31 hrb hi
    rcases hh with hh | hh | hh
    · exact ho hh
    · exact hbel (Fragment.callee_scratch hstk hSf hrsp1 hh).1
    · exact fresh_off3 h hS8 hA rfl rfl hg h83 h87 h165 hla hb31 (fun _ hx => tkB_sub hx) hf1 hsz hrb hi
        hh
  · rcases hq with hq | hq
    · refine .inl (inLim_sub (regions3 rfl rfl he) (fun q hq => lim3_sub q ?_) hq)
      rw [List.append_nil] at hq
      exact List.mem_append_left _ hq
    · exact hq.elim
  · obtain ⟨hR', hkb⟩ := hRO₂.free hSf hr1 hk0 hrsp1 hf1 (by rw [hgp1]; exact hfng) hpost hlive
    have hk2 : Kept st.data.dmem st2.data.dmem := hk.trans hk12
    obtain ⟨hO, hI, hW, hng3⟩ := hb31
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
    have hB41 := Bufs4.walk h hS8 hA rfl hg.2.2 (fun _ h => absurd h List.not_mem_nil) (fun _ _ => rfl) hm (writes_callS4 hok)
      hkb1 hB4 hb3.2.2.1
    have hB42 := hB41.free h hS8 hSf hrsp1 hW hla hf1.1.1 (fun x hx e => by
      subst e
      rcases hx with e | ⟨hx, -⟩
      · exact hsz.2.2 (congrArg Prod.snd e)
      · rw [(blocks_fillsTo _ _ _ _ (t + 1)).1] at hx
        exact hpm hx) (fun _ e => hne.2.2.2 e.symm) hpost hlive hkb
      (gPow_call h hS8 hRO₂ (fun _ => tkB_sub) hSf hr1 hrsp1 hpost fun q hq => .inr (.inl ⟨_, hf1, hq⟩))
    refine ⟨PR.move hPR (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm)
      ⟨hR', ?_, trivial, Bufs4.congr (fun j hj => he j (by omega)) hB42⟩
      (hbuf.imp id fun hb => hb.keep (hkeep _ hb.1 fun e => hne.2.2.2 e.symm) hk2), h165''⟩
    unfold Blocks3
    rw [he 98 (by omega), he 99 (by omega), he 173 (by omega)]
    rw [gPow_call h hS8 hRO₂ (fun _ => tkB_sub) hSf hr1 hrsp1 hpost fun q hq => .inr (.inl ⟨_, hf1, hq⟩)]
    exact ⟨hkb _ _ hO (hkeep _ hO.1.1 fun e => hne.1 e.symm), hkb _ _ hI (hkeep _ hI.1.1 fun e => hne.2.1 e.symm),
      hkb _ _ hW (hkeep _ hW.1.1 fun e => hne.2.2.1 e.symm), hng3⟩
  · -- what `X4` reads: the walk writes the frame and `IN_TASK`, the call's gift is the padding row's block, none of
    -- `z4`'s (`PadLive`)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
    have hg : ∀ j < 222, g'' j = g j := fun j hj => (gC_gok _ _ _ _ st2.data j (by simp [exOf])).trans
      (gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj)
    refine (keep4L_walk h hS8 hA hA.p rfl hm (writes_callS4 hok) fun _ _ => rfl).trans
      ⟨⟨fun j hj => hg j (by omega),
        z4_call h hSf (fun _ h => absurd h List.not_mem_nil) hrsp1 hla hb31.1 hb31.2.1
          (hbuf.imp id fun hb => hb.keep hb.1 hk) hpost.2.2.2.1
          (z4_apart hla (y := (g 224, n)) hf1.1.1 (fun _ e => hne.2.2.2 e.symm) (fun e => hne.1 e.symm)
            (fun e => hne.2.1 e.symm))⟩, hg⟩

/-- **From after `fill`** (`cFl t`): the padding row freed (`cRf t`), or the free skipped: the next table's head or
`c5`. -/
theorem cFl_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Sf : Nat} (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂) {t : Nat} (ht : t < 6)
    (hwk : leavesOk (run code jt cuts4 (cFl t).i (cFl t).S) (leafS4Ok t (cFl t)) = true)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cFl t)
      (PFl R₂ σs T sc pool wp k tb m0 (tkB a) M t) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g',
      At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) (cRf t) (PF2 R₂ σs T sc pool wp k tb m0 M (t + 1)) g' st2 ∧ Keep4L g st.data g' st2.data) ∨
      (t < 5 ∧ ∃ g', At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) (cH (t + 1)) (PF2 R₂ σs T sc pool wp k tb m0 M (t + 1)) g' st2 ∧
        Keep4L g st.data g' st2.data) ∨
      (t = 5 ∧ ∃ g', At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) c5 (fun g d => PF2 R₂ σs T sc pool wp k tb m0 M (t + 1) g d ∧ Win5 a M g) g' st2 ∧
        Keep4L g st.data g' st2.data) ∨
      AtStop st2) st := by
  have h87 : g 87 = addrOf ".LCPI325_0" := hA.p.1.2.2.2.2
  have h165 : g 165 = addrOf ".LCPI325_1" := hA.p.2
  have hrs : (cFl t).rs[0]? = some (17, 2896) := rfl
  have hi : (cFl t).i = 2113 := rfl
  refine walkS4 (A := cFl t) hp hA hwk fun lf hl st1 hh => ?_
  obtain ⟨hm, hcd, hpc⟩ := hh
  rcases leafS4_cases hl with ⟨j, hs, hj, hrsp⟩ | ⟨-, hi', -⟩ | ⟨-, hi', -⟩ | ⟨-, hi', -⟩ | ⟨hs, ht5, -, hok⟩ |
    ⟨hs, ht5, -, hok⟩ | ⟨l, r, hs, hr, -, -⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hA hrs hm hrsp hj hpc).mono fun _ h => .inr (.inr (.inr h))
  · exact absurd hi' (by rw [hi]; decide)
  · exact absurd hi' (by rw [hi]; decide)
  · exact absurd hi' (by rw [hi]; decide)
  · rw [hs] at hpc
    have he : ∀ j < 200, gOf [] ((cFl t).envAt k g st.data) j = g j :=
      fun j hj => gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj
    exact .done _ (.inr (.inl ⟨ht5, _, edge3 hA rfl rfl rfl (B := cH (t + 1)) rfl rfl rfl
      (fun _ h => absurd h List.not_mem_nil) hm hpc (edgeS4_lim3 hok) h87 h165
      (bounds3 h hA (B := cH (t + 1)) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _)
      (p4_walk h hS8 hRO₂ hA rfl hm (writes_of_edgeOk2' hok) he fun _ _ => trivial),
      keep4L_walk h hS8 hA hA.p rfl hm (writes_of_edgeOk2' hok) fun j hj =>
        gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj⟩))
  · rw [hs] at hpc
    have hσ : ∀ q ∈ σ5 lf.S, 200 ≤ q.1 := by simp [σ5]
    have he : ∀ j < 200, gOf (σ5 lf.S) ((cFl t).envAt k g st.data) j = g j := fun j hj => gOf_low hσ _ hj
    exact .done _ (.inr (.inr (.inl ⟨ht5, _, edge3 hA rfl rfl rfl (B := c5) rfl rfl rfl hσ hm hpc (edgeS4_lim3 hok) h87 h165
      (bounds3 h hA (B := c5) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _)
      ⟨p4_walk h hS8 hRO₂ hA rfl hm (writes_of_edgeOk2' hok) he fun _ _ => trivial,
        win5_at h rfl hA (leafS4_win5 hl hs) hcd⟩,
      keep4L_walk h hS8 hA hA.p rfl hm (writes_of_edgeOk2' hok) fun j hj =>
        gOf_low (n := 222) (by simp [σ5]) _ hj⟩)))
  · have hr' : r = 2125 := hr
    subst hr'
    obtain ⟨rfl, hrsp, hrdi, hok⟩ := leafS4_free hl hs
    rw [hs] at hpc
    exact (freeRow h hS8 hSf hfree hRO₂ ht hA hm hpc hrsp hrdi hok).mono fun _ h => h.imp_right fun h => .inr (.inr h)

/-- **From the padding row's `free`** (`cRf t`): to the next table's head, or after the last, the first four windows'
lengths checked, to D4's start (`c5`). -/
theorem cRf_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂) {t : Nat}
    (hwk : leavesOk (run code jt cuts4 (cRf t).i (cRf t).S) (leafS4Ok t (cRf t)) = true)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cRf t)
      (PF2 R₂ σs T sc pool wp k tb m0 M (t + 1)) g st) :
    Eventually (step1 Host.exe) (fun st2 => (t < 5 ∧ ∃ g',
      At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) (cH (t + 1)) (PF2 R₂ σs T sc pool wp k tb m0 M (t + 1)) g' st2 ∧
        Keep4L g st.data g' st2.data) ∨
      (t = 5 ∧ ∃ g', At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) c5 (fun g d => PF2 R₂ σs T sc pool wp k tb m0 M (t + 1) g d ∧ Win5 a M g) g' st2 ∧
        Keep4L g st.data g' st2.data) ∨
      AtStop st2) st := by
  have h87 : g 87 = addrOf ".LCPI325_0" := hA.p.1.2.2.2.2
  have h165 : g 165 = addrOf ".LCPI325_1" := hA.p.2
  have hrs : (cRf t).rs[0]? = some (17, 2896) := rfl
  have hi : (cRf t).i = 2125 := rfl
  refine walkS4 (A := cRf t) hp hA hwk fun lf hl st1 hh => ?_
  obtain ⟨hm, hcd, hpc⟩ := hh
  rcases leafS4_cases hl with ⟨j, hs, hj, hrsp⟩ | ⟨-, hi', -⟩ | ⟨-, hi', -⟩ | ⟨-, hi', -⟩ | ⟨hs, ht5, -, hok⟩ |
    ⟨hs, ht5, -, hok⟩ | ⟨l, r, hs, hr, -, hc⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hA hrs hm hrsp hj hpc).mono fun _ h => .inr (.inr h)
  · exact absurd hi' (by rw [hi]; decide)
  · exact absurd hi' (by rw [hi]; decide)
  · exact absurd hi' (by rw [hi]; decide)
  · rw [hs] at hpc
    have he : ∀ j < 200, gOf [] ((cRf t).envAt k g st.data) j = g j :=
      fun j hj => gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj
    exact .done _ (.inl ⟨ht5, _, edge3 hA rfl rfl rfl (B := cH (t + 1)) rfl rfl rfl
      (fun _ h => absurd h List.not_mem_nil) hm hpc (edgeS4_lim3 hok) h87 h165
      (bounds3 h hA (B := cH (t + 1)) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _)
      (p4_walk h hS8 hRO₂ hA rfl hm (writes_of_edgeOk2' hok) he fun _ _ => trivial),
      keep4L_walk h hS8 hA hA.p rfl hm (writes_of_edgeOk2' hok) fun j hj =>
        gOf_low (fun _ h => absurd h List.not_mem_nil) _ hj⟩)
  · rw [hs] at hpc
    have hσ : ∀ q ∈ σ5 lf.S, 200 ≤ q.1 := by simp [σ5]
    have he : ∀ j < 200, gOf (σ5 lf.S) ((cRf t).envAt k g st.data) j = g j := fun j hj => gOf_low hσ _ hj
    exact .done _ (.inr (.inl ⟨ht5, _, edge3 hA rfl rfl rfl (B := c5) rfl rfl rfl hσ hm hpc (edgeS4_lim3 hok) h87 h165
      (bounds3 h hA (B := c5) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _)
      ⟨p4_walk h hS8 hRO₂ hA rfl hm (writes_of_edgeOk2' hok) he fun _ _ => trivial,
        win5_at h rfl hA (leafS4_win5 hl hs) hcd⟩,
      keep4L_walk h hS8 hA hA.p rfl hm (writes_of_edgeOk2' hok) fun j hj =>
        gOf_low (n := 222) (by simp [σ5]) _ hj⟩))
  · have hr' : r = 0 := hr
    exfalso
    rcases hc with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | h2 | h2 | h2 | h2 <;> omega

end

end

end ProverAsm.Layout.X64.Build
