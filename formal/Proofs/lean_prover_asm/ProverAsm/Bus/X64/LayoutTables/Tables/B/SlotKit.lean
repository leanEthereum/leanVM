module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgKit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SCuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Pure
public import ProverAsm.Bus.X64.LayoutTables.VcJt

/-!
# `tables`' phase B: the steps of a value slot cell

A value slot cell's body calls `value_column` twice (`f_valColL`, `g_pure`); `ValueColumnPost` fixes each result,
so the next cut has them as literals (`AtT.relit2`) and the walks that follow branch on nothing. A limb that is a
column is `prod(val, c, 0)` built inline over `constant(0)`, which the code builds first and frees: that leaf stays
among the blocks being filled once it is no longer a region (`f_edgeS`, its base a ghost), `malloc` and its null test
keep it there (`f_malH`, `f_blkH`), and `free` takes it back (`f_freeH`). The leaf's length is then a word the cut
knows (`f_recK`). `f_moveL` moves the forms before `prod`; `f_memS` is `f_memL` with height words of any
expression.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- A block among `bl`'s blocks is among `hid ++ bl`'s. -/
theorem blksAt_right {hid bl : List (Nat × Nat)} {g : Nat → BitVec 64} {x : BitVec 64 × Nat} (h : x ∈ blksAt bl g) :
    x ∈ blksAt (hid ++ bl) g := by
  unfold blksAt at h ⊢
  rw [List.map_append]
  exact List.mem_append_right _ h

/-- A slot limb's inline form, `prod(val, c, 0)` with `val = 81 ≤ c`. -/
theorem slotLimb_term (c : Nat) (h : 81 ≤ c) : FormRs.term [81, c] (eNew 1 0 0) = prod 81 c 0 := by
  rw [prod_term h]
  simp only [prod, Nat.min_comm, Nat.max_comm]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A cut's RAX and RDX restated**: the ghosts `ja` and `jd` there, as expressions of the same values. -/
theorem AtT.relit2 {i ret : Nat} {rest : List (Reg64 × Sym)} {w : List Write} {bl : List (Nat × Nat)} {buf : Bool}
    {labs : List (Label × Nat × Nat)} {bnds : List (Sym × Nat)} {ja jd : Nat} {s1 s2 : Sym}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG i ((.rax, .var ja) :: (.rdx, .var jd) :: rest) w bl ret buf labs bnds) P g st)
    (h1 : s1.eval ((cutG i ((.rax, .var ja) :: (.rdx, .var jd) :: rest) w bl ret buf labs bnds).envAt k g st.data)
      = g ja)
    (h2 : s2.eval ((cutG i ((.rax, .var ja) :: (.rdx, .var jd) :: rest) w bl ret buf labs bnds).envAt k g st.data)
      = g jd) :
    AtT k S σ0 m0 (cutG i ((.rax, s1) :: (.rdx, s2) :: rest) w bl ret buf labs bnds) P g st := by
  refine ⟨hA.pc, hA.fixed, hA.wf, { hA.m with regs := fun r v h => ?_ }, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩
  have hr := hA.m.regs
  unfold Cut2.S SState.reg init at h hr
  simp only [allRegs_map_getElem?, Option.getD_some, Option.some.injEq] at h hr
  subst h
  cases r <;> first
    | exact hr _ _ rfl
    | exact (hr .rax _ rfl).trans h1.symm
    | exact (hr .rdx _ rfl).trans h2.symm

/-- **`value_column(from, to, at)`**, from a cut `A` of B (no blocks being filled) to `B`, whose RAX and RDX are
the result `v`, literals (`optS`): the walk (which may read the label regions' words `ws`), the call (`g_pure`), the
result restated (`AtT.relit2`). -/
theorem f_valColL (hp : Placed code k) (hvc : ValueColumnSpec Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {c iA retA iB retB : Nat} {regsA rest : List (Reg64 × Sym)} {wA wB : List Write}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {ja jd : Nat} {ws : List Write}
    (hws : ∀ w ∈ ws, w ∈ labWB)
    (hw : run code jt cs iA (withRo (cutB iA regsA wA [] retA) ws).S = some [⟨cnd, Sy, .call valueColumnLabel iB⟩])
    (hret : retA = iB) (hA0 : Std0 (cutB iA regsA wA [] retA) = true)
    (hB0 : Std0 (cutB iB ((.rax, .var ja) :: (.rdx, .var jd) :: rest) wB [] retB) = true)
    (hok : callOk2 [] [(.rax, ja), (.rdx, jd)] [] (cutB iA regsA wA [] retA)
      (cutB iB ((.rax, .var ja) :: (.rdx, .var jd) :: rest) wB [] retB) (cutB iA regsA wA [] retA).rs.length Sy
      [(0, 0, 2064)] [] [] = true)
    (hcv : ((cutB iA regsA wA [] retA).dirty ++ [(0, 0, 2064)] ++ []).all
      (covered [] (exOf [(.rax, ja), (.rdx, jd)] []) (cutB iA regsA wA [] retA)
        (cutB iB ((.rax, .var ja) :: (.rdx, .var jd) :: rest) wB [] retB)) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {f t a : Nat} (hrdi : Sy.reg .rdi = some (.lit f))
    (hrsi : Sy.reg .rsi = some (.lit t)) (hrdx : Sy.reg .rdx = some (.lit a))
    (hft : f < 2 ^ 64 ∧ t < 2 ^ 64 ∧ a < 2 ^ 64) (hargs : ValueColumnArgs f t a) {v : Option Nat}
    (hv : valueColumnRs f t a = v) (hja : ja ≠ jd)
    {r0 : GRecs} {fs : List (Nat × FormRs)}
    (hun : (({ r0 with fs := fs } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ 2072) (hbuf : r0.buf = false)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutB iA regsA wA [] retA) (FS rt σ0 m0 r0 fs [] (fun _ => True) c) g st)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + c)) →
      gC [] [(.rax, ja), (.rdx, jd)] [] ((cutB iA regsA wA [] retA).envAt k g st.data) d2 j = g j)
    (hAl : LabsOk (cutB iA regsA wA [] retA) = true := by decide +kernel)
    (hd : DirtyG (cutB iA regsA wA [] retA) = true := by decide +kernel) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0
      (cutB iB ((.rax, (optS v jd).1) :: (.rdx, (optS v jd).2) :: rest) wB [] retB) (FS rt σ0 m0 r0 fs []
        (fun _ => True) c) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine walkB (cs := cs) hp hpre hS hA hA0 hd cutB_labs hws hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } []) hA.p.1
  have hlit : ∀ (r : Reg64) (x : Nat), Sy.reg r = some (.lit x) → x < 2 ^ 64 → (reg st1.data r).toNat = x :=
    fun r x hr hx => by
      rw [show reg st1.data r = _ from hm.regs r _ hr]
      show (BitVec.ofNat 64 x).toNat = x
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have h1 := hlit .rdi f hrdi hft.1
  have h2 := hlit .rsi t hrsi hft.2.1
  have h3 := hlit .rdx a hrdx hft.2.2
  have hrsp1 : rspOf st1.data = fr0 m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show ((cutB iA regsA wA [] retA).envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (frame_region hA hA0)]
    exact BitVec.add_zero _
  have hrod := rod_leaf hpre hS hA hA0 hd hm (callOk2_within hok) (by simp [LimG])
  have hjt : VcJtAt st1.data Sr :=
    vcJt_below hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (stack_facts hpre).1 hSr hrsp1 fun i hi =>
      hrod _ (rod_of_buf hpre (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1
          (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hi)
  have hres : ∀ d2, gC [] [(.rax, ja), (.rdx, jd)] [] ((cutB iA regsA wA [] retA).envAt k g st.data) d2 ja =
        reg d2 .rax ∧
      gC [] [(.rax, ja), (.rdx, jd)] [] ((cutB iA regsA wA [] retA).envAt k g st.data) d2 jd = reg d2 .rdx :=
    fun d2 => by simp [gC, hja]
  refine Eventually.mono (g_pure (l := valueColumnLabel) hvc hSr hpre hA0 hB0 (n := c)
    (r := { r0 with fs := fs }) hAl rfl rfl rfl hA1 hm hpc hok hcv hrsp
    (fun hk => ⟨hk, by rw [h1, h2, h3]; exact hargs, hjt⟩) (fun m' ⟨hsv, _, hso, hdf⟩ => ⟨hsv, hso, hdf⟩) hun hrec2 hg
    (Q := fun g' => OptIs (g' ja) (g' jd) (valueColumnRs f t a))
    (fun d2 ⟨_, hopt, _, _⟩ => by rw [(hres d2).1, (hres d2).2]; rw [h1, h2, h3] at hopt; exact hopt)
    (cutG_take10.trans (congrArg rsGb hbuf.symm)) rfl) fun st2 ⟨g', hB⟩ => ⟨g', ?_⟩
  have hB' := hB.reP (P' := FS rt σ0 m0 r0 fs [] (fun _ => True) c) ⟨hB.p.1, trivial⟩
  have hq := hB.p.2
  rw [hv] at hq
  cases v with
  | none => exact AtT.relit2 hB' (by show BitVec.ofNat 64 0 = _; exact hq.symm) rfl
  | some n =>
    exact AtT.relit2 hB' (by show BitVec.ofNat 64 1 = _; exact hq.1.symm)
      (by show BitVec.ofNat 64 n = _; rw [← hq.2]; exact BitVec.ofNat_toNat _ _)

/-- **An edge that drops a block being filled from the regions**, `f_edgeL` with `B`'s ghost `j` the base of `A`'s
region `rj`: `B` may name the dropped block's base. -/
theorem f_edgeS (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {c iA retA : Nat} {buf : Bool} {labs : List (Label × Nat × Nat)} {regsA : List (Reg64 × Sym)} {wA : List Write}
    {bl : List (Nat × Nat)} {B : Cut2} {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState}
    (hw : run code jt cs iA (cutG iA regsA wA bl retA buf labs).S = some [⟨cnd, Sy, .at B.i⟩])
    (hA0 : Std0 (cutG iA regsA wA bl retA buf labs) = true) (hB0 : Std0 B = true) {p : Nat} (hp10 : 10 ≤ p)
    (hBr : B.rs = (cutG iA regsA wA bl retA buf labs).rs.take p) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) {lim : List (Nat × Nat × Nat)} (hl : limG bl lim labs.length = true)
    {j rj : Nat} (hrj : ∀ g, ((cutG iA regsA wA bl retA buf labs).regions g)[rj]? = some (g j, (bl.getD 0 (0, 0)).2))
    (hok : edgeOk2 [(j, .ptr rj 0)] (cutG iA regsA wA bl retA buf labs) B p Sy lim = true)
    (hwi : writesWithin Sy lim = true)
    (hcv : ((cutG iA regsA wA bl retA buf labs).dirty ++ lim).all
      (coveredP [(j, .ptr rj 0)] [] (cutG iA regsA wA bl retA buf labs) B p) = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)}
    (hun : (({ r0 with fs := fs } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA bl retA buf labs) (FS rt σ0 m0 r0 fs bl Q c) g st)
    (hbuf : r0.buf = buf := by rfl) (hAl : LabsOk (cutG iA regsA wA bl retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 B (FS rt σ0 m0 r0 fs bl Q c) g' st') st := by
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt bl g)) hA.p.1
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hwi (fun h => cutG_lim hA1 hl h) hun hrec2
  have hgj : gOf [(j, .ptr rj 0)] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) = g := funext fun j' => by
    by_cases h : j' = j
    · subst h
      simp only [gOf, sv, List.lookup, beq_self_eq_true, Option.getD_some]
      show ((cutG iA regsA wA bl retA buf labs).envAt k g st.data).base rj + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (hrj g)]
      exact BitVec.add_zero _
    · simp only [gOf, sv, List.lookup, show (j' == j) = false from beq_false_of_ne h, Option.getD_none]
      rfl
  exact g_drop (B := B) (p := p) (σ := [(j, .ptr rj 0)]) hpre hS hA0 hB0 cutG_take10 hp10 hBr hAl hBal hBb hA
    hA.p.1 (cutG_born (fun h => by simp [GRecs.rb, hbuf, h]) fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    ⟨hF, hA.p.2⟩ hgj

/-- **`f_malL` with blocks being filled that are not regions** (`hid`): the cut's blocks `bl`, the facts' `hid ++
bl`. -/
theorem f_malH (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {buf : Bool} {labs : List (Label × Nat × Nat)} {regsA : List (Reg64 × Sym)} {wA : List Write}
    {hid bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState}
    (hw : run code jt cs iA (cutG iA regsA wA bl retA buf labs).S = some [⟨cnd, Sy, .call "malloc" B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutG iA regsA wA bl retA buf labs) = true) (hB0 : Std0 B = true)
    (hBr : B.rs = (cutG iA regsA wA bl retA buf labs).rs) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    (hbn : BornG (cutG iA regsA wA bl retA buf labs) = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)} {j sz : Nat}
    {lim : List (Nat × Nat × Nat)} (hl : limG bl lim labs.length = true)
    (hun : ((({ r0 with fs := fs } : GRecs).recs).all fun q => untouched Sy 0 q.1 q.2) = true)
    (hok : callOk2 [] [(.rax, j)] [] (cutG iA regsA wA bl retA buf labs) B (cutG iA regsA wA bl retA buf labs).rs.length
      Sy lim [] [] = true)
    (hcv : ((cutG iA regsA wA bl retA buf labs).dirty ++ lim ++ []).all
      (coveredP [] (exOf [(.rax, j)] []) (cutG iA regsA wA bl retA buf labs) B
        (cutG iA regsA wA bl retA buf labs).rs.length) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.lit sz)) (h8 : 8 ≤ sz)
    (hsz : sz < 2 ^ 64) (hrec2 : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA bl retA buf labs) (FS rt σ0 m0 r0 fs (hid ++ bl) Q c) g st)
    (hg : ∀ d2 j', (j' = 17 ∨ j' = 22 ∨ j' = 46 ∨ (31 ≤ j' ∧ j' < 31 + c)) →
      gC [] [(.rax, j)] [] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) d2 j' = g j')
    (hj : ∀ d2, gC [] [(.rax, j)] [] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2,
      blksAt (hid ++ bl) (gC [] [(.rax, j)] [] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) d2) =
        blksAt (hid ++ bl) g)
    (hQ : ∀ d2, Q (gC [] [(.rax, j)] [] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) d2))
    (hbuf : r0.buf = buf := by rfl) (hAl : LabsOk (cutG iA regsA wA bl retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 B
      (FM rt σ0 m0 r0 fs (hid ++ bl) j sz Q c) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt (hid ++ bl) g)) hA.p.1
  have hF := GFacts.leaf hpre hS hA1 hA0 hm (callOk2_within hok)
    (fun h => (cutG_lim hA1 hl h).imp_right fun ⟨x, hx, hxa⟩ => ⟨x, blksAt_right hx, hxa⟩) hun hrec2
  exact g_malloc (B := B) (padF := blksAt (hid ++ bl)) hmal hSr hpre hA0 hB0 cutG_take10 hBr hAl hBal hBb hbn hA hm
    hpc hF (fun s _ => cutG_born (fun h => by simp [GRecs.rb, hbuf, h])
      fun x hx => List.mem_append_left _ (blksAt_right hx)) hok hcv hrsp hrdi h8 hsz hrec2 hg hj hpad hQ

/-- **`f_blkL` with blocks being filled that are not regions** (`hid`). -/
theorem f_blkH (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {c iA retA : Nat} {buf : Bool} {labs : List (Label × Nat × Nat)} {regsA : List (Reg64 × Sym)} {wA : List Write}
    {hid bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {c1 c2 : List (SBool × Bool)} {S1 Sy : SState} {l : Label} {j sz : Nat}
    (hw : run code jt cs iA (cutG iA regsA wA bl retA buf labs).S = some [⟨c1, S1, .call l retA⟩,
      ⟨(SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0), false) :: c2, Sy, .at B.i⟩])
    (hl : l ∈ stopEntries) (hA0 : Std0 (cutG iA regsA wA bl retA buf labs) = true) (hB0 : Std0 B = true)
    (hbn : BornG (cutG iA regsA wA bl retA buf labs) = true)
    (hBr : B.rs = (cutG iA regsA wA bl retA buf labs).rs ++ [(j, sz)])
    (hBborn : (cutG iA regsA wA bl retA buf labs).rs.length ∈ B.born) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hpos : ∀ q ∈ (cutG iA regsA wA bl retA buf labs).rs, 0 < q.2 ∨ q = (22, 0))
    (hsz : 0 < sz)
    (hBd : ∀ q ∈ (cutG iA regsA wA bl retA buf labs).dirty, q ∈ B.dirty)
    (hok : edgeOk2 [] (cutG iA regsA wA bl retA buf labs) B (cutG iA regsA wA bl retA buf labs).rs.length Sy [] = true)
    (hwi : writesWithin Sy [] = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)} {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA bl retA buf labs) (FM rt σ0 m0 r0 fs (hid ++ bl) j sz Q c) g st)
    (hbuf : r0.buf = buf := by rfl) (hAl : LabsOk (cutG iA regsA wA bl retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (FS rt σ0 m0 r0 fs (hid ++ (bl ++ [(j, sz)])) Q c) g' st') st := by
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, hl, h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g j ≠ 0 := fun h0 => by
    have := (zero_test (.var j) hc.1).mpr h0
    cases this
  have h := g_blk (A := cutG iA regsA wA bl retA buf labs) (B := B) (n := c) (r := { r0 with fs := fs })
    (pad := blksAt (hid ++ bl) g) (j := j) (sz := sz) hpre hS hA0 hB0 cutG_take10 hAl hbn hBr hBborn hBal hBb
    hpos hsz hBd
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 c { r0 with fs := fs } (blksAt (hid ++ bl) g) j sz g' d ∧ Q g') hA.p)
    hnz (fun s _ => cutG_born (fun h => by simp [GRecs.rb, hbuf, h])
      fun x hx => List.mem_append_left _ (blksAt_right hx)) hm hpc hok hwi
  rw [show gOf [] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) = g from funext fun _ => rfl] at h
  refine h.reP ⟨?_, h.p.2⟩
  rw [show blksAt (hid ++ (bl ++ [(j, sz)])) g = blksAt (hid ++ bl) g ++ [(g j, sz)] by
    simp [blksAt, List.map_append]]
  exact h.p.1

/-- **`free` of a block being filled that is no region** (the first of `(jf, nf) :: bl`, RDI its base, the ghost
`jf`), from a cut `A` of B to G to `B`, which has `A`'s regions: the runtime takes the block back. -/
theorem f_freeH (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {buf : Bool} {labs : List (Label × Nat × Nat)} {regsA : List (Reg64 × Sym)} {wA : List Write}
    {bl : List (Nat × Nat)} {B : Cut2} {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {jf nf : Nat}
    (hw : run code jt cs iA (cutG iA regsA wA bl retA buf labs).S = some [⟨cnd, Sy, .call "free" B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutG iA regsA wA bl retA buf labs) = true) (hB0 : Std0 B = true)
    (hBr : B.rs = (cutG iA regsA wA bl retA buf labs).rs) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    (hbn : BornG (cutG iA regsA wA bl retA buf labs) = true)
    {lim : List (Nat × Nat × Nat)} (hl : limG bl lim labs.length = true)
    (hok : callOk2 [] [] [] (cutG iA regsA wA bl retA buf labs) B (cutG iA regsA wA bl retA buf labs).rs.length
      Sy lim [] [] = true)
    (hcv : ((cutG iA regsA wA bl retA buf labs).dirty ++ lim ++ []).all
      (coveredP [] (exOf [] []) (cutG iA regsA wA bl retA buf labs) B
        (cutG iA regsA wA bl retA buf labs).rs.length) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.var jf))
    {r0 : GRecs} {fs : List (Nat × FormRs)}
    (hun : (({ r0 with fs := fs } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA bl retA buf labs) (FS rt σ0 m0 r0 fs ((jf, nf) :: bl) Q c) g st)
    (hbuf : r0.buf = buf := by rfl) (hAl : LabsOk (cutG iA regsA wA bl retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 B (FS rt σ0 m0 r0 fs bl Q c) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt ((jf, nf) :: bl) g)) hA.p.1
  have hF := GFacts.leaf hpre hS hA1 hA0 hm (callOk2_within hok)
    (fun h => (cutG_lim hA1 hl h).imp_right fun ⟨x, hx, hxa⟩ => ⟨x, List.mem_cons_of_mem _ hx, hxa⟩) hun hrec2
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, hpad⟩ := hF
  beta_reduce at hperm hnb
  set E0 := (cutG iA regsA wA bl retA buf labs).envAt k g st.data with hE0
  let r := ({ r0 with fs := fs } : GRecs)
  let blk : BitVec 64 × Nat := (g jf, nf)
  let K := blksAt bl g ++ (r.rb g ++ s.blocks r)
  have hb0 : E0.regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = fr0 m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show E0.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = g jf := hm.regs .rdi _ hrdi
  have hpermK : σ.live.Perm (([blk] ++ K) ++ σ0.live) := hperm
  have hnbK : ∀ x ∈ [blk] ++ K, NewBlk σ0 m0 σ st1.data x.1 x.2 := hnb
  have hlK : ∀ x ∈ K, x ∈ σ.live := fun x hx => hpermK.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ hx))
  have hpw := live_pairwise hrt hpermK
  have hFK : ∀ x ∈ [blk], ∀ y ∈ K, Apart x.1 x.2 y.1 y.2 := (List.pairwise_append.mp hpw).2.2
  have hB1 := hnbK blk (by simp)
  have hlive1 : (g jf, nf) ∈ σ.live :=
    hpermK.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
  have hnz : g jf ≠ 0 := (hpad blk (by simp [blk, blksAt])).1
  have hG : ∀ a, InRange (reg st1.data .rdi) nf a → InRegions [blk] a := fun a h =>
    ⟨blk, List.mem_singleton_self _, by rw [hrdi1] at h; exact h⟩
  have hRc : ∀ {a}, σ.own a ∨ scratch st1.data Sr a ∨ InRegions [blk] a ∨ (st1.data.dmem.get? a).isNone →
      ¬Mine σ0 S m0 a ∧ ¬InRegions K a := fun h =>
    rc_split_rt hpre hSr hrsp1 hk0 hrt hnbK hlK hFK h
  -- the block misses the cut's regions
  have hXr : ∀ (rr : Nat) (b : BitVec 64) (n : Nat), E0.regions[rr]? = some (b, n) →
      ∀ i < n, ¬InRegions [blk] (b + BitVec.ofNat 64 i) := fun rr b n hb i hi hx => by
    have hb' : ((cutG iA regsA wA bl retA buf labs).regions g)[rr]? = some (b, n) := hb
    obtain ⟨hnm, hnK⟩ := hRc (.inr (.inr (.inl hx)))
    by_cases hrb : rr ∈ (cutG iA regsA wA bl retA buf labs).born
    · obtain ⟨x, hx', hxa⟩ := cutG_born (L := K) (fun h => by simp [K, r, GRecs.rb, hbuf, h])
        (fun x hx => List.mem_append_left _ hx) rr hrb b n hb' i hi
      exact hnK ⟨x, hx', hxa⟩
    · have hlt := regions_lt (B := (cutG iA regsA wA bl retA buf labs).toCut) hb'
      have := List.all_eq_true.mp hbn rr (List.mem_range.mpr hlt)
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at this
      rcases this with (h | h) | h
      · exact absurd h hrb
      · exact hnm (reg_mine hpre hS hA hA0 h hb i hi)
      · exact hnm (labG_mine hpre hA hAl cutG_take10 h hb' i hi)
  -- the callee's stack is the function's
  have hstk : ∀ a, scratchRet st1.data Sr a → scratchRet m0 S a := fun a h => by
    obtain ⟨hS0, hS1⟩ := stack_facts hpre
    have e0 : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
    have e1 : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := rsp_sub hS0
    have e2 : (rspOf st1.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 2064 - Sr := by
      rw [hrsp1, rsp_sub (by omega), e0]
    unfold scratchRet at h ⊢
    have h' := (inRange_iff (by omega)).mp h
    exact (inRange_iff (by omega)).mpr (by omega)
  refine Eventually.mono (At2.call hA hm hpc (hfree σ nf)
    ⟨freePre_live (rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp1 hk0 hrt)
        (by show (reg st1.data .rdi, nf) ∈ _; rw [hrdi1]; exact hlive1)
        (fun i hi h => NewBlk.not_stack hpre hB1 hi (hstk _ (by
          have h' : scratchRet st1.data Sr (reg st1.data .rdi + BitVec.ofNat 64 i) := h
          rwa [hrdi1] at h'))), hdf⟩ rfl
    (σ := []) (res := []) (resM := []) (p := (cutG iA regsA wA bl retA buf labs).rs.length) (lim := lim)
    (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone ∨ InRegions [blk] a)
    hok ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ', hcase⟩, hdf2⟩
  have hhk : HoleKept st1.data st2.data := hcase.2
  obtain ⟨h0, -⟩ | ⟨-, hpost0, hl'⟩ := hcase
  · exact absurd (hrdi1.symm.trans h0) hnz
  have hGe : InRange (reg st1.data .rdi) nf = InRegions [blk] := funext fun a => propext ⟨hG a, fun ⟨x, hx, h⟩ => by
    rw [List.mem_singleton] at hx
    subst hx
    rw [hrdi1]
    exact h⟩
  have hpost : RtPostFree rt Sr σ σ' (InRegions [blk]) st1.data st2.data := hGe ▸ hpost0
  obtain ⟨hce, hfr, hal', hbd, hcov⟩ := g_after (k := k) hpre hSr hA0 hB0 cutG_take10 (len10 cutG_take10)
    (by rw [hBr, List.take_length]) hAl hBal hBb hbn hA hk1 hrsp1 hrt hpost (L := blksAt bl g ++ r.rb g)
    (fun x hx => hlK x (by simp only [K, List.mem_append] at hx ⊢; tauto))
    (fun x hx => hnbK x (by simp only [K, List.mem_append] at hx ⊢; tauto))
    (cutG_born (fun h => by simp [GRecs.rb, r, hbuf, h]) fun x hx => List.mem_append_left _ hx)
    (X := InRegions [blk]) (fun a h => (newBlk_byte (S := S) hnbK (by
      obtain ⟨x, hx, hxa⟩ := h
      exact ⟨x, List.mem_append_left _ hx, hxa⟩)).1) hXr (clim := []) (fun a h => .inr h) hcv rfl rfl
  have hframe := hpost.2.2.2.1
  obtain ⟨hrt2, hnb2⟩ := post_split_rt hpost hhk hk0 hrt hnbK hFK
  have hlive2 : σ'.live.Perm (K ++ σ0.live) := by
    rw [hl', hrdi1]
    simpa using hpermK.erase blk
  have hag : Agree st1.data.dmem st2.data.dmem (s.blocks r) := fun p ⟨x, hx, hxa⟩ => hframe p fun h =>
    (hRc h).2 ⟨x, by simp [K, hx], hxa⟩
  refine ⟨hce, (fun c hc => by cases hc), hfr, hal', hbd, hcov, ⟨⟨hdf2, hP, σ', s, hrt2, hlive2,
    fun x hx => hnb2 x hx, hat.move hag fun q hq i hi => hframe _ fun h => ?_⟩, fun x hx => hpad x
      (List.mem_cons_of_mem _ hx)⟩, hA.p.2⟩
  have hm' : Mine σ0 S m0 (off (fr0 m0) q.1 + BitVec.ofNat 64 i) := by
    rw [off, addr_add]
    exact frame_mine hpre hS (by have := hrec2 q hq; omega)
  exact (hRc h).1 hm'

/-- **`f_recL`, the leaf's node length a word the cut knows** (`hasLen`): its leaf built before a call. -/
theorem f_recK (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {c iA retA n : Nat} {buf : Bool} {labs : List (Label × Nat × Nat)} {regsA : List (Reg64 × Sym)} {wA : List Write}
    {bl0 : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState}
    (hw : run code jt cs iA (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs).S =
      some [⟨cnd, Sy, .at B.i⟩])
    (hA0 : Std0 (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs) = true) (hB0 : Std0 B = true)
    {p : Nat} (hp10 : 10 ≤ p)
    (hBr : B.rs = (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs).rs.take p)
    (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    {lim : List (Nat × Nat × Nat)} (hl : limG (bl0 ++ [(48, 8 * n), (49, 544)]) lim labs.length = true)
    (hok : edgeOk2 [] (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs) B p Sy lim = true)
    (hwi : writesWithin Sy lim = true)
    (hcv : ((cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs).dirty ++ lim).all
      (coveredP [] [] (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs) B p) = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)}
    (hun : (({ r0 with fs := fs } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {rk rl : Nat}
    (h10 : ∀ g,
      ((cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs).regions g)[rk]? = some (g 48, 8 * n))
    (h11 : ∀ g, ((cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs).regions g)[rl]? = some (g 49, 544))
    {o : Nat} (ho : o + 24 ≤ 2072) {ks : List Sym} (hks : ks.length = n) (hn0 : n ≠ 0) (hn : n < 2 ^ 63)
    (hinl : (formW o rl ++ (leafW rl rk n).take 7 ++ keyW rk ks).all
      (hasWord (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs) Sy) = true)
    (hlen : hasLen (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs) Sy rl = true) {ns : List Nat}
        {f : FormRs} (hf : FormRs.term ns (eNew 1 0 0) = f)
    {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs)
      (FS rt σ0 m0 r0 fs (bl0 ++ [(48, 8 * n), (49, 544)]) Q c) g st)
    (hkv : GP r0.buf r0.cl c g → Q g →
      (ks.map fun s =>
        (s.eval ((cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs).envAt k g st.data)).toNat) = ns)
    (hbuf : r0.buf = buf := by rfl)
    (hAl : LabsOk (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 B
      (FS rt σ0 m0 r0 (fs ++ [(o, f)]) bl0 (fun _ => True) c) g' st') st := by
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt (bl0 ++ [(48, 8 * n), (49, 544)]) g))
    hA.p.1
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hwi (fun h => cutG_lim hA1 hl h) hun hrec2
  have hb0 := frame_region (d := st.data) hA hA0
  obtain ⟨h48, h48a⟩ := hA.p.1.2 (g 48, 8 * n) (by simp [blksAt])
  have hform := inline_formK hA hm hb0 ho (h10 g) (h11 g) hn h48 h48a hks hinl hlen
  rw [hkv hA.p.1.1.2.1 hA.p.2, hf] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨n, g 48⟩, ns, eNew 1 0 0)] [])) = [(g 49, 544), (g 48, 8 * n)] :=
    Term.leaf_blocks _ _ hn0 _
  have hF2 : GFacts rt σ0 m0 c { r0 with fs := fs ++ [(o, f)] } (blksAt bl0 g) g st1.data := GFacts.addForm hF (by
    rw [hfb, show blksAt (bl0 ++ [(48, 8 * n), (49, 544)]) g = blksAt bl0 g ++ [(g 48, 8 * n), (g 49, 544)] from
      List.map_append ..]
    exact List.perm_append_comm.trans ((List.Perm.swap _ _ []).append_right _))
    (by rw [off]; exact hform) fun _ => height_has hA hm hb0 ho (List.all_eq_true.mp hinl _ (by simp [formW]))
  exact g_drop (B := B) (p := p) hpre hS hA0 hB0 cutG_take10 hp10 hBr hAl hBal hBb hA hA.p.1
    (cutG_born (fun h => by simp [GRecs.rb, hbuf, h]) fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    ⟨hF2, trivial⟩

/-- **An edge that moves forms**, from a cut `A` of B to G to `B`, which keeps `A`'s first `p` regions: the forms
`fs` at the offsets `ρ` gives them. -/
theorem f_moveL (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {c iA retA : Nat} {buf : Bool} {labs : List (Label × Nat × Nat)} {regsA : List (Reg64 × Sym)} {wA : List Write}
    {bl : List (Nat × Nat)} {B : Cut2} {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState}
    (hw : run code jt cs iA (cutG iA regsA wA bl retA buf labs).S = some [⟨cnd, Sy, .at B.i⟩])
    (hA0 : Std0 (cutG iA regsA wA bl retA buf labs) = true) (hB0 : Std0 B = true) {p : Nat} (hp10 : 10 ≤ p)
    (hBr : B.rs = (cutG iA regsA wA bl retA buf labs).rs.take p) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) {lim : List (Nat × Nat × Nat)} (hl : limG bl lim labs.length = true)
    (hok : edgeOk2 [] (cutG iA regsA wA bl retA buf labs) B p Sy lim = true) (hwi : writesWithin Sy lim = true)
    (hcv : ((cutG iA regsA wA bl retA buf labs).dirty ++ lim).all
      (coveredP [] [] (cutG iA regsA wA bl retA buf labs) B p) = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)} (ρ : Nat → Nat)
    (hun : (({ r0 with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r0 with fs := [] } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hmv : ((fs.map Prod.fst).all fun o => movedOk2 (cutG iA regsA wA bl retA buf labs) Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 2064 ∧ ρ q.1 + 24 ≤ 2064) (hz : ∀ q ∈ fs, ρ q.1 ∈ r0.hz → q.1 ∈ r0.hz)
    {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA bl retA buf labs) (FS rt σ0 m0 r0 fs bl Q c) g st)
    (hbuf : r0.buf = buf := by rfl) (hAl : LabsOk (cutG iA regsA wA bl retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 B
      (FS rt σ0 m0 r0 (fs.map (fun q => (ρ q.1, q.2))) bl Q c) g' st') st := by
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt bl g)) hA.p.1
  have hF := GFacts.leafMv hpre hS hA1 hA0 hm hwi (fun h => cutG_lim hA1 hl h) hun hrec2 ρ hmv hfr hz
  exact g_drop (B := B) (p := p) hpre hS hA0 hB0 cutG_take10 hp10 hBr hAl hBal hBb hA hA.p.1
    (cutG_born (fun h => by simp [GRecs.rb, hbuf, h]) fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    ⟨hF, hA.p.2⟩

/-- **`f_memL`, the values' height words any expressions** at most `1`. -/
theorem f_memS (hp : Placed code k) (hmem : MemorySpec rt Sr) (hSr : memoryStack Sr 1 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {g : Nat → BitVec 64} {st : MachineState}
    (hw : run code jt cs iA (cutB iA regsA wA [] retA).S = some [⟨cnd, Sy, .call memoryLabel B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutB iA regsA wA [] retA) = true) (hB0 : Std0 B = true)
    (hdg : DirtyG (cutB iA regsA wA [] retA) = true) (hlg : LimG (cutB iA regsA wA [] retA) [(0, 0, 2064)] = true)
    (hbn : BornG (cutB iA regsA wA [] retA) = true) (hAl : LabsOk (cutB iA regsA wA [] retA) = true)
    (hBr : B.rs = (cutB iA regsA wA [] retA).rs.take 50) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    {r0 : GRecs} (h6 : ∀ g, ((cutB iA regsA wA [] retA).regions g)[6]? = some (g 22, rbSize r0.buf))
    {f : FlushesRs} (hfl0 : r0.fl = some f) {vs : Vector FormRs 3} {fA : FormRs} {ov oa cnt : Nat}
    (hza : oa ∈ r0.hz)
    (hwr : ∀ w ∈ [(r0.fo, 48), (oa, 24), (ov, 72)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(r0.fo, 48), (oa, 24), (ov, 72)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hok : callOk2 [] [] [] (cutB iA regsA wA [] retA) B 50 Sy [(0, 0, 2064)]
      ([(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : ((cutB iA regsA wA [] retA).dirty ++ [(0, 0, 2064)] ++ [(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (cutB iA regsA wA [] retA) B 50) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 r0.fo))
    (hrsi : Sy.reg .rsi = some (.ptr 0 oa)) (hrcx : Sy.reg .rcx = some (.ptr 0 ov))
    {sdx : Sym} (hrdx : Sy.reg .rdx = some sdx)
    (hcnt : (sdx.eval ((cutB iA regsA wA [] retA).envAt k g st.data)).toNat = cnt)
    {s1 s2 : Sym} (hv1 : hasWord (cutB iA regsA wA [] retA) Sy ⟨0, ov + 8, 8, s1⟩ = true)
    (hv2 : hasWord (cutB iA regsA wA [] retA) Sy ⟨0, ov + 32, 8, s2⟩ = true)
    (hv3 : hasWord (cutB iA regsA wA [] retA) Sy ⟨0, ov + 56, 8, .lit 0⟩ = true)
    (hun : (({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : ∀ q ∈ ({ r0 with fl := none, fs := memVals ov vs } : GRecs).recs,
      ∀ w ∈ [(r0.fo, 48), (oa, 24)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hrec3 : ∀ q ∈ ({ r0 with fl := none, fs := memVals ov vs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {Q : (Nat → BitVec 64) → Prop}
    (hQ : Q g → (s1.eval ((cutB iA regsA wA [] retA).envAt k g st.data)).toNat ≤ 1 ∧
      (s2.eval ((cutB iA regsA wA [] retA).envAt k g st.data)).toNat ≤ 1)
    (hA : AtT k S σ0 m0 (cutB iA regsA wA [] retA) (FS rt σ0 m0 r0 (memVals ov vs ++ [(oa, fA)]) [] Q c) g st)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + c)) →
      gC [] [] [] ((cutB iA regsA wA [] retA).envAt k g st.data) d2 j = g j) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 c { r0 with fl := some (f.memory fA cnt vs), fs := memVals ov vs } []) g' st') st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := memVals ov vs ++ [(oa, fA)] } (blksAt [] g)) hA.p.1
  have hb0 := frame_region (d := st.data) hA hA0
  have hwi := callOk2_within hok
  have hrod := rod_leaf hpre hS hA hA0 hdg hm hwi hlg
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hwi (fun h => .inl h) hun hrec2
  -- the address's height, `0`
  have hHa : HeightsAt st1.data.dmem (off (fr0 m0) oa) 1 1 := by
    obtain ⟨⟨-, -, σ, s, -, -, -, hat⟩, -⟩ := hF
    obtain ⟨-, -, -, hl, h5⟩ := hat
    have H0 : HeightsAt st1.data.dmem (off (fr0 m0) oa) 1 0 :=
      (h5 3 (by simp [memVals]) (by rw [hl]; simp [memVals])).2 hza
    intro i hi
    obtain ⟨h, hu, hle⟩ := H0 i hi
    exact ⟨h, hu, by omega⟩
  -- the values' heights: the limbs' at most `1`, the constant's `0`
  obtain ⟨hq1, hq2⟩ := hQ hA.p.2
  have hu : ∀ {w : Write}, hasWord (cutB iA regsA wA [] retA) Sy w = true → w.r = 0 → w.off + 8 ≤ 2072 →
      UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 w.off)
        (w.v.eval ((cutB iA regsA wA [] retA).envAt k g st.data)).toNat := fun hw hr ho => by
    have := usize_has hA hm hw (by rw [hr]; exact hb0) ho
    exact this
  have hov : ov + 72 ≤ 2064 := (hwr (ov, 72) (by simp)).2.1
  have hHv : HeightsAt st1.data.dmem (off (fr0 m0) ov) 3 1 := by
    have e : ∀ x : Nat, off (off (fr0 m0) ov) x = fr0 m0 + BitVec.ofNat 64 (ov + x) := fun x => addr_add _ _ _
    intro i hi
    show ∃ h, UsizeAt st1.data.dmem (off (off (fr0 m0) ov) (24 * i + 8)) h ∧ h ≤ 1
    rw [e]
    have u1 := hu hv1 rfl (by simp only; omega)
    have u2 := hu hv2 rfl (by simp only; omega)
    have u3 := hu hv3 rfl (by simp only; omega)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact ⟨_, u1, hq1⟩
    · exact ⟨_, u2, hq2⟩
    · exact ⟨_, u3, show (BitVec.ofNat 64 0).toNat ≤ 1 by decide⟩
  have hrdx' : (reg st1.data .rdx).toNat = cnt :=
      by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]; exact hcnt
  exact g_memoryL (r0 := r0) (vs := vs) (ov := ov) (oa := oa) (p := 50) hmem hSr hpre hA0 hB0 cutG_take10
    (by decide) hBr hAl hBal hBb hbn (fun j hj => by
      have h : (cutB iA regsA wA [] retA).born =
          6 :: ([] : List (Nat × Nat)).zipIdx.map fun (_, j) => 10 + labsB.length + j := cutG_born_eq
      simpa [h] using hj) h6 hfl0 hA hm hpc hF
    hrod hwr hwp hok hcv hrsp hrdi hrsi hrcx hrdx' hHa hHv hrec hrec3 hg

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
