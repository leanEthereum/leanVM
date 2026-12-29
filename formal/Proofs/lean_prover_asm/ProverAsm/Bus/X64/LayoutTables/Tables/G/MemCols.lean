module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Bytecode
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W6

/-!
# `tables`' phase G: the three `memory_cols`

From `gBC`, each `memory_cols(prod(fp, o, 0), cnt, &[v])` builds its address inline (`prod(fp, o, 0)`, the key's
buffer and the leaf from `malloc`) and makes it a record at the frame's 408, then calls `memory_cols`
(`g_memCols`): `g_callG`, the call taking JUMP's `Flushes`' buffers and the address's tree, the rows already pushed
kept. After the third, at `gMC3`, JUMP's `Flushes` holds its first five rows.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- JUMP's `Flushes` after each `memory_cols`. -/
abbrev flM1 : FlushesRs := flB.memoryCols (prod 1 2 0) 8 [5]
abbrev flM2 : FlushesRs := flM1.memoryCols (prod 1 3 0) 9 [6]
abbrev flM3 : FlushesRs := flM2.memoryCols (prod 1 4 0) 10 [7]

/-- G's records before each `memory_cols`, the address at the frame's 408, and after it. -/
abbrev rD8 : GRecs := { rBC with fs := [(408, prod 1 2 0)] }
abbrev rMC1 : GRecs := { named := true, fl := some flM1 }
abbrev rD9 : GRecs := { rMC1 with fs := [(408, prod 1 3 0)] }
abbrev rMC2 : GRecs := { named := true, fl := some flM2 }
abbrev rD10 : GRecs := { rMC2 with fs := [(408, prod 1 4 0)] }
abbrev rMC3 : GRecs := { named := true, fl := some flM3 }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

omit [Host] in
/-- One word, a slice of one. -/
theorem natsAt_one {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : NatsAt d a [v] := fun i hi => by
  obtain rfl : i = 0 := by simpa using hi
  simpa [off] using h

/-- **`memory_cols(address, cnt, columns)`**, from a cut `A` of G (no blocks besides the result's buffer) to `B`: the
records `r0` (the `Flushes` `f` at the frame's `r0.fo`, no vector), the forms `fs0`, then the address `fA` at the
frame's `oa` (height `0`), the columns `cs` at the frame's `oc`: `f` with the row `memory_cols` appends, the address
freed (`g_rows`). -/
theorem g_memCols (hmc : MemoryColsSpec rt Sr) (hSr : memoryColsStack Sr 0 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true)
    {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) (hBr : B.rs = A.rs.take 10) (hAl : LabsOk A = true)
    (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true) (hborn : ∀ j ∈ A.born, j = 6)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r0 : GRecs}
    (h6 : ∀ g, (A.regions g)[6]? = some (g 22, rbSize r0.buf)) {f : FlushesRs} (hfl0 : r0.fl = some f)
    {fs0 : List (Nat × FormRs)}
    {fA : FormRs} {oa oc cnt : Nat} {cs : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call memoryColsLabel B.i))
    (hF : GFacts rt σ0 m0 n { r0 with fs := fs0 ++ [(oa, fA)] } [] g st1.data)
    (hrod : ∀ a, Rod σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a)
    (hw : ∀ w ∈ [(r0.fo, 48), (oa, 24), (oc, 8 * cs.length)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(r0.fo, 48), (oa, 24), (oc, 8 * cs.length)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B 10 Sy lim
      ([(r0.fo, 48), (oa, 24), (oc, 8 * cs.length)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ [(r0.fo, 48), (oa, 24), (oc, 8 * cs.length)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) A B 10) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 r0.fo))
    (hrsi : Sy.reg .rsi = some (.ptr 0 oa)) (hrcx : Sy.reg .rcx = some (.ptr 0 oc))
    (hrdx : (reg st1.data .rdx).toNat = cnt) (hr8 : (reg st1.data .r8).toNat = cs.length)
    (hv : NatsAt st1.data.dmem (off (fr0 m0) oc) cs) (hH : UsizeAt st1.data.dmem (off (fr0 m0) (oa + 8)) 0)
    (hrec : ∀ q ∈ ({ r0 with fl := none, fs := fs0 } : GRecs).recs,
      ∀ w ∈ [(r0.fo, 48), (oa, 24), (oc, 8 * cs.length)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fl := none, fs := fs0 } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC [] [] [] (A.envAt k g st.data) d2 j = g j := by exact fun _ _ _ => rfl)
    (hlen : 0 < cs.length ∧ cs.length ≤ 3 := by decide +kernel) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 n { r0 with fl := some (f.memoryCols fA cnt cs), fs := fs0 } []) g' st2) st1 := by
  have hb0 := frame_region (d := st.data) hA hA0
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 o := fun r o hr => by
    rw [show reg st1.data r = _ from hm.regs r _ hr]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrdi1 := hreg .rdi _ hrdi
  have hrsi1 := hreg .rsi oa hrsi
  have hrcx1 := hreg .rcx oc hrcx
  -- the records' shape: the address last
  have hsplit : ∀ s, GAt { r0 with fs := fs0 ++ [(oa, fA)] } st1.data.dmem (fr0 m0) s →
      GAt { r0 with fs := fs0 } st1.data.dmem (fr0 m0) { s with forms := s.forms.take fs0.length } ∧
        FormAt st1.data.dmem (off (fr0 m0) oa) fA ((s.forms.drop fs0.length).headD none) ∧
        s.blocks { r0 with fs := fs0 ++ [(oa, fA)] } = GShape.blocks { r0 with fs := fs0 }
          { s with forms := s.forms.take fs0.length } ++ formBlocks ((s.forms.drop fs0.length).headD none) :=
    fun s hat => by
      obtain ⟨hat0, hl, hts, hbs⟩ := GAt.split (rk := { r0 with fs := fs0 }) hat
      obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hl
      have := hts 0 (by simp) (by simp [ht])
      simp only [ht] at this hbs ⊢
      exact ⟨hat0, this, by simpa using hbs⟩
  have hkeep : ∀ s, GAt { r0 with fs := fs0 } st1.data.dmem (fr0 m0) s →
      GAt { r0 with fl := none, fs := fs0 } st1.data.dmem (fr0 m0) s := fun s h =>
    ⟨h.1, h.2.1, fun _ h => by simp at h, h.2.2.2⟩
  refine g_rows (S' := memoryColsStack Sr 0) (l := memoryColsLabel)
    (Pc := fun σ s => MemoryColsPre rt (memoryColsStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length fA ((s.forms.drop fs0.length).headD none) cs)
    (Qc := fun σ s => MemoryColsPost rt (memoryColsStack Sr 0) σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length fA ((s.forms.drop fs0.length).headD none) cs)
    (r := { r0 with fs := fs0 ++ [(oa, fA)] })
    (rk := { r0 with fl := none, fs := fs0 }) (push := (rowOf (({} : FlushesRs).memoryCols fA cnt cs)).1)
    (pull := (rowOf (({} : FlushesRs).memoryCols fA cnt cs)).2)
    (X := fun s => formBlocks ((s.forms.drop fs0.length).headD none))
    (sk := fun s => { s with forms := s.forms.take fs0.length }) (ws := [(oa, 24), (oc, 8 * cs.length)])
    (fun σ s => hmc _ 0 σ _ _ _ _ _ _ _ le_rfl) hSr hpre hA0 hB0 hAr hBr hAl hBal hBb hbn
    hfl0 rfl rfl rfl rfl hA hm hpc
    hF (fun s hat => ?_) (fun s hat j hj b sz hb i hi => ?_) (fun w hw' => (hw w hw').2.1) hok hcv hrsp hrec hrec2
    hg (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) (fun σ s d2 hq => ?_)
  · -- the records the call keeps
    obtain ⟨hat0, -, hbs⟩ := hsplit s hat
    refine ⟨hkeep _ hat0, ?_⟩
    rw [hbs]
    refine List.perm_iff_count.mpr fun a => ?_
    simp [GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hfl0, List.count_append]
    omega
  · -- the born region: the result's buffer
    obtain rfl := hborn j hj
    rw [h6, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact GRecs.rb_born hi
  · -- `memory_cols`' precondition
    obtain ⟨hat0, hfA, hbs⟩ := hsplit s hat
    obtain ⟨hfl, hcap⟩ := hat.2.2.1 f hfl0
    let tA := (s.forms.drop fs0.length).headD none
    let bl := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ formBlocks tA
    let rest := r0.rb g ++ (rowsBlocks s.fl ++
      GShape.blocks { r0 with fl := none, fs := fs0 } { s with forms := s.forms.take fs0.length })
    have hL : ([] ++ (r0.rb g ++ s.blocks { r0 with fs := fs0 ++ [(oa, fA)] })).Perm (bl ++ rest) := by
      rw [List.nil_append, hbs]
      refine List.perm_iff_count.mpr fun a => ?_
      simp [bl, rest, tA, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hfl0, List.count_append]
      omega
    have hsub : ∀ x ∈ bl, x ∈ [] ++ (r0.rb g ++ s.blocks { r0 with fs := fs0 ++ [(oa, fA)] }) :=
      fun x hx => hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    obtain ⟨hE, hSelf, hArgs, hCon⟩ := flushesArgs_of hpre hSr hrt hrsp1 hk0 hdf hrod
      (ws := [(r0.fo, 48), (oa, 24), (oc, 8 * cs.length)]) hw hwp hfl hcap (bl := formBlocks tA)
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      (fun x hx => formBlocks_pos hx) hbp
    show MemoryColsPre rt (memoryColsStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf f.push.length f.pull.length fA tA
      cs st1.data
    unfold MemoryColsPre
    rw [hrdi1, hrsi1, hrcx1]
    refine ⟨hE, hSelf, hfA, fun i hi => ⟨0, ?_, le_refl _⟩, hv, hr8, hlen.1, hlen.2, hArgs,
      hCon.sub fun r hr => List.mem_append_left _ hr⟩
    obtain rfl : i = 0 := by omega
    rw [Term.off_add]
    exact hH
  · -- `memory_cols`' postcondition, its row
    simp only [MemoryColsPost, hrdx, hrdi1] at hq
    exact hq

/-! ## `memory_cols(prod(fp, o_c, 0), …)` -/

/-- **`malloc(16)`**, from `gBC` to `gM18`: `prod(fp, o_c, 0)`'s key's buffer null or a new block. -/
theorem gBC_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gBC (GFacts rt σ0 m0 14 rBC []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM18 (GMal rt σ0 m0 14 rBC [] 48 16) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGBC ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gBC_regs
  have hA0 : Std0 gBC = true := by decide
  have hun : (rBC.recs.all fun q => untouched wGBC.S0 0 q.1 q.2) = true := gBC_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gBC_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM18) (padF := fun g => []) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gBC_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM18` to `gB18`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem gM18_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM18 (GMal rt σ0 m0 14 rBC [] 48 16) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB18 (GFacts rt σ0 m0 14 rBC [(g' 48, 16)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM18 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM18) (B := gB18) (n := 14) (r := rBC) (pad := []) (j := 48) (sz := 16) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rBC [] 48 16 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM18_edge gM18_within
  rw [show gOf [] (gM18.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`malloc(544)`**, from `gB18` to `gM19`: the key `[fp, o_c]` in region 10 (ghosts 50, 51),
the leaf null or a new block. -/
theorem gB18_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gB18 (GFacts rt σ0 m0 14 rBC [(g 48, 16)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM19
        (fun g d => GMal rt σ0 m0 14 rBC [(g 48, 16)] 49 544 g d ∧ Key2 1 2 g) g' st') st := by
  have hS : 2064 ≤ S := by omega
  have h32 : g 32 = 1 := hA.p.1.2.1.2 1 (by omega)
  have h33 : g 33 = 2 := hA.p.1.2.1.2 2 (by omega)
  have hk : ∀ d2, Key2 1 2 (gC [(50, minV 33 32), (51, maxV' 33 32)] [(.rax, 49)] [] (gB18.envAt k g st.data) d2) :=
    fun d2 => by
      have e32 : (gB18.envAt k g st.data).vars 32 = 1 := h32
      have e33 : (gB18.envAt k g st.data).vars 33 = 2 := h33
      refine ⟨?_, ?_⟩
      · show (minV 33 32).eval (gB18.envAt k g st.data) = 1
        simp only [minV, Sym.eval, SBool.eval, e32, e33]
        decide
      · show (maxV' 33 32).eval (gB18.envAt k g st.data) = 2
        simp only [maxV', Sym.eval, SBool.eval, e32, e33]
        decide
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB18 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB18_regs
  have hA0 : Std0 gB18 = true := by decide
  have hun : (rBC.recs.all fun q => untouched wGB18.S0 0 q.1 q.2) = true := gB18_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB18_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM19) (padF := fun g => [(g 48, 16)]) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB18_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := Key2 1 2) hk) fun _ h => h

/-- **The block**, from `gM19` to `gB19`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM19_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM19
      (fun g d => GMal rt σ0 m0 14 rBC [(g 48, 16)] 49 544 g d ∧ Key2 1 2 g) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB19
        (fun g d => GFacts rt σ0 m0 14 rBC [(g 48, 16), (g 49, 544)] g d ∧ Key2 1 2 g) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM19 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM19) (B := gB19) (n := 14) (r := rBC) (pad := [(g 48, 16)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rBC [(g 48, 16)] 49 544 g' d ∧ Key2 1 2 g') hA.p) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM19_edge gM19_within
  rw [show gOf [] (gM19.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p

/-- **`prod(fp, o_c, 0)` a record**, from `gB19` to `gD8`: the leaf writes the form at the frame's 408, and the edge
drops regions 10 and 11. -/
theorem gB19_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gB19 (fun g d => GFacts rt σ0 m0 14 rBC [(g 48, 16), (g 49, 544)] g d ∧ Key2 1 2 g) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gD8 (GFacts rt σ0 m0 14 rD8 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB19 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB19 = true := by decide
  have hA1 := hA.reP hA.p.1
  have hun : (rBC.recs.all fun q => untouched wGB19.S0 0 q.1 q.2) = true := gB19_writes
  have hF := GFacts.leaf hpre hS hA1 hA0 hm gB19_within (fun h => cutG_lim hA1 (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (gB19.regions g)[10]? = some (g 48, 16) := rfl
  have h11 : (gB19.regions g)[11]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.1.2 (g 48, 16) (by simp)
  have hform := inline_form hA hm hb0 (o := 408) (by omega) (rk := 10) (rl := 11) (n := 2) h10 h11 (by decide)
    h48 h48a (ks := [.var 50, .var 51]) rfl gB19_inline gB19_len
  have hks : ([Sym.var 50, .var 51].map fun s => (s.eval (gB19.envAt k g st.data)).toNat) = [1, 2] := by
    show [(g 50).toNat, (g 51).toNat] = [1, 2]
    rw [hA.p.2.1, hA.p.2.2]
    rfl
  rw [hks, prod_term (a := 1) (b := 2) (by decide), show prod 2 1 0 = prod 1 2 0 from rfl] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨2, g 48⟩, [1, 2], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 2)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 14 rD8 [] g st1.data := GFacts.addForm hF (by
    rw [hfb, List.append_nil]
    exact List.Perm.swap _ _ []) (by rw [off]; exact hform)
  exact g_drop (B := gD8) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl hA hA.p.1
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB19_edge gB19_cov hF2

/-- **`memory_cols(prod(fp, o_c, 0), …)`**, from `gD8` to `gMC1`. -/
theorem gD8_step (hp : Placed code k) (hmc : MemoryColsSpec rt Sr) (hSr : memoryColsStack Sr 0 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gD8 (GFacts rt σ0 m0 14 rD8 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gMC1
      (GFacts rt σ0 m0 14 rMC1 []) g' st') st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD8 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ := gD8_regs
  have hA0 : Std0 gD8 = true := by decide
  have hw := callOk2_within gD8_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rD8.recs.all fun q => untouched wGD8.S0 0 q.1 q.2) = true := gD8_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have hv : UsizeAt st1.data.dmem (off (fr0 m0) 200) 5 := by
    have := usize_leaf hm hb0 (by omega) (wrote_spec hr7)
    rwa [show (Sym.var 36).eval (gD8.envAt k g st.data) = 5 from hA.p.1.2.1.2 5 (by omega)] at this
  have hH : UsizeAt st1.data.dmem (off (fr0 m0) 416) 0 := usize_has hA hm gD8_ht hb0 (by show 416 + 8 ≤ 2072; omega)
  have hrdx : (reg st1.data .rdx).toNat = 8 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 40).toNat = 8
    rw [show g 40 = 8 from hA.p.1.2.1.2 9 (by omega)]
    rfl
  have hr8 : (reg st1.data .r8).toNat = 1 := by
    rw [show reg st1.data .r8 = _ from hm.regs .r8 _ hr6]
    rfl
  exact g_memCols (fs0 := []) (r0 := rBC) (oa := 408) (oc := 200) (cs := [5]) hmc hSr hpre hA0
    (by decide) rfl rfl rfl rfl rfl (by decide) (by decide) (fun _ => rfl) rfl hA hm hpc hF hrod (by decide)
    (by decide) gD8_call (by decide) hr1 hr2 hr3 hr5 hrdx hr8 (natsAt_one hv) hH
    (by decide) (by decide)

/-! ## `memory_cols(prod(fp, o_d, 0), …)` -/

/-- **`malloc(16)`**, from `gMC1` to `gM20`: `prod(fp, o_d, 0)`'s key's buffer null or a new block. -/
theorem gMC1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gMC1 (GFacts rt σ0 m0 14 rMC1 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM20 (GMal rt σ0 m0 14 rMC1 [] 48 16) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGMC1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gMC1_regs
  have hA0 : Std0 gMC1 = true := by decide
  have hun : (rMC1.recs.all fun q => untouched wGMC1.S0 0 q.1 q.2) = true := gMC1_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gMC1_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM20) (padF := fun g => []) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gMC1_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM20` to `gB20`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem gM20_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM20 (GMal rt σ0 m0 14 rMC1 [] 48 16) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB20 (GFacts rt σ0 m0 14 rMC1 [(g' 48, 16)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM20 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM20) (B := gB20) (n := 14) (r := rMC1) (pad := []) (j := 48) (sz := 16) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rMC1 [] 48 16 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM20_edge gM20_within
  rw [show gOf [] (gM20.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`malloc(544)`**, from `gB20` to `gM21`: the key `[fp, o_d]` in region 10 (ghosts 50, 51),
the leaf null or a new block. -/
theorem gB20_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gB20 (GFacts rt σ0 m0 14 rMC1 [(g 48, 16)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM21
        (fun g d => GMal rt σ0 m0 14 rMC1 [(g 48, 16)] 49 544 g d ∧ Key2 1 3 g) g' st') st := by
  have hS : 2064 ≤ S := by omega
  have h32 : g 32 = 1 := hA.p.1.2.1.2 1 (by omega)
  have h34 : g 34 = 3 := hA.p.1.2.1.2 3 (by omega)
  have hk : ∀ d2, Key2 1 3 (gC [(50, minV 34 32), (51, maxV' 34 32)] [(.rax, 49)] [] (gB20.envAt k g st.data) d2) :=
    fun d2 => by
      have e32 : (gB20.envAt k g st.data).vars 32 = 1 := h32
      have e34 : (gB20.envAt k g st.data).vars 34 = 3 := h34
      refine ⟨?_, ?_⟩
      · show (minV 34 32).eval (gB20.envAt k g st.data) = 1
        simp only [minV, Sym.eval, SBool.eval, e32, e34]
        decide
      · show (maxV' 34 32).eval (gB20.envAt k g st.data) = 3
        simp only [maxV', Sym.eval, SBool.eval, e32, e34]
        decide
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB20 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB20_regs
  have hA0 : Std0 gB20 = true := by decide
  have hun : (rMC1.recs.all fun q => untouched wGB20.S0 0 q.1 q.2) = true := gB20_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB20_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM21) (padF := fun g => [(g 48, 16)]) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB20_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := Key2 1 3) hk) fun _ h => h

/-- **The block**, from `gM21` to `gB21`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM21_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM21
      (fun g d => GMal rt σ0 m0 14 rMC1 [(g 48, 16)] 49 544 g d ∧ Key2 1 3 g) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB21
        (fun g d => GFacts rt σ0 m0 14 rMC1 [(g 48, 16), (g 49, 544)] g d ∧ Key2 1 3 g) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM21 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM21) (B := gB21) (n := 14) (r := rMC1) (pad := [(g 48, 16)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rMC1 [(g 48, 16)] 49 544 g' d ∧ Key2 1 3 g') hA.p) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM21_edge gM21_within
  rw [show gOf [] (gM21.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p

/-- **`prod(fp, o_d, 0)` a record**, from `gB21` to `gD9`: the leaf writes the form at the frame's 408, and the edge
drops regions 10 and 11. -/
theorem gB21_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gB21 (fun g d => GFacts rt σ0 m0 14 rMC1 [(g 48, 16), (g 49, 544)] g d ∧ Key2 1 3 g) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gD9 (GFacts rt σ0 m0 14 rD9 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB21 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB21 = true := by decide
  have hA1 := hA.reP hA.p.1
  have hun : (rMC1.recs.all fun q => untouched wGB21.S0 0 q.1 q.2) = true := gB21_writes
  have hF := GFacts.leaf hpre hS hA1 hA0 hm gB21_within (fun h => cutG_lim hA1 (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (gB21.regions g)[10]? = some (g 48, 16) := rfl
  have h11 : (gB21.regions g)[11]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.1.2 (g 48, 16) (by simp)
  have hform := inline_form hA hm hb0 (o := 408) (by omega) (rk := 10) (rl := 11) (n := 2) h10 h11 (by decide)
    h48 h48a (ks := [.var 50, .var 51]) rfl gB21_inline gB21_len
  have hks : ([Sym.var 50, .var 51].map fun s => (s.eval (gB21.envAt k g st.data)).toNat) = [1, 3] := by
    show [(g 50).toNat, (g 51).toNat] = [1, 3]
    rw [hA.p.2.1, hA.p.2.2]
    rfl
  rw [hks, prod_term (a := 1) (b := 3) (by decide), show prod 3 1 0 = prod 1 3 0 from rfl] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨2, g 48⟩, [1, 3], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 2)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 14 rD9 [] g st1.data := GFacts.addForm hF (by
    rw [hfb, List.append_nil]
    exact List.Perm.swap _ _ []) (by rw [off]; exact hform)
  exact g_drop (B := gD9) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl hA hA.p.1
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB21_edge gB21_cov hF2

/-- **`memory_cols(prod(fp, o_d, 0), …)`**, from `gD9` to `gMC2`. -/
theorem gD9_step (hp : Placed code k) (hmc : MemoryColsSpec rt Sr) (hSr : memoryColsStack Sr 0 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gD9 (GFacts rt σ0 m0 14 rD9 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gMC2
      (GFacts rt σ0 m0 14 rMC2 []) g' st') st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD9 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ := gD9_regs
  have hA0 : Std0 gD9 = true := by decide
  have hw := callOk2_within gD9_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rD9.recs.all fun q => untouched wGD9.S0 0 q.1 q.2) = true := gD9_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have hv : UsizeAt st1.data.dmem (off (fr0 m0) 200) 6 := by
    have := usize_leaf hm hb0 (by omega) (wrote_spec hr7)
    rwa [show (Sym.var 37).eval (gD9.envAt k g st.data) = 6 from hA.p.1.2.1.2 6 (by omega)] at this
  have hH : UsizeAt st1.data.dmem (off (fr0 m0) 416) 0 := usize_has hA hm gD9_ht hb0 (by show 416 + 8 ≤ 2072; omega)
  have hrdx : (reg st1.data .rdx).toNat = 9 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 41).toNat = 9
    rw [show g 41 = 9 from hA.p.1.2.1.2 10 (by omega)]
    rfl
  have hr8 : (reg st1.data .r8).toNat = 1 := by
    rw [show reg st1.data .r8 = _ from hm.regs .r8 _ hr6]
    rfl
  exact g_memCols (fs0 := []) (r0 := rMC1) (oa := 408) (oc := 200) (cs := [6]) hmc hSr hpre hA0
    (by decide) rfl rfl rfl rfl rfl (by decide) (by decide) (fun _ => rfl) rfl hA hm hpc hF hrod (by decide)
    (by decide) gD9_call (by decide) hr1 hr2 hr3 hr5 hrdx hr8 (natsAt_one hv) hH
    (by decide) (by decide)

/-! ## `memory_cols(prod(fp, o_f, 0), …)` -/

/-- **`malloc(16)`**, from `gMC2` to `gM22`: `prod(fp, o_f, 0)`'s key's buffer null or a new block. -/
theorem gMC2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gMC2 (GFacts rt σ0 m0 14 rMC2 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM22 (GMal rt σ0 m0 14 rMC2 [] 48 16) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGMC2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gMC2_regs
  have hA0 : Std0 gMC2 = true := by decide
  have hun : (rMC2.recs.all fun q => untouched wGMC2.S0 0 q.1 q.2) = true := gMC2_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gMC2_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM22) (padF := fun g => []) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gMC2_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM22` to `gB22`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem gM22_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM22 (GMal rt σ0 m0 14 rMC2 [] 48 16) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB22 (GFacts rt σ0 m0 14 rMC2 [(g' 48, 16)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM22 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM22) (B := gB22) (n := 14) (r := rMC2) (pad := []) (j := 48) (sz := 16) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rMC2 [] 48 16 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM22_edge gM22_within
  rw [show gOf [] (gM22.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`malloc(544)`**, from `gB22` to `gM23`: the key `[fp, o_f]` in region 10 (ghosts 50, 51),
the leaf null or a new block. -/
theorem gB22_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gB22 (GFacts rt σ0 m0 14 rMC2 [(g 48, 16)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM23
        (fun g d => GMal rt σ0 m0 14 rMC2 [(g 48, 16)] 49 544 g d ∧ Key2 1 4 g) g' st') st := by
  have hS : 2064 ≤ S := by omega
  have h32 : g 32 = 1 := hA.p.1.2.1.2 1 (by omega)
  have h35 : g 35 = 4 := hA.p.1.2.1.2 4 (by omega)
  have hk : ∀ d2, Key2 1 4 (gC [(50, minV 35 32), (51, maxV 35 32)] [(.rax, 49)] [] (gB22.envAt k g st.data) d2) :=
    fun d2 => by
      have e32 : (gB22.envAt k g st.data).vars 32 = 1 := h32
      have e35 : (gB22.envAt k g st.data).vars 35 = 4 := h35
      refine ⟨?_, ?_⟩
      · show (minV 35 32).eval (gB22.envAt k g st.data) = 1
        simp only [minV, Sym.eval, SBool.eval, e32, e35]
        decide
      · show (maxV 35 32).eval (gB22.envAt k g st.data) = 4
        simp only [maxV, Sym.eval, SBool.eval, e32, e35]
        decide
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB22 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB22_regs
  have hA0 : Std0 gB22 = true := by decide
  have hun : (rMC2.recs.all fun q => untouched wGB22.S0 0 q.1 q.2) = true := gB22_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB22_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM23) (padF := fun g => [(g 48, 16)]) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB22_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := Key2 1 4) hk) fun _ h => h

/-- **The block**, from `gM23` to `gB23`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM23_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM23
      (fun g d => GMal rt σ0 m0 14 rMC2 [(g 48, 16)] 49 544 g d ∧ Key2 1 4 g) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB23
        (fun g d => GFacts rt σ0 m0 14 rMC2 [(g 48, 16), (g 49, 544)] g d ∧ Key2 1 4 g) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM23 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM23) (B := gB23) (n := 14) (r := rMC2) (pad := [(g 48, 16)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rMC2 [(g 48, 16)] 49 544 g' d ∧ Key2 1 4 g') hA.p) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM23_edge gM23_within
  rw [show gOf [] (gM23.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p

/-- **`prod(fp, o_f, 0)` a record**, from `gB23` to `gD10`: the leaf writes the form at the frame's 408, and the edge
drops regions 10 and 11. -/
theorem gB23_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gB23 (fun g d => GFacts rt σ0 m0 14 rMC2 [(g 48, 16), (g 49, 544)] g d ∧ Key2 1 4 g) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gD10 (GFacts rt σ0 m0 14 rD10 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB23 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB23 = true := by decide
  have hA1 := hA.reP hA.p.1
  have hun : (rMC2.recs.all fun q => untouched wGB23.S0 0 q.1 q.2) = true := gB23_writes
  have hF := GFacts.leaf hpre hS hA1 hA0 hm gB23_within (fun h => cutG_lim hA1 (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (gB23.regions g)[10]? = some (g 48, 16) := rfl
  have h11 : (gB23.regions g)[11]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.1.2 (g 48, 16) (by simp)
  have hform := inline_form hA hm hb0 (o := 408) (by omega) (rk := 10) (rl := 11) (n := 2) h10 h11 (by decide)
    h48 h48a (ks := [.var 50, .var 51]) rfl gB23_inline gB23_len
  have hks : ([Sym.var 50, .var 51].map fun s => (s.eval (gB23.envAt k g st.data)).toNat) = [1, 4] := by
    show [(g 50).toNat, (g 51).toNat] = [1, 4]
    rw [hA.p.2.1, hA.p.2.2]
    rfl
  rw [hks, prod_term (a := 1) (b := 4) (by decide), show prod 4 1 0 = prod 1 4 0 from rfl] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨2, g 48⟩, [1, 4], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 2)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 14 rD10 [] g st1.data := GFacts.addForm hF (by
    rw [hfb, List.append_nil]
    exact List.Perm.swap _ _ []) (by rw [off]; exact hform)
  exact g_drop (B := gD10) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl hA hA.p.1
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB23_edge gB23_cov hF2

/-- **`memory_cols(prod(fp, o_f, 0), …)`**, from `gD10` to `gMC3`. -/
theorem gD10_step (hp : Placed code k) (hmc : MemoryColsSpec rt Sr) (hSr : memoryColsStack Sr 0 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gD10 (GFacts rt σ0 m0 14 rD10 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gMC3
      (GFacts rt σ0 m0 14 rMC3 []) g' st') st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD10 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ := gD10_regs
  have hA0 : Std0 gD10 = true := by decide
  have hw := callOk2_within gD10_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rD10.recs.all fun q => untouched wGD10.S0 0 q.1 q.2) = true := gD10_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have hv : UsizeAt st1.data.dmem (off (fr0 m0) 200) 7 := by
    have := usize_leaf hm hb0 (by omega) (wrote_spec hr7)
    rwa [show (Sym.var 38).eval (gD10.envAt k g st.data) = 7 from hA.p.1.2.1.2 7 (by omega)] at this
  have hH : UsizeAt st1.data.dmem (off (fr0 m0) 416) 0 := usize_has hA hm gD10_ht hb0 (by show 416 + 8 ≤ 2072; omega)
  have hrdx : (reg st1.data .rdx).toNat = 10 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 42).toNat = 10
    rw [show g 42 = 10 from hA.p.1.2.1.2 11 (by omega)]
    rfl
  have hr8 : (reg st1.data .r8).toNat = 1 := by
    rw [show reg st1.data .r8 = _ from hm.regs .r8 _ hr6]
    rfl
  exact g_memCols (fs0 := []) (r0 := rMC2) (oa := 408) (oc := 200) (cs := [7]) hmc hSr hpre hA0
    (by decide) rfl rfl rfl rfl rfl (by decide) (by decide) (fun _ => rfl) rfl hA hm hpc hF hrod (by decide)
    (by decide) gD10_call (by decide) hr1 hr2 hr3 hr5 hrdx hr8 (natsAt_one hv) hH
    (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
