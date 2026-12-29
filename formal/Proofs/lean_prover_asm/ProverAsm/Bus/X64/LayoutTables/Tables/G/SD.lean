module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Col2
public import ProverAsm.Bus.X64.LayoutTables.ContractFlushes

/-!
# `tables`' phase G: `state_derived`

From `gA4`, `Flushes::state_derived(pc, fp, next pc, next fp)` takes JUMP's `Flushes` at the frame's 280 and the
two forms at the frame's 56 and 200, and pushes its row to each side (`gA4_step`, an instance of `g_stateDerived`,
which F uses too): `g_callG`, the call taking the
`Flushes`' blocks and the two forms' trees, and giving back the `Flushes`' new ones, the trees moved in.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- `state_derived`'s next `fp`: `prod(b, v_fp, 0) + prod(b, fp, 0) + col(fp, 0)`. -/
abbrev nextFp : FormRs := nextFp2.add (col 1 0)

/-- JUMP's `Flushes` after `state_derived`. -/
abbrev flS : FlushesRs := ({} : FlushesRs).stateDerived 0 1 nextPc nextFp

/-- G's records at `gS`: JUMP's columns, its `Flushes` with its first row. -/
abbrev rS : GRecs := { named := true, fl := some flS }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 d1 : MachineData}

/-- **`state_derived`'s precondition** at a callee entered at the frame's base: the `Flushes` the frame's 48 bytes
at `fo`, the two forms its 24 bytes at `oP` and `oF`, the `Flushes`' buffers and the forms' trees new, live and
pairwise apart. -/
theorem stateDerivedPre_of (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hdf : d1.df = false)
    (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a) {fo oP oF : Nat}
    (hw : ∀ w ∈ [(fo, 48), (oP, 24), (oF, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(fo, 48), (oP, 24), (oF, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg d1 .rdi = fr0 m0 + BitVec.ofNat 64 fo) (hrcx : reg d1 .rcx = fr0 m0 + BitVec.ofNat 64 oP)
    (hr8 : reg d1 .r8 = fr0 m0 + BitVec.ofNat 64 oF) {f : FlushesRs} {sh : FlushesShape}
    (hfl : FlushesAt d1.dmem (fr0 m0 + BitVec.ofNat 64 fo) f sh) (hcap : FlCap sh) {fP fF : FormRs}
    {tP tF : Option Node} (hfP : FormAt d1.dmem (fr0 m0 + BitVec.ofNat 64 oP) fP tP)
    (hfF : FormAt d1.dmem (fr0 m0 + BitVec.ofNat 64 oF) fF tF)
    (hbl : ∀ x ∈ sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ formBlocks tP ++ formBlocks tF,
      x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbp : (sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ formBlocks tP ++ formBlocks tF).Pairwise
      fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    StateDerivedPre rt Sr σ sh.push.buf sh.pull.buf f.push.length f.pull.length fP fF tP tF d1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hTs : Statement.TablesAt m0 S (stateDerivedRodata ++ flushesRodata) := fun t ht =>
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (List.mem_append_left _ ht)
  have hTo0 : ∀ t ∈ stateDerivedRodata ++ flushesRodata, ∀ i < t.2.length,
      ¬ σ0.own (off (Kraken.label! t.1).toBitVec i) := fun t ht =>
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (List.mem_append_left _ ht)
  obtain ⟨hT, hTo⟩ := tables_callee hpre hSr hrt hrsp hrod hTs hTo0
  have hc := consts_callee hpre hSr hrt hrsp hrod (ws := [(fo, 48), (oP, 24), (oF, 24)])
    fun w hw' => by have := hw w hw'; omega
  have hpos : ∀ x ∈ sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ formBlocks tP ++ formBlocks tF, 0 < x.2 :=
    fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with ((hx | hx) | hx) | hx
      exacts [Buf.block_pos (by decide) hx, Buf.block_pos (by decide) hx, formBlocks_pos hx, formBlocks_pos hx]
  have hdis := callee_disjoint hpre hSr hrsp hw hwp (fun x hx => (hbl x hx).2) hpos hbp
  have hbuf : ∀ x ∈ sh.push.buf.block 24 ++ sh.pull.buf.block 24,
      x ∈ sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ formBlocks tP ++ formBlocks tF := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ hx)
  -- each of the three areas: the frame's `l` bytes at `o`
  have harea : ∀ r ∈ frameAreas m0 [(fo, 48), (oP, 24), (oF, 24)], ∃ o, 8 ≤ o ∧ o + r.2 ≤ 2064 ∧
      r = (fr0 m0 + BitVec.ofNat 64 o, r.2) := fun r hr => by
    unfold frameAreas at hr
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2, -⟩ := hw w hw'
    exact ⟨w.1, h1, h2, rfl⟩
  obtain ⟨⟨hvP, -, -⟩, ⟨hvL, -, -⟩⟩ := hfl
  unfold StateDerivedPre
  rw [hrdi, hrcx, hr8]
  refine ⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp hk0 hrt, hdf, hvP, hvL, hcap.1, hcap.2, hfP, hfF,
    fun x hx => ⟨(hbl x hx).1, (hbl x hx).2.1, (hbl x hx).2.2.1⟩, fun r hr => ?_, fun p ⟨r, hr, hp⟩ => ?_, hdis,
    fun c hc' => ?_, fun t ht => hT t (List.mem_append_left _ ht), fun b hb t ht => ?_,
    fun t ht => hTo t (List.mem_append_left _ ht)⟩
  · obtain ⟨o, h8, ho, he⟩ := harea r hr
    rw [he]
    dsimp only
    refine ⟨fun i hi => ?_, ((frame_regions hpre hSr hrt hrsp h8 ho).1 _ (List.mem_singleton_self _)).2.2⟩
    rw [addr_add]
    exact (frame_mine hpre hS (by omega)).getRt hk0
  · obtain ⟨o, h8, ho, he⟩ := harea r hr
    rw [he] at hp
    dsimp only at hp
    rw [inRange_iff (by rw [frame_off hpre hS (by omega)]; omega), frame_off hpre hS (by omega)] at hp
    obtain ⟨h1, h2⟩ := hp
    exact (frame_byte hpre hS (by omega) (by omega)).1.not_own hrt
  · have hc0 : c ∈ [(oneLabel, eNew 1 0 0), (genLabel, eGen)] := by
      simp only [List.mem_singleton] at hc'
      simp [hc']
    obtain ⟨h1, h2, h3, h4⟩ := hc c hc0
    obtain ⟨hes, -, -, hown⟩ := hpre.2.2.2.2.2.2.1 c hc0
    refine ⟨h1, h2, fun r hr => ?_, h4⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact h3 r hr
      · exact newBlk_apart_entry (hbl r (hbuf r (List.mem_append_left _ hr))).2
          (hpos r (hbuf r (List.mem_append_left _ hr))) (l := 24) (by decide)
          (fun i hi => esAt_mapped hes i (by simpa using hi)) hown
    · exact newBlk_apart_entry (hbl r (hbuf r (List.mem_append_right _ hr))).2
        (hpos r (hbuf r (List.mem_append_right _ hr))) (l := 24) (by decide)
        (fun i hi => esAt_mapped hes i (by simpa using hi)) hown
  · obtain ⟨-, hmap, hnw, hap⟩ := hTs t (List.mem_append_left _ ht)
    have htp : 0 < t.2.length := by
      simp only [stateDerivedRodata, List.mem_singleton] at ht
      rw [ht]
      decide
    have hto := hTo0 t (List.mem_append_left _ ht)
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨o, h8, ho, he⟩ := harea b hb
        rw [he]
        exact apart_symm (apart_frame_off hpre hS ⟨hnw, hap⟩ (by omega) (by omega))
      · exact apart_symm (newBlk_apart_entry (hbl b (hbuf b (List.mem_append_left _ hb))).2
          (hpos b (hbuf b (List.mem_append_left _ hb))) htp hmap hto)
    · exact apart_symm (newBlk_apart_entry (hbl b (hbuf b (List.mem_append_right _ hb))).2
        (hpos b (hbuf b (List.mem_append_right _ hb))) htp hmap hto)


omit [Host] in
/-- A `Flushes` holding none: no rows. -/
theorem FlushesAt.rows_nil {d : DataMem} {a : BitVec 64} {sh : FlushesShape} (h : FlushesAt d a {} sh) :
    sh.push.rows = [] ∧ sh.pull.rows = [] :=
  ⟨List.eq_nil_of_length_eq_zero h.1.2.1, List.eq_nil_of_length_eq_zero h.2.2.1⟩

omit [Host] in
/-- G's blocks with an empty `Flushes` and two forms last: those of the records the call keeps (`r0`, the forms
`fs0`), then the `Flushes`' two buffers and the two forms' trees, which `state_derived` takes. -/
theorem blocks_sd {r0 : GRecs} (hfl0 : r0.fl = none) {fs0 : List (Nat × FormRs)} {s0 : GShape}
    (hP : s0.fl.push.rows = []) (hL : s0.fl.pull.rows = []) (t0 t1 : Option Node) :
    (GShape.blocks { r0 with fl := some {}, fs := fs0 } s0 ++ (formBlocks t0 ++ formBlocks t1)).Perm
      ((s0.fl.push.buf.block 24 ++ s0.fl.pull.buf.block 24 ++ (formBlocks t0 ++ formBlocks t1)) ++
        ([] ++ GShape.blocks { r0 with fs := fs0 } s0)) := by
  refine List.perm_iff_count.mpr fun a => ?_
  simp only [GShape.blocks, hfl0, FlushesShape.blocks, FormssShape.blocks, hP, hL, List.flatMap_nil,
    List.append_nil, List.nil_append, List.count_append, Option.isSome_some, Option.isSome_none, ite_true,
    Bool.false_eq_true, ite_false]
  omega

/-- **`state_derived(pc, fp, next pc, next fp)`**, from a cut `A` of G to `B`: the empty `Flushes` at the frame's
`fo` (the records `r0`, none, plus it) gets its first row, the two forms `fP` at `op` and `fF` at `of`, G's last two
records, moved into it; the other records (`r0`, the forms `fs0`) kept. -/
theorem g_stateDerived (hsd : StateDerivedSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf)
    (hAl : LabsOk A = true) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    (hbn : BornG A = true) {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r0 : GRecs}
    (hfl0 : r0.fl = none) {fs0 : List (Nat × FormRs)} {fo op of pc fp : Nat} (hfo : r0.fo = fo)
    {fP fF : FormRs}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call stateDerivedLabel B.i))
    (hF : GFacts rt σ0 m0 n { r0 with fl := some {}, fs := fs0 ++ [(op, fP), (of, fF)] } [] g st1.data)
    (hbl : ∀ s, GAt { r0 with fs := fs0 } st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz,
      (A.regions g)[j]? = some (b, sz) → ∀ i < sz,
        InRegions ([] ++ (r0.rb g ++ ([] ++ s.blocks { r0 with fs := fs0 }))) (b + BitVec.ofNat 64 i))
    (hrod : ∀ a, Rod σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a)
    (hw : ∀ w ∈ [(fo, 48), (op, 24), (of, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(fo, 48), (op, 24), (of, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {lim : List (Nat × Nat × Nat)} {p : Nat}
    (hok : callOk2 [] [] [] A B p Sy lim
      ([(fo, 48), (op, 24), (of, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ [(fo, 48), (op, 24), (of, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP [] (exOf [] []) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 fo))
    (hrcx : Sy.reg .rcx = some (.ptr 0 op)) (hr8 : Sy.reg .r8 = some (.ptr 0 of))
    (hrsi : (reg st1.data .rsi).toNat = pc) (hrdx : (reg st1.data .rdx).toNat = fp)
    (hrec : ∀ q ∈ ({ r0 with fs := fs0 } : GRecs).recs, ∀ w ∈ [(fo, 48), (op, 24), (of, 24)],
      q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs0 } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC [] [] [] (A.envAt k g st.data) d2 j = g j := by exact fun _ _ _ => rfl)
    (hp10 : 10 ≤ p := by decide) (hBr : B.rs = A.rs.take p := by rfl) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 n { r0 with fl := some (({} : FlushesRs).stateDerived pc fp fP fF), fs := fs0 } []) g' st2)
      st1 := by
  have hS : 2064 ≤ S := by omega
  have hb0 := frame_region (d := st.data) hA hA0
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 o := fun r o h => by
    rw [show reg st1.data r = _ from hm.regs r _ h]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrdi1 := hreg .rdi fo hrdi
  have hrcx1 := hreg .rcx op hrcx
  have hr81 := hreg .r8 of hr8
  -- the records' shape: an empty `Flushes`, the kept records, two forms last
  have hshape : ∀ s, GAt { r0 with fl := some {}, fs := fs0 ++ [(op, fP), (of, fF)] } st1.data.dmem (fr0 m0) s →
      ∃ s0 t0 t1, GAt { r0 with fl := some {}, fs := fs0 } st1.data.dmem (fr0 m0) s0 ∧
        FormAt st1.data.dmem (off (fr0 m0) op) fP t0 ∧ FormAt st1.data.dmem (off (fr0 m0) of) fF t1 ∧
        s0.fl.push.rows = [] ∧ s0.fl.pull.rows = [] ∧
        GShape.blocks { r0 with fl := some {}, fs := fs0 ++ [(op, fP), (of, fF)] } s =
          GShape.blocks { r0 with fl := some {}, fs := fs0 } s0 ++ (formBlocks t0 ++ formBlocks t1) ∧
        s.forms.getD fs0.length none = t0 ∧ s.forms.getD (fs0.length + 1) none = t1 ∧ s0.fl = s.fl :=
      fun s hat => by
    obtain ⟨s0, t0, t1, hat0, hf0, hf1, hst, hl0, hbs, -, hfl⟩ :=
      GAt.pop2 (rk := { r0 with fl := some {}, fs := fs0 }) hat
    obtain ⟨h1, h2⟩ := FlushesAt.rows_nil (hat0.2.2.1 {} rfl).1
    refine ⟨s0, t0, t1, hat0, hf0, hf1, h1, h2, hbs, ?_, ?_, hfl⟩ <;> rw [hst, ← hl0] <;> simp
  refine Eventually.mono (g_callG (Sr := Sr) (l := stateDerivedLabel) (B := B) (σs := []) (res := [])
    (padF := fun _ => []) (r := { r0 with fl := some {}, fs := fs0 ++ [(op, fP), (of, fF)] })
    (rk := { r0 with fs := fs0 })
    (r' := { r0 with fl := some (({} : FlushesRs).stateDerived pc fp fP fF), fs := fs0 })
    (ws := [(fo, 48), (op, 24), (of, 24)])
    (Pc := fun σ s => StateDerivedPre rt Sr σ s.fl.push.buf s.fl.pull.buf 0 0 fP fF
      (s.forms.getD fs0.length none) (s.forms.getD (fs0.length + 1) none))
    (Qc := fun σ s => StateDerivedPost rt Sr σ s.fl.push.buf s.fl.pull.buf 0 0 fP fF
      (s.forms.getD fs0.length none) (s.forms.getD (fs0.length + 1) none))
    (fun σ s => hsd σ _ _ _ _ _ _ _ _) hSr hpre hA0 hB0 hAr hp10 hBr hAl hBal hBb hbn hA
    hm hpc hF (fun w hw' => (hw w hw').2.1) hok hcv hrsp hrec hrec2 hg (fun _ => rfl)
    (fun σ s hrt hperm hnb hat hrsp hk0 hdf => ?_) (fun s hat => ?_) (Q := fun _ => True) fun _ => trivial)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- `state_derived`'s precondition
    obtain ⟨s0, t0, t1, hat0, hf0, hf1, hP, hL, hbs, e0, e1, hsf⟩ := hshape s hat
    obtain ⟨hfl, hcap⟩ := hat0.2.2.1 {} rfl
    have hfl' : FlushesAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 fo) {} s0.fl := by rw [← hfo]; exact hfl
    have hpm := blocks_sd hfl0 (fs0 := fs0) hP hL t0 t1
    rw [← hbs] at hpm
    have hmem : ∀ x ∈ s0.fl.push.buf.block 24 ++ s0.fl.pull.buf.block 24 ++ formBlocks t0 ++ formBlocks t1,
        x ∈ [] ++ (r0.rb g ++ s.blocks { r0 with fl := some {}, fs := fs0 ++ [(op, fP), (of, fF)] }) :=
      fun x hx => List.mem_append_right [] <| List.mem_append_right _
        (hpm.mem_iff.mpr (List.mem_append_left _ (by simpa only [List.append_assoc] using hx)))
    have h0 : List.Pairwise (fun b b' : BitVec 64 × Nat => Apart b.1 b.2 b'.1 b'.2)
        (r0.rb g ++ s.blocks { r0 with fl := some {}, fs := fs0 ++ [(op, fP), (of, fF)] }) :=
      live_pairwise hrt hperm
    have h2 := (List.Perm.pairwise_iff (fun h => apart_symm h) hpm).mp (List.pairwise_append.mp h0).2.1
    have hpw : (s0.fl.push.buf.block 24 ++ s0.fl.pull.buf.block 24 ++ formBlocks t0 ++ formBlocks t1).Pairwise
        fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
      simpa only [List.append_assoc] using (List.pairwise_append.mp h2).1
    show StateDerivedPre rt Sr σ s.fl.push.buf s.fl.pull.buf ({} : FlushesRs).push.length
      ({} : FlushesRs).pull.length fP fF (s.forms.getD fs0.length none) (s.forms.getD (fs0.length + 1) none)
      st1.data
    rw [e0, e1, ← hsf]
    exact stateDerivedPre_of hpre hSr hrt hrsp hk0 hdf hrod hw hwp hrdi1 hrcx1 hr81 hfl' hcap hf0 hf1
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hmem x hx)), hnb x (hmem x hx)⟩) hpw
  · -- the call takes the `Flushes`' buffers and the two forms' trees, and leaves the records kept
    obtain ⟨s0, t0, t1, hat0, -, -, hP, hL, hbs, e0, e1, hsf⟩ := hshape s hat
    obtain ⟨hfl, -⟩ := hat0.2.2.1 {} rfl
    have hfl' : FlushesAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 fo) {} s0.fl := by rw [← hfo]; exact hfl
    have hgone : ∀ {a}, InRegions (s0.fl.push.buf.block 24 ++ s0.fl.pull.buf.block 24) a →
        InRegions ((s0.fl.push.buf.block 24 ++ s0.fl.pull.buf.block 24) ++ (formBlocks t0 ++ formBlocks t1)) a :=
      fun h => h.imp fun y hy => ⟨List.mem_append_left _ hy.1, hy.2⟩
    have hat0' : GAt { r0 with fs := fs0 } st1.data.dmem (fr0 m0) s0 :=
      ⟨hat0.1, hat0.2.1, fun f hf => absurd (hf.symm.trans hfl0) (Option.some_ne_none f), hat0.2.2.2.1,
        hat0.2.2.2.2⟩
    refine ⟨s0, (s0.fl.push.buf.block 24 ++ s0.fl.pull.buf.block 24) ++ (formBlocks t0 ++ formBlocks t1), [],
      hat0', by rw [hbs]; exact blocks_sd hfl0 hP hL t0 t1, hbl s0 hat0', fun σ d2 hq => ?_⟩
    beta_reduce at hq
    rw [e0, e1, ← hsf] at hq
    obtain ⟨σ', bP', bL', sP, sL, c, hpost, hvP, hvL, hcP, hcL, hbyP, hbyL, hfP, hsP, hfL, hrest⟩ := hq
    dsimp only at hrest
    obtain ⟨-, hswap, hbP, hbL, hfr, -, hno, hdf2, hhk⟩ := hrest
    refine ⟨σ', (bP'.block 24 ++ bL'.block 24 ++ stateDerivedFresh sP sL c) ++ (formBlocks t0 ++ formBlocks t1), _,
      ⟨⟨hpost.1.1, fun p hp => hpost.1.2 p fun h' => hp (h'.imp_right hgone)⟩, hpost.2⟩, fun a h => ?_,
          fun a h hg => ?_, ⟨_, _, formBlocks t0 ++ formBlocks t1, hswap, .refl _, .refl _⟩,
      fun b hb i hi => ?_, hdf2, hhk, fun _ hat2 => ?_⟩
    · rcases h with h | h
      · exact .inl ⟨(fo, 48), List.mem_cons_self, by rw [← hrdi1]; exact h⟩
      · exact .inr (hgone h)
    · rcases h with h | h
      · exact hno a ⟨(reg st1.data .rdi, 48), List.mem_cons_self, h⟩
      · exact absurd (hgone h) hg
    · rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · rcases List.mem_append.mp hb with hb | hb
          · rcases hbP with rfl | hbP
            · exact .inr (.inr (hgone ⟨b, List.mem_append_left _ hb, inRange_add hi⟩))
            · exact ((hbP b hb).2.2 i hi).1.imp_right (Or.imp_right hgone)
          · rcases hbL with rfl | hbL
            · exact .inr (.inr (hgone ⟨b, List.mem_append_right _ hb, inRange_add hi⟩))
            · exact ((hbL b hb).2.2 i hi).1.imp_right (Or.imp_right hgone)
        · exact ((hfr b hb).2.2 i hi).1.imp_right (Or.imp_right False.elim)
      · exact .inr (.inr ⟨b, List.mem_append_right _ hb, inRange_add hi⟩)
    · -- the `Flushes` with its first row
      rw [hrsi, hrdx] at hfL
      rw [hrdi1] at hvP hvL
      have hfl2 := hfl'.pair (d' := d2.dmem) (fun i hi => absurd hi (by simp))
        (fun i hi => absurd hi (by simp)) (by rw [hP, hL]; exact fun p ⟨r, hr, _⟩ => by cases hr) hvP hvL hbyP hbyL
        hfP hfL
      refine ⟨⟨s0.t, s0.cols, s0.names, ⟨⟨bP', s0.fl.push.rows ++ [sP]⟩, ⟨bL', s0.fl.pull.rows ++ [sL]⟩⟩, s0.forms,
        s0.vecs⟩, ⟨hat2.1, hat2.2.1, fun f hf => ?_, hat2.2.2.2.1, hat2.2.2.2.2⟩, ?_⟩
      · obtain rfl := Option.some.inj hf
        refine ⟨?_, hcP, hcL⟩
        show FlushesAt d2.dmem (off (fr0 m0) r0.fo) _ _
        rw [hfo]
        exact hfl2
      · rw [hP, hL]
        refine List.perm_iff_count.mpr fun a => ?_
        simp only [GShape.blocks, hfl0, FlushesShape.blocks, FormssShape.blocks, FormsShape.blocks, stateDerivedFresh,
          hsP, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, List.count_append, formBlocks,
          ite_true, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ite_false]
        omega

/-- **`state_derived(pc, fp, next pc, next fp)`**, from `gA4` to `gS`: JUMP's `Flushes` its first row, the two forms
moved into it. -/
theorem gA4_step (hp : Placed code k) (hsd : StateDerivedSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gA4 (GFacts rt σ0 m0 14 rA4 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gS
      (GFacts rt σ0 m0 14 rS []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGA4 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := gA4_regs
  have hA0 : Std0 gA4 = true := by decide
  have hw := callOk2_within gA4_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rA4.recs.all fun q => untouched wGA4.S0 0 q.1 q.2) = true := gA4_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) hun (by decide)
  have hrsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    show (g 31).toNat = 0
    rw [show g 31 = 0 from hA.p.1.2.1.2 0 (by omega)]
    rfl
  have hrdx : (reg st1.data .rdx).toNat = 1 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 32).toNat = 1
    rw [show g 32 = 1 from hA.p.1.2.1.2 1 (by omega)]
    rfl
  exact g_stateDerived (r0 := { named := true }) (fs0 := []) hsd hSr hpre hA0 (by decide) rfl rfl rfl rfl
    (by decide) rfl rfl hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) hrod (by decide)
    (by decide) gA4_call (by decide) hr1 hr2 hr5 hr6 hrsi hrdx (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
