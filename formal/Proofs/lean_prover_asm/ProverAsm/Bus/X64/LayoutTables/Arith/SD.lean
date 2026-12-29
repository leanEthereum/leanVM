module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Pre
public import ProverAsm.Bus.X64.LayoutTables.Arith.Kit
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.SD

/-!
# `flushes_arith`: `state_derived`

`Flushes::state_derived(pc, fp, next pc, next fp)` from a cut of `flushes_arith`: its precondition at a callee
entered at the frame's base (`stateDerivedPreA`, from `Recs.callee_env` and the entry's constants and tables), and
the call (`a_stateDerived`): `held_call`, the call taking the `Flushes`' buffers and the two forms' trees.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP blocks_sd FlushesAt.rows_nil GAt.pop2
  live_pairwise)

set_option Elab.async false

@[expose] public section

theorem sdRodata_pos : ∀ t ∈ stateDerivedRodata, 0 < t.2.length := by decide

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {mul : Bool} {m0 d1 : MachineData}

omit [Host] in
/-- The blocks of the `Flushes`' buffers and of forms: none empty. -/
theorem blocks_pos {bP bL : Buf} {ts : List (Option Node)} :
    ∀ x ∈ bP.block 24 ++ bL.block 24 ++ ts.flatMap formBlocks, 0 < x.2 := fun x hx => by
  simp only [List.mem_append, List.mem_flatMap] at hx
  rcases hx with (hx | hx) | ⟨t, -, hx⟩
  exacts [Tables.Buf.block_pos (by decide) hx, Tables.Buf.block_pos (by decide) hx, Tables.formBlocks_pos hx]

/-- **`state_derived`'s precondition** at a callee entered at the frame's base: the `Flushes` the frame's 48 bytes
at `fo`, the two forms its 24 bytes at `oP` and `oF`, the `Flushes`' buffers and the forms' trees new, live and
pairwise apart. -/
theorem stateDerivedPreA (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) (hSr : Sr + 688 ≤ S)
    (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = frB 688 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hkm : KeptMine σ0 S m0 d1) (hdf : d1.df = false) {fo oP oF : Nat}
    (hw : ∀ w ∈ [(fo, 48), (oP, 24), (oF, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 696 ∧ 0 < w.2)
    (hwp : [(fo, 48), (oP, 24), (oF, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg d1 .rdi = frB 688 m0 + BitVec.ofNat 64 fo) (hrcx : reg d1 .rcx = frB 688 m0 + BitVec.ofNat 64 oP)
    (hr8 : reg d1 .r8 = frB 688 m0 + BitVec.ofNat 64 oF) {f : FlushesRs} {sh : FlushesShape}
    (hfl : FlushesAt d1.dmem (frB 688 m0 + BitVec.ofNat 64 fo) f sh) (hcap : FlCap sh) {fP fF : FormRs}
    {tP tF : Option Node} (hfP : FormAt d1.dmem (frB 688 m0 + BitVec.ofNat 64 oP) fP tP)
    (hfF : FormAt d1.dmem (frB 688 m0 + BitVec.ofNat 64 oF) fF tF)
    (hbl : ∀ x ∈ sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ formBlocks tP ++ formBlocks tF,
      x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbp : (sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ formBlocks tP ++ formBlocks tF).Pairwise
      fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    StateDerivedPre rt Sr σ sh.push.buf sh.pull.buf f.push.length f.pull.length fP fF tP tF d1 := by
  let bl := sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ formBlocks tP ++ formBlocks tF
  have hpos : ∀ x ∈ bl, 0 < x.2 := fun x hx => blocks_pos (ts := [tP, tF]) x (by simpa [bl] using hx)
  have hnb : ∀ x ∈ bl, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 := fun x hx =>
    ⟨(hbl x hx).1, (hbl x hx).2, hpos x hx⟩
  obtain ⟨hA1, hA2, hA3, hA4⟩ := callee_env hC hSr hrsp hrt hk0 hw hwp hnb (Kept.refl _) hbp
  have hbuf : ∀ x ∈ sh.push.buf.block 24 ++ sh.pull.buf.block 24, NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 :=
    fun x hx => ⟨(hnb x (by simp only [bl, List.mem_append] at hx ⊢; tauto)).2.1,
      (hnb x (by simp only [bl, List.mem_append] at hx ⊢; tauto)).2.2⟩
  have hws : ∀ w ∈ [(fo, 48), (oP, 24), (oF, 24)], 0 < w.2 ∧ w.1 + w.2 ≤ 696 := fun w hw' =>
    ⟨(hw w hw').2.2, (hw w hw').2.1⟩
  have hc := constsA h hC hSr hrsp hrt hkm hws hbuf
  obtain ⟨hT, hTa, hTo⟩ := tablesA h hC hSr hrsp hrt hkm (ts := stateDerivedRodata) (by simp) sdRodata_pos hws hbuf
  obtain ⟨⟨hvP, -, -⟩, ⟨hvL, -, -⟩⟩ := hfl
  unfold StateDerivedPre
  rw [hrdi, hrcx, hr8]
  refine ⟨callee_rtPre_rt hC hSr hrsp hk0 hrt, hdf, hvP, hvL, hcap.1, hcap.2, hfP, hfF, hA3, hA1, hA2, hA4,
    fun c hc' => ?_, hT, fun b hb => hTa b (by simpa [frameAreas, List.append_assoc] using hb), hTo⟩
  obtain ⟨h1, h2, h3, h4⟩ := hc c (by simp only [List.mem_singleton] at hc'; simp [hc'])
  exact ⟨h1, h2, fun r hr => h3 r (by simpa [frameAreas, List.append_assoc] using hr), h4⟩

/-- **`state_derived(pc, fp, next pc, next fp)`**, from a cut `A` to `B` (no block being filled): the empty
`Flushes` at the frame's `fo` (the records `r0`, none, plus it) gets its first row, the two forms `fP` at `op` and
`fF` at `of`, the last two records, moved into it; the other records kept. -/
theorem a_stateDerived (hsd : StateDerivedSpec rt Sr) (hSr : Sr + 688 ≤ S) (h : FlushesArithPre rt S σ0 mul m0)
    {A B : Cut2} (hAs : Std A = true) (hAd : DirtyOk 688 A = true) {p : Nat} (hBl : B.rs.length ≤ p)
    (hBal : B.aliases = []) (hBb : B.bounds = []) {P : (Nat → BitVec 64) → Prop} {r0 : GRecs}
    (hfl0 : r0.fl = none) {fs0 : List (Nat × FormRs)} {fo op of pc fp : Nat} (hfo : r0.fo = fo) {fP fF : FormRs}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 A (Held rt σ0 m0 688 P { r0 with fl := some {}, fs := fs0 ++ [(op, fP), (of, fF)] } []) g st)
    (hbl : BlkIn 9 A g []) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call stateDerivedLabel B.i))
    (hw : ∀ w ∈ [(fo, 48), (op, 24), (of, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 696 ∧ 0 < w.2)
    (hwp : [(fo, 48), (op, 24), (of, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim
      ([(fo, 48), (op, 24), (of, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hwo : WriteOk 9 [] A lim = true) (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(fo, 48), (op, 24), (of, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP [] (exOf [] []) A B 9) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 fo))
    (hrcx : Sy.reg .rcx = some (.ptr 0 op)) (hr8 : Sy.reg .r8 = some (.ptr 0 of))
    (hrsi : (reg st1.data .rsi).toNat = pc) (hrdx : (reg st1.data .rdx).toNat = fp)
    (hun : (({ r0 with fl := some {}, fs := fs0 ++ [(op, fP), (of, fF)] } : GRecs).recs.all
      fun q => untouched Sy 0 q.1 q.2) = true)
    (hrecA : RecsIn 688 { r0 with fl := some {}, fs := fs0 ++ [(op, fP), (of, fF)] })
    (hrec : ∀ q ∈ ({ r0 with fs := fs0 } : GRecs).recs, ∀ w ∈ [(fo, 48), (op, 24), (of, 24)],
      q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : RecsIn 688 { r0 with fs := fs0 })
    (hP : ∀ d2, P (gC [] [] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtA k S σ0 m0 B
      (Held rt σ0 m0 688 P { r0 with fl := some (({} : FlushesRs).stateDerived pc fp fP fF), fs := fs0 } []) g' st2)
      st1 := by
  have hC := ctx h (by omega)
  have hstd := (std_cut h hC hA hAs).regsOk
  have hwi := callOk2_within hok
  have hF := Held.leaf hC hA hA.p hstd hbl hm hwi hwo hun hrecA
  have hkm := keptMine_leaf hC hA hAd hm hwi hlo
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = frB 688 m0 + BitVec.ofNat 64 o := fun r o h' => (hm.regs r _ h').trans (hstd.ptr o)
  have hrdi1 := hreg .rdi fo hrdi
  have hrcx1 := hreg .rcx op hrcx
  have hr81 := hreg .r8 of hr8
  -- the records' shape: an empty `Flushes`, the kept records, two forms last
  have hshape : ∀ s, GAt { r0 with fl := some {}, fs := fs0 ++ [(op, fP), (of, fF)] } st1.data.dmem (frB 688 m0) s →
      ∃ s0 t0 t1, GAt { r0 with fl := some {}, fs := fs0 } st1.data.dmem (frB 688 m0) s0 ∧
        FormAt st1.data.dmem (off (frB 688 m0) op) fP t0 ∧ FormAt st1.data.dmem (off (frB 688 m0) of) fF t1 ∧
        s0.fl.push.rows = [] ∧ s0.fl.pull.rows = [] ∧
        GShape.blocks { r0 with fl := some {}, fs := fs0 ++ [(op, fP), (of, fF)] } s =
          GShape.blocks { r0 with fl := some {}, fs := fs0 } s0 ++ (formBlocks t0 ++ formBlocks t1) ∧
        s.forms.getD fs0.length none = t0 ∧ s.forms.getD (fs0.length + 1) none = t1 ∧ s0.fl = s.fl :=
      fun s hat => by
    obtain ⟨s0, t0, t1, hat0, hf0, hf1, hst, hl0, hbs, -, hfl⟩ :=
      GAt.pop2 (rk := { r0 with fl := some {}, fs := fs0 }) hat
    obtain ⟨h1, h2⟩ := FlushesAt.rows_nil (hat0.2.2.1 {} rfl).1
    refine ⟨s0, t0, t1, hat0, hf0, hf1, h1, h2, hbs, ?_, ?_, hfl⟩ <;> rw [hst, ← hl0] <;> simp
  refine held_call (l := stateDerivedLabel) (B := B) (σs := []) (res := []) (padF := fun _ => [])
    (r := { r0 with fl := some {}, fs := fs0 ++ [(op, fP), (of, fF)] }) (rk := { r0 with fs := fs0 })
    (r' := { r0 with fl := some (({} : FlushesRs).stateDerived pc fp fP fF), fs := fs0 })
    (ws := [(fo, 48), (op, 24), (of, 24)])
    (Pc := fun σ s => StateDerivedPre rt Sr σ s.fl.push.buf s.fl.pull.buf 0 0 fP fF
      (s.forms.getD fs0.length none) (s.forms.getD (fs0.length + 1) none))
    (Qc := fun σ s => StateDerivedPost rt Sr σ s.fl.push.buf s.fl.pull.buf 0 0 fP fF
      (s.forms.getD fs0.length none) (s.forms.getD (fs0.length + 1) none))
    (fun σ s => hsd σ _ _ _ _ _ _ _ _) hC hSr hBl hBal hA hstd hm hpc hF (fun w hw' => (hw w hw').2.1) hok hcv hrsp
    hrec hrec2 (fun d2 q hq => by rw [hBb] at hq; cases hq) (fun _ => rfl)
    (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) (fun s hat => ?_) hP
  · -- `state_derived`'s precondition
    obtain ⟨s0, t0, t1, hat0, hf0, hf1, hPr, hLr, hbs, e0, e1, hsf⟩ := hshape s hat
    obtain ⟨hfl, hcap⟩ := hat0.2.2.1 {} rfl
    have hfl' : FlushesAt st1.data.dmem (frB 688 m0 + BitVec.ofNat 64 fo) {} s0.fl := by rw [← hfo]; exact hfl
    have hpm := blocks_sd hfl0 (fs0 := fs0) hPr hLr t0 t1
    rw [← hbs] at hpm
    have hmem : ∀ x ∈ s0.fl.push.buf.block 24 ++ s0.fl.pull.buf.block 24 ++ formBlocks t0 ++ formBlocks t1,
        x ∈ [] ++ s.blocks { r0 with fl := some {}, fs := fs0 ++ [(op, fP), (of, fF)] } :=
      fun x hx => List.mem_append_right [] (hpm.mem_iff.mpr (List.mem_append_left _ (by
        simpa only [List.append_assoc] using hx)))
    have h0 : List.Pairwise (fun b b' : BitVec 64 × Nat => Apart b.1 b.2 b'.1 b'.2)
        ([] ++ s.blocks { r0 with fl := some {}, fs := fs0 ++ [(op, fP), (of, fF)] }) :=
      live_pairwise hrt hperm
    have h2 := (List.Perm.pairwise_iff (fun h => Tables.apart_symm h) hpm).mp (by simpa using h0)
    have hpw : (s0.fl.push.buf.block 24 ++ s0.fl.pull.buf.block 24 ++ formBlocks t0 ++ formBlocks t1).Pairwise
        fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
      simpa only [List.append_assoc] using (List.pairwise_append.mp h2).1
    show StateDerivedPre rt Sr σ s.fl.push.buf s.fl.pull.buf ({} : FlushesRs).push.length
      ({} : FlushesRs).pull.length fP fF (s.forms.getD fs0.length none) (s.forms.getD (fs0.length + 1) none)
      st1.data
    rw [e0, e1, ← hsf]
    exact stateDerivedPreA h hC hSr hrt hrsp1 hk0 hkm hdf hw hwp hrdi1 hrcx1 hr81 hfl' hcap hf0 hf1
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hmem x hx)), hnb x (hmem x hx)⟩) hpw
  · -- the call takes the `Flushes`' buffers and the two forms' trees, and leaves the records kept
    obtain ⟨s0, t0, t1, hat0, -, -, hPr, hLr, hbs, e0, e1, hsf⟩ := hshape s hat
    obtain ⟨hfl, -⟩ := hat0.2.2.1 {} rfl
    have hfl' : FlushesAt st1.data.dmem (frB 688 m0 + BitVec.ofNat 64 fo) {} s0.fl := by rw [← hfo]; exact hfl
    have hgone : ∀ {a}, InRegions (s0.fl.push.buf.block 24 ++ s0.fl.pull.buf.block 24) a →
        InRegions ((s0.fl.push.buf.block 24 ++ s0.fl.pull.buf.block 24) ++ (formBlocks t0 ++ formBlocks t1)) a :=
      fun h => h.imp fun y hy => ⟨List.mem_append_left _ hy.1, hy.2⟩
    have hat0' : GAt { r0 with fs := fs0 } st1.data.dmem (frB 688 m0) s0 :=
      ⟨hat0.1, hat0.2.1, fun f hf => absurd (hf.symm.trans hfl0) (Option.some_ne_none f), hat0.2.2.2.1,
        hat0.2.2.2.2⟩
    refine ⟨s0, (s0.fl.push.buf.block 24 ++ s0.fl.pull.buf.block 24) ++ (formBlocks t0 ++ formBlocks t1), [],
      hat0', by rw [hbs]; simpa using blocks_sd hfl0 hPr hLr t0 t1,
      blkIn_mono hbl (fun x hx => nomatch hx), fun σ d2 hq => ?_⟩
    beta_reduce at hq
    rw [e0, e1, ← hsf] at hq
    obtain ⟨σ', bP', bL', sP, sL, c, hpost, hvP, hvL, hcP, hcL, hbyP, hbyL, hfP, hsP, hfL, hrest⟩ := hq
    dsimp only at hrest
    obtain ⟨-, hswap, hbP, hbL, hfr, -, hno, hdf2, hhk⟩ := hrest
    refine ⟨σ', (bP'.block 24 ++ bL'.block 24 ++ stateDerivedFresh sP sL c) ++ (formBlocks t0 ++ formBlocks t1), _,
      ⟨⟨hpost.1.1, fun p hp => hpost.1.2 p fun h => hp (h.imp_right hgone)⟩, hpost.2⟩, fun a h => ?_, fun a h hg => ?_,
          ⟨_, _, formBlocks t0 ++ formBlocks t1, hswap, .refl _, .refl _⟩,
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
        (fun i hi => absurd hi (by simp)) (by rw [hPr, hLr]; exact fun p ⟨r, hr, _⟩ => by cases hr) hvP hvL hbyP hbyL
        hfP hfL
      refine ⟨⟨s0.t, s0.cols, s0.names, ⟨⟨bP', s0.fl.push.rows ++ [sP]⟩, ⟨bL', s0.fl.pull.rows ++ [sL]⟩⟩, s0.forms,
        s0.vecs⟩, ⟨hat2.1, hat2.2.1, fun f hf => ?_, hat2.2.2.2.1, hat2.2.2.2.2⟩, ?_⟩
      · obtain rfl := Option.some.inj hf
        refine ⟨?_, hcP, hcL⟩
        show FlushesAt d2.dmem (off (frB 688 m0) r0.fo) _ _
        rw [hfo]
        exact hfl2
      · rw [hPr, hLr]
        refine List.perm_iff_count.mpr fun a => ?_
        simp only [GShape.blocks, hfl0, FlushesShape.blocks, FormssShape.blocks, FormsShape.blocks, stateDerivedFresh,
          hsP, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, List.count_append, formBlocks,
          ite_true, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ite_false]
        omega

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
