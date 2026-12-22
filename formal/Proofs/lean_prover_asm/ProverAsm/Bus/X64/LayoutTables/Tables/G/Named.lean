module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Call

/-!
# `tables`' phase G: `named(JUMP_COLUMNS)`

From `gF` (phase F done) the call `named(JUMP_COLUMNS)` writes JUMP's columns, a `Vec<String>` of the fourteen
names, at the frame's 872 (`gF_step`): at `gN` `GFacts` has the record, its blocks the call's new ones. `named`
reads `JUMP_COLUMNS`' `&str`s and their bytes, read-only tables of the entry (`TablesPre`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`JUMP_COLUMNS` is read-only for a callee** entered at the frame's base, apart from the frame's 24 bytes at
`o`: the table of `&str`s and each name's bytes. -/
theorem jump_ro (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d1 : MachineData}
    (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = fr0 m0) (hk0 : Kept m0.dmem d1.dmem) {o : Nat} (ho : 8 ≤ o)
    (ho' : o + 24 ≤ 2064) :
    ReadOnly σ Sr (strsRegions (Kraken.label! jumpColumnsLabel).toBitVec jumpColumnsRs jumpPtrs)
      [(fr0 m0 + BitVec.ofNat 64 o, 24)] d1 := by
  have hT : Statement.TablesAt m0 S tablesRodata := hpre.2.2.2.2.2.2.2.2.2.1
  have hTo : ∀ t ∈ tablesRodata, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i) :=
    hpre.2.2.2.2.2.2.2.2.2.2.1
  have hJ : RefTableAt σ0 S jumpColumnsLabel (strRefs jumpColumnNames) m0 := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hro : ∀ {b n}, Statement.BufAt m0 S b n → (∀ i < n, ¬σ0.own (off b i)) →
      Mapped d1.dmem b n ∧ OffStack d1 Sr b n ∧ (∀ i < n, ¬σ.own (off b i)) ∧
        ∀ w ∈ [(fr0 m0 + BitVec.ofNat 64 o, 24)], Apart b n w.1 w.2 := fun hb hown => by
    obtain ⟨h1, h2, h3, h4⟩ := ro_of_buf hpre hSr hrt hrsp hk0 hb hown
    refine ⟨h1, h2, h3, fun w hw => ?_⟩
    rw [List.mem_singleton] at hw
    subst hw
    exact h4 o 24 ho (by omega) (by omega)
  intro q hq
  simp only [strsRegions, List.mem_cons, List.mem_map] at hq
  have hn : (strRefs jumpColumnNames).length = 14 := rfl
  rcases hq with rfl | ⟨⟨p, x⟩, hpx, rfl⟩
  · exact hro (hn ▸ hJ.1) (hn ▸ hJ.2.2.1)
  · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hpx
    simp only [List.getElem_zip, Prod.mk.injEq, jumpPtrs, List.getElem_map] at he
    obtain ⟨rfl, rfl⟩ := he
    have hJN : jumpColumnNames.length = 14 := rfl
    have hJR : jumpColumnsRs.length = 14 := rfl
    have hi14 : i < 14 := by simp [jumpPtrs, hJN, hJR] at hi; omega
    have hm' : jumpColumnNames[i]'(by rw [hJN]; exact hi14) ∈ tablesRodata :=
      jumpColumnNames_rs.2.1 _ (List.getElem_mem _)
    have hl : (jumpColumnNames[i]'(by rw [hJN]; exact hi14)).2.length =
        (jumpColumnsRs[i]'(by rw [hJR]; exact hi14)).utf8ByteSize := by
      have := congrArg (fun L => L[i]?) jumpColumnNames_utf8.2
      simp only [List.getElem?_map] at this
      rw [List.getElem?_eq_getElem (by rw [hJN]; exact hi14), List.getElem?_eq_getElem (by rw [hJR]; exact hi14)]
        at this
      simpa using this
    have hbuf := (hT _ hm').2.1
    have hown := hTo _ hm'
    rw [hl] at hbuf hown
    exact hro hbuf hown

/-- **`named(JUMP_COLUMNS)`**, from `gF` to `gN`: JUMP's columns at the frame's 872. -/
theorem gF_step (hp : Placed code k) (hnamed : NamedSpec rt Sr) (hSr : namedStack Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gF (GFacts rt σ0 m0 0 {} []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gN (GFacts rt σ0 m0 0 { named := true } []) g' st') st := by
  have hS : 2064 ≤ S := by unfold namedStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGF ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := gF_regs
  have hA0 : Std0 gF = true := by decide
  have hw := callOk2_within gF_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hb0 := frame_region (d := st.data) hA hA0
  have hrdi : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 872 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hr2]
    show (gF.envAt k g st.data).base 0 + BitVec.ofInt 64 ((872 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrsi : reg st1.data .rsi = (Kraken.label! jumpColumnsLabel).toBitVec := hm.regs .rsi _ hr3
  have hun : (({} : GRecs).recs.all fun q => untouched wGF.S0 0 q.1 q.2) = true := gF_writes
  refine Eventually.mono (g_call (Sr := namedStack Sr) (l := namedLabel) (B := gN) (padF := fun _ => [])
    (Pc := fun σ => NamedPre rt (namedStack Sr) σ jumpColumnsRs jumpPtrs)
    (Qc := fun σ => NamedPost rt (namedStack Sr) σ jumpColumnsRs) (fun σ => hnamed _ σ _ _ le_rfl) hSr hpre
    hA0 (by decide) rfl (p := 10) (by decide) rfl rfl rfl rfl (by decide) hA hm hpc
    (GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) hun (by decide))
    (fun s _ j hj b sz hb i hi => ?_) (o := 872) (by omega) gF_call (by decide) hr1 hr2 (by decide) (by decide)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun σ s hrt _ _ _ hrsp hk0 hdf _ => ?_)
    (fun σ s d2 ⟨σ', b, names, hpost, hcol, hNB, hno, hdf2⟩ => ⟨σ', _, hpost, hno, hNB, hdf2, fun hat => ?_⟩)
    (Q := fun _ => True) fun _ => trivial) fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- the result's buffer, the cut's one born region
    have hj6 : j = 6 := by simpa [gF, cutG] using hj
    subst hj6
    rw [show (gF.regions g)[6]? = some (g 22, 624) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, List.mem_cons_self, inRange_add hi⟩
  · -- `named`'s precondition; the caller's obligation `0 < cs.length`: `JUMP_COLUMNS` has 14 names
    have hcs : 0 < jumpColumnsRs.length := by decide
    refine ⟨rtPre_callee_rtPre (pre_rt hpre) hSr hrsp hk0 hrt, hdf, by rw [hrsi]; exact jumpStrs hpre hrod,
      by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]; rfl, hcs, by decide, fun i hi => ?_,
      by rw [hrdi]; exact frame_regions hpre hSr hrt hrsp (by omega) (by omega),
      by rw [hrsi, hrdi]; exact jump_ro hpre hSr hrt hrsp hk0 (by omega) (by omega)⟩
    rw [hrdi, addr_add]
    exact hk1 _ (hA.wf.mapped 0 _ _ hb0 (872 + i) (by omega))
  · -- the record
    obtain ⟨ht, -, -, hl, -⟩ := hat
    have hf0 : s.forms = [] := List.length_eq_zero_iff.mp hl
    refine ⟨{ s with cols := b, names := names }, ⟨ht, fun _ => ?_, (fun f h => nomatch h),
      (by show s.forms.length = 0; rw [hf0]; rfl), fun i h _ => absurd h (Nat.not_lt_zero i)⟩, ?_⟩
    · rw [off, ← hrdi]
      exact hcol
    · simp only [GShape.blocks, hf0, ite_true, ite_false, Option.isSome_none, Bool.false_eq_true,
        List.flatMap_nil, List.append_nil]
      exact List.perm_append_comm

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
