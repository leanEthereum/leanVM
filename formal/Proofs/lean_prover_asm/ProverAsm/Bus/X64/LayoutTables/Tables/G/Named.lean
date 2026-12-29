module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Call

/-!
# `tables`' phase G: `named(JUMP_COLUMNS)`

From `gF` (phase F done) the call `named(JUMP_COLUMNS)` writes JUMP's columns, a `Vec<String>` of the fourteen
names, at the frame's 872 (`gF_step`): at `gN` `GFacts` has the record, its blocks the call's new ones. `named`
reads `JUMP_COLUMNS`' `&str`s and their bytes, read-only tables of the entry (`TablesPreI`).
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

/-- **A table of names is read-only for a callee** entered at the frame's base, apart from the frame's 24 bytes at
`o`: the table of `&str`s and each name's bytes. -/
theorem ro_of_tab (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {l : Label} {tn : List (Label × List UInt8)}
    {rs : List String} (ht : StrTab σ0 S m0 l tn rs) {σ : RtState} {d1 : MachineData}
    (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) {o : Nat}
        (ho : 8 ≤ o)
    (ho' : o + 24 ≤ 2064) :
    ReadOnly σ Sr (strsRegions (Kraken.label! l).toBitVec rs (ptrsOf tn)) [(fr0 m0 + BitVec.ofNat 64 o, 24)] d1 := by
  obtain ⟨hT, hTo⟩ := namesRod_at hpre
  have hro : ∀ {b n}, Statement.BufAt m0 S b n → (∀ i < n, ¬σ0.own (off b i)) →
      Mapped d1.dmem b n ∧ OffStack d1 Sr b n ∧ (∀ i < n, ¬σ.own (off b i)) ∧
        ∀ w ∈ [(fr0 m0 + BitVec.ofNat 64 o, 24)], Apart b n w.1 w.2 := fun hb hown => by
    obtain ⟨h1, h2, h3, h4⟩ := ro_of_buf hpre hSr hrt hrsp hk0 hb hown
    refine ⟨h1, h2, h3, fun w hw => ?_⟩
    rw [List.mem_singleton] at hw
    subst hw
    exact h4 o 24 ho (by omega) (by omega)
  have hlen := ht.length
  intro q hq
  simp only [strsRegions, List.mem_cons, List.mem_map] at hq
  have hn : (strRefs tn).length = rs.length := by simp [strRefs, hlen]
  rcases hq with rfl | ⟨⟨p, x⟩, hpx, rfl⟩
  · exact hro (hn ▸ ht.1.1) (hn ▸ ht.1.2.2.1)
  · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hpx
    simp only [List.getElem_zip, Prod.mk.injEq, ptrsOf, List.getElem_map] at he
    obtain ⟨rfl, rfl⟩ := he
    have hit : i < tn.length := by simp at hi; omega
    have hir : i < rs.length := by omega
    have hm' : tn[i] ∈ namesRod := ht.2.1 _ (List.getElem_mem _)
    have hbuf := (hT _ hm').2
    have hown := hTo _ hm'
    rw [ht.len_get hit hir] at hbuf hown
    exact hro hbuf hown

omit [Host] in
/-- **The columns `named` returned**, a record at the frame's `r.co`: G's facts' records with them. -/
theorem GAt.addNamed {r : GRecs} {d : DataMem} {fr : BitVec 64} {s : GShape} (h : GAt r d fr s)
    (hr : r.named = false) (hfl : r.fl = none) (hfs : r.fs = []) {b : Buf} {names : List Buf}
    (hcol : ColumnsAt d (off fr r.co) r.cn b names) (hcp : r.cpo = none := by rfl) :
    GAt { r with named := true } d fr { s with cols := b, names := names } ∧
      (GShape.blocks { r with named := true } { s with cols := b, names := names }).Perm
        ((b.block 24 ++ names.flatMap (·.block 1)) ++ s.blocks r) := by
  obtain ⟨ht, -, hf, hl, -⟩ := h
  have hf0 : s.forms = [] := List.length_eq_zero_iff.mp (by rw [hl, hfs]; rfl)
  refine ⟨⟨ht, fun _ => by unfold GRecs.ColsAt; rw [hcp]; exact hcol, fun f h => by simp [hfl] at h, by simp [hf0, hfs],
    fun i h _ => absurd h (by simp [hfs])⟩, ?_⟩
  refine List.perm_iff_count.mpr fun a => ?_
  simp [GShape.blocks, hf0, hr, hfl, List.count_append]
  omega

/-- **`named`**, from a cut `A` to `B`: the leaf points RDI at the frame's `o`, RSI and RDX at a table of names
(`StrTab`); the call writes the columns there, a record at `B`. -/
theorem named_call (hnamed : NamedSpec rt Sr) (hSr : namedStack Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) (hAd : DirtyG A = true) {r : GRecs}
    (hAr : A.rs = rsGb r.buf) (hBr : B.rs = rsGb r.buf) (hAl : LabsOk A = true) (hAb : A.born = [6])
    (hBal : B.aliases = []) (hBb : B.bounds = alignedG) {l : Label} {tn : List (Label × List UInt8)} {rs : List String}
    (ht : StrTab σ0 S m0 l tn rs) (hrs : 0 < rs.length) (h24 : 24 * rs.length < 2 ^ 63) {o : Nat} (ho : 8 ≤ o)
    (ho' : o + 24 ≤ 2064) {n : Nat} (hr : r.named = false) (hfl : r.fl = none) (hfs : r.fs = [])
    (hco : r.co = o) (hcn : r.cn = rs) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A (GFacts rt σ0 m0 n r []) g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call namedLabel B.i))
    (hok : callOk2 [] [] [] A B 10 Sy [(0, 0, 2064)] [(0, o, o + 24)] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 2064)] ++ [(0, o, o + 24)]).all (coveredP [] (exOf [] []) A B 10) = true)
    (hregs : Sy.reg .rsp = some (.ptr 0 0) ∧ Sy.reg .rdi = some (.ptr 0 o) ∧ Sy.reg .rsi = some (.label l) ∧
      Sy.reg .rdx = some (.lit rs.length))
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : ∀ q ∈ r.recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hcp : r.cpo = none := by rfl) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B (GFacts rt σ0 m0 n { r with named := true } []) g' st')
      st1 := by
  have hS : 2064 ≤ S := by unfold namedStack at hSr; omega
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hregs
  have hw := callOk2_within hok
  have hrod := rod_leaf hpre hS hA hA0 hAd hm hw (by simp [LimG])
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hb0 := frame_region (d := st.data) hA hA0
  have hrdi : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hr2]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrsi : reg st1.data .rsi = (Kraken.label! l).toBitVec := hm.regs .rsi _ hr3
  refine Eventually.mono (g_call (Sr := namedStack Sr) (l := namedLabel) (B := B) (padF := fun _ => [])
    (Pc := fun σ => NamedPre rt (namedStack Sr) σ rs (ptrsOf tn))
    (Qc := fun σ => NamedPost rt (namedStack Sr) σ rs) (fun σ => hnamed _ σ _ _ le_rfl) hSr hpre
    hA0 hB0 (by rw [hAr]; rfl) (p := 10) le_rfl (by rw [hBr, hAr]; rfl) hAl hBal hBb
    (by simp [BornG, LabReg, hAr, hAb, rsGb]; omega) hA hm hpc
    (GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) hun hrec2)
    (fun s _ j hj b sz hb i hi => ?_) (o := o) ho' hok hcv hr1 hr2 hrec hrec2
    (fun _ _ _ => rfl) (fun _ => rfl) (fun σ s hrt _ _ _ hrsp hk0 hdf _ => ?_)
    (fun σ s d2 ⟨σ', b, names, hpost, hcol, hNB, hno, hdf2, hhk⟩ => ⟨σ', _, hpost, hno, hNB, hdf2, hhk,
      fun hat => ?_⟩)
    (Q := fun _ => True) fun _ => trivial) fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- the result's buffer, the cut's one born region
    have hj6 : j = 6 := by simpa [hAb] using hj
    subst hj6
    rw [Cut.regions_get, hAr, show (rsGb r.buf)[6]? = some (22, rbSize r.buf) from rfl, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    cases hbf : r.buf
    · rw [hbf] at hi
      exact absurd hi (Nat.not_lt_zero _)
    · rw [hbf] at hi
      exact ⟨(g 22, 624), List.mem_append_right _ (List.mem_append_left _
        (show (g 22, 624) ∈ r.rb g by simp only [GRecs.rb, hbf, ite_true, List.mem_singleton])), inRange_add hi⟩
  · -- `named`'s precondition
    refine ⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp hk0 hrt, hdf, by rw [hrsi]; exact strs_of hpre ht hrod,
      by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]; show (BitVec.ofNat 64 rs.length).toNat = _
         rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rs.length < 2 ^ 64 by omega)],
      hrs, h24, fun i hi => ?_,
      by rw [hrdi]; exact frame_regions hpre hSr hrt hrsp (by omega) (by omega),
      by rw [hrsi, hrdi]; exact ro_of_tab hpre hSr ht hrt hrsp hk0 ho ho'⟩
    rw [hrdi, addr_add]
    exact hk1 _ (hA.wf.mapped 0 _ _ hb0 (o + i) (by omega))
  · -- the record
    obtain ⟨hat', hp⟩ := hat.addNamed (hcp := hcp) hr hfl hfs (show ColumnsAt _ (off (fr0 m0) r.co) r.cn b names by
      rw [hco, hcn, off, ← hrdi]; exact hcol)
    exact ⟨_, hat', hp⟩

/-- **`named(JUMP_COLUMNS)`**, from `gF` to `gN`: JUMP's columns at the frame's 872. -/
theorem gF_step (hp : Placed code k) (hnamed : NamedSpec rt Sr) (hSr : namedStack Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gF (GFacts rt σ0 m0 0 {} []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gN (GFacts rt σ0 m0 0 { named := true } []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGF ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact named_call hnamed hSr hpre (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl (jumpTab hpre)
    (by decide) (by decide) (o := 872) (by omega) (by omega) rfl rfl rfl rfl rfl hA hm hpc gF_call (by decide)
    gF_regs gF_writes (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
