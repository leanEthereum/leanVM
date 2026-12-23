module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OVec
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Memory
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.DropF

/-!
# `tables`' phase B: the calls of the cell loops, over B's label regions

`g_memoryL` and `g_dropFormsL` are `g_memory` and `g_dropForms` for a cut `B` that keeps `A`'s first `p` regions
(B's label regions with them).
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

/-- **`g_memory`, `B` keeping `A`'s first `p` regions.** -/
theorem g_memoryL (hmem : MemorySpec rt Sr) (hSr : memoryStack Sr 0 + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true)
    {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) {p : Nat} (hp10 : 10 ≤ p) (hBr : B.rs = A.rs.take p) (hAl : LabsOk A = true)
    (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true) (hborn : ∀ j ∈ A.born, j = 6)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r0 : GRecs}
    (h6 : ∀ g, (A.regions g)[6]? = some (g 22, rbSize r0.buf)) {f : FlushesRs} (hfl0 : r0.fl = some f)
    {vs : Vector FormRs 3} {ov : Nat}
    {fA : FormRs} {oa cnt : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call memoryLabel B.i))
    (hF : GFacts rt σ0 m0 n { r0 with fs := memVals ov vs ++ [(oa, fA)] } [] g st1.data)
    (hz : ∀ i < 3, ov + 24 * i ∈ r0.hz)
    (hrod : ∀ a, Rod σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a)
    (hw : ∀ w ∈ [(r0.fo, 48), (oa, 24), (ov, 72)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(r0.fo, 48), (oa, 24), (ov, 72)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim
      ([(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ [(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 r0.fo))
    (hrsi : Sy.reg .rsi = some (.ptr 0 oa)) (hrcx : Sy.reg .rcx = some (.ptr 0 ov))
    (hrdx : (reg st1.data .rdx).toNat = cnt) (hH : UsizeAt st1.data.dmem (off (fr0 m0) (oa + 8)) 0)
    (hrec : ∀ q ∈ ({ r0 with fl := none, fs := memVals ov vs } : GRecs).recs,
      ∀ w ∈ [(r0.fo, 48), (oa, 24)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fl := none, fs := memVals ov vs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC [] [] [] (A.envAt k g st.data) d2 j = g j := by exact fun _ _ _ => rfl) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 n { r0 with fl := some (f.memory fA cnt vs), fs := memVals ov vs } []) g' st2) st1 := by
  have hb0 := frame_region (d := st.data) hA hA0
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 o := fun r o hr => by
    rw [show reg st1.data r = _ from hm.regs r _ hr]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrdi1 := hreg .rdi _ hrdi
  have hrsi1 := hreg .rsi oa hrsi
  have hrcx1 := hreg .rcx ov hrcx
  -- the records' shape: the address last
  have hsplit : ∀ s, GAt { r0 with fs := memVals ov vs ++ [(oa, fA)] } st1.data.dmem (fr0 m0) s →
      GAt { r0 with fs := memVals ov vs } st1.data.dmem (fr0 m0) { s with forms := s.forms.take 3 } ∧
        FormAt st1.data.dmem (off (fr0 m0) oa) fA ((s.forms.drop 3).headD none) ∧
        s.blocks { r0 with fs := memVals ov vs ++ [(oa, fA)] } = GShape.blocks { r0 with fs := memVals ov vs }
          { s with forms := s.forms.take 3 } ++ formBlocks ((s.forms.drop 3).headD none) :=
    fun s hat => by
      obtain ⟨hat0, hl, hts, hbs⟩ := GAt.split (rk := { r0 with fs := memVals ov vs }) hat
      simp only [show (memVals ov vs).length = 3 from rfl] at hat0 hl hts hbs
      obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hl
      have := hts 0 (by simp) (by simp [ht])
      simp only [ht] at this hbs ⊢
      exact ⟨hat0, this, by simpa using hbs⟩
  have hkeep : ∀ s, GAt { r0 with fs := memVals ov vs } st1.data.dmem (fr0 m0) s →
      GAt { r0 with fl := none, fs := memVals ov vs } st1.data.dmem (fr0 m0) s := fun s h =>
    ⟨h.1, h.2.1, fun _ h => by simp at h, h.2.2.2⟩
  refine g_rowsL (S' := memoryStack Sr 0) (l := memoryLabel)
    (Pc := fun σ s => MemoryPre rt (memoryStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length fA ((s.forms.drop 3).headD none) vs (s.forms.take 3))
    (Qc := fun σ s => MemoryPost rt (memoryStack Sr 0) σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length fA ((s.forms.drop 3).headD none) vs)
    (r := { r0 with fs := memVals ov vs ++ [(oa, fA)] })
    (rk := { r0 with fl := none, fs := memVals ov vs }) (push := (rowOf (({} : FlushesRs).memory fA cnt vs)).1)
    (pull := (rowOf (({} : FlushesRs).memory fA cnt vs)).2)
    (X := fun s => formBlocks ((s.forms.drop 3).headD none))
    (sk := fun s => { s with forms := s.forms.take 3 }) (ws := [(oa, 24)])
    (fun σ s => hmem _ 0 σ _ _ _ _ _ _ _ _ le_rfl) hSr hpre hA0 hB0 hAr hp10 hBr hAl hBal hBb hbn
    hfl0 rfl rfl rfl rfl hA hm
    hpc hF (fun s hat => ?_) (fun s hat j hj b sz hb i hi => ?_)
    (fun w hw' => (hw w (by simp at hw' ⊢; tauto)).2.1) hok hcv hrsp hrec hrec2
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
  · -- `memory`'s precondition
    obtain ⟨hat0, hfA, hbs⟩ := hsplit s hat
    obtain ⟨hfl, hcap⟩ := hat.2.2.1 f hfl0
    let tA := (s.forms.drop 3).headD none
    let tv := s.forms.take 3
    let bl := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ (formBlocks tA ++ tv.flatMap formBlocks)
    let rest := r0.rb g ++ (rowsBlocks s.fl ++
      GShape.blocks { r0 with fl := none, fs := [] } { s with forms := [] })
    have hL : ([] ++ (r0.rb g ++ s.blocks { r0 with fs := memVals ov vs ++ [(oa, fA)] })).Perm (bl ++ rest) := by
      rw [List.nil_append, hbs]
      refine List.perm_iff_count.mpr fun a => ?_
      simp [bl, rest, tA, tv, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hfl0, List.count_append]
      omega
    have hsub : ∀ x ∈ bl, x ∈ [] ++ (r0.rb g ++ s.blocks { r0 with fs := memVals ov vs ++ [(oa, fA)] }) :=
      fun x hx => hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    obtain ⟨hE, hSelf, hArgs, hCon⟩ := flushesArgs_of hpre hSr hrt hrsp1 hk0 hdf hrod
      (ws := [(r0.fo, 48), (oa, 24), (ov, 72)]) hw hwp hfl hcap (bl := formBlocks tA ++ tv.flatMap formBlocks)
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact formBlocks_pos hx
        · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
          exact formBlocks_pos ht) hbp
    -- the values: three records at `ov`, of height `0`
    obtain ⟨-, -, -, hl, h5⟩ := hat0
    have hl3 : tv.length = 3 := hl
    have hoff : ∀ x y, off (fr0 m0 + BitVec.ofNat 64 x) y = off (fr0 m0) (x + y) := fun x y => by
      rw [Term.off_add, off]
    have hslice : FormSliceAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 ov) vs.toList tv := by
      refine ⟨by rw [hl3]; simp, fun i h h' => ?_⟩
      have hi : i < 3 := by simpa using h
      have := (h5 i (by simpa [memVals] using hi) h').1
      rw [memVals_get ov vs i hi] at this
      rw [hoff]
      exact this
    have hhts : HeightsAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 ov) 3 0 := fun i hi => by
      have h' := (h5 i (by simpa [memVals] using hi) (by rw [hl3]; exact hi)).2
      rw [memVals_get ov vs i hi] at h'
      obtain ⟨h0, hu, hle⟩ := h' (hz i hi) 0 (by decide)
      refine ⟨h0, ?_, hle⟩
      rw [hoff, show ov + (24 * i + 8) = ov + 24 * i + (24 * 0 + 8) by omega, ← hoff, ← off]
      exact hu
    show MemoryPre rt (memoryStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf f.push.length f.pull.length fA tA vs tv
      st1.data
    unfold MemoryPre
    rw [hrdi1, hrsi1, hrcx1]
    refine ⟨hE, hSelf, hfA, hslice, fun i hi => ⟨0, ?_, le_refl _⟩, hhts, hArgs, hCon⟩
    obtain rfl : i = 0 := by omega
    rw [Term.off_add]
    exact hH
  · -- `memory`'s postcondition, its row
    simp only [MemoryPost, hrdx, hrdi1] at hq
    exact hq


/-- **`g_dropForms`, `B` keeping `A`'s first `p` regions.** -/
theorem g_dropFormsL (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf)
    {p : Nat} (hp10 : 10 ≤ p) (hBr : B.rs = A.rs.take p)
    (hAl : LabsOk A = true) (hBal : B.aliases = []) (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    (hborn : ∀ j ∈ A.born, j = 6) {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r0 : GRecs}
    (h6 : ∀ g, (A.regions g)[6]? = some (g 22, rbSize r0.buf)) (hfs0 : r0.fs = [])
    {fs : List (Nat × FormRs)} {o : Nat} (ho : ∀ i (h : i < fs.length), fs[i].1 = o + 24 * i)
    (hw : 8 ≤ o ∧ o + 24 * fs.length ≤ 2064 ∧ 0 < 24 * fs.length)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call dropFormsLabel B.i))
    (hF : GFacts rt σ0 m0 n { r0 with fs := fs } [] g st1.data) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP [] (exOf [] []) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hrsi : (reg st1.data .rsi).toNat = fs.length) (hrec2 : ∀ q ∈ r0.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC [] [] [] (A.envAt k g st.data) d2 j = g j := by exact fun _ _ _ => rfl) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B (GFacts rt σ0 m0 n r0 []) g' st2)
      st1 := by
  have hb0 := frame_region (d := st.data) hA hA0
  have hrdi1 : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hr : ({ r0 with fs := fs } : GRecs) = { r0 with fs := r0.fs ++ fs } := by rw [hfs0]; rfl
  -- the records' shape: the forms, then the others
  have hsplit : ∀ s, GAt { r0 with fs := fs } st1.data.dmem (fr0 m0) s →
      GAt r0 st1.data.dmem (fr0 m0) { s with forms := [] } ∧ s.forms.length = fs.length ∧
        (∀ i (h : i < fs.length) (h' : i < s.forms.length), FormAt st1.data.dmem (off (fr0 m0) fs[i].1) fs[i].2
          s.forms[i]) ∧
        s.blocks { r0 with fs := fs } = GShape.blocks r0 { s with forms := [] } ++ s.forms.flatMap formBlocks :=
    fun s hat => by
      rw [hr] at hat
      obtain ⟨hat0, hl, hts, hbs⟩ := GAt.split (rk := r0) hat
      simp only [hfs0, List.length_nil, List.take_zero, List.drop_zero] at hat0 hl hts hbs
      refine ⟨hat0, hl, hts, ?_⟩
      rw [hr]
      simpa [hfs0] using hbs
  refine Eventually.mono (g_callG (Sr := Sr) (l := dropFormsLabel) (B := B) (σs := []) (res := [])
    (padF := fun _ => []) (r := { r0 with fs := fs }) (rk := r0) (r' := r0) (ws := [])
    (Pc := fun σ s => DropFormsPre rt Sr σ (fs.map Prod.snd) s.forms)
    (Qc := fun σ s => DropFormsPost rt Sr σ s.forms)
    (fun σ s m hP => (hdrop σ _ s.forms m hP).mono fun _ h => .inl h) hSr hpre hA0 hB0 hAr hp10 hBr hAl
    hBal hBb hbn hA hm hpc hF (fun _ h => by cases h) hok hcv hrsp (fun _ _ _ h => by cases h) hrec2 hg (fun _ => rfl) (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_)
    (fun s hat => ?_) (Q := fun _ => True) (fun _ => trivial) rfl)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- `drop_glue`'s precondition
    obtain ⟨-, hl, hts, hbs⟩ := hsplit s hat
    let gone := s.forms.flatMap formBlocks
    have hL : ([] ++ (r0.rb g ++ s.blocks { r0 with fs := fs })).Perm
        (gone ++ (r0.rb g ++ GShape.blocks r0 { s with forms := [] })) := by
      rw [List.nil_append, hbs]
      refine List.perm_iff_count.mpr fun a => ?_
      simp only [gone, List.count_append]
      omega
    have hsub : ∀ x ∈ gone, x ∈ [] ++ (r0.rb g ++ s.blocks { r0 with fs := fs }) :=
      fun x hx => hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : gone.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    obtain ⟨-, hno, hlive, hdisj⟩ := frameArgs_of hpre hSr hrt hrsp1 hk0 (ws := [(o, 24 * fs.length)])
      (fun w hw' => by rw [List.mem_singleton] at hw'; subst hw'; exact hw) (List.pairwise_singleton _ _)
      (bl := gone) (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      (fun x hx => by
        obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
        exact formBlocks_pos ht) hbp
    have hfa : frameAreas m0 [(o, 24 * fs.length)] = [(reg st1.data .rdi, 24 * (fs.map Prod.snd).length)] := by
      simp [frameAreas, hrdi1]
    rw [hfa] at hno hdisj
    refine ⟨rtPre_callee_rtPre (pre_rt hpre) hSr hrsp1 hk0 hrt, hdf, by simpa using hrsi, by simpa using hl,
      fun i hi hi' => ?_, hlive, hno, hdisj⟩
    have hi0 : i < fs.length := by simpa using hi
    have := hts i hi0 hi'
    rw [ho i hi0, off] at this
    rw [hrdi1, Term.off_add]
    simpa using this
  · -- the call: the trees freed, the other records kept
    obtain ⟨hat0, -, -, hbs⟩ := hsplit s hat
    refine ⟨{ s with forms := [] }, s.forms.flatMap formBlocks, [], hat0, ?_, fun j hj b sz hb i hi => ?_,
      fun σ d2 ⟨σ', hpost, hlv, hdf2⟩ => ⟨σ', [], _, hpost, fun a h => .inr h, fun a h hn => absurd h hn,
        ⟨_, [], [], ⟨σ'.live, hlv, by simp⟩, by simp, by simp⟩, (fun b hb => by cases hb), hdf2,
        fun _ hsk => ⟨_, hsk, by simp⟩⟩⟩
    · rw [hbs, List.nil_append]
      exact List.perm_append_comm
    · obtain rfl := hborn j hj
      rw [h6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact GRecs.rb_born hi


end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
