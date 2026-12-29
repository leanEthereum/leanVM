module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Pre
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Kit

/-!
# `tables`' phase G: `<Form as Add>::add` of the last two records

Each `add` of G takes the last two forms on the frame, records of G, and writes their sum on the frame
(`g_formAdd`): `g_callG`, the two forms' blocks the ones it takes. `GAt.pop2` splits the two records off.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- A list of `n + 2` elements: `n` of them, then two. -/
theorem List.split_two {α : Type _} {l : List α} {n : Nat} (h : l.length = n + 2) :
    ∃ l0 x y, l = l0 ++ [x, y] ∧ l0.length = n := by
  have h2 : (l.drop n).length = 2 := by simp [h]
  obtain ⟨x, y, he⟩ := List.length_eq_two.mp h2
  exact ⟨l.take n, x, y, by rw [← he, List.take_append_drop], by simp [h]⟩

/-- `entryAdd` adds at most one entry. -/
theorem entryAdd_length_le : ∀ (ts : List (List Nat × E)) (m : List Nat) (v : E),
    (entryAdd ts m v).length ≤ ts.length + 1
  | [], _, _ => by simp [entryAdd]
  | (m', c) :: rest, m, v => by
    have ih := entryAdd_length_le rest m v
    simp only [entryAdd]
    split <;> simp only [List.length_cons] <;> omega

/-- A sum has at most the two forms' terms. -/
theorem FormRs.add_length_le : ∀ f g : FormRs, (f.add g).terms.length ≤ f.terms.length + g.terms.length
  | ⟨fs⟩, ⟨gs⟩ => by
    show (gs.foldl (fun acc t ↦ entryAdd acc t.1 (1 * t.2)) fs).length ≤ fs.length + gs.length
    induction gs generalizing fs with
    | nil => simp
    | cons t rest ih =>
      have h1 := ih (entryAdd fs t.1 (1 * t.2))
      have h2 := entryAdd_length_le fs t.1 (1 * t.2)
      simp only [List.foldl_cons, List.length_cons]
      omega

/-- **G's last two forms split off its records**: the records before, the two forms, and the blocks; the other
records' shapes unchanged. -/
theorem GAt.pop2 {rk : GRecs} {a b : Nat × FormRs} {d : DataMem} {fr : BitVec 64} {s : GShape}
    (h : GAt { rk with fs := rk.fs ++ [a, b] } d fr s) :
    ∃ s0 t0 t1, GAt rk d fr s0 ∧ FormAt d (off fr a.1) a.2 t0 ∧ FormAt d (off fr b.1) b.2 t1 ∧
      s.forms = s0.forms ++ [t0, t1] ∧ s0.forms.length = rk.fs.length ∧
      GShape.blocks { rk with fs := rk.fs ++ [a, b] } s = GShape.blocks rk s0 ++ (formBlocks t0 ++ formBlocks t1) ∧
      (a.1 ∈ rk.hz → HeightsAt d (off fr a.1) 1 0) ∧ s0.fl = s.fl := by
  obtain ⟨t, cols, names, fl, forms, vecs⟩ := s
  obtain ⟨ht, hc, hfl, hl, hfs⟩ := h
  simp only [List.length_append, List.length_cons, List.length_nil] at hl hfs
  obtain ⟨l0, t0, t1, rfl, hl0⟩ := List.split_two hl
  have hn : rk.fs.length < (l0 ++ [t0, t1]).length := by simp [hl0]
  have ha := hfs rk.fs.length (by simp) (by simp; omega)
  simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
    List.getElem_append_right (show l0.length ≤ rk.fs.length by omega), hl0] at ha
  refine ⟨⟨t, cols, names, fl, l0, vecs⟩, t0, t1, ⟨ht, hc, hfl, hl0, fun i hi hi' => ?_⟩, ha.1, ?_, rfl, hl0,
    by simp [GShape.blocks, List.flatMap_append, List.append_assoc], ha.2, rfl⟩
  · have := hfs i (by simp; omega) (by simp; omega)
    simp only [List.getElem_append_left hi, List.getElem_append_left hi'] at this
    exact this
  · have := hfs (rk.fs.length + 1) (by simp) (by simp; omega)
    simp only [List.getElem_append_right (show rk.fs.length ≤ rk.fs.length + 1 by omega),
      List.getElem_append_right (show l0.length ≤ rk.fs.length + 1 by omega), hl0, Nat.add_sub_cancel_left,
      List.getElem_cons_succ, List.getElem_cons_zero] at this
    exact this.1

section
variable [Host] {k : Nat} {rt : Runtime} {S Sa : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`<Form as Add>::add` of G's last two records** `f` (sorted, at the frame's `os`) and `f2` (at `ox`), from a cut
`A` of G to `B`, which keeps `A`'s first `p` regions, the blocks the code is filling `padF g`, and may name values of
the leaf as ghosts (`σs`): their sum a record at the frame's `od`, of height `0` if `od` is one of `hz` (then so is
`os`, or `os`'s root is null and `f2` has terms; and the sum has at most eleven terms). -/
theorem g_formAdd (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) {p : Nat}
    (hp10 : 10 ≤ p) (hBr : B.rs = A.rs.take p) (hAl : LabsOk A = true) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {rk : GRecs} {od os ox : Nat} {f f2 : FormRs}
    (hfs : f.Sorted) {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call formAddLabel B.i))
    (hF : GFacts rt σ0 m0 n { rk with fs := rk.fs ++ [(os, f), (ox, f2)] } (padF g) g st1.data)
    (hbl : ∀ s, GAt rk st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (padF g ++ (rk.rb g ++ s.blocks rk)) (b + BitVec.ofNat 64 i))
    (hrod : ∀ a, Rod σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a)
    (hw : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(od, 24), (os, 24), (ox, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {lim : List (Nat × Nat × Nat)} {σs : List (Nat × Sym)}
    (hok : callOk2 σs [] [] A B p Sy lim
      ([(od, 24), (os, 24), (ox, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ [(od, 24), (os, 24), (ox, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP σs (exOf [] []) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 od))
    (hrsi : Sy.reg .rsi = some (.ptr 0 os)) (hrdx : Sy.reg .rdx = some (.ptr 0 ox))
    (hrec : ∀ q ∈ rk.recs, ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ rk.recs, q.1 + q.2 ≤ 2072)
    (hzd : od ∈ rk.hz → (os ∈ rk.hz ∨ UsizeAt st1.data.dmem (off (fr0 m0) os) 0 ∧ f2.terms ≠ []) ∧
      (f.add f2).terms.length ≤ 11 := by intro h; exact absurd h (by decide))
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC σs [] [] (A.envAt k g st.data) d2 j = g j := by exact fun _ _ _ => rfl)
    (hpad : ∀ d2, padF (gC σs [] [] (A.envAt k g st.data) d2) = padF g := by exact fun _ => rfl) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 n { rk with fs := rk.fs ++ [(od, f.add f2)] } (padF g')) g' st2) st1 := by
  have hb0 := frame_region (d := st.data) hA hA0
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 o := fun r o hr => by
    rw [show reg st1.data r = _ from hm.regs r _ hr]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrdi1 := hreg .rdi od hrdi
  have hrsi1 := hreg .rsi os hrsi
  have hrdx1 := hreg .rdx ox hrdx
  have hget : ∀ {s : GShape} {s0 : GShape} {t0 t1 : Option Node}, s.forms = s0.forms ++ [t0, t1] →
      s0.forms.length = rk.fs.length →
      s.forms.getD rk.fs.length none = t0 ∧ s.forms.getD (rk.fs.length + 1) none = t1 := fun hst hl0 => by
    rw [hst, ← hl0]
    simp
  refine Eventually.mono (g_callG (Sr := formAddStack Sa) (l := formAddLabel) (B := B) (σs := σs) (res := [])
    (padF := padF) (rk := rk) (r' := { rk with fs := rk.fs ++ [(od, f.add f2)] })
    (ws := [(od, 24), (os, 24), (ox, 24)])
    (Pc := fun σ s => FormAddPre rt (formAddStack Sa) σ f f2 (s.forms.getD rk.fs.length none)
      (s.forms.getD (rk.fs.length + 1) none))
    (Qc := fun σ s => FormAddPost rt (formAddStack Sa) σ f f2 (s.forms.getD rk.fs.length none)
      (s.forms.getD (rk.fs.length + 1) none))
    (fun σ s => hadd _ σ _ _ _ _ le_rfl) hSr hpre hA0 hB0 hAr hp10 hBr hAl hBal hBb hbn hA hm hpc hF
    (fun w hw' => (hw w hw').2.1) hok hcv hrsp hrec hrec2 hg hpad
    (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) (fun s hat => ?_) (Q := fun _ => True) fun _ => trivial)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- `add`'s precondition
    obtain ⟨s0, t0, t1, -, hf0, hf1, hst, hl0, hbs, -⟩ := hat.pop2
    obtain ⟨e0, e1⟩ := hget hst hl0
    have hsub : ∀ x ∈ formBlocks t0 ++ formBlocks t1, x ∈ padF g ++ (rk.rb g ++
        GShape.blocks { rk with fs := rk.fs ++ [(os, f), (ox, f2)] } s) := fun x hx => by
      rw [hbs]
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hx))
    have hsl : (formBlocks t0 ++ formBlocks t1).Sublist
        (padF g ++ (rk.rb g ++ GShape.blocks { rk with fs := rk.fs ++ [(os, f), (ox, f2)] } s)) := by
      rw [hbs]
      exact ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).trans
        (List.sublist_append_right _ _)
    show FormAddPre rt (formAddStack Sa) σ f f2 (s.forms.getD rk.fs.length none)
      (s.forms.getD (rk.fs.length + 1) none) st1.data
    rw [e0, e1]
    exact formAddPre_of hpre hSr hrt hrsp1 hk0 hdf hrod hw hwp hrdi1 hrsi1 hrdx1 hf0 hfs hf1
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      ((live_pairwise hrt hperm).sublist hsl)
  · -- the call takes the two forms' blocks and leaves the other records
    obtain ⟨s0, t0, t1, hat0, -, -, hst, hl0, hbs, hz0, -⟩ := hat.pop2
    obtain ⟨e0, e1⟩ := hget hst hl0
    refine ⟨s0, formBlocks t0 ++ formBlocks t1, [], hat0, by rw [hbs]; exact List.perm_append_comm,
      hbl s0 hat0, fun σ d2 hq => ?_⟩
    · beta_reduce at hq
      rw [e0, e1] at hq
      obtain ⟨σ', n', hpost, hform, hswap, hhand, -, hht, -, hno, hdf2, hhk⟩ := hq
      refine ⟨σ', formBlocks n', _, hpost, fun a h => ?_, fun a h hg => ?_,
        ⟨_, _, [], hswap, by rw [List.append_nil], by rw [List.append_nil]⟩,
        fun b hb i hi => ((hhand b hb).2.2 i hi).1, hdf2, hhk, fun _ hat2 => ?_⟩
      · rcases h with h | h | h | h
        · exact .inl ⟨(od, 24), List.mem_cons_self, by rw [← hrdi1]; exact h⟩
        · exact .inl ⟨(os, 24), List.mem_cons_of_mem _ List.mem_cons_self, by rw [← hrsi1]; exact h⟩
        · exact .inl ⟨(ox, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            by rw [← hrdx1]; exact h⟩
        · exact .inr h
      · rcases h with h | h | h | h
        · exact hno a ⟨(reg st1.data .rdi, 24), List.mem_cons_self, h⟩
        · exact hno a ⟨(reg st1.data .rsi, 24), List.mem_cons_of_mem _ List.mem_cons_self, h⟩
        · exact hno a ⟨(reg st1.data .rdx, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
        · exact absurd h hg
      · obtain ⟨h1, h2⟩ := hat2.push (o := od) (by rw [off, ← hrdi1]; exact hform) fun hd => by
          obtain ⟨hs, hl⟩ := hzd hd
          have := hht (hs.imp (fun hs => by rw [hrsi1]; exact hz0 hs) fun h => by rw [hrsi1, ← off]; exact h) hl
          rwa [hrdi1] at this
        exact ⟨_, h1, h2 ▸ List.perm_append_comm⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
