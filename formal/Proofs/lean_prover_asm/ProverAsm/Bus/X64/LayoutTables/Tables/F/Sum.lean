module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Prod4
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W7
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.FormAdd

/-!
# `tables`' phase F: `store[0]`'s `Form::sum`

`store[0]` is `Form::sum` of `col(v3_0, 0)`, `prod(f_pc, v3_0, 0)`, `prod(f_fp, v3_0, 0)`, `prod(f_pc, pc, 2)` and
`prod(f_fp, fp, 0)`: five `add`s into the frame's 280 (`fB8_step` to `fT1_step`), the partial sums `sumF i`. Each step
moves the records its leaf copies (`GFacts.leafMv`), puts the accumulator and the element last (`GFacts.perm`) and
calls `add` (`g_formAdd`, `f_add`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- `store[0]`'s five forms, in the chain's order. -/
def store0F : List FormRs := [col 8 0, prod 5 8 0, prod 6 8 0, prod 5 0 2, prod 6 1 0]

/-- The sum of `store[0]`'s first `i` forms. -/
def sumF (i : Nat) : FormRs := FormRs.sum (store0F.take i)

/-- F's records while `store[0]` is summed and `store[1]` built: the sum at the frame's 280, the copy `add` reads at
200 and, once moved, `store[0]`'s sum at 56, of height `0` (`GRecs.hz`). -/
abbrev rFNs : GRecs := { rFN with hz := [280, 200, 56] }

/-- F's records after the first `add`: the first array's last two forms, the second's (`prod(f_pc, pc, 2)` at 528,
`prod(f_fp, fp, 0)` at 552), the sum at 280. -/
abbrev rS1 : GRecs :=
  { rFNs with fs := [(128, prod 5 8 0), (152, prod 6 8 0), (528, prod 5 0 2), (552, prod 6 1 0), (280, sumF 1)] }

abbrev rS2 : GRecs := { rFNs with fs := [(152, prod 6 8 0), (528, prod 5 0 2), (552, prod 6 1 0), (280, sumF 2)] }

abbrev rS3 : GRecs := { rFNs with fs := [(528, prod 5 0 2), (552, prod 6 1 0), (280, sumF 3)] }

abbrev rT1 : GRecs := { rFNs with fs := [(128, prod 6 1 0), (280, sumF 4)] }

abbrev rT2 : GRecs := { rFNs with fs := [(280, sumF 5)] }

/-- A sum has at most its forms' terms. -/
theorem FormRs.foldl_add_length_le : ∀ (l : List FormRs) (a : FormRs),
    (l.foldl FormRs.add a).terms.length ≤ a.terms.length + (l.map fun f => f.terms.length).sum
  | [], _ => by simp
  | f :: l, a => by
    have h1 := FormRs.foldl_add_length_le l (a.add f)
    have h2 := FormRs.add_length_le a f
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    omega

/-- A partial sum plus a form has at most eleven terms, the bound `HeightKept` asks of an `add` into a leaf. -/
theorem add_len {l : List FormRs} {f2 : FormRs} (h : (l.map fun f => f.terms.length).sum + f2.terms.length ≤ 11) :
    ((FormRs.sum l).add f2).terms.length ≤ 11 :=
  le_trans (FormRs.add_length_le _ _)
    (le_trans (Nat.add_le_add_right ((FormRs.foldl_add_length_le l {}).trans (Nat.zero_add _).le) _) h)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sa : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The first `add`**, from `fB8` to `fS1`: `prod(f_fp, fp, 0)`, built inline, a record at the frame's 552,
`prod(f_pc, pc, 2)` moved to 528, `Form::default()` at 200 plus `col(v3_0, 0)` (moved to 224) into 280. -/
theorem fB8_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fB8 (fun g d => GFacts rt σ0 m0 7 rFP [(g 48, 16), (g 49, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fS1
      (GFacts rt σ0 m0 7 rS1 []) g' st') st := by
  have hS : 2064 ≤ S := by unfold formAddStack at hSr; omega
  rw [show rS1 = { rFNs with fs := [(128, prod 5 8 0), (152, prod 6 8 0), (528, prod 5 0 2), (552, prod 6 1 0)] ++
    [(280, ({} : FormRs).add (col 8 0))] } from rfl]
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFB8 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := fB8_regs
  have hA0 : Std0 fB8 = true := by decide
  have hw := callOk2_within fB8_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have h11 : (fB8.regions g)[11]? = some (g 49, 544) := rfl
  have h10 : (fB8.regions g)[10]? = some (g 48, 16) := rfl
  have h6 : (fB8.regions g)[6]? = some (g 22, 624) := rfl
  have hb0 := frame_region (d := st.data) hA hA0
  have hF : GFacts rt σ0 m0 7 (rFP.reloc ρB8) [(g 48, 16), (g 49, 544)] g st1.data :=
    GFacts.leafMv hpre hS (hA.reP (P' := GFacts rt σ0 m0 7 rFP [(g 48, 16), (g 49, 544)]) hA.p) hA0 hm hw
      (fun {a} h => by
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
      · have hb' : (fB8.regions g)[11]? = some (b, sz) := hb
        rw [h11, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
          inLim_blk (hA.wf.noWrap 11 _ _ hb) h1 h2 (le_refl _)⟩) fB8_writes (by decide) ρB8 (movedOk2_of fB8_moved)
      (by decide)
  -- `prod(f_fp, fp, 0)`, inline: its form at the frame's 552, a record
  obtain ⟨h48, h48a⟩ := hA.p.2 (g 48, 16) (by simp)
  have h49 := (hA.p.2 (g 49, 544) (by simp)).1
  have hform := inline_form hA hm hb0 (o := 552) (by omega) (rk := 10) (rl := 11) (n := 2) h10 h11 (by decide)
    h48 h48a (ks := [.lit 1, .lit 6]) rfl fB8_inline fB8_len
  rw [show ([Sym.lit 1, .lit 6].map fun s => (s.eval (fB8.envAt k g st.data)).toNat) = [1, 6] from rfl,
    prod_term (a := 1) (b := 6) (by decide)] at hform
  have hform' : FormAt st1.data.dmem (off (fr0 m0) 552) (prod 6 1 0)
      (some (.mk (g 49) [(⟨2, g 48⟩, [1, 6], eNew 1 0 0)] [])) := by rw [off]; exact hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨2, g 48⟩, [1, 6], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 2)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 := GFacts.addForm hF (by
    rw [hfb, List.append_nil]
    exact List.Perm.swap _ _ []) hform'
  -- `Form::default()` at the frame's 200
  have hwe := List.all_eq_true.mp fB8_empty
  have e0 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 200) 0 :=
    usize_has hA hm (hwe ⟨0, 200, 8, .lit 0⟩ (by simp)) hb0 (by decide)
  have e16 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 216) 0 :=
    usize_has hA hm (hwe ⟨0, 216, 8, .lit 0⟩ (by simp)) hb0 (by decide)
  have hempty : FormAt st1.data.dmem (off (fr0 m0) 200) ({} : FormRs) none := by
    refine ⟨e0, ?_, rfl⟩
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e16
  have hF3 := GFacts.addForm (pad' := []) hF2 List.Perm.nil hempty
  -- the sum's height `0` (`Form::default()`'s root null), then that of the copy at 200 for the next `add`
  have hF4 : GFacts rt σ0 m0 7
      { rFN with hz := [280], fs := [(128, prod 5 8 0), (152, prod 6 8 0), (528, prod 5 0 2), (552, prod 6 1 0)] ++
        [(200, ({} : FormRs)), (224, col 8 0)] } [] g st1.data :=
    (GFacts.perm hF3 (List.perm_append_comm (l₁ := [(224, col 8 0)]))).setHz (by decide)
  refine Eventually.mono (g_formAdd (B := fS1) (n := 7) (padF := fun _ => []) (od := 280) (os := 200) (ox := 224)
      (f := {}) (f2 := col 8 0) (rk := { rFN with hz := [280], fs := [(128, prod 5 8 0), (152, prod 6 8 0),
      (528, prod 5 0 2), (552, prod 6 1 0)] }) hadd hSr hpre hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl
    (by decide) FormRs.empty_sorted hA hm hpc hF4 (fun s hat j hj b sz hb i hi => ?_) hrod (by decide) (by decide)
    fB8_call fB8_cov hr1 hr2 hr3 hr4 (by decide) (by decide)
    fun _ => ⟨.inr ⟨by rw [off]; exact e0, by decide⟩, le_trans (FormRs.add_length_le _ _) (by decide)⟩)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP (h.p.setHz (hz := [280, 200, 56]) (by decide))⟩
  -- the born regions: the result's buffer, and the inline form's two blocks, now the record's at 552
  have hj : j = 6 ∨ j = 10 ∨ j = 11 := by simpa [fB8, cutG] using hj
  obtain ⟨-, -, -, hl, hfs⟩ := hat
  have hf0 := (hfs 3 (by decide) (by rw [hl]; decide)).1
  have hin : ∀ x ∈ [(g 49, 544), (g 48, 8 * 2)], ∀ i < x.2,
      InRegions ([] ++ (g 22, 624) :: s.blocks { rFN with hz := [280], fs := [(128, prod 5 8 0), (152, prod 6 8 0),
        (528, prod 5 0 2), (552, prod 6 1 0)] }) (x.1 + BitVec.ofNat 64 i) := fun x hx i hi => by
    obtain ⟨y, hy, hya⟩ := FormAt.leaf_bytes hform' h49 (by decide) hf0 x hx i hi
    refine ⟨y, List.mem_cons_of_mem _ ?_, hya⟩
    simp only [GShape.blocks, List.mem_append, List.mem_flatMap]
    exact .inr ⟨_, List.getElem_mem _, hy⟩
  rcases hj with rfl | rfl | rfl
  · rw [h6, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, List.mem_cons_self, inRange_add hi⟩
  · rw [h10, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hin (g 48, 8 * 2) (List.mem_cons_of_mem _ List.mem_cons_self) i hi
  · rw [h11, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hin (g 49, 544) List.mem_cons_self i hi

/-- **An `add`** from a cut `A` of F (no blocks being filled) whose leaf moves the forms `fs` by `ρ` (the sum
and the element to the frame's `os` and `ox`) and leaves the other records `r0` alone: the moved forms a permutation
of `fsk`'s, the sum `f` and the element `f2`, whose sum is at `od` at `B`. -/
theorem f_add (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf)
    (hBr : B.rs = A.rs.take 10)
    (hAl : LabsOk A = true) (hBal : B.aliases = []) (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    (hd : DirtyG A = true) (hl : LimG A [(0, 0, 2064)] = true)
    {r0 : GRecs} {fs fsk : List (Nat × FormRs)} {f f2 : FormRs} {od os ox : Nat} (hfs : f.Sorted) (ρ : Nat → Nat)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A (GFacts rt σ0 m0 7 { r0 with fs := fs } []) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call formAddLabel B.i))
    (hbl : ∀ s, GAt { r0 with fs := fsk } st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz,
      (A.regions g)[j]? = some (b, sz) → ∀ i < sz,
        InRegions ([] ++ (r0.rb g ++ s.blocks { r0 with fs := fsk })) (b + BitVec.ofNat 64 i))
    (hun : ((({ r0 with fs := [] } : GRecs).recs).all fun q => untouched Sy 0 q.1 q.2) = true)
    (hmvB : ((fs.map Prod.fst).all fun o => movedOk2 A Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 2064 ∧ ρ q.1 + 24 ≤ 2064)
    (hperm : (fs.map fun q => (ρ q.1, q.2)).Perm (fsk ++ [(os, f), (ox, f2)]))
    (hok : callOk2 [] [] [] A B 10 Sy [(0, 0, 2064)] (addWAt od os ox) [] = true)
    (hcv : (A.dirty ++ [(0, 0, 2064)] ++ addWAt od os ox).all (coveredP [] (exOf [] []) A B 10) = true)
    (hregs : AddRegsAt od os ox Sy)
    (hw : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(od, 24), (os, 24), (ox, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrec : ∀ q ∈ ({ r0 with fs := fsk } : GRecs).recs, ∀ w ∈ [(od, 24), (os, 24), (ox, 24)],
      q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fsk } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (h2072 : ∀ q ∈ ({ r0 with fs := [] } : GRecs).recs, q.1 + q.2 ≤ 2072 := by decide)
    (hz : ∀ q ∈ fs, ρ q.1 ∈ r0.hz → q.1 ∈ r0.hz := by decide)
    (hzd : od ∈ r0.hz → os ∈ r0.hz ∧ (f.add f2).terms.length ≤ 11 := by intro h; exact absurd h (by decide)) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 7 { r0 with fs := fsk ++ [(od, f.add f2)] } []) g' st2) st1 := by
  have hS : 2064 ≤ S := by unfold formAddStack at hSr; omega
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hregs
  have hw' := callOk2_within hok
  have hrod := rod_leaf hpre hS hA hA0 hd hm hw' hl
  have hF := GFacts.leafMv (r := { r0 with fs := fs }) hpre hS hA hA0 hm hw' (fun h => .inl h) hun h2072 ρ
    hmvB hfr hz
  exact g_formAdd (rk := { r0 with fs := fsk }) hadd hSr hpre hA0 hB0 hAr (le_refl _) hBr hAl hBal hBb hbn hfs hA
    hm hpc (GFacts.perm hF hperm) hbl hrod hw hwp hok hcv hr1 hr2 hr3 hr4 hrec hrec2
    fun h => ⟨.inl (hzd h).1, (hzd h).2⟩

/-- **The second `add`**, from `fS1` to `fS2`: `prod(f_pc, v3_0, 0)`. -/
theorem fS1_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fS1 (GFacts rt σ0 m0 7 rS1 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fS2
      (GFacts rt σ0 m0 7 rS2 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFS1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  rw [show rS2 = { rFNs with fs := [(152, prod 6 8 0), (528, prod 5 0 2), (552, prod 6 1 0)] ++
    [(280, (sumF 1).add (prod 5 8 0))] } from rfl]
  exact f_add (r0 := rFNs) hadd hSr hpre (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (FormRs.sum_sorted _) (ρS 128) hA hm hpc (fun s _ => cutG_born (by simp) (by simp [blksAt])) fS1_writes
    (movedOk2_of fS1_moved) (by decide) (List.perm_append_comm (l₁ := [(224, prod 5 8 0)])) fS1_call fS1_cov fS1_regs
    (by decide) (by decide) (by decide) (by decide)
    (hzd := fun _ => ⟨by decide, add_len (by decide)⟩)

/-- **The third `add`**, from `fS2` to `fS3`: `prod(f_fp, v3_0, 0)`. -/
theorem fS2_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fS2 (GFacts rt σ0 m0 7 rS2 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fS3
      (GFacts rt σ0 m0 7 rS3 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFS2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  rw [show rS3 = { rFNs with fs := [(528, prod 5 0 2), (552, prod 6 1 0)] ++
    [(280, (sumF 2).add (prod 6 8 0))] } from rfl]
  exact f_add (r0 := rFNs) hadd hSr hpre (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (FormRs.sum_sorted _) (ρS 152) hA hm hpc (fun s _ => cutG_born (by simp) (by simp [blksAt])) fS2_writes
    (movedOk2_of fS2_moved) (by decide) (List.perm_append_comm (l₁ := [(224, prod 6 8 0)])) fS2_call fS2_cov fS2_regs
    (by decide) (by decide) (by decide) (by decide)
    (hzd := fun _ => ⟨by decide, add_len (by decide)⟩)

/-- **The fourth `add`**, from `fS3` to `fT1`: the second array's forms moved to 104 and 128, `prod(f_pc, pc, 2)`. -/
theorem fS3_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fS3 (GFacts rt σ0 m0 7 rS3 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fT1
      (GFacts rt σ0 m0 7 rT1 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFS3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  rw [show rT1 = { rFNs with fs := [(128, prod 6 1 0)] ++ [(280, (sumF 3).add (prod 5 0 2))] } from rfl]
  exact f_add (r0 := rFNs) hadd hSr hpre (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (FormRs.sum_sorted _) ρS3 hA hm hpc (fun s _ => cutG_born (by simp) (by simp [blksAt])) fS3_writes
    (movedOk2_of fS3_moved) (by decide) (List.perm_append_comm (l₁ := [(224, prod 5 0 2)])) fS3_call fS3_cov fS3_regs
    (by decide) (by decide) (by decide) (by decide)
    (hzd := fun _ => ⟨by decide, add_len (by decide)⟩)

/-- **The fifth `add`**, from `fT1` to `fT2`: `prod(f_fp, fp, 0)`; the sum of all five at 280. -/
theorem fT1_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fT1 (GFacts rt σ0 m0 7 rT1 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fT2
      (GFacts rt σ0 m0 7 rT2 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFT1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  rw [show rT2 = { rFNs with fs := [] ++ [(280, (sumF 4).add (prod 6 1 0))] } from rfl]
  exact f_add (r0 := rFNs) hadd hSr hpre (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (FormRs.sum_sorted _) (ρS 128) hA hm hpc (fun s _ => cutG_born (by simp) (by simp [blksAt])) fT1_writes
    (movedOk2_of fT1_moved) (by decide) (List.perm_append_comm (l₁ := [(224, prod 6 1 0)])) fT1_call fT1_cov fT1_regs
    (by decide) (by decide) (by decide) (by decide)
    (hzd := fun _ => ⟨by decide, add_len (by decide)⟩)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
