module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.OpsVec

/-!
# `tables`' phases G and F: dropping forms on the frame

`drop_glue::<[Form]>` of forms the frame holds at consecutive offsets frees their trees and writes nothing of the
caller's: `g_dropForms`, `g_callG` with the forms' trees taken and no record written.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`drop_glue::<[Form]>` of the forms `fs`**, the records `r0` (no other form) and the forms at the frame's `o`,
`o + 24`, …, from a cut `A` of G (no blocks besides the result's buffer) to `B`: the forms' trees freed, the other
records kept. -/
theorem g_dropForms (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf)
    (hBr : B.rs = A.rs.take 10)
    (hAl : LabsOk A = true) (hBal : B.aliases = []) (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    (hborn : ∀ j ∈ A.born, j = 6) {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r0 : GRecs}
    (h6 : ∀ g, (A.regions g)[6]? = some (g 22, rbSize r0.buf)) (hfs0 : r0.fs = [])
    {fs : List (Nat × FormRs)} {o : Nat} (ho : ∀ i (h : i < fs.length), fs[i].1 = o + 24 * i)
    (hw : 8 ≤ o ∧ o + 24 * fs.length ≤ 2064 ∧ 0 < 24 * fs.length)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
        (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call dropFormsLabel B.i))
    (hF : GFacts rt σ0 m0 n { r0 with fs := fs } [] g st1.data) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B 10 Sy lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP [] (exOf [] []) A B 10) = true)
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
    (fun σ s m hP => (hdrop σ _ s.forms m hP).mono fun _ h => .inl h) hSr hpre hA0 hB0 hAr (le_refl _) hBr hAl
    hBal hBb hbn hA hm hpc hF (fun _ h => by cases h) hok hcv hrsp (fun _ _ _ h => by cases h) hrec2 hg (fun _ => rfl)
        (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_)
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
    refine ⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp1 hk0 hrt, hdf, by simpa using hrsi, by simpa using hl,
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
        ⟨_, [], [], ⟨σ'.live, hlv, by simp⟩, by simp, by simp⟩, (fun b hb => by cases hb), hdf2.1, hdf2.2,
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
