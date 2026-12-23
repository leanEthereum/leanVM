module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Prod2
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W5
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Prod1

/-!
# `tables`' phase F: `store[0]`'s forms an array, `prod(f_pc, pc, 2)`

From `fB6` the leaf fills `prod(f_fp, v3_0, 0)`'s leaf, moves `col(v3_0, 0)` and `prod(f_pc, v3_0, 0)` into the array
at the frame's 104 and 128 (`GFacts.leafMv`; the copy into 104 overwrites the source at 88), writes the third form at
152, which becomes a record (`inline_form`, `GFacts.addForm`), and calls `prod(f_pc, pc, 2)` into the frame's 200
(`fB6_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- Where `fB6`'s leaf moves the forms: `col(v3_0, 0)` from 200 to 104, `prod(f_pc, v3_0, 0)` from 88 to 128. -/
def ρB6 (o : Nat) : Nat := if o = 200 then 104 else if o = 88 then 128 else o

/-- F's records once `store[0]`'s three forms are the array at the frame's 104, 128, 152. -/
abbrev rFA : GRecs := { rFN with fs := [(104, col 8 0), (128, prod 5 8 0), (152, prod 6 8 0)] }

/-- F's records at `fP`: the array, `prod(f_pc, pc, 2)` at the frame's 200. -/
abbrev rFP : GRecs := { rFA with fs := rFA.fs ++ [(200, prod 5 0 2)] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`prod(f_pc, pc, 2)`**, from `fB6` to `fP`: the array of `store[0]`'s forms, the third built inline, records at
the frame's 104, 128 and 152, then the call's result at the frame's 200. -/
theorem fB6_step (hp : Placed code k) (hprod : ProdSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fB6 (fun g d => GFacts rt σ0 m0 7 rFD2 [(g 48, 16), (g 49, 544)] g d ∧ Key2 6 8 g) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fP
      (GFacts rt σ0 m0 7 rFP []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFB6 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := fB6_regs
  have hA0 : Std0 fB6 = true := by decide
  have hw := callOk2_within fB6_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have h11 : (fB6.regions g)[11]? = some (g 49, 544) := rfl
  have h10 : (fB6.regions g)[10]? = some (g 48, 16) := rfl
  have h6 : (fB6.regions g)[6]? = some (g 22, 624) := rfl
  have hb0 := frame_region (d := st.data) hA hA0
  -- the two forms moved into the array
  have hcopy : ∀ {os od : Nat}, os + 24 ≤ 2064 → od + 24 ≤ 2064 → copied wFB6.S0 0 od 0 os 3 = true →
      Same st.data.dmem st1.data.dmem (off (fr0 m0) os) (off (fr0 m0) od) 24 := by
    intro os od hos hod hcp
    have hmap : Mapped (fB6.envAt k g st.data).mem0
        ((fB6.envAt k g st.data).base 0 + BitVec.ofNat 64 os) (8 * 3) := fun j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have hs := copy_same hm hb0 (od := od) (by omega) hcp hmap
    rw [Env.base_eq hb0] at hs
    exact hs
  have hF : GFacts rt σ0 m0 7 (rFD2.reloc ρB6) [(g 48, 16), (g 49, 544)] g st1.data :=
    GFacts.leafMv hpre hS (hA.reP hA.p.1) hA0 hm hw (fun {a} h => by
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
      · have hb' : (fB6.regions g)[11]? = some (b, sz) := hb
        rw [h11, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
          inLim_blk (hA.wf.noWrap 11 _ _ hb) h1 h2 (le_refl _)⟩) fB6_writes (by decide) ρB6
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hcopy (os := 200) (od := 104) (by omega) (by omega) fB6_moved.1
        · exact hcopy (os := 88) (od := 128) (by omega) (by omega) fB6_moved.2) (by decide)
  -- `prod(f_fp, v3_0, 0)`, inline: its form at the frame's 152, a record
  obtain ⟨h48, h48a⟩ := hA.p.1.2 (g 48, 16) (by simp)
  have h49 := (hA.p.1.2 (g 49, 544) (by simp)).1
  have hform := inline_form hA hm hb0 (o := 152) (by omega) (rk := 10) (rl := 11) (n := 2) h10 h11 (by decide)
    h48 h48a (ks := [.var 50, .var 51]) rfl fB6_inline fB6_len
  have hks : ([Sym.var 50, .var 51].map fun s => (s.eval (fB6.envAt k g st.data)).toNat) = [6, 8] := by
    show [(g 50).toNat, (g 51).toNat] = [6, 8]
    rw [hA.p.2.1, hA.p.2.2]
    rfl
  rw [hks, prod_term (a := 6) (b := 8) (by decide), show prod 8 6 0 = prod 6 8 0 from rfl] at hform
  have hform' : FormAt st1.data.dmem (off (fr0 m0) 152) (prod 6 8 0)
      (some (.mk (g 49) [(⟨2, g 48⟩, [6, 8], eNew 1 0 0)] [])) := by rw [off]; exact hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨2, g 48⟩, [6, 8], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 2)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 7 rFA [] g st1.data := GFacts.addForm (r := rFD2.reloc ρB6) hF (by
    rw [hfb, List.append_nil]
    exact List.Perm.swap _ _ []) hform'
  -- the call
  have hrdi : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 200 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hr2]
    show (fB6.envAt k g st.data).base 0 + BitVec.ofInt 64 ((200 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrsi : (reg st1.data .rsi).toNat = 5 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    rfl
  have hrdx : (reg st1.data .rdx).toNat = 0 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    rfl
  have hrcx : (reg st1.data .rcx).toNat = 2 := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hr5]
    rfl
  refine Eventually.mono (g_call (Sr := Sr) (l := prodLabel) (B := fP) (σs := []) (res := [])
    (padF := fun _ => []) (r := rFA) (r' := rFP)
    (Pc := fun σ => ProdPre rt Sr σ) (Qc := fun σ => ProdPost rt Sr σ) hprod hSr hpre
    hA0 (by decide) rfl (p := 10) (by decide) rfl rfl rfl rfl (by decide) hA hm hpc hF2
    (fun s hat j hj b sz hb i hi => ?_) (o := 200) (by omega) fB6_call (by decide) hr1 hr2 (by decide) (by decide)
    (fun _ _ _ => rfl) (fun _ => rfl)
    (fun σ s hrt _ _ _ hrsp hk0 hdf _ => prodPre_of hpre hSr hrt hrsp hk0 hdf hrod (by omega) (by omega) hrdi)
    (fun σ s d2 ⟨σ', t, hpost, hform, hNB, hno, hdf2⟩ => ⟨σ', _, hpost, hno, hNB, hdf2, fun hat => ?_⟩)
    (Q := fun _ => True) fun _ => trivial) fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- the born regions: the result's buffer, and the inline form's two blocks, now the record's at 152
    have hj : j = 6 ∨ j = 10 ∨ j = 11 := by simpa [fB6, cutG] using hj
    obtain ⟨-, -, -, hl, hfs⟩ := hat
    have hf0 := (hfs 2 (by decide) (by rw [hl]; decide)).1
    have hin : ∀ x ∈ [(g 49, 544), (g 48, 8 * 2)], ∀ i < x.2,
        InRegions ([] ++ (g 22, 624) :: s.blocks rFA) (x.1 + BitVec.ofNat 64 i) := fun x hx i hi => by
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
  · -- the result, a record
    rw [hrsi, hrdx, hrcx, hrdi] at hform
    exact push_new hat (by rw [off]; exact hform)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
