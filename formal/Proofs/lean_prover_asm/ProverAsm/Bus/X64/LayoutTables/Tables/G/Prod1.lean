module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Pre
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Inline

/-!
# `tables`' phase G: `prod(b, pc, 1)`

From `gB2` the leaf fills the leaf of `prod(b, v_pc, 0)` (region 11, its key region 10) and its `Form` at the frame's
200, which becomes a record (`inline_form`, `GFacts.addForm`), and calls `prod(b, pc, 1)` into the frame's 408
(`gB2_step`). `gP` drops the two regions: their blocks are the record's.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- G's records once `prod(b, v_pc, 0)`, built inline, is one: at the frame's 200. -/
abbrev rF : GRecs := { rJ with fs := [(200, prod 13 6 0)] }

/-- G's records at `gP`: JUMP's columns, its empty `Flushes`, `prod(b, v_pc, 0)` at the frame's 200 and
`prod(b, pc, 1)` at the frame's 408. -/
abbrev rP : GRecs := { rJ with fs := [(200, prod 13 6 0), (408, prod 13 0 1)] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

omit [Host] in
/-- **A callee's form pushed on G's records** (`g_call`'s `hQ`): the call's new blocks the tree's. -/
theorem push_new {r : GRecs} {d : DataMem} {s : GShape} (h : GAt r d (fr0 m0) s) {o : Nat} {f : FormRs} {t : Node}
    (hf : FormAt d (off (fr0 m0) o) f (some t))
    (hz : o ∈ r.hz → HeightsAt d (off (fr0 m0) o) 1 0 := by intro h; exact absurd h (by decide)) :
    ∃ s', GAt { r with fs := r.fs ++ [(o, f)] } d (fr0 m0) s' ∧
      (GShape.blocks { r with fs := r.fs ++ [(o, f)] } s').Perm (t.blocks ++ s.blocks r) := by
  obtain ⟨h1, h2⟩ := h.push hf hz
  exact ⟨_, h1, by rw [h2]; exact List.perm_append_comm⟩

omit [Host] in
/-- A one-term form as an inline leaf holds it: the key `[a, b]`, `a ≤ b`, the value `E::ONE`, is `prod(b, a, 0)`. -/
theorem prod_term {a b : Nat} (h : a ≤ b) : FormRs.term [a, b] (eNew 1 0 0) = prod b a 0 := by
  show _ = FormRs.term [min b a, max b a] (gpowRs 0)
  rw [← Term.one_eq_gpow0, Nat.min_eq_right h, Nat.max_eq_left h]
  rfl

/-- **`prod(b, pc, 1)`**, from `gB2` to `gP`: `prod(b, v_pc, 0)`, built inline, a record at the frame's 200, then
the call's result at the frame's 408. -/
theorem gB2_step (hp : Placed code k) (hprod : ProdSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gB2 (fun g d => GFacts rt σ0 m0 14 rJ [(g 48, 16), (g 49, 544)] g d ∧ Key2 6 13 g) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gP
      (GFacts rt σ0 m0 14 rP []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := gB2_regs
  have hA0 : Std0 gB2 = true := by decide
  have hw := callOk2_within gB2_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rJ.recs.all fun q => untouched wGB2.S0 0 q.1 q.2) = true := gB2_writes
  have h11 : (gB2.regions g)[11]? = some (g 49, 544) := rfl
  have h10 : (gB2.regions g)[10]? = some (g 48, 16) := rfl
  have h6 : (gB2.regions g)[6]? = some (g 22, 624) := rfl
  have hF := GFacts.leaf hpre hS (hA.reP hA.p.1) hA0 hm hw (fun {a} h => by
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
      · have hb' : (gB2.regions g)[11]? = some (b, sz) := hb
        rw [h11, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
          inLim_blk (hA.wf.noWrap 11 _ _ hb) h1 h2 (le_refl _)⟩) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  -- `prod(b, v_pc, 0)`, inline: its form at the frame's 200, a record
  obtain ⟨h48, h48a⟩ := hA.p.1.2 (g 48, 16) (by simp)
  have h49 := (hA.p.1.2 (g 49, 544) (by simp)).1
  have hform := inline_form hA hm hb0 (o := 200) (by omega) (rk := 10) (rl := 11) (n := 2) h10 h11 (by decide)
    h48 h48a (ks := [.var 50, .var 51]) rfl gB2_inline gB2_len
  have hks : ([Sym.var 50, .var 51].map fun s => (s.eval (gB2.envAt k g st.data)).toNat) = [6, 13] := by
    show [(g 50).toNat, (g 51).toNat] = [6, 13]
    rw [hA.p.2.1, hA.p.2.2]
    rfl
  rw [hks, prod_term (a := 6) (b := 13) (by decide)] at hform
  have hform' : FormAt st1.data.dmem (off (fr0 m0) 200) (prod 13 6 0)
      (some (.mk (g 49) [(⟨2, g 48⟩, [6, 13], eNew 1 0 0)] [])) := by rw [off]; exact hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨2, g 48⟩, [6, 13], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 2)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 14 rF [] g st1.data := GFacts.addForm hF (by
    rw [hfb, List.append_nil]
    exact List.Perm.swap _ _ []) hform'
  -- the call
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrdi : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 408 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hr2]
    show (gB2.envAt k g st.data).base 0 + BitVec.ofInt 64 ((408 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrsi : (reg st1.data .rsi).toNat = 13 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    show (g 39).toNat = 13
    rw [show g 39 = 13 from hA.p.1.1.2.1.2 8 (by omega)]
    rfl
  have hrdx : (reg st1.data .rdx).toNat = 0 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 31).toNat = 0
    rw [show g 31 = 0 from hA.p.1.1.2.1.2 0 (by omega)]
    rfl
  have hrcx : (reg st1.data .rcx).toNat = 1 := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hr5]
    rfl
  refine Eventually.mono (g_call (Sr := Sr) (l := prodLabel) (B := gP) (σs := []) (res := [])
    (padF := fun _ => []) (r := rF) (r' := rP)
    (Pc := fun σ => ProdPre rt Sr σ) (Qc := fun σ => ProdPost rt Sr σ) hprod hSr hpre
    hA0 (by decide) rfl (p := 10) (by decide) rfl rfl rfl rfl (by decide) hA hm hpc hF2
    (fun s hat j hj b sz hb i hi => ?_) (o := 408) (by omega) gB2_call (by decide) hr1 hr2 (by decide) (by decide)
    (fun _ _ _ => rfl) (fun _ => rfl)
    (fun σ s hrt _ _ _ hrsp hk0 hdf _ => prodPre_of hpre hSr hrt hrsp hk0 hdf hrod (by omega) (by omega) hrdi)
    (fun σ s d2 ⟨σ', t, hpost, hform, hNB, hno, _, hdf2, hhk⟩ => ⟨σ', _, hpost, hno, hNB, hdf2, hhk, fun hat => ?_⟩)
    (Q := fun _ => True) fun _ => trivial) fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- the born regions: the result's buffer, and the inline form's two blocks, now the record's at 200
    have hj : j = 6 ∨ j = 10 ∨ j = 11 := by simpa [gB2, cutG] using hj
    obtain ⟨-, -, -, hl, hfs⟩ := hat
    have hf0 := (hfs 0 (by decide) (by rw [hl]; decide)).1
    have hin : ∀ x ∈ [(g 49, 544), (g 48, 8 * 2)], ∀ i < x.2,
        InRegions ([] ++ (g 22, 624) :: s.blocks rF) (x.1 + BitVec.ofNat 64 i) := fun x hx i hi => by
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
