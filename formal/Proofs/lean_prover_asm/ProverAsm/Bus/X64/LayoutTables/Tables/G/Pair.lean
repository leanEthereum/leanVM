module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Concat
public import ProverAsm.Bus.X64.LayoutTables.Tables.Drops
public import ProverAsm.Bus.X64.LayoutTables.BytesOf

/-!
# `tables`' phase G: `Flushes::pair` and the drops' entry

`flushes.pair(push, pull)` of the two concatenations (the frame's 56 and 24) into JUMP's `Flushes` (`gC2_step`):
`g_callG` with `PairSpec`, the call taking the `Flushes`' two buffers; each new row is the 24 bytes `pair` copied
from the frame, a `Vec<Form>` whose blocks nothing wrote. JUMP's `Flushes` is then `flushesJumpRs` (`flJ_eq`).
At `gPr` the four temporaries are the vectors at the frame's 408, 432, 200 and 224, the two buffers in R12 and R14
those of the first and the third: `gPr` is `dPair` (`gPr_dPair`), the drops' entry with `PPair` and `TempsOk`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- JUMP's `Flushes` after `constraints`. -/
abbrev flJ : FlushesRs := flM3.pair (sepJ ++ [cs1, cs2]) (sepJ ++ zerosJ)

/-- **JUMP's `Flushes` done**: `flushes_jump`'s. -/
theorem flJ_eq : flJ = flushesJumpRs := rfl

/-- G's records during `pair`, the `Flushes` aside: the four temporaries. -/
abbrev rT : GRecs :=
  { named := true, vs := [(200, sepJ), (224, [cs1, cs2]), (408, sepJ), (432, zerosJ)], hz := [200, 224, 408, 432] }

/-- G's records at `gPr`: JUMP's columns and `Flushes`, the four temporaries. -/
abbrev rPr : GRecs := { rT with fl := some flJ }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`flushes.pair(push, pull)`**, from `gC2` to `gPr`: JUMP's `Flushes` its last row, the two concatenations
moved into it. -/
theorem gC2_step (hp : Placed code k) (hpair : PairSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gC2 (GFacts rt σ0 m0 14 rC2 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gPr
      (GFacts rt σ0 m0 14 rPr []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGC2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := gC2_regs
  have hA0 : Std0 gC2 = true := by decide
  have hw := callOk2_within gC2_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rC2.recs.all fun q => untouched wGC2.S0 0 q.1 q.2) = true := gC2_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hreg : ∀ (r : Reg64) (o : Nat), wGC2.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 o := fun r o h => by
    rw [show reg st1.data r = _ from hm.regs r _ h]
    show (gC2.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrdi := hreg .rdi 280 hr2
  have hrsi := hreg .rsi 56 hr3
  have hrdx := hreg .rdx 24 hr4
  have hmapF : ∀ o, 8 ≤ o → o + 24 ≤ 2064 → Mapped st1.data.dmem (fr0 m0 + BitVec.ofNat 64 o) 24 :=
    fun o h8 ho j hj => by
      rw [addr_add]
      exact (frame_mine hpre hS (by omega)).getRt hk1
  have hshape : ∀ s, GAt rC2 st1.data.dmem (fr0 m0) s →
      ∃ v0 v1 v2 v3 v4 v5, s.vecs = [v0, v1, v2, v3, v4, v5] ∧ s.forms = [] := fun s hat => by
    have hl6 : s.vecs.length = 6 := hat.1.2.1
    obtain ⟨v0, v1, v2, v3, v4, v5, hv⟩ : ∃ v0 v1 v2 v3 v4 v5, s.vecs = [v0, v1, v2, v3, v4, v5] := by
      generalize s.vecs = l at hl6 ⊢
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, _ | ⟨h, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
        first | exact ⟨_, _, _, _, _, _, rfl⟩ | simp at hl6
    exact ⟨v0, v1, v2, v3, v4, v5, hv, List.length_eq_zero_iff.mp hat.2.2.2.1⟩
  refine Eventually.mono (g_callG (Sr := Sr) (l := pairLabel) (B := gPr) (σs := []) (res := [])
    (padF := fun _ => []) (r := rC2) (rk := rT) (r' := rPr) (ws := [(280, 48)])
    (Pc := fun σ s => PairPre rt Sr σ s.fl.push.buf s.fl.pull.buf flM3.push.length flM3.pull.length)
    (Qc := fun σ s => PairPost rt Sr σ s.fl.push.buf s.fl.pull.buf flM3.push.length flM3.pull.length)
    (fun σ s => hpair σ _ _ _ _) hSr hpre hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl (by decide) hA
    hm hpc hF (by decide) gC2_call (by decide) hr1 (by decide) (by decide) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun σ s hrt hperm hnb hat hrsp hk0 hdf => ?_) (fun s hat => ?_) (Q := fun _ => True) fun _ => trivial)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- `pair`'s precondition
    obtain ⟨v0, v1, v2, v3, v4, v5, hv, hsf⟩ := hshape s hat
    obtain ⟨-, -, hfl, -, -⟩ := hat
    obtain ⟨hfl, hcap⟩ := hfl flM3 rfl
    let bl := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24
    let rest := (g 22, 624) :: (tabsBlocks s.t ++ s.vecs.flatMap FormsShape.blocks ++
      (s.cols.block 24 ++ s.names.flatMap (·.block 1)) ++ s.fl.push.rows.flatMap FormsShape.blocks ++
      s.fl.pull.rows.flatMap FormsShape.blocks)
    have hL : ([] ++ (g 22, 624) :: s.blocks rC2).Perm (bl ++ rest) := List.perm_iff_count.mpr fun a => by
      simp [bl, rest, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hsf, List.count_append,
        List.count_cons]
      omega
    have hsub : ∀ x ∈ bl ++ [], x ∈ [] ++ (g 22, 624) :: s.blocks rC2 := fun x hx =>
      hL.mem_iff.mpr (List.mem_append_left _ (by simpa using hx))
    have hbp : (bl ++ []).Pairwise fun (b b' : BitVec 64 × Nat) => Apart b.1 b.2 b'.1 b'.2 := by
      rw [List.append_nil]
      exact ((hL.pairwise_iff fun {a b} h => apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    obtain ⟨hE, hSelf, ⟨hmg, hno, -, hdis⟩, -⟩ := flushesArgs_of hpre hSr hrt hrsp hk0 hdf hrod
      (ws := [(280, 48), (56, 24), (24, 24)]) (by decide) (by decide) hfl hcap (bl := [])
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      (fun x hx => absurd hx List.not_mem_nil) hbp
    rw [List.append_nil] at hdis
    have h280 := hmg (fr0 m0 + BitVec.ofNat 64 280, 48) (by simp [frameAreas])
    show PairPre rt Sr σ s.fl.push.buf s.fl.pull.buf flM3.push.length flM3.pull.length st1.data
    unfold PairPre
    rw [hrdi, hrsi, hrdx]
    exact ⟨hE.1, hE.2.1, hSelf.1, hSelf.2.1, hSelf.2.2.1, hSelf.2.2.2.1, hSelf.2.2.2.2,
      (hmg (fr0 m0 + BitVec.ofNat 64 56, 24) (by simp [frameAreas])).1,
      (hmg (fr0 m0 + BitVec.ofNat 64 24, 24) (by simp [frameAreas])).1, hdis, hno, h280.2⟩
  · -- the call takes the `Flushes`' buffers; its rows and the two concatenations' blocks become its rows
    obtain ⟨v0, v1, v2, v3, v4, v5, hv, hsf⟩ := hshape s hat
    obtain ⟨⟨ht, -, hvs⟩, hcol, hfl, hl, -⟩ := hat
    obtain ⟨hfl, -⟩ := hfl flM3 rfl
    have fv0 := hvs 0 (by decide) (by simp [hv])
    have fv1 := hvs 1 (by decide) (by simp [hv])
    have fv2 := hvs 2 (by decide) (by simp [hv])
    have fv3 := hvs 3 (by decide) (by simp [hv])
    have fv4 := hvs 4 (by decide) (by simp [hv])
    have fv5 := hvs 5 (by decide) (by simp [hv])
    simp only [hv, List.getElem_cons_zero, List.getElem_cons_succ] at fv0 fv1 fv2 fv3 fv4 fv5
    let gone := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24
    let Y := s.fl.push.rows.flatMap FormsShape.blocks ++ s.fl.pull.rows.flatMap FormsShape.blocks ++ v2.blocks ++
      v5.blocks
    refine ⟨{ s with vecs := [v0, v1, v3, v4] }, gone, Y, ⟨⟨ht, rfl, fun i h _ => ?_⟩, hcol,
      fun f hf => absurd hf (by simp), hl, fun i h => absurd h (Nat.not_lt_zero _)⟩,
      List.perm_iff_count.mpr fun a => ?_, cutG_born (by simp) (by simp [blksAt]), fun σ d2 hq => ?_⟩
    · have hi4 : i < 4 := h
      interval_cases i
      · exact ⟨fv0.1, fun _ => fv0.2 (by decide)⟩
      · exact ⟨fv1.1, fun _ => fv1.2 (by decide)⟩
      · exact ⟨fv3.1, fun _ => fv3.2 (by decide)⟩
      · exact ⟨fv4.1, fun _ => fv4.2 (by decide)⟩
    · simp [gone, Y, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hv, hsf, List.count_append]
      omega
    beta_reduce at hq
    obtain ⟨σ', bP', bL', hpost, hvP, hvL, hcP, hcL, hbyP, hbyL, -, hswap, hbP, hbL, hno, hdf2, hhk⟩ := hq
    refine ⟨σ', bP'.block 24 ++ bL'.block 24, _, hpost, fun a h => ?_, fun a h hg => ?_,
      ⟨_, _, [], hswap, by rw [List.append_nil], by rw [List.append_nil]⟩, fun b hb i hi => ?_, hdf2, hhk,
      fun hagY hat2 => ?_⟩
    · rcases h with h | h
      · exact .inl ⟨(280, 48), List.mem_singleton_self _, by rw [← hrdi]; exact h⟩
      · exact .inr h
    · rcases h with h | h
      · exact hno a ⟨(reg st1.data .rdi, 48), List.mem_singleton_self _, h⟩
      · exact absurd h hg
    · rcases List.mem_append.mp hb with hb | hb
      · rcases hbP with rfl | hbP
        · exact .inr (.inr ⟨b, List.mem_append_left _ hb, inRange_add hi⟩)
        · exact ((hbP b hb).2.2 i hi).1
      · rcases hbL with rfl | hbL
        · exact .inr (.inr ⟨b, List.mem_append_right _ hb, inRange_add hi⟩)
        · exact ((hbL b hb).2.2 i hi).1
    · -- JUMP's `Flushes` with its last row
      rw [hrdi] at hvP hvL
      rw [hrsi] at hbyP
      rw [hrdx] at hbyL
      have hag : ∀ x ∈ v2.blocks ++ v5.blocks, x ∈ Y := fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (List.mem_append_right _ hx)
        · exact List.mem_append_right _ hx
      have hfP : FormsAt d2.dmem (off bP'.ptr (24 * flM3.push.length)) (sepJ ++ [cs1, cs2]) v2 :=
        FormsAt.move fv2.1 (fun i hi => get?_of_bytesOf hbyP (hmapF 56 (by omega) (by omega)) i hi)
          (hagY.mono fun x hx => hag x (List.mem_append_left _ hx))
      have hfL : FormsAt d2.dmem (off bL'.ptr (24 * flM3.pull.length)) (sepJ ++ zerosJ) v5 :=
        FormsAt.move fv5.1 (fun i hi => get?_of_bytesOf hbyL (hmapF 24 (by omega) (by omega)) i hi)
          (hagY.mono fun x hx => hag x (List.mem_append_right _ hx))
      have hfl2 := hfl.pair (d' := d2.dmem) (FormssAt.mapped hfl.1) (FormssAt.mapped hfl.2)
        (hagY.mono fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)) hvP hvL (bytesAt_left hbyP)
        (bytesAt_left hbyL) hfP hfL
      refine ⟨⟨s.t, s.cols, s.names, ⟨⟨bP', s.fl.push.rows ++ [v2]⟩, ⟨bL', s.fl.pull.rows ++ [v5]⟩⟩, [],
        [v0, v1, v3, v4]⟩, ⟨hat2.1, hat2.2.1, fun f hf => ?_, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩, ?_⟩
      · obtain rfl := Option.some.inj hf
        exact ⟨hfl2, hcP, hcL⟩
      · refine List.perm_iff_count.mpr fun a => ?_
        simp [Y, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hsf, List.count_append]
        omega

/-- **`gPr` is the drops' entry `dPair`**: the four temporaries at the frame's 408, 432, 200 and 224, the first and
the third's buffers the ghosts 27 and 28 (R12 and R14), JUMP's `Flushes` `flushesJumpRs`. -/
theorem gPr_dPair (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gPr (GFacts rt σ0 m0 14 rPr []) g st) :
    ∃ t₁ t₂ t₃ t₄, TempsOk t₁ t₂ t₃ t₄ ∧ AtT k S σ0 m0 dPair (PPair rt σ0 m0 t₁ t₂ t₃ t₄) g st := by
  have hA0 : Std0 gPr = true := by decide
  have hb0 := frame_region (d := st.data) hA hA0
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, -⟩ := hA.p
  beta_reduce at hperm hnb
  have hl4 : s.vecs.length = 4 := hat.1.2.1
  obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, s.vecs = [v0, v1, v2, v3] := by
    generalize s.vecs = l at hl4 ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, _, rfl⟩ | simp at hl4
  have hsf : s.forms = [] := List.length_eq_zero_iff.mp hat.2.2.2.1
  obtain ⟨⟨ht, -, hvs⟩, hcol, hfl, -, -⟩ := hat
  obtain ⟨tx, tm, tst, tdr, tk, htl⟩ : ∃ a b c e f, s.t = [a, b, c, e, f] := by
    have hl5 : s.t.length = 5 := ht.1
    generalize s.t = l at hl5 ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
      first | exact ⟨_, _, _, _, _, rfl⟩ | simp at hl5
  obtain ⟨hfl, -⟩ := hfl flJ rfl
  have fv0 := hvs 0 (by decide) (by simp [hv])
  have fv1 := hvs 1 (by decide) (by simp [hv])
  have fv2 := hvs 2 (by decide) (by simp [hv])
  have fv3 := hvs 3 (by decide) (by simp [hv])
  simp only [hv, List.getElem_cons_zero, List.getElem_cons_succ] at fv0 fv1 fv2 fv3
  -- the buffers in their headers
  have hw := List.all_eq_true.mp gPr_sep
  have hptr : ∀ (o j : Nat) (fs : List FormRs) (v : FormsShape), (⟨0, o + 8, 8, .var j⟩ : Write) ∈ sepW →
      o + 24 ≤ 2064 → FormsAt st.data.dmem (off (fr0 m0) o) fs v → g j = v.buf.ptr := fun o j fs v hmem ho hf => by
    have h1 := usize_has hA hA.m (hw _ hmem) hb0 (by show o + 8 + 8 ≤ 2072; omega)
    have h2 := hf.1.2.1
    rw [show off (off (fr0 m0) o) 8 = fr0 m0 + BitVec.ofNat 64 (o + 8) by
      rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]] at h2
    exact BitVec.eq_of_toNat_eq (UsizeAt.unique h1 h2)
  let ts : List Temp := [⟨408, sepJ, v2⟩, ⟨432, zerosJ, v3⟩, ⟨200, sepJ, v0⟩, ⟨224, [cs1, cs2], v1⟩]
  let hs : HShape := ⟨tx, tm, tst, tdr, tk, s.cols, s.names, s.fl⟩
  have hpm : (tempBlocks ts ++ hBlocks g hs).Perm ([] ++ (g 22, 624) :: s.blocks rPr) :=
    List.perm_iff_count.mpr fun a => by
      simp [ts, hs, tempBlocks, hBlocks, HShape.blocks, HShape.colBlocks, GShape.blocks, tabsBlocks, htl, hv, hsf,
        List.count_append, List.count_cons]
      omega
  refine ⟨⟨408, sepJ, v2⟩, ⟨432, zerosJ, v3⟩, ⟨200, sepJ, v0⟩, ⟨224, [cs1, cs2], v1⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  refine g_edge (p := 7) (B := dPair) (by decide) rfl hA hA.p (cutG_born (by simp) (by simp [blksAt]))
    hA.m (by rw [hA.pc]; rfl) gPr_edge gPr_cov
    (fun q hq => aligned_ok hpre hS (c := dPair) (by decide) (base0 hA hA0).1 q hq)
    ⟨⟨⟨hdf, hP.1, σ, hs, hrt, hperm.trans (hpm.append_right _).symm, fun x hx => hnb x (hpm.mem_iff.mp hx), ?_⟩,
      ?_⟩,
      hptr 408 27 _ _ (by simp [sepW]) (by omega) fv2.1, hptr 200 28 _ _ (by simp [sepW]) (by omega) fv0.1⟩
  · have hT := ht.2
    simp only [htl] at hT
    exact ⟨hT 0 (by decide) (by simp), hT 1 (by decide) (by simp), hT 2 (by decide) (by simp),
      hT 3 (by decide) (by simp), hT 4 (by decide) (by simp), hcol rfl, flJ_eq ▸ hfl⟩
  · intro t ht'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    · exact ⟨fv2.1, Nat.zero_lt_succ _, by simp [recsD, recsH]⟩
    · exact ⟨fv3.1, Nat.zero_lt_succ _, by simp [recsD, recsH]⟩
    · exact ⟨fv0.1, Nat.zero_lt_succ _, by simp [recsD, recsH]⟩
    · exact ⟨fv1.1, Nat.zero_lt_succ _, by simp [recsD, recsH]⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
