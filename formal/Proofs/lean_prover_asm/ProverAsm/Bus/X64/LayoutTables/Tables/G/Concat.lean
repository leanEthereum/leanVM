module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Sep

/-!
# `tables`' phase G: the two `concat`s and the second `[constant(SEP_CONSTRAINT)]`

`[a, b].concat()` (`concatPre_of`, `g_callG` with `ConcatFormsSpec`) of `[constant(SEP_CONSTRAINT)]` (the frame's 200)
and the two forms (224) into the frame's 56 (`gV4_step`). Then the second `[constant(SEP_CONSTRAINT)]`: its buffer
from `malloc(24)` (ghost 27), its leaf from `malloc(544)` (`gC1_step` to `gM38_step`), and the leaf that builds the
constant in the buffer, writes the vector's header at the frame's 408 and moves `zeros`' header from 824 to 432
(`gB38_step`). Then the second `concat`, of those two into the frame's 24 (`gV5_step`). `concat` reads its forms'
heights: those of the four vectors it reads are `0` (`GRecs.hz`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- `[constant(SEP_CONSTRAINT)]`. -/
abbrev sepJ : List FormRs := [constant sepConstraintRs]

/-- G's records at `gC1`: the first concatenation at the frame's 56. -/
abbrev rC1 : GRecs :=
  { rMC3 with vs := [(824, zerosJ), (200, sepJ), (224, [cs1, cs2]), (56, sepJ ++ [cs1, cs2])], hz := [824, 200, 224] }

/-- G's records at `gV5`: the second `[constant(SEP_CONSTRAINT)]` at the frame's 408, `zeros` at 432. -/
abbrev rV5 : GRecs :=
  { rMC3 with
    vs := [(200, sepJ), (224, [cs1, cs2]), (56, sepJ ++ [cs1, cs2]), (408, sepJ), (432, zerosJ)]
    hz := [200, 224, 408, 432] }

/-- G's records at `gC2`: the second concatenation at the frame's 24. -/
abbrev rC2 : GRecs :=
  { rMC3 with
    vs := [(200, sepJ), (224, [cs1, cs2]), (56, sepJ ++ [cs1, cs2]), (408, sepJ), (432, zerosJ), (24, sepJ ++ zerosJ)]
    hz := [200, 224, 408, 432] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sa : Nat} {σ0 σ : RtState} {m0 d1 : MachineData}

/-- **`[a, b].concat()`'s precondition** at a callee entered at the frame's base: the result the frame's 24 bytes at
`od`, the two vectors the frame's 48 at `ov`, their forms of height at most `H`, their blocks new, live and pairwise
apart. -/
theorem concatPre_of (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hdf : d1.df = false) {od ov : Nat}
    (hw : ∀ w ∈ [(od, 24), (ov, 48)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(od, 24), (ov, 48)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg d1 .rdi = fr0 m0 + BitVec.ofNat 64 od) (hrsi : reg d1 .rsi = fr0 m0 + BitVec.ofNat 64 ov)
    {fa fb : List FormRs} {sa sb : FormsShape} {H : Nat} (hfa : FormsAt d1.dmem (off (fr0 m0) ov) fa sa)
    (hfb : FormsAt d1.dmem (off (fr0 m0) (ov + 24)) fb sb) (hha : HeightsAt d1.dmem sa.buf.ptr fa.length H)
    (hhb : HeightsAt d1.dmem sb.buf.ptr fb.length H)
    (hbl : ∀ x ∈ sa.blocks ++ sb.blocks, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbp : (sa.blocks ++ sb.blocks).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    ConcatFormsPre rt Sr H σ fa fb sa sb d1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hA1, hA2, hA3, hA4⟩ := frameArgs_of hpre hSr hrt hrsp hk0 hw hwp hbl
    (fun x hx => (List.mem_append.mp hx).elim FormsShape.blocks_pos FormsShape.blocks_pos) hbp
  obtain ⟨h16, hret⟩ := ret_callee hpre hS hrt hrsp
  have h1 := hA1 _ (List.mem_cons_self ..)
  simp only [ConcatFormsPre, hrdi, hrsi]
  rw [show off (fr0 m0) (ov + 24) = off (fr0 m0 + BitVec.ofNat 64 ov) 24 by
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]] at hfb
  exact ⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp hk0 hrt, hdf, h16, hret, hfa, hfb, hha, hhb, hA3, h1.1, h1.2,
    hA2, hA4⟩

/-! ## The first `concat` -/

/-- **`[[constant(SEP_CONSTRAINT)], constraints].concat()`**, from `gV4` to `gC1`: the concatenation a record at the
frame's 56, its blocks the call's new ones. -/
theorem gV4_step (hp : Placed code k) (hcc : ConcatFormsSpec rt Sa) (hSr : concatFormsStack Sa 0 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gV4 (GFacts rt σ0 m0 14 rV4 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gC1
      (GFacts rt σ0 m0 14 rC1 []) g' st') st := by
  have hS : 2064 ≤ S := by unfold concatFormsStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGV4 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := gV4_regs
  have hA0 : Std0 gV4 = true := by decide
  have hw := callOk2_within gV4_call
  have hun : (rV4.recs.all fun q => untouched wGV4.S0 0 q.1 q.2) = true := gV4_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have hreg : ∀ (r : Reg64) (o : Nat), wGV4.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 o := fun r o h => by
    rw [show reg st1.data r = _ from hm.regs r _ h]
    show (gV4.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrdi := hreg .rdi 56 hr2
  have hrsi := hreg .rsi 200 hr3
  have hshape : ∀ s, GAt rV4 st1.data.dmem (fr0 m0) s → ∃ v0 v1 v2, s.vecs = [v0, v1, v2] ∧ s.forms = [] :=
    fun s hat => by
      have hl3 : s.vecs.length = 3 := hat.1.2.1
      obtain ⟨v0, v1, v2, hv⟩ : ∃ v0 v1 v2, s.vecs = [v0, v1, v2] := by
        generalize s.vecs = l at hl3 ⊢
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, rfl⟩ | simp at hl3
      exact ⟨v0, v1, v2, hv, List.length_eq_zero_iff.mp hat.2.2.2.1⟩
  refine Eventually.mono (g_callG (Sr := concatFormsStack Sa 0) (l := concatFormsLabel) (B := gC1) (σs := [])
    (res := []) (padF := fun _ => []) (r := rV4) (rk := rV4) (r' := rC1) (ws := [(56, 24)])
    (Pc := fun σ s => ConcatFormsPre rt (concatFormsStack Sa 0) 0 σ sepJ [cs1, cs2] (s.vecs.getD 1 vD)
      (s.vecs.getD 2 vD))
    (Qc := fun σ _ => ConcatFormsPost rt (concatFormsStack Sa 0) 0 σ sepJ [cs1, cs2])
    (fun σ s => hcc _ 0 σ _ _ _ _ le_rfl) hSr hpre hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl (by decide) hA
    hm hpc hF (by decide) gV4_call (by decide) hr1 (by decide) (by decide) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun σ s hrt hperm hnb hat hrsp hk0 hdf => ?_) (fun s hat => ?_) (Q := fun _ => True) fun _ => trivial)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- `concat`'s precondition
    obtain ⟨v0, v1, v2, hv, hsf⟩ := hshape s hat
    obtain ⟨⟨-, -, hvs⟩, -, -, -, -⟩ := hat
    have f1 := hvs 1 (by decide) (by simp [hv])
    have f2 := hvs 2 (by decide) (by simp [hv])
    simp only [hv, List.getElem_cons_zero, List.getElem_cons_succ] at f1 f2
    let bl := v1.blocks ++ v2.blocks
    let rest := (g 22, 624) :: (tabsBlocks s.t ++ v0.blocks ++ (s.cols.block 24 ++ s.names.flatMap (·.block 1)) ++
      s.fl.blocks)
    have hL : ([] ++ (g 22, 624) :: s.blocks rV4).Perm (bl ++ rest) := List.perm_iff_count.mpr fun a => by
      simp [bl, rest, GShape.blocks, hv, hsf, List.count_append, List.count_cons]
      omega
    have hsub : ∀ x ∈ bl, x ∈ [] ++ (g 22, 624) :: s.blocks rV4 := fun x hx =>
      hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    show ConcatFormsPre rt (concatFormsStack Sa 0) 0 σ sepJ [cs1, cs2] (s.vecs.getD 1 vD) (s.vecs.getD 2 vD)
      st1.data
    rw [hv]
    exact concatPre_of hpre hSr hrt hrsp hk0 hdf (od := 56) (ov := 200) (by decide) (by decide) hrdi hrsi f1.1 f2.1
      (f1.2 (by decide)) (f2.2 (by decide))
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩) hbp
  · -- the call takes nothing and writes the record at 56
    refine ⟨s, [], [], hat, by simp, cutG_born (by simp) (by simp [blksAt]), fun σ d2 hq => ?_⟩
    obtain ⟨σ', sh, hpost, hform, -, hnew, hno, hdf2, hhk⟩ := hq
    refine ⟨σ', sh.blocks, _, hpost.give _, fun a h => .inl
        ⟨(56, 24), List.mem_singleton_self _, by rw [← hrdi]; exact h⟩,
      fun a h _ => hno a ⟨_, List.mem_singleton_self _, h⟩,
      ⟨[], sh.blocks, [], ⟨σ.live, by simp, by simpa using hnew.2.2⟩, by simp, by simp⟩, fun b hb i hi => ?_, hdf2, hhk,
      fun _ hat2 => ?_⟩
    · obtain h | h | h := ((hnew.1 b hb).2.2 i hi).1
      · exact .inl h
      · exact .inr (.inl h)
      · exact h.elim
    · obtain ⟨h1, h2⟩ := hat2.pushVec (o := 56) (by rw [off, ← hrdi]; exact hform)
      exact ⟨_, h1, h2⟩

/-! ## The second `[constant(SEP_CONSTRAINT)]`'s blocks -/

/-- **`malloc(24)`**, from `gC1` to `gM37`: the vector's buffer null or a new block. -/
theorem gC1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gC1 (GFacts rt σ0 m0 14 rC1 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM37 (GMal rt σ0 m0 14 rC1 [] 27 24) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGC1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gC1_regs
  have hA0 : Std0 gC1 = true := by decide
  have hun : (rC1.recs.all fun q => untouched wGC1.S0 0 q.1 q.2) = true := gC1_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gC1_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM37) (padF := fun g => []) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gC1_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM37` to `gB37`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem gM37_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM37 (GMal rt σ0 m0 14 rC1 [] 27 24) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB37 (GFacts rt σ0 m0 14 rC1 [(g' 27, 24)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM37 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 27 ≠ 0 := fun h0 => by
    have := (zero_test (.var 27) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM37) (B := gB37) (n := 14) (r := rC1) (pad := []) (j := 27) (sz := 24) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rC1 [] 27 24 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM37_edge gM37_within
  rw [show gOf [] (gM37.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`malloc(544)`**, from `gB37` to `gM38`: the constant's leaf null or a new block. -/
theorem gB37_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gB37 (GFacts rt σ0 m0 14 rC1 [(g 27, 24)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM38 (GMal rt σ0 m0 14 rC1 [(g' 27, 24)] 49 544) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB37 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB37_regs
  have hA0 : Std0 gB37 = true := by decide
  have hun : (rC1.recs.all fun q => untouched wGB37.S0 0 q.1 q.2) = true := gB37_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB37_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM38) (padF := fun g => [(g 27, 24)]) hmal hSr hpre hA0 (by decide) rfl
    rfl rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB37_call
    (by decide) hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM38` to `gB38`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM38_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM38 (GMal rt σ0 m0 14 rC1 [(g 27, 24)] 49 544) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB38
        (GFacts rt σ0 m0 14 rC1 [(g' 27, 24), (g' 49, 544)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM38 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM38) (B := gB38) (n := 14) (r := rC1) (pad := [(g 27, 24)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rC1 [(g 27, 24)] 49 544 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM38_edge gM38_within
  rw [show gOf [] (gM38.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-! ## The second `[constant(SEP_CONSTRAINT)]` a record -/

/-- **`[constant(SEP_CONSTRAINT)]` a record at the frame's 408**, from `gB38` to `gV5`: the constant built in the
buffer, the vector's header at the frame's 408, `zeros`' header moved from 824 to 432; the edge drops regions 10 and
11, the buffer's base the ghost 27. -/
theorem gB38_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gB38 (GFacts rt σ0 m0 14 rC1 [(g 27, 24), (g 49, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gV5 (GFacts rt σ0 m0 14 rV5 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB38 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB38 = true := by decide
  have hun : (rC1.recs.all fun q => untouched wGB38.S0 0 q.1 q.2) = true := gB38_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm gB38_within (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (gB38.regions g)[10]? = some (g 27, 24) := rfl
  have h11 : (gB38.regions g)[11]? = some (g 49, 544) := rfl
  obtain ⟨h27, h27a⟩ := hA.p.2 (g 27, 24) (by simp)
  have hw := List.all_eq_true.mp gB38_words
  have hc := inline_constE hA hm h10 (o := 0) (by omega) h11 sepConstraintRs sepL rfl rfl rfl
    (List.all_eq_true.mpr fun w hw' => hw w (List.mem_append_left _ hw')) gB38_len
  have hhd : ∀ (o : Nat) (v : Sym), (⟨0, o, 8, v⟩ : Write) ∈
      [(⟨0, 408, 8, .lit 1⟩ : Write), ⟨0, 416, 8, .ptr 10 0⟩, ⟨0, 424, 8, .lit 1⟩] → o + 8 ≤ 2072 →
      UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 o) (v.eval (gB38.envAt k g st.data)).toNat :=
    fun o v hmem ho => usize_has hA hm (hw _ (List.mem_append_right _ hmem)) hb0 ho
  have e8 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 (408 + 8)) (g 27).toNat := by
    have := hhd 416 (.ptr 10 0) (by simp) (by omega)
    rwa [show (Sym.ptr 10 0).eval (gB38.envAt k g st.data) = g 27 by
      show (gB38.envAt k g st.data).base 10 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq h10]
      exact BitVec.add_zero _] at this
  have e0 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 408) 1 := hhd 408 (.lit 1) (by simp) (by omega)
  have e16 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 (408 + 16)) 1 := hhd 424 (.lit 1) (by simp) (by omega)
  have hhdr := vecHdr_frame e0 e8 e16 (by decide) h27 h27a
  -- the constant's height
  have hz : HeightsAt st1.data.dmem (g 27) 1 0 := fun j hj => ⟨0, by
    obtain rfl : j = 0 := by omega
    have h8 := usize_has hA hm (hw ⟨10, 0 + 8, 8, .lit 0⟩ (by simp [formWr])) h10 (by show 0 + 8 + 8 ≤ 24; omega)
    have h0 : ((Sym.lit 0).eval (gB38.envAt k g st.data)).toNat = 0 := rfl
    rw [h0] at h8
    exact h8, le_refl _⟩
  -- `zeros`' header moved
  have hmove : ∀ {fs : List FormRs} {v : FormsShape}, FormsAt st1.data.dmem (off (fr0 m0) 824) fs v →
      FormsAt st1.data.dmem (off (fr0 m0) 432) fs v := by
    intro fs v hv
    have hmap : Mapped (gB38.envAt k g st.data).mem0
        ((gB38.envAt k g st.data).base 0 + BitVec.ofNat 64 824) (8 * 3) := fun j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have hut := untouched_same hm hb0 (o := 824) (n := 24) (by omega)
      (List.all_eq_true.mp gB38_writes (824, 24) (by decide))
    have hs := copy_same hm hb0 (od := 432) (by omega) gB38_moved hmap
    rw [Env.base_eq hb0] at hs
    exact FormsAt.move hv (Same.of_two hs hut) fun _ _ => rfl
  have hF2 : GFacts rt σ0 m0 14 rV5 [] g st1.data := GFacts.regroup hF (fun _ h => nomatch h) fun s hat => by
    obtain ⟨⟨ht, hvl, hvs⟩, hcol, hfl, hl, -⟩ := hat
    obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, s.vecs = [v0, v1, v2, v3] := by
      have hl' : s.vecs.length = 4 := hvl
      generalize s.vecs = l at hl' ⊢
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, _, rfl⟩ | simp at hl'
    have hf0 : s.forms = [] := List.length_eq_zero_iff.mp hl
    have fv0 := hvs 0 (by decide) (by simp [hv])
    have fv1 := hvs 1 (by decide) (by simp [hv])
    have fv2 := hvs 2 (by decide) (by simp [hv])
    have fv3 := hvs 3 (by decide) (by simp [hv])
    simp only [hv, List.getElem_cons_zero, List.getElem_cons_succ] at fv0 fv1 fv2 fv3
    refine ⟨{ s with vecs := [v1, v2, v3, ⟨⟨1, g 27⟩, [some (constNode (g 49) sepConstraintRs)]⟩, v0] },
      ⟨⟨ht, rfl, fun i h _ => ?_⟩, hcol, hfl, hl, fun i h => absurd h (Nat.not_lt_zero _)⟩, ?_⟩
    · have hi5 : i < 5 := h
      interval_cases i
      · exact ⟨fv1.1, fun _ => fv1.2 (by decide)⟩
      · exact ⟨fv2.1, fun _ => fv2.2 (by decide)⟩
      · exact ⟨fv3.1, fun h => by simp at h⟩
      · refine ⟨⟨hhdr, rfl, fun j hj _ => ?_⟩, fun _ => hz⟩
        have hj1 : j < 1 := hj
        interval_cases j
        exact hc
      · exact ⟨hmove fv0.1, fun _ => fv0.2 (by decide)⟩
    · refine List.perm_iff_count.mpr fun a => ?_
      simp [GShape.blocks, FormsShape.blocks, Buf.block, hv, hf0, constNode_blocks, List.count_append,
        List.count_cons]
      omega
  refine g_drop (B := gV5) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB38_edge gB38_cov hF2 (funext fun j => ?_)
  by_cases hj : j = 27
  · subst hj
    show (gB38.envAt k g st.data).base 10 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h10]
    exact BitVec.add_zero _
  · have hj' : (j == 27) = false := by simpa using hj
    rw [gOf, show sv σ27 j = .var j by simp [sv, σ27, List.lookup, hj']]
    rfl

/-! ## The second `concat` -/

/-- **`[[constant(SEP_CONSTRAINT)], zeros].concat()`**, from `gV5` to `gC2`: the concatenation a record at the
frame's 24, its blocks the call's new ones. -/
theorem gV5_step (hp : Placed code k) (hcc : ConcatFormsSpec rt Sa) (hSr : concatFormsStack Sa 0 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gV5 (GFacts rt σ0 m0 14 rV5 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gC2
      (GFacts rt σ0 m0 14 rC2 []) g' st') st := by
  have hS : 2064 ≤ S := by unfold concatFormsStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGV5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := gV5_regs
  have hA0 : Std0 gV5 = true := by decide
  have hw := callOk2_within gV5_call
  have hun : (rV5.recs.all fun q => untouched wGV5.S0 0 q.1 q.2) = true := gV5_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have hreg : ∀ (r : Reg64) (o : Nat), wGV5.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 o := fun r o h => by
    rw [show reg st1.data r = _ from hm.regs r _ h]
    show (gV5.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrdi := hreg .rdi 24 hr2
  have hrsi := hreg .rsi 408 hr3
  have hshape : ∀ s, GAt rV5 st1.data.dmem (fr0 m0) s →
      ∃ v0 v1 v2 v3 v4, s.vecs = [v0, v1, v2, v3, v4] ∧ s.forms = [] := fun s hat => by
    have hl5 : s.vecs.length = 5 := hat.1.2.1
    obtain ⟨v0, v1, v2, v3, v4, hv⟩ : ∃ v0 v1 v2 v3 v4, s.vecs = [v0, v1, v2, v3, v4] := by
      generalize s.vecs = l at hl5 ⊢
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
        first | exact ⟨_, _, _, _, _, rfl⟩ | simp at hl5
    exact ⟨v0, v1, v2, v3, v4, hv, List.length_eq_zero_iff.mp hat.2.2.2.1⟩
  refine Eventually.mono (g_callG (Sr := concatFormsStack Sa 0) (l := concatFormsLabel) (B := gC2) (σs := [])
    (res := []) (padF := fun _ => []) (r := rV5) (rk := rV5) (r' := rC2) (ws := [(24, 24)])
    (Pc := fun σ s => ConcatFormsPre rt (concatFormsStack Sa 0) 0 σ sepJ zerosJ (s.vecs.getD 3 vD)
      (s.vecs.getD 4 vD))
    (Qc := fun σ _ => ConcatFormsPost rt (concatFormsStack Sa 0) 0 σ sepJ zerosJ)
    (fun σ s => hcc _ 0 σ _ _ _ _ le_rfl) hSr hpre hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl (by decide) hA
    hm hpc hF (by decide) gV5_call (by decide) hr1 (by decide) (by decide) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun σ s hrt hperm hnb hat hrsp hk0 hdf => ?_) (fun s hat => ?_) (Q := fun _ => True) fun _ => trivial)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- `concat`'s precondition
    obtain ⟨v0, v1, v2, v3, v4, hv, hsf⟩ := hshape s hat
    obtain ⟨⟨-, -, hvs⟩, -, -, -, -⟩ := hat
    have f3 := hvs 3 (by decide) (by simp [hv])
    have f4 := hvs 4 (by decide) (by simp [hv])
    simp only [hv, List.getElem_cons_zero, List.getElem_cons_succ] at f3 f4
    let bl := v3.blocks ++ v4.blocks
    let rest := (g 22, 624) :: (tabsBlocks s.t ++ (v0.blocks ++ v1.blocks ++ v2.blocks) ++
      (s.cols.block 24 ++ s.names.flatMap (·.block 1)) ++ s.fl.blocks)
    have hL : ([] ++ (g 22, 624) :: s.blocks rV5).Perm (bl ++ rest) := List.perm_iff_count.mpr fun a => by
      simp [bl, rest, GShape.blocks, hv, hsf, List.count_append, List.count_cons]
      omega
    have hsub : ∀ x ∈ bl, x ∈ [] ++ (g 22, 624) :: s.blocks rV5 := fun x hx =>
      hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    show ConcatFormsPre rt (concatFormsStack Sa 0) 0 σ sepJ zerosJ (s.vecs.getD 3 vD) (s.vecs.getD 4 vD) st1.data
    rw [hv]
    exact concatPre_of hpre hSr hrt hrsp hk0 hdf (od := 24) (ov := 408) (by decide) (by decide) hrdi hrsi f3.1 f4.1
      (f3.2 (by decide)) (f4.2 (by decide))
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩) hbp
  · -- the call takes nothing and writes the record at 24
    refine ⟨s, [], [], hat, by simp, cutG_born (by simp) (by simp [blksAt]), fun σ d2 hq => ?_⟩
    obtain ⟨σ', sh, hpost, hform, -, hnew, hno, hdf2, hhk⟩ := hq
    refine ⟨σ', sh.blocks, _, hpost.give _, fun a h => .inl
        ⟨(24, 24), List.mem_singleton_self _, by rw [← hrdi]; exact h⟩,
      fun a h _ => hno a ⟨_, List.mem_singleton_self _, h⟩,
      ⟨[], sh.blocks, [], ⟨σ.live, by simp, by simpa using hnew.2.2⟩, by simp, by simp⟩, fun b hb i hi => ?_, hdf2, hhk,
      fun _ hat2 => ?_⟩
    · obtain h | h | h := ((hnew.1 b hb).2.2 i hi).1
      · exact .inl h
      · exact .inr (.inl h)
      · exact h.elim
    · obtain ⟨h1, h2⟩ := hat2.pushVec (o := 24) (by rw [off, ← hrdi]; exact hform)
      exact ⟨_, h1, h2⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
