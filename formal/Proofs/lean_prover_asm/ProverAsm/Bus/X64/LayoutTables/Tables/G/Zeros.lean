module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cons
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W8
public import ProverAsm.Bus.X64.LayoutTables.Clone.Contract

/-!
# `tables`' phase G: `constraints`' `zeros`

From `gV2`, `constant(E::ZERO)` built inline and made a record at the frame's 56 (`gV2_step` to `gB33_step`), the
edge naming its leaf's base by the ghost 49, which `clone_subtree` reads in RBX; then `zeros`' buffer from
`malloc(48)` (`gD15_step`, `gM34_step`), and `clone_subtree` of the constant's leaf into the frame's 408
(`gB34_step`, `clonePre_of`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- G's records at `gD15`: the constant at the frame's 56, of height `0` as its clone will be. -/
abbrev rZ : GRecs := { rV2 with fs := [(56, constant 0)], hz := [848, 56, 408] }

/-- G's records at `gK`: the constant and its clone at the frame's 408, both of height `0`. -/
abbrev rK : GRecs := { rV2 with fs := [(56, constant 0), (408, constant 0)], hz := [848, 56, 408] }

/-- The tree of the one form of a shape, `constNode 0` for none. -/
def GShape.node0 (s : GShape) : Node := (s.forms.getD 0 none).getD (constNode 0)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## The constant -/

/-- **`malloc(544)`**, from `gV2` to `gM33`: the constant's leaf null or a new block. -/
theorem gV2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gV2 (GFacts rt σ0 m0 14 rV2 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM33 (GMal rt σ0 m0 14 rV2 [] 49 544) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGV2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gV2_regs
  have hA0 : Std0 gV2 = true := by decide
  have hun : (rV2.recs.all fun q => untouched wGV2.S0 0 q.1 q.2) = true := gV2_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gV2_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM33) (padF := fun g => []) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gV2_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM33` to `gB33`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem gM33_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM33 (GMal rt σ0 m0 14 rV2 [] 49 544) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB33 (GFacts rt σ0 m0 14 rV2 [(g' 49, 544)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM33 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM33) (B := gB33) (n := 14) (r := rV2) (pad := []) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rV2 [] 49 544 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM33_edge gM33_within
  rw [show gOf [] (gM33.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`constant(E::ZERO)` a record**, from `gB33` to `gD15`: the leaf writes the form at the frame's 56, and the edge
drops region 10, its base the ghost 49. -/
theorem gB33_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gB33 (GFacts rt σ0 m0 14 rV2 [(g 49, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gD15 (GFacts rt σ0 m0 14 rZ []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB33 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB33 = true := by decide
  have hun : (rV2.recs.all fun q => untouched wGB33.S0 0 q.1 q.2) = true := gB33_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm gB33_within (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (gB33.regions g)[10]? = some (g 49, 544) := rfl
  have hform := inline_const hA hm hb0 (o := 56) (by omega) h10 gB33_inline gB33_len
  have hF2 : GFacts rt σ0 m0 14 rZ [] g st1.data :=
    GFacts.addForm (hF.setHz (hz := [848, 56, 408]) (by decide)) (by
      rw [constNode_blocks]
      exact List.Perm.refl _) (by rw [off]; exact hform)
      fun _ => height_has hA hm hb0 (by omega) (List.all_eq_true.mp gB33_inline _ (by simp [formWr]))
  refine g_drop (B := gD15) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB33_edge gB33_cov hF2 (funext fun j => ?_)
  by_cases hj : j = 49
  · subst hj
    show (gB33.envAt k g st.data).base 10 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h10]
    exact BitVec.add_zero _
  · have hj' : (j == 49) = false := by simpa using hj
    rw [gOf, show sv σ49 j = .var j by simp [sv, σ49, List.lookup, hj']]
    rfl

/-! ## `zeros`' buffer -/

/-- **`malloc(48)`**, from `gD15` to `gM34`: `zeros`' buffer null or a new block. -/
theorem gD15_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gD15 (GFacts rt σ0 m0 14 rZ []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM34 (GMal rt σ0 m0 14 rZ [] 52 48) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD15 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gD15_regs
  have hA0 : Std0 gD15 = true := by decide
  have hun : (rZ.recs.all fun q => untouched wGD15.S0 0 q.1 q.2) = true := gD15_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gD15_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM34) (padF := fun g => []) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gD15_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM34` to `gB34`: a null block stops at `handle_error`; a block is region 10. -/
theorem gM34_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM34 (GMal rt σ0 m0 14 rZ [] 52 48) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB34 (GFacts rt σ0 m0 14 rZ [(g' 52, 48)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM34 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 52 ≠ 0 := fun h0 => by
    have := (zero_test (.var 52) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM34) (B := gB34) (n := 14) (r := rZ) (pad := []) (j := 52) (sz := 48) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rZ [] 52 48 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM34_edge gM34_within
  rw [show gOf [] (gM34.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-! ## `clone_subtree` -/

/-- **`clone_subtree`'s precondition** at a callee entered at the frame's base: the result the frame's 24 bytes at
`o`, the subtree `n` at height `0` (RSI its node, RDX `0`), its blocks new, live and pairwise apart. -/
theorem clonePre_of (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d1 : MachineData}
    (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
        (hdf : d1.df = false)
    {o : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ 2064) (hrdi : reg d1 .rdi = fr0 m0 + BitVec.ofNat 64 o) {n : Node}
    (hrsi : reg d1 .rsi = n.addr) (hrdx : (reg d1 .rdx).toNat = 0) (hn : NodeAt d1.dmem 0 none n)
    (hcnt : Clone.count n < 2 ^ 64)
    (hbl : ∀ x ∈ n.blocks, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbp : n.blocks.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    Clone.ClonePre rt Sr σ 0 none n d1 := by
  have hS : 2064 ≤ S := by omega
  have hpos : ∀ x ∈ n.blocks, 0 < x.2 := Node.blocks_pos n
  obtain ⟨hreg, -⟩ := frame_regions hpre hSr hrt hrsp ho ho'
  simp only [Clone.ClonePre, hrdi]
  refine ⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp hk0 hrt, hdf, (ret_callee hpre hS hrt hrsp).1, hrsi, hrdx, hn,
    hcnt, fun i hi => ?_, fun x hx => (hbl x hx).1, fun r hr => ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_, hbp⟩⟩
  · rw [addr_add]
    exact (frame_mine hpre hS (by omega)).getRt hk0
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hreg _ (List.mem_singleton_self _)
    · obtain ⟨hmap, hnw, hb⟩ := (hbl r hr).2
      refine ⟨⟨hnw, newBlk_apart_stack hpre hSr hrsp (hbl r hr).2 (hpos r hr)⟩, fun i hi => (hb i hi).2,
        fun l hl t ht hin => ?_⟩
      obtain ⟨i, hi, he⟩ : ∃ i < r.2, gotAddr l + BitVec.ofNat 64 t = r.1 + BitVec.ofNat 64 i :=
        ⟨_, hin, by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
          exact ((BitVec.add_comm _ _).trans (BitVec.sub_add_cancel _ _)).symm⟩
      exact NewBlk.not_mine (hbl r hr).2 hi (he ▸ got_mine hpre hl ht)
  · exact apart_symm (newBlk_apart_frame hpre hS (hbl y hy).2 (hpos y hy) (by simp) (by omega))

/-- **`clone_subtree(constant, 0)`**, from `gB34` to `gK`: the constant's clone a record at the frame's 408, its
blocks the call's new ones. -/
theorem gB34_step (hp : Placed code k) (hcl : Clone.CloneSubtreeSpec rt Sr)
    (hSr : Clone.cloneStack Sr 0 + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gB34 (GFacts rt σ0 m0 14 rZ [(g 52, 48)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gK
      (GFacts rt σ0 m0 14 rK [(g' 52, 48)]) g' st') st := by
  have hS : 2064 ≤ S := by unfold Clone.cloneStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB34 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hw56, hw64⟩ := gB34_regs
  have hA0 : Std0 gB34 = true := by decide
  have hw := callOk2_within gB34_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rZ.recs.all fun q => untouched wGB34.S0 0 q.1 q.2) = true := gB34_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h56 : UsizeAt st1.data.dmem (off (fr0 m0) 56) (g 49).toNat :=
    usize_has hA hm hw56 hb0 (by show 56 + 8 ≤ 2072; omega)
  have h64 : UsizeAt st1.data.dmem (off (fr0 m0) 64) 0 := usize_has hA hm hw64 hb0 (by show 64 + 8 ≤ 2072; omega)
  have hrdi : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 408 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hr2]
    show (gB34.envAt k g st.data).base 0 + BitVec.ofInt 64 ((408 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrsi : reg st1.data .rsi = g 49 := hm.regs .rsi _ hr3
  have hrdx : (reg st1.data .rdx).toNat = 0 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    rfl
  -- the constant's tree, the shape's one form
  have hnode : ∀ s, GAt rZ st1.data.dmem (fr0 m0) s → s.forms = [some s.node0] ∧
      FormAt st1.data.dmem (off (fr0 m0) 56) (constant 0) (some s.node0) ∧ s.node0.addr = g 49 ∧
      NodeAt st1.data.dmem 0 none s.node0 := fun s hat => by
    obtain ⟨-, -, -, hl, hfs⟩ := hat
    obtain ⟨t, hst⟩ := List.length_eq_one_iff.mp (show s.forms.length = 1 from hl)
    have hf := (hfs 0 (by decide) (by simp [hst])).1
    simp only [hst, List.getElem_cons_zero] at hf
    rcases t with _ | n
    · exact absurd hf.2.2 (by simp [constant, FormRs.term])
    have hn : s.node0 = n := by simp [GShape.node0, hst]
    rw [hn, hst]
    have hf0 := hf
    obtain ⟨h, h0, h8, -, hna, -⟩ := hf
    have h8' : UsizeAt st1.data.dmem (off (fr0 m0) 64) h := by
      rwa [show off (off (fr0 m0) 56) 8 = off (fr0 m0) 64 by
        rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]] at h8
    obtain rfl : h = 0 := UsizeAt.unique h8' h64
    exact ⟨rfl, hf0, BitVec.eq_of_toNat_eq (UsizeAt.unique h0 h56), hna⟩
  refine Eventually.mono (g_callG (Sr := Clone.cloneStack Sr 0) (l := Clone.cloneSubtreeLabel) (B := gK)
    (σs := []) (res := []) (padF := fun g => [(g 52, 48)]) (r := rZ) (rk := rZ) (r' := rK) (ws := [(408, 24)])
    (Pc := fun σ s => Clone.ClonePre rt (Clone.cloneStack Sr 0) σ 0 none s.node0)
    (Qc := fun σ s => Clone.ClonePost rt (Clone.cloneStack Sr 0) σ 0 s.node0)
    (fun σ s => hcl _ σ 0 none _ le_rfl) hSr hpre hA0 (by decide) rfl (by decide) rfl rfl rfl rfl (by decide) hA
    hm hpc hF (by decide) gB34_call (by decide) hr1 (by decide) (by decide) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun σ s hrt hperm hnb hat hrsp hk0 hdf => ?_) (fun s hat => ?_) (Q := fun _ => True) fun _ => trivial)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- `clone_subtree`'s precondition
    obtain ⟨hst, hf, haddr, hna⟩ := hnode s hat
    have hfb : s.node0.blocks.Sublist (s.blocks rZ) := by
      have : s.node0.blocks = s.forms.flatMap formBlocks := by rw [hst]; simp [formBlocks]
      rw [this, GShape.blocks]
      exact List.sublist_append_right _ _
    have hsl : s.node0.blocks.Sublist ([(g 52, 48)] ++ (g 22, 624) :: s.blocks rZ) :=
      hfb.trans ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _))
    have hsub : ∀ x ∈ s.node0.blocks, x ∈ [(g 52, 48)] ++ (g 22, 624) :: s.blocks rZ := fun x hx => hsl.subset hx
    exact clonePre_of hpre hSr hrt hrsp hk0 hdf (by omega) (by omega) hrdi (by rw [hrsi, haddr]) hrdx hna
      (by rw [Clone.count, hf.choose_spec.2.2.2.2]; exact hf.choose_spec.2.2.1.1)
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      ((live_pairwise hrt hperm).sublist hsl)
  · -- the call takes nothing and writes no record
    obtain ⟨hst, hf, -, -⟩ := hnode s hat
    refine ⟨s, [], [], hat, by simp, cutG_born (by simp) (by simp [blksAt]), fun σ d2 hq => ?_⟩
    obtain ⟨σ', n', bs, hpost, hno, -, hr0, hr8, hr16, hn', he, hbs, hnew, hdf2, hhk⟩ := hq
    refine ⟨σ', bs, _, hpost.give _, fun a h => .inl ⟨(408, 24), List.mem_singleton_self _, by rw [← hrdi]; exact h⟩,
      fun a h _ => hno a h, ⟨[], bs, [], ⟨σ.live, by simp, by simpa using hnew.2.2⟩, by simp, by simp⟩,
      fun b hb i hi => ?_, hdf2, hhk, fun _ hat2 => ?_⟩
    · obtain h | h | h := ((hnew.1 b hb).2.2 i hi).1
      · exact .inl h
      · exact .inr (.inl h)
      · exact h.elim
    · have hc : FormAt d2.dmem (off (fr0 m0) 408) (constant 0) (some n') := by
        rw [off, ← hrdi]
        refine ⟨0, hr0, hr8, ?_, hn', ?_⟩
        · rw [Clone.count, show s.node0.entries = (constant 0).terms from hf.choose_spec.2.2.2.2] at hr16
          exact hr16
        · rw [he, hf.choose_spec.2.2.2.2]
      obtain ⟨h1, h2⟩ := hat2.push hc fun _ i hi => ⟨0, by
        obtain rfl : i = 0 := by omega
        rw [show off (fr0 m0) 408 = reg st1.data .rdi by rw [hrdi]]
        exact hr8, le_refl _⟩
      refine ⟨_, h1, ?_⟩
      have h2' : GShape.blocks rK { s with forms := s.forms ++ [some n'] } = s.blocks rZ ++ n'.blocks := h2
      rw [h2', List.nil_append]
      exact List.perm_append_comm.trans (hbs.symm.append_right _)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
