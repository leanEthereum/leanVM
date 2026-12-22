module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Ops

/-!
# `tables`' phase G: the operands' vector and `bytecode`

From `gB17`, the leaf builds the second constant in the operands' buffer, copies the four forms from the frame into
it and writes the vector's header at the frame's 1144: the operands a record (`gB17_step`), their forms of height
`0` (`PV`). Then `Flushes::bytecode(pc, cnt_bc, OP_JUMP, operands)` pushes its row to JUMP's `Flushes` and frees the
operands (`gV_step`): `g_callG`, the call taking the `Flushes`' buffers and the operands' blocks, the rows already
pushed kept.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- `bytecode`'s operands: `col(o_c, 0)`, `col(o_d, 0)`, `col(o_f, 0)`, `constant(E::ZERO)` twice. -/
abbrev opsJ : List FormRs := [col 2 0, col 3 0, col 4 0, constant 0, constant 0]

/-- G's records at `gV`: JUMP's columns and `Flushes`, the operands at the frame's 1144. -/
abbrev rV : GRecs := { rS with vs := [(1144, opsJ)] }

/-- JUMP's `Flushes` after `bytecode`. -/
abbrev flB : FlushesRs := flS.bytecode 0 11 opJumpRs opsJ

/-- G's records at `gBC`. -/
abbrev rBC : GRecs := { named := true, fl := some flB }

/-- G's facts at `gV`: the operands a record, the buffer the header at the frame's 1144 names holding forms of
height `0`. -/
def PV [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  GFacts rt σ0 m0 14 rV [] g d ∧ ∃ p : BitVec 64, UsizeAt d.dmem (off (fr0 m0) 1152) p.toNat ∧ HeightsAt d.dmem p 5 0

/-- An empty `Vec<Form>`'s shape. -/
def vD : FormsShape := ⟨⟨0, 0⟩, []⟩

/-- Two bytes ranges of `d` that agree with `d0` at one and the same place of `d0`. -/
theorem Same.of_two {d0 d : DataMem} {a a' : BitVec 64} {n : Nat} (h1 : Same d0 d a a' n) (h2 : Same d0 d a a n) :
    Same d d a a' n := fun i hi => (h1 i hi).trans (h2 i hi).symm

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The operands a record**, from `gB17` to `gV`: the second constant in the buffer at 96, the four forms
copied into it, the header at the frame's 1144; the edge drops regions 10 and 11. -/
theorem gB17_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gB17 (GFacts rt σ0 m0 14 rO4 [(g 52, 120), (g 49, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gV (PV rt σ0 m0) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB17 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB17 = true := by decide
  have hun : (rO4.recs.all fun q => untouched wGB17.S0 0 q.1 q.2) = true := gB17_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm gB17_within (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (gB17.regions g)[10]? = some (g 52, 120) := rfl
  have h11 : (gB17.regions g)[11]? = some (g 49, 544) := rfl
  obtain ⟨h52, h52a⟩ := hA.p.2 (g 52, 120) (by simp)
  have hw := List.all_eq_true.mp gB17_words
  -- the second constant, the buffer's fifth form
  have hc5 := inline_const hA hm h10 (o := 96) (by omega) h11
    (List.all_eq_true.mpr fun w hw' => hw w (List.mem_append_left _ hw')) gB17_len
  -- the header
  have hhd : ∀ (o : Nat) (v : Sym), (⟨0, o, 8, v⟩ : Write) ∈
      [(⟨0, 1144, 8, .lit 5⟩ : Write), ⟨0, 1152, 8, .ptr 10 0⟩, ⟨0, 1160, 8, .lit 5⟩] → o + 8 ≤ 2072 →
      UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 o) (v.eval (gB17.envAt k g st.data)).toNat :=
    fun o v hmem ho => usize_has hA hm (hw _ (List.mem_append_right _ hmem)) hb0 ho
  have e0 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 1144) 5 := hhd 1144 (.lit 5) (by simp) (by omega)
  have e16 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 1160) 5 := hhd 1160 (.lit 5) (by simp) (by omega)
  have e8 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 1152) (g 52).toNat := by
    have := hhd 1152 (.ptr 10 0) (by simp) (by omega)
    rwa [show (Sym.ptr 10 0).eval (gB17.envAt k g st.data) = g 52 by
      show (gB17.envAt k g st.data).base 10 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq h10]
      exact BitVec.add_zero _] at this
  -- the four forms copied, their heights `0`
  have hhts : ∀ i, i < 4 → UsizeAt st1.data.dmem (g 52 + BitVec.ofNat 64 (24 * i + 8)) 0 := fun i hi => by
    have hcp := List.all_eq_true.mp gB17_copies i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true] at hcp
    exact usize_leaf hm h10 (by omega) (wrote_spec hcp.2)
  have hcopy : ∀ i, i < 4 → ∀ {f : FormRs} {t : Option Node},
      FormAt st1.data.dmem (off (fr0 m0) (opsO.getD i 0)) f t → FormAt st1.data.dmem (off (g 52) (24 * i)) f t ∧
        UsizeAt st1.data.dmem (g 52 + BitVec.ofNat 64 (24 * i + 8)) 0 := by
    intro i hi f t hf
    have hcp := List.all_eq_true.mp gB17_copies i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true] at hcp
    obtain ⟨⟨hr, hl⟩, -⟩ := hcp
    have ho : opsO.getD i 0 + 24 ≤ 2064 := by interval_cases i <;> decide
    have hrec : untouched wGB17.S0 0 (opsO.getD i 0) 24 = true :=
      List.all_eq_true.mp gB17_writes (opsO.getD i 0, 24) (by interval_cases i <;> decide)
    have hht : hasWord gB17 wGB17.S0 ⟨0, opsO.getD i 0 + 8, 8, .lit 0⟩ = true :=
      List.all_eq_true.mp gB17_hts _ (by interval_cases i <;> decide)
    have hmap : ∀ o', o' + 8 ≤ 2072 → Mapped (gB17.envAt k g st.data).mem0
        ((gB17.envAt k g st.data).base 0 + BitVec.ofNat 64 o') (8 * 1) := fun o' ho' j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have hut := untouched_same hm hb0 (by omega) hrec
    have hs0 := copy_same hm h10 (od := 24 * i) (by omega) hr (hmap _ (by omega))
    have hs16 := copy_same hm h10 (od := 24 * i + 16) (by omega) hl (hmap _ (by omega))
    rw [Env.base_eq hb0] at hs0 hs16
    have h8 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 (opsO.getD i 0 + 8)) 0 :=
      usize_has hA hm hht hb0 (by show opsO.getD i 0 + 8 + 8 ≤ 2072; omega)
    have h8' := hhts i hi
    refine ⟨FormAt.copy hf (by simp only [off, addr_add]; exact h8)
      (Same.of_two hs0 (hut.head (by omega))) ?_ (by simp only [off, addr_add]; exact h8'), h8'⟩
    have h16 := hut.sub (k := 16) (m := 8) (by omega)
    simp only [off, addr_add] at h16 ⊢
    exact Same.of_two hs16 h16
  have hF2 : GFacts rt σ0 m0 14 rV [] g st1.data := GFacts.regroup hF (fun _ h => nomatch h) fun s hat => by
    obtain ⟨⟨ht, hvl, -⟩, hcol, hfl, hl, hfs⟩ := hat
    have hv0 : s.vecs = [] := List.length_eq_zero_iff.mp hvl
    obtain ⟨t0, t1, t2, t3, hst⟩ : ∃ t0 t1 t2 t3, s.forms = [t0, t1, t2, t3] := by
      have hl' : s.forms.length = 4 := hl
      generalize s.forms = l at hl' ⊢
      rcases l with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
        first | exact ⟨_, _, _, _, rfl⟩ | simp at hl'
    have hc : ∀ i (hi : i < 4) {f : FormRs} {t : Option Node},
        FormAt st1.data.dmem (off (fr0 m0) (opsO.getD i 0)) f t → FormAt st1.data.dmem (off (g 52) (24 * i)) f t :=
      fun i hi f t hf => (hcopy i hi hf).1
    have c0 := hc 0 (by decide) (hfs 0 (by decide) (by rw [hl]; decide))
    have c1 := hc 1 (by decide) (hfs 1 (by decide) (by rw [hl]; decide))
    have c2 := hc 2 (by decide) (hfs 2 (by decide) (by rw [hl]; decide))
    have c3 := hc 3 (by decide) (hfs 3 (by decide) (by rw [hl]; decide))
    simp only [hst, List.getElem_cons_zero, List.getElem_cons_succ] at c0 c1 c2 c3
    refine ⟨{ s with forms := [], vecs := [⟨⟨5, g 52⟩, [t0, t1, t2, t3, some (constNode (g 49))]⟩] },
      ⟨⟨ht, rfl, fun i h _ => ?_⟩, hcol, hfl, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩, ?_⟩
    · obtain rfl : i = 0 := by simpa using h
      refine ⟨Term.vecHdrAt_words (o := 1144) (b := ⟨5, g 52⟩) e0 e8 e16 (le_refl _)
        (by show (5 : Nat) < 2 ^ 63; decide) h52 h52a, rfl,
        fun j hj _ => ?_⟩
      have hj5 : j < 5 := hj
      interval_cases j
      · exact c0
      · exact c1
      · exact c2
      · exact c3
      · exact hc5
    · refine List.perm_iff_count.mpr fun a => ?_
      simp [GShape.blocks, FormsShape.blocks, Buf.block, hv0, hst, constNode_blocks, List.count_append,
        List.count_cons]
      omega
  refine g_drop (B := gV) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl (by decide) hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB17_edge gB17_cov (P := PV rt σ0 m0)
    ⟨hF2, g 52, by rw [off]; exact e8, fun i hi => ⟨0, ?_, le_refl _⟩⟩
  rw [off]
  by_cases h4 : i < 4
  · exact hhts i h4
  · obtain rfl : i = 4 := by omega
    exact usize_has hA hm (hw ⟨10, 104, 8, .lit 0⟩ (by simp [formWr])) h10 (by show 104 + 8 ≤ 120; omega)

/-- **`bytecode(pc, cnt_bc, OP_JUMP, operands)`**, from `gV` to `gBC`: JUMP's `Flushes` its second row, the operands
freed. -/
theorem gV_step (hp : Placed code k) (hbc : BytecodeSpec rt Sr) (hSr : bytecodeStack Sr 0 + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gV (PV rt σ0 m0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gBC
      (GFacts rt σ0 m0 14 rBC []) g' st') st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGV ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := gV_regs
  have hA0 : Std0 gV = true := by decide
  have hw := callOk2_within gV_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rV.recs.all fun q => untouched wGV.S0 0 q.1 q.2) = true := gV_writes
  have hA' := hA.reP (P' := GFacts rt σ0 m0 14 rV []) hA.p.1
  have hF := GFacts.leaf hpre hS hA' hA0 hm hw (fun h => .inl h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  -- the operands' heights, kept: the leaf writes only the frame, and the record's header at 1144 not
  obtain ⟨p, hp8, hpH⟩ := hA.p.2
  have hp8' : UsizeAt st1.data.dmem (off (fr0 m0) 1152) p.toNat := by
    have hu := (untouched_same hm hb0 (o := 1144) (n := 24) (by omega)
      (List.all_eq_true.mp hun (1144, 24) (by decide))).sub (k := 8) (m := 8) (by omega)
    rw [Term.off_add] at hu
    rw [off] at hp8 ⊢
    exact UsizeAt.move hp8 hu
  have hpH' : HeightsAt st1.data.dmem p 5 0 := by
    obtain ⟨s0, hat0, hkeep⟩ := GFacts.leaf_keep hpre hS hA' hA0 hm hw
    obtain ⟨v0, hv0⟩ := List.length_eq_one_iff.mp hat0.1.2.1
    have hfv : FormsAt st.data.dmem (off (fr0 m0) 1144) opsJ v0 := by
      have := hat0.1.2.2 0 (by decide) (by simp [hv0])
      simpa [hv0] using this
    have hptr : p = v0.buf.ptr := by
      have h8 := hfv.1.2.1
      rw [show off (off (fr0 m0) 1144) 8 = off (fr0 m0) 1152 by
        rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]] at h8
      exact BitVec.eq_of_toNat_eq (UsizeAt.unique hp8 h8)
    subst hptr
    intro i hi
    obtain ⟨h, hu, hh⟩ := hpH i hi
    refine ⟨h, UsizeAt.move hu fun j hj => hkeep _ ?_, hh⟩
    obtain ⟨y, hy, hya⟩ := Buf.inElem (size := 24) (len := 5) (b := v0.buf) (i := i) (j := 8 + j) hfv.1.2.2.2.1 hi
      (by omega)
    refine ⟨y, ?_, ?_⟩
    · simp only [GShape.blocks, List.mem_append, List.mem_flatMap, hv0, FormsShape.blocks, List.mem_singleton,
        exists_eq_left]
      exact .inl (.inl (.inl (.inr (.inl hy))))
    · simp only [off, addr_add] at hya ⊢
      rwa [show 24 * i + (8 + j) = 24 * i + 8 + j by omega] at hya
  have hreg : ∀ (r : Reg64) (o : Nat), wGV.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 o := fun r o h => by
    rw [show reg st1.data r = _ from hm.regs r _ h]
    show (gV.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrdi := hreg .rdi 280 hr2
  have hr8 := hreg .r8 1144 hr6
  have hrsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    show (g 31).toNat = 0
    rw [show g 31 = 0 from hA.p.1.1.2.1.2 0 (by omega)]
    rfl
  have hrdx : (reg st1.data .rdx).toNat = 11 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 43).toNat = 11
    rw [show g 43 = 11 from hA.p.1.1.2.1.2 12 (by omega)]
    rfl
  have hrcx : (reg st1.data .rcx).toNat = 4 := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hr5]
    rfl
  -- the records' shape: one vector, no form
  have hshape : ∀ s, GAt rV st1.data.dmem (fr0 m0) s → ∃ v0, s.vecs = [v0] ∧ s.forms = [] ∧
      s.vecs.getD 0 vD = v0 := fun s hat => by
    obtain ⟨v0, hv0⟩ := List.length_eq_one_iff.mp hat.1.2.1
    exact ⟨v0, hv0, List.length_eq_zero_iff.mp hat.2.2.2.1, by rw [hv0]; rfl⟩
  refine Eventually.mono (g_callG (Sr := bytecodeStack Sr 0) (l := bytecodeLabel) (B := gBC) (σs := []) (res := [])
    (padF := fun _ => []) (r := rV) (rk := { named := true }) (r' := rBC) (ws := [(280, 48), (1144, 24)])
    (Pc := fun σ s => BytecodePre rt (bytecodeStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf flS.push.length
      flS.pull.length opsJ (s.vecs.getD 0 vD))
    (Qc := fun σ s => BytecodePost rt (bytecodeStack Sr 0) σ s.fl.push.buf s.fl.pull.buf flS.push.length
      flS.pull.length opsJ (s.vecs.getD 0 vD))
    (fun σ s => hbc _ 0 σ _ _ _ _ _ _ le_rfl) hSr hpre hA0 (by decide) rfl (by decide) rfl rfl rfl rfl (by decide) hA
    hm hpc hF (by decide) gV_call (by decide) hr1 (by decide) (by decide) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun σ s hrt hperm hnb hat hrsp hk0 hdf => ?_) (fun s hat => ?_) (Q := fun _ => True) fun _ => trivial)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- `bytecode`'s precondition
    obtain ⟨v0, hv0, hsf, hge⟩ := hshape s hat
    obtain ⟨⟨-, -, hvs⟩, -, hfl, -, -⟩ := hat
    obtain ⟨hfl, hcap⟩ := hfl flS rfl
    have hfv : FormsAt st1.data.dmem (off (fr0 m0) 1144) opsJ v0 := by
      have := hvs 0 (by decide) (by simp [hv0])
      simpa [hv0] using this
    -- the blocks the call takes: the `Flushes`' buffers and the operands'
    let bl := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ v0.blocks
    let rest := (g 22, 624) :: (s.t.blocks ++ (s.cols.block 24 ++ s.names.flatMap (·.block 1)) ++
      s.fl.push.rows.flatMap FormsShape.blocks ++ s.fl.pull.rows.flatMap FormsShape.blocks)
    have hL : ([] ++ (g 22, 624) :: s.blocks rV).Perm (bl ++ rest) := List.perm_iff_count.mpr fun a => by
      simp [bl, rest, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hv0, hsf, List.count_append,
        List.count_cons]
      omega
    have hsub : ∀ x ∈ bl, x ∈ [] ++ (g 22, 624) :: s.blocks rV := fun x hx =>
      hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    obtain ⟨hE, hSelf, hArgs, hCon⟩ := flushesArgs_of hpre hSr hrt hrsp hk0 hdf hrod (ws := [(280, 48), (1144, 24)])
      (by decide) (by decide) hfl hcap (bl := v0.blocks)
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      (fun x hx => FormsShape.blocks_pos hx) hbp
    -- the operands' heights, from the header's pointer
    have hptr : p = v0.buf.ptr := by
      have h8 := hfv.1.2.1
      rw [show off (off (fr0 m0) 1144) 8 = off (fr0 m0) 1152 by
        rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]] at h8
      exact BitVec.eq_of_toNat_eq (UsizeAt.unique hp8' h8)
    show BytecodePre rt (bytecodeStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf flS.push.length flS.pull.length opsJ
      (s.vecs.getD 0 vD) st1.data
    rw [hge]
    unfold BytecodePre
    rw [hrdi, hr8]
    exact ⟨hE, hSelf, hfv, hptr ▸ hpH', hArgs, hCon⟩
  · -- the call takes JUMP's `Flushes`' buffers and the operands, keeps its rows, the tables and the columns
    obtain ⟨v0, hv0, hsf, hge⟩ := hshape s hat
    obtain ⟨⟨ht, -, -⟩, hcol, hfl, hl, -⟩ := hat
    obtain ⟨hfl, -⟩ := hfl flS rfl
    let gone := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ v0.blocks
    let Y := s.fl.push.rows.flatMap FormsShape.blocks ++ s.fl.pull.rows.flatMap FormsShape.blocks
    have hgo : ∀ {a}, InRegions (s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24) a → InRegions gone a :=
      fun h => h.imp fun y hy => ⟨List.mem_append_left _ hy.1, hy.2⟩
    refine ⟨{ s with vecs := [] }, gone, Y, ⟨⟨ht, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩, hcol,
      fun f hf => absurd hf (by simp), hl, fun i h => absurd h (Nat.not_lt_zero _)⟩,
      List.perm_iff_count.mpr fun a => ?_, cutG_born (by simp) (by simp [blksAt]), fun σ d2 hq => ?_⟩
    · simp [gone, Y, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hv0, hsf, List.count_append]
      omega
    beta_reduce at hq
    rw [hge] at hq
    obtain ⟨σ', bP', bL', sP, sL, hpost, hvP, hvL, hcP, hcL, hbyP, hbyL, hfP, hfL, hrest⟩ := hq
    dsimp only at hrest
    obtain ⟨-, hswap, hbP, hbL, hfr, -, hno, hdf2⟩ := hrest
    refine ⟨σ', bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++ sL.blocks), _, hpost, fun a h => ?_,
      fun a h hg => ?_, ⟨_, _, [], hswap, by rw [List.append_nil], by rw [List.append_nil]⟩, fun b hb i hi => ?_,
      hdf2, fun hagY hat2 => ?_⟩
    · rcases h with h | h
      · exact .inl ⟨(280, 48), List.mem_cons_self, by rw [← hrdi]; exact h⟩
      · exact .inr h
    · rcases h with h | h
      · exact hno a ⟨(reg st1.data .rdi, 48), List.mem_cons_self, h⟩
      · exact absurd h hg
    · rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · rcases hbP with rfl | hbP
          · exact .inr (.inr (hgo ⟨b, List.mem_append_left _ hb, inRange_add hi⟩))
          · exact ((hbP b hb).2.2 i hi).1.imp_right (Or.imp_right hgo)
        · rcases hbL with rfl | hbL
          · exact .inr (.inr (hgo ⟨b, List.mem_append_right _ hb, inRange_add hi⟩))
          · exact ((hbL b hb).2.2 i hi).1.imp_right (Or.imp_right hgo)
      · exact ((hfr b hb).2.2 i hi).1.imp_right (Or.imp_right fun h =>
          h.imp fun y hy => ⟨List.mem_append_right _ hy.1, hy.2⟩)
    · -- JUMP's `Flushes` with its second row
      rw [hrsi, hrdx, hrcx] at hfP hfL
      rw [hrdi] at hvP hvL
      have hfl2 := hfl.pair (d' := d2.dmem) (FormssAt.mapped hfl.1) (FormssAt.mapped hfl.2) hagY hvP hvL hbyP
        hbyL hfP hfL
      refine ⟨⟨s.t, s.cols, s.names, ⟨⟨bP', s.fl.push.rows ++ [sP]⟩, ⟨bL', s.fl.pull.rows ++ [sL]⟩⟩, [], []⟩,
        ⟨hat2.1, hat2.2.1, fun f hf => ?_, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩, ?_⟩
      · obtain rfl := Option.some.inj hf
        exact ⟨hfl2, hcP, hcL⟩
      · refine List.perm_iff_count.mpr fun a => ?_
        simp [Y, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hsf, List.count_append]
        omega

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
