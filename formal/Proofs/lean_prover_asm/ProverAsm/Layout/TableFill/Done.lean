module

public import ProverAsm.Layout.TableFill.CallPre
public import ProverAsm.Layout.TableFill.End
public import ProverX64V3Clmul.Ntt.Transform.ValDisp

/-!
# `Table::fill`: the dispatch's end

`doneP_of`: at the kit's end (`AtDoneK`) of the fill's dispatch, from a head where the fill's facts held
(`HeadMem`, `HeadInv`, `FillHead`), with `FillValN` of the call, `DoneP`: the runtime and the pool after a call that
dispatches from the entry (`DispatchRt`, the entry's to the head's by `DispatchRt.of_agree`, then the kit's), memory
the entry's but where code that dispatches may write and the fill's bytes (`FillW`), `IN_TASK` clear, `TABLES` in
place and its new buffers new, `filled`, the windows and their columns.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverAsm.Commit.X64 (InRange.exists inRange_add not_inRange_of_apart')
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- A nonempty window and `filled`, and a nonempty window and `IN_TASK`, are apart. -/
theorem win_apart {r : BitVec 64 × Nat} (hr : r ∈ c.a.regions) (hp : 0 < r.2) :
    Apart r.1 r.2 (off c.ctx 96) 8 ∧ Apart r.1 r.2 c.it 1 := by
  have h : ((c.a.regions ++ [(off c.ctx 96, 8), (c.it, 1)]).filter
      fun r : BitVec 64 × Nat ↦ decide (0 < r.2)).Pairwise
      fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2 := pw_filter_left (pw_wsvt he)
  exact ⟨rel_filter_append h hr List.mem_cons_self hp (Nat.succ_pos _),
    rel_filter_append h hr (List.mem_cons_of_mem _ List.mem_cons_self) hp Nat.one_pos⟩

/-- A byte of a nonempty window is not `filled`'s or `IN_TASK`'s. -/
theorem win_not {p : BitVec 64} (h : InRegions c.a.regions p) :
    ¬ InRange (off c.ctx 96) 8 p ∧ ¬ InRange c.it 1 p := by
  obtain ⟨r, hr, hin⟩ := h
  have hp := pos_of_inRange hin
  have hw : r ∈ c.ws ++ vtR ++ tlR := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))
  have hnw := (he.reg hw hp).1.1
  obtain ⟨h1, h2⟩ := win_apart he hr hp
  exact ⟨not_inRange_of_apart' h1 hnw (he.reg filled_mem (Nat.succ_pos _)).1.1 hin,
    not_inRange_of_apart' h2 hnw (he.reg it_mem Nat.one_pos).1.1 hin⟩

/-- A byte of the call's stack below the entry's RSP is one of the `S` bytes below it. -/
theorem scratch_of_lt {p : BitVec 64} (h : scratchRet c.m0 c.S p) (hlt : p.toNat < (rspOf c.m0).toNat) :
    scratch c.m0 c.S p := by
  have h0 := he.rtPre.1.1
  have hnw := stack_nw he
  unfold scratchRet at h
  unfold scratch
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at h
  rw [inRange_iff (by omega)]
  rw [rsp_sub h0] at h ⊢
  omega

/-- `IN_TASK` clear at the entry, as a byte. -/
theorem it_zero : c.m0.dmem.get? c.it = some 0 := by
  have h1 := he.inTask.1 0 (by decide)
  rw [show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _] at h1
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1
  have h2 := he.inTask.2
  rw [Std.ExtHashMap.get?_eq_getElem?] at hx
  simp [wordOf, hx] at h2
  rw [Std.ExtHashMap.get?_eq_getElem?, hx]
  congr 1
  exact UInt8.toNat_inj.mp h2

end

/-- A column of an empty window is empty. -/
theorem size_col0 {kind : TableKind} {a : FillArgs} {i : Nat} (hi : i < a.windows.length) (h0 : a.windows[i].2 = 0) :
    ((kind.fill (a.ctx kind) a.out).getD i #[]).size = 0 := by
  have : (a.out.getD i #[]).size = 0 := by simp [FillArgs.out, Array.getD_eq_getD_getElem?, hi, h0]
  rw [← this]
  cases kind <;> exact (ProverAsm.Contract.Layout.runs_inv _ _ _ _ _ _ i).1

section
variable [Host] {O : Offs} {c : Call} (he : Entry c) (hO : FrameNums O c) {K : DispSite}
  (hK : K.fsz = O.fsz + 16) {w0 : Nat} {σc : RtState} {d0 : MachineData} (hd : HeadMem c σc d0.dmem)
  (hI : HeadInv K (kctx O c w0) σc c.sc.lines d0) {y : FillEnv} (hH : FillHead O K c y d0)
include he hO hK hd hI hH

/-- **At the dispatch's end**, `DoneP`. -/
theorem doneP_of (htb : c.sc.tbs 0 = c.tb) (hsl : ∀ s ∈ K.slots, s.1 + s.2.1 + 8 ≤ K.fsz) {k : Nat}
    {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {st : MachineState}
    (hA : AtDoneK K k (kctx O c w0) σc c.sc.lines (fillBf c) (FillValN c.kind c.a c.T) d0 σ' lines' st)
    (g : Nat → BitVec 64) : DoneP c g st.data := by
  have hf : FrameOk K (kctx O c w0) := hI.fr
  have hstk : ∀ {q}, K.Stk (kctx O c w0) q → scratchRet c.m0 c.S q := (kstk_iff hO hK w0).mp
  obtain ⟨hk0, hs0⟩ := hA.same
  obtain ⟨m, m', ⟨⟨hks, hgt', hfresh', hbuilt', hoffL⟩, hnl⟩, -, hE⟩ := hA.eff
  have hkm : Kept c.m0.dmem m.dmem := Kept.trans hd.1 hE.k1
  have hcol := fillColRegions_eq (kind := c.kind) hH.wins
  have colWs : ∀ p, InRegions (fillColRegions c.kind c.a) p → InRegions c.a.regions p := fun p ⟨r, hr, hin⟩ ↦ by
    rw [hcol] at hr
    exact ⟨r, (List.mem_filter.mp hr).1, hin⟩
  have hown : ∀ q, σc.own q → c.σ.own q ∨ (c.m0.dmem.get? q).isNone := hd.2.2.2.2
  -- what the claims read besides the environment: the entry's at the head, the call and the end
  have ro0 : ∀ p, c.a.reads p ∨ InRegions fillRodata p ∨ InRange gtA 56 p ∨ InRegions (gPowBlocks c.m0.dmem) p →
      d0.dmem.get? p = c.m0.dmem.get? p := fun p h ↦ by
    obtain ⟨hs, hws, ho, hm, -, -⟩ := ro_facts he h
    exact hd.2.1 p (fun h ↦ hs (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))) (not_filled_of_ws hws) ho hm
  have roM : ∀ p, c.a.reads p ∨ InRegions fillRodata p ∨ InRange gtA 56 p ∨ InRegions (gPowBlocks c.m0.dmem) p →
      m.dmem.get? p = c.m0.dmem.get? p := fun p h ↦ (hE.s1 p (ro_notPub he hO hK hd h)).trans (ro0 p h)
  have hbm : TablesBuilt m.dmem ↔ TablesBuilt c.m0.dmem :=
    tablesBuilt_iff fun p hp ↦ roM p (.inr (.inr (.inl hp)))
  have hgbm : gPowBlocks m.dmem = gPowBlocks c.m0.dmem := gPowBlocks_agree fun p hp ↦ roM p (.inr (.inr (.inl hp)))
  have hgbst : gPowBlocks st.data.dmem = gPowBlocks m'.dmem :=
    gPowBlocks_agree fun p hp ↦ hE.s3 p (ro_notPub he hO hK hd (.inr (.inr (.inl hp))))
  -- the runtime and the pool
  have h0 := ready_head he hd
  have hR : ∀ q, PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off d0.dmem q →
      ¬ K.Stk (kctx O c w0) q ∧ ¬ fillBf c q := fun q hq ↦ by
      have hc : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q ∨
          ∃ i < c.T, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q := by
        rcases hq with h | h | h | h | h | h
        · exact .inl (.inl ((poolMem_head he hd q).mp h))
        · exact .inl (.inr (.inl h))
        · exact .inl (.inr (.inr (.inl h)))
        · exact .inl (.inr (.inr (.inr (.inl h))))
        · exact .inl (.inr (.inr (.inr (.inr h))))
        · exact .inr h
      rcases hc with h | ⟨i, hi, h⟩
      · have hx := (he.shared.2.2.2 q h)
        refine ⟨fun hs ↦ hx.1 (hstk hs), ?_⟩
        rintro (hb | ⟨-, h56⟩)
        · obtain ⟨r, hr, hin⟩ := colWs q hb
          exact hx.2.2.2 ⟨r, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ hr))), hin⟩
        · exact hx.2.2.2 ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_singleton_self _))), h56⟩
      · have hsc : InRegions (c.sc.regions c.T) q := ⟨_, cell_mem hi, h⟩
        refine ⟨fun hs ↦ (sc_off he hsc).1 (hstk hs), ?_⟩
        rintro (hb | ⟨-, h56⟩)
        · exact (sc_off he hsc).2 (win_ws (colWs q hb))
        · exact (rod_off he (.inr (.inl h56))).1.2.2 i hi (.inl h)
  have hrt2 := ProverX64V3Clmul.Ntt.Transform.atDone_dispatchRt hI h0 hA (fun q hq ↦ (hR q hq).1)
    (fun q hq ↦ (hR q (by
      rcases hq with h | h | h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h))),
        .inr (.inr (.inr (.inr (.inl h))))])).2)
    (fun i hi q h ↦ by
      have hsc : InRegions (c.sc.regions c.T) q := ⟨_, cell_mem hi, h⟩
      refine ⟨fun he' ↦ (sc_off he hsc).2 ⟨_, it_ws_mem, he' ▸ inRange_self _⟩, fun hpm ↦ ?_⟩
      exact (he.shared.2.2.2 _ (.inl ((poolMem_head he hd q).mp hpm))).2.2.2
        ⟨_, List.mem_append_left _ (cell_mem hi), h⟩)
    (by show c.tb + _ = c.sc.tbs 0 + _; rw [htb])
    (fun i hi q h hpm ↦ (he.shared.2.2.2 _ (.inl ((poolMem_head he hd q).mp hpm))).2.2.2
      ⟨_, List.mem_append_left _ (line_mem hi), h⟩)
  have hrt1 : DispatchRt c.rt c.σ σc c.pool c.wp c.cell c.T c.sc [] c.sc.lines c.m0 d0 :=
    DispatchRt.of_agree hI.rt he.ready hd.1 (fun q hq _ ↦ by
      rcases hq with h | h | h | h | h | ⟨i, hi, h⟩
      · exact keep_dr he hd (.inl h)
      · exact keep_dr he hd (.inr (.inl h))
      · exact keep_dr he hd (.inr (.inr (.inl h)))
      · exact keep_dr he hd (.inr (.inr (.inr (.inl h))))
      · exact keep_dr he hd (.inr (.inr (.inr (.inr h))))
      · exact keep_cell he hd hi h) hd.2.2.2.1 hown
  have hrt := DispatchRt.trans hrt1 hrt2 hd.1 ⟨he.rtPre.2.1, he.rtPre.2.2.1, he.rtPre.2.2.2.2.1⟩ he.ready
    (fun b hb ↦ by cases hb)
  -- the frame's bytes the dispatch writes, below the entry's RSP
  have hbase : (kctx O c w0).base.toNat + K.fsz = (rspOf c.m0).toNat + 8 := by
    have := he.rtPre.1.1; have := hO.le; have := hO.pos
    have e1 : (fb O c).toNat = (rspOf c.m0).toNat - O.fsz := rsp_sub (by omega)
    have e2 : (fb O c - 8#64).toNat = (rspOf c.m0).toNat - O.fsz - 8 := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, rsp_sub (by omega), e1]
    show (fb O c - 8#64).toNat + K.fsz = _
    rw [e2, hK]; omega
  have frameScr : ∀ {q}, K.Stk (kctx O c w0) q → q.toNat + 8 < (kctx O c w0).base.toNat + K.fsz →
      scratch c.m0 c.S q := fun hq hlt ↦ scratch_of_lt he (hstk hq) (by omega)
  have dispW : ∀ q, DispW K (kctx O c w0) d0 q → q = c.it ∨ PoolMem c.pool c.wp c.T c.m0.dmem q ∨
      scratch c.m0 c.S q := by
    have := hf.top; have := hf.f16; have := hO.al; have := hO.pos
    rintro q (h | h | ⟨s, hs, hin⟩ | ⟨-, h⟩ | h)
    · exact .inl h
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
      refine .inr (.inr (frameScr (hf.frame_stk ?_) (by rw [hK] at *; omega)))
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega
    · have h1 := hsl s hs
      have hb : ((kctx O c w0).base + BitVec.ofNat 64 s.1).toNat = (kctx O c w0).base.toNat + s.1 :=
        hf.base_add (by omega)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hb]; omega), hb] at hin
      refine .inr (.inr (frameScr (hf.frame_stk ?_) (by omega)))
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega
    · exact .inr (.inl ((poolMem_head he hd q).mp h))
    · obtain ⟨h1, h2⟩ := hf.out_stack h
      exact .inr (.inr (frameScr h1 (by omega)))
  -- the bytes the claims kept, as `TABLES`' new buffers
  have nlW : ∀ p, NewLive c.σ σ' c.T c.sc.lines lines' p → FillW c st.data.dmem p := by
    rintro p ⟨b, hb, hold, hnl', hin⟩
    have hold' : b ∉ σc.live ∨ ∃ i < c.T, b = lineBlock (c.sc.lines i) := by rwa [hd.2.2.2.1]
    rcases hnl b hb hold' with hbm' | ⟨i, hi, he'⟩
    · by_cases hbu : TablesBuilt c.m0.dmem
      · exfalso
        rw [hbuilt' (hbm.mpr hbu), hgbm] at hbm'
        have hl := gPowBlocks_live he.gTables.2 b hbm'
        rcases hold with h | ⟨j, hj, rfl⟩
        · exact h hl
        · have hpos := (he.rtPre.2.2.1.2.2 _ hl).2.2.2.2.1
          have hq : InRange (lineBlock (c.sc.lines j)).1 (lineBlock (c.sc.lines j)).2
              ((lineBlock (c.sc.lines j)).1 + BitVec.ofNat 64 0) := inRange_off _ hpos
          exact (ro_facts he (.inr (.inr (.inr ⟨_, hbm', hq⟩)))).2.2.2.2.2.2.2 j hj (.inr hq)
      · exact .inr (.inr ⟨hbu, .inr ⟨b, hgbst ▸ hbm', hin⟩⟩)
    · exact absurd he' (hnl' i hi)
  -- what the runtime could change at the call
  have rtm : ∀ q, RtMem σc c.T c.sc.lines m.dmem q → RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
    rintro q (h | h | h)
    · exact (hown q h).elim .inl (.inr ∘ .inl)
    · exact .inr (.inl (isNone_of_kept hkm h))
    · exact .inr (.inr h)
  refine ⟨hA.df, σ', lines', hrt, fun p hp ↦ ?_, ?_, ⟨fun i hi ho ↦ ?_, ?_⟩, ?_, fun b hb ↦ ?_, ?_, hH.wins, fun i hi hh ↦ ?_⟩
  · -- memory: the entry's but where code that dispatches may write and the fill's bytes
    have hNW : ¬ FillW c st.data.dmem p := fun h ↦ hp (.inr h)
    have hNDM : ¬ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 p := fun h ↦
      hp (.inl ⟨h, fun hn ↦ hNW (nlW p hn)⟩)
    by_cases hit : p = c.it
    · subst hit
      rw [it_zero he]
      exact hE.it
    have hm : (c.m0.dmem.get? p).isSome := by
      by_contra h
      exact hNDM (.inr (.inr (.inl (by simpa using h))))
    rw [hs0 p ?_, hd.2.1 p (fun h ↦ hNDM (.inl h)) (fun h ↦ hNW (.inr (.inl h))) (fun h ↦ hNDM (.inr (.inl h))) hm]
    rintro (h | h | h)
    · rcases dispW p h with h | h | h
      · exact hit h
      · exact hNDM (.inr (.inr (.inr (.inl h))))
      · exact hNDM (.inl h)
    · rcases h with h | ⟨hb, h56⟩
      · exact hNW (.inl (colWs p h))
      · exact hNW (.inr (.inr ⟨hb, .inl h56⟩))
    · rcases h with h | h | ⟨i, hi, hl⟩
      · rcases hown p h with h | h
        · exact hNDM (.inr (.inl h))
        · exact hNDM (.inr (.inr (.inl h)))
      · exact hNDM (.inr (.inr (.inl (isNone_of_kept hd.1 h))))
      · exact hNDM (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hl⟩)))))
  · -- `IN_TASK` clear
    have hit0 : st.data.dmem.get? c.it = some 0 := hE.it
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · obtain rfl : i = 0 := by omega
      rw [show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _, hit0]
      rfl
    · rw [Std.ExtHashMap.get?_eq_getElem?] at hit0; simp [wordOf, hit0]
  · -- `TABLES` none of the runtime's
    have hq : InRange gtA 56 (gtA + BitVec.ofNat 64 i) := inRange_add _ hi
    obtain ⟨-, -, hno, hm, -, hoff⟩ := ro_facts he (p := gtA + BitVec.ofNat 64 i) (.inr (.inr (.inl hq)))
    rcases hrt.2.2.2.2.2.2 _ ho with h | h | ⟨r, hr, hin⟩
    · exact hno h
    · exact not_isNone_of_isSome hm h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      exact hoff.2.2 j (List.mem_range.mp hj) (.inr hin)
  · -- `TABLES` in place
    refine gPowTablesMem_agree hgt' fun p hp ↦ ?_
    rcases hp with h56 | ⟨b, hb, hin⟩
    · exact hE.s3 p (ro_notPub he hO hK hd (.inr (.inr (.inl h56))))
    · by_cases hbu : TablesBuilt c.m0.dmem
      · rw [hbuilt' (hbm.mpr hbu), hgbm] at hb
        exact hE.s3 p (ro_notPub he hO hK hd (.inr (.inr (.inr ⟨b, hb, hin⟩))))
      · obtain ⟨i, hi, rfl⟩ := InRange.exists hin
        exact hE.s3 _ (rtMem_notPub hI hE.k1 (hfresh' (fun h ↦ hbu (hbm.mp h)) b hb i hi))
  · -- `TABLES`' new buffers new
    refine gPowBuiltFresh_of_rtMem he.rtPre.2.2.1 he.ready.2.2.2.1 fun hnb b hb i hi ↦ ?_
    rw [hgbst] at hb
    exact rtm _ (hfresh' (fun h ↦ hnb (hbm.mp h)) b hb i hi)
  · -- `TABLES`' buffers off the workers' scratches: on no line (`FillVal`), on no cell (the entry's)
    have hts := hrt.2.2.1.2.2.2.1
    have hb' : b ∈ gPowBlocks m'.dmem := hgbst ▸ hb
    refine ⟨fun i hi n p hn hp q hq hl ↦ ?_, fun i hi q hq hc ↦ ?_⟩
    · obtain ⟨-, h8, h16, -⟩ := (hts i hi).1
      have e1 : n = (lines' i).2 := hn.2.symm.trans h8.2
      have e2 : p = (lines' i).1 := BitVec.eq_of_toNat_eq (hp.2.symm.trans h16.2)
      subst e1 e2
      exact hoffL b hb' i hi q hq hl
    · have h0 := (he.ready.2.2.2.1 i hi).2.2.2 q hc
      by_cases hbu : TablesBuilt c.m0.dmem
      · rw [hbuilt' (hbm.mpr hbu), hgbm] at hb'
        exact (he.rodOff q ⟨b, List.mem_append_right _ hb', hq⟩).1.2.2 i hi (.inl hc)
      · obtain ⟨j, hj, rfl⟩ := InRange.exists hq
        rcases rtm _ (hfresh' (fun h ↦ hbu (hbm.mp h)) b hb' j hj) with h | h | ⟨i', hi', hl⟩
        · exact h0.1 h
        · have hmc := ((he.ready.2.2.2.1 i hi).1.2.2.2.2.2.2.2.2.1)
          obtain ⟨u, hu, e⟩ := InRange.exists hc
          rw [e] at h
          exact not_isNone_of_isSome (hmc u hu) h
        · by_cases hii : i = i'
          · subst hii; exact h0.2 hl
          · exact (he.ready.2.2.2.1 i hi).2.2.1 i' hi' hii _ (.inl hc) (.inr hl)
  · -- `filled`
    refine usizeAt_agree hH.filled fun i hi ↦ hs0 _ ?_
    have hq : InRange (off c.ctx 96) 8 (off c.ctx 96 + BitVec.ofNat 64 i) := inRange_add _ hi
    have hws : InRegions c.ws (off c.ctx 96 + BitVec.ofNat 64 i) := filled_ws hq
    obtain ⟨hoff, hm, hpm⟩ := win_facts he hws
    rintro (h | h | h)
    · rcases dispW _ h with h | h | h
      · exact not_in_of_apart he filled_mem it_mem (filled_it he) hq (h ▸ inRange_self _)
      · exact hpm h
      · exact ws_stk he hws (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
    · rcases h with h | ⟨-, h56⟩
      · exact (win_not he (colWs _ h)).1 hq
      · exact he.gtWs _ ⟨_, List.mem_singleton_self _, h56⟩ hws
    · rcases h with h | h | ⟨j, hj, hl⟩
      · rcases hown _ h with h | h
        · exact hoff.1 h
        · exact not_isNone_of_isSome hm h
      · exact not_isNone_of_isSome hm (isNone_of_kept hd.1 h)
      · exact hoff.2.2 j hj (.inr hl)
  · -- the windows of the height hold their columns
    by_cases hz : c.a.windows[i].2 = 0
    · have e : ((c.kind.fill (c.a.ctx c.kind) c.a.out).getD i #[]).toList = [] :=
        List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact size_col0 hi hz)
      rw [e]
      exact ⟨by unfold NoWrap; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact Nat.le_of_lt (c.a.windows[i].1).isLt,
        fun j hj ↦ absurd hj (by simp)⟩
    refine ksAt_agree (hks i hi hz) fun j hj ↦ hE.s3 _ ?_
    rw [Array.length_toList, size_col hi hz, ← hh] at hj
    have hws : InRegions c.a.regions (c.a.windows[i].1 + BitVec.ofNat 64 j) :=
      ⟨(c.a.windows[i].1, 8 * c.a.windows[i].2), List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩, inRange_add _ hj⟩
    exact not_pubSet he hO hK hd (ws_stk he (win_ws hws)) (win_not he hws).2 (win_facts he (win_ws hws)).2.2

end

end

end ProverAsm.Layout.TableFill
