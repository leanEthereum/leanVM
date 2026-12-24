module

public import ProverAsm.Layout.TableFill.Bridge

/-!
# `Table::fill`: the job's invariant at the dispatch's calls

`fillColRegions_eq`: with every window empty or of the height, the windows of the height are the fill's nonempty
windows (`FillArgs.regions`). `fillInv_of`: the job's invariant (`FillInv`) in a memory that holds the job's
environment (`FillEnvAt`, its bytes but the context's on the call's stack) and is the entry's on the bytes the claims
read besides it (the context's, the read-only data, `TABLES` and its buffers).
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Commit.X64 (InRange.exists inRange_add not_inRange_of_apart')
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Statement (tableRegions vtableRegions)

@[expose] public section

theorem zip_filter_fst {α β : Type} (p : α → Prop) [DecidablePred p] :
    ∀ (l : List α) (m : List β), l.length ≤ m.length →
      ((l.zip m).filter fun x ↦ decide (p x.1)).map Prod.fst = l.filter fun x ↦ decide (p x)
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: l, y :: m, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h
    by_cases hx : p x
    · simp [hx, zip_filter_fst p l m h]
    · simp [hx, zip_filter_fst p l m h]

section
variable {kind : TableKind} {a : FillArgs}

/-- **The windows of the height are the nonempty windows' regions**, every window empty or of the height. -/
theorem fillColRegions_eq (hw : ∀ w ∈ a.windows, w.2 = 0 ∨ w.2 = a.height) :
    fillColRegions kind a = a.regions.filter (0 < ·.2) := by
  have h1 : fillColRegions kind a = ((a.windows.zip (kind.fill (a.ctx kind) a.out).toList).filter
      fun x ↦ decide (x.1.2 ≠ 0)).map (fun x ↦ (x.1.1, 8 * a.height)) := by
    simp [fillColRegions, fillCols, List.map_map, Function.comp_def]
  have h2 : ((a.windows.zip (kind.fill (a.ctx kind) a.out).toList).filter
      fun x ↦ decide (x.1.2 ≠ 0)).map (fun x ↦ (x.1.1, 8 * a.height)) =
      (a.windows.filter fun w ↦ decide (w.2 ≠ 0)).map (fun w ↦ (w.1, 8 * a.height)) := by
    rw [← zip_filter_fst (fun w : BitVec 64 × Nat ↦ w.2 ≠ 0) a.windows _
      (by rw [FillTramp.length_fill (kind := kind)]), List.map_map]
    rfl
  rw [h1, h2, FillArgs.regions, List.filter_map]
  have h3 : (a.windows.filter fun w ↦ decide (w.2 ≠ 0)) =
      a.windows.filter ((fun r : BitVec 64 × Nat ↦ decide (0 < r.2)) ∘ fun w ↦ (w.1, 8 * w.2)) :=
    List.filter_congr fun w _ ↦ by
      simp only [Function.comp_def]
      by_cases h : w.2 = 0 <;> simp [h, Nat.pos_of_ne_zero]
  rw [h3]
  refine List.map_congr_left fun w hw' ↦ ?_
  obtain ⟨hm, hne⟩ := List.mem_filter.mp hw'
  rcases hw w hm with h | h
  · simp [h] at hne
  · rw [h]

end

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

omit he in
/-- `KECCAK`'s round constants' tables are the round constants. -/
theorem keccakF_regions :
    tableRegions ProverAsm.Statement.Keccak.keccakFTables =
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] := by
  simp only [tableRegions, ProverAsm.Statement.Keccak.keccakFTables, List.map_cons, List.map_nil, length_rcBytes]

omit he in
theorem tableRegions_append (a b : List (Label × List UInt8)) :
    tableRegions (a ++ b) = tableRegions a ++ tableRegions b := List.map_append

omit he in
theorem vtableRegions_append (a b : List (Label × Nat)) :
    vtableRegions (a ++ b) = vtableRegions a ++ vtableRegions b := List.map_append

/-- **A byte of the fills' read-only data**: data memory, none of the runtime's or the pool's. -/
theorem rod_safe {p : BitVec 64} (h : InRegions fillRodata p) :
    (c.m0.dmem.get? p).isSome ∧ ¬ c.σ.own p ∧ ¬ PoolMem c.pool c.wp c.T c.m0.dmem p := by
  obtain ⟨r, hr, hin⟩ := h
  have hr' : r ∈ roR := by
    rw [fillRodata, tableRegions_append, keccakF_regions] at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (List.mem_append_left _ hr)
      · rw [List.mem_singleton] at hr
        subst hr
        exact List.mem_append_right _ List.mem_cons_self
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_right _ List.mem_cons_self
      · rw [List.mem_singleton] at hr
        subst hr
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rw [vtR, vtableRegions_append]
        exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨i, hi, rfl⟩ := InRange.exists hin
  obtain ⟨hm, hx⟩ := he.rodata r hr'
  exact ⟨hm i hi, (hx i hi).1, (hx i hi).2⟩

/-- **A byte of the read-only data, `TABLES` or its buffers** (`TableFillPre`'s `rodOff`): off the runtime's state,
the call's stack and the bytes the fill writes. -/
theorem rod_off {p : BitVec 64}
    (h : InRegions fillRodata p ∨ InRange gtA 56 p ∨ InRegions (gPowBlocks c.m0.dmem) p) :
    OffRt c.σ c.T c.sc.tbs c.sc.off c.sc.lines p ∧ ¬ scratchRet c.m0 c.S p ∧ ¬ InRegions c.ws p := by
  refine he.rodOff p ?_
  rcases h with ⟨r, hr, hin⟩ | h | ⟨r, hr, hin⟩
  · refine ⟨r, List.mem_append_left _ ?_, hin⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_right _ List.mem_cons_self
      · rw [List.mem_singleton] at hr
        subst hr
        exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact ⟨_, List.mem_append_left _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), h⟩
  · exact ⟨r, List.mem_append_right _ hr, hin⟩

omit he in
/-- A nonempty window's byte is a byte the fill writes. -/
theorem win_ws {p : BitVec 64} (h : InRegions c.a.regions p) : InRegions c.ws p :=
  let ⟨r, hr, hin⟩ := h
  ⟨r, List.mem_append_left _ hr, hin⟩

/-- A byte the fill writes is off the call's stack. -/
theorem ws_stk {p : BitVec 64} (h : InRegions c.ws p) : ¬ scratchRet c.m0 c.S p := by
  obtain ⟨r, hr, hin⟩ := h
  have hr' : r ∈ c.ws ++ vtR ++ tlR := List.mem_append_left _ (List.mem_append_left _ hr)
  obtain ⟨⟨hnw, hap⟩, -, -⟩ := he.reg hr' (pos_of_inRange hin)
  exact not_inRange_of_apart' hap hnw (stack_nw he) hin

/-- A byte of the context's `96` is one the fill reads. -/
theorem ctx_reads {p : BitVec 64} (h : InRange c.ctx 96 p) : c.a.reads p := by
  obtain ⟨j, hj, rfl⟩ := InRange.exists h
  exact he.ctxReads j hj

/-- A buffer of `TABLES`' byte is off the call's stack. -/
theorem gb_stk {p : BitVec 64} (h : InRegions (gPowBlocks c.m0.dmem) p) : ¬ scratchRet c.m0 c.S p := by
  obtain ⟨b, hb, hin⟩ := h
  exact not_inRange_of_apart' (he.gbOff b hb).2 (he.gbOff b hb).1 (stack_nw he) hin

/-- **The job's invariant** in a memory `d` that keeps the entry's data memory and is the entry's on the bytes the
claims read besides the environment, and holds the job's environment `y` (its bytes but the context's on the call's
stack, data memory, not wrapping around), every window empty or of the height. -/
theorem fillInv_of {y : FillEnv} {d : DataMem} (Fresh : BitVec 64 → Prop) (hk : Kept c.m0.dmem d)
    (hag : ∀ p, c.a.reads p ∨ InRegions fillRodata p ∨ InRange gtA 56 p ∨ InRegions (gPowBlocks c.m0.dmem) p →
      d.get? p = c.m0.dmem.get? p)
    (henv : FillEnvAt d c.kind y c.a) (hctx : y.ctx = c.ctx)
    (hfr : ∀ p, InRegions (fillEnvRegions c.kind y) p → ¬ InRange y.ctx 96 p → scratchRet c.m0 c.S p)
    (hfm : ∀ p, InRegions (fillEnvRegions c.kind y) p → ¬ InRange y.ctx 96 p → (d.get? p).isSome)
    (hnw : ∀ r ∈ fillEnvRegions c.kind y, NoWrap r.1 r.2)
    (hwins : ∀ w ∈ c.a.windows, w.2 = 0 ∨ w.2 = c.a.height) : FillInv c.kind y c.a Fresh d d := by
  have hcol := fillColRegions_eq (kind := c.kind) hwins
  have colWs : ∀ p, InRegions (fillColRegions c.kind c.a) p → InRegions c.ws p := fun p ⟨r, hr, hin⟩ ↦ by
    rw [hcol] at hr
    exact win_ws ⟨r, (List.mem_filter.mp hr).1, hin⟩
  -- the environment's bytes: the context's, or the stack's
  have envCase : ∀ p, InRegions (fillEnvRegions c.kind y) p → c.a.reads p ∨ scratchRet c.m0 c.S p := fun p hp ↦ by
    by_cases h : InRange y.ctx 96 p
    · rw [hctx] at h; exact .inl (ctx_reads he h)
    · exact .inr (hfr p hp h)
  have readsCase : ∀ p, FillReads c.kind y c.a p →
      c.a.reads p ∨ scratchRet c.m0 c.S p ∨ InRegions fillRodata p ∨ InRange gtA 56 p := by
    rintro p (⟨r, hr, hin⟩ | h | h)
    · rcases List.mem_append.mp hr with hr | hr
      · exact (envCase p ⟨r, hr, hin⟩).elim .inl (.inr ∘ .inl)
      · exact .inr (.inr (.inl ⟨r, hr, hin⟩))
    · exact .inl h
    · exact .inr (.inr (.inr h))
  have stkT56 : ∀ p, scratchRet c.m0 c.S p → ¬ InRange gtA 56 p := fun p hs h56 ↦
    not_inRange_of_apart' he.gtOff.2 he.gtOff.1 (stack_nw he) h56 hs
  have hgb : gPowBlocks d = gPowBlocks c.m0.dmem :=
    gPowBlocks_agree fun p hp ↦ hag p (.inr (.inr (.inl hp)))
  obtain ⟨ht', hrc', hv'⟩ := rodata_agree (d := c.m0.dmem) (d' := d) (fun p hp ↦ hag p (.inr (.inl hp)))
    (fun t ht ↦ (he.tables t ht).1) he.rc he.gInitVt
  have gm : GPowTablesMem (· ∈ c.σ.live) d := gPowTablesMem_agree he.gTables.2 fun p hp ↦
    hag p (hp.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inr (.inr h)))
  have hrel : FillRel c.kind y c.a Fresh d d := FillRel.self <| gm.of_blocks fun b hb i hi ↦ by
    have hq : InRegions (gPowBlocks c.m0.dmem) (b.1 + BitVec.ofNat 64 i) :=
      ⟨b, hgb ▸ hb, inRange_off b.1 hi⟩
    refine ⟨?_, fun hc ↦ he.gbWs _ hq (colWs _ hc)⟩
    rintro (hw | hr)
    · exact he.gbWs _ hq (win_ws hw)
    rcases readsCase _ hr with h | h | h | h
    · exact (he.readsOff _ h).2.2.2.2.2.2.2 hq
    · exact gb_stk he hq h
    · obtain ⟨r, hr, hin⟩ := h
      exact he.gbRod _ hq ⟨r, List.mem_append_left _ hr, hin⟩
    · exact he.gbRod _ hq ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h⟩
  have hpw : (c.a.regions.filter fun r : BitVec 64 × Nat ↦ decide (0 < r.2)).Pairwise
      fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2 := pw_filter_left (pw_filter_left (pw_wsvt he))
  have hfa : (fillAddrs c.kind c.a).map (fun x ↦ (x, 8 * c.a.height)) = c.a.regions.filter (0 < ·.2) := by
    rw [← fillWindows_eq, ← hcol]; rfl
  have colMem : ∀ x ∈ fillAddrs c.kind c.a, (x, 8 * c.a.height) ∈ c.a.regions.filter (0 < ·.2) := fun x hx ↦ by
    rw [← hfa]; exact List.mem_map_of_mem hx
  refine ⟨henv, ?_, fun d' h' ↦ ?_, he.winLen, hwins, ht', hrc', hv', hrel, fun r hr ↦ ?_, fun p hp ↦ ?_,
    fun p hp ↦ ?_, ⟨fun x hx ↦ ?_, ?_, ?_, ?_⟩,
    fun p hp hr ↦ ?_, he.keccakIn⟩
  · rw [hctx]; exact (he.det d fun p hp ↦ hag p (.inl hp)).1
  · rw [hctx]; exact (he.det d' fun p hp ↦ (h' p hp).trans (hag p (.inl hp))).1
  · rcases List.mem_append.mp hr with hr | hr
    · exact hnw r hr
    · exact (he.rodNw r hr).1
  · -- what the claims read: data memory
    rcases hp with ⟨r, hr, hin⟩ | h | h
    · rcases List.mem_append.mp hr with hr | hr
      · by_cases h : InRange y.ctx 96 p
        · rw [hctx] at h; exact hk _ (he.readsMapped _ (ctx_reads he h))
        · exact hfm p ⟨r, hr, hin⟩ h
      · exact hk _ (rod_safe he ⟨r, hr, hin⟩).1
    · exact hk _ (he.readsMapped _ h)
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      exact hk _ (he.gTables.2.1 j hj)
  · -- what the claims read but `TABLES`: not `TABLES`
    rcases hp with ⟨r, hr, hin⟩ | h
    · rcases List.mem_append.mp hr with hr | hr
      · rcases envCase p ⟨r, hr, hin⟩ with h | h
        · exact (he.readsOff _ h).2.2.2.2.2.2.1
        · exact stkT56 p h
      · obtain ⟨i, hi, rfl⟩ := InRange.exists hin
        exact (he.rodNw r hr).2 i hi
    · exact (he.readsOff _ h).2.2.2.2.2.2.1
  · -- the windows of the height: mapped, not wrapping around
    have hm := colMem x hx
    have hw : (x, 8 * c.a.height) ∈ c.ws := List.mem_append_left _ (List.mem_filter.mp hm).1
    refine ⟨fun i hi ↦ hk _ (he.wsMapped _ hw i hi), ?_⟩
    exact (he.reg (List.mem_append_left _ (List.mem_append_left _ hw))
      (by simpa using (List.mem_filter.mp hm).2)).1.1
  · unfold fillAddrs at hfa; rw [hfa]; exact hpw
  · intro _ _ h; obtain ⟨_, h, _⟩ := h; cases h
  · intro _ h; cases h
  · -- the windows of the height: none of what the claims read
    have hws := colWs p hp
    rcases readsCase p hr with h | h | h | h
    · exact (he.readsOff _ h).2.2.1 hws
    · exact ws_stk he hws h
    · exact (rod_off he (.inl h)).2.2 hws
    · exact he.gtWs p ⟨_, List.mem_singleton_self _, h⟩ hws

end

end

end ProverAsm.Layout.TableFill
