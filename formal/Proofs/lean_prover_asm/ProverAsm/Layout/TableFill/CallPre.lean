module

public import ProverAsm.Layout.TableFill.Calls
public import ProverAsm.Layout.TableFill.Drain

/-!
# `Table::fill`: `drain`'s and the trampoline's premises at the kit's calls

`FillHead`: what a fill's site gives at the kit's head, the data `d0`: the job's environment `y` written in the kit's
frame (its bytes but the context's at offsets from `16`, off the site's slots), every window empty or of the height,
`filled` the column count. `fillBf`: the output's bytes, the windows of the height and, `TABLES` not built at the
entry, `TABLES`' 56 bytes.

`callPre_core`: at a call from region `0`'s `8` after the publication (`PubKeep`), the premises `drain` and the
trampoline share. `drainPre_of`, `trampPre_of`: `FillDrainPre` at `AtDrain`, `FillTrampPre` at `AtTramp`.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverAsm.Commit.X64 (InRange.exists inRange_add not_inRange_of_apart')
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

section
variable [Kraken.Labels]

/-- **A fill's facts at the kit's head**, data `d0`, the job's environment `y`. -/
structure FillHead (O : Offs) (K : DispSite) (c : Call) (y : FillEnv) (d0 : MachineData) : Prop where
  env : FillEnvAt d0.dmem c.kind y c.a
  ctx : y.ctx = c.ctx
  frame : ∀ p, InRegions (fillEnvRegions c.kind y) p → ¬ InRange y.ctx 96 p →
    ∃ o, 16 ≤ o ∧ o < K.fsz ∧ OffSlots K (kctx O c 0) o ∧ p = (kctx O c 0).base + BitVec.ofNat 64 o
  envNw : ∀ r ∈ fillEnvRegions c.kind y, NoWrap r.1 r.2
  wins : ∀ w ∈ c.a.windows, w.2 = 0 ∨ w.2 = c.a.height
  filled : UsizeAt d0.dmem (off c.ctx 96) c.n

/-- The output's bytes: the windows of the height and, `TABLES` not built at the entry, its 56 bytes. -/
def fillBf (c : Call) (p : BitVec 64) : Prop :=
  InRegions (fillColRegions c.kind c.a) p ∨ (¬ TablesBuilt c.m0.dmem ∧ InRange gtA 56 p)

end

section
variable [Host] {O : Offs} {c : Call} (he : Entry c) (hO : FrameNums O c) {K : DispSite}
  (hK : K.fsz = O.fsz + 16) {w0 : Nat} {σc : RtState} {d0 : MachineData} (hd : HeadMem c σc d0.dmem)
  (hI : HeadInv K (kctx O c w0) σc c.sc.lines d0) {y : FillEnv} (hH : FillHead O K c y d0)
include he hO hK hd hI hH

/-- **The premises `drain` and the trampoline share**, at a call from region `0`'s `8` after the publication, `S`
bytes of stack. -/
theorem callPre_core {sl : List (Nat × Nat × DVal)} {m : MachineData}
    (hr : rspOf m = (kctx O c w0).base + 8#64) (hk : PubKeep K (kctx O c w0) sl d0 m.dmem) {S : Nat}
    (hS : S + 8 ≤ (kctx O c w0).S) :
    FillInv c.kind y c.a (RtMem σc c.T c.sc.lines m.dmem) m.dmem m.dmem ∧
      HeapPre S σc c.T c.sc.tbs c.sc.off c.sc.lines gPowBlocks m ∧ RtAt c.rt σc m.dmem ∧
      TlsScratch σc c.T c.sc.tbs c.sc.off c.sc.lines m.dmem ∧
      (∀ p, FillJ c.kind y c.a p ∨ scratchRet m S p → OffRt σc c.T c.sc.tbs c.sc.off c.sc.lines p) ∧
      (∀ p, scratchRet m S p → ¬ FillJ c.kind y c.a p) ∧
      RegionsApart (fillWindows c.kind c.a) [(gtA, 56)] ∧
      (∀ p, InRegions (fillColRegions c.kind c.a) p ∨ (¬ TablesBuilt m.dmem ∧ InRange gtA 56 p) → fillBf c p) := by
  have hf : FrameOk K (kctx O c w0) := hI.fr
  have hstk : ∀ {q}, K.Stk (kctx O c w0) q → scratchRet c.m0 c.S q := (kstk_iff hO hK w0).mp
  have hkm : Kept c.m0.dmem m.dmem := Kept.trans hd.1 hk.kept
  have hown : ∀ q, σc.own q → c.σ.own q ∨ (c.m0.dmem.get? q).isNone := hd.2.2.2.2
  have hcol := fillColRegions_eq (kind := c.kind) hH.wins
  have colWs : ∀ p, InRegions (fillColRegions c.kind c.a) p → InRegions c.ws p := fun p ⟨r, hr, hin⟩ ↦ by
    rw [hcol] at hr
    exact win_ws ⟨r, (List.mem_filter.mp hr).1, hin⟩
  -- the environment's bytes but the context's: the kit's frame, kept by the publication
  have envF : ∀ p, InRegions (fillEnvRegions c.kind y) p → ¬ InRange y.ctx 96 p →
      ∃ o, 16 ≤ o ∧ o < K.fsz ∧ OffSlots K (kctx O c w0) o ∧ p = (kctx O c w0).base + BitVec.ofNat 64 o :=
    hH.frame
  have envStk : ∀ p, InRegions (fillEnvRegions c.kind y) p → ¬ InRange y.ctx 96 p → K.Stk (kctx O c w0) p :=
    fun p hp hn ↦ by
      obtain ⟨o, -, ho, -, rfl⟩ := envF p hp hn
      exact hf.frame_stack ho
  have envEq : ∀ p, InRegions (fillEnvRegions c.kind y) p → m.dmem.get? p = d0.dmem.get? p := fun p hp ↦ by
    by_cases hn : InRange y.ctx 96 p
    · rw [hH.ctx] at hn
      have hrd := ctx_reads he hn
      rw [ro_keep he hO hK hd hk (.inl hrd)]
      obtain ⟨hs, hws, ho, hm, -, -⟩ := ro_facts he (p := p) (.inl hrd)
      exact (hd.2.1 p (fun h ↦ hs (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))) (not_filled_of_ws hws) ho hm).symm
    · obtain ⟨o, h16, ho, hs, rfl⟩ := envF p hp hn
      exact hk.frame _ (notDispW_frame hI h16 ho hs) (inRange_add _ ho)
  have hinv : FillInv c.kind y c.a (RtMem σc c.T c.sc.lines m.dmem) m.dmem m.dmem :=
    fillInv_of he _ hkm (fun p h ↦ ro_keep he hO hK hd hk h) (fillEnvAt_agree hH.env he.winLen envEq) hH.ctx
      (fun p hp hn ↦ hstk (envStk p hp hn)) (fun p hp hn ↦ hk.kept _ (hI.stkMapped _ (envStk p hp hn))) hH.envNw
      hH.wins
  have hgb : gPowBlocks m.dmem = gPowBlocks c.m0.dmem :=
    gPowBlocks_agree fun p hp ↦ ro_keep he hO hK hd hk (.inr (.inr (.inl hp)))
  have calleeStk : ∀ {p}, scratchRet m S p → scratchRet c.m0 c.S p := fun h ↦ hstk (scratchRet_stk hf hr hS h)
  -- the job's bytes: off the runtime's state (`σc`)
  have jobOff : ∀ p, FillJ c.kind y c.a p ∨ scratchRet c.m0 c.S p →
      OffRt c.σ c.T c.sc.tbs c.sc.off c.sc.lines p ∧ (c.m0.dmem.get? p).isSome := by
    rintro p (h | h)
    · rcases h with hw | ⟨r, hr', hin⟩ | h | h
      · exact ⟨(win_facts he (win_ws hw)).1, (win_facts he (win_ws hw)).2.1⟩
      · rcases List.mem_append.mp hr' with hr' | hr'
        · by_cases hn : InRange y.ctx 96 p
          · rw [hH.ctx] at hn
            obtain ⟨-, -, -, hm, -, ho⟩ := ro_facts he (.inl (ctx_reads he hn))
            exact ⟨ho, hm⟩
          · exact stk_facts he (hstk (envStk p ⟨r, hr', hin⟩ hn))
        · obtain ⟨-, -, -, hm, -, ho⟩ := ro_facts he (.inr (.inl ⟨r, hr', hin⟩))
          exact ⟨ho, hm⟩
      · obtain ⟨-, -, -, hm, -, ho⟩ := ro_facts he (.inl h)
        exact ⟨ho, hm⟩
      · obtain ⟨-, -, -, hm, -, ho⟩ := ro_facts he (.inr (.inr (.inl h)))
        exact ⟨ho, hm⟩
    · exact stk_facts he h
  refine ⟨hinv, ⟨fun b hb ↦ ?_, fun b hb p hin hs ↦ ?_⟩, ?_, fun i hi ↦ ?_, fun p hp ↦ ?_, fun p hs hj ↦ ?_,
    fun p hw h56 ↦ he.gtWs p h56 (colWs p hw), fun p h ↦ ?_⟩
  · rw [hgb] at hb
    refine ⟨hd.2.2.2.1 ▸ gPowBlocks_live he.gTables.2 b hb, fun p hin ↦ ?_⟩
    obtain ⟨-, -, -, hm, -, ho⟩ := ro_facts he (.inr (.inr (.inr ⟨b, hb, hin⟩)))
    exact OffRt.head ho hm hown
  · rw [hgb] at hb
    exact (ro_facts he (.inr (.inr (.inr ⟨b, hb, hin⟩)))).1 (calleeStk hs)
  · exact ProverX64V3Clmul.Runtime.RtAt.of_same hI.rt hk.kept hk.same (fun q hq ↦ (pubSet_off hI hq).1)
      fun l hl i hi hq ↦ (pubSet_off hI hq).2 l hl i hi (inRange_self _)
  · obtain ⟨h1, h2, h3, h4⟩ := hI.tls i hi
    refine ⟨h1.of_sameOutside hk.kept hk.same fun j hj _ hq ↦ ?_, h2, h3, h4⟩
    have hin : InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes
        (scratchCell (c.sc.tbs i) c.sc.off + BitVec.ofNat 64 j) := inRange_add _ hj
    have hsc : InRegions (c.sc.regions c.T) (scratchCell (c.sc.tbs i) c.sc.off + BitVec.ofNat 64 j) :=
      ⟨_, cell_mem hi, hin⟩
    rcases hq with h | h | ⟨-, h⟩ | h
    · exact (sc_off he hsc).2 ⟨_, it_ws_mem, h ▸ inRange_self _⟩
    · exact (sc_off he hsc).1 (hstk (hf.frame_stk h))
    · exact (he.shared.2.2.2 _ (.inl ((poolMem_head he hd _).mp h))).2.2.2 ⟨_, List.mem_append_left _ (cell_mem hi), hin⟩
    · exact (sc_off he hsc).1 (hstk (hf.out_stack h).1)
  · have := jobOff p (hp.imp_right calleeStk)
    exact OffRt.head this.1 this.2 hown
  · -- the callee's stack holds none of the job's bytes
    rcases hj with hw | ⟨r, hr', hin⟩ | h | h
    · exact ws_stk he (win_ws hw) (calleeStk hs)
    · rcases List.mem_append.mp hr' with hr' | hr'
      · by_cases hn : InRange y.ctx 96 p
        · rw [hH.ctx] at hn
          exact (ro_facts he (.inl (ctx_reads he hn))).1 (calleeStk hs)
        · obtain ⟨o, h16, ho, -, rfl⟩ := envF p ⟨r, hr', hin⟩ hn
          have := callee_lt hf hr hS hs
          rw [hf.base_add ho] at this
          omega
      · exact (ro_facts he (.inr (.inl ⟨r, hr', hin⟩))).1 (calleeStk hs)
    · exact (ro_facts he (.inl h)).1 (calleeStk hs)
    · exact (ro_facts he (.inr (.inr (.inl h)))).1 (calleeStk hs)
  · refine h.imp_right fun ⟨hb, h56⟩ ↦ ⟨?_, h56⟩
    rwa [tablesBuilt_iff fun p hp ↦ ro_keep he hO hK hd hk (.inr (.inr (.inl hp)))] at hb

/-- **`drain`'s premises on the fill's job** at `drain`'s entry (`AtDrain`), `Sd` bytes of stack for the claims. -/
theorem drainPre_of {k n Sd : Nat} {st : MachineState} (hst : AtDrain K k (kctx O c w0) n Sd d0 st)
    (hSd : Sd + drainFrame + 8 ≤ (kctx O c w0).S) :
    FillDrainPre c.rt Sd c.T c.sc.tbs c.sc.off c.cell c.kind y c.a (fillBf c) σc c.sc.lines st.data := by
  obtain ⟨hinv, hheap, hrt, htls, hoff, hnj, hT56, hBf⟩ :=
    callPre_core he hO hK hd hI hH hst.rsp hst.keep (S := Sd + drainFrame) (by omega)
  have hf : FrameOk K (kctx O c w0) := hI.fr
  have hstk : ∀ {q}, K.Stk (kctx O c w0) q → scratchRet c.m0 c.S q := (kstk_iff hO hK w0).mp
  have hkm : Kept c.m0.dmem st.data.dmem := Kept.trans hd.1 hst.keep.kept
  have hcol := fillColRegions_eq (kind := c.kind) hH.wins
  have colWs : ∀ p, InRegions (fillColRegions c.kind c.a) p → InRegions c.ws p := fun p ⟨r, hr, hin⟩ ↦ by
    rw [hcol] at hr
    exact win_ws ⟨r, (List.mem_filter.mp hr).1, hin⟩
  have hgb : gPowBlocks st.data.dmem = gPowBlocks c.m0.dmem :=
    gPowBlocks_agree fun p hp ↦ ro_keep he hO hK hd hst.keep (.inr (.inr (.inl hp)))
  -- the pool's memory holds none of the job's bytes, `TABLES`' buffers or what the runtime could change
  have notPool : ∀ p, FillJ c.kind y c.a p ∨ InRegions (gPowBlocks c.m0.dmem) p ∨
      RtMem σc c.T c.sc.lines st.data.dmem p → ¬ PoolMem c.pool c.wp c.T c.m0.dmem p := by
    rintro p ((hw | ⟨r, hr', hin⟩ | h | h) | h | h) hpm
    · exact (win_facts he (win_ws hw)).2.2 hpm
    · rcases List.mem_append.mp hr' with hr' | hr'
      · by_cases hn : InRange y.ctx 96 p
        · rw [hH.ctx] at hn
          exact (ro_facts he (.inl (ctx_reads he hn))).2.2.2.2.1 hpm
        · obtain ⟨o, -, ho, -, rfl⟩ := hH.frame _ ⟨r, hr', hin⟩ hn
          exact (he.shared.2.2.2 _ (.inl hpm)).1 (hstk (hf.frame_stack ho))
      · exact (ro_facts he (.inr (.inl ⟨r, hr', hin⟩))).2.2.2.2.1 hpm
    · exact (ro_facts he (.inl h)).2.2.2.2.1 hpm
    · exact (ro_facts he (.inr (.inr (.inl h)))).2.2.2.2.1 hpm
    · exact (ro_facts he (.inr (.inr (.inr h)))).2.2.2.2.1 hpm
    · rcases h with h | h | ⟨i, hi, hl⟩
      · rcases hd.2.2.2.2 p h with h | h
        · exact he.ready.2.1.own p hpm h
        · exact not_isNone_of_isSome (ProverAsm.Runtime.PoolReady.reads_mapped he.ready (.inl hpm)) h
      · exact not_isNone_of_isSome (ProverAsm.Runtime.PoolReady.reads_mapped he.ready (.inl hpm)) (isNone_of_kept hkm h)
      · have hpos : 0 < (c.sc.lines i).2 := Nat.pos_of_mul_pos_left (pos_of_inRange hl)
        exact he.ready.2.2.2.2 p hpm _ ((he.ready.2.2.2.1 i hi).2.1 hpos) hl
  refine ⟨hinv, hheap, hrt, htls, hoff, hnj, hT56, fun i hi hw ↦ ?_, he.gTables.2.2.2.1, fun p hp hc ↦ ?_, hBf⟩
  · obtain ⟨r, hr, hin⟩ := colWs _ hw
    exact (he.shared.2.2.2 _ (.inr (.inr (.inr (.inl (inRange_add _ hi)))))).2.2.2
      ⟨r, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hr)), hin⟩
  · rw [hst.rdi] at hc
    refine notPool p (hp.imp_right (Or.imp_left fun h ↦ hgb ▸ h)) (.inl (counter_pool hc))

/-- **The trampoline's premises on the fill's job** at the trampoline's entry (`AtTramp`), `Si` bytes of stack, `n`
the job's task count. -/
theorem trampPre_of {k n Si : Nat} {st : MachineState} (hst : AtTramp K k (kctx O c w0) n d0 st)
    (hSi : Si + 8 ≤ (kctx O c w0).S) (hn : n = (c.a.height + runRows - 1) / runRows) (hlt : n < 2 ^ 64) :
    FillTrampPre c.rt Si c.T c.sc.tbs c.sc.off c.kind y c.a (fillBf c) n σc c.sc.lines st.data :=
  ⟨hn, hlt, callPre_core he hO hK hd hI hH hst.rsp hst.keep hSi⟩

end

end

end ProverAsm.Layout.TableFill
