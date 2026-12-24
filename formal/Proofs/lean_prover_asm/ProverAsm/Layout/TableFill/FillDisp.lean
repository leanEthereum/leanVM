module

public import ProverAsm.Layout.TableFill.Done
public import ProverAsm.Layout.TableFill.Bridge
public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# `Table::fill`'s dispatch from the kit's

`fillDisp_of`: a fill whose dispatch site fits lane B's kit (`DispCode`, `InlCode`) at the kit's head (`AtHeadK`,
given the kit's context facts) with the job's environment in the kit's frame (`FillHead`) meets `FillDisp`: from
`__tls_get_addr`'s return to a stop or the dispatch's end (`cBack`) with `DoneP`, under `drain`'s contract on the
fill's job (`FillDrainSpec`), the trampolines' (`FillJobSpec`) and the futex wake's.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverAsm.Commit.X64 (InRange.exists inRange_add not_inRange_of_apart')
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- The kit's frame offset `x + 8` is the fill's frame offset `x`. -/
theorem fb_off (b : BitVec 64) (x : Nat) : b - 8#64 + BitVec.ofNat 64 (x + 8) = b + BitVec.ofNat 64 x := by
  rw [BitVec.sub_eq_add_neg, BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.add_assoc (-8#64),
    BitVec.add_comm (-8#64), BitVec.add_assoc, show (-8#64 + 8#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]

section
variable [Host]

/-- **A fill's dispatch from the kit's.** -/
theorem fillDisp_of {code : List Directive} {K : DispSite} (D : DispCode code K) (I : InlCode code K D.rs) {k : Nat}
    (hp : Placed code k) {O : Offs} {c : Call} (he : Entry c) (hO : FrameNums O c) (hK : K.fsz = O.fsz + 16)
    (h56 : 56 ≤ O.fsz) (htb : c.sc.tbs 0 = c.tb) (hvt : (K.vt, K.tramp) ∈ tableFillVtables)
    (htr : K.tramp = fillTrampoline c.kind) {v : TableVtable} (hkind : (v, c.kind) ∈ tableKinds)
    (hsl : ∀ s ∈ K.slots, s.1 + s.2.1 + 56 ≤ K.fsz) {cT : Cut2} (hsh : HeadShape O cT) (hborn : 0 ∉ cT.born)
    (hsv : ∀ w ∈ savedWords O, w ∈ cT.words) {P : (Nat → BitVec 64) → MachineData → Prop} {Sr res : Nat}
    (hPT : ∀ g d, P g d → AfterTls c Sr res g d) {Sj Sw : Nat} (hSj : Sj + drainFrame + 8 ≤ c.S - O.fsz)
    (hSw : Sw + 8 ≤ c.S - O.fsz) (hdrain : FillDrainSpec c.rt Sj c.sc.off c.cell)
    (hjob : FillJobSpec c.rt Sj c.sc.off c.cell) (hwake : FutexWakeSpec Sw)
    (hhead : ∀ g st, At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT P g st →
      ∃ y, FillHead O K c y st.data ∧ y.data = K.e (kctx O c 0) ∧
        (c.a.height + runRows - 1) / runRows < 2 ^ 64 ∧
        ∀ w0 σc, HeadInv K (kctx O c w0) σc c.sc.lines st.data →
          AtHeadK K k (kctx O c w0) σc c.sc.lines ((c.a.height + runRows - 1) / runRows) st) :
    FillDisp k O cT (cBack O K.done) c P := by
  intro g st hA
  have hS : O.fsz ≤ c.S := by have := hO.le; omega
  obtain ⟨σc, hd⟩ := headMem_of he hS hA hsh (hPT g st.data hA.p)
  obtain ⟨y, hH, hy, hlt, hhK⟩ := hhead g st hA
  obtain ⟨w0, hw0, hw0T⟩ := he.ready.2.2.1
  have hI := headInv_of he hO hK htb hvt hd hw0 hw0T
  have hh := hhK w0 σc hI
  set n := (c.a.height + runRows - 1) / runRows with hn
  have hf : FrameOk K (kctx O c w0) := hI.fr
  have hstk : ∀ {q}, K.Stk (kctx O c w0) q → scratchRet c.m0 c.S q := (kstk_iff hO hK w0).mp
  have hJ : K.job (kctx O c w0) n = fillJob c.kind y.data (addrOf K.vt) c.a.height := by
    simp only [DispSite.job, fillJob, htr, hy]
    rfl
  -- the output's bytes: off the call's stack and the dispatch's shared bytes
  have hBf : ∀ q, fillBf c q → ¬ K.Stk (kctx O c w0) q ∧ ¬ (kctx O c w0).X.Shared c.sc.lines st.data.dmem q := by
    have hcol := fillColRegions_eq (kind := c.kind) hH.wins
    intro q hq
    have hq' : InRegions c.ws q ∨ InRange gtA 56 q := by
      rcases hq with ⟨r, hr, hin⟩ | ⟨-, h56⟩
      · rw [hcol] at hr
        exact .inl (win_ws ⟨r, (List.mem_filter.mp hr).1, hin⟩)
      · exact .inr h56
    have hns : ¬ scratchRet c.m0 c.S q := hq'.elim (ws_stk he) fun h ↦ (ro_facts he (.inr (.inr (.inl h)))).1
    refine ⟨fun hs ↦ hns (hstk hs), ?_⟩
    have hdr : ¬ DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := fun h ↦ by
      have hx := (he.shared.2.2.2 q h).2.2.2
      rcases hq' with ⟨r, hr, hin⟩ | h56
      · exact hx ⟨r, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hr)), hin⟩
      · exact hx ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_singleton_self _))), h56⟩
    have hit : ¬ InRange c.it 1 q := by
      rcases hq with hb | ⟨-, h56⟩
      · rw [hcol] at hb
        obtain ⟨r, hr, hin⟩ := hb
        exact (win_not he ⟨r, (List.mem_filter.mp hr).1, hin⟩).2
      · exact fun h ↦ he.gtWs q ⟨_, List.mem_singleton_self _, h56⟩ ⟨_, it_ws_mem, h⟩
    have hln : ∀ i < c.T, ¬ InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q := by
      intro i hi hl
      rcases hq' with hw | h56
      · exact he.scratch q ⟨_, line_mem hi, hl⟩ (by obtain ⟨r, hr, hin⟩ := hw; exact ⟨r, List.mem_append_left _ hr, hin⟩)
      · exact (rod_off he (.inr (.inl h56))).1.2.2 i hi (.inr hl)
    rintro ((⟨-, h⟩ | h | ⟨i, hi, hl⟩) | (h | h | h))
    · exact hdr (.inl ((poolMem_head he hd q).mp h))
    · exact hit h
    · exact hln i hi hl
    · rcases h with h | h | h
      · exact hdr (.inr (.inl h))
      · exact hdr (.inr (.inr (.inl h)))
      · exact hdr (.inr (.inr (.inr (.inr h))))
    · exact hit h
    · exact hdr (.inr (.inr (.inr (.inl h))))
  -- no task: the empty dispatch's facts
  have hempty : n = 0 → FillValN c.kind c.a c.T σc c.sc.lines σc c.sc.lines st.data st.data := fun h0 ↦ by
    have hh0 : c.a.height = 0 := by simp only [hn, runRows] at h0; omega
    have ro0 : ∀ p, InRange gtA 56 p ∨ InRegions (gPowBlocks c.m0.dmem) p →
        st.data.dmem.get? p = c.m0.dmem.get? p := fun p h ↦ by
      have h' : c.a.reads p ∨ InRegions fillRodata p ∨ InRange gtA 56 p ∨ InRegions (gPowBlocks c.m0.dmem) p :=
        .inr (.inr h)
      obtain ⟨hs, hws, ho, hm, -, -⟩ := ro_facts he h'
      exact hd.2.1 p (fun h ↦ hs (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))) (not_filled_of_ws hws) ho hm
    have hgb : gPowBlocks st.data.dmem = gPowBlocks c.m0.dmem := gPowBlocks_agree fun p hp ↦ ro0 p (.inl hp)
    refine ⟨⟨fun i hi hne ↦ absurd ((hH.wins _ (List.getElem_mem hi)).resolve_left hne) (by rw [hh0]; exact hne),
      ((gPowTablesMem_agree he.gTables.2 ro0).of_blocks fun b hb ↦ by
        rw [hd.2.2.2.1]; rw [hgb] at hb; exact gPowBlocks_live he.gTables.2 b hb), fun hnb b hb ↦ ?_,
      fun _ ↦ rfl, fun b hb i hi p hp hl ↦ ?_⟩, fun b _ hb ↦ ?_⟩
    · rw [gPowBlocks_of_unbuilt hnb] at hb; cases hb
    · rw [hgb] at hb
      exact (he.rodOff p ⟨b, List.mem_append_right _ hb, hp⟩).1.2.2 i hi (.inr hl)
    · rcases hb with hb | h
      · exact absurd ‹_› hb
      · exact .inr h
  -- the kit's dispatch, stopping only where `drain` or the trampoline does (`AtStop`, their contracts' stops)
  have hdisp := disp_specKIn AtStop D I k (kctx O c w0) n Sj Sj Sw (fillBf c) (FillValN c.kind c.a c.T)
    (fun σ lines m ↦ FillDrainPre c.rt Sj c.T c.sc.tbs c.sc.off c.cell c.kind y c.a (fillBf c) σ lines m)
    (fun σ lines m ↦ FillTrampPre c.rt Sj c.T c.sc.tbs c.sc.off c.kind y c.a (fillBf c) n σ lines m)
    hp hSj (by show Sj + 8 ≤ c.S - O.fsz; omega) hSw hwake c.sc.lines σc st hBf
    (by rw [hJ]; exact hdrain v c.kind hkind c.T c.sc.tbs y (addrOf K.vt) c.a w0 (fillBf c) σc c.sc.lines)
    (fun st' h ↦ drainPre_of he hO hK hd hI hH h hSj)
    (by
      have ht := fill_tramp (y := y) (a := c.a) hjob hkind (T := c.T) (tbs := c.sc.tbs) (vt := addrOf K.vt) (w0 := w0)
        (n := n) (Bf := fillBf c) (σ := σc) (lines := c.sc.lines)
      have he' : (fillJob c.kind y.data (addrOf K.vt) c.a.height).entry = Kraken.label! K.tramp := by
        simp only [fillJob, htr]
      rw [he', hy] at ht
      exact ht)
    (fun st' h ↦ trampPre_of he hO hK hd hI hH h (by show Sj + 8 ≤ c.S - O.fsz; omega) rfl hlt) hempty hh
  refine hdisp.mono fun st' h ↦ h.imp_right fun ⟨σ', lines', hD⟩ ↦ ⟨g, ?_⟩
  -- to the dispatch's end
  have hg : g 17 = fb O c := eq_sub_of_add_eq hA.fixed.base
  refine At2.toBack hA (X := (rsH O).tail) (by rw [hsh.rs]; rfl) hborn hsv hD.pc
    (by rw [hD.rsp, hg]; show fb O c - 8#64 + BitVec.ofNat 64 (8 + 8) = _; rw [fb_off]) hD.same.1 hD.same.2
    (fun w hw j hj ↦ ?_) (doneP_of he hO hK hd hI hH htb (fun s hs ↦ by have := hsl s hs; omega) hD g)
  -- the saved registers' words and the return address: none of the dispatch's writes
  have hoff : w.off + j + 8 < K.fsz ∧ 16 ≤ w.off + j + 8 ∧ K.fsz - 56 ≤ w.off + j + 8 := by
    simp only [savedWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢ <;> omega
  obtain ⟨ho, h16, hlo⟩ := hoff
  have hq : g 17 + BitVec.ofNat 64 (w.off + j) = (kctx O c w0).base + BitVec.ofNat 64 (w.off + j + 8) := by
    rw [hg]; exact (fb_off _ _).symm
  rw [hq]
  have hst := hf.frame_stack ho
  rintro (h | h | h)
  · refine notDispW_frame hI h16 ho (fun s hs ↦ offSlot_of hf ho (by have := hsl s hs; omega)
      (.inr (by have := hsl s hs; omega))) h
  · rcases h with hb | ⟨-, h56⟩
    · rw [fillColRegions_eq hH.wins] at hb
      obtain ⟨r, hr, hin⟩ := hb
      exact ws_stk he (win_ws ⟨r, (List.mem_filter.mp hr).1, hin⟩) (hstk hst)
    · exact (ro_facts he (.inr (.inr (.inl h56)))).1 (hstk hst)
  · rcases h with h | h | ⟨i, hi, hl⟩
    · exact hI.stkOwn _ hst h
    · exact not_isNone_of_isSome (hI.stkMapped _ hst) h
    · exact hI.stackX _ hst (.inl (.inr (.inr ⟨i, hi, hl⟩)))

end

end

end ProverAsm.Layout.TableFill
