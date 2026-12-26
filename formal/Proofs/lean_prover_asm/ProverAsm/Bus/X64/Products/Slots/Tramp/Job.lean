module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.FirstCall
public import ProverAsm.Bus.X64.Products.Slots.Tramp.Epi
public import ProverAsm.Runtime.FirstDispatch

/-!
# A slot trampoline's contract

`slot_jobSpec`: a `drain_into_slots` trampoline (`TrampCode`), placed in the program, meets
`SlotJobSpec` for its closure's tasks, given the closure's contract (`SlotTaskSpec`) and its outputs
(`OutsOk`). A claim's run: the entry and `__tls_get_addr` (`entry_run`), the worker's chunk (`b1_run`),
the slot taken (`b23_run`), the first task (`head_set` or `head_clear`), the loop (`loop_run`), the
epilogue (`epi_run`). Memory outside the slot is the claim's tasks' outputs on the memory at the
claim's start but for the scratch stack and what `__tls_get_addr` changed (the runtime's memory,
what was unmapped); `__tls_get_addr` keeps the live blocks, so no block is new (`NewLive`), and the
workers' scratches are untouched.
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open LeanVM.Parameters

public section

theorem length_outBytes (xs : List E) : (outBytes xs).length = 8 + 24 * xs.length := by
  rw [outBytes, List.length_append, SlotView.length_flatMap_toBytes]
  simp [LeanVM.Protocol.KeccakHash.wordBytes]

/-- The bytes the claim puts in its slot are the epilogue's. -/
theorem slotBytes_eq {y : SlotView} {val : Nat → List E} {c : Claim} {d dT : DataMem}
    (h : y.vals d (y.slot c.worker) = y.vals dT (y.slot c.worker)) :
    y.slotBytes val c d = outBytes (acc y val c dT c.stop) := by
  unfold SlotView.slotBytes outBytes acc accAt
  rw [h]

variable [Host]

/-- A contract that may stop, its precondition strengthened and its postcondition weakened. -/
theorem specOrStop_mono {entry : Int64} {P P' : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop}
    (h : SpecOrStop entry P Q) (hP : ∀ m, P' m → P m) (hQ : ∀ m m', P' m → Q m m' → Q' m m') :
    SpecOrStop entry P' Q' := fun m hm ↦
  (h m (hP m hm)).mono fun _ h' ↦ h'.imp (fun ⟨a, b, c⟩ ↦ ⟨a, b, hQ m _ hm c⟩) id

/-- **A slot trampoline's contract** (`SlotJobSpec`): `tc` placed at `k` and the job's trampoline;
under `__tls_get_addr`'s contract on the dispatcher's block `tb` (`WORKER_ID` at `tb + @DTPOFF`, the
word `cell`, which does not wrap around), its procedure linkage table entry a jump through its GOT
slot (`PltJmp`); the slots `tc`'s (`stride`, `k` values of `4/3 n` words); the closure's contract on
the tasks with `S'` bytes of stack, `S' + fr n ≤ S`, and its outputs as `OutsOk` says. -/
theorem slot_jobSpec {tc : TrampCode} {k : Nat} (hp : Placed tc.code k) {i : Fin 6}
    (hentry : trampoline i = tc.entry) {rt : Runtime} {S S' dtp : Nat} {cell tb : BitVec 64}
    (htls : TlsGetAddrSpec rt S' tb) (hplt : PltJmp "__tls_get_addr")
    (hcell : tb + addrOf dtpoff = cell) (hcellNW : cell.toNat + 8 ≤ 2 ^ 64)
    (hS : S' + fr (3 * tc.m3) ≤ S) {y : SlotView} (hstride : y.stride = tc.stride)
    (hk : 3 * y.k = 4 * (3 * tc.m3)) {vt : BitVec 64} {tasks : Nat} {P : DataMem → Prop}
    {inputs W : BitVec 64 → Prop} {val : Nat → List E} {out : Nat → DataMem → DataMem}
    {outs : Nat → List (BitVec 64 × Nat)} {Q : Nat → DataMem → Prop}
    (hcl : SlotTaskSpec S' tc.cl y tasks P inputs val outs Q) (hok : OutsOk y tasks W val out outs Q) :
    SlotJobSpec rt S dtp cell i y vt tasks P inputs val out W := by
  rintro tbs - c hc σ lines m ⟨⟨hrdi, hrsi, hrdx, hst, hal, hJ, hcw, ⟨hinv, hro, hreads, hap, hwsl, hmp⟩, -, hdf⟩,
    -, hrt, hts, hoff⟩
  have hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m :=
    { hS, hk, cellNW := hcellNW, hn := by have := tc.m3_pos; omega, st := hst, al := hal, inv := hinv, ro := hro,
      reads := hreads, ap := hap, wsl := hwsl, mp := hmp, claim := hc, cw := hcw, J := hJ,
      offRt := fun p hp ↦ ⟨(hoff p hp).1, (hoff p hp).2.1⟩, rdi := hrdi, rsi := hrsi, rdx := hrdx,
      df := hdf }
  have hrdx' : reg m .rdx = BitVec.ofNat 64 c.stop := by rw [← hrdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrsi' : reg m .rsi = BitVec.ofNat 64 c.start := by rw [← hrsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hent : Kraken.label! (trampoline i) = Host.addrOf (k + tc.o 0) := by
    rw [hentry]; exact hp.label tc.entry_at
  change Eventually _ _ ({ data := m, pc := Kraken.label! (trampoline i) } : MachineState)
  rw [hent]
  refine Eventually.bind (entry_run hp htls hplt hx hrt) fun st1 ⟨hpc1, hsp1, hbx1, hr151, hr141, hr121,
    hrax1, hT1, hH1, hdf1, σ', hinv', hlive', hgot', hthr, hkl, hown'⟩ ↦ ?_
  refine Eventually.bind (b1_run hp hx hcellNW hcell hT1 hpc1 hsp1 hr121 hrax1)
    fun st2 ⟨hpc2, hmem2, hsp2, hr122, hrax2, hkeep2, hdf2⟩ ↦ ?_
  rw [← hmem2] at hinv' hlive' hgot'
  have hT : MemOk (3 * tc.m3) S σ m st2.data.dmem := by rw [hmem2]; exact hT1
  set dT := st2.data.dmem with hdT
  have hbx2 : reg st2.data .rbx = BitVec.ofNat 64 c.stop := by rw [hkeep2 .rbx (by simp), hbx1, hrdx']
  have hr152 : reg st2.data .r15 = BitVec.ofNat 64 c.start := by rw [hkeep2 .r15 (by simp), hr151, hrsi']
  have hr142 : reg st2.data .r14 = y.data := by rw [hkeep2 .r14 (by simp), hr141]
  have hdfB : st2.data.df = false := hdf2.trans hdf1
  have hstop : c.stop < 2 ^ 64 := by rw [← hrdx]; exact (reg m .rdx).isLt
  have hstart : c.start < 2 ^ 64 := by have := hc.1; omega
  have hbxN : (reg st2.data .rbx).toNat = c.stop := by
    rw [hbx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstop]
  have hr15N : (reg st2.data .r15).toNat = c.start := by
    rw [hr152, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstart]
  -- To the epilogue: the first task by the slot's tag bit, then the loop.
  have hafter : ∀ st4, (FirstAt tc S y val out c m dT st4 ∧
      (st4.pc = Host.addrOf (k + tc.o 9) ∧ c.start + 1 < c.stop ∨
        (st4.pc = Host.addrOf (k + tc.o 6) ∨ st4.pc = Host.addrOf (k + tc.o 12)) ∧
          c.start + 1 = c.stop)) ∨ AtStop st4 →
      Eventually (step1 Host.exe) (fun st ↦ EpiAt tc k S y val out c m dT st ∨ AtStop st) st4 := by
    rintro st4 (⟨hF, ⟨hpc4, hlt⟩ | ⟨hpc4 | hpc4, heq⟩⟩ | hs)
    · exact Eventually.bind (first_b9 hp hx hok hT hF hpc4 hlt) fun st5 h5 ↦
        loop_run hp hcl hok hx hrt hT _ _ st5 rfl h5
    · exact (first_b6 hp hx hok hT hF hpc4 heq).mono fun _ h ↦ .inl h
    · exact .done _ (.inl (hF.epi hpc4 heq))
    · exact .done _ (.inr hs)
  have hepi : Eventually (step1 Host.exe) (fun st ↦ EpiAt tc k S y val out c m dT st ∨ AtStop st) st2 := by
    by_cases htag : wordOf dT (y.slot c.worker) 8 % 2 = 1
    · refine Eventually.bind (b23_run hp hx hstride hT (Host.addrOf (k + tc.o 4 + (tc.b 4).length)).toBitVec
        hpc2 hsp2 hr122 hr142 hrax2 hbxN hr15N) fun st3 ⟨hm3, hpc3⟩ ↦ ?_
      rw [ite_eq_left_of_eq_true _ _ (eq_true htag)] at hpc3
      refine Eventually.bind (head_set hp hcl hok hx hrt hT hstride hrax2 hbx2 hr152 htag hm3 hpc3
        (hm3.df.trans hdfB)) fun st4 h4 ↦ hafter st4 ?_
      rcases h4 with ⟨hF, h | ⟨hpc, he⟩⟩ | hs
      · exact .inl ⟨hF, .inl h⟩
      · exact .inl ⟨hF, .inr ⟨.inl hpc, he⟩⟩
      · exact .inr hs
    · refine Eventually.bind (b23_run hp hx hstride hT (Host.addrOf (k + tc.o 7 + (tc.b 7).length)).toBitVec
        hpc2 hsp2 hr122 hr142 hrax2 hbxN hr15N) fun st3 ⟨hm3, hpc3⟩ ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h htag] at hpc3
      refine Eventually.bind (head_clear hp hcl hok hx hrt hT hstride hrax2 hbx2 hr152 htag hm3 hpc3
        (hm3.df.trans hdfB)) fun st4 h4 ↦ hafter st4 ?_
      rcases h4 with ⟨hF, h | ⟨hpc, he⟩⟩ | hs
      · exact .inl ⟨hF, .inl h⟩
      · exact .inl ⟨hF, .inr ⟨.inr hpc, he⟩⟩
      · exact .inr hs
  refine Eventually.bind hepi fun stE hE ↦ hE.elim (fun h2 ↦ ?_) fun hs ↦ .done _ (.inr hs)
  refine (epi_run hp hx hok hT h2).mono fun st' ⟨hpc', hsp', hsv', hsl', hso', hk', hdf'⟩ ↦
    .inl ⟨hpc', hsp', σ', lines, ⟨⟨_, rfl, ?_⟩, ⟨hsv', ?_⟩, hdf', ?_⟩, ?_, fun _ h ↦ (nomatch h)⟩
  all_goals
    have hmidE := h2.mid
    have hloc := hok.loc
    have hsl := hx.slot_lt
    have hk24 : 8 + 24 * y.k = 8 + 32 * (3 * tc.m3) := hx.slotB_len
    have hJdT : ∀ p, JS y cell inputs W p → dT.get? p = m.dmem.get? p := fun p hp ↦ hx.JS_dT hT hp
    have hWJS : ∀ j, j < c.stop → ∀ p, InRegions (outs j) p → JS y cell inputs W p := fun j hj p h ↦
      .inr (.inr (.inr (hok.inW j (lt_of_lt_of_le hj hc.2.1) p h)))
    have hkeptT : KeptOff σ.own m.dmem st'.data.dmem := fun q hno hq ↦
      hk' q (hmidE.2 q (eT_kept hloc _ q (hT.kept q hno hq)))
    have hnoNew : ∀ p, ¬ NewLive σ σ' y.T lines lines p := fun p ⟨b, hb, hnew, hnl, _⟩ ↦
      hnew.elim (fun h ↦ h (hkl ▸ hb)) (fun ⟨j, hj, he⟩ ↦ hnl j hj he)
    have hlowS : ∀ p, Low m S p → scratch m S p := fun p h ↦ by
      rw [low_iff hx] at h; rw [scratch_iff hx.st]; omega
    have hlowR : ∀ p, Low m S p → scratchRet m S p := fun p h ↦ by
      rw [low_iff hx] at h; rw [scratchRet_iff hx.st]; omega
    -- Bytes outside the slot, the stack and the outputs are `dT`'s.
    have hout : ∀ p, ¬ y.SlotB c.worker p → ¬ Low m S p → st'.data.dmem.get? p = (eT out c dT c.stop).get? p :=
      fun p hs hl ↦ (hso' p hs).trans (hmidE.1 p fun h ↦ h.elim hl hs)
  · -- The claim's effect.
    intro p hp
    have hns : ¬ scratch m S p := fun h ↦ hp (.inl h)
    have hno : ¬ σ.own p := fun h ↦ hp (.inr ⟨.inl h, hnoNew p⟩)
    have hmp : (m.dmem.get? p).isSome := by
      cases hq : m.dmem.get? p
      · exact absurd ⟨.inr (.inl (by rw [hq]; rfl)), hnoNew p⟩ (fun h ↦ hp (.inr h))
      · rfl
    have hvals : y.vals (loopEff out c m.dmem) (y.slot c.worker) = y.vals dT (y.slot c.worker) :=
      SlotView.vals_congr fun q hq ↦ by
        rw [loopEff_same hloc c m.dmem fun ⟨j, _, hj, hw⟩ ↦ hwsl q (hok.inW j (lt_of_lt_of_le hj hc.2.1) q hw)
          (hx.slotB_slots hq), hJdT q (hx.slotB_JS hq)]
    by_cases hs : y.SlotB c.worker p
    · have hpi : p = y.slot c.worker + BitVec.ofNat 64 (p - y.slot c.worker).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hlt : (p - y.slot c.worker).toNat < 8 + 32 * (3 * tc.m3) := by
        have := hs; unfold SlotView.SlotB InRange at this; omega
      rw [SlotView.get?_slotEff (by omega), slotBytes_eq hvals, length_outBytes,
        length_accAt hok.len _ (SlotView.length_vals _ _), ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hpi,
        hsl' _ hlt, ← hpi]
    · rw [SlotView.slotEff_same (by omega) _ _ _ hs, hout p hs fun h ↦ hns (hlowS p h), eT_stop]
      by_cases hj : JS y cell inputs W p
      · exact loopEff_agree hloc c (hJdT p hj)
      · have hnw : ¬ ∃ j, c.start ≤ j ∧ j < c.stop ∧ InRegions (outs j) p := fun ⟨j, _, hj', hw⟩ ↦
          hj (hWJS j hj' p hw)
        rw [loopEff_same hloc c dT hnw, loopEff_same hloc c m.dmem hnw]
        exact hT.same p hns hno hmp
  · exact fun q hno hq ↦ hkeptT q (fun h ↦ hno (.inl h)) hq
  · -- The hole: the entry and `__tls_get_addr` leave it alone (`entry_run`); then the claim writes
    -- only its stack, its slot and its tasks' outputs, data memory.
    have hH2 : HoleKept m st2.data := fun p hp hn ↦ by rw [← hdT, hmem2]; exact hH1 p hp hn
    refine hH2.trans (HoleKept.of_sameOutside (m := st2.data)
      (R := fun p ↦ Low m S p ∨ y.SlotB c.worker p ∨ ∃ j, c.start ≤ j ∧ j < c.stop ∧ InRegions (outs j) p)
      (fun p hp ↦ ?_) fun p h ↦ hT.kept p ?_ ?_)
    · rw [hout p (fun h ↦ hp (.inr (.inl h))) (fun h ↦ hp (.inl h))]
      exact eT_same hloc fun j h1 h2 hw ↦ hp (.inr (.inr ⟨j, h1, h2, hw⟩))
    · rcases h with h | h | ⟨j, _, hj, hw⟩
      · exact (hx.offRt p (.inr (hlowR p h))).1
      · exact (hx.offRt p (.inl (hx.slotB_JS h))).1
      · exact (hx.offRt p (.inl (hWJS j hj p hw))).1
    · rcases h with h | h | ⟨j, _, hj, hw⟩
      · have := (low_iff hx).mp h
        have hi := hst.2.2 (p - (rspOf m - BitVec.ofNat 64 S)).toNat (by
          rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := hst.1; omega)
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hi
      · exact hx.JS_mapped (hx.slotB_JS h)
      · exact hx.JS_mapped (hWJS j hj p hw)
  · -- The runtime's state: `σ'` after `__tls_get_addr`, the scratches' lines unchanged.
    let C : BitVec 64 → Prop := fun p ↦ Low m S p ∨ y.SlotB c.worker p ∨
      ∃ j, c.start ≤ j ∧ j < c.stop ∧ InRegions (outs j) p
    have hCoff : ∀ p, C p → ¬ σ.own p ∧ GotApart p 1 ∧ (m.dmem.get? p).isSome := by
      rintro p (h | h | ⟨j, _, hj, hw⟩)
      · refine ⟨(hx.offRt p (.inr (hlowR p h))).1, (hx.offRt p (.inr (hlowR p h))).2, ?_⟩
        have := (low_iff hx).mp h
        have hi := hst.2.2 (p - (rspOf m - BitVec.ofNat 64 S)).toNat (by
          rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := hst.1; omega)
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hi
      · exact ⟨(hx.offRt p (.inl (hx.slotB_JS h))).1, (hx.offRt p (.inl (hx.slotB_JS h))).2,
          hx.JS_mapped (hx.slotB_JS h)⟩
      · have hjs := hWJS j hj p hw
        exact ⟨(hx.offRt p (.inl hjs)).1, (hx.offRt p (.inl hjs)).2, hx.JS_mapped hjs⟩
    have hso : SameOutside dT st'.data.dmem C := fun p hp ↦ by
      rw [hout p (fun h ↦ hp (.inr (.inl h))) (fun h ↦ hp (.inl h))]
      exact eT_same hloc fun j h1 h2 hw ↦ hp (.inr (.inr ⟨j, h1, h2, hw⟩))
    have hkT : Kept dT st'.data.dmem := fun q hq ↦ hk' q (hmidE.2 q (eT_kept hloc _ q hq))
    have hown : ∀ p, σ'.own p → ¬ C p := fun p ho hC ↦ by
      obtain ⟨hno, -, hm⟩ := hCoff p hC
      rcases hown' p ho with h | h
      · exact hno h
      · rw [Option.isNone_iff_eq_none] at h; rw [h] at hm; exact absurd hm (by decide)
    have hin1 : ∀ x : BitVec 64, InRange x 1 x := fun x ↦ by simp [InRange]
    refine ⟨⟨rt.inv_frame σ' dT _ hinv' fun p hp ↦ hso p (hown p hp),
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hlive' hkT,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgot' hso fun l hl j hj h ↦
        (hCoff _ h).2.1 l hl j hj (hin1 _)⟩,
      fun j hj ↦ ?_, fun j hj p hp ↦ .inr (.inr ⟨j, hj, hp⟩), fun b hb _ ↦ by rw [hkl]; exact hb,
      fun p hp ↦ (hown' p hp).elim .inl fun h ↦ .inr (.inl h), fun b hb hn ↦ absurd (hkl ▸ hb) hn, hthr⟩
    obtain ⟨hsa, hlv, hdis, hcown, htls, htw, hnl⟩ := hts j hj
    have hsoM : SameOutside m.dmem st'.data.dmem (fun p ↦ scratch m S p ∨ σ.own p ∨
        (m.dmem.get? p).isNone ∨ C p) := fun p hp ↦ by
      rw [hso p fun h ↦ hp (.inr (.inr (.inr h)))]
      refine hT.same p (fun h ↦ hp (.inl h)) (fun h ↦ hp (.inr (.inl h))) ?_
      cases hq : m.dmem.get? p
      · exact absurd (by rw [hq]; rfl) fun h ↦ hp (.inr (.inr (.inl h)))
      · rfl
    have hscrOwn : ∀ q, InScratch (scratchCell (tbs j) dtp) (lines j) q → ¬ σ.own q := fun q hq ↦ by
      rcases hq with hq | hq
      · exact (hcown q hq).1
      · have hpos : 0 < (lines j).2 := by
          by_contra hz
          rw [Nat.not_lt, Nat.le_zero] at hz
          simp [InRange, lineBlock, hz] at hq
        have e : q = (lineBlock (lines j)).1 + BitVec.ofNat 64 (q - (lineBlock (lines j)).1).toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        rw [e]
        exact hrt.2.1.1 _ (hlv hpos) _ hq
    refine ⟨ScratchAt.of_inScratch hsa (fun q hq hm ↦ hkeptT q (hscrOwn q hq) hm) hsoM fun q hq hm h ↦ ?_,
      fun h ↦ by rw [hkl]; exact hlv h, hdis, fun q hq ↦ ⟨fun h ↦ ?_, (hcown q hq).2⟩, by rw [hthr.1]; exact htls,
      fun p hp ↦ ?_, fun p hp b hb ↦ hnl p hp b (by rwa [hkl] at hb)⟩
    · have hq' : InScratch (scratchCell (tbs j) dtp) (lines j) (scratchCell (tbs j) dtp + BitVec.ofNat 64 q) :=
        .inl (inRange_self_add hq (by decide))
      rcases h with h | h | h | h
      · exact (hoff _ (.inr (by rw [scratchRet_iff hx.st]; rw [scratch_iff hx.st] at h; omega))).2.2 j hj hq'
      · exact (hcown _ (inRange_self_add hq (by decide))).1 h
      · simp_all
      · rcases h with h | h | ⟨j', _, hj', hw⟩
        · exact (hoff _ (.inr (hlowR _ h))).2.2 j hj hq'
        · exact (hoff _ (.inl (hx.slotB_JS h))).2.2 j hj hq'
        · exact (hoff _ (.inl (hWJS j' hj' _ hw))).2.2 j hj hq'
    · rcases hown' q h with h | h
      · exact (hcown q hq).1 h
      · have := hsa.2.2.2.2.2.2.2.2.1 (q - scratchCell (tbs j) dtp).toNat hq
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
        simp_all
    · obtain ⟨hm, hno, hap⟩ := htw p hp
      refine ⟨hkeptT p hno hm, fun h ↦ ?_, hap⟩
      rcases hown' p h with h | h
      · exact hno h
      · rw [Option.isNone_iff_eq_none] at h; rw [h] at hm; exact absurd hm (by decide)

end

end ProverAsm.Bus.X64.Products.Tramp
