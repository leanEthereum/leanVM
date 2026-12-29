module

public import ProverAsm.Bus.X64.LayoutTables.MemoryCols.Limbs
public import ProverAsm.Bus.X64.LayoutTables.MemoryCols.TailRows
public import ProverAsm.Heavy

/-!
# `Flushes::memory_cols` meets its contract

From `v`: `Flushes::memory` on the three values (`v_step`), the drop of the values (`w_step`), the return (`x_step`).
The cuts in order give `memoryCols_spec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryCols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Memory
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GShape)
open ProverAsm.Bus.X64.LayoutTables.Arith (LabOk)
open ProverAsm.Statement.TranscriptTier (stackRegion)
open ProverX64V3Clmul.Verifier.FlushesMemoryCols

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fA : FormRs}
  {tA : Option Node} {cs : List Nat} {m0 d1 : MachineData} {σ : RtState}

omit [Host] in
/-- **The read-only data apart from more areas**: at `m`, those of `h` or of `h'`. -/
theorem consts_union [Kraken.Labels] {σ σ' : RtState} {S S' : Nat} {A1 A2 As : List (BitVec 64 × Nat)}
    {m m' : MachineData} (h : FlushesConstsAt σ S A1 m) (h' : FlushesConstsAt σ' S' A2 m')
    (hs : ∀ r ∈ As, r ∈ A1 ∨ r ∈ A2) : FlushesConstsAt σ S As m := by
  refine ⟨fun c hc => ?_, fun ts hts => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.1 c hc
    exact ⟨h1, h2, fun r hr => (hs r hr).elim (h3 r) ((h'.1 c hc).2.2.1 r), h4⟩
  · obtain ⟨h1, h2, h3⟩ := h.2 ts hts
    exact ⟨h1, fun r hr => (hs r hr).elim (h2 r) ((h'.2 ts hts).2.1 r), h3⟩

/-- **`memory`'s precondition** at a callee entered at the frame's base: the `Flushes` and the address as at the entry,
the three values on the frame at 24. -/
theorem memory_pre (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) {Sc : Nat} (hSr : Sc + 224 ≤ S)
    (hrsp : rspOf d1 = frB 224 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ d1)
    (hkm : KeptMine σ0 S m0 d1) (hdf : d1.df = false) (hrdi : reg d1 .rdi = reg m0 .rdi)
    (hrsi : reg d1 .rsi = reg m0 .rsi) (hrcx : reg d1 .rcx = frB 224 m0 + BitVec.ofNat 64 24) {tv : List (Option Node)}
    (hfV : FormSliceAt d1.dmem (frB 224 m0 + BitVec.ofNat 64 24) (vals cs).toList tv)
    (hhV : HeightsAt d1.dmem (frB 224 m0 + BitVec.ofNat 64 24) 3 0)
    (hN : ∀ x ∈ tv.flatMap formBlocks, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hNp : (tv.flatMap formBlocks).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2)
    (hlive0 : ∀ x ∈ σ0.live, x ∈ σ.live) : MemoryPre rt Sc H σ bP bL lP lL fA tA (vals cs) tv d1 := by
  have hS : 224 ≤ S := by omega
  have hC := ctxK h hS
  have hO := rwK_ok h
  have hA := argsK h
  obtain ⟨h16', hret⟩ := ret_callee hC h.1.2.2.1 (by decide) hrt hrsp
  have hNpos : ∀ x ∈ tv.flatMap formBlocks, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 := fun x hx =>
    ⟨(hN x hx).1, (hN x hx).2, by
      obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
      exact Tables.formBlocks_pos ht⟩
  have hws : ∀ w ∈ [((24 : Nat), 72)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 224 + 8 ∧ 0 < w.2 := by simp
  obtain ⟨hmapG, hno, -, -⟩ := callee_env hC hSr hrsp hrt hk0 hws (List.pairwise_singleton _ _) hNpos (Kept.refl _) hNp
  have hrsiL : LabOk σ0 S m0 (reg m0 .rsi, 24) := args_lab hA (by simp)
  -- the entry's regions
  have hE : ∀ e ∈ (reg m0 .rdi, 48) :: (reg m0 .rsi, 24) :: (bP.block 24 ++ bL.block 24 ++ formBlocks tA),
      LabOk σ0 S m0 e ∧ 0 < e.2 := fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hO.self, Nat.succ_pos 47⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hrsiL, Nat.succ_pos 23⟩
      · exact ⟨hO.blk e he, hO.pos e he⟩
  have hEp : ((reg m0 .rdi, 48) :: (reg m0 .rsi, 24) :: (bP.block 24 ++ bL.block 24 ++ formBlocks tA)).Pairwise
      fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
    hA.2.2.2.2.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ ((List.sublist_cons_self _ _).trans
      (List.sublist_cons_self _ _))))
  have hD := disj_mix hC hSr hrsp hrt hk0 hws (List.pairwise_singleton _ _) hNpos (Kept.refl _) hNp hE hEp
  have hfa : frameAreas 224 m0 [(24, 72)] = [(reg d1 .rcx, 72)] := by rw [hrcx]; rfl
  rw [hfa] at hmapG hno hD
  have lv : ∀ {x : BitVec 64 × Nat}, x ∈ σ.live → x ∈ σ.live ∧ Mapped d1.dmem x.1 x.2 ∧ NoWrap x.1 x.2 := fun hl =>
    ⟨hl, (hrt.rtAt.2.1.2.2 _ hl).1, (hrt.rtAt.2.1.2.2 _ hl).2.1⟩
  have hsame : ∀ {q : BitVec 64 × Nat}, LabOk σ0 S m0 q → ∀ j n, j + n ≤ q.2 →
      Same m0.dmem d1.dmem (off q.1 j) (off q.1 j) n := fun {q} hq j n hj i hi => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact lab_kept hC hkm hq (inRange_add (by omega))
  have hmp : ∀ {q : BitVec 64 × Nat}, LabOk σ0 S m0 q → Mapped d1.dmem q.1 q.2 := fun {q} hq i hi => by
    rw [lab_kept hC hkm hq (inRange_add hi)]
    exact hq.1 i hi
  have hoff0 : ∀ x : BitVec 64, off x 0 = x := fun x => by simp [off]
  have hcs := consts_frame hC hSr hrsp hrt hkm (constsK h) (ws := [(24, 72)]) (by simp) (bl := []) (d0 := d1) nofun
  unfold MemoryPre
  rw [hrdi, hrsi, ← hrcx] at *
  refine ⟨⟨callee_rtPre_rt hC hSr hrsp hk0 hrt, hdf, h16', hret⟩, ⟨?_, ?_, hO.capP, hO.capL, fun x hx => ?_⟩, ?_, hfV,
    ?_, Tables.HeightsAt.of_ones fun i hi => ?_, ⟨fun r hr => ?_, fun p hp => ?_, fun x hx => ?_, ?_⟩, ?_⟩
  · exact VecHdrAt.move hO.hdrP (by simpa [hoff0] using hsame hO.self 0 24 (by simp))
  · exact VecHdrAt.move hO.hdrL (hsame hO.self 24 24 (by simp))
  · exact lv (hlive0 x (hO.live x (List.mem_append_left _ hx)))
  · exact h.2.2.1.move (by simpa [hoff0] using hsame hrsiL 0 24 (by simp)) fun a ⟨x, hx, hin⟩ =>
      lab_kept hC hkm (hO.blk x (List.mem_append_right _ hx)) hin
  · exact Tables.HeightsAt.move_one h.2.2.2.1 (by simpa [hoff0] using hsame hrsiL 0 24 (by simp))
  · intro j hj
    obtain rfl : j = 0 := by omega
    obtain ⟨x, hx, hle⟩ := hhV i hi
    refine ⟨x, ?_, by omega⟩
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨hmp hO.self, hO.got⟩
    · exact ⟨hmp hrsiL, (hA.1 _ (by simp)).2⟩
    · exact hmapG _ (List.mem_singleton_self _)
  · obtain ⟨r, hr, hin⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact mine_not_own hrt (labOk_byte hC hO.self hin)
    · exact mine_not_own hrt (labOk_byte hC hrsiL hin)
    · exact hno _ ⟨_, List.mem_singleton_self _, hin⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact lv (hlive0 x (hO.live x (List.mem_append_right _ hx)))
    · exact lv (hN x hx).1
  · refine disjoint_perm hD (List.perm_iff_count.mpr fun a => ?_)
    simp only [List.cons_append, List.nil_append, List.count_cons, List.count_append]
    omega
  · refine consts_union hcs (constsK h) fun r hr => ?_
    rw [hfa, List.append_nil]
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hr ⊢
    rcases hr with rfl | rfl | rfl | hr | hr
    · simp
    · simp
    · simp
    · simp [hr]
    · simp [hr]

/-- The tail's facts at `w`: the three values on the frame, their trees the method's. -/
abbrev TW (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (bP bL : Buf) (lP lL : Nat) (fA : FormRs)
    (tA : Option Node) (cs : List Nat) (tv : List (Option Node)) : (Nat → BitVec 64) → MachineData → Prop :=
  TailP rt σ0 m0 (rwK m0 bP bL lP lL fA tA cs) (tv.flatMap formBlocks) fun d =>
    FormSliceAt d.dmem (frB 224 m0 + BitVec.ofNat 64 24) [val cs 0, val cs 1, val cs 2] tv

/-- **`Flushes::memory`** on the three values, from `v` to `w`. -/
theorem v_step (hp : Placed code k) (hmem : MemorySpec rt Sr) (hSc : memoryStack Sr H + 224 ≤ S)
    (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 224 S σ0 m0 v (Held rt σ0 m0 224 (PC cs m0) (rK (recsV cs)) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ tv g', AtTail k 224 S σ0 m0 (rwK m0 bP bL lP lL fA tA cs) w
      (TW rt σ0 m0 bP bL lP lL fA tA cs tv) g' st') st := by
  have hS : 224 ≤ S := by omega
  have hC := ctxK h hS
  have hO := rwK_ok h
  have hAc : FrameCut 224 v := ⟨.inl rfl, rfl, rfl, rfl⟩
  have hstd : RegsOk 224 2 σ0 S m0 v g := (hAc.std hA fun i hi => by
    obtain ⟨h1, h2, h3, -⟩ := hO.slot i hi
    exact ⟨h1, fun h => h2 (.inl h), h3, not_inRegions_nil⟩).regsOk
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wV ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := v_regs
  have hwi := callOk2_within v_call
  have hF : Held rt σ0 m0 224 (PC cs m0) (rK (recsV cs)) [] g st1.data :=
    Held.leaf hC hA hA.p hstd (blkIn_none (by decide) rfl) hm hwi (by decide) v_un
      (by simp [RecsIn, Tables.GRecs.recs])
  have hkm := keptMine_leaf hC hA (by decide) hm hwi (by decide)
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp : rspOf st1.data = frB 224 m0 := (hm.regs .rsp _ hr1).trans ((hstd.ptr 0).trans (BitVec.add_zero _))
  have hrdi : reg st1.data .rdi = reg m0 .rdi := (hm.regs .rdi _ hr2).trans (hA.fixed.regs .rdi)
  have hrsi : reg st1.data .rsi = reg m0 .rsi := (hm.regs .rsi _ hr3).trans (hA.fixed.regs .rsi)
  have hrdx : reg st1.data .rdx = reg m0 .rdx := (hm.regs .rdx _ hr4).trans (hA.fixed.regs .rdx)
  have hrcx : reg st1.data .rcx = frB 224 m0 + BitVec.ofNat 64 24 := (hm.regs .rcx _ hr5).trans (hstd.ptr 24)
  obtain ⟨hdf, -, -, σ1, s, hrt, hperm, hnb, hat⟩ := hF
  obtain ⟨t0, t1, t2, hsf⟩ : ∃ t0 t1 t2, s.forms = [t0, t1, t2] := by
    have hfl : s.forms.length = 3 := hat.2.2.2.1
    match hv : s.forms, hfl with
    | [t0, t1, t2], _ => exact ⟨t0, t1, t2, rfl⟩
  have hst : s.t = [] := List.length_eq_zero_iff.mp hat.1.1.1
  have hsv : s.vecs = [] := List.length_eq_zero_iff.mp hat.1.2.1
  have h0 := hat.2.2.2.2 0 (by simp) (by rw [hsf]; simp)
  have h1 := hat.2.2.2.2 1 (by simp) (by rw [hsf]; simp)
  have h2 := hat.2.2.2.2 2 (by simp) (by rw [hsf]; simp)
  simp only [hsf, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  have hblk : ([] : List (BitVec 64 × Nat)) ++ s.blocks (rK (recsV cs)) = [t0, t1, t2].flatMap formBlocks := by
    simp [GShape.blocks, Tables.tabsBlocks, hst, hsv, hsf]
  rw [hblk] at hperm hnb
  have hoff : ∀ a b, off (frB 224 m0 + BitVec.ofNat 64 a) b = frB 224 m0 + BitVec.ofNat 64 (a + b) := fun a b => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hfV : FormSliceAt st1.data.dmem (frB 224 m0 + BitVec.ofNat 64 24) [val cs 0, val cs 1, val cs 2] [t0, t1, t2] :=
    ⟨rfl, fun i hi hi' => by
      rw [hoff]
      match i, hi with
      | 0, _ => exact h0.1
      | 1, _ => exact h1.1
      | 2, _ => exact h2.1⟩
  have hhV : HeightsAt st1.data.dmem (frB 224 m0 + BitVec.ofNat 64 24) 3 0 := Tables.HeightsAt.of_ones fun i hi => by
    rw [hoff]
    match i, hi with
    | 0, _ => exact h0.2 (by simp)
    | 1, _ => exact h1.2 (by simp)
    | 2, _ => exact h2.2 (by simp)
  have hpre := memory_pre h hSc hrsp hk0 hrt hkm hdf hrdi hrsi hrcx (tv := [t0, t1, t2])
    (by rw [vals_toList]; exact hfV) hhV (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ hx), hnb x hx⟩)
    (Tables.live_pairwise hrt hperm) fun x hx => hperm.mem_iff.mpr (List.mem_append_right _ hx)
  refine Eventually.mono (tail_rows (R := rwK m0 bP bL lP lL fA tA cs) (A := v) (B := w) (p := 1)
    (hmem _ H σ1 bP bL lP lL fA tA (vals cs) [t0, t1, t2] (le_refl _)) hO hC hSc hAc ⟨.inl rfl, rfl, rfl, rfl⟩
    (by decide) hA hm hpc v_call (by decide +kernel) hrsp hrt hperm hnb hkm hpre (fun d2 hq => ?_)
    (X' := fun d => FormSliceAt d.dmem (frB 224 m0 + BitVec.ofNat 64 24) [val cs 0, val cs 1, val cs 2] [t0, t1, t2])
    fun d2 hag hfr => ⟨rfl, fun i hi hi' => ?_⟩) fun st2 h => h.imp_right fun ⟨g', h⟩ => ⟨_, g', h⟩
  · unfold MemoryPost at hq
    rw [hrdi, hrdx] at hq
    exact hq
  · refine (hfV.2 i hi hi').move (fun j hj => ?_) (hag.mono fun x hx =>
      List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hx⟩)
    have hi : i < 3 := hi
    rw [hoff, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (by omega)

/-- **The drop of the three values**, from `w` to `x`. -/
theorem w_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 224 ≤ S)
    (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) {tv : List (Option Node)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtTail k 224 S σ0 m0 (rwK m0 bP bL lP lL fA tA cs) w
      (TW rt σ0 m0 bP bL lP lL fA tA cs tv) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtTail k 224 S σ0 m0 (rwK m0 bP bL lP lL fA tA cs) x
      (TailP rt σ0 m0 (rwK m0 bP bL lP lL fA tA cs) [] fun _ => True) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wW ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := w_regs
  exact slice_drop (A := w) (B := x) (p := 1) (op := 24) hdrop (rwK_ok h) (ctxK h (by omega)) hSr
    ⟨.inl rfl, rfl, rfl, rfl⟩ ⟨.inl rfl, rfl, rfl, rfl⟩ (by decide) hA hm hpc w_call (by decide +kernel) (by decide)
    (by simp) (by simp) hr1 hr2
    (by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]; rfl) w_un

/-- **The return**, from `x`. -/
theorem x_step (hp : Placed code k) (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hS : 224 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtTail k 224 S σ0 m0 (rwK m0 bP bL lP lL fA tA cs) x
      (TailP rt σ0 m0 (rwK m0 bP bL lP lL fA tA cs) [] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      MemoryColsPost rt S σ0 bP bL lP lL fA tA cs m0 st'.data) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  exact tail_exit (A := x) (rwK_ok h) (ctxK h hS) ⟨.inl rfl, rfl, rfl, rfl⟩ hA hm hpc x_exit (by decide) x_within

omit [Host] in
/-- `memory`'s stack holds its callees'. -/
theorem stack_mem (hS : memoryColsStack Sr H ≤ S) : Sr + 224 ≤ S := by
  have h1 : Sr ≤ memoryStack Sr H := by
    unfold memoryStack countedClosureStack specExtendStack
    omega
  exact Nat.le_trans (Nat.add_le_add_right h1 224) hS

/-- **`Flushes::memory_cols` meets its contract**, with `malloc`'s, `free`'s, `Flushes::memory`'s and
`drop_glue::<[Form]>`'s contracts for `Sr` bytes of stack. -/
theorem memoryCols_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hmem : MemorySpec rt Sr) (hdrop : DropFormsSpec rt Sr) : MemoryColsSpec rt Sr := by
  intro S H σ0 bP bL lP lL fA tA cs hS m0 h
  have hSc : memoryStack Sr H + 224 ≤ S := hS
  have hSr : Sr + 224 ≤ S := stack_mem hS
  have hS0 : 224 ≤ S := Nat.le_trans (Nat.le_add_left _ _) hSr
  rw [show Kraken.label! memoryColsLabel = Host.addrOf (k + 0) from hp.label (by decide +kernel), Nat.add_zero]
  refine Eventually.bind (entry_step hp h hS0) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (first_zero hp hmal hSr h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (limb0 hp hmal hfree hSr h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (next_zero hp hmal hSr h (i := 0) (by decide) hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (limb1 hp hmal hfree hSr h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (next_zero hp hmal hSr h (i := 1) (by decide) hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (limb2 hp hmal hfree hSr h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (v_step hp hmem hSc h hA) fun st h1 => ?_
  obtain h1 | ⟨tv, g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (w_step hp hdrop hSr h hA) fun st ⟨g, hA⟩ => ?_
  exact Eventually.mono (x_step hp h hS0 hA) fun _ h => .inl h

end

#guard_axioms memoryCols_spec

end

end ProverAsm.Bus.X64.LayoutTables.MemoryCols
