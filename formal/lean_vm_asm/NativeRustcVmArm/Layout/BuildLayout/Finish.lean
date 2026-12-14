module

public import NativeRustcVmArm.Code.Vm.PlacementsOf.Names
public import NativeRustcVmArm.Layout.BuildLayout.Kappas

/-!
# `build_layout`: `placements_of`, the stack's log-size, the return (`b16` to `b18`)

`b16` calls `placements_of` on the frame's `kappas` and the layout's placements; `b17` tests its
result (always `Some`); `b18` stores the stack's log-size and the epilogue returns `1`
(`finish`). The words stored then make the layout the model's (`layoutWAt_of`).
-/

namespace NativeRustcVmArm.Layout.BuildLayout

open LeanVM (bitLength log2Ceil)
open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.BuildLayout
open NativeVm.Model NativeRustcVm.Layout LeanVM.Protocol.Verifier NativeVm.Math.Layout
open NativeRustcVm (WordAt WordsAt addr_add_add addr_add_zero toNat_add_ofNat)
open NativeRustcVmArm.Arrays (Body calleeRegs inSlots keepsAll restores)
open NativeRustcVm.Transcript (off)

public section

/-! ## The layout from its words -/

theorem Ws.tail {d : Mem 64} {b : BitVec 64} {x : Nat × UInt64} {ws : List (Nat × UInt64)}
    (h : Ws d b (x :: ws)) : Ws d b ws := fun p hp ↦ h p (List.mem_cons_of_mem _ hp)

theorem PlacementWAt.of_same {d d' : Mem 64} {a : BitVec 64} {p : Option Placement}
    (h : PlacementWAt d a p) (hs : Same d d' a 24) : PlacementWAt d' a p := by
  cases p with
  | none => exact WordAt.of_same (n := 24) h hs (by decide)
  | some q =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact ⟨WordAt.of_same h0 hs (by decide), h1, h2,
      WordAt.of_same h3 (hs.sub (o := 8) (k := 8) (by decide)) (Nat.le_refl _),
      WordAt.of_same h4 (hs.sub (o := 16) (k := 8) (by decide)) (Nat.le_refl _)⟩

theorem getElem_getD {xs : Array Nat} {t : Nat} (h : t < xs.size) : xs[t] = xs.getD t 0 := by
  simp [Array.getD, h]

/-- **The layout** from the words `build_layout` stored. -/
theorem layoutWAt_of {d : Mem 64} {a : BitVec 64} {lm lb : Nat}
    {rows : Array Nat} (hrs : rows.size = 6) (hlm : lm ≤ 30) (hlb : lb ≤ 30)
    (hr : ∀ t < 6, rows.getD t 0 ≤ 2 ^ 30)
    (hW : Ws d a ((16, (layoutF lm lb rows).stackLog.toUInt64) ::
      (24, (layoutF lm lb rows).stackLanes.toUInt64) :: wsK lm lb rows))
    (hsl : (layoutF lm lb rows).stackLog < 2 ^ 64)
    (hsn : (layoutF lm lb rows).stackLanes < 2 ^ 64)
    (hpl : ∀ c (h : c < (layoutF lm lb rows).placements.size),
      PlacementWAt d (off a (128 + placementBytes * c)) (layoutF lm lb rows).placements[c]) :
    LayoutWAt d a (layoutF lm lb rows) := by
  obtain ⟨f1, f2, f4, f5, f6, -, -⟩ := layoutF_facts lm lb rows
  have hK := hW.tail.tail
  refine ⟨f1 ▸ hlm, ?_, f2 ▸ hlb, ?_, hsl, ?_, hsn, ?_,
    by rw [f4, table_count]; exact heightsF_size hrs, ?_,
    ?_, ?_, by rw [f6]; rfl, hpl⟩
  · rw [f1, ← addr_add_zero a]; exact hK.get (by simp)
  · rw [f2]; exact hK.get (by simp)
  · exact hW.get (by simp)
  · exact hW.get (by simp)
  · rw [f4]
    intro h hh
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hh
    have hi' : i < 6 := by rw [heightsF_size hrs] at hi; exact hi
    rw [getElem_getD hi]
    exact heights_le hrs hr hi'
  · rw [f4]
    exact heights_words hrs hK
  · refine ⟨rows, table_count.symm ▸ hrs, fun x hx ↦ ?_, ?_, by rw [f4]; exact f5⟩
    · obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hx
      rw [getElem_getD hi]
      exact hr i (by omega)
    · refine wordsAt_natWords fun t ht ↦ ?_
      rw [addr_add_add, getElem_getD ht]
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega)
        with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hK.get (by simp)

/-! ## The end -/

variable [Host] {k : Nat}

omit [Host] in
theorem pS_le : 1728 + placementsOfStack ≤ SS := by decide

omit [Host] in
/-- The callee's stack below the frame is off the stack's top `96` bytes. -/
theorem callee_not_top {m0 st : MachineData} {n' : Nat} (hsp1 : 1728 ≤ m0.regs.SP.toNat)
    (hn : 1728 + n' ≤ m0.regs.SP.toNat)
    (hsp : st.regs.SP.toBitVec = m0.regs.SP.toBitVec - BitVec.ofNat 64 1728) {p : BitVec 64}
    (h : InRange (stackBelow st n') n' p) :
    ¬InRange (m0.regs.SP.toBitVec - BitVec.ofNat 64 96) 96 p := by
  have e1 := sp_toNat_sub (m0 := m0) hsp1
  have e2 : (stackBelow st n').toNat = m0.regs.SP.toNat - 1728 - n' := by
    unfold stackBelow
    rw [hsp, Arrays.toNat_sub_ofNat (by rw [e1]; omega), e1]
  have hnw : NoWrap (stackBelow st n') n' := by
    unfold NoWrap; rw [e2]; have := m0.regs.SP.toNat_lt; omega
  exact not_top_of_low (by omega) hnw (by rw [e2]; omega) h

omit [Host] in
theorem cols_lt {lm lb : Nat} {rows : Array Nat} (hrs : rows.size = 6) (hlm : lm ≤ 30)
    (hlb : lb ≤ 30) (hr : ∀ t < 6, rows.getD t 0 ≤ 2 ^ 30) :
    ∀ x ∈ columnKappas lm lb (heightsF rows), x ≤ 36 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hx
  have hi' : i < 201 := by rw [columnKappas_size'] at hi; exact hi
  rw [getElem_getD hi, columnKappas_getD _ _ _ hi']
  exact kapF_le hlm hlb (fun t ht ↦ heights_le hrs hr ht) i

/-- **`placements_of`, the stack's log-size and lanes, the return.** -/
theorem finish (hp : Placed code k)
    (hpl : Spec (Labels.label NativeRustcVmArm.Vm.PlacementsOf.entryLabel) PlacementsOfPre PlacementsOfPost)
    {bc : Nat} {m0 : MachineData} (hF : Facts bc m0) {lm lb : Nat} {rows : Array Nat}
    (hrs : rows.size = 6) (hlm : lm ≤ 30) (hlb : lb ≤ 30) (hr : ∀ t < 6, rows.getD t 0 ≤ 2 ^ 30)
    (hres : buildLayout bc m0.regs.X1.toNat (rowsOf m0) = some (layoutF lm lb rows))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.BuildLayout.b16Offset)) (hbd : Bd m0 st.data)
    (h22 : st.data.regs.getXReg .X22 = m0.regs.X3)
    (h21 : (st.data.regs.getXReg .X21).toBitVec = ll m0 + BitVec.ofInt 64 32)
    (hW : Ws st.data.dmem (ll m0) (wsK lm lb rows))
    (hK : WordsAt st.data.dmem (kb m0) (natWords (columnKappas lm lb (heightsF rows)))) :
    Eventually (step1 Host.exe) (Post bc m0) st := by
  have hS := hF.stack
  have hsp := hF.sp
  have hle := pS_le
  have hfs := sp_toNat_sub (m0 := m0) (n := 1728) hsp
  have hlt := m0.regs.SP.toNat_lt
  have hSS : SS ≤ m0.regs.SP.toNat := hS.2.1
  have hfb : (fb m0).toNat = m0.regs.SP.toNat - 1728 := hfs
  have hspe : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hfo : ∀ o, o ≤ 1728 → (fb m0 + BitVec.ofNat 64 o).toNat = m0.regs.SP.toNat - 1728 + o :=
    fun o ho ↦ by rw [NativeRustcVm.toNat_add_ofNat (by rw [hfb]; omega), hfb]
  -- `b16`
  refine exec_at (infix_of b16_in_code (by simp [b16]) hp) run_b16 (Env.wf_nil _) hpc (match_nil _)
    fun st1 hm1 hpc1 ↦ ?_
  have hb1 := hbd.of_block (match_nil _) hm1 (Env.wf_nil _) rfl (Arrays.after_eq run_b16 ▸ b16_keeps).1
  have hk1 := Arrays.regs_eq_of (match_nil _) hm1 _ (Arrays.after_eq run_b16 ▸ b16_keeps).2
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hx0 : st1.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 1608 := by
    have := hm1.regs .X0 _ rfl
    sym_simp at this
    show (st1.data.regs.getXReg .X0).toBitVec = _
    rw [this]
    show st.data.regs.SP.toBitVec + BitVec.ofNat 64 1608 = _
    rw [hbd.sp]
  have hx1 : st1.data.regs.X1.toBitVec = kb m0 := by
    have := hm1.regs .X1 _ rfl
    sym_simp at this
    show (st1.data.regs.getXReg .X1).toBitVec = _
    rw [this]
    exact hbd.sp
  have hx2 : st1.data.regs.X2.toBitVec = ll m0 + BitVec.ofNat 64 128 := by
    have := hm1.regs .X2 _ rfl
    sym_simp at this
    show (st1.data.regs.getXReg .X2).toBitVec = _
    rw [this, Env.ofMachine_regs, h21, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl,
      addr_add_add]
  have hn : natsOf st1.data st1.data.regs.X1 columnCountW = columnKappas lm lb (heightsF rows) :=
    natsOf_of_words (by rw [hx1, hd1]; exact hK)
      (fun x hx ↦ by have := cols_lt hrs hlm hlb hr x hx; omega) (columnKappas_size' _ _ _)
  have hfr := Arrays.frame_ok hS (F := 1728) (by decide)
  have hlay := hF.lay_apart (o := 128) (n := 4824) (by decide) (by decide)
  have e128 := hF.lay_toNat (o := 128) (by decide)
  have hpre : PlacementsOfPre st1.data := by
    refine ⟨stackOk_body hS hb1 (by decide) hle, rodataAt_body hS hF.rod hb1 hF.lrod hF.lr.2 hle,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hx1]
      simpa only [kb, NativeRustcVm.addr_add_zero] using
        (Layout.readable_sub (o := 0) (j := kappasBytes) ⟨hfr.1, hfr.2.1⟩ hb1.kept (by decide))
    · rw [hx1]
      change Apart (fbase m0 1728) kappasBytes (stackBelow st1.data placementsOfStack) placementsOfStack
      have ha := frame_apart_callee hS hb1.sp hle (o := 0) (k := kappasBytes) (by decide)
      rw [NativeRustcVm.addr_add_zero] at ha
      exact ha
    · rw [hx2]; exact Layout.readable_sub hF.lr hb1.kept (by decide)
    · rw [hx2]; exact apart_callee hS hb1.sp hle hlay
    · rw [hx2]
      intro t
      have := hF.lrod t
      unfold NativeRustcVm.Apart at this ⊢
      rw [e128]
      unfold layoutBytes placementBytes columnCountW at this
      unfold placementsBytes placementBytes columnCountW
      omega
    · rw [hx1, hx2]
      change Apart (fbase m0 1728) kappasBytes (ll m0 + BitVec.ofNat 64 128) 4824
      have ha := apart_frame_sub hS (F := 1728) (by decide) hlay (o := 0) (k := kappasBytes) (by decide)
      rw [NativeRustcVm.addr_add_zero] at ha
      exact ha
    · rw [hx0]; exact Layout.readable_sub ⟨hfr.1, hfr.2.1⟩ hb1.kept (by decide)
    · rw [hx0]; exact frame_apart_callee hS hb1.sp hle (o := 1608) (k := placementsRetBytes) (by decide)
    · rw [hx0]
      intro t
      have := (hF.rod.apart t).symm
      unfold NativeRustcVm.Apart at this ⊢
      rw [hfo 1608 (by decide)]
      rw [show (stackBelow m0 SS).toNat = m0.regs.SP.toNat - SS from Arrays.toNat_sub_ofNat hSS] at this
      unfold placementsRetBytes
      omega
    · rw [hx0, hx1]
      simp only [Apart]
      rw [hfo 1608 (by decide)]
      simp only [kb, hfb]
      unfold placementsRetBytes kappasBytes columnCountW
      omega
    · rw [hx0, hx2]
      exact apart_frame_sub hS (F := 1728) (by decide) hlay (o := 1608) (k := placementsRetBytes)
        (by decide)
    · rw [hn]; exact cols_lt hrs hlm hlb hr
  refine call_then hpc1 hpl hpre fun st2 hpc2 hpost ↦ ?_
  obtain ⟨h0, hsl64, h8, hsn64, h16, hsz, hpw, hch, hs2⟩ := hpost
  rw [hn] at hsl64 h8 hsn64 h16 hsz hpw
  rw [hx2] at hch hpw
  rw [hx0] at hch h0 h8 h16
  have hret : ∀ q, InRange (fb m0 + BitVec.ofNat 64 1608) placementsRetBytes q →
      InRange (stackBelow m0 SS) SS q ∧ ¬InRange (m0.regs.SP.toBitVec - BitVec.ofNat 64 96) 96 q :=
    fun q hq ↦ kap_in hS (F := 1728) (K := 1632) (G := 96) (by decide) (by decide)
      (NativeRustcVm.InRange.mono hq
        (by unfold NativeRustcVm.NoWrap placementsRetBytes; rw [hfo 1608 (by decide)]; omega)
        (by unfold NativeRustcVm.NoWrap; rw [hfb]; omega) (by rw [hfo 1608 (by decide)]; omega)
        (by rw [hfo 1608 (by decide)]; unfold placementsRetBytes; omega))
  have hR : ∀ p, (InRange (ll m0 + BitVec.ofNat 64 128) placementsBytes p ∨
      InRange (fb m0 + BitVec.ofNat 64 1608) placementsRetBytes p ∨
      InRange (stackBelow st1.data placementsOfStack) placementsOfStack p) →
      (InRange (ll m0) layoutBytes p ∨ InRange (stackBelow m0 SS) SS p) ∧
        ¬InRange (m0.regs.SP.toBitVec - BitVec.ofNat 64 96) 96 p := by
    intro p hp
    rcases hp with hp | hp | hp
    · have hin := NativeRustcVm.InRange.of_sub hp hF.lr.2 (by decide)
      exact ⟨.inl hin, not_top_of_apart hS (by decide) hF.lo hF.lr.2 hin⟩
    · exact ⟨.inr (hret p hp).1, (hret p hp).2⟩
    · exact ⟨.inr (callee_stack hS hb1.sp hle hp), callee_not_top hsp (by have := hS.2.1; omega)
        hb1.sp hp⟩
  have hb2 : Bd m0 st2.data := Body.of_call_stack (G := 96) hb1 hch (fun p hp ↦ hR p hp) hs2
    slots_top (by decide) hsp
  have hW2 : Ws st2.data.dmem (ll m0) (wsK lm lb rows) := by
    refine Ws.of_same (hd1 ▸ hW) fun p hp j hj ↦ hch _ fun h ↦ ?_
    have hle' : p.1 + 8 ≤ 128 := (show ∀ q ∈ wsK lm lb rows, q.1 + 8 ≤ 128 by simp) p hp
    have hlo := hF.lay_off (o := p.1 + j) (by unfold layoutBytes placementBytes columnCountW; omega)
    rcases h with h | h | h
    · have e := hF.lay_toNat (o := p.1 + j) (by unfold layoutBytes placementBytes columnCountW; omega)
      rw [inRange_iff (NativeRustcVm.NoWrap.sub hF.lr.2 (by decide)), e, e128] at h
      omega
    · exact hlo (hret _ h).1
    · exact hlo (callee_stack hS hb1.sp hle h)
  -- `b17`: the tag
  have hla : Apart (ll m0) 128 (fb m0) 1728 := by
    have := hF.lo
    simp only [OffStack, Apart] at this ⊢
    rw [show (stackBelow m0 SS).toNat = m0.regs.SP.toNat - SS from Arrays.toNat_sub_ofNat hSS] at this
    rw [hfb]
    unfold layoutBytes placementBytes columnCountW at this
    omega
  have finWf : ∀ {st' : MachineData}, Bd m0 st' →
      (Env.ofMachine st' [(ll m0, 128), (fb m0, 1728)]).WF := fun {st'} hb ↦
    Env.wf_of ⟨⟨fun i hi ↦ hb.kept _ (hF.lr.1 i (by unfold layoutBytes placementBytes columnCountW; omega)),
      NativeRustcVm.NoWrap.mono hF.lr.2 (show 128 ≤ layoutBytes by decide)⟩,
      ⟨fun i hi ↦ hb.kept _ (hfr.1 i hi), hfr.2.1⟩, trivial⟩
      (List.pairwise_pair.mpr hla)
  have finMatch : ∀ {st' : MachineData}, Bd m0 st' → st'.regs.getXReg .X22 = m0.regs.X3 →
      Match (Env.ofMachine st' [(ll m0, 128), (fb m0, 1728)]) finS st' := fun {st'} hb h22' ↦
    match_ofMachine ⟨rfl, nofun, rfl, fun _ ↦ Arrays.frame_aligned hS (by decide) rfl, trivial⟩
      (by show _ = fb m0 + BitVec.ofInt 64 0; rw [Layout.ofInt_zero, BitVec.add_zero]; exact hb.sp)
      ⟨by show _ = ll m0 + BitVec.ofInt 64 0; rw [Layout.ofInt_zero, BitVec.add_zero]
          exact congrArg UInt64.toBitVec h22', trivial⟩ trivial trivial trivial
  have h22' : st2.data.regs.getXReg .X22 = m0.regs.X3 := by
    rw [hs2.1 .X22 rfl, hk1 .X22 (by simp [cs])]; exact h22
  obtain ⟨k17, m17, r17, x17⟩ := Arrays.after_eq run_b17 ▸ b17_keeps
  have hwf2 := finWf hb2
  have hm2 := finMatch hb2 h22'
  have hl1272 : (Env.ofMachine st2.data [(ll m0, 128), (fb m0, 1728)]).load 1 1608 8 = 1#64 :=
    Layout.load_word (v := 1) h0
  refine exec_at (infix_of b17_in_code (by simp [b17]) hp) run_b17 hwf2 (pc_of hpc2 rfl) hm2
    fun st3 hm3 hpc3 ↦ ?_
  have hb3 := hb2.of_block hm2 hm3 hwf2 rfl k17
  have hk3 := Arrays.regs_eq_of hm2 hm3 _ r17
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 m17
  have hx03 : st3.data.regs.X0 = 1 := UInt64.toBitVec_inj.mp ((hm3.regs .X0 _ x17).trans hl1272)
  simp only [PcOk] at hpc3
  sym_simp at hpc3
  rw [hl1272] at hpc3
  have hpc4 := pc_of ((Arrays.pc_cond hpc3).2 (by decide)) (show k + NativeRustcVmArm.Vm.BuildLayout.b17Offset + b17.length = k + NativeRustcVmArm.Vm.BuildLayout.b18Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.BuildLayout.b17_next])
  -- `b18`: the stack's log-size and lanes
  have h22'' : st3.data.regs.getXReg .X22 = m0.regs.X3 := by rw [hk3 .X22 (by simp [cs])]; exact h22'
  obtain ⟨k18, i18, w18a, w18b, m18, x18⟩ := Arrays.after_eq run_b18 ▸ b18_facts
  have hwf3 := finWf hb3
  have hm3' := finMatch hb3 h22''
  refine exec_at (infix_of b18_in_code (by simp [b18]) hp) run_b18 hwf3 hpc4 hm3' fun st4 hm4 hpc5 ↦ ?_
  simp only [InR0, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at i18
  have hb4 : Bd m0 st4.data := Layout.Body.of_write' hb3 hS hm3' hm4 hwf3
    (fun p hp ↦ NativeRustcVm.InRange.mono hp (NativeRustcVm.NoWrap.mono hF.lr.2 (by decide)) hF.lr.2
      (Nat.le_refl _) (by unfold layoutBytes placementBytes columnCountW; omega))
    k18 i18 (by have := hF.lay_apart (o := 0) (n := 128) (by decide) (by decide); rwa [addr_add_zero] at this)
    slots_le (by decide)
  have e1280 : off (fb m0 + BitVec.ofNat 64 1608) 8 = fb m0 + BitVec.ofNat 64 1616 := addr_add_add ..
  have e1288 : off (fb m0 + BitVec.ofNat 64 1608) 16 = fb m0 + BitVec.ofNat 64 1624 := addr_add_add ..
  rw [e1280] at h8
  rw [e1288] at h16
  have hpl3 := layoutF_placements lm lb rows
  have hW4 : Ws st4.data.dmem (ll m0) ((16, (layoutF lm lb rows).stackLog.toUInt64) ::
      (24, (layoutF lm lb rows).stackLanes.toUInt64) :: wsK lm lb rows) := by
    refine Ws.cons ?_ (Ws.cons ?_ (Ws.keep hm4 hwf3 (by simp) (hd3 ▸ hW2) (by exact m18)))
    · have := Layout.Match.wordAt_write hm4 (r := 0) rfl (by omega) w18a
      rw [hpl3.2.1]
      convert this using 1
      simp only [Sym.eval]
      rw [Layout.load_word (v := _) (show NativeRustcVm.WordAt st3.data.dmem _ _ from hd3 ▸ h8)]
    · have := Layout.Match.wordAt_write hm4 (r := 0) rfl (by omega) w18b
      rw [hpl3.2.2]
      convert this using 1
      simp only [Sym.eval]
      rw [Layout.load_word (v := _) (show NativeRustcVm.WordAt st3.data.dmem _ _ from hd3 ▸ h16)]
  have hsame4 := Layout.same_of_region hm4 hwf3 (r := 0) (b := ll m0) (sz := 128) rfl i18
  have hx04 : st4.data.regs.X0 = 1 :=
    (UInt64.toBitVec_inj.mp (hm4.regs .X0 _ x18)).trans hx03
  simp only [PcOk] at hpc5
  -- the epilogue
  refine Eventually.mono (epi hp hF (hpc5.trans (hp.label (j := NativeRustcVmArm.Vm.BuildLayout.b21Offset) NativeRustcVmArm.Vm.BuildLayout.label_12_at)) hb4)
    fun s ⟨hs1, hsx, hsc, hss, hsd⟩ ↦ ⟨hs1, ?_, ?_, hsc, hss⟩
  · rw [hsx, hx04, hres]; rfl
  · intro L hL
    rw [hres] at hL
    cases hL
    rw [hsd]
    refine layoutWAt_of hrs hlm hlb hr hW4 (by rw [hpl3.2.1]; exact hsl64)
      (by rw [hpl3.2.2]; exact hsn64) fun c hc ↦ ?_
    have hc' : c < 201 := by
      obtain ⟨-, -, -, -, f6, -, -⟩ := layoutF_facts lm lb rows
      rw [f6] at hc; exact hc
    have := hpw c (by rw [hsz]; exact hc')
    simp only [off] at this ⊢
    rw [addr_add_add] at this
    refine PlacementWAt.of_same (hd3 ▸ this) fun j hj ↦ ?_
    rw [addr_add_add]
    refine hsame4 _ fun h ↦ ?_
    have e := hF.lay_toNat (o := 128 + placementBytes * c + j)
      (by unfold layoutBytes placementBytes columnCountW; omega)
    rw [inRange_iff (NativeRustcVm.NoWrap.mono hF.lr.2 (by decide)), e] at h
    omega


end

end NativeRustcVmArm.Layout.BuildLayout
