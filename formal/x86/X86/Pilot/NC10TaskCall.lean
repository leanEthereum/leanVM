module

public import X86.Pilot.NC10TaskKit

/-!
# `New_call_10`'s task head through `vec![F64::ZERO; 64 * width]` (directive 39 to 56)

The chunk of task `t` is one task (chunk size 1, `t < e ≤` the tasks' count), so the empty-chunk trap is refuted;
`from_elem` (`FromElemF64`) is called with the vector at frame offset 312 and returns `staged`'s buffer, fresh.
-/

namespace X86.Pilot.NC10TaskCall

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10Entry
  X86.Pilot.NC10TaskWalks X86.Pilot.NC10TaskKit

@[expose] public section

/-- `<F64 as SpecFromElem>::from_elem`. -/
def feL : Label :=
  "_RINvXNtNtCsaWpKMZoDXGk_5alloc3vec14spec_from_elemNtNtNtCs6oLncNRssAI_17stable_primitives5field6gf2_643F64NtB3_\
12SpecFromElem9from_elemNtNtB7_5alloc6GlobalECs5mKFik2dM8y_10stable_pcs"

/-- The frame offsets of the task's words. -/
theorem wsT_off {m : MachineData} {t : Nat} {q : Nat × BitVec 64} (hq : q ∈ wsT m t) :
    8 ≤ q.1 ∧ q.1 + 8 ≤ 248 ∨ 336 ≤ q.1 ∧ q.1 + 8 ≤ 392 := by
  have h := List.mem_map_of_mem (f := Prod.fst) hq
  rw [show (wsT m t).map Prod.fst = [336, 344, 352, 360, 368, 376, 384, 8, 48, 120, 128, 136, 144, 160, 184, 192, 200,
    208, 216, 240, 72] from rfl] at h
  generalize q.1 = o at h ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- The empty-chunk test fails: the chunk size is 1 and `t` is below the tasks' count. -/
theorem c39_false [Labels] {E : Env} {t : Nat} {x : BitVec 64} (h136 : E.load 0 136 8 = 1#64)
    (h128 : E.load 0 128 8 = x) (h12 : E.regs .r12 = BitVec.ofNat 64 t) (ht : t < x.toNat) : c39.eval E = false := by
  simp only [c39, xS, tS, SBool.eval, Sym.eval, h136, h128, h12, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    BitVec.and_self, BitVec.mul_one, beq_eq_false_iff_ne, ne_eq]
  have hx := x.isLt
  have e : (x - BitVec.ofNat 64 t).toNat = x.toNat - t := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  split
  · exact fun h => absurd h (by decide)
  · intro h
    have := congrArg BitVec.toNat h
    rw [e] at this
    simp only [BitVec.toNat_ofNat, Width.bits] at this
    omega

section
variable [AllocModel]

/-- A byte of the frame at offset `o`, outside a range of numbers. -/
theorem g_not {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 392) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (hout : a.toNat + n ≤ (G m).toNat + o ∨ (G m).toNat + o < a.toNat) : ¬InRange a n (G m + BitVec.ofNat 64 o) := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte of the frame is not the registry's. -/
theorem g_reg {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 392) :
    ¬InRange base size (G m + BitVec.ofNat 64 o) := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  have h := hpre.fR
  unfold Apart at h
  exact g_not hpre ho base_nw (by omega)

end


/-- `&tasks[t]` as `w39` computes it. -/
theorem rbx_eq (a : BitVec 64) (t : Nat) :
    BinOp.apply .add .W64 a (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 t)
      1#64) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 t) 1#64) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8)) = a + BitVec.ofNat 64 (24 * t) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

section
variable [AllocModel] [Host]

/-- **The task head through `vec!`**: `staged`'s buffer fresh, every task row and frame word kept. -/
theorem s39 {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemF64.Pre FromElemF64.Post)
    {cv : Cv} {m : MachineData} (hpre : Pre m) (hal : (rspOf m).toNat % 16 = 8) {t : Nat} (st : MachineState)
    (hT : At39 k cv m t st) : Eventually (step1 Host.exe) (fun st' => ∃ c p, At56 k cv m t c p st') st := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre
  have hk : Kept m.dmem st.data.dmem := hT.cf.kept
  have wN := hpre.wNw
  have fW := hpre.fW
  have fR := hpre.fR
  have bN := (base_nw : NoWrap base size)
  have big := hpre.big
  have wB := hpre.wBig
  unfold NoWrap at wN bN
  unfold Apart at fW fR
  have hte : t ≤ eOf m := Nat.le_of_lt hT.hi
  let E := Env.ofMachine st.data [(G m, 392), (widthP m, 8)] (fun _ => 0) (Host.addrOf (k + 56)).toBitVec
  have hwf : E.WF := by
    env_with [⟨fm.of_kept hk, fn⟩, ⟨hpre.wMap.of_kept hk, hpre.wNw⟩] [g0, g1, g2, fW, wN]
  have hm : Match E S39b st.data := by match_with using [S39b] [hT.rsp, hT.r13] [g0, g1, g2]
  have hL : ∀ o v, (o, v) ∈ wsT m t → E.load 0 o 8 = v := fun o v h =>
    (load_eq (r := 0) rfl (fm.of_kept hk) (by have := wsT_off h; omega)).trans (hT.cf.words _ h)
  have h136 : E.load 0 136 8 = 1#64 := (hL 136 _ (by simp [wsT, wsE])).trans hpre.csz
  have h12 : E.regs .r12 = BitVec.ofNat 64 t := hT.r12
  ok_split w39b_ok with b1kp b1bx b1si b1di b1sp b1ww b1rg
  walk_open hp w39b hwf hT.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hcl : c39.eval E = true := hc1.1
    rw [c39_false h136 (hL 128 (cw m 88) (by simp [wsT, wsE])) h12
      (by have := hpre.eLe; have := hT.hi; unfold tlenOf at *; omega)]
      at hcl
    exact absurd hcl (by decide)
  · have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 0 := by reg_fast [] []
    have hsp1' : (rspOf st1.data).toNat = (G m).toNat := by rw [hsp1, BitVec.add_zero]
    have hdi1 : st1.data.regs.get64 .rdi = G m + BitVec.ofNat 64 312 := by reg_fast [] []
    have hw0 := width_word hpre hte hT.frame
    have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (64 * widthOf m) := by
      rw [reg_of hm1 b1si]
      show BinOp.apply .shl .W64 (E.load 1 0 8) (BitVec.ofNat 64 6) = _
      rw [load_eq (r := 1) rfl (hpre.wMap.of_kept hk) (by decide), BitVec.add_zero, hw0,
        X86.Pilot.HashMany.shlN _ (by decide)]
      unfold widthOf
      congr 1
      omega
    have hbx1 : st1.data.regs.get64 .rbx = tv m t := by
      rw [reg_of hm1 b1bx]
      show BinOp.apply .add .W64 (E.load 0 120 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (BinOp.apply .mul .W64 (E.regs .r12) (E.load 0 136 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64
        (E.regs .r12) (E.load 0 136 8)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [h136, h12, hL 120 (cw m 72) (by simp [wsT, wsE]), rbx_eq]
      rfl
    have hcf1 : CallFrame m (G m) (wsT m t) st1.data :=
      CallFrame.walk1 hT.cf hm1 hwf b1ww (r := 0) (sz := 392) rfl
        (by simp [wordsAvoid, wsT, wsE, wsX]) (by decide)
    have gW := g1
    unfold WIN at gW
    have eW : (FromElemF64.W st1.data).toNat = (G m).toNat - (stack + 296) := by
      unfold FromElemF64.W
      rw [toNat_below (by rw [hsp1']; omega_only [gW]), hsp1']
    have eO : (FromElemF64.outOf st1.data).toNat = (G m).toNat + 312 := by
      unfold FromElemF64.outOf
      rw [show reg st1.data .rdi = _ from hdi1, toNat_add_ofNat _ _ (by omega_only [g2])]
    obtain ⟨wM, wNw⟩ := part_ok hpre.fMap hpre.fNw hk1 (b := FromElemF64.W st1.data) (n := stack + 304)
      (by rw [eW]; omega_only [gW]) (by rw [eW]; omega_only [gW, g1])
    obtain ⟨oM, oNw⟩ := part_ok hpre.fMap hpre.fNw hk1 (b := FromElemF64.outOf st1.data) (n := 24)
      (by rw [eO]; omega_only [g1]) (by rw [eO]; omega_only [g1])
    have hP : FromElemF64.Pre st1.data := by
      refine ⟨by rw [hsp1']; omega_only [gW], by rw [hsp1']; omega_only [g0, hal], wM, wNw,
        by unfold Apart; rw [eW]; omega_only [fR, gW, g1], oM, oNw, by unfold Apart; rw [eW, eO]; omega_only [gW],
        by unfold Apart; rw [eO]; omega_only [fR, g1], ?_,
        hm1.df.trans (hT.cf.df.trans hpre.df)⟩
      unfold FromElemF64.nOf
      rw [show reg st1.data .rsi = _ from hsi1, BitVec.toNat_ofNat]
      omega_only [wB]
    have wNw' := wNw
    have oNw' := oNw
    unfold NoWrap at wNw' oNw'
    refine CallFrame.step hcf1 hpc1 hfe hP (X := fun q => InRange (FromElemF64.outOf st1.data) 24 q ∨
      InRange base size q ∨ InRange (FromElemF64.W st1.data) (stack + 296) q ∨ st1.data.dmem.get? q = none)
      (fun d' hq => ⟨hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2⟩) (fun p hp j hj hx => ?_)
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
    · have ho := wsT_off hp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with h | h | h | h
      · exact g_not hpre (by omega_only [ho, hj]) oNw (by rw [eO]; omega_only [ho, hj]) h
      · exact g_reg hpre (by omega_only [ho, hj]) h
      · exact g_not hpre (by omega_only [ho, hj]) (wNw.mono (by omega_only [])) (by rw [eW]; omega_only [ho, hj, gW]) h
      · have := (fm.of_kept hk1) (p.1 + j) (by omega_only [ho, hj])
        rw [h] at this
        exact absurd this (by decide)
    obtain ⟨hlen, hge, hlt, hblk, -, -, hfr, -⟩ := hq
    have hO : FromElemF64.outOf st1.data = G m + BitVec.ofNat 64 312 := hdi1
    have hn : FromElemF64.nOf st1.data = 64 * widthOf m := by
      unfold FromElemF64.nOf
      rw [show reg st1.data .rsi = _ from hsi1, BitVec.toNat_ofNat]
      omega_only [wB]
    have hc : FromElemF64.capO st1.data st2.data = (word st2.data.dmem (G m + BitVec.ofNat 64 312)).toNat := by
      unfold FromElemF64.capO ExtKit.capW
      rw [hO]
    have hpp : FromElemF64.ptrO st1.data st2.data = word st2.data.dmem (G m + BitVec.ofNat 64 320) := by
      unfold FromElemF64.ptrO ExtKit.ptrW
      rw [hO, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hn, hc] at hge
    rw [hc] at hlt
    rw [hc, hpp] at hblk
    have none_of : ∀ q, st1.data.dmem.get? q = none → m.dmem.get? q = none := fun q h => by
      cases hq : m.dmem.get? q with
      | none => rfl
      | some x =>
        have := hk1 q (by rw [hq]; rfl)
        rw [h] at this
        exact absurd this (by decide)
    have hNc : ∀ q, ((∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat))], (G m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (G m).toNat + p.2.2) ∨ (InRange (FromElemF64.outOf st1.data) 24 q ∨ InRange base size q ∨
        InRange (FromElemF64.W st1.data) (stack + 296) q ∨ st1.data.dmem.get? q = none)) → Nc m q := by
      rintro q (h | h | h | h | h)
      · exact nc_frR hpre (by decide) h
      · exact nc_in hpre oNw (by rw [eO]; omega_only [g1]) (by rw [eO]; omega_only []) h
      · exact .inr (.inl h)
      · exact nc_in hpre (wNw.mono (by omega_only [])) (by rw [eW]; omega_only [gW]) (by rw [eW]; omega_only [gW]) h
      · exact .inr (.inr (none_of q h))
    have hft := (frR hm1 hwf b1ww (r := 0) rfl rfl).trans hfr
    refine ⟨word st2.data.dmem (G m + BitVec.ofNat 64 312), word st2.data.dmem (G m + BitVec.ofNat 64 320), hpc2,
      hT.lo, hT.hi, rsp_back hsp1 hsp2,
      by show st2.data.regs.get64 .rbx = _; rw [hcs2 .rbx rfl]; exact hbx1,
      by show st2.data.regs.get64 .r12 = _; reg_fast [hT.r12] [],
      by show st2.data.regs.get64 .r13 = _; reg_fast [hT.r13] [], ⟨hge, hlt, fun h0 => ?_⟩,
      ⟨WordsAt.append hcf2.words fun q hq => ?_, hcf2.df, hcf2.kept⟩,
      (hT.frame.trans hft).mono fun q h => h.elim id fun h => nc_xt (hNc q h),
      dones_keep hpre hte hT.done hft hNc⟩
    · obtain ⟨hp0, ⟨fnw, fnone, fmap, fap⟩, hlive⟩ := hblk fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      rw [Nat.mul_comm] at fnw fnone fmap fap hlive
      exact ⟨hp0, fnw, fmap, fap, fun i hi => none_of _ (fnone i hi), hlive⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rfl
      · rfl
      · rw [hO, BitVec.add_assoc, ← BitVec.ofNat_add] at hlen
        exact hlen.trans hsi1

end

end

end X86.Pilot.NC10TaskCall
