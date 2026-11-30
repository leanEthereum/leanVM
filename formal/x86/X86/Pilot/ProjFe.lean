module

public import X86.Pilot.ProjKeep
public import X86.Pilot.FromElemF128Defs
public import X86.Pilot.NC35Body
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: the rows

`w88` calls `from_elem(&rows, n_sequences row)` (the rows' `Vec` at `B + 56`): a buffer apart from the parts, its first
`n_sequences row` values zero (`A92`, `step88`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Code.F.Project X86.Pilot.ProjWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)

@[expose] public section

/-- `from_elem`'s label. -/
def feL : Label := X86.Code.F.From_elem_2.sym

/-- With the rows' `Vec`. -/
def ws5 (m : MachineData) (c q : BitVec 64) : List (Nat × BitVec 64) :=
  (56, c) :: (64, q) :: (72, BitVec.ofNat 64 (nSeq m * row m)) :: ws4 m

theorem ws5_le {m : MachineData} {c q : BitVec 64} : ∀ w ∈ ws5 m c q, 8 ≤ w.1 ∧ w.1 + 8 ≤ 168 := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · simp
  rcases List.mem_cons.mp hw with rfl | hw
  · simp
  rcases List.mem_cons.mp hw with rfl | hw
  · simp
  exact ws4_le w hw

section
variable [AllocModel]

/-- **The rows' buffer** `q` of capacity `c` in `d`: room for `n_sequences row` values, fresh since the entry and live
(nonzero capacity), apart from the parts' bytes. -/
structure RowsB (m : MachineData) (p c q : BitVec 64) (d : DataMem) : Prop where
  cap : nSeq m * row m ≤ c.toNat
  c63 : c.toNat * 16 < 2 ^ 63
  blk : c ≠ 0 → q ≠ 0 ∧ Fresh m.dmem d q (c.toNat * 16) ∧ live d q = some (c.toNat * 16)
  npb : c ≠ 0 → ∀ a, PB m d p a → ¬InRange q (c.toNat * 16) a

variable [XHost]

/-- **After `from_elem`** (92): the parts, the rows zero. -/
structure A92 (D k : Nat) (X : PIx) (m : MachineData) (p c q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 92)
  fx : Fx D X m (ws5 m c q) st.data
  parts : Parts X m st.data.dmem p
  rows : RowsB m p c q st.data.dmem
  zero : ∀ t < nSeq m * row m, word st.data.dmem (q + BitVec.ofNat 64 (16 * t)) = 0 ∧
    word st.data.dmem (q + BitVec.ofNat 64 (16 * t + 8)) = 0
  rbp : st.data.regs.get64 .rbp = rowW m
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (24 * tot m)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (tot m)
  r15 : st.data.regs.get64 .r15 = p

omit [AllocModel] [XHost] in
theorem rowW_eq (m : MachineData) : rowW m = BitVec.ofNat 64 (row m) := by
  unfold row
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **`from_elem`.** -/
theorem step88 {D k : Nat} {X : PIx} (hp : Placed code k)
    (hfe : Spec (Labels.label feL) FromElemF128.Pre NC35Body.FeLv) {m : MachineData} (h : Pre D X m)
    {p : BitVec 64} {st : MachineState} (hA : A88 D k X m p st) :
    Eventually stepX (fun st' => ∃ c q, A92 D k X m p c q st') st := by
  have hN := nums h
  obtain ⟨b0m, b0n, b0g, -, -⟩ := reg0 h
  have hk := hA.fx.cf.kept
  have zR := hN.zR
  have z456 := hN.z456
  have bN := hN.bN
  have kN := hN.kN
  have r8 := hN.r8
  have hw := h.wNw
  unfold NoWrap at hw
  let E := Env.ofMachine st.data [(B m, 168)] (fun _ => 0) (Host.addrOf (k + 92)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := hA.fx.rsp
  have hm : Match E S88 st.data := by match_with using [S88] [hrsp] []
  ok_split w88_ok with c_k c_si c_di c_sp c_13 c_ret c_ww c_rg
  walk_open hp w88 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hww : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm1.sameOutside_range hwf c_ww (r := 0) (sz := 168) (lo := 0) (hi := 8) rfl (b0n.mono (by decide))
      (by decide)
  obtain ⟨hf1, hl1⟩ := fx_walk h (by decide) hA.fx.f hA.fx.lv hww
  have hlv1 : ∀ a, live st1.data.dmem a = live st.data.dmem a := live_eq hww fun i hi hx =>
    notK h hi (inK0 h (by decide) hx)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have cf1 : CallFrame m (B m) (ws4 m) st1.data :=
    X86.Cfg.CallFrame.walk1 hA.fx.cf hm1 hwf c_ww (r := 0) (sz := 168) rfl rfl rfl
  have hsp1 : rspOf st1.data = B m := (reg_of hm1 c_sp).trans (ptr0 rfl)
  have rC := h.rowC
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 (nSeq m * row m) := by
    refine (reg_of hm1 c_si).trans ?_
    show BinOp.apply .mul .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .rbp) = _
    rw [hA.r13, hA.rbp, rowW_eq]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_mul]
  have eo : FromElemF128.outOf st1.data = B m + BitVec.ofNat 64 56 := (reg_of hm1 c_di).trans (eval_ptr rfl 56)
  have hn : FromElemF128.nOf st1.data = nSeq m * row m := by
    unfold FromElemF128.nOf
    rw [hsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_only [rC])
  have eW : (FromElemF128.W st1.data).toNat = (rspOf m).toNat - 160 - (stack + 296) := by
    unfold FromElemF128.W
    rw [toNat_below (by rw [hsp1, bN]; omega), hsp1, bN]
  have e56 : (B m + BitVec.ofNat 64 56).toNat = (B m).toNat + 56 := frame_nat b0n (by decide)
  have wg := h.wG
  have bg := base_nw (self := ‹AllocModel›)
  unfold Apart at wg
  unfold NoWrap at bg
  have hP : FromElemF128.Pre st1.data := by
    refine ⟨by rw [hsp1, bN]; omega, by rw [hsp1, bN]; have := h.al; omega,
      (mapped_sub h.wMap h.wNw (b := FromElemF128.W st1.data) (n' := stack + 304) (by rw [eW]; omega)
        (by rw [eW]; omega)).of_kept hkm,
      by unfold NoWrap; rw [eW]; omega, by unfold Apart; rw [eW]; omega,
      by rw [eo]; exact (b0m.shift (o := 56) (n' := 24) (by decide)).of_kept hkm,
      by rw [eo]; unfold NoWrap; rw [e56]; unfold NoWrap at b0n; omega,
      by rw [eo]; unfold Apart; rw [e56, eW]; omega,
      by rw [eo]; unfold Apart; rw [e56]; have := b0g; unfold Apart at this; omega,
      by rw [hn]; omega_only [rC], hm1.df.trans (hA.fx.cf.df.trans h.df)⟩
  let Xf : BitVec 64 → Prop := fun a => InRange (FromElemF128.outOf st1.data) 24 a ∨ InRange base size a ∨
    InRange (FromElemF128.W st1.data) (stack + 296) a ∨ st1.data.dmem.get? a = none
  /- A byte of the stack or of the frame below the return address: the stack's. -/
  have xK : ∀ a, InRange (FromElemF128.outOf st1.data) 24 a ∨
      InRange (FromElemF128.W st1.data) (stack + 296) a → InRange (K D X m) (Z D X) a := fun a ha => by
    refine (inRange_iff (x := K D X m) (n := Z D X) (by omega)).mpr ?_
    rcases ha with ha | ha
    · rw [eo] at ha
      have := inN (by unfold NoWrap at b0n; omega) ha
      omega
    · have := inN (by rw [eW]; omega) ha
      omega
  have hX : ∀ w ∈ ws4 m, ∀ j < 8, ¬Xf (B m + BitVec.ofNat 64 w.1 + BitVec.ofNat 64 j) := by
    intro w hw' j hj hx
    have ho := ws4_le w hw'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have hb : (B m + BitVec.ofNat 64 (w.1 + j)).toNat = (B m).toNat + (w.1 + j) := frame_nat b0n (by omega)
    rcases hx with hx | hx | hx | hx
    · rw [eo] at hx
      have := inN (by unfold NoWrap at b0n; omega) hx
      rw [hb] at this
      have : w.1 ∈ [8, 16, 24, 32, 40, 48, 112, 120, 128, 136, 144, 152, 160] := by
        simp only [ws4, ws3, ws2, ws1, ws0, wsS, List.mem_cons, List.mem_append, List.mem_nil_iff,
          or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;> simp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at this
      omega
    · exact nboth b0g b0n base_nw ((inRange_iff b0n).mpr (by rw [hb]; omega)) hx
    · have := inN (by rw [eW]; omega) hx
      rw [hb, eW] at this
      omega
    · have := b0m.of_kept hkm (w.1 + j) (by omega)
      rw [hx] at this
      exact absurd this (by decide)
  refine CallFrame.step cf1 hpc1 hfe hP (X := Xf) (fun d' hq => ⟨hq.1.2.2.2.2.2.2.1, hq.1.2.2.2.2.2.2.2⟩) hX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ⟨word st2.data.dmem (B m + BitVec.ofNat 64 56),
      word st2.data.dmem (B m + BitVec.ofNat 64 64), ?_⟩
  obtain ⟨⟨h16, hcl, hc63, hnz, hz, -, hfr, hsv⟩, hlvL⟩ := hq
  have ecap : FromElemF128.capO st1.data st2.data = (word st2.data.dmem (B m + BitVec.ofNat 64 56)).toNat := by
    show (word st2.data.dmem (FromElemF128.outOf st1.data)).toNat = _
    rw [eo]
  have eptr : FromElemF128.ptrO st1.data st2.data = word st2.data.dmem (B m + BitVec.ofNat 64 64) := by
    show word st2.data.dmem (FromElemF128.outOf st1.data + BitVec.ofNat 64 8) = _
    rw [eo, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hn] at hcl hz hlvL
  rw [ecap] at hcl hc63 hnz
  rw [eptr] at hnz hz hlvL
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have noneM : ∀ a, st1.data.dmem.get? a = none → m.dmem.get? a = none := fun a h0 => by
    rcases e : m.dmem.get? a with _ | v
    · rfl
    · have := hkm a (by rw [e]; rfl)
      rw [h0] at this
      exact absurd this (by decide)
  /- The parts' bytes: data memory before the call, so outside what it writes. -/
  have pbS : ∀ a, PB m st.data.dmem p a → (st1.data.dmem.get? a).isSome ∧ m.dmem.get? a = none ∧
      ¬InRange base size a := fun a ha => by
    obtain ⟨s1, s2, s3⟩ := pb_facts hA.parts ha
    exact ⟨hk1 a s1, s2, s3⟩
  have pbK : ∀ a, PB m st.data.dmem p a → st2.data.dmem.get? a = st.data.dmem.get? a := fun a ha => by
    obtain ⟨s1, s2, s3⟩ := pbS a ha
    rw [hfr a fun hx => ?_]
    · refine hww a fun hx => ?_
      rw [BitVec.add_zero] at hx
      have := mapped_in b0m (InRange.mono hx (by decide))
      rw [s2] at this
      exact absurd this (by decide)
    · rcases hx with hx | hx | hx | hx
      · have := mapped_in h.wMap (InRange.mono (xK a (.inl hx)) (by omega))
        rw [s2] at this
        exact absurd this (by decide)
      · exact s3 hx
      · have := mapped_in h.wMap (InRange.mono (xK a (.inr hx)) (by omega))
        rw [s2] at this
        exact absurd this (by decide)
      · rw [hx] at s1
        exact absurd s1 (by decide)
  have pbL : ∀ a, PB m st.data.dmem p a → live st2.data.dmem a = live st.data.dmem a := fun a ha => by
    obtain ⟨s1, -, -⟩ := pbS a ha
    rw [hlvL a (fun hn0 he => ?_) s1, hlv1]
    have hc0 : (word st2.data.dmem (B m + BitVec.ofNat 64 56)).toNat ≠ 0 := fun e => hn0 (by omega)
    obtain ⟨-, hF, -⟩ := hnz hc0
    have := hF.2.1 0 (by omega)
    rw [BitVec.add_zero, ← he] at this
    rw [this] at s1
    exact absurd s1 (by decide)
  have hparts := hA.parts.keep pbK pbL
  obtain ⟨kc, kp⟩ := keep_words hA.parts pbK
  refine ⟨hpc2, ⟨by rw [hsp2, hsp1], ⟨fun w hw' => ?_, hcf2.df, hcf2.kept⟩, (hf1.trans hfr).mono fun a ha => ?_,
      fun a ha => ?_⟩, hparts, ⟨hcl, hc63, fun hc0 => ?_, fun hc0 a ha hq => ?_⟩, hz,
    (hcs2 .rbp rfl).trans ((reg_all hm1 c_k (by simp)).trans hA.rbp),
    (hcs2 .r12 rfl).trans ((reg_all hm1 c_k (by simp)).trans hA.r12),
    (hcs2 .r14 rfl).trans ((reg_all hm1 c_k (by simp)).trans hA.r14),
    (hcs2 .r15 rfl).trans ((reg_all hm1 c_k (by simp)).trans hA.r15)⟩
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · rfl
    rcases List.mem_cons.mp hw' with rfl | hw'
    · rfl
    rcases List.mem_cons.mp hw' with rfl | hw'
    · show word st2.data.dmem (B m + BitVec.ofNat 64 72) = _
      rw [← hsi, ← h16, eo, BitVec.add_assoc, ← BitVec.ofNat_add]
    · exact hcf2.words w hw'
  · rcases ha with ha | ha | ha | ha | ha
    · exact ha
    · exact .inl (xK a (.inl ha))
    · exact .inr (.inl ha)
    · exact .inl (xK a (.inr ha))
    · exact .inr (.inr (noneM a ha))
  · have hs1 : (st1.data.dmem.get? a).isSome := hkm a ha
    rw [hlvL a (fun hn0 he => ?_) hs1, hlv1, hA.fx.lv a ha]
    have hc0 : (word st2.data.dmem (B m + BitVec.ofNat 64 56)).toNat ≠ 0 := fun e => hn0 (by omega)
    obtain ⟨-, hF, -⟩ := hnz hc0
    have := hF.2.1 0 (by omega)
    rw [BitVec.add_zero, ← he] at this
    rw [this] at hs1
    exact absurd hs1 (by decide)
  · obtain ⟨h0, hF, hl⟩ := hnz fun e => hc0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    exact ⟨h0, ⟨hF.1, fun i hi => noneM _ (hF.2.1 i hi), hF.2.2.1, hF.2.2.2⟩, hl⟩
  · rw [pb_eq kc kp] at ha
    obtain ⟨-, hF, -⟩ := hnz fun e => hc0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have h1 := fresh_none hF hq
    have := (pbS a ha).1
    rw [h1] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.Proj
