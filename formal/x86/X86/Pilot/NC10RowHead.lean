module

public import X86.Pilot.NC10RowCall
public import X86.Pilot.NC10RowTail

/-!
# `New_call_10`'s row: its head (`w116`)

From the rows loop's head, the row `R = 4096 t + 64 j + i` against `n_rows`: to the padding (283) or the trace row
(129), `AtH` at either (R14 the width, R15 the row, the words 256 and 264 written).
-/

namespace X86.Pilot.NC10RowHead

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowWalks X86.Pilot.NC10RowCall

@[expose] public section

/-- `CMP` of numbers below `2 ^ 64`. -/
theorem ult_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

variable [AllocModel] [XHost]

/-- A row's `Fix` at its head. -/
theorem fix116 {k : Nat} {cv : Cv} {m : MachineData} {t j : Nat} {c p : BitVec 64} {i : Nat} {st : MachineState}
    (h : At116 k cv m t j c p i st) : Fix cv m t j c p i st :=
  ⟨h.base.lo, h.base.hi, h.base.jlt, h.ilt, h.base.rsp, h.base.stg, h.base.frame, h.base.done, h.base.cur, h.stgd⟩

/-- **Past the row's head** (directive `q`, 283 or 129): R12 the rows left, R13 the row's values, R14 and RBX the
width, R15 the row, RDX `&padding`; the row's words. -/
structure AtH (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i q : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + q)
  fix : Fix cv m t j c p i st
  r12 : reg st.data .r12 = BitVec.ofNat 64 (sl m t j - i)
  r13 : reg st.data .r13 = vP m p i
  r14 : reg st.data .r14 = BitVec.ofNat 64 (widthOf m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (rowOf t j i)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (widthOf m)
  rdx : reg st.data .rdx = cw m 64
  cf : CallFrame m (G m) (wsW m t c p j i) st.data

/-- The head's environment: the frame, `n_rows`. -/
abbrev E116 (d m : MachineData) : Env := Env.ofMachine d [(G m, 392), (cw m 8, 8)] (fun _ => 0) 0

/-- **The row's head** (116) to the padding or the trace row. -/
theorem s116 {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m)
    {t j : Nat} {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At116 k cv m t j c p i st) :
    Eventually (stepX) (fun st' => (AtH k cv m t j c p i 283 st' ∧ nRows m ≤ rowOf t j i) ∨
      (AtH k cv m t j c p i 129 st' ∧ rowOf t j i < nRows m)) st := by
  have hF := fix116 h
  have hB := h.base
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨sl1, sl2, sl3⟩ := sl_le hF.jlt
  have hil := h.ilt
  have hw0 := hb.wPos
  have wb := hpre.wBig
  have hk := h.cf.kept
  have heo : t + 1 ≤ eOf m := hB.hi
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have fn := (frame_ok hpre).2
  have hnR := hr.nR
  have a01 := g_apart hpre hnR.win
  have hwf : (E116 st.data m).WF := by env_with [⟨fm, fn⟩, ⟨hnR.map.of_kept hk, hnR.nw⟩] [g2, a01]
  have hw := h.cf.words
  have hL : ∀ o, o + 8 ≤ 392 →
      (Sym.load 0 o 8).eval (E116 st.data m) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl fm ho
  have hm : Match (E116 st.data m) S116 st.data := by
    match_with using [S116] [hB.rsp] [g2]
    · show (Sym.load 0 240 8).eval (E116 st.data m) = _
      rw [hL 240 (by decide), hw (240, cw m 8) (by simp [wsJ, wsS, wsT, wsE])]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 1) rfl]
  have l1 : (E116 st.data m).load 1 0 8 = BitVec.ofNat 64 (nRows m) := by
    rw [load_eq (r := 1) rfl (hnR.map.of_kept hk) (by decide), hnR.word hpre heo hB.frame (by decide),
      BitVec.add_zero]
    show _ = BitVec.ofNat 64 (word m.dmem (cw m 8)).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l248 : (E116 st.data m).load 0 248 8 = BitVec.ofNat 64 (4096 * t + 64 * j) :=
    (hL 248 (by decide)).trans (hw (248, BitVec.ofNat 64 (4096 * t + 64 * j)) (by simp [wsR]))
  have hRl : 4096 * t + 64 * j + i < 2 ^ 63 := by
    have := hr.chunk t ⟨hB.lo, hB.hi⟩
    have := hpre.big
    omega
  have hr9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 i := h.r9
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (64 * widthOf m - widthOf m * i) := h.rcx
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (widthOf m) := h.rbx
  have hwi : widthOf m * (i + 1) ≤ widthOf m * 64 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at hwi
  have nR : nRows m < 2 ^ 64 := BitVec.isLt _
  ok_split w116_ok with a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 b5 b6 b7 b8
  walk_open hp w116 hwf h.pc hm [hrcx, hr9, l1, l248] [hwi, wb, hil, sl3, nR, sl1, hRl, hw0] as st1 hm1 hc1 hpc1
  all_goals
    have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 384) := by
      frame_only [hm1.sameOutside_within hwf b7] [g2]
    have hF1 := hF.slots hpre hb (k0 := 0) (n := 0) (by omega) (hf.mono fun x hx => .inl hx) (hm1.kept hwf)
      (by reg_fast [] [])
    have h1 := CallFrame.walk1 h.cf hm1 hwf b7 (r := 0) rfl rfl rfl
    have hcf : CallFrame m (G m) (wsW m t c p j i) st1.data := ⟨WordsAt.append h1.words fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · show word st1.data.dmem (G m + BitVec.ofNat 64 256) = _
        rw [hm1.word hwf (r := 0) (sz := 392) (by rw [b8]; rfl) rfl (by decide), b5]
        exact hrcx
      · show word st1.data.dmem (G m + BitVec.ofNat 64 264) = _
        rw [hm1.word hwf (r := 0) (sz := 392) (by rw [b8]; rfl) rfl (by decide), b6]
        exact hr9, h1.df, h1.kept⟩
    have h14 : reg st1.data .r14 = BitVec.ofNat 64 (widthOf m) := by
      show st1.data.regs.get64 .r14 = _
      rw [reg_of hm1 b3]
      have hcn : (SBool.cmp .ult .W64 (.reg .rcx) (.reg .rbx)).eval (E116 st.data m) = false := by
        show CmpOp.apply .ult .W64 (st.data.regs.get64 .rcx) (st.data.regs.get64 .rbx) = false
        rw [hrcx, hrbx, ult_nat (by omega) (by omega)]
        exact decide_eq_false (by omega)
      show (if (SBool.cmp .ult .W64 (.reg .rcx) (.reg .rbx)).eval (E116 st.data m) = true then
        st.data.regs.get64 .rcx else st.data.regs.get64 .rbx) = _
      rw [hcn]
      exact hrbx
    have h15 : reg st1.data .r15 = BitVec.ofNat 64 (rowOf t j i) := by
      show st1.data.regs.get64 .r15 = _
      rw [reg_of hm1 b4]
      show BinOp.apply .add .W64 ((E116 st.data m).load 0 248 8) (st.data.regs.get64 .r9) = _
      rw [l248, hr9, addN]
  · -- the padding
    have hR : nRows m ≤ 4096 * t + 64 * j + i := by leaf_only hc1 [hrcx, hr9, l1, l248] [hwi, wb, hil, sl3, nR, sl1,
        hRl, hw0]
    exact .done _ (.inl ⟨⟨hpc1, hF1, (kreg hm1 b0 (by simp)).trans h.r12, (kreg hm1 b0 (by simp)).trans h.r13, h14,
      h15, (kreg hm1 b0 (by simp)).trans h.rbx, (kreg hm1 b0 (by simp)).trans h.rdx, hcf⟩, hR⟩)
  · -- the trace row
    have hR : 4096 * t + 64 * j + i < nRows m := by leaf_only hc1 [hrcx, hr9, l1, l248] [hwi, wb, hil, sl3, nR, sl1,
        hRl, hw0]
    exact .done _ (.inr ⟨⟨hpc1, hF1, (kreg hm1 b0 (by simp)).trans h.r12, (kreg hm1 b0 (by simp)).trans h.r13, h14,
      h15, (kreg hm1 b0 (by simp)).trans h.rbx, (kreg hm1 b0 (by simp)).trans h.rdx, hcf⟩, hR⟩)

end

end X86.Pilot.NC10RowHead
