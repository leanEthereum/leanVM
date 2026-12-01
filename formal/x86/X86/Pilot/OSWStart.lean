module

public import X86.Pilot.OSWEqPre
public import X86.Pilot.Amb
public meta import X86.Code.F.Open_slot_weights_a7fa06b0
public meta import X86.Sym

/-!
# `slot_weights`: the entry to `eq_table`'s return

`entry`: walk `w0` (the pushes, `count` at 8, the point's bounds check) to `eq_table(&point[pack_vars..])` into the
frame's slot at 72 (`eq_table`'s single-thread ambient state from the entry's, the FS base kept), then `A21`: the table
a fresh live block holding `eqV`, the frame kept.
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.OSWWalks X86.Code.F.Open_slot_weights_a7fa06b0

@[expose] public section

section
variable [AllocModel]

/-- A walk's writes in the frame's first 144 bytes lie in the stack below the return address. -/
theorem fr0 {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (fun q => ∃ p ∈ lim, (B m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B m).toNat + p.2.2))
    (hl : lim.all (fun q => decide (0 ≤ q.2.1) && decide (q.2.2 ≤ 144)) = true) :
    SameOutside d d' (InRange (W (fr D) m) (stack + fr D)) := by
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  refine hf.mono fun q hq => ?_
  have := inLim hl hq
  rw [inRange_iff (by omega_only [hW, hsp, hr8])]
  omega_only [this, hW, hB, hsp, fr_eq D]

/-- A frame word at offset `o ≥ 96` is outside `eq_table`'s frame. -/
theorem notX {D : Nat} {m d : MachineData} (hs : Stk (fr D) m) (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = B m) (hdi : reg d .rdi = B m + BitVec.ofNat 64 72) (hn : EqTableSerial.nOf d ≤ 58) {o j : Nat}
    (ho : 8 ≤ o ∧ o + 8 ≤ 72 ∨ 96 ≤ o ∧ o + 8 ≤ 152) (hj : j < 8) :
    ¬(InRange (EqTableSerial.outOf d) 24 (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      EqTab.Fr D d (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have hz : EqTab.Z D (EqTableSerial.nOf d) = 112 * (EqTableSerial.nOf d / 10) + stack + D + 176 := rfl
  have e := fr_eq D
  have ho' : o + 8 ≤ 152 := by omega
  have hq : (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (B m).toNat + o + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have hO : (EqTableSerial.outOf d).toNat = (B m).toNat + 72 := by
    show (reg d .rdi).toNat = _
    rw [hdi, toNat_add_ofNat _ _ (by omega)]
  have hK : (EqTab.K D d).toNat = (B m).toNat - EqTab.Z D (EqTableSerial.nOf d) := by
    unfold EqTab.K
    rw [hsp]
    exact toNat_below (by omega)
  have gw := hs.wG
  unfold Apart at gw
  have hBm := (win_part hs hk (b := B m) (n := 152) (by omega) (by omega)).1
  rintro (h | h | h | h)
  · rw [inRange_iff (by omega), hO, hq] at h
    omega
  · rw [inRange_iff (by omega), hK, hq] at h
    omega
  · have hb := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hb
    rw [inRange_iff hb, hq] at h
    omega
  · have := hBm (o + j) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, h] at this
    exact absurd this (by decide)

end

section
variable [XHostV] [AllocModel]

/-- **Back from `eq_table`** (directive 21): the frame and its words, the table `blk` a fresh live block holding
`eqV`, every byte outside the stack, the registry and what was not data memory kept. -/
structure A21 (k D : Nat) (m : MachineData) (blk : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 21)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  lw : WordsAt st.data.dmem (B m) [(8, reg m .r9), (72, BitVec.ofNat 64 (2 ^ nE m)), (80, blk),
    (88, BitVec.ofNat 64 (2 ^ nE m))]
  r13 : st.data.regs.get64 .r13 = outOf m
  rbp : st.data.regs.get64 .rbp = clOf m
  r14 : st.data.regs.get64 .r14 = reg m .rdx
  r15 : st.data.regs.get64 .r15 = reg m .r8
  nz : blk ≠ 0
  al : blk.toNat % 16 = 0
  fresh : Fresh m.dmem st.data.dmem blk (16 * 2 ^ nE m)
  lv : live st.data.dmem blk = some (16 * 2 ^ nE m)
  lvo : ∀ q, q ≠ blk → (m.dmem.get? q).isSome → live st.data.dmem q = live m.dmem q
  tbl : TblAt st.data.dmem blk (eqV m) (2 ^ nE m)
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (W (fr D) m) (stack + fr D) q ∨ InRange base size q ∨
    m.dmem.get? q = none)

/-- **The entry**: walk `w0` to `eq_table`, its contract, `A21`. -/
theorem entry {k D : Nat} (hp : Placed code k) (hx : ExtFs)
    (heq : Spec (Labels.label eqL) (fun m => EqTab.Pre D m ∧ Amb (EqTab.Z D (EqTableSerial.nOf m)) m) (EqTab.Post D))
    {m : MachineData} (hpre : Pre D m) (hamb : Amb (stack + fr D) m) :
    Eventually stepX (fun st => ∃ blk, A21 k D m blk st) ⟨m, Host.addrOf k⟩ := by
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm : Mapped m.dmem (B m) 152 ∧ NoWrap (B m) 152 := win_part hs (Kept.refl _)
    (by omega_only [hW, hB, hsp, fr_eq D]) (by omega_only [hB, hsp, fr_eq D])
  have cW := hpre.cW
  have cN := hpre.cN
  unfold Apart at cW
  unfold NoWrap at cN
  have e := fr_eq D
  let E := Env.ofMachine m [(B m, 152), (clOf m, 24)] (fun _ => 0) (Host.addrOf (k + 21)).toBitVec
  have hwf : E.WF := by
    env_with [hBm, ⟨hpre.cM.mono (by omega), hpre.cN.mono (by omega)⟩] [hB, hW, cW, cN, hsp, hr8, e]
  have hrsp : rspOf m = B m + BitVec.ofNat 64 144 := (r_add 144 m).symm
  have hm : Match E T0 m := by
    match_with using [T0] [hrsp] []
    show m.regs.get64 .rcx = (Sym.ptr 1 0).eval E
    exact (ptr0 rfl).symm
  have hl16 : E.load 1 16 8 = BitVec.ofNat 64 (ptL m) := by
    rw [load_eq (r := 1) rfl (hpre.cM.mono (by omega)) (by decide)]
    exact ofN _
  have hrsi : m.regs.get64 .rsi = BitVec.ofNat 64 (nLog m) := ofN _
  have hn4 := hpre.n4
  have hnP := hpre.nP
  have hpv : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) (m.regs.get64 .rsi) =
      BitVec.ofNat 64 (nLog m - 4) := by rw [pv_eval hn4]; rfl
  have hlt : ptL m < 2 ^ 64 := BitVec.isLt _
  have hlt' : nLog m < 2 ^ 64 := BitVec.isLt _
  ok_split w0_call with hdi hsp1 hbp h13 h14 h15 hkp hdx hsi hsy hww hrg
  walk_open_fs hx hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1 hfs1
  · exfalso
    have hc := hc1.1
    change CmpOp.apply .ult .W64 (E.load 1 16 8)
      (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) (m.regs.get64 .rsi)) = true at hc
    rw [hl16, hpv, ult_nat hlt (by omega)] at hc
    simp only [decide_eq_true_eq] at hc
    omega
  · have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (W (fr D) m) (stack + fr D)) :=
      fr0 hs (frR hm1 hwf hww (r := 0) rfl (by decide)) (by decide)
    have hfW : SameOutside m.dmem st1.data.dmem (Win D m) := hf1.mono fun q h => by
      unfold Win
      rw [inRange_iff (hs.wNw.mono (by omega_only []))] at h
      rw [inRange_iff hs.wNw]
      omega_only [h]
    have hsp1' : rspOf st1.data = B m := (reg_of hm1 hsp1).trans (ptr0 rfl)
    have hdi1 : reg st1.data .rdi = B m + BitVec.ofNat 64 72 := (reg_of hm1 hdi).trans (eval_ptr rfl 72)
    have hl8 : E.load 1 8 8 = ptP m := load_eq (r := 1) rfl (hpre.cM.mono (by omega)) (by decide)
    have hsi1 : reg st1.data .rsi = rE m := by
      refine (reg_of hm1 hsi).trans ?_
      show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .shl .W64
        (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) (m.regs.get64 .rsi)) (BitVec.ofNat 64 4)) = _
      rw [hl8, hpv, shl4]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 (nE m) := by
      refine (reg_of hm1 hdx).trans ?_
      show BinOp.apply .sub .W64 (E.load 1 16 8)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) (m.regs.get64 .rsi)) = _
      rw [hl16, hpv, subN hnP]
      rfl
    have hWA := words_walk hm1 hwf (r := 0) (sz' := 152) (by rw [hrg]; rfl) rfl hsy
    have hw : ∀ o (v : Sym), (o, v) ∈ [(8, Sym.reg .r9), (96, .reg .rbx), (104, .reg .r12), (112, .reg .r13),
        (120, .reg .r14), (128, .reg .r15), (136, .reg .rbp), (144, .load 0 144 8)] →
        word st1.data.dmem (B m + BitVec.ofNat 64 o) = v.eval E :=
      fun o v h => hWA (o, v.eval E) (List.mem_map.mpr ⟨_, h, rfl⟩)
    have hret : (Sym.load 0 144 8).eval E = word m.dmem (rspOf m) := by
      show E.load 0 144 8 = _
      rw [load_eq (r := 0) rfl hBm.1 (by decide), ← hrsp]
    have hcf : CallFrame m (B m) (ws m) st1.data := by
      refine ⟨fun p hp => ?_, hm1.df, hk1⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hw 96 (.reg .rbx) (by simp)
      · exact hw 104 (.reg .r12) (by simp)
      · exact hw 112 (.reg .r13) (by simp)
      · exact hw 120 (.reg .r14) (by simp)
      · exact hw 128 (.reg .r15) (by simp)
      · exact hw 136 (.reg .rbp) (by simp)
      · exact (hw 144 (.load 0 144 8) (by simp)).trans hret
    have hdf1 : st1.data.df = false := hm1.df.trans hs.df
    have hP := eqPre hpre hk1 hfW hsp1' hdi1 hsi1 hdx1 hdf1
    have hambE : Amb (EqTab.Z D (EqTableSerial.nOf st1.data)) st1.data := by
      have hn : EqTableSerial.nOf st1.data = nE m := by
        unfold EqTableSerial.nOf
        rw [hdx1, BitVec.toNat_ofNat]
        have := hpre.n58
        omega
      obtain ⟨z1, z2, z3, -⟩ := eq_nums hpre
      have gw := hs.wG
      unfold Apart at gw
      have hbn := base_nw (self := ‹AllocModel›)
      unfold NoWrap at hbn
      have hw0 := hs.wNw
      unfold NoWrap at hw0
      have hlv1 : ∀ q, live st1.data.dmem q = live m.dmem q := live_eq hf1 fun i hi h => by
        rw [inRange_iff (hs.wNw.mono (by omega_only [])), toNat_add_ofNat _ _ (by omega_only [hi, hbn])] at h
        omega_only [h, gw, hi]
      have hB1 : (End.stackWin (EqTab.Z D (EqTableSerial.nOf st1.data)) st1.data).toNat =
          (B m).toNat - EqTab.Z D (nE m) := by
        rw [hn]
        unfold End.stackWin
        rw [hsp1', toNat_below z1]
      have hWm : (End.stackWin (stack + fr D) m).toNat = (W (fr D) m).toNat := rfl
      refine hamb.frame hfs1 hf1 (fun q h => .inl (inRange_mono h (by omega_only []))) (fun q n hq => .inl ?_)
        (by omega_only [hWm, hw0]) (by omega_only [hWm, hB1, z2])
        (by rw [hn] at hB1 ⊢; omega_only [hWm, hB1, z1, z2, z3, hW, hsp])
      rw [← hlv1 q]
      exact hq
    refine CallFrame.step hcf hpc1 heq ⟨hP, hambE⟩ (fun _ hq => ⟨hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2⟩)
      (fun p hp j hj => ?_) fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
    · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      have hn := hP.n58
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact notX hs hk1 hsp1' hdi1 hn (.inr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩) hj
    · have hn : EqTableSerial.nOf st1.data = nE m := by
        unfold EqTableSerial.nOf
        rw [hdx1, BitVec.toNat_ofNat]
        have := hpre.n58
        omega
      have hO : EqTableSerial.outOf st1.data = B m + BitVec.ofNat 64 72 := hdi1
      have e80 : B m + BitVec.ofNat 64 72 + BitVec.ofNat 64 8 = B m + BitVec.ofNat 64 80 := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have e88 : B m + BitVec.ofNat 64 72 + BitVec.ofNat 64 16 = B m + BitVec.ofNat 64 88 := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hlen : EqTableSerial.lenOf st1.data = 2 ^ nE m := by rw [EqTableSerial.lenOf, hn]
      have hblk : EqTableSerial.blk st1.data st2.data = word st2.data.dmem (B m + BitVec.ofNat 64 80) := by
        rw [EqTableSerial.blk, hO, e80]
      have hsz : EqTableSerial.szOf st1.data = 16 * 2 ^ nE m := by rw [EqTableSerial.szOf, hlen]
      obtain ⟨hcap, hln, hnz, hal, hfr, hlv, hlvo, htbl, hso, -⟩ := hq2
      rw [hblk] at hnz hal hfr hlv hlvo htbl
      rw [hsz] at hfr hlv
      rw [hlen] at htbl
      rw [hO, hlen] at hcap
      rw [hO, e88, hlen] at hln
      have gw := hs.wG
      unfold Apart at gw
      have hbn := base_nw (self := ‹AllocModel›)
      unfold NoWrap at hbn
      have hlv1 : ∀ q, live st1.data.dmem q = live m.dmem q := live_eq hf1 fun i hi h => by
        rw [inRange_iff (hs.wNw.mono (by omega_only [])), toNat_add_ofNat _ _ (by omega_only [hi, hbn])] at h
        omega_only [h, gw, hi]
      have hrv : ∀ i < nE m, EqTableSerial.rV st1.data i = rV m i := fun i hi => by
        have hr : EqTableSerial.rP st1.data = rE m := hsi1
        have e8 : rE m + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8 = rE m + BitVec.ofNat 64 (16 * i + 8) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        unfold EqTableSerial.rV rV
        rw [hr, e8, keep_win hs hfW hpre.rN hpre.rW (by omega), keep_win hs hfW hpre.rN hpre.rW (by omega)]
      refine .done _ ⟨word st2.data.dmem (B m + BitVec.ofNat 64 80), hpc2, by rw [hsp2, hsp1'], hcf2,
        fun p hp => ?_, ?_, ?_, ?_, ?_, hnz, hal, ⟨hfr.1, fun i hi => ?_, hfr.2.2.1, hfr.2.2.2⟩, hlv,
        fun q hq hs' => (hlvo q hq (hk1 q hs')).trans (hlv1 q), ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · refine (hso.word fun j hj => notX hs hk1 hsp1' hdi1 hP.n58 (o := 8)
            (.inl ⟨Nat.le_refl _, by decide⟩) hj).trans ?_
          exact hw 8 (.reg .r9) (by simp)
        · exact hcap
        · rfl
        · exact hln
      · exact (hcs2 .r13 rfl).trans (reg_of hm1 h13)
      · exact (hcs2 .rbp rfl).trans (reg_of hm1 hbp)
      · exact (hcs2 .r14 rfl).trans (reg_of hm1 h14)
      · exact (hcs2 .r15 rfl).trans (reg_of hm1 h15)
      · have h0 := hfr.2.1 i hi
        cases h : m.dmem.get? (word st2.data.dmem (B m + BitVec.ofNat 64 80) + BitVec.ofNat 64 i) with
        | none => rfl
        | some v =>
          have h' := hk1 _ (by rw [h]; rfl)
          rw [h0] at h'
          exact absurd h' (by decide)
      · intro j hj
        rw [eqV, EqTab.eqTab_congr (nE m) (r := rV m) (r' := EqTableSerial.rV st1.data) fun i hi => (hrv i hi).symm]
        rw [hn] at htbl
        exact htbl j hj
      · refine (hf1.trans hso).mono fun q hq => ?_
        rcases hq with h | h | h | h | h
        · exact .inl h
        · refine .inl ?_
          have h72 : (B m + BitVec.ofNat 64 72).toNat = (B m).toNat + 72 :=
            toNat_add_ofNat _ _ (by omega_only [hB, hr8])
          rw [hO, inRange_iff (by rw [h72]; omega_only [hB, hr8]), h72] at h
          rw [inRange_iff (hs.wNw.mono (by omega_only []))]
          omega_only [h, hB, hW, hsp, hr8, e]
        · refine .inl ?_
          have hz : EqTab.Z D (EqTableSerial.nOf st1.data) =
              112 * (EqTableSerial.nOf st1.data / 10) + stack + D + 176 := rfl
          have h58 := hP.n58
          have hK : (EqTab.K D st1.data).toNat = (B m).toNat - EqTab.Z D (EqTableSerial.nOf st1.data) := by
            unfold EqTab.K
            rw [hsp1']
            exact toNat_below (by omega_only [hz, hB, hsp, h58, e])
          rw [inRange_iff (by omega_only [hK, hz, hB, hr8, h58, hsp, e]), hK] at h
          rw [inRange_iff (hs.wNw.mono (by omega_only []))]
          omega_only [h, hz, hB, hW, hsp, hr8, e, h58]
        · exact .inr (.inl h)
        · refine .inr (.inr ?_)
          cases h' : m.dmem.get? q with
          | none => rfl
          | some v =>
            have := hk1 q (by rw [h']; rfl)
            rw [h] at this
            exact absurd this (by decide)

end

end

end X86.Pilot.OSW
