module

public import X86.Pilot.PairValuesChunk

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): past a round's last chunk, and `s93`

`wdone_ms`: a half's `map_sums` adds its 64 positions to the rows written. `chunk_ms`: the last chunk's copy, then
the first half's `map_sums` (93 to 135). `s93`: the four chunk walks.
-/

namespace X86.Pilot.PairValuesChunk2

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesStore X86.Pilot.PairValuesCallKit
open X86.Pilot.PairValuesRoundKit X86.Pilot.PairValuesEntryDefs X86.Pilot.PairValuesChunk

@[expose] public section

variable [XHost]

/-- A rows byte outside `map_sums`' output is not written by it. -/
theorem ms_rows_notin {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = F0 m + BitVec.ofNat 64 24)
    {s : Nat} (hs : s + 1024 ≤ 16 * rowsN m) (h9 : d.regs.get64 .r9 = rowsP m + BitVec.ofNat 64 s) {o : Nat}
    (ho : o < 16 * rowsN m) (hos : o < s ∨ s + 1024 ≤ o) :
    ¬(InRange (MapSums.Fb d) 6472 (rowsP m + BitVec.ofNat 64 o) ∨
      InRange (MapSums.outA d) 1024 (rowsP m + BitVec.ofNat 64 o)) := by
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have := hpre.sp
  have rk := hpre.rK
  have rn := hpre.rNw
  unfold Apart at rk
  unfold NoWrap at rn
  have hsp2 : (rspOf d).toNat = (F0 m).toNat + 24 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hFb : (MapSums.Fb d).toNat = (F0 m).toNat - 6448 := by
    unfold MapSums.Fb
    rw [BitVec.toNat_sub, hsp2, BitVec.toNat_ofNat]
    omega
  have hon : (rowsP m + BitVec.ofNat 64 s).toNat = (rowsP m).toNat + s := toNat_add_ofNat _ _ (by omega)
  have hp : (rowsP m + BitVec.ofNat 64 o).toNat = (rowsP m).toNat + o := toNat_add_ofNat _ _ (by omega)
  rintro (h | h)
  · rw [inRange_iff (by omega), hFb, hp] at h
    omega
  · rw [show MapSums.outA d = _ from h9, inRange_iff (by rw [hon]; omega), hon, hp] at h
    omega

/-- **A half's `map_sums`** adds its 64 positions to the rows written. -/
theorem wdone_ms {m : MachineData} (hpre : Pre m) (hw : IsWW m) {jj h : Nat} (hj : jj < 25) (hh : h < 2)
    {d0 d d' : MachineData} (hfr : SameOutside m.dmem d.dmem (Wr m)) (hsp : rspOf d = F0 m + BitVec.ofNat 64 24)
    (hdi : d.regs.get64 .rdi = foldP m) (hsi : (d.regs.get64 .rsi).toNat = 32)
    (hdx : d.regs.get64 .rdx = FB m + BitVec.ofNat 64 (1504 + 2048 * h)) (h8 : (d.regs.get64 .r8).toNat = 8)
    (h9 : d.regs.get64 .r9 = rowsP m + BitVec.ofNat 64 (16 * (1600 * h + 64 * jj)))
    (hb : BytesF m d.dmem jj 64) (hw0 : SameOutside d0.dmem d.dmem (Wl m)) (hdone : WDone m d0.dmem jj h)
    (hq : MapSums.Post d d') : WDone m d'.dmem jj (h + 1) := by
  have hrows := ms_rows hpre hw hj hh hfr hdi hsi hdx h8 h9 hb hq
  have hR := (hpre.wr hw.1 hw.2.1 hw.2.2).rows
  have hf2 := hq.2.1
  intro half hhalf x hx b hb'
  by_cases hin : half = h ∧ 64 * jj ≤ x
  · obtain ⟨rfl, hx0⟩ := hin
    have hx' : x - 64 * jj < 64 := by
      simp only [show half < half + 1 by omega, ↓reduceIte] at hx
      omega
    have e := hrows (x - 64 * jj) hx' b hb'
    rw [show 1600 * half + 64 * jj + (x - 64 * jj) = 1600 * half + x by omega] at e
    exact e
  · have hx2 : x < 64 * jj + (if half < h then 64 else 0) := by
      by_cases h1 : half < h + 1 <;> by_cases h2 : half < h <;> simp only [h1, h2, ↓reduceIte] at hx ⊢ <;> omega
    have hxl : x < 1600 := by
      by_cases h1 : half < h + 1 <;> simp only [h1, ↓reduceIte] at hx <;> omega
    refine (MapSums.memByte_same hf2 (ms_rows_notin hpre hsp (by omega) h9 (by omega) ?_)).trans
      ((MapSums.memByte_same hw0 (rows_notWl hpre (by omega))).trans (hdone half hhalf x hx2 b hb'))
    by_cases h1 : half < h <;> by_cases h2 : half = h
    · omega
    · left; omega
    · left; simp only [h2, Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at hx2; omega
    · right; omega

theorem chunk_ms {k : Nat} (hms : Spec (Labels.label msL) MapSums.Pre MapSums.Post)
    {m : MachineData} (hpre : Pre m) {jj : Nat} {st : MachineState} (hB : B93 k m jj 3 st) {st' : MachineState}
    (hm' : Match (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) w93d.S2
      st'.data)
    (hwf : (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec).WF)
    (hpc' : Stop.Ok (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) k st'
      (.call msL 135)) : Eventually (stepX) (B135 k m jj 0) st' := by
  ok_split w93d_ok with hsp hbp h12 hbx hdi hsi hdx hcx h8 h9 h13 h14 h15 hkw h96 hcp
  have hcp' := hcp
  simp only [cpOk, Bool.and_eq_true, beq_iff_eq] at hcp'
  obtain ⟨⟨⟨hww, hrg⟩, hcopy⟩, hold⟩ := hcp'
  have hb := hB.base
  have wr := hB.wr
  have hk := hb.fix.kept
  have hfr0 := hb.frame
  have hw := wr.ww.ww
  have hR := (hpre.wr hw.1 hw.2.1 hw.2.2).rows
  have rn := hpre.rNw
  unfold NoWrap at rn
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have hsp' := hpre.sp
  obtain ⟨m0, n0⟩ := f0_map hpre hk
  have hL : ∀ o, 32 + o + 8 ≤ 5664 → (Sym.load 0 (32 + o) 8).eval
      (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) = fwd m st.data.dmem o :=
    fun o ho => ld0 rfl m0 ho
  have bytes : BytesF m st'.data.dmem jj 64 := copy_bytes hpre hB hm' hwf hrg hcopy hold
  have hw1 := cp_same hpre (kq := 3) (by decide) hm' hwf hww
  have hrg0 : w93d.S2.regions[0]? = some 5664 := by rw [hrg]; rfl
  have hkw' : ([32, 40, 48, 56, 64, 160] : List Nat).all (fun o => loadSym w93d.S2.mem 0 o 8 == .load 0 o 8) =
    true := hkw
  have kp : ∀ o, 32 + o ∈ ([32, 40, 48, 56, 64, 160] : List Nat) →
      fwd m st'.data.dmem o = fwd m st.data.dmem o := fun o ho =>
    fwd_keep hm' hwf rfl m0 hrg0 (by simp at ho; omega) (beq_iff_eq.mp (List.all_eq_true.mp hkw' _ ho))
  have hk1 : Kept m.dmem st'.data.dmem := fun p h => hm'.kept hwf p (hk p h)
  have hfr1 : SameOutside m.dmem st'.data.dmem (Wr m) :=
    (hfr0.trans hw1).mono fun _ h => h.elim id fun h => wf_wr hpre (.inl h)
  have hsp1 : rspOf st'.data = F0 m + BitVec.ofNat 64 24 := (X86.Cfg.reg_of hm' hsp).trans (eval_ptr rfl 24)
  have hdi' : st'.data.regs.get64 .rdi = foldP m := (X86.Cfg.reg_of hm' hdi).trans ((hL 16 (by decide)).trans wr.ww.c16)
  have hsi' : (st'.data.regs.get64 .rsi).toNat = 32 := by rw [X86.Cfg.reg_of hm' hsi]; rfl
  have hdx' : st'.data.regs.get64 .rdx = FB m + BitVec.ofNat 64 (1504 + 2048 * 0) :=
    (X86.Cfg.reg_of hm' hdx).trans ((eval_ptr rfl 1536).trans (f0_ptr m 1504))
  have hcx' : (st'.data.regs.get64 .rcx).toNat = 512 - 256 * 0 := by rw [X86.Cfg.reg_of hm' hcx]; rfl
  have h8' : (st'.data.regs.get64 .r8).toNat = 8 := by rw [X86.Cfg.reg_of hm' h8]; rfl
  have h9' : st'.data.regs.get64 .r9 = rowsP m + BitVec.ofNat 64 (16 * (1600 * 0 + 64 * jj)) := by
    rw [X86.Cfg.reg_of hm' h9]
    show BinOp.apply .add .W64 ((Sym.load 0 (32 + 0) 8).eval _)
      (BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 4)) = _
    rw [hL 0 (by decide), hb.c0, wr.r12]
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have := wr.lt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show 64 * jj < 2 ^ 64 by omega), show 64 * jj * 2 ^ 4 = 16 * (1600 * 0 + 64 * jj) by omega]
  have hP := ms_pre hpre hw wr.lt (h := 0) (by decide) hk1 hfr1 (hm'.df.trans (hb.fix.df.trans hpre.df)) hsp1 hdi'
    hsi' hdx' hcx' h8' h9'
  refine call_leaf (env := Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) hpc'
    hms hP fun st2 hpc2 hsp2 hq => .done _ ?_
  have hdone := wdone_ms hpre hw wr.lt (h := 0) (by decide) hfr1 hsp1 hdi' hsi' hdx' h8' h9' bytes hw1 hB.rows hq
  obtain ⟨-, hf2, hsv2⟩ := hq
  have hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st'.data.regs.get64 r := hsv2.1
  have hF : SameOutside st.data.dmem st2.data.dmem (Wf m) :=
    (hw1.trans (hf2.mono fun _ h => ms_wf hpre hw wr.lt (by decide) hsp1 h9' h)).mono fun _ h => h.elim .inl id
  have hP1 : (rowsP m + BitVec.ofNat 64 (16 * (1600 * 0 + 64 * jj))).toNat + 1024 ≤ 2 ^ 64 := by
    have := wr.lt
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hPf : Apart (rowsP m + BitVec.ofNat 64 (16 * (1600 * 0 + 64 * jj))) 1024 (F0 m) 5664 := by
    have := wr.lt
    have rk := hpre.rK
    unfold Apart at rk ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have kp2 : ∀ o, 32 + o ∈ ([32, 40, 48, 56, 64, 160] : List Nat) →
      fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho =>
    (hf2.word fun j hj => by
      simp at ho
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ms_notin hpre hsp1 h9' hP1 hPf (by omega)).trans (kp o ho)
  have hsp3 : rspOf st2.data = FB m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact f0_add m
  have hsub : (Sym.bin .sub .W64 (.load 0 96 8) (.lit 1)).eval
      (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) =
      BitVec.ofNat 64 (24 - jj) := by
    have h96' : (Sym.load 0 96 8).eval
        (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) = fwd m st.data.dmem 64 :=
      hL 64 (by decide)
    have := wr.lt
    rw [sub_eval, h96', hB.c64]
    show BitVec.ofNat 64 (25 - jj) - BitVec.ofNat 64 1 = _
    rw [show 25 - jj = (24 - jj) + 1 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
  refine ⟨hpc2, Base.step hpre hb hF hsp3 ((hcs .rbp rfl).trans (X86.Cfg.reg_of hm' hbp))
    (fun p h => hsv2.2.1 p (hm'.kept hwf p h)) (hsv2.2.2.trans hm'.df) (kp2 0 (by decide)) (kp2 32 (by decide)),
    ⟨⟨hw, (kp2 8 (by decide)).trans wr.ww.c8, (kp2 16 (by decide)).trans wr.ww.c16,
      (kp2 24 (by decide)).trans wr.ww.c24⟩, wr.lt,
      (hcs .rbx rfl).trans ((X86.Cfg.reg_of hm' hbx).trans ((eval_ptr rfl 480).trans (f0_ptr m 448))),
      (hcs .r12 rfl).trans ((X86.Cfg.reg_of hm' h12).trans wr.r12), (kp2 128 (by decide)).trans wr.c128⟩,
    by decide, (hcs .r13 rfl).trans ((X86.Cfg.reg_of hm' h13).trans ((hL 32 (by decide)).trans hb.c32)), ?_, ?_,
    ?_, fun t ht B hB' => (MapSums.memByte_same hf2 (ms_notin hpre hsp1 h9' hP1 hPf (by omega))).trans
      (bytes t ht B hB'), hdone⟩
  · rw [hcs .r14 rfl, X86.Cfg.reg_of hm' h14]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 64) = _
    rw [wr.r12]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.ofNat_add _ _).symm
  · rw [hcs .r15 rfl, X86.Cfg.reg_of hm' h15]
    exact merge1_odd _
  · have e64 : fwd m st2.data.dmem 64 = fwd m st'.data.dmem 64 := hf2.word fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ms_notin hpre hsp1 h9' hP1 hPf (by omega)
    rw [e64, fwd_walk hm' hwf rfl hrg0 (o := 64) (by decide), h96]
    exact hsub

end

end X86.Pilot.PairValuesChunk2
