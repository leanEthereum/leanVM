module

public import X86.Pilot.PairValuesHead

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): a written round's chunks (93 to 93 or 135)

`s93`: chunk `kq`'s columns copied into `bytes` (`copy_bytes`), then chunk `kq + 1`'s `transpose_bytes`
(`chunk_tb`) or, past the last chunk, the first half's `map_sums` (`chunk_ms`); the slice checks' traps refuted from
`rows.len >= 2 BITS`.
-/

namespace X86.Pilot.PairValuesChunk

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesStore X86.Pilot.PairValuesCallKit
open X86.Pilot.PairValuesRoundKit X86.Pilot.PairValuesEntryDefs

@[expose] public section

/-- `map_sums`' label. -/
def msL : Label := "_RNvNtCs11sAhps5gAM_17stable_keccak_gkr7kernels8map_sums"

theorem merge1_odd (a : BitVec 64) : (BinOp.apply .merge .W8 a (BitVec.ofNat 64 1)).toNat % 2 = 1 := by
  have h : (BinOp.apply .merge .W8 a (BitVec.ofNat 64 1)).getLsbD 0 = true := by
    simp [BinOp.apply, low, BitVec.replaceLow, Width.bits]
    rw [BitVec.getElem_append]
    simp
  rw [BitVec.getLsbD, Nat.testBit_zero] at h
  simpa using h

theorem le63_of [Labels] {E : Env} {a : Sym}
    (h : (SBool.or (.cmp .ult .W64 a (.lit 63)) (.cmp .eq .W64 a (.lit 63))).eval E = true) :
    (a.eval E).toNat ≤ 63 := by
  have h2 : (CmpOp.apply .ult .W64 (a.eval E) (BitVec.ofNat 64 63) ||
      CmpOp.apply .eq .W64 (a.eval E) (BitVec.ofNat 64 63)) = true := h
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  rcases h2 with h2 | h2
  · simp at h2
    omega
  · rw [h2]
    simp

theorem sub_eval [Labels] (E : Env) (a b : Sym) : (Sym.bin .sub .W64 a b).eval E = a.eval E - b.eval E := by
  show BinOp.apply .sub .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]

variable [XHost]

/-- A copy walk's writes are in the frame. -/
theorem cp_same {ret : BitVec 64} {m : MachineData} (hpre : Pre m) {d d' : MachineData} {S : SState} {kq : Nat}
    (hq : kq < 4) (hm' : Match (Env.ofMachine d [(F0 m, 5664)] (fun _ => 0) ret) S d')
    (hwf : (Env.ofMachine d [(F0 m, 5664)] (fun _ => 0) ret).WF)
    (hww : writesWithin S ((0, 24, 32) :: (0, 96, 104) :: (0, 1504, 1520) :: (List.range 64).map fun t =>
      (0, 1536 + 16 * kq + 64 * t, 1552 + 16 * kq + 64 * t)) = true) :
    SameOutside d.dmem d'.dmem (Wl m) := by
  refine (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
  have hp0 : p.1 = 0 ∧ p.2.2 ≤ 5664 := by
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hp
    rcases hp with rfl | rfl | rfl | ⟨t, ht, rfl⟩
    · exact ⟨rfl, by decide⟩
    · exact ⟨rfl, by decide⟩
    · exact ⟨rfl, by decide⟩
    · exact ⟨rfl, by dsimp only; omega⟩
  obtain ⟨pr, lo, hi⟩ := p
  dsimp only at hp0 h1 h2 hb
  obtain ⟨rfl, hhi⟩ := hp0
  simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact wl_f0 hpre (lo := lo) (hi := hi) hhi h1 h2

/-- **Chunk `kq`'s copy**: `bytes[t]`'s bytes `16 kq` to `16 kq + 16` from `transpose_bytes`' column `t`. -/
theorem copy_bytes {k : Nat} {m : MachineData} (hpre : Pre m) {jj kq : Nat} {st : MachineState}
    (hB : B93 k m jj kq st) {ret : BitVec 64} {S : SState} {d' : MachineData}
    (hm' : Match (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) ret) S d')
    (hwf : (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) ret).WF) (hrg : S.regions = [5664])
    (hcopy : (List.range 128).all (fun x => loadSym S.mem 0 (1536 + 16 * kq + 64 * (x / 2) + 8 * (x % 2)) 8 ==
      .load 0 (480 + 8 * x) 8) = true)
    (hold : (List.range 64).all (fun t => (List.range (2 * kq)).all fun w =>
      loadSym S.mem 0 (1536 + 64 * t + 8 * w) 8 == .load 0 (1536 + 64 * t + 8 * w) 8) = true) :
    BytesF m d'.dmem jj (16 * kq + 16) := by
  have hk := hB.base.fix.kept
  have hq := hB.klt
  obtain ⟨m0, -⟩ := f0_map hpre hk
  obtain ⟨m0', -⟩ := f0_map hpre (fun p h => hm'.kept hwf p (hk p h))
  have wq : ∀ o o', o + 8 ≤ 5664 → o' + 8 ≤ 5664 → loadSym S.mem 0 o 8 = .load 0 o' 8 → ∀ j < 8,
      VecBytes.memByte d'.dmem (F0 m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
        VecBytes.memByte st.data.dmem (F0 m + BitVec.ofNat 64 o' + BitVec.ofNat 64 j) := by
    intro o o' ho ho' h j hj
    refine byte_of_words (m0'.shift ho) (m0.shift ho') ?_ hj
    rw [hm'.word hwf (r := 0) (sz := 5664) (o := o) (by rw [hrg]; rfl) rfl ho, h]
    exact load_eq rfl m0 ho'
  intro t ht B hB'
  by_cases hlt : B < 16 * kq
  · have hx := List.all_eq_true.mp (List.all_eq_true.mp hold t (List.mem_range.mpr ht)) (B / 8)
      (List.mem_range.mpr (by omega))
    have e := wq _ _ (by omega) (by omega) (beq_iff_eq.mp hx) (B % 8) (Nat.mod_lt _ (by decide))
    have ha : FB m + BitVec.ofNat 64 (1504 + 64 * t + B) =
        F0 m + BitVec.ofNat 64 (1536 + 64 * t + 8 * (B / 8)) + BitVec.ofNat 64 (B % 8) := by
      rw [← f0_ptr, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 1536 + 64 * t + 8 * (B / 8) + B % 8 = 32 + (1504 + 64 * t + B) by omega]
    rw [ha, e, ← ha]
    exact hB.bytes t ht B hlt
  · have hB2 : B - 16 * kq < 16 := by omega
    have hx := beq_iff_eq.mp (List.all_eq_true.mp hcopy (2 * t + (B - 16 * kq) / 8) (List.mem_range.mpr (by omega)))
    rw [show (2 * t + (B - 16 * kq) / 8) / 2 = t by omega,
      show (2 * t + (B - 16 * kq) / 8) % 2 = (B - 16 * kq) / 8 by omega] at hx
    have e := wq _ _ (by omega) (by omega) hx ((B - 16 * kq) % 8) (Nat.mod_lt _ (by decide))
    have ha : FB m + BitVec.ofNat 64 (1504 + 64 * t + B) = F0 m + BitVec.ofNat 64
        (1536 + 16 * kq + 64 * t + 8 * ((B - 16 * kq) / 8)) + BitVec.ofNat 64 ((B - 16 * kq) % 8) := by
      rw [← f0_ptr, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 1536 + 16 * kq + 64 * t + 8 * ((B - 16 * kq) / 8) + (B - 16 * kq) % 8 = 32 + (1504 + 64 * t + B) by
          omega]
    have hb2 : FB m + BitVec.ofNat 64 (448 + 16 * t + (B - 16 * kq)) = F0 m + BitVec.ofNat 64
        (480 + 8 * (2 * t + (B - 16 * kq) / 8)) + BitVec.ofNat 64 ((B - 16 * kq) % 8) := by
      rw [← f0_ptr, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 480 + 8 * (2 * t + (B - 16 * kq) / 8) + (B - 16 * kq) % 8 = 32 + (448 + 16 * t + (B - 16 * kq)) by
          omega]
    rw [ha, e, ← hb2, hB.tout t ht (B - 16 * kq) hB2, show 64 * jj + 16 * kq + (B - 16 * kq) = 64 * jj + B by omega]

/-- Through `transpose_bytes`, a frame word outside its output. -/
theorem tb_fwd {m : MachineData} (hpre : Pre m) {d d2 : MachineData} (hsp : rspOf d = F0 m + BitVec.ofNat 64 24)
    (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 448)
    (hf : SameOutside d.dmem d2.dmem fun p => InRange (TransposeBytes.outOf d) 1024 p ∨
      InRange (TransposeBytes.W d) 4304 p) {o : Nat} (ho : o + 8 ≤ 448 ∨ 1472 ≤ o) (ho' : o + 8 ≤ 5632) :
    fwd m d2.dmem o = fwd m d.dmem o :=
  hf.word fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact tb_notin hpre hsp hdi (by omega) (by omega)

/-- **Back from chunk `kq < 3`'s `transpose_bytes`**: the copy, then chunk `kq + 1`'s `transpose_bytes`. -/
theorem chunk_tb {k : Nat} (htb : Spec (Labels.label MapSums.tbL) TransposeBytes.Pre TransposeBytes.Post)
    {m : MachineData} (hpre : Pre m) {jj kq : Nat} (hkq : kq < 3) {st : MachineState} (hB : B93 k m jj kq st)
    {S : SState} {st' : MachineState}
    (hm' : Match (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 93)).toBitVec) S st'.data)
    (hwf : (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 93)).toBitVec).WF)
    (hpc' : Stop.Ok (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 93)).toBitVec) k st'
      (.call MapSums.tbL 93))
    (hc : tbOk S kq = true) : Eventually (stepX) (B93 k m jj (kq + 1)) st' := by
  simp only [tbOk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hbp⟩, h12⟩, h14⟩, hbx⟩, hdi⟩, hsi⟩, h13⟩, h15⟩, hkw⟩, hcp⟩ := hc
  have hcp' := hcp
  simp only [cpOk, Bool.and_eq_true, beq_iff_eq] at hcp'
  obtain ⟨⟨⟨hww, hrg⟩, hcopy⟩, hold⟩ := hcp'
  have hb := hB.base
  have wr := hB.wr
  have hk := hb.fix.kept
  have hfr0 := hb.frame
  have hw := wr.ww.ww
  have hR := (hpre.wr hw.1 hw.2.1 hw.2.2).rows
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have hsp' := hpre.sp
  obtain ⟨m0, n0⟩ := f0_map hpre hk
  have bytes := copy_bytes hpre hB hm' hwf hrg hcopy hold
  have hw1 := cp_same hpre (by omega) hm' hwf hww
  have hrg0 : S.regions[0]? = some 5664 := by rw [hrg]; rfl
  have hkw' : ([32, 40, 48, 56, 64, 96, 160] : List Nat).all (fun o => loadSym S.mem 0 o 8 == .load 0 o 8) =
    true := hkw
  have kp : ∀ o, 32 + o ∈ ([32, 40, 48, 56, 64, 96, 160] : List Nat) →
      fwd m st'.data.dmem o = fwd m st.data.dmem o := fun o ho =>
    fwd_keep hm' hwf rfl m0 hrg0 (by simp at ho; omega) (beq_iff_eq.mp (List.all_eq_true.mp hkw' _ ho))
  have hk1 : Kept m.dmem st'.data.dmem := fun p h => hm'.kept hwf p (hk p h)
  have hfr1 : SameOutside m.dmem st'.data.dmem (Wr m) :=
    (hfr0.trans hw1).mono fun _ h => h.elim id fun h => wf_wr hpre (.inl h)
  have hsp1 : rspOf st'.data = F0 m + BitVec.ofNat 64 24 := (X86.Cfg.reg_of hm' hsp).trans (eval_ptr rfl 24)
  have hdi' : st'.data.regs.get64 .rdi = FB m + BitVec.ofNat 64 448 :=
    (X86.Cfg.reg_of hm' hdi).trans ((eval_ptr rfl 480).trans (f0_ptr m 448))
  have hsi' : st'.data.regs.get64 .rsi = blkP m + BitVec.ofNat 64 (4096 * jj + 1024 * (kq + 1)) := by
    rw [X86.Cfg.reg_of hm' hsi]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 (1024 * (kq + 1))) = _
    rw [hB.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hP := tb_pre hpre hw wr.lt (kq := kq + 1) (by omega) hk1 hfr1 (hm'.df.trans (hb.fix.df.trans hpre.df)) hsp1
    hdi' hsi'
  refine call_leaf (env := Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 93)).toBitVec) hpc'
    htb hP fun st2 hpc2 hsp2 hq => .done _ ?_
  have tout := tb_tout hpre hw wr.lt (kq := kq + 1) (by omega) hfr1 hdi' hsi' hq
  obtain ⟨-, hf2, hsv2⟩ := hq
  have hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st'.data.regs.get64 r := hsv2.1
  have hW : SameOutside st.data.dmem st2.data.dmem (Wl m) :=
    (hw1.trans (hf2.mono fun _ h => tb_wl hpre hsp1 hdi' h)).mono fun _ h => h.elim id id
  have kp2 : ∀ o, 32 + o ∈ ([32, 40, 48, 56, 64, 96, 160] : List Nat) →
      fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho =>
    (tb_fwd hpre hsp1 hdi' hf2 (by simp at ho; omega) (by simp at ho; omega)).trans (kp o ho)
  have hsp3 : rspOf st2.data = FB m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact f0_add m
  have e15 : (Sym.ptr 0 (1560 + 16 * kq)).eval
      (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 93)).toBitVec) =
      FB m + BitVec.ofNat 64 (1512 + 16 * (kq + 1)) := by
    rw [show ((1560 + 16 * kq : Int)) = ((1560 + 16 * kq : Nat) : Int) by omega, eval_ptr rfl, ← f0_ptr,
      show 32 + (1512 + 16 * (kq + 1)) = 1560 + 16 * kq by omega]
  refine ⟨hpc2, Base.step hpre hb (hW.mono fun _ h => .inl h) hsp3 ((hcs .rbp rfl).trans (X86.Cfg.reg_of hm' hbp))
    (fun p h => hsv2.2.1 p (hm'.kept hwf p h)) (hsv2.2.2.trans hm'.df) (kp2 0 (by decide)) (kp2 32 (by decide)),
    ⟨⟨hw, (kp2 8 (by decide)).trans wr.ww.c8, (kp2 16 (by decide)).trans wr.ww.c16,
      (kp2 24 (by decide)).trans wr.ww.c24⟩, wr.lt,
      (hcs .rbx rfl).trans ((X86.Cfg.reg_of hm' hbx).trans ((eval_ptr rfl 480).trans (f0_ptr m 448))),
      (hcs .r12 rfl).trans ((X86.Cfg.reg_of hm' h12).trans wr.r12), (kp2 128 (by decide)).trans wr.c128⟩,
    by omega, (hcs .r13 rfl).trans ((X86.Cfg.reg_of hm' h13).trans (congrArg (BitVec.ofNat 64) (by omega))),
    (hcs .r14 rfl).trans ((X86.Cfg.reg_of hm' h14).trans hB.r14),
    (hcs .r15 rfl).trans ((X86.Cfg.reg_of hm' h15).trans e15), (kp2 64 (by decide)).trans hB.c64,
    fun t ht B hB' => (MapSums.memByte_same hf2 (tb_notin hpre hsp1 hdi' (by omega) (by omega))).trans
      (bytes t ht B (by omega)), tout,
    fun half hh x hx b hb' => (MapSums.memByte_same hW (rows_notWl hpre (by
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.add_zero] at hx
      have := wr.lt
      omega))).trans (hB.rows half hh x hx b hb')⟩

end

end X86.Pilot.PairValuesChunk
