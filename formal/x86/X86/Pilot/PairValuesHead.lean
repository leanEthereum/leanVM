module

public import X86.Pilot.PairValuesRoundKit

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): a written round's head (67 to 93)

`s67`: `bytes` zeroed (values the round overwrites), then `transpose_bytes` of the round's first 16 positions.
-/

namespace X86.Pilot.PairValuesHead

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesStore X86.Pilot.PairValuesCallKit
open X86.Pilot.PairValuesRoundKit

@[expose] public section

variable [XHost]

/-- The round's first rows: `64 jj` positions past the block. -/
theorem tbS_eval {m : MachineData} {st : MachineState} {jj : Nat} (hj : jj < 25) {R : List (BitVec 64 × Nat)}
    {ret : BitVec 64} (h160 : (Sym.load 0 160 8).eval (Env.ofMachine st.data R (fun _ => 0) ret) = blkP m)
    (h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (64 * jj)) :
    tbS.eval (Env.ofMachine st.data R (fun _ => 0) ret) = blkP m + BitVec.ofNat 64 (4096 * jj) := by
  show BinOp.apply .add .W64 ((Sym.load 0 160 8).eval _)
    (BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 6)) = _
  rw [h160, h12]
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show 64 * jj < 2 ^ 64 by omega), show 64 * jj * 2 ^ 6 = 4096 * jj by omega]

theorem s67 {k : Nat} (hp : Placed code k)
    (htb : Spec (Labels.label MapSums.tbL) TransposeBytes.Pre TransposeBytes.Post) : S67 k := by
  intro m hpre jj st hC
  have hb := hC.base
  have wr := hC.wr
  have hk := hb.fix.kept
  have hfr0 := hb.frame
  have hw := wr.ww.ww
  have hR := (hpre.wr hw.1 hw.2.1 hw.2.2).rows
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have hsp' := hpre.sp
  obtain ⟨m0, n0⟩ := f0_map hpre hk
  let E := Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 93)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  obtain ⟨hr0, hal⟩ := match0 (R := [(F0 m, 5664)]) (ret := (Host.addrOf (k + 93)).toBitVec) hpre hb.rsp rfl
  have hm0 : Match E (init [5664] [(.rbx, .ptr 0 480), (.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨wr.rbx.trans ((f0_ptr m 448).symm.trans (eval_ptr rfl 480).symm), hr0, trivial⟩
      trivial trivial trivial
  have hm : Match E S67 st.data := hm0.withAlign hal
  have hL : ∀ o, 32 + o + 8 ≤ 5664 → (Sym.load 0 (32 + o) 8).eval E = fwd m st.data.dmem o :=
    fun o ho => ld0 rfl m0 ho
  have hrs : tbS.eval E = blkP m + BitVec.ofNat 64 (4096 * jj) :=
    tbS_eval wr.lt ((hL 128 (by decide)).trans wr.c128) wr.r12
  ok_split w67_ok with hsp hbp h12 hbx hdi hsi h13 h14 h15 hww hrg hkw
  refine walk_then hp w67 hwf (by walk_ret) hC.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  have hw1 := f0_same hpre hm' hwf rfl hww (by decide)
  have hrg0 : w67.S0.regions[0]? = some 5664 := by rw [hrg]; rfl
  have hkw' : ([32, 40, 48, 56, 64, 96, 160] : List Nat).all (fun o => loadSym w67.S0.mem 0 o 8 == .load 0 o 8) =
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
  have hsi' : st'.data.regs.get64 .rsi = blkP m + BitVec.ofNat 64 (4096 * jj + 1024 * 0) :=
    (X86.Cfg.reg_of hm' hsi).trans hrs
  have hP := tb_pre hpre hw wr.lt (kq := 0) (by decide) hk1 hfr1 (hm'.df.trans (hb.fix.df.trans hpre.df)) hsp1 hdi'
    hsi'
  refine call_leaf (env := E) hpc' htb hP fun st2 hpc2 hsp2 hq => .done _ ?_
  have tout := tb_tout hpre hw wr.lt (by decide) hfr1 hdi' hsi' hq
  obtain ⟨-, hf2, hsv2⟩ := hq
  have hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st'.data.regs.get64 r := hsv2.1
  have hW : SameOutside st.data.dmem st2.data.dmem (Wl m) :=
    (hw1.trans (hf2.mono fun _ h => tb_wl hpre hsp1 hdi' h)).mono fun _ h => h.elim id id
  have kp2 : ∀ o, 32 + o ∈ ([32, 40, 48, 56, 64, 96, 160] : List Nat) →
      fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho =>
    (hf2.word fun j hj => by
      simp at ho
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact tb_notin hpre hsp1 hdi' (by omega) (by omega)).trans (kp o ho)
  have hsp3 : rspOf st2.data = FB m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact f0_add m
  refine ⟨hpc2, Base.step hpre hb (hW.mono fun _ h => .inl h) hsp3 ((hcs .rbp rfl).trans (X86.Cfg.reg_of hm' hbp))
    (fun p h => hsv2.2.1 p (hm'.kept hwf p h)) (hsv2.2.2.trans hm'.df) (kp2 0 (by decide)) (kp2 32 (by decide)),
    ⟨⟨hw, (kp2 8 (by decide)).trans wr.ww.c8, (kp2 16 (by decide)).trans wr.ww.c16,
      (kp2 24 (by decide)).trans wr.ww.c24⟩, wr.lt,
      (hcs .rbx rfl).trans ((X86.Cfg.reg_of hm' hbx).trans ((eval_ptr rfl 480).trans (f0_ptr m 448))),
      (hcs .r12 rfl).trans ((X86.Cfg.reg_of hm' h12).trans wr.r12), (kp2 128 (by decide)).trans wr.c128⟩,
    by decide, (hcs .r13 rfl).trans (X86.Cfg.reg_of hm' h13),
    (hcs .r14 rfl).trans ((X86.Cfg.reg_of hm' h14).trans hrs),
    (hcs .r15 rfl).trans ((X86.Cfg.reg_of hm' h15).trans ((eval_ptr rfl 1544).trans (f0_ptr m 1512))),
    (kp2 64 (by decide)).trans hC.c64, fun _ _ B hB => absurd hB (by omega), tout,
    fun half hh x hx b hb' => (MapSums.memByte_same hW (rows_notWl hpre (by
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.add_zero] at hx
      have := wr.lt
      omega))).trans
      (hC.rows half hh x hx b hb')⟩

end

end X86.Pilot.PairValuesHead
