module

public import X86.Pilot.ExecScalarsRowCopy5

/-!
# `cpu::execute::execute_scalars`: `r4_leaf`

A leaf of `wR4 t` (the length `len + 3 + n` written, the next head's registers): `Body` through `keep_vec`, the trace
`tr_app`'s, to the head of `afterRow` or, when it halts, the end.
-/

namespace X86.Pilot.ExecScalarsRowCopy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsRow
open X86.Pilot.ExecScalarsRowDefs X86.Pilot.ExecScalarsMvKeep X86.Pilot.ExecScalarsMemCall
open X86.Pilot.ExecScalarsRowStep1 X86.Pilot.ExecScalarsHeadStep

@[expose] public section

variable [AllocModel] [XHostV]

theorem r4_leaf {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {s : StW S.G} {r : ArmR S}
    {st0 st : MachineState} (hM : McAt GR k m s r st0 st) {S' : SState} {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0) S' st1.data) (hl : r4Leaf r.1 S' = true)
    (hcase : (st1.pc = Host.addrOf (k + 261) ∧ (c0.eval (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0) = true ∨
        (c1.eval (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0) = true ∧
          c0.eval (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0) = false))) ∨
      (st1.pc = Host.addrOf (k + 1058) ∧ c1.eval (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0) = false ∧
        c0.eval (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0) = false ∧ S'.reg .rbx = some (.load 0 904 8))) :
    HeadOrDone GR k m (afterRow s r) st1 := by
  have hC := hM.cp
  have bd := hC.bd
  have hs := bd.stk
  have hr := bd.rep
  have ht := hC.wid.1
  have hn := rowW_le r.1
  have hF8 := f8_map hs bd
  have hF8s : Mapped st.data.dmem (F8 m) 1752 ∧ NoWrap (F8 m) 1752 := ⟨hF8.1.of_kept hM.kept, hF8.2⟩
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0).WF := by env_with [hF8s] []
  simp only [r4Leaf, Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩ := hl
  have e1 := fr_nat hs
  have e3 := f8_nat hs
  have hF := fr_nw hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by simp)
  have eW : (at' (Fr m) (752 + 24 * r.1)).toNat = (Fr m).toNat + (752 + 24 * r.1) :=
    X86.Sym.toNat_add_ofNat _ _ (by omega)
  have h1 : SameOutside st.data.dmem st1.data.dmem fun q => InRange (at' (Fr m) (752 + 24 * r.1)) 8 q :=
    hf1.mono fun q ⟨p, hp, hq1, hq2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at hq1 hq2
      rw [X86.Sym.inRange_iff (by rw [eW]; omega), eW]
      omega
  -- frame words: `st0` to `st` (not the callees' stack nor the destination), `st` to `st1` (not the length)
  have fM : ∀ o n, o + n ≤ 1744 → (o + n ≤ 752 + 24 * r.1 ∨ 760 + 24 * r.1 ≤ o) →
      Agree st0.data.dmem st.data.dmem (at' (Fr m) o) n := fun o n hon hh i hi =>
    hM.same _ fun h => notY_fr hM hon hh hi (h.elim .inl fun h => .inr (.inl h))
  have fW : ∀ o n, o + n ≤ 1744 → (o + n ≤ 752 + 24 * r.1 ∨ 760 + 24 * r.1 ≤ o) →
      Agree st.data.dmem st1.data.dmem (at' (Fr m) o) n := fun o n hon hh i hi => h1 _ fun h =>
    fr_apart hs hon (by omega) (by omega) hi h
  have eL : ∀ o, o + 8 ≤ 1744 → (o + 8 ≤ 752 + 24 * r.1 ∨ 760 + 24 * r.1 ≤ o) →
      (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0).load 0 (8 + o) 8 = word st0.data.dmem (at' (Fr m) o) :=
    fun o h1 h2 => by
      rw [load_eq (r := 0) rfl hF8s.1 (by omega), f8_at hs]
      exact (fM o 8 h1 h2).wd (Nat.le_refl 8)
  have eL4 : ∀ o, o + 4 ≤ 1744 → (o + 4 ≤ 752 + 24 * r.1 ∨ 760 + 24 * r.1 ≤ o) →
      (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0).load 0 (8 + o) 4 =
        BitVec.ofNat 64 (u32 st0.data.dmem (at' (Fr m) o)) := fun o h1 h2 => by
    rw [load_eqN (r := 0) rfl hF8s.1 (by omega), f8_at hs, (fM o 4 h1 h2).wdN (Nat.le_refl 4)]
    exact (ofNat_toNat2 _).symm
  -- the length written
  have hLen : lenAt st0.data.dmem (tv (Fr m) r.1) = (s.tr.rows r.1).length := len_dec hC.dec.2.2.2 ht
  have hroom := hC.room
  have hcap : capAt st0.data.dmem (tv (Fr m) r.1) * 4 < 2 ^ 63 := (hr.rows r.1 ht).capOk
  have hLw : word st1.data.dmem (at' (Fr m) (752 + 24 * r.1)) =
      BitVec.ofNat 64 ((s.tr.rows r.1).length + (3 + rowW r.1)) := by
    have eA : at' (Fr m) (752 + 24 * r.1) = F8 m + BitVec.ofNat 64 (760 + 24 * r.1) := by
      rw [show 760 + 24 * r.1 = 8 + (752 + 24 * r.1) by omega]; exact (f8_at hs _).symm
    rw [eA, Sym.Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g1]; rfl) rfl (by omega_only [ht]), g4]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 (3 + rW r.1)) = _
    have h13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (s.tr.rows r.1).length := hM.r13
    simp only [BinOp.apply, low_W64, ext_W64, h13, rW_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    omega
  have hlen1 : lenAt st1.data.dmem (tv (Fr m) r.1) = (s.tr.rows r.1).length + (3 + rowW r.1) := by
    unfold lenAt tv
    rw [show at' (Fr m) (736 + 24 * r.1) + 16#64 = at' (Fr m) (752 + 24 * r.1) from
      (at_add _ _ 16).trans (by rw [show 736 + 24 * r.1 + 16 = 752 + 24 * r.1 by omega]), hLw,
      BitVec.toNat_ofNat]
    omega
  -- `keep_vec`
  have hX := y_same hM h1
  have hVX : SameOutside st0.data.dmem st1.data.dmem (VX m st0.data.dmem r.1) := hX.mono fun q h => by
    rcases h with h | h | h
    · exact .inl (.inr h)
    · obtain ⟨j, -, hj, he⟩ := dst_blk hM h
      have hc0 : capAt st0.data.dmem (tv (Fr m) r.1) ≠ 0 := by omega
      refine .inr (.inr ?_)
      show InRange (tgt st0.data.dmem (Fr m) r.1).1 (tgt st0.data.dmem (Fr m) r.1).2 q
      rw [tgt_eq hc0, he]
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
    · exact .inr (.inl (by rw [show 736 + 24 * r.1 + 16 = 752 + 24 * r.1 by omega]; exact h))
  have hk : Kept st0.data.dmem st1.data.dmem := fun q h => hm1.kept hwf q (hM.kept q h)
  have hrsp1 : rspOf st1.data = rspOf st0.data :=
    ((reg_of hm1 g2).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_vec bd (t := r.1) (by omega) hVX hk (by rw [hlen1, ← hLen] at *; rw [hLen]; omega)
    (fun h => absurd h (by omega)) (fun _ => by rw [hlen1, hLen]; omega) hC.dec (hm1.df.trans hM.df) hrsp1
  rw [tr_app hM h1 hlen1] at d1
  -- the values
  have hn32 : (ctx m).nops - 1 < 2 ^ 32 := by
    rw [← bd.w40]
    exact wordN4_lt (((fr_map hs).1.of_kept bd.cf.kept).shift (o := 40) (n' := 4) (by decide))
  have hnx := hC.nxt
  have hc0e := c0_eval (E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0) hM.rbp hnx.2
  have hc1e := c1_eval (E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0)
    (eL4 40 (by decide) (.inl (by omega))) (eL4 60 (by decide) (.inl (by omega))) (by rw [bd.w40]; exact hn32)
    (by rw [hC.w60]; exact hnx.1)
  rw [bd.w40, hC.w60] at hc1e
  have hst := hC.lt
  have hok : OkW (afterRow s r) := by
    obtain ⟨t, cs, mw, g, pc', fp'⟩ := r
    refine ⟨hnx.1, hnx.2, hst, fun i => ?_, hC.fpc, fun u => ?_⟩
    · show upd s.tr.bc s.pc (s.tr.bc s.pc + 1) i ≤ s.steps + 1
      unfold upd
      have := hC.ok.bc i
      have := hC.ok.bc s.pc
      split <;> omega
    · show (upd s.tr.rows t (s.tr.rows t ++ ([s.pc, s.fp] ++ cs ++ [s.tr.bc s.pc])) u).length ≤ 29 * (s.steps + 1)
      unfold upd
      have := hC.ok.rl u
      have := hC.ok.rl t
      have hw := hC.wid.2
      split
      · simp only [List.length_append, List.length_cons, List.length_nil]
        dsimp only at hw hn
        omega
      · omega
  have hw0 : word st1.data.dmem (Fr m) = word st0.data.dmem (Fr m) := by
    have e := ((fW 0 8 (by decide) (.inl (by omega))).wd (Nat.le_refl 8)).trans
      ((fM 0 8 (by decide) (.inl (by omega))).wd (Nat.le_refl 8))
    rwa [at0] at e
  have hw496 : word st1.data.dmem (at' (Fr m) 496) = word st0.data.dmem (at' (Fr m) 496) :=
    ((fW 496 8 (by decide) (.inl (by omega))).wd (Nat.le_refl 8)).trans
      ((fM 496 8 (by decide) (.inl (by omega))).wd (Nat.le_refl 8))
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 r.2.2.2.2.1 := by
    rw [reg, reg_of hm1 g5]
    show (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0).load 0 (8 + 60) 4 = _
    rw [eL4 60 (by decide) (.inl (by omega)), hC.w60]
  have hr14 : reg st1.data .r14 = BitVec.ofNat 64 r.2.2.2.2.2 := by
    rw [reg, reg_of hm1 g9]
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .rbp) = _
    have hb : st.data.regs.get64 .rbp = BitVec.ofNat 64 r.2.2.2.2.2 := hM.rbp
    rw [hb, trunc_ofNat hnx.2]
  have hr12 : reg st1.data .r12 = BitVec.ofNat 64 (s.steps + 1) := by
    rw [reg, reg_of hm1 g7]
    show BinOp.apply .add .W64 ((Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0).load 0 (8 + 504) 8)
      (BitVec.ofNat 64 1) = _
    rw [eL 504 (by decide) (.inl (by omega)), hC.sv.2]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    unfold maxSteps at hst
    omega
  have hrbp : reg st1.data .rbp = word st1.data.dmem (Fr m) := by
    rw [reg, reg_of hm1 g6, hw0]
    show (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0).load 0 (8 + 0) 8 = _
    rw [eL 0 (by decide) (.inl (by omega)), at0]
  have hr13 : reg st1.data .r13 = word st1.data.dmem (at' (Fr m) 496) := by
    rw [reg, reg_of hm1 g8, hw496]
    exact eL 496 (by decide) (.inl (by omega))
  obtain ⟨t, cs, mw, g, pc', fp'⟩ := r
  simp only at hc0e hc1e hnx
  rcases hcase with ⟨hpc1, hc⟩ | ⟨hpc1, hc1, hc0, hbx⟩
  · refine .inr ⟨hpc1, b1, hrdx, hr14, hr12, hrbp, hr13, d1, hok, fun hh => ?_⟩
    obtain ⟨hh1, hh2⟩ := hh
    have hh1' : pc' = (ctx m).nops - 1 := hh1
    have hh2' : fp' = 0 := hh2
    rw [hc0e, hc1e] at hc
    rcases hc with hc | ⟨hc, -⟩ <;> simp only [decide_eq_true_eq] at hc <;> omega
  · rw [hc0e] at hc0
    rw [hc1e] at hc1
    simp only [decide_eq_false_iff_not, Decidable.not_not] at hc0 hc1
    refine .inl ⟨⟨show pc' = (ctx m).nops - 1 by omega, hc0⟩, hpc1, hrbp ▸ b1.toE, ?_, hr12, d1, hok⟩
    rw [reg, reg_of hm1 hbx]
    show (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0).load 0 (8 + 896) 8 = _
    rw [eL 896 (by decide) (.inr (by omega))]
    have hb := hr.bcLen
    unfold lenAt at hb
    rw [show at' (Fr m) 880 + 16#64 = at' (Fr m) 896 from at_add _ _ 16] at hb
    rw [← hb, ofNat_toNat2]

end

end X86.Pilot.ExecScalarsRowCopy
