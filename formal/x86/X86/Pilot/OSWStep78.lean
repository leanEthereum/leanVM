module

public import X86.Pilot.OSWStep54
public meta import X86.Code.F.Open_slot_weights_a7fa06b0
public meta import X86.Sym

/-!
# `slot_weights`: the outer head

`step78`: walk `v78` (the bound check `segment < segments.len()` refuted, the inner loop's bounds, which are 1599
since the weights and the output's rest have at least 1600 entries) to the inner head with `j = 0` (`H100`).
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.OSWWalks X86.Pilot.OSWWalksL X86.Code.F.Open_slot_weights_a7fa06b0

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
/-- The outer loop's words live below 48. -/
theorem lw78_lt (m : MachineData) (blk : BitVec 64) :
    (lw78 m blk).all (fun p => decide (p.1 + 8 ≤ 48)) = true := rfl

/-- **The outer head**: walk `v78` to the inner head with `j = 0`. -/
theorem step78 {k D : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) {blk p : BitVec 64} {s : Nat}
    {st : MachineState} (hA : H78 k D m blk p s st) : Eventually stepX (H100 k D m blk p s 0) st := by
  have hs := hpre.stk
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have e := fr_eq D
  have hM := hA.mem
  have hBm : Mapped st.data.dmem (B m) 152 ∧ NoWrap (B m) 152 := win_part hs hM.cf.kept
    (by omega_only [hW, hB, hsp0, e]) (by omega_only [hB, hsp0, e])
  let E := Env.ofMachine st.data [(B m, 152)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨hBm, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E T78 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hl : ∀ o, o + 8 ≤ 152 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl hBm.1 ho
  have hl16 : E.load 0 16 8 = BitVec.ofNat 64 (wL m) :=
    (hl 16 (by decide)).trans (hA.lw (16, BitVec.ofNat 64 (wL m)) (by simp [lw78]))
  have hl32 : E.load 0 32 8 = blk := (hl 32 (by decide)).trans (hA.lw (32, blk) (by simp [lw78]))
  have hl40 : E.load 0 40 8 = BitVec.ofNat 64 (2 ^ nE m) :=
    (hl 40 (by decide)).trans (hA.lw (40, BitVec.ofNat 64 (2 ^ nE m)) (by simp [lw78]))
  have hbp : E.regs .rbp = BitVec.ofNat 64 s := hA.rbp
  have hbx : E.regs .rbx = BitVec.ofNat 64 (L m) := hA.rbx
  have hcx : E.regs .rcx = BitVec.ofNat 64 (c16 m s) := hA.rcx
  have hdx : E.regs .rdx = BitVec.ofNat 64 (2 ^ 64 - c16 m s) := hA.rdx
  have hn58 := hpre.n58
  have h2n : 2 ^ nE m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hcE := hpre.cE
  have hlt := hA.lt
  have hsz := hpre.sz
  have hL : L m ≤ 2 ^ 46 := by
    have := log_le hpre.s40
    have : 2 ^ slotLog m ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) this
    unfold L
    omega
  have hcs : c16 m s + 1600 ≤ L m := by simp only [c16]; omega_only [hsz, hlt]
  have hw16 := hpre.w16
  ok_split v78_go with gbx gbp g13 g15 gkp gsp gsy gww grg
  walk_open hp v78 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc := hc1.1
    change CmpOp.apply .eq .W64 (E.regs .rbp) (E.load 0 40 8) = true at hc
    rw [hbp, hl40, eqN64 (by omega_only [hlt, hcE, h2n]) h2n] at hc
    simp only [decide_eq_true_eq] at hc
    omega_only [hc, hlt, hcE]
  · have hf : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 48) (72 - 48)) :=
      hm1.sameOutside_range hwf gww (r := 0) (sz := 152) (lo := 48) (hi := 72) rfl (hBm.2.mono (by decide))
        (by decide)
    have hT : TblAt st1.data.dmem p (valB m (c16 m s + 0)) (L m) := by
      rw [Nat.add_zero]
      exact tbl_keep hM.pT hM.pF.1 hf fun a ha hin =>
        RustAlloc.not_fresh hM.pF (win_some hs (fr_win hs (by decide) ha)) hin
    have hM1 := Mem.upd hpre hM (lo := 48) (hi := 72) (.inr ⟨by decide, by decide⟩) hf (fun q h => .inl h) hm1.df
      (hm1.kept hwf) hT
    have hWA := words_walk hm1 hwf (r := 0) (sz' := 152) (by rw [grg]; rfl) rfl gsy
    have hw : ∀ o (v : Sym), (o, v) ∈ [(48, Sym.bin .add .W64 (.reg .rbp) (.lit 1)), (56, .reg .rdx),
        (64, .reg .rcx)] → word st1.data.dmem (B m + BitVec.ofNat 64 o) = v.eval E :=
      fun o v h => hWA (o, v.eval E) (List.mem_map.mpr ⟨_, h, rfl⟩)
    have h15 := r15_eval E (l := L m) (c := c16 m s) (by omega_only [hL]) (by omega_only [hcs]) hbx hcx hdx
    have lw1 : WordsAt st1.data.dmem (B m) (lw78 m blk) := hA.lw.keep hf fun w hw' i hi hx => by
      have h48 := List.all_eq_true.mp (lw78_lt m blk) w hw'
      simp only [decide_eq_true_eq] at h48
      have := fr_off hs (by decide) (by omega_only [h48]) hi hx
      omega_only [this, h48, hi]
    have lw2 : WordsAt st1.data.dmem (B m) (lw100 m s) := fun w hw' => by
      simp only [lw100, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl
      · exact (hw 48 (.bin .add .W64 (.reg .rbp) (.lit 1)) (by simp)).trans
          (by rw [ev_bin, ev_reg, hbp, ev_lit, addN64])
      · exact (hw 56 (.reg .rdx) (by simp)).trans hdx
      · exact (hw 64 (.reg .rcx) (by simp)).trans hcx
    refine .done _ ⟨hpc1, (reg_of hm1 gsp).trans (eval_ptr rfl 8), hM1,
      out_keep hpre hM hA.out (lo := 48) (hi := 72) (by decide) hf (fun q h => .inl h), WordsAt.append lw1 lw2,
      reg_of hm1 gbx,
      (reg_of hm1 gbp).trans (rbp_eval E hl32 hbp), (reg_of hm1 g13).trans (r13_eval E hw16 (BitVec.isLt _)
        (by omega_only [hcs]) (by omega_only [hL]) hl16 h15), (reg_of hm1 g15).trans h15,
      (reg_all hm1 gkp (q := .r12) (by simp)).trans hA.r12, (reg_all hm1 gkp (q := .r14) (by simp)).trans hA.r14,
      hlt, by decide⟩

end

end

end X86.Pilot.OSW
