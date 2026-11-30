module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Round9L
public import X86.Cfg.SpecWNC7Round1
public import X86.Cfg.SpecWNC7Round2
public import X86.Cfg.SpecWNC7Round5
public import X86.Cfg.SpecWNC7Round7
public import X86.Cfg.SpecWNC7Round8
public import X86.Cfg.SpecWNC7Round9
public import X86.Cfg.SpecWNC7Spec
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps10
public import X86.Cfg.SpecWNC7Steps11
public import X86.Cfg.SpecWNC7Steps12
public import X86.Cfg.SpecWNC7Steps13
public import X86.Cfg.SpecWNC7Steps14
public import X86.Cfg.SpecWNC7Steps15
public import X86.Cfg.SpecWNC7Steps16
public import X86.Cfg.SpecWNC7Steps17
public import X86.Cfg.SpecWNC7Steps18
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps20
public import X86.Cfg.SpecWNC7Steps21
public import X86.Cfg.SpecWNC7Steps22
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9
public import X86.Cfg.SpecWNC7Kit3

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Round9L`

`l518` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Round9L

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Code.F.New_call_7 X86.Pilot.NC7Walks
  X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps12
  X86.Pilot.NC7Steps17 X86.Pilot.NC7Steps18 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps23 X86.Pilot.NC7Leaves
  X86.Pilot.NC7Round1 X86.Pilot.NC7Round2 X86.Pilot.NC7Round5 X86.Pilot.NC7Round8 X86.Pilot.NC7Round9
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **518**: to 533 (not `keep`), or `u` copied out and the latch (`keep`). -/
theorem l518W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m)
    (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {g : Nat} {sP uP oP :
        BitVec 64} {r : Nat}
    (st : MachineState) (hL : L518 k m g sP uP oP r st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => N306 k m g sP uP oP r st' ∨ M533 k m g sP uP oP r st') st := by
  have hP := hpre.toPre
  have hrf := hL.rb.rf
  have htf := hrf.tf
  have hcf := htf.cf
  have hr1 := hL.rb.r1
  have hrl := hL.rb.rl
  have hl24 := NC7Steps20.last_le m
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 306)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [htf.rsp]
  have l23 : E.load 0 23 1 = BitVec.ofNat 64 (keepB m).toNat :=
    (load_eqN (r := 0) rfl hmG (by decide)).trans (wordN1_of htf.keep)
  have l32 : (Sym.load 0 32 8).eval E = BitVec.ofNat 64 (lenOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR]))
  have l24 : E.load 0 24 8 = oP := (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR]))
  have l40 : E.load 0 40 8 = uP :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB]))
  have hr10 : (E.regs .r10).toNat = r := by
    simp +zetaDelta only [Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r10 = _ from hL.r10, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hseg := NC7Conds.segOff_eval hr10 hr1 (by omega)
  have h12799 : ((Sym.lit 12799).eval E).toNat = 12799 := rfl
  walk_leavesWX hp xL hwf
    (allWithin_box xL xL_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hL.pc hm [] as st1 hm1 hc1 hpc1
  · -- not `keep`: 533
    have hkf : keepOf m = false := by simpa only [Bool.not_true] using keep_c l23 (c := true) hc1.1
    ok_split xL_0 with sp k1 mm rg
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    refine .done _ (.inr ⟨hpc1, RF.of_eq hrf hd1 hm1.df (by reg_auto [htf.rsp]), hrl, hkf,
      by rw [hd1]; exact hL.rb.w80,
      by rw [hd1]; exact hL.rb.w96, ?_, ?_, ?_, ?_, by rw [hd1]; exact hL.sat, ?_⟩)
    · show st1.data.regs.get64 .r10 = _
      reg_auto [hL.r10]
    · show st1.data.regs.get64 .r14 = _
      reg_auto [hL.rb.r14]
    · show st1.data.regs.get64 .r12 = _
      reg_auto [hL.r12]
    · show st1.data.regs.get64 .rbp = _
      reg_auto [hL.rbp]
    · have h := hL.rb.out
      simp only [wrOf, hkf, Bool.false_eq_true, ↓reduceIte] at h
      rw [hd1]
      exact h
  · -- trap: the output shorter than `12800 (r - 1)` words
    exfalso
    have hkt : keepOf m = true := by simpa only [Bool.not_false] using keep_c l23 (c := false) hc1.2.1
    have h := NC7Conds.ult_t hc1.1
    rw [l32, len_keep hkt, hseg] at h
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h
    omega
  · -- `keep`: the copy, then the latch
    have hkt : keepOf m = true := by simpa only [Bool.not_false] using keep_c l23 (c := false) hc1.2.2.1
    have hlen := len_keep hkt
    ok_split xL_2 with di si dxW sp k1 ra ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
        (by decide)
    have hk1 := hm1.kept hwf
    have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data := by cf_walk hcf hm1 hwf ww
    have hsp1 : rspOf st1.data = G m := by reg_auto []
    have hoB := hrf.oB
    have huB := htf.uB
    have hoN := hoB.nw
    unfold NoWrap at hoN
    rw [hlen] at hoN
    have hseg' : (segOffS.eval E).toNat = 12800 * (r - 1) := hseg
    have hdi1 : reg st1.data .rdi = oP + BitVec.ofNat 64 (102400 * (r - 1)) := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 di]
      apply BitVec.eq_of_toNat_eq
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
        hseg', l24, Nat.reducePow]
      omega
    have hsi1 : reg st1.data .rsi = uP := by
      rw [show reg st1.data .rsi = _ from reg_of hm1 si]
      exact l40
    have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 102400 := by
      rw [show reg st1.data .rdx = _ from reg_of hm1 dxW]
      rfl
    have hoff : 102400 * (r - 1) + 102400 ≤ 8 * lenOf m := by rw [hlen]; omega
    have hpos : 0 < 8 * lenOf m := by rw [hlen]; decide
    have hdM : Mapped st1.data.dmem (oP + BitVec.ofNat 64 (102400 * (r - 1))) 102400 :=
      (hoB.map.shift hoff).of_kept hk1
    have hsM : Mapped st1.data.dmem uP 102400 := huB.map.of_kept hk1
    have hws : InFrame (wsR m g sP uP oP) := inFrame_of (by simp [wsR, wsB, wsG, wsE, wsX])
    refine mcpy_callW (E := E) hpre hmc hws hcf1 hpc1 hsp1 hdi1 hsi1 hdx1 (by decide) hdM
      (hoB.nw.shift hoff (by decide)) hsM huB.nw (apart_sub hrf.ou hoB.nw hoff (by decide))
      (apart_sub (blk_zone hP hoB hpos) hoB.nw hoff (by decide)) (blk_zone hP huB (by decide))
      (fun p hp j hj h => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
        exact blk_frame hP hoB hpos (by have := hws p hp; omega) (h.widen hoff hoB.nw (by decide)))
      (fun q h => blkIn7 hoB q (h.widen hoff hoB.nw (by decide)))
      fun st2 hpc2 hsp2 hcf2 hf2 hk2 hcs hby => .done _ (.inl ?_)
    have hf12 := hf1.trans hf2
    have hX : ∀ q, (InRange (G m + BitVec.ofNat 64 0) (8 - 0) q ∨
        (InRange (oP + BitVec.ofNat 64 (102400 * (r - 1))) 102400 q ∨ InRange (G m - BitVec.ofNat 64 40) 40 q)) →
        InRange (G m + BitVec.ofNat 64 0) 8 q ∨ InRange oP (8 * lenOf m) q ∨
          InRange (G m - BitVec.ofNat 64 40) 40 q := fun q h => by
      rcases h with h | h | h
      · exact .inl h
      · exact .inr (.inl (h.widen hoff hoB.nw (by decide)))
      · exact .inr (.inr h)
    have hXW : ∀ q, (InRange (G m + BitVec.ofNat 64 0) (8 - 0) q ∨
        (InRange (oP + BitVec.ofNat 64 (102400 * (r - 1))) 102400 q ∨ InRange (G m - BitVec.ofNat 64 40) 40 q)) →
        InRange (WB m) (WIN + 41712) q ∨ InRange oP (8 * lenOf m) q := fun q h => by
      rcases hX q h with h | h | h
      · exact .inl (fr_in0 hP h (by decide))
      · exact .inr h
      · exact .inl (below_in' hP (by decide) h)
    have hrf2 : RF m g sP uP oP st2.data := RF.step hP hrf hcf2 hsp2 hf12
      (fun q h => (hXW q h).elim .inl fun h => .inr (.inr (.inr h))) (hk1.trans hk2) fun h => by
        rcases hX _ h with h | h | h
        · exact notIn_fr2 hP (by decide) (by decide) (by decide) h
        · exact blk_frame hP hoB hpos (by decide) h
        · exact below_notIn' hP (by decide) (by decide) h
    have hfw : ∀ o, 8 ≤ o → o + 8 ≤ 41720 →
        word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
      fun o h8 ho => fw_cpy hP hoB hpos hf12 hX h8 ho
    have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := reg_all hm1 k1 (by simp)
    have hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 k1 (by simp)
    refine ⟨hpc2, hrf2, hrl, by rw [hfw 80 (by decide) (by decide)]; exact hL.rb.w80,
      by rw [hfw 96 (by decide) (by decide)]; exact hL.rb.w96, ?_, ?_, fun k' hk' => ?_, fun j hj => ?_⟩
    · show st2.data.regs.get64 .r14 = _
      rw [hcs .r14 rfl, h14]
      refine hL.rb.r14.trans ?_
      simp only [atOf, hkt, ↓reduceIte]
    · show st2.data.regs.get64 .rbp = _
      rw [hcs .rbp rfl, hbp]
      exact hL.rbp
    · rw [blk_keep hP htf.sB hrf.os.symm hoB.nw hf12 hXW (by omega)]
      exact hL.sat k' hk'
    · have hw1 : wrOf m (r + 1) = 12800 * r := by simp only [wrOf, hkt, ↓reduceIte, Nat.add_sub_cancel]
      rw [hw1]
      by_cases hlo : 12800 * (r - 1) ≤ j ∧ j < 12800 * r
      · obtain ⟨t, rfl⟩ : ∃ t, j = 12800 * (r - 1) + t := ⟨j - 12800 * (r - 1), by omega⟩
        rw [add_off2 oP (show 8 * (12800 * (r - 1) + t) = 102400 * (r - 1) + 8 * t by omega),
          word_of_bytesOf hby hsM (hdM.of_kept hk2) (o := 8 * t) (by omega),
          blk_word hP huB hf1 (fun q h => fr_in0 hP h (by decide)) (j := t) (by omega), hL.u t (by omega)]
        simp only [show 12800 * (r - 1) + t < 12800 * r by omega, ↓reduceIte]
        unfold outW outWord
        simp only [hkt, ↓reduceIte]
        rw [show (12800 * (r - 1) + t) / 12800 = r - 1 by omega, show (12800 * (r - 1) + t) % 12800 = t by omega]
      · rw [hf12.word fun i hi h => ?_, hL.rb.out j hj]
        · simp only [wrOf, hkt, ↓reduceIte]
          by_cases h1 : j < 12800 * (r - 1)
          · simp only [h1, show j < 12800 * r by omega, ↓reduceIte]
          · simp only [h1, show ¬j < 12800 * r by omega, ↓reduceIte]
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
          rcases h with h | h | h
          · exact blk_out hP hoB (i := 8 * j + i) (by omega) (.inl (fr_in0 hP h (by decide)))
          · exact notIn_blk hoB.nw (by decide) hoff (by omega) (by omega) h
          · exact blk_out hP hoB (i := 8 * j + i) (by omega) (.inl (below_in' hP (by decide) h))
  · -- trap: fewer than 12800 words from the offset
    exfalso
    have hkt : keepOf m = true := by simpa only [Bool.not_false] using keep_c l23 (c := false) hc1.2.2.1
    have h2 := NC7Conds.ult_f hc1.2.1
    have h1 := NC7Conds.and_f hc1.1
    rw [NC7Conds.sub_eval h2, h12799] at h1
    rw [l32, len_keep hkt, hseg] at h1
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h1
    omega

end

end X86.Pilot.NC7Round9L

end
